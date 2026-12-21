/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SU4SO6Isomorphism

/-!
# Native Mathlib `LieHom` GUT Chain (`G_SM → sl₅ → so(5,5)` & Pati–Salam `sl₄ × sl₂_L × sl₂_R → so(5,5)`)

Native Mathlib `LieHom` (`→ₗ⁅ℚ⁆`) and `LieEquiv` (`≃ₗ⁅ℚ⁆`) embeddings connecting
`LieAlgebra.SpecialLinear.sl` and `LieAlgebra.Orthogonal.typeD`:
1. **Georgi–Glashow:** `smToSL5Hom` (`smToSL5Hom_injective`, `smToSL5_hypercharge_norm_five_thirds`:
   `k_Y = 5/3`, `sin²θ_W(M_GUT) = 3/8`), `sl5ToTypeD5Hom` (`sl5ToTypeD5_dynkin_index`: `T(10) = 2 T(5)`),
   and central `u1XInTypeD5` (`u1XInTypeD5_central_sl5`, `su5U1XToTypeD5Hom_injective`).
2. **Pati–Salam:** `sl2PairToTypeD2Equiv` (`D₂ ≅ A₁ × A₁` via `X ↦ A X + X Bᵀ` preserving `det`),
   `typeD32ToTypeD5Hom`, and `patiSalamToTypeD5Hom` reusing `a3_iso_mathlib_typeD`.
3. **`SO(10)` Compatibility:** `gg_and_patiSalam_commute_on_sm`,
   `sm_hypercharge_eq_t3r_plus_half_bl_in_typeD5` (`Y_SM = T_{3R} + (1/2)(B - L)`),
   and Flipped-`SU(5)` / `Spin-ℤ₄` identity `5 (B - L) - 4 Y_SM = -2 X`.
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Helper Equivalences & Block Matrix Lemmas -/

def fin32EquivFin5 : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr j => ⟨3 + j.val, by omega⟩
  invFun k := if hk : k.val < 3 then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨k.val - 3, by omega⟩
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl
def fin31EquivFin4 : Fin 3 ⊕ Fin 1 ≃ Fin 4 where
  toFun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr _ => 3
  invFun k := if hk : k.val < 3 then Sum.inl ⟨k.val, hk⟩ else Sum.inr 0
  left_inv x := by rcases x with i | j <;> (try fin_cases i) <;> (try fin_cases j) <;> rfl
  right_inv k := by fin_cases k <;> rfl
def sum3322EquivSum55 : (Fin 3 ⊕ Fin 3) ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 5 ⊕ Fin 5 where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (fin32EquivFin5 (Sum.inl i)) | Sum.inl (Sum.inr i) => Sum.inr (fin32EquivFin5 (Sum.inl i))
    | Sum.inr (Sum.inl j) => Sum.inl (fin32EquivFin5 (Sum.inr j)) | Sum.inr (Sum.inr j) => Sum.inr (fin32EquivFin5 (Sum.inr j))
  invFun
    | Sum.inl k => (fin32EquivFin5.symm k).elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    | Sum.inr k => (fin32EquivFin5.symm k).elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
  left_inv x := by rcases x with (i | i) | (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;> rfl
  right_inv x := by rcases x with k | k <;> fin_cases k <;> rfl

private lemma trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℚ)
    (B : Matrix m n ℚ) (C : Matrix n m ℚ) (D : Matrix n n ℚ) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]
private lemma fromBlocks_sub {m n : Type*} (A A' : Matrix m m ℚ) (B B' : Matrix m n ℚ)
    (C C' : Matrix n m ℚ) (D D' : Matrix n n ℚ) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]; simp [sub_eq_add_neg]
private lemma mem_typeD_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ) :
    M ∈ Orthogonal.typeD ι ℚ ↔ Mᵀ * Orthogonal.JD ι ℚ + Orthogonal.JD ι ℚ * M = 0 := by
  rw [Orthogonal.typeD, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]
private lemma fromBlocks_mem_typeD_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℚ) :
    Matrix.fromBlocks A B C D ∈ Orthogonal.typeD ι ℚ ↔ Cᵀ + C = 0 ∧ Aᵀ + D = 0 ∧ Bᵀ + B = 0 := by
  rw [mem_typeD_iff, Orthogonal.JD, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun ⟨hC, hAD, hB⟩ => ?_⟩
  · ext i j; simpa [Matrix.fromBlocks] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · ext i j; simpa [Matrix.fromBlocks] using congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
  · ext i j; simpa [Matrix.fromBlocks] using congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  · have hDA : Dᵀ + A = 0 := by simpa [add_comm] using congrArg Matrix.transpose hAD
    rw [hC, hAD, hDA, hB, Matrix.fromBlocks_zero]
private lemma trace_reindexAlgEquiv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m ℚ) : Matrix.trace (Matrix.reindexAlgEquiv ℚ ℚ e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)
private def blockDiagShiftMat {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (ca cb : ℚ)
    (A : Matrix (Fin a) (Fin a) ℚ) (B : Matrix (Fin b) (Fin b) ℚ) (y : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.reindexAlgEquiv ℚ ℚ e (Matrix.fromBlocks (A + (ca * y) • 1) 0 0 (B + (cb * y) • 1))

private def blockDiagShiftHom {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (ca cb : ℚ)
    (hbal : (a : ℚ) * ca + (b : ℚ) * cb = 0) :
    (SpecialLinear.sl (Fin a) ℚ × SpecialLinear.sl (Fin b) ℚ × ℚ) →ₗ⁅ℚ⁆ SpecialLinear.sl (Fin n) ℚ where
  toFun x := ⟨blockDiagShiftMat e ca cb x.1.val x.2.1.val x.2.2, LinearMap.mem_ker.mpr <| by
    change Matrix.trace (blockDiagShiftMat e ca cb x.1.val x.2.1.val x.2.2) = 0
    have hA : Matrix.trace x.1.val = 0 := LinearMap.mem_ker.mp x.1.property
    have hB : Matrix.trace x.2.1.val = 0 := LinearMap.mem_ker.mp x.2.1.property
    simp only [blockDiagShiftMat, trace_reindexAlgEquiv, trace_fromBlocks, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_one, hA, hB, smul_eq_mul, Fintype.card_fin]
    linear_combination x.2.2 * hbal⟩
  map_add' x y := Subtype.ext <| by
    change blockDiagShiftMat e ca cb (x.1.val + y.1.val) (x.2.1.val + y.2.1.val) (x.2.2 + y.2.2) =
      blockDiagShiftMat e ca cb x.1.val x.2.1.val x.2.2 + blockDiagShiftMat e ca cb y.1.val y.2.1.val y.2.2
    unfold blockDiagShiftMat; rw [← map_add, Matrix.fromBlocks_add]; simp only [add_zero]
    congr 1; congr 1 <;> (ext i j; simp; ring)
  map_smul' c x := Subtype.ext <| by
    change blockDiagShiftMat e ca cb (c • x.1.val) (c • x.2.1.val) (c * x.2.2) =
      c • blockDiagShiftMat e ca cb x.1.val x.2.1.val x.2.2
    unfold blockDiagShiftMat; rw [← map_smul, Matrix.fromBlocks_smul]; simp only [smul_zero]
    congr 1; congr 1 <;> (ext i j; simp; ring)
  map_lie' {x y} := Subtype.ext <| by
    change blockDiagShiftMat e ca cb (x.1.val * y.1.val - y.1.val * x.1.val)
        (x.2.1.val * y.2.1.val - y.2.1.val * x.2.1.val) (x.2.2 * y.2.2 - y.2.2 * x.2.2) =
      blockDiagShiftMat e ca cb x.1.val x.2.1.val x.2.2 * blockDiagShiftMat e ca cb y.1.val y.2.1.val y.2.2 -
      blockDiagShiftMat e ca cb y.1.val y.2.1.val y.2.2 * blockDiagShiftMat e ca cb x.1.val x.2.1.val x.2.2
    unfold blockDiagShiftMat; rw [← map_mul, ← map_mul, ← map_sub, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, fromBlocks_sub]
    have hxy : x.2.2 * y.2.2 - y.2.2 * x.2.2 = 0 := by ring
    simp only [hxy, mul_zero, zero_smul, add_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    congr 1; congr 1
    · simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, mul_comm (ca * x.2.2)]; abel
    · simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, mul_comm (cb * x.2.2)]; abel

/-! ### 1. Georgi–Glashow Chain: `sl₃ × sl₂ × ℚ →ₗ⁅ℚ⁆ sl₅ →ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 5) ℚ` -/

/-- **Native Mathlib Georgi–Glashow SM Embedding (`Y = diag(-1/3, -1/3, -1/3, 1/2, 1/2)`).** -/
def smToSL5Hom : (SpecialLinear.sl (Fin 3) ℚ × SpecialLinear.sl (Fin 2) ℚ × ℚ) →ₗ⁅ℚ⁆ SpecialLinear.sl (Fin 5) ℚ :=
  blockDiagShiftHom fin32EquivFin5 (-(1 / 3)) (1 / 2) (by norm_num)

theorem smToSL5Hom_injective : Function.Injective smToSL5Hom := by
  intro ⟨A₁, B₁, y₁⟩ ⟨A₂, B₂, y₂⟩ h
  have hBlk := (Matrix.reindexAlgEquiv ℚ ℚ fin32EquivFin5).injective (congrArg Subtype.val h)
  have hAblk : A₁.val + (-(1 / 3 : ℚ) * y₁) • (1 : Matrix (Fin 3) (Fin 3) ℚ) = A₂.val + (-(1 / 3 : ℚ) * y₂) • 1 := by
    ext i j; simpa [Matrix.fromBlocks] using congrFun (congrFun hBlk (Sum.inl i)) (Sum.inl j)
  have hBblk : B₁.val + ((1 / 2 : ℚ) * y₁) • (1 : Matrix (Fin 2) (Fin 2) ℚ) = B₂.val + ((1 / 2 : ℚ) * y₂) • 1 := by
    ext i j; simpa [Matrix.fromBlocks] using congrFun (congrFun hBlk (Sum.inr i)) (Sum.inr j)
  have hy : y₁ = y₂ := by
    have hTr := congrArg Matrix.trace hAblk
    have hA₁ : Matrix.trace A₁.val = 0 := LinearMap.mem_ker.mp A₁.property
    have hA₂ : Matrix.trace A₂.val = 0 := LinearMap.mem_ker.mp A₂.property
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hA₁, hA₂, smul_eq_mul, Fintype.card_fin] at hTr
    norm_num at hTr; linarith
  subst hy; exact Prod.ext (Subtype.ext (add_right_cancel hAblk)) (Prod.ext (Subtype.ext (add_right_cancel hBblk)) rfl)

def sl2T3 : SpecialLinear.sl (Fin 2) ℚ :=
  ⟨Matrix.diagonal ![1 / 2, -(1 / 2)], LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.diagonal ![1 / 2, -(1 / 2)]) = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
def smYInSL5 : SpecialLinear.sl (Fin 5) ℚ := smToSL5Hom (0, 0, 1)
def smT3InSL5 : SpecialLinear.sl (Fin 5) ℚ := smToSL5Hom (0, sl2T3, 0)

/-- **Exact `SU(5)` Hypercharge Normalization `k_Y = 5/3` & `sin²θ_W(M_GUT) = 3/8` on `sl(5, ℚ)`.** -/
theorem smToSL5_hypercharge_norm_five_thirds :
    Matrix.trace (smYInSL5.val * smYInSL5.val) = 5 / 6 ∧
    Matrix.trace (smT3InSL5.val * smT3InSL5.val) = 1 / 2 ∧
    Matrix.trace (smYInSL5.val * smT3InSL5.val) = 0 ∧
    Matrix.trace (smYInSL5.val * smYInSL5.val) / Matrix.trace (smT3InSL5.val * smT3InSL5.val) = 5 / 3 ∧
    Matrix.trace (smT3InSL5.val * smT3InSL5.val) /
      (Matrix.trace (smT3InSL5.val * smT3InSL5.val) + Matrix.trace (smYInSL5.val * smYInSL5.val)) = 3 / 8 := by
  have hY : Matrix.trace (smYInSL5.val * smYInSL5.val) = 5 / 6 := by
    change Matrix.trace (blockDiagShiftMat fin32EquivFin5 (-(1 / 3)) (1 / 2) 0 0 1 * blockDiagShiftMat fin32EquivFin5 (-(1 / 3)) (1 / 2) 0 0 1) = 5 / 6
    unfold blockDiagShiftMat; rw [← map_mul, trace_reindexAlgEquiv, Matrix.fromBlocks_multiply, trace_fromBlocks]; simp [Matrix.trace]; norm_num
  have hT3 : Matrix.trace (smT3InSL5.val * smT3InSL5.val) = 1 / 2 := by
    change Matrix.trace (blockDiagShiftMat fin32EquivFin5 (-(1 / 3)) (1 / 2) 0 sl2T3.val 0 * blockDiagShiftMat fin32EquivFin5 (-(1 / 3)) (1 / 2) 0 sl2T3.val 0) = 1 / 2
    unfold blockDiagShiftMat; rw [← map_mul, trace_reindexAlgEquiv, Matrix.fromBlocks_multiply, trace_fromBlocks]; simp [sl2T3, Matrix.trace]; norm_num
  have hOrth : Matrix.trace (smYInSL5.val * smT3InSL5.val) = 0 := by
    change Matrix.trace (blockDiagShiftMat fin32EquivFin5 (-(1 / 3)) (1 / 2) 0 0 1 * blockDiagShiftMat fin32EquivFin5 (-(1 / 3)) (1 / 2) 0 sl2T3.val 0) = 0
    unfold blockDiagShiftMat; rw [← map_mul, trace_reindexAlgEquiv, Matrix.fromBlocks_multiply, trace_fromBlocks]; simp [sl2T3, Matrix.trace]
  exact ⟨hY, hT3, hOrth, by rw [hY, hT3]; norm_num, by rw [hY, hT3]; norm_num⟩

/-- **Canonical Split Embedding `sl(5, ℚ) →ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 5) ℚ` (`10 = 5 ⊕ 5̄`).** -/
def sl5ToTypeD5Hom : SpecialLinear.sl (Fin 5) ℚ →ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 5) ℚ where
  toFun A := ⟨Matrix.fromBlocks A.val 0 0 (-A.valᵀ), (fromBlocks_mem_typeD_iff _ _ _ _).mpr ⟨by simp, by simp, by simp⟩⟩
  map_add' A B := Subtype.ext <| by
    change Matrix.fromBlocks (A.val + B.val) 0 0 (-(A.val + B.val)ᵀ) = Matrix.fromBlocks A.val 0 0 (-A.valᵀ) + Matrix.fromBlocks B.val 0 0 (-B.valᵀ)
    rw [Matrix.fromBlocks_add, Matrix.transpose_add, neg_add_rev, add_comm (-B.valᵀ)]; simp
  map_smul' c A := Subtype.ext <| by simp [Matrix.fromBlocks_smul, Matrix.transpose_smul, smul_neg]
  map_lie' {A B} := Subtype.ext <| by
    change Matrix.fromBlocks (A.val * B.val - B.val * A.val) 0 0 (-(A.val * B.val - B.val * A.val)ᵀ) =
      Matrix.fromBlocks A.val 0 0 (-A.valᵀ) * Matrix.fromBlocks B.val 0 0 (-B.valᵀ) -
      Matrix.fromBlocks B.val 0 0 (-B.valᵀ) * Matrix.fromBlocks A.val 0 0 (-A.valᵀ)
    simp only [Matrix.fromBlocks_multiply, fromBlocks_sub, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, sub_zero, neg_mul_neg, Matrix.transpose_sub, Matrix.transpose_mul, neg_sub]

theorem sl5ToTypeD5Hom_injective : Function.Injective sl5ToTypeD5Hom := by
  intro A B h; apply Subtype.ext; ext i j
  simpa [sl5ToTypeD5Hom, Matrix.fromBlocks] using congrFun (congrFun (congrArg Subtype.val h) (Sum.inl i)) (Sum.inl j)
theorem sl5ToTypeD5_trace_mul (A B : SpecialLinear.sl (Fin 5) ℚ) :
    Matrix.trace ((sl5ToTypeD5Hom A).val * (sl5ToTypeD5Hom B).val) = 2 * Matrix.trace (A.val * B.val) := by
  simp only [sl5ToTypeD5Hom, LieHom.coe_mk, Matrix.fromBlocks_multiply, trace_fromBlocks,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_mul_neg]
  rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]; ring
/-- **Exact `SO(10) ⊃ SU(5)` Dynkin Index `T(10) = 2 T(5)`:** `Tr(φ(A)²) = 2 * Tr(A²)`. -/
theorem sl5ToTypeD5_dynkin_index (A : SpecialLinear.sl (Fin 5) ℚ) :
    Matrix.trace ((sl5ToTypeD5Hom A).val * (sl5ToTypeD5Hom A).val) = 2 * Matrix.trace (A.val * A.val) :=
  sl5ToTypeD5_trace_mul A A
/-- Canonical `U(1)_X` generator `diag(1,1,1,1,1, -1,-1,-1,-1,-1) ∈ Orthogonal.typeD (Fin 5) ℚ`. -/
def u1XInTypeD5 : Orthogonal.typeD (Fin 5) ℚ :=
  ⟨Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℚ) 0 0 (-1), (fromBlocks_mem_typeD_iff _ _ _ _).mpr ⟨by simp, by simp, by simp⟩⟩
theorem u1XInTypeD5_central_sl5 (A : SpecialLinear.sl (Fin 5) ℚ) : ⁅u1XInTypeD5, sl5ToTypeD5Hom A⁆ = 0 := by
  apply Subtype.ext
  change Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℚ) 0 0 (-1) * Matrix.fromBlocks A.val 0 0 (-A.valᵀ) -
    Matrix.fromBlocks A.val 0 0 (-A.valᵀ) * Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℚ) 0 0 (-1) = 0
  simp [Matrix.fromBlocks_multiply]
/-- Native Mathlib `SU(5) × U(1)_X ⊂ SO(10)` Lie homomorphism. -/
def su5U1XToTypeD5Hom : (SpecialLinear.sl (Fin 5) ℚ × ℚ) →ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 5) ℚ where
  toFun x := sl5ToTypeD5Hom x.1 + x.2 • u1XInTypeD5
  map_add' x y := by simp [map_add, add_smul]; abel
  map_smul' c x := by simp [map_smul, smul_add, smul_smul]
  map_lie' {x y} := by
    have hcomm : (⁅x.2, y.2⁆ : ℚ) = 0 := by change x.2 * y.2 - y.2 * x.2 = 0; ring
    have h1' : ⁅sl5ToTypeD5Hom x.1, u1XInTypeD5⁆ = 0 := by rw [← lie_skew, u1XInTypeD5_central_sl5, neg_zero]
    simp [hcomm, lie_add, add_lie, smul_lie, lie_smul, h1', u1XInTypeD5_central_sl5, LieHom.map_lie]
theorem su5U1XToTypeD5Hom_injective : Function.Injective su5U1XToTypeD5Hom := by
  intro ⟨A₁, x₁⟩ ⟨A₂, x₂⟩ h
  have hTL : A₁.val + x₁ • (1 : Matrix (Fin 5) (Fin 5) ℚ) = A₂.val + x₂ • 1 := by
    ext i j; simpa [su5U1XToTypeD5Hom, sl5ToTypeD5Hom, u1XInTypeD5, Matrix.fromBlocks] using
      congrFun (congrFun (congrArg Subtype.val h) (Sum.inl i)) (Sum.inl j)
  have hx : x₁ = x₂ := by
    have hTr := congrArg Matrix.trace hTL
    have hA₁ : Matrix.trace A₁.val = 0 := LinearMap.mem_ker.mp A₁.property
    have hA₂ : Matrix.trace A₂.val = 0 := LinearMap.mem_ker.mp A₂.property
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hA₁, hA₂, smul_eq_mul, Fintype.card_fin] at hTr
    norm_num at hTr; linarith
  subst hx; exact Prod.ext (Subtype.ext (add_right_cancel hTL)) rfl

/-! ### 2. Pati–Salam Chain: `sl₄ × sl₂_L × sl₂_R →ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 5) ℚ` -/

/-- `4×4` matrix of `X ↦ A * X + X * Bᵀ` on `M₂(ℚ) ≅ ℚ⁴` (`det X = u 0 * v 0 + u 1 * v 1`). -/
def sl2PairMat (A B : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks (A + B 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℚ)) !![0, -(B 0 1); B 0 1, 0]
    !![0, B 1 0; -(B 1 0), 0] (-Aᵀ - B 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℚ))
def invSL2PairLeft (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let p := (M (Sum.inl 0) (Sum.inl 0) + M (Sum.inl 1) (Sum.inl 1)) / 2
  !![M (Sum.inl 0) (Sum.inl 0) - p, M (Sum.inl 0) (Sum.inl 1); M (Sum.inl 1) (Sum.inl 0), M (Sum.inl 1) (Sum.inl 1) - p]
def invSL2PairRight (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let p := (M (Sum.inl 0) (Sum.inl 0) + M (Sum.inl 1) (Sum.inl 1)) / 2
  !![p, M (Sum.inl 1) (Sum.inr 0); M (Sum.inr 0) (Sum.inl 1), -p]
def vecToMat2 (x : Fin 2 ⊕ Fin 2 → ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![x (Sum.inl 0), -(x (Sum.inr 1)); x (Sum.inl 1), x (Sum.inr 0)]

theorem det_vecToMat2_eq_JD_form (x : Fin 2 ⊕ Fin 2 → ℚ) :
    Matrix.det (vecToMat2 x) = (1 / 2 : ℚ) * dotProduct x (Orthogonal.JD (Fin 2) ℚ *ᵥ x) := by
  simp [vecToMat2, Matrix.det_fin_two, dotProduct, Matrix.mulVec, Orthogonal.JD,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks]; ring
private lemma mat2_tr_eq {A : Matrix (Fin 2) (Fin 2) ℚ} (h : Matrix.trace A = 0) : A 1 1 = -A 0 0 := by
  have h' : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using h
  linarith
theorem sl2PairMat_action_on_mat2 (A B : Matrix (Fin 2) (Fin 2) ℚ)
    (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) (x : Fin 2 ⊕ Fin 2 → ℚ) :
    vecToMat2 (sl2PairMat A B *ᵥ x) = A * vecToMat2 x + vecToMat2 x * Bᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [vecToMat2, sl2PairMat, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks, mat2_tr_eq hA, mat2_tr_eq hB]; ring)
private lemma sl2PairMat_add (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℚ) :
    sl2PairMat (A₁ + A₂) (B₁ + B₂) = sl2PairMat A₁ B₁ + sl2PairMat A₂ B₂ := by
  ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> (simp [sl2PairMat, Matrix.fromBlocks]; try ring)
private lemma sl2PairMat_smul (c : ℚ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    sl2PairMat (c • A) (c • B) = c • sl2PairMat A B := by
  ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> (simp [sl2PairMat, Matrix.fromBlocks]; try ring)
private lemma sl2PairMat_bracket (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℚ)
    (hA₁ : Matrix.trace A₁ = 0) (hA₂ : Matrix.trace A₂ = 0) (hB₁ : Matrix.trace B₁ = 0) (hB₂ : Matrix.trace B₂ = 0) :
    sl2PairMat (A₁ * A₂ - A₂ * A₁) (B₁ * B₂ - B₂ * B₁) =
      sl2PairMat A₁ B₁ * sl2PairMat A₂ B₂ - sl2PairMat A₂ B₂ * sl2PairMat A₁ B₁ := by
  ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
    (simp [sl2PairMat, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      mat2_tr_eq hA₁, mat2_tr_eq hA₂, mat2_tr_eq hB₁, mat2_tr_eq hB₂]; ring)

private lemma sl2Pair_right_inv (M : Orthogonal.typeD (Fin 2) ℚ) :
    sl2PairMat (invSL2PairLeft M.val) (invSL2PairRight M.val) = M.val := by
  have hE : ∀ p q, (M.valᵀ * Orthogonal.JD (Fin 2) ℚ + Orthogonal.JD (Fin 2) ℚ * M.val) p q = 0 :=
    fun p q => by rw [(mem_typeD_iff M.val).mp M.property]; rfl
  have hDD : ∀ i j : Fin 2, M.val (Sum.inr i) (Sum.inr j) = -M.val (Sum.inl j) (Sum.inl i) := fun i j => by
    have h := hE (Sum.inl i) (Sum.inr j); fin_cases i <;> fin_cases j <;>
      (simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  have hR : ∀ i j : Fin 2, M.val (Sum.inl i) (Sum.inr j) = -M.val (Sum.inl j) (Sum.inr i) := fun i j => by
    have h := hE (Sum.inr j) (Sum.inr i); fin_cases i <;> fin_cases j <;>
      (simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  have hL : ∀ i j : Fin 2, M.val (Sum.inr i) (Sum.inl j) = -M.val (Sum.inr j) (Sum.inl i) := fun i j => by
    have h := hE (Sum.inl j) (Sum.inl i); fin_cases i <;> fin_cases j <;>
      (simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks] at h; simp only [Fin.zero_eta, Fin.mk_one]; linarith)
  have h00 : M.val (Sum.inl 0) (Sum.inr 0) = 0 := by linarith [hR 0 0]
  have h11 : M.val (Sum.inl 1) (Sum.inr 1) = 0 := by linarith [hR 1 1]
  have k00 : M.val (Sum.inr 0) (Sum.inl 0) = 0 := by linarith [hL 0 0]
  have k11 : M.val (Sum.inr 1) (Sum.inl 1) = 0 := by linarith [hL 1 1]
  ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
    (simp [sl2PairMat, invSL2PairLeft, invSL2PairRight, Matrix.fromBlocks, hDD, h00, h11, hR 0 1, k00, k11, hL 1 0]; try ring)
/-- **Exact Mathlib Lie Isomorphism `D₂ ≅ A₁ × A₁` (`so(4) ≅ sl₂_L × sl₂_R`).** -/
def sl2PairToTypeD2Equiv : (SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 2) ℚ where
  toFun x := ⟨sl2PairMat x.1.val x.2.val, by
    rw [sl2PairMat, fromBlocks_mem_typeD_iff]; refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  invFun M :=
    (⟨invSL2PairLeft M.val, LinearMap.mem_ker.mpr <| by
        change Matrix.trace (invSL2PairLeft M.val) = 0; simp [invSL2PairLeft, Matrix.trace, Fin.sum_univ_two]; ring⟩,
     ⟨invSL2PairRight M.val, LinearMap.mem_ker.mpr <| by
        change Matrix.trace (invSL2PairRight M.val) = 0; simp [invSL2PairRight, Matrix.trace, Fin.sum_univ_two]⟩)
  map_add' x y := Subtype.ext (sl2PairMat_add x.1.val y.1.val x.2.val y.2.val)
  map_smul' c x := Subtype.ext (sl2PairMat_smul c x.1.val x.2.val)
  map_lie' {x y} := Subtype.ext <| sl2PairMat_bracket x.1.val y.1.val x.2.val y.2.val
    (LinearMap.mem_ker.mp x.1.property) (LinearMap.mem_ker.mp y.1.property)
    (LinearMap.mem_ker.mp x.2.property) (LinearMap.mem_ker.mp y.2.property)
  left_inv x := by
    have hA := mat2_tr_eq (LinearMap.mem_ker.mp x.1.property); have hB := mat2_tr_eq (LinearMap.mem_ker.mp x.2.property)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> (ext i j; fin_cases i <;> fin_cases j <;>
      (simp [invSL2PairLeft, invSL2PairRight, sl2PairMat, Matrix.fromBlocks, hA, hB]; try ring))
  right_inv M := Subtype.ext (sl2Pair_right_inv M)
private lemma reindex_JD32_eq_JD5 :
    Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55
        (Matrix.fromBlocks (Orthogonal.JD (Fin 3) ℚ) 0 0 (Orthogonal.JD (Fin 2) ℚ)) = Orthogonal.JD (Fin 5) ℚ := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, sum3322EquivSum55, fin32EquivFin5, Orthogonal.JD, Matrix.fromBlocks]
/-- **Block-Direct-Sum Embedding `typeD (Fin 3) ℚ × typeD (Fin 2) ℚ →ₗ⁅ℚ⁆ typeD (Fin 5) ℚ`.** -/
def typeD32ToTypeD5Hom : (Orthogonal.typeD (Fin 3) ℚ × Orthogonal.typeD (Fin 2) ℚ) →ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 5) ℚ where
  toFun x := ⟨Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks x.1.val 0 0 x.2.val), by
    rw [mem_typeD_iff, ← reindex_JD32_eq_JD5]
    have hT : (Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks x.1.val 0 0 x.2.val))ᵀ =
        Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks x.1.val 0 0 x.2.val)ᵀ := by simp [Matrix.coe_reindexAlgEquiv]
    rw [hT, ← map_mul, ← map_mul, ← map_add]
    have h1 := (mem_typeD_iff x.1.val).mp x.1.property; have h2 := (mem_typeD_iff x.2.val).mp x.2.property
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp [h1, h2]⟩
  map_add' x y := Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks (x.1.val + y.1.val) 0 0 (x.2.val + y.2.val)) =
      Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks x.1.val 0 0 x.2.val) + Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks y.1.val 0 0 y.2.val)
    rw [← map_add, Matrix.fromBlocks_add]; simp
  map_smul' c x := Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks (c • x.1.val) 0 0 (c • x.2.val)) =
      c • Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks x.1.val 0 0 x.2.val)
    rw [← map_smul, Matrix.fromBlocks_smul]; simp
  map_lie' {x y} := Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks (x.1.val * y.1.val - y.1.val * x.1.val) 0 0 (x.2.val * y.2.val - y.2.val * x.2.val)) =
      Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks x.1.val 0 0 x.2.val) * Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks y.1.val 0 0 y.2.val) -
      Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks y.1.val 0 0 y.2.val) * Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks x.1.val 0 0 x.2.val)
    rw [← map_mul, ← map_mul, ← map_sub, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub]; simp

theorem typeD32ToTypeD5Hom_injective : Function.Injective typeD32ToTypeD5Hom := by
  intro ⟨P₁, Q₁⟩ ⟨P₂, Q₂⟩ h
  have hBlk := (Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55).injective (congrArg Subtype.val h)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · ext p q; simpa [Matrix.fromBlocks] using congrFun (congrFun hBlk (Sum.inl p)) (Sum.inl q)
  · ext p q; simpa [Matrix.fromBlocks] using congrFun (congrFun hBlk (Sum.inr p)) (Sum.inr q)
def colorLeptonPerm : Fin 4 ≃ Fin 4 where
  toFun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  invFun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
def sl4ColorLeptonEquiv : SpecialLinear.sl (Fin 4) ℚ ≃ₗ⁅ℚ⁆ SpecialLinear.sl (Fin 4) ℚ where
  toFun A := ⟨Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm A.val, LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm A.val) = 0; rw [trace_reindexAlgEquiv]; exact LinearMap.mem_ker.mp A.property⟩
  invFun A := ⟨Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm.symm A.val, LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm.symm A.val) = 0; rw [trace_reindexAlgEquiv]; exact LinearMap.mem_ker.mp A.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_lie' {A B} := Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm (A.val * B.val - B.val * A.val) =
      Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm A.val * Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm B.val -
      Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm B.val * Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm A.val
    rw [map_sub, map_mul, map_mul]
  left_inv A := Subtype.ext <| by ext i j; simp [Matrix.coe_reindexAlgEquiv]
  right_inv A := Subtype.ext <| by ext i j; simp [Matrix.coe_reindexAlgEquiv]
private lemma sl4ColorLeptonEquiv_val (A : SpecialLinear.sl (Fin 4) ℚ) :
    (sl4ColorLeptonEquiv A).val = Matrix.reindexAlgEquiv ℚ ℚ colorLeptonPerm A.val := rfl

/-- **Native Mathlib Pati–Salam Embedding `sl₄ × sl₂_L × sl₂_R →ₗ⁅ℚ⁆ typeD (Fin 5) ℚ`**
reusing `a3_iso_mathlib_typeD` (`SU4SO6Isomorphism.lean`), `sl2PairToTypeD2Equiv`, and `typeD32ToTypeD5Hom`. -/
noncomputable def patiSalamToTypeD5Hom :
    (SpecialLinear.sl (Fin 4) ℚ × SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) →ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 5) ℚ where
  toFun x := typeD32ToTypeD5Hom (a3_iso_mathlib_typeD (sl4ColorLeptonEquiv x.1), sl2PairToTypeD2Equiv x.2)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk]
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, ← Prod.smul_mk]
  map_lie' {x y} := by
    have h := typeD32ToTypeD5Hom.map_lie
      (x := (a3_iso_mathlib_typeD (sl4ColorLeptonEquiv x.1), sl2PairToTypeD2Equiv x.2))
      (y := (a3_iso_mathlib_typeD (sl4ColorLeptonEquiv y.1), sl2PairToTypeD2Equiv y.2))
    change typeD32ToTypeD5Hom (a3_iso_mathlib_typeD (sl4ColorLeptonEquiv ⁅x.1, y.1⁆), sl2PairToTypeD2Equiv ⁅x.2, y.2⁆) = _
    rw [LieEquiv.map_lie, LieEquiv.map_lie, LieEquiv.map_lie]; exact h

theorem patiSalamToTypeD5Hom_injective : Function.Injective patiSalamToTypeD5Hom := by
  intro ⟨X₁, L₁, R₁⟩ ⟨X₂, L₂, R₂⟩ h
  have hPair := typeD32ToTypeD5Hom_injective h
  exact Prod.ext (sl4ColorLeptonEquiv.injective (a3_iso_mathlib_typeD.injective (congrArg Prod.fst hPair)))
    (sl2PairToTypeD2Equiv.injective (congrArg Prod.snd hPair))
/-- **Mutual Commutativity of the Three Pati–Salam Factors Inside `Orthogonal.typeD (Fin 5) ℚ`.** -/
theorem patiSalam_commuting_factors (A : SpecialLinear.sl (Fin 4) ℚ) (L R : SpecialLinear.sl (Fin 2) ℚ) :
    ⁅patiSalamToTypeD5Hom (A, 0, 0), patiSalamToTypeD5Hom (0, L, 0)⁆ = 0 ∧
    ⁅patiSalamToTypeD5Hom (A, 0, 0), patiSalamToTypeD5Hom (0, 0, R)⁆ = 0 ∧
    ⁅patiSalamToTypeD5Hom (0, L, 0), patiSalamToTypeD5Hom (0, 0, R)⁆ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [← LieHom.map_lie]; convert map_zero patiSalamToTypeD5Hom; ext <;> simp)

/-! ### 3. Exact `B - L`, `T_{3R}` Hypercharge Reconstruction & Full `G_SM` Commutativity -/

/-- Pati–Salam `B - L` generator `diag(1/3, 1/3, 1/3, -1) ∈ SpecialLinear.sl (Fin 4) ℚ`. -/
def sl4BL : SpecialLinear.sl (Fin 4) ℚ :=
  ⟨Matrix.diagonal ![1 / 3, 1 / 3, 1 / 3, -1], LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.diagonal ![1 / 3, 1 / 3, 1 / 3, -1]) = 0; simp [Matrix.trace, Fin.sum_univ_four]; norm_num⟩
private def sm31ToSL4Hom := blockDiagShiftHom fin31EquivFin4 (1 / 6) (-(1 / 2)) (by norm_num)

/-- Native Mathlib SM → Pati–Salam embedding `(A_c, B_w, y) ↦ (A_c + (y/2)(B - L), B_w, y T_{3R})`. -/
def smToPatiSalamHom :
    (SpecialLinear.sl (Fin 3) ℚ × SpecialLinear.sl (Fin 2) ℚ × ℚ) →ₗ⁅ℚ⁆
      (SpecialLinear.sl (Fin 4) ℚ × SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) where
  toFun x := (sm31ToSL4Hom (x.1, 0, x.2.2), x.2.1, x.2.2 • sl2T3)
  map_add' x y := Prod.ext (by simpa using sm31ToSL4Hom.map_add (x.1, (0 : SpecialLinear.sl (Fin 1) ℚ), x.2.2) (y.1, 0, y.2.2)) (Prod.ext rfl (add_smul _ _ _))
  map_smul' c x := Prod.ext (by simpa using sm31ToSL4Hom.map_smul c (x.1, (0 : SpecialLinear.sl (Fin 1) ℚ), x.2.2)) (Prod.ext rfl (smul_smul _ _ _).symm)
  map_lie' {x y} := by
    have h0 : (⁅x.2.2, y.2.2⁆ : ℚ) = 0 := by change x.2.2 * y.2.2 - y.2.2 * x.2.2 = 0; ring
    have h1 := sm31ToSL4Hom.map_lie (x := (x.1, (0 : SpecialLinear.sl (Fin 1) ℚ), x.2.2)) (y := (y.1, 0, y.2.2))
    exact Prod.ext (by simpa using h1) (Prod.ext rfl (by simp [h0, smul_lie, lie_smul, lie_self]))

private lemma a3_iso_mathlib_typeD_val (A : SpecialLinear.sl (Fin 4) ℚ) :
    (a3_iso_mathlib_typeD A).val = Matrix.reindexAlgEquiv ℚ ℚ fin6EquivSum3
        (Matrix.diagonal ![1, 1, 1, 1, -1, 1] * wedge2Mat A.val * Matrix.diagonal ![1, 1, 1, 1, -1, 1]) := by
  unfold a3_iso_mathlib_typeD soPfaff6EquivTypeD; simp only [LieEquiv.trans_apply]
  erw [LieEquiv.ofEq_apply, skewAdjointMatricesLieSubalgebraEquivTranspose_apply,
    skewAdjointMatricesLieSubalgebraEquiv_apply, a3_iso_d3_lieEquiv_val]
  congr 1
  have hP : (Matrix.diagonal (![1, 1, 1, 1, -1, 1] : Fin 6 → ℚ))⁻¹ = Matrix.diagonal ![1, 1, 1, 1, -1, 1] :=
    Matrix.inv_eq_right_inv (by ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_six])
  conv_rhs => arg 1; arg 1; rw [← hP]
  rfl
private lemma a3_iso_smToSL4 (A : SpecialLinear.sl (Fin 3) ℚ) (y : ℚ) :
    (a3_iso_mathlib_typeD (sl4ColorLeptonEquiv (sm31ToSL4Hom (A, 0, y)))).val =
      Matrix.fromBlocks (A.val + (-(1 / 3 : ℚ) * y) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) 0 0
        (-(A.val + (-(1 / 3 : ℚ) * y) • (1 : Matrix (Fin 3) (Fin 3) ℚ))ᵀ) := by
  have hTr : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by simpa [Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp A.property
  rw [a3_iso_mathlib_typeD_val, sl4ColorLeptonEquiv_val]
  ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
    (simp [sm31ToSL4Hom, blockDiagShiftHom, blockDiagShiftMat, fin31EquivFin4, colorLeptonPerm,
      fin6EquivSum3, wedge2Mat, pairOf, Matrix.coe_reindexAlgEquiv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.fromBlocks]; try linarith)
private lemma reindex_typeD32_fromBlocks (A : Matrix (Fin 3) (Fin 3) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55 (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (-Aᵀ)) 0 0 (Matrix.fromBlocks B 0 0 (-Bᵀ))) =
      Matrix.fromBlocks (Matrix.reindexAlgEquiv ℚ ℚ fin32EquivFin5 (Matrix.fromBlocks A 0 0 B)) 0 0
        (-(Matrix.reindexAlgEquiv ℚ ℚ fin32EquivFin5 (Matrix.fromBlocks A 0 0 B))ᵀ) := by
  ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.coe_reindexAlgEquiv, sum3322EquivSum55, fin32EquivFin5, Matrix.fromBlocks]
private lemma patiSalamToTypeD5Hom_val (x : SpecialLinear.sl (Fin 4) ℚ × SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ) :
    (patiSalamToTypeD5Hom x).val = Matrix.reindexAlgEquiv ℚ ℚ sum3322EquivSum55
      (Matrix.fromBlocks (a3_iso_mathlib_typeD (sl4ColorLeptonEquiv x.1)).val 0 0 (sl2PairMat x.2.1.val x.2.2.val)) := rfl

/-- **Full Georgi–Glashow / Pati–Salam Diagram Commutativity on `G_SM` Inside `typeD (Fin 5) ℚ`:**
`sl5ToTypeD5Hom.comp smToSL5Hom = patiSalamToTypeD5Hom.comp smToPatiSalamHom`. -/
theorem gg_and_patiSalam_commute_on_sm :
    sl5ToTypeD5Hom.comp smToSL5Hom = patiSalamToTypeD5Hom.comp smToPatiSalamHom := by
  apply LieHom.ext; rintro ⟨A, B, y⟩; apply Subtype.ext
  simp only [LieHom.comp_apply, patiSalamToTypeD5Hom_val, smToPatiSalamHom, LieHom.coe_mk]
  have h2 : sl2PairMat B.val (y • sl2T3).val = Matrix.fromBlocks (B.val + ((1 / 2 : ℚ) * y) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) 0 0
      (-(B.val + ((1 / 2 : ℚ) * y) • (1 : Matrix (Fin 2) (Fin 2) ℚ))ᵀ) := by
    ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> (simp [sl2PairMat, sl2T3, Matrix.fromBlocks]; try ring)
  rw [a3_iso_smToSL4, h2, reindex_typeD32_fromBlocks]; rfl
/-- **Exact `Y_SM = T_{3R} + (1/2) (B - L)` Hypercharge Reconstruction Inside `typeD (Fin 5) ℚ`.** -/
theorem sm_hypercharge_eq_t3r_plus_half_bl_in_typeD5 :
    sl5ToTypeD5Hom (smToSL5Hom (0, 0, 1)) =
      patiSalamToTypeD5Hom (0, 0, sl2T3) + (1 / 2 : ℚ) • patiSalamToTypeD5Hom (sl4BL, 0, 0) := by
  have h := LieHom.congr_fun gg_and_patiSalam_commute_on_sm (0, 0, 1)
  have hS : smToPatiSalamHom (0, 0, 1) = (0, 0, sl2T3) + (1 / 2 : ℚ) • (sl4BL, 0, 0) := by
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext (by ext i j; simp [smToPatiSalamHom])) (Subtype.ext (by ext i j; simp [smToPatiSalamHom])))
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [smToPatiSalamHom, sm31ToSL4Hom, blockDiagShiftHom, blockDiagShiftMat, sl4BL, fin31EquivFin4, Matrix.coe_reindexAlgEquiv, Matrix.fromBlocks]; try norm_num)
  rw [LieHom.comp_apply, LieHom.comp_apply, hS, map_add, map_smul] at h; exact h
/-- **Exact `U(1)_X` & Flipped-`SU(5)` / `Spin-ℤ₄` Identities Inside `Orthogonal.typeD (Fin 5) ℚ`:**
`X = 2 T_{3R} - (3/2)(B - L)` and `5 (B - L) - 4 Y_SM = -2 X`. -/
theorem u1X_eq_two_t3r_sub_three_halves_bl_in_typeD5 :
    u1XInTypeD5 = (2 : ℚ) • patiSalamToTypeD5Hom (0, 0, sl2T3) - (3 / 2 : ℚ) • patiSalamToTypeD5Hom (sl4BL, 0, 0) := by
  rw [← map_smul, ← map_smul, ← map_sub]
  have hArg : (2 : ℚ) • ((0 : SpecialLinear.sl (Fin 4) ℚ), (0 : SpecialLinear.sl (Fin 2) ℚ), sl2T3) -
      (3 / 2 : ℚ) • (sl4BL, 0, 0) = (sm31ToSL4Hom (0, 0, -3), 0, (2 : ℚ) • sl2T3) := by
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext (by ext i j; simp)) (Subtype.ext (by ext i j; simp)))
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [sl4BL, sm31ToSL4Hom, blockDiagShiftHom, blockDiagShiftMat, fin31EquivFin4, Matrix.coe_reindexAlgEquiv, Matrix.fromBlocks]; try norm_num)
  rw [hArg]; apply Subtype.ext; rw [patiSalamToTypeD5Hom_val]
  have h3 : (a3_iso_mathlib_typeD (sl4ColorLeptonEquiv (sm31ToSL4Hom (0, 0, -3)))).val = Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℚ) 0 0 (-(1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ) := by
    rw [a3_iso_smToSL4]; ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> (simp [Matrix.fromBlocks]; try norm_num)
  have h2 : sl2PairMat (0 : SpecialLinear.sl (Fin 2) ℚ).val ((2 : ℚ) • sl2T3).val = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 (-(1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ) := by
    ext p q; rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> (simp [sl2PairMat, sl2T3, Matrix.fromBlocks]; try norm_num)
  have hId : Matrix.reindexAlgEquiv ℚ ℚ fin32EquivFin5 (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℚ) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℚ)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.coe_reindexAlgEquiv, fin32EquivFin5, Matrix.fromBlocks]
  rw [h3, h2, reindex_typeD32_fromBlocks, hId, Matrix.transpose_one]; rfl
theorem flipped_su5_X_charge_in_typeD5 :
    (5 : ℚ) • patiSalamToTypeD5Hom (sl4BL, 0, 0) - (4 : ℚ) • sl5ToTypeD5Hom (smToSL5Hom (0, 0, 1)) = -(2 : ℚ) • u1XInTypeD5 := by
  rw [sm_hypercharge_eq_t3r_plus_half_bl_in_typeD5, u1X_eq_two_t3r_sub_three_halves_bl_in_typeD5]; module
end EverythingIsALie.Lie.Representations