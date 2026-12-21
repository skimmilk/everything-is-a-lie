/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# Explicit Order-3 `D₄ = so(8)` Triality Outer Automorphism & `G₂ = D₄^{τ}`

Constructs the exact order-3 triality outer automorphism
`d4TrialityAut : Orthogonal.typeD (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 4) ℚ`
directly on Mathlib's 28-dimensional split orthogonal Lie algebra `LieAlgebra.Orthogonal.typeD (Fin 4) ℚ`,
along with the order-2 Dynkin reflection `d4Swap3Aut` (`S₃` presentation `σ τ σ = τ²`), the exact
14-dimensional fixed-point Lie subalgebra `G₂ = D₄^{τ}`, and a quartic-trace proof of strict outerness.

## Main results
1. `d4CartanTriality ∈ SO(4, ℚ)`: orthogonality, `det = 1`, `M_τ ^ 3 = 1`, `M_τ ≠ 1`, and cyclic
   simple-root permutation `α₁ ↦ α₃ ↦ α₄ ↦ α₁` fixing `α₂`.
2. `d4TrialityAut`: full 28D order-3 `LieEquiv` preserving `typeD (Fin 4) ℚ`, Lie bracket, `τ³ = id`,
   and Killing trace `Tr(τ X * τ Y) = Tr(X * Y)`.
3. `d4Swap3Aut` & `d4Triality_s3_relation`: `σ² = id` and `σ(τ(σ X)) = τ(τ X)`.
4. `g2InsideD4`: `g2EquivFin14 : g2InsideD4 ≃ₗ[ℚ] (Fin 14 → ℚ)` and `finrank = 14 = SimpleLieType.G2.dim`.
5. `d4Triality_cycles_8v_8s_8c_quartic_invariant` & `d4TrialityAut_not_matrix_conj`: `Tr(H²) = 2` on
   `8_v, 8_s, 8_c`; `Tr(H⁴)` separates `8_v` (`2`) from `8_s, 8_c` (`1/2`); `d4CartanPfaffian` separates
   `8_s` (`-1/16`) from `8_c` (`+1/16`); hence `d4TrialityAut` is never `GL (Fin 4 ⊕ Fin 4) ℚ` conjugation.
-/

namespace EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma forall_fin4 (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i => by fin_cases i <;> assumption

/-! ### 1. Exact Cartan Triality Matrix `M_τ ∈ SO(4, ℚ)` -/

/-- The order-3 Cartan triality rotation `M_τ ∈ SO(4, ℚ)` on the 4D Cartan subalgebra of `D₄`. -/
def d4CartanTriality : Matrix (Fin 4) (Fin 4) ℚ :=
  (1 / 2 : ℚ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; -1, 1, 1, -1]

theorem d4CartanTriality_orth : d4CartanTrialityᵀ * d4CartanTriality = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d4CartanTriality, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem d4CartanTriality_det : Matrix.det d4CartanTriality = 1 := by
  rw [Matrix.det_succ_row_zero]; simp [d4CartanTriality, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]; norm_num

theorem d4CartanTriality_cube : d4CartanTriality ^ 3 = 1 := by
  rw [pow_succ, pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [d4CartanTriality, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem d4CartanTriality_ne_one : d4CartanTriality ≠ 1 := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 0) h; simp [d4CartanTriality] at h00

/-- Simple roots `α₁ = e₀ - e₁`, `α₂ = e₁ - e₂`, `α₃ = e₂ - e₃`, `α₄ = e₂ + e₃` of `D₄`. -/
def d4Alpha1 : Fin 4 → ℚ := ![1, -1, 0, 0]
def d4Alpha2 : Fin 4 → ℚ := ![0, 1, -1, 0]
def d4Alpha3 : Fin 4 → ℚ := ![0, 0, 1, -1]
def d4Alpha4 : Fin 4 → ℚ := ![0, 0, 1, 1]

/-- `d4CartanTriality` cyclically permutes `α₁ ↦ α₃ ↦ α₄ ↦ α₁` while fixing `α₂`. -/
theorem d4CartanTriality_simple_roots :
    d4CartanTriality *ᵥ d4Alpha1 = d4Alpha3 ∧ d4CartanTriality *ᵥ d4Alpha3 = d4Alpha4 ∧
    d4CartanTriality *ᵥ d4Alpha4 = d4Alpha1 ∧ d4CartanTriality *ᵥ d4Alpha2 = d4Alpha2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · funext i; fin_cases i <;>
      simp [d4CartanTriality, d4Alpha1, d4Alpha2, d4Alpha3, d4Alpha4,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

/-! ### 2. Explicit 28-Dimensional Order-3 Triality Automorphism on `Orthogonal.typeD (Fin 4) ℚ` -/

/-- Exact block characterization of Mathlib's `Orthogonal.typeD (Fin 4) ℚ`:
`X = fromBlocks A B C (-Aᵀ)` with `Bᵀ = -B` and `Cᵀ = -C`. -/
theorem mem_typeD4_iff (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) :
    X ∈ Orthogonal.typeD (Fin 4) ℚ ↔
      (∀ i j, X (Sum.inr i) (Sum.inr j) = -X (Sum.inl j) (Sum.inl i)) ∧
      (∀ i j, X (Sum.inl i) (Sum.inr j) = -X (Sum.inl j) (Sum.inr i)) ∧
      (∀ i j, X (Sum.inr i) (Sum.inl j) = -X (Sum.inr j) (Sum.inl i)) := by
  rw [Orthogonal.typeD, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg]
  constructor
  · intro h; have hE := fun x y => congrFun (congrFun h x) y
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · have := hE (Sum.inl i) (Sum.inr j); simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at this; linarith
    · have := hE (Sum.inr j) (Sum.inr i); simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at this; linarith
    · have := hE (Sum.inl j) (Sum.inl i); simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at this; linarith
  · rintro ⟨hD, hB, hC⟩; ext x y; rcases x with i | i <;> rcases y with j | j <;>
      simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · linarith [hC j i]
    · linarith [hD i j]
    · linarith [hD j i]
    · linarith [hB j i]

/-- Skew-symmetric `4×4` matrix built from its 6 strict upper-triangular coordinates. -/
def skew4 (v : Fin 6 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ
  | 0, 1 => v 0  | 0, 2 => v 1  | 0, 3 => v 2
  | 1, 0 => -v 0 | 1, 2 => v 3  | 1, 3 => v 4
  | 2, 0 => -v 1 | 2, 1 => -v 3 | 2, 3 => v 5
  | 3, 0 => -v 2 | 3, 1 => -v 4 | 3, 2 => -v 5
  | _, _ => 0

private lemma skew4_transpose (v : Fin 6 → ℚ) : (skew4 v)ᵀ = -skew4 v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew4]

private lemma skew_eq_of_lt {M N : Matrix (Fin 4) (Fin 4) ℚ}
    (hM : Mᵀ = -M) (hN : Nᵀ = -N)
    (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2) (h03 : M 0 3 = N 0 3)
    (h12 : M 1 2 = N 1 2) (h13 : M 1 3 = N 1 3) (h23 : M 2 3 = N 2 3) : M = N := by
  have hM' : ∀ i j, M i j = -M j i := fun i j => by simpa using congrFun (congrFun hM j) i
  have hN' : ∀ i j, N i j = -N j i := fun i j => by simpa using congrFun (congrFun hN j) i
  ext i j; revert i j
  refine forall_fin4 _ ?_ ?_ ?_ ?_ <;> refine forall_fin4 _ ?_ ?_ ?_ ?_ <;>
    first
    | assumption
    | linarith [hM' 0 0, hN' 0 0, hM' 1 1, hN' 1 1, hM' 2 2, hN' 2 2, hM' 3 3, hN' 3 3,
        hM' 1 0, hN' 1 0, hM' 2 0, hN' 2 0, hM' 2 1, hN' 2 1, hM' 3 0, hN' 3 0, hM' 3 1, hN' 3 1,
        hM' 3 2, hN' 3 2]

private def blkA (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => X (Sum.inl i) (Sum.inl j)

private def blkBVec (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) : Fin 6 → ℚ
  | 0 => X (Sum.inl 0) (Sum.inr 1) | 1 => X (Sum.inl 0) (Sum.inr 2) | 2 => X (Sum.inl 0) (Sum.inr 3)
  | 3 => X (Sum.inl 1) (Sum.inr 2) | 4 => X (Sum.inl 1) (Sum.inr 3) | 5 => X (Sum.inl 2) (Sum.inr 3)

private def blkCVec (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) : Fin 6 → ℚ
  | 0 => X (Sum.inr 0) (Sum.inl 1) | 1 => X (Sum.inr 0) (Sum.inl 2) | 2 => X (Sum.inr 0) (Sum.inl 3)
  | 3 => X (Sum.inr 1) (Sum.inl 2) | 4 => X (Sum.inr 1) (Sum.inl 3) | 5 => X (Sum.inr 2) (Sum.inl 3)

private lemma typeD4_eq_fromBlocks {X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ}
    (hX : X ∈ Orthogonal.typeD (Fin 4) ℚ) :
    X = Matrix.fromBlocks (blkA X) (skew4 (blkBVec X)) (skew4 (blkCVec X)) (-(blkA X)ᵀ) := by
  obtain ⟨hD, hB, hC⟩ := (mem_typeD4_iff X).mp hX
  ext x y; rcases x with i | i <;> rcases y with j | j
  · rfl
  · fin_cases i <;> fin_cases j <;> simp [blkBVec, skew4] <;> first | linarith [hB 0 0] | linarith [hB 1 1] | linarith [hB 2 2] | linarith [hB 3 3] | exact hB _ _
  · fin_cases i <;> fin_cases j <;> simp [blkCVec, skew4] <;> first | linarith [hC 0 0] | linarith [hC 1 1] | linarith [hC 2 2] | linarith [hC 3 3] | exact hC _ _
  · simp [blkA, hD i j]

/-- Pure `4×4` pattern-matched blocks `tauA`, `tauB`, `tauC` for the order-3 triality map. -/
def tauA (A B C : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ
  | 0, 0 => (A 0 0 + A 1 1 + A 2 2 + A 3 3) / 2
  | 0, 1 => B 2 3  | 0, 2 => -B 1 3 | 0, 3 => B 0 3
  | 1, 0 => -C 2 3 | 1, 1 => (A 0 0 + A 1 1 - A 2 2 - A 3 3) / 2 | 1, 2 => A 1 2 | 1, 3 => -A 0 2
  | 2, 0 => C 1 3  | 2, 1 => A 2 1  | 2, 2 => (A 0 0 - A 1 1 + A 2 2 - A 3 3) / 2 | 2, 3 => A 0 1
  | 3, 0 => -C 0 3 | 3, 1 => -A 2 0 | 3, 2 => A 1 0 | 3, 3 => (-A 0 0 + A 1 1 + A 2 2 - A 3 3) / 2

def tauB (A B : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ
  | 0, 1 => B 0 1  | 0, 2 => B 0 2  | 0, 3 => B 1 2
  | 1, 0 => -B 0 1 | 1, 2 => A 0 3  | 1, 3 => A 1 3
  | 2, 0 => -B 0 2 | 2, 1 => -A 0 3 | 2, 3 => A 2 3
  | 3, 0 => -B 1 2 | 3, 1 => -A 1 3 | 3, 2 => -A 2 3
  | _, _ => 0

def tauC (A C : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ
  | 0, 1 => C 0 1  | 0, 2 => C 0 2  | 0, 3 => C 1 2
  | 1, 0 => -C 0 1 | 1, 2 => -A 3 0 | 1, 3 => -A 3 1
  | 2, 0 => -C 0 2 | 2, 1 => A 3 0  | 2, 3 => -A 3 2
  | 3, 0 => -C 1 2 | 3, 1 => A 3 1  | 3, 2 => A 3 2
  | _, _ => 0

private lemma tauB_transpose (A B : Matrix (Fin 4) (Fin 4) ℚ) : (tauB A B)ᵀ = -tauB A B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tauB]

private lemma tauC_transpose (A C : Matrix (Fin 4) (Fin 4) ℚ) : (tauC A C)ᵀ = -tauC A C := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tauC]

/-- Explicit `8×8` block triality map on `Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ`. -/
def d4TrialityMat (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ :=
  let A := blkA X; let B := skew4 (blkBVec X); let C := skew4 (blkCVec X)
  Matrix.fromBlocks (tauA A B C) (tauB A B) (tauC A C) (-(tauA A B C)ᵀ)

private lemma d4TrialityMat_fromBlocks (A B C D : Matrix (Fin 4) (Fin 4) ℚ)
    (hB : Bᵀ = -B) (hC : Cᵀ = -C) :
    d4TrialityMat (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (tauA A B C) (tauB A B) (tauC A C) (-(tauA A B C)ᵀ) := by
  have hBeq : skew4 (blkBVec (Matrix.fromBlocks A B C D)) = B := skew_eq_of_lt (skew4_transpose _) hB rfl rfl rfl rfl rfl rfl
  have hCeq : skew4 (blkCVec (Matrix.fromBlocks A B C D)) = C := skew_eq_of_lt (skew4_transpose _) hC rfl rfl rfl rfl rfl rfl
  simp only [d4TrialityMat, hBeq, hCeq]; rfl

theorem d4TrialityMat_mem_typeD (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) :
    d4TrialityMat X ∈ Orthogonal.typeD (Fin 4) ℚ := by
  rw [mem_typeD4_iff]
  refine ⟨fun i j => by simp [d4TrialityMat], fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [d4TrialityMat, tauB]
  · fin_cases i <;> fin_cases j <;> simp [d4TrialityMat, tauC]

theorem d4TrialityMat_add (X Y : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) :
    d4TrialityMat (X + Y) = d4TrialityMat X + d4TrialityMat Y := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp [d4TrialityMat, blkA, blkBVec, blkCVec, tauA, tauB, tauC, skew4] <;> ring

theorem d4TrialityMat_smul (c : ℚ) (X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) :
    d4TrialityMat (c • X) = c • d4TrialityMat X := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> simp [d4TrialityMat, blkA, blkBVec, blkCVec, tauA, tauB, tauC, skew4] <;> ring

private lemma tau_cube_blocks (A : Matrix (Fin 4) (Fin 4) ℚ) (b c : Fin 6 → ℚ) :
    let B := skew4 b; let C := skew4 c
    let A1 := tauA A B C; let B1 := tauB A B; let C1 := tauC A C
    let A2 := tauA A1 B1 C1; let B2 := tauB A1 B1; let C2 := tauC A1 C1
    tauA A2 B2 C2 = A ∧ tauB A2 B2 = B ∧ tauC A2 C2 = C := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tauA, tauB, tauC] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tauA, tauB, skew4]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tauA, tauC, skew4]

/-- Exact order-3 identity `τ(τ(τ X)) = X` on `Orthogonal.typeD (Fin 4) ℚ`. -/
theorem d4TrialityMat_cube {X : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ} (hX : X ∈ Orthogonal.typeD (Fin 4) ℚ) :
    d4TrialityMat (d4TrialityMat (d4TrialityMat X)) = X := by
  conv_lhs => rw [typeD4_eq_fromBlocks hX]
  conv_rhs => rw [typeD4_eq_fromBlocks hX]
  rw [d4TrialityMat_fromBlocks _ _ _ _ (skew4_transpose _) (skew4_transpose _),
      d4TrialityMat_fromBlocks _ _ _ _ (tauB_transpose _ _) (tauC_transpose _ _),
      d4TrialityMat_fromBlocks _ _ _ _ (tauB_transpose _ _) (tauC_transpose _ _)]
  have h := tau_cube_blocks (blkA X) (blkBVec X) (blkCVec X); rw [h.1, h.2.1, h.2.2]

private abbrev commA (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 4) (Fin 4) ℚ) :=
  A₁ * A₂ + B₁ * C₂ - (A₂ * A₁ + B₂ * C₁)
private abbrev commB (A₁ B₁ A₂ B₂ : Matrix (Fin 4) (Fin 4) ℚ) :=
  A₁ * B₂ + B₁ * (-A₂ᵀ) - (A₂ * B₁ + B₂ * (-A₁ᵀ))
private abbrev commC (A₁ C₁ A₂ C₂ : Matrix (Fin 4) (Fin 4) ℚ) :=
  C₁ * A₂ + (-A₁ᵀ) * C₂ - (C₂ * A₁ + (-A₂ᵀ) * C₁)

private lemma skew_comm_transpose (A₁ A₂ S₁ S₂ : Matrix (Fin 4) (Fin 4) ℚ)
    (hS₁ : S₁ᵀ = -S₁) (hS₂ : S₂ᵀ = -S₂) :
    (commB A₁ S₁ A₂ S₂)ᵀ = -commB A₁ S₁ A₂ S₂ ∧ (commC A₁ S₁ A₂ S₂)ᵀ = -commC A₁ S₁ A₂ S₂ := by
  constructor
  · simp only [commB, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_neg, Matrix.transpose_transpose, hS₁, hS₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  · simp only [commC, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_neg, Matrix.transpose_transpose, hS₁, hS₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel

private lemma tau_bracket_A_hi (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℚ) (b₁ c₁ b₂ c₂ : Fin 6 → ℚ)
    (i : Fin 4) (hi : i = 0 ∨ i = 1) (j : Fin 4) :
    let B₁ := skew4 b₁; let C₁ := skew4 c₁; let B₂ := skew4 b₂; let C₂ := skew4 c₂
    tauA (commA A₁ B₁ C₁ A₂ B₂ C₂) (commB A₁ B₁ A₂ B₂) (commC A₁ C₁ A₂ C₂) i j =
      commA (tauA A₁ B₁ C₁) (tauB A₁ B₁) (tauC A₁ C₁) (tauA A₂ B₂ C₂) (tauB A₂ B₂) (tauC A₂ C₂) i j := by
  rcases hi with rfl | rfl <;> revert j <;> refine forall_fin4 _ ?_ ?_ ?_ ?_ <;>
    (simp only [commA, commB, commC, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four];
     simp only [tauA, tauB, tauC]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
       Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp only [skew4]; ring)

private lemma tau_bracket_A_lo (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℚ) (b₁ c₁ b₂ c₂ : Fin 6 → ℚ)
    (i : Fin 4) (hi : i = 2 ∨ i = 3) (j : Fin 4) :
    let B₁ := skew4 b₁; let C₁ := skew4 c₁; let B₂ := skew4 b₂; let C₂ := skew4 c₂
    tauA (commA A₁ B₁ C₁ A₂ B₂ C₂) (commB A₁ B₁ A₂ B₂) (commC A₁ C₁ A₂ C₂) i j =
      commA (tauA A₁ B₁ C₁) (tauB A₁ B₁) (tauC A₁ C₁) (tauA A₂ B₂ C₂) (tauB A₂ B₂) (tauC A₂ C₂) i j := by
  rcases hi with rfl | rfl <;> revert j <;> refine forall_fin4 _ ?_ ?_ ?_ ?_ <;>
    (simp only [commA, commB, commC, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four];
     simp only [tauA, tauB, tauC]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
       Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp only [skew4]; ring)

private lemma tau_bracket_B (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℚ) (b₁ c₁ b₂ c₂ : Fin 6 → ℚ) :
    let B₁ := skew4 b₁; let C₁ := skew4 c₁; let B₂ := skew4 b₂; let C₂ := skew4 c₂
    tauB (commA A₁ B₁ C₁ A₂ B₂ C₂) (commB A₁ B₁ A₂ B₂) =
      commB (tauA A₁ B₁ C₁) (tauB A₁ B₁) (tauA A₂ B₂ C₂) (tauB A₂ B₂) := by
  refine skew_eq_of_lt (tauB_transpose _ _) (skew_comm_transpose _ _ _ _ (tauB_transpose _ _) (tauB_transpose _ _)).1 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [commA, commB, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_four]; simp only [tauA, tauB]; simp only [Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four];
     simp only [skew4]; ring)

private lemma tau_bracket_C (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℚ) (b₁ c₁ b₂ c₂ : Fin 6 → ℚ) :
    let B₁ := skew4 b₁; let C₁ := skew4 c₁; let B₂ := skew4 b₂; let C₂ := skew4 c₂
    tauC (commA A₁ B₁ C₁ A₂ B₂ C₂) (commC A₁ C₁ A₂ C₂) =
      commC (tauA A₁ B₁ C₁) (tauC A₁ C₁) (tauA A₂ B₂ C₂) (tauC A₂ C₂) := by
  refine skew_eq_of_lt (tauC_transpose _ _) (skew_comm_transpose _ _ _ _ (tauC_transpose _ _) (tauC_transpose _ _)).2 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [commA, commC, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_four]; simp only [tauA, tauC]; simp only [Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four];
     simp only [skew4]; ring)

private lemma fromBlocks_skew_comm (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 4) (Fin 4) ℚ)
    (hB₁ : B₁ᵀ = -B₁) (hC₁ : C₁ᵀ = -C₁) (hB₂ : B₂ᵀ = -B₂) (hC₂ : C₂ᵀ = -C₂) :
    Matrix.fromBlocks A₁ B₁ C₁ (-A₁ᵀ) * Matrix.fromBlocks A₂ B₂ C₂ (-A₂ᵀ) -
    Matrix.fromBlocks A₂ B₂ C₂ (-A₂ᵀ) * Matrix.fromBlocks A₁ B₁ C₁ (-A₁ᵀ) =
    Matrix.fromBlocks (commA A₁ B₁ C₁ A₂ B₂ C₂) (commB A₁ B₁ A₂ B₂) (commC A₁ C₁ A₂ C₂) (-(commA A₁ B₁ C₁ A₂ B₂ C₂)ᵀ) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [← sub_eq_add_neg]; congr 1
  simp only [commA, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul, hB₁, hC₁, hB₂, hC₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel

/-- Exact Lie-bracket preservation `τ([X, Y]) = [τ X, τ Y]` on `Orthogonal.typeD (Fin 4) ℚ`. -/
theorem d4TrialityMat_bracket {X Y : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ}
    (hX : X ∈ Orthogonal.typeD (Fin 4) ℚ) (hY : Y ∈ Orthogonal.typeD (Fin 4) ℚ) :
    d4TrialityMat (X * Y - Y * X) = d4TrialityMat X * d4TrialityMat Y - d4TrialityMat Y * d4TrialityMat X := by
  rw [typeD4_eq_fromBlocks hX, typeD4_eq_fromBlocks hY]
  have hB1 := skew4_transpose (blkBVec X); have hC1 := skew4_transpose (blkCVec X)
  have hB2 := skew4_transpose (blkBVec Y); have hC2 := skew4_transpose (blkCVec Y)
  have hA : tauA (commA (blkA X) (skew4 (blkBVec X)) (skew4 (blkCVec X)) (blkA Y) (skew4 (blkBVec Y)) (skew4 (blkCVec Y)))
      (commB (blkA X) (skew4 (blkBVec X)) (blkA Y) (skew4 (blkBVec Y))) (commC (blkA X) (skew4 (blkCVec X)) (blkA Y) (skew4 (blkCVec Y))) =
      commA (tauA (blkA X) (skew4 (blkBVec X)) (skew4 (blkCVec X))) (tauB (blkA X) (skew4 (blkBVec X))) (tauC (blkA X) (skew4 (blkCVec X)))
        (tauA (blkA Y) (skew4 (blkBVec Y)) (skew4 (blkCVec Y))) (tauB (blkA Y) (skew4 (blkBVec Y))) (tauC (blkA Y) (skew4 (blkCVec Y))) := by
    ext i j; revert i
    exact forall_fin4 _ (tau_bracket_A_hi _ _ _ _ _ _ 0 (Or.inl rfl) j) (tau_bracket_A_hi _ _ _ _ _ _ 1 (Or.inr rfl) j)
      (tau_bracket_A_lo _ _ _ _ _ _ 2 (Or.inl rfl) j) (tau_bracket_A_lo _ _ _ _ _ _ 3 (Or.inr rfl) j)
  rw [fromBlocks_skew_comm _ _ _ _ _ _ hB1 hC1 hB2 hC2,
      d4TrialityMat_fromBlocks _ _ _ _ (skew_comm_transpose _ _ _ _ hB1 hB2).1 (skew_comm_transpose _ _ _ _ hC1 hC2).2,
      d4TrialityMat_fromBlocks _ _ _ _ hB1 hC1, d4TrialityMat_fromBlocks _ _ _ _ hB2 hC2,
      fromBlocks_skew_comm _ _ _ _ _ _ (tauB_transpose _ _) (tauC_transpose _ _) (tauB_transpose _ _) (tauC_transpose _ _),
      hA, tau_bracket_B (blkA X) (blkA Y) (blkBVec X) (blkCVec X) (blkBVec Y) (blkCVec Y),
      tau_bracket_C (blkA X) (blkA Y) (blkBVec X) (blkCVec X) (blkBVec Y) (blkCVec Y)]

/-- **Explicit Order-3 `D₄` Triality Outer `LieEquiv`** directly on Mathlib's
`LieAlgebra.Orthogonal.typeD (Fin 4) ℚ`. -/
def d4TrialityAut : Orthogonal.typeD (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 4) ℚ where
  toFun X := ⟨d4TrialityMat X.val, d4TrialityMat_mem_typeD X.val⟩
  invFun X := ⟨d4TrialityMat (d4TrialityMat X.val), d4TrialityMat_mem_typeD _⟩
  map_add' X Y := Subtype.ext (d4TrialityMat_add X.val Y.val)
  map_smul' c X := Subtype.ext (d4TrialityMat_smul c X.val)
  map_lie' {X Y} := Subtype.ext (d4TrialityMat_bracket X.property Y.property)
  left_inv X := Subtype.ext (d4TrialityMat_cube X.property)
  right_inv X := Subtype.ext (d4TrialityMat_cube X.property)

@[simp] theorem d4TrialityAut_val (X : Orthogonal.typeD (Fin 4) ℚ) : (d4TrialityAut X).val = d4TrialityMat X.val := rfl

theorem d4TrialityAut_cube (X : Orthogonal.typeD (Fin 4) ℚ) : d4TrialityAut (d4TrialityAut (d4TrialityAut X)) = X :=
  Subtype.ext (d4TrialityMat_cube X.property)

/-- `d4TrialityAut` preserves the invariant quadratic trace form `Tr(X Y)`. -/
theorem d4TrialityAut_trace_mul (X Y : Orthogonal.typeD (Fin 4) ℚ) :
    Matrix.trace ((d4TrialityAut X).val * (d4TrialityAut Y).val) = Matrix.trace (X.val * Y.val) := by
  have hX := typeD4_eq_fromBlocks X.property; have hY := typeD4_eq_fromBlocks Y.property
  simp only [d4TrialityAut_val]
  conv_lhs => rw [hX, hY, d4TrialityMat_fromBlocks _ _ _ _ (skew4_transpose _) (skew4_transpose _), d4TrialityMat_fromBlocks _ _ _ _ (skew4_transpose _) (skew4_transpose _)]
  conv_rhs => rw [hX, hY]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [tauA, tauB, tauC, skew4, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]; ring

/-! ### 3. Order-2 Dynkin Reflection `σ` & Full `S₃` Triality Presentation -/

/-- Transposition `Sum.inl 3 ↔ Sum.inr 3`, preserving `Orthogonal.JD (Fin 4) ℚ` (`e₃ ↦ -e₃`). -/
def d4Swap3Equiv : Fin 4 ⊕ Fin 4 ≃ Fin 4 ⊕ Fin 4 where
  toFun | Sum.inl 3 => Sum.inr 3 | Sum.inr 3 => Sum.inl 3 | x => x
  invFun | Sum.inl 3 => Sum.inr 3 | Sum.inr 3 => Sum.inl 3 | x => x
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private lemma reindex_d4Swap3_JD :
    Matrix.reindexAlgEquiv ℚ ℚ d4Swap3Equiv (Orthogonal.JD (Fin 4) ℚ) = Orthogonal.JD (Fin 4) ℚ := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, d4Swap3Equiv, Orthogonal.JD, Matrix.fromBlocks]

/-- Order-2 Dynkin reflection `σ : D₄ ≃ₗ⁅ℚ⁆ D₄` swapping `α₃ ↔ α₄` and `8_s ↔ 8_c`. -/
noncomputable def d4Swap3Aut : Orthogonal.typeD (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 4) ℚ :=
  (skewAdjointMatricesLieSubalgebraEquivTranspose (Orthogonal.JD (Fin 4) ℚ)
    (Matrix.reindexAlgEquiv ℚ ℚ d4Swap3Equiv) (Matrix.transpose_reindex _ _)).trans <| LieEquiv.ofEq _ _ (by rw [reindex_d4Swap3_JD]; rfl)

theorem d4Swap3Aut_val (X : Orthogonal.typeD (Fin 4) ℚ) : (d4Swap3Aut X).val = Matrix.reindex d4Swap3Equiv d4Swap3Equiv X.val := rfl

theorem d4Swap3Aut_sq (X : Orthogonal.typeD (Fin 4) ℚ) : d4Swap3Aut (d4Swap3Aut X) = X := by
  apply Subtype.ext; ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [d4Swap3Aut_val, Matrix.reindex_apply, Matrix.submatrix_apply, d4Swap3Equiv]

/-- **Exact `S₃` Triality Presentation (`σ τ σ = τ²`)** on Mathlib's `Orthogonal.typeD (Fin 4) ℚ`. -/
theorem d4Triality_s3_relation (X : Orthogonal.typeD (Fin 4) ℚ) :
    d4Swap3Aut (d4TrialityAut (d4Swap3Aut X)) = d4TrialityAut (d4TrialityAut X) := by
  apply Subtype.ext; have hX := typeD4_eq_fromBlocks X.property
  simp only [d4Swap3Aut_val, d4TrialityAut_val]
  rw [hX, d4TrialityMat_fromBlocks _ _ _ _ (skew4_transpose _) (skew4_transpose _),
    d4TrialityMat_fromBlocks _ _ _ _ (tauB_transpose _ _) (tauC_transpose _ _)]
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, d4Swap3Equiv, d4TrialityMat, blkA, blkBVec, blkCVec, tauA, tauB, tauC, skew4] <;> ring

/-! ### 4. Concrete 14-Dimensional `G₂ = D₄^{τ}` Fixed-Point Lie Subalgebra -/

/-- The fixed-point Lie subalgebra `G₂ = {X ∈ D₄ | τ(X) = X} ⊂ Orthogonal.typeD (Fin 4) ℚ`. -/
def g2InsideD4 : LieSubalgebra ℚ (Orthogonal.typeD (Fin 4) ℚ) where
  carrier := {X | d4TrialityAut X = X}
  add_mem' {X Y} hX hY := by change d4TrialityAut (X + Y) = X + Y; rw [map_add, hX, hY]
  zero_mem' := map_zero d4TrialityAut
  smul_mem' c {X} hX := by change d4TrialityAut (c • X) = c • X; rw [map_smul, hX]
  lie_mem' {X Y} hX hY := by change d4TrialityAut ⁅X, Y⁆ = ⁅X, Y⁆; rw [d4TrialityAut.map_lie, hX, hY]

private def g2ParamA (v : Fin 14 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ
  | 0, 0 => v 0 + v 1 | 0, 1 => v 8   | 0, 2 => v 9  | 0, 3 => v 10
  | 1, 0 => v 11      | 1, 1 => v 0   | 1, 2 => v 2  | 1, 3 => -v 9
  | 2, 0 => v 12      | 2, 1 => v 3   | 2, 2 => v 1  | 2, 3 => v 8
  | 3, 0 => v 13      | 3, 1 => -v 12 | 3, 2 => v 11 | 3, 3 => 0

private def g2ParamBVec (v : Fin 14 → ℚ) : Fin 6 → ℚ
  | 0 => v 4 | 1 => v 5 | 2 => v 10 | 3 => v 10 | 4 => -v 9 | 5 => v 8

private def g2ParamCVec (v : Fin 14 → ℚ) : Fin 6 → ℚ
  | 0 => v 6 | 1 => v 7 | 2 => -v 13 | 3 => -v 13 | 4 => v 12 | 5 => -v 11

/-- Explicit 14-parameter linear embedding `ℚ¹⁴ → D₄` spanning `G₂ = D₄^{τ}`. -/
def g2ParamMat (v : Fin 14 → ℚ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ :=
  Matrix.fromBlocks (g2ParamA v) (skew4 (g2ParamBVec v)) (skew4 (g2ParamCVec v)) (-(g2ParamA v)ᵀ)

private lemma g2ParamMat_mem_typeD (v : Fin 14 → ℚ) : g2ParamMat v ∈ Orthogonal.typeD (Fin 4) ℚ := by
  rw [mem_typeD4_iff]
  refine ⟨fun i j => by simp [g2ParamMat], fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [g2ParamMat, skew4]
  · fin_cases i <;> fin_cases j <;> simp [g2ParamMat, skew4]

private lemma g2ParamMat_fixed (v : Fin 14 → ℚ) : d4TrialityMat (g2ParamMat v) = g2ParamMat v := by
  rw [g2ParamMat, d4TrialityMat_fromBlocks _ _ _ _ (skew4_transpose _) (skew4_transpose _)]
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [g2ParamA, g2ParamBVec, g2ParamCVec, tauA, tauB, tauC, skew4] <;> ring

/-- Coordinate extraction `g2InsideD4 → (Fin 14 → ℚ)` inverse to `g2ParamMat`. -/
def g2Coords (X : g2InsideD4) : Fin 14 → ℚ
  | 0  => X.val.val (Sum.inl 1) (Sum.inl 1) | 1  => X.val.val (Sum.inl 2) (Sum.inl 2)
  | 2  => X.val.val (Sum.inl 1) (Sum.inl 2) | 3  => X.val.val (Sum.inl 2) (Sum.inl 1)
  | 4  => X.val.val (Sum.inl 0) (Sum.inr 1) | 5  => X.val.val (Sum.inl 0) (Sum.inr 2)
  | 6  => X.val.val (Sum.inr 0) (Sum.inl 1) | 7  => X.val.val (Sum.inr 0) (Sum.inl 2)
  | 8  => X.val.val (Sum.inl 0) (Sum.inl 1) | 9  => X.val.val (Sum.inl 0) (Sum.inl 2)
  | 10 => X.val.val (Sum.inl 0) (Sum.inl 3) | 11 => X.val.val (Sum.inl 1) (Sum.inl 0)
  | 12 => X.val.val (Sum.inl 2) (Sum.inl 0) | 13 => X.val.val (Sum.inl 3) (Sum.inl 0)

/-- Explicit linear equivalence `g2InsideD4 ≃ₗ[ℚ] (Fin 14 → ℚ)`. -/
def g2EquivFin14 : g2InsideD4 ≃ₗ[ℚ] (Fin 14 → ℚ) where
  toFun := g2Coords
  invFun v := ⟨⟨g2ParamMat v, g2ParamMat_mem_typeD v⟩, Subtype.ext (g2ParamMat_fixed v)⟩
  map_add' _ _ := by funext k; fin_cases k <;> rfl
  map_smul' _ _ := by funext k; fin_cases k <;> rfl
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    have hE := fun x y => congrFun (congrFun (congrArg Subtype.val X.property) x) y
    have h00 := hE (Sum.inl 0) (Sum.inl 0); have h33 := hE (Sum.inl 3) (Sum.inl 3); have h01 := hE (Sum.inl 0) (Sum.inl 1)
    have h02 := hE (Sum.inl 0) (Sum.inl 2); have h03 := hE (Sum.inl 0) (Sum.inl 3); have h10 := hE (Sum.inl 1) (Sum.inl 0)
    have h13 := hE (Sum.inl 1) (Sum.inl 3); have h20 := hE (Sum.inl 2) (Sum.inl 0); have h23 := hE (Sum.inl 2) (Sum.inl 3)
    have h30 := hE (Sum.inl 3) (Sum.inl 0); have h31 := hE (Sum.inl 3) (Sum.inl 1); have h32 := hE (Sum.inl 3) (Sum.inl 2)
    have hb12 := hE (Sum.inl 1) (Sum.inr 2); have hc12 := hE (Sum.inr 1) (Sum.inl 2)
    simp [d4TrialityMat, blkA, blkBVec, blkCVec, tauA, tauB, tauC, skew4] at h00 h33 h01 h02 h03 h10 h13 h20 h23 h30 h31 h32 hb12 hc12
    rw [typeD4_eq_fromBlocks X.val.property]
    ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [g2ParamMat, g2ParamA, g2ParamBVec, g2ParamCVec, g2Coords, blkA, blkBVec, blkCVec, skew4] <;> linarith
  right_inv _ := by funext k; fin_cases k <;> rfl

/-- **Exact Dimension of `G₂ = D₄^{τ}`:** `Module.finrank ℚ g2InsideD4 = 14 = SimpleLieType.G2.dim`. -/
theorem g2InsideD4_finrank : Module.finrank ℚ g2InsideD4 = 14 := by
  rw [g2EquivFin14.finrank_eq, Module.finrank_fin_fun]

theorem g2InsideD4_finrank_eq_simpleLieData :
    Module.finrank ℚ g2InsideD4 = SimpleLieType.G2.dim := by rw [g2InsideD4_finrank]; rfl

/-! ### 5. Strict Outerness (`¬ ∃ P : GL`, `Tr(H⁴)` Obstruction) & `8_v → 8_s → 8_c` Orbit -/

/-- Cartan diagonal element `H(h) = diagonal (Sum.elim h (-h)) ∈ Orthogonal.typeD (Fin 4) ℚ`. -/
def d4CartanElem (h : Fin 4 → ℚ) : Orthogonal.typeD (Fin 4) ℚ :=
  ⟨Matrix.diagonal (Sum.elim h (-h)), by
    rw [mem_typeD4_iff]
    refine ⟨fun i j => ?_, fun i j => by simp, fun i j => by simp⟩
    by_cases hij : i = j <;> simp [hij, Ne.symm]⟩

/-- On the Cartan subalgebra, `d4TrialityAut` acts by `d4CartanTriality ∈ SO(4, ℚ)`. -/
theorem d4TrialityAut_cartan (h : Fin 4 → ℚ) :
    d4TrialityAut (d4CartanElem h) = d4CartanElem (d4CartanTriality *ᵥ h) := by
  apply Subtype.ext; ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [d4TrialityAut_val, d4CartanElem, d4CartanTriality, d4TrialityMat, blkA, blkBVec, blkCVec, tauA, tauB, tauC, skew4, dotProduct, Fin.sum_univ_four] <;> ring

/-- Highest-weight Cartan witnesses for `8_v`, `8_s`, and `8_c`. -/
def d4HVec : Orthogonal.typeD (Fin 4) ℚ := d4CartanElem ![1, 0, 0, 0]
def d4HSpinPlus : Orthogonal.typeD (Fin 4) ℚ := d4CartanElem ![1 / 2, 1 / 2, 1 / 2, -1 / 2]
def d4HSpinMinus : Orthogonal.typeD (Fin 4) ℚ := d4CartanElem ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- Exact cyclic permutation `8_v → 8_s → 8_c → 8_v` on Cartan highest-weight elements. -/
theorem d4TrialityAut_cycles_8v_8s_8c :
    d4TrialityAut d4HVec = d4HSpinPlus ∧ d4TrialityAut d4HSpinPlus = d4HSpinMinus ∧ d4TrialityAut d4HSpinMinus = d4HVec := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [d4HVec, d4HSpinPlus, d4HSpinMinus, d4TrialityAut_cartan]
    congr 1; funext i; fin_cases i <;> simp [d4CartanTriality, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

/-- `d4Swap3Aut` fixes `8_v` while exchanging the two spinor weights `8_s ↔ 8_c`. -/
theorem d4Swap3Aut_fixes_8v_swaps_8s_8c :
    d4Swap3Aut d4HVec = d4HVec ∧ d4Swap3Aut d4HSpinPlus = d4HSpinMinus ∧ d4Swap3Aut d4HSpinMinus = d4HSpinPlus := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Subtype.ext; ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [d4Swap3Aut_val, d4HVec, d4HSpinPlus, d4HSpinMinus, d4CartanElem, Matrix.reindex_apply, Matrix.submatrix_apply, d4Swap3Equiv] <;> norm_num

/-- Degree-4 `D₄` Cartan Pfaffian `∏ᵢ hᵢ = h₀ h₁ h₂ h₃`, distinguishing `8_s` (`-1/16`) from `8_c` (`+1/16`). -/
def d4CartanPfaffian (X : Orthogonal.typeD (Fin 4) ℚ) : ℚ := ∏ i : Fin 4, X.val (Sum.inl i) (Sum.inl i)

private lemma d4CartanElem_trace_pow (h : Fin 4 → ℚ) (n : ℕ) :
    Matrix.trace ((d4CartanElem h).val ^ n) = ∑ i : Fin 4, (h i ^ n + (-h i) ^ n) := by
  rw [d4CartanElem, Matrix.diagonal_pow]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- **Cyclic `8_v → 8_s → 8_c` Quartic-Trace & Pfaffian Invariant Separation:**
All three share `Tr(H²) = 2`; `Tr(H⁴)` separates `8_v` (`2`) from `8_s, 8_c` (`1/2`);
`d4CartanPfaffian` separates `8_s` (`-1/16`) from `8_c` (`+1/16`) and `8_v` (`0`). -/
theorem d4Triality_cycles_8v_8s_8c_quartic_invariant :
    Matrix.trace (d4HVec.val ^ 2) = 2 ∧ Matrix.trace (d4HSpinPlus.val ^ 2) = 2 ∧
    Matrix.trace (d4HSpinMinus.val ^ 2) = 2 ∧ Matrix.trace (d4HVec.val ^ 4) = 2 ∧
    Matrix.trace (d4HSpinPlus.val ^ 4) = 1 / 2 ∧ Matrix.trace (d4HSpinMinus.val ^ 4) = 1 / 2 ∧
    d4CartanPfaffian d4HVec = 0 ∧ d4CartanPfaffian d4HSpinPlus = -1 / 16 ∧
    d4CartanPfaffian d4HSpinMinus = 1 / 16 ∧
    d4HVec ≠ d4HSpinPlus ∧ d4HSpinPlus ≠ d4HSpinMinus ∧ d4HSpinMinus ≠ d4HVec := by
  have ht2v : Matrix.trace (d4HVec.val ^ 2) = 2 := by rw [d4HVec, d4CartanElem_trace_pow]; simp [Fin.sum_univ_four]; norm_num
  have ht2s : Matrix.trace (d4HSpinPlus.val ^ 2) = 2 := by rw [d4HSpinPlus, d4CartanElem_trace_pow]; simp [Fin.sum_univ_four]; norm_num
  have ht2c : Matrix.trace (d4HSpinMinus.val ^ 2) = 2 := by rw [d4HSpinMinus, d4CartanElem_trace_pow]; simp [Fin.sum_univ_four]; norm_num
  have ht4v : Matrix.trace (d4HVec.val ^ 4) = 2 := by rw [d4HVec, d4CartanElem_trace_pow]; simp [Fin.sum_univ_four]; norm_num
  have ht4s : Matrix.trace (d4HSpinPlus.val ^ 4) = 1 / 2 := by rw [d4HSpinPlus, d4CartanElem_trace_pow]; simp [Fin.sum_univ_four]; norm_num
  have ht4c : Matrix.trace (d4HSpinMinus.val ^ 4) = 1 / 2 := by rw [d4HSpinMinus, d4CartanElem_trace_pow]; simp [Fin.sum_univ_four]; norm_num
  have hpv : d4CartanPfaffian d4HVec = 0 := by simp [d4CartanPfaffian, d4HVec, d4CartanElem, Fin.prod_univ_four]
  have hps : d4CartanPfaffian d4HSpinPlus = -1 / 16 := by simp [d4CartanPfaffian, d4HSpinPlus, d4CartanElem, Fin.prod_univ_four]; norm_num
  have hpc : d4CartanPfaffian d4HSpinMinus = 1 / 16 := by simp [d4CartanPfaffian, d4HSpinMinus, d4CartanElem, Fin.prod_univ_four]; norm_num
  refine ⟨ht2v, ht2s, ht2c, ht4v, ht4s, ht4c, hpv, hps, hpc, ?_, ?_, ?_⟩
  · intro h; rw [h, ht4s] at ht4v; norm_num at ht4v
  · intro h; rw [h, hpc] at hps; norm_num at hps
  · intro h; rw [h, ht4v] at ht4c; norm_num at ht4c

/-- **Strict Outerness of `D₄` Triality (`¬ ∃ P : GL`):**
`d4TrialityAut` cannot be implemented as conjugation `X ↦ P X P⁻¹` by ANY `P : GL (Fin 4 ⊕ Fin 4) ℚ`,
since conjugation preserves `Tr(X⁴)` while `Tr((τ H_vec)⁴) = 1/2 ≠ 2 = Tr(H_vec⁴)`. -/
theorem d4TrialityAut_not_matrix_conj :
    ¬ ∃ P : GL (Fin 4 ⊕ Fin 4) ℚ, ∀ X : Orthogonal.typeD (Fin 4) ℚ,
      (d4TrialityAut X).val = P.val * X.val * P⁻¹.val := by
  rintro ⟨P, hP⟩
  have hInv : P⁻¹.val * P.val = 1 := Units.inv_mul P
  have hPow : (P.val * d4HVec.val * P⁻¹.val) ^ 4 = P.val * d4HVec.val ^ 4 * P⁻¹.val := by
    calc (P.val * d4HVec.val * P⁻¹.val) ^ 4
        = P.val * d4HVec.val * (P⁻¹.val * P.val) * d4HVec.val * (P⁻¹.val * P.val) * d4HVec.val *
            (P⁻¹.val * P.val) * d4HVec.val * P⁻¹.val := by simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      _ = P.val * d4HVec.val ^ 4 * P⁻¹.val := by simp only [hInv, Matrix.mul_one, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  have hTr : Matrix.trace ((d4TrialityAut d4HVec).val ^ 4) = Matrix.trace (d4HVec.val ^ 4) := by
    rw [hP d4HVec, hPow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  rw [d4TrialityAut_cycles_8v_8s_8c.1, d4Triality_cycles_8v_8s_8c_quartic_invariant.2.2.2.2.1,
      d4Triality_cycles_8v_8s_8c_quartic_invariant.2.2.2.1] at hTr; norm_num at hTr

/-- Combined outerness and order-3 certification of `d4TrialityAut`. -/
theorem d4TrialityAut_not_inner_via_weights :
    (∀ X, d4TrialityAut (d4TrialityAut (d4TrialityAut X)) = X) ∧ d4TrialityAut ≠ LieEquiv.refl ∧
    (¬ ∃ P : GL (Fin 4 ⊕ Fin 4) ℚ, ∀ X : Orthogonal.typeD (Fin 4) ℚ, (d4TrialityAut X).val = P.val * X.val * P⁻¹.val) := by
  refine ⟨d4TrialityAut_cube, ?_, d4TrialityAut_not_matrix_conj⟩
  intro h; have hV := congrArg (fun e : Orthogonal.typeD (Fin 4) ℚ ≃ₗ⁅ℚ⁆ Orthogonal.typeD (Fin 4) ℚ => e d4HVec) h
  rw [d4TrialityAut_cycles_8v_8s_8c.1] at hV; exact d4Triality_cycles_8v_8s_8c_quartic_invariant.2.2.2.2.2.2.2.2.2.1 hV.symm

end EverythingIsALie.Lie.Algebras