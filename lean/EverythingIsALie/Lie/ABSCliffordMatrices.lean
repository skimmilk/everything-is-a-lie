/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Explicit Real Clifford Algebra Representations `Cl_{0, k}` and Kronecker Periodicity

Constructs concrete real matrix representations of `Cl_{0, k}` (`e_i e_j + e_j e_i = -2 δ_{ij} I`):
1. Explicit real matrix realizations of `Cl_{0, 1}` (`2 × 2`, realizing `ℂ`), `Cl_{0, 2}` (`4 × 4`,
   realizing `ℍ`), `Cl_{0, 3}` (both the `4 × 4` irrep and faithful `8 × 8` block-diagonal
   realization of `ℍ ⊕ ℍ`), `Cl_{0, 4}` (`8 × 8`, realizing `M₂(ℍ)`), `Cl_{0, 7}` (`8 × 8` via
   commuting left/right quaternion actions `ℍ_L, ℍ_R`), and `Cl_{0, 8}` (`16 × 16`, realizing
   `M₁₆(ℝ)` with explicit volume element `ω₈ = e₀ ⋯ e₇` satisfying `ω₈² = +I₁₆`).
2. Graded and ungraded Kronecker periodicity (`Cl_{0, k}` in dim `d` yields `Cl_{0, k+8}` in
   dim `16 * d`).
3. Radon–Hurwitz minimal irreducible real representation dimensions `a_k`
   (`1, 2, 4, 4, 8, 8, 8, 8`, `a_{k+8} = 16 * a_k`), witnessed by explicit real matrix
   representations `minimalCliffordRep k` for every `k : ℕ`.
-/

namespace EverythingIsALie.Lie.ABSCliffordMatrices

open scoped Matrix

/-! ### 1. Real Clifford Algebra Relations, Kronecker Product & 2×2 Generators -/

/-- Real Clifford algebra relation `Cl_{0, k}`: `e_i² = -I` and `e_i e_j + e_j e_i = 0` (`i ≠ j`). -/
def CliffordRel (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin k → Matrix ι ι ℝ) : Prop :=
  (∀ i, e i * e i = -(1 : Matrix ι ι ℝ)) ∧ (∀ i j, i ≠ j → e i * e j + e j * e i = 0)

/-- Equivalent anticommutator form: `e_i e_j + e_j e_i = -2 δ_{ij} I`. -/
theorem cliffordRel_iff_anticomm (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin k → Matrix ι ι ℝ) :
    CliffordRel k e ↔
      ∀ i j, e i * e j + e j * e i = if i = j then (-2 : ℝ) • (1 : Matrix ι ι ℝ) else 0 := by
  constructor
  · rintro ⟨hsq, hanti⟩ i j
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, hsq i]; ext a b; simp; ring
    · rw [if_neg hij]; exact hanti i j hij
  · intro h; refine ⟨fun i => ?_, fun i j hij => by simpa [hij] using h i j⟩
    have hi := h i i; rw [if_pos rfl] at hi
    ext a b; have hab := congrFun (congrFun hi a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at hab ⊢; linarith

/-- Concrete ungraded real matrix representation of `Cl_{0, k}`. -/
structure CliffordRep (k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  gen : Fin k → Matrix ι ι ℝ
  rel : CliffordRel k gen

/-- Concrete `ℤ₂`-graded real matrix representation of `Cl_{0, k}` with chirality `γ² = +I`. -/
structure GradedCliffordRep (k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    extends CliffordRep k ι where
  chirality : Matrix ι ι ℝ
  chirality_sq : chirality * chirality = 1
  chirality_anticomm : ∀ i, chirality * gen i + gen i * chirality = 0

/-- Real matrix Kronecker product `kron A B` on `α × β`. -/
def kron {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) : Matrix (α × β) (α × β) ℝ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul {α β : Type*} [Fintype α] [Fintype β]
    (A₁ A₂ : Matrix α α ℝ) (B₁ B₂ : Matrix β β ℝ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k₂ _ => by ring

lemma kron_one_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    kron (1 : Matrix α α ℝ) (1 : Matrix β β ℝ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [kron, Matrix.one_apply, h1, h2]
private lemma kron_neg {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    kron A (-B) = -kron A B := by ext ⟨_, _⟩ ⟨_, _⟩; simp [kron]
private lemma neg_kron {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    kron (-A) B = -kron A B := by ext ⟨_, _⟩ ⟨_, _⟩; simp [kron]
private lemma add_kron {α β : Type*} (A₁ A₂ : Matrix α α ℝ) (B : Matrix β β ℝ) :
    kron (A₁ + A₂) B = kron A₁ B + kron A₂ B := by ext ⟨_, _⟩ ⟨_, _⟩; simp [kron, add_mul]
private lemma kron_add {α β : Type*} (A : Matrix α α ℝ) (B₁ B₂ : Matrix β β ℝ) :
    kron A (B₁ + B₂) = kron A B₁ + kron A B₂ := by ext ⟨_, _⟩ ⟨_, _⟩; simp [kron, mul_add]
private lemma zero_kron {α β : Type*} (B : Matrix β β ℝ) :
    kron (0 : Matrix α α ℝ) B = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp [kron]
private lemma kron_zero {α β : Type*} (A : Matrix α α ℝ) :
    kron A (0 : Matrix β β ℝ) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp [kron]

private lemma kron_anti_left {α β : Type*} [Fintype α] [Fintype β]
    {A₁ A₂ : Matrix α α ℝ} {B₁ B₂ : Matrix β β ℝ}
    (hA : A₁ * A₂ + A₂ * A₁ = 0) (hB : B₁ * B₂ = B₂ * B₁) :
    kron A₁ B₁ * kron A₂ B₂ + kron A₂ B₂ * kron A₁ B₁ = 0 := by
  rw [kron_mul, kron_mul, hB, ← add_kron, hA, zero_kron]
private lemma kron_anti_right {α β : Type*} [Fintype α] [Fintype β]
    {A₁ A₂ : Matrix α α ℝ} {B₁ B₂ : Matrix β β ℝ}
    (hA : A₁ * A₂ = A₂ * A₁) (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    kron A₁ B₁ * kron A₂ B₂ + kron A₂ B₂ * kron A₁ B₁ = 0 := by
  rw [kron_mul, kron_mul, hA, ← kron_add, hB, kron_zero]
private lemma kron_comm_of_anti {α β : Type*} [Fintype α] [Fintype β]
    {A₁ A₂ : Matrix α α ℝ} {B₁ B₂ : Matrix β β ℝ}
    (hA : A₁ * A₂ + A₂ * A₁ = 0) (hB : B₁ * B₂ + B₂ * B₁ = 0) :
    kron A₁ B₁ * kron A₂ B₂ = kron A₂ B₂ * kron A₁ B₁ := by
  rw [kron_mul, kron_mul, eq_neg_of_add_eq_zero_left hA, eq_neg_of_add_eq_zero_left hB,
    neg_kron, kron_neg, neg_neg]

/-- Basic `2 × 2` real Pauli-type matrices generating all real Clifford representations. -/
def matX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def matZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def matJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private lemma matX_sq : matX * matX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matZ_sq : matZ * matZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matZ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matJ_sq : matJ * matJ = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matJ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matX_mul_matZ : matX * matZ = matJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matZ, matJ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matZ_mul_matX : matZ * matX = -matJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matZ, matJ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matX_mul_matJ : matX * matJ = matZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matZ, matJ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matJ_mul_matX : matJ * matX = -matZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matZ, matJ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matZ_mul_matJ : matZ * matJ = -matX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matZ, matJ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matJ_mul_matZ : matJ * matZ = matX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matZ, matJ, Matrix.mul_apply, Fin.sum_univ_two]
private lemma matXZ_anti : matX * matZ + matZ * matX = 0 := by rw [matX_mul_matZ, matZ_mul_matX, add_neg_cancel]
private lemma matXJ_anti : matX * matJ + matJ * matX = 0 := by rw [matX_mul_matJ, matJ_mul_matX, add_neg_cancel]
private lemma matZJ_anti : matZ * matJ + matJ * matZ = 0 := by rw [matZ_mul_matJ, matJ_mul_matZ, neg_add_cancel]

/-! ### 2. Explicit Realizations of `Cl_{0, 1}`, `Cl_{0, 2}`, `Cl_{0, 3}`, `Cl_{0, 4}`, `Cl_{0, 7}`, `Cl_{0, 8}` -/

/-- `Cl_{0, 1} ≅ ℂ` as `2 × 2` real matrices with generator `J` and chirality `Z`. -/
def cl01GradedRep : GradedCliffordRep 1 (Fin 2) where
  gen _ := matJ
  rel := ⟨fun _ => matJ_sq, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  chirality := matZ
  chirality_sq := matZ_sq
  chirality_anticomm _ := matZJ_anti

abbrev Cl4Idx := Fin 2 × Fin 2
abbrev Cl8BlockIdx := Fin 2 × Cl4Idx
abbrev Cl16Idx := Fin 2 × Cl8BlockIdx

/-- Commuting left and right quaternion actions `ℍ_L` and `ℍ_R` on `ℝ⁴` (`4 × 4` real matrices). -/
def quatL : Fin 3 → Matrix Cl4Idx Cl4Idx ℝ
  | ⟨0, _⟩ => kron matJ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | ⟨1, _⟩ => kron matX matJ
  | ⟨2, _⟩ => kron matZ matJ

def quatR : Fin 3 → Matrix Cl4Idx Cl4Idx ℝ
  | ⟨0, _⟩ => kron (1 : Matrix (Fin 2) (Fin 2) ℝ) matJ
  | ⟨1, _⟩ => kron matJ matX
  | ⟨2, _⟩ => kron matJ matZ

private lemma quatL_rel : CliffordRel 3 quatL := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [quatL, kron_mul, matJ_sq, matX_sq, matZ_sq, kron_one_one, neg_kron, kron_neg]
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp only [quatL]
    · exact kron_anti_left (by rw [add_comm]; exact matXJ_anti) (by simp)
    · exact kron_anti_left (by rw [add_comm]; exact matZJ_anti) (by simp)
    · exact kron_anti_left matXJ_anti (by simp)
    · exact kron_anti_left matXZ_anti rfl
    · exact kron_anti_left matZJ_anti (by simp)
    · exact kron_anti_left (by rw [add_comm]; exact matXZ_anti) rfl

private lemma quatR_rel : CliffordRel 3 quatR := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [quatR, kron_mul, matJ_sq, matX_sq, matZ_sq, kron_one_one, neg_kron, kron_neg]
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp only [quatR]
    · exact kron_anti_right (by simp) (by rw [add_comm]; exact matXJ_anti)
    · exact kron_anti_right (by simp) (by rw [add_comm]; exact matZJ_anti)
    · exact kron_anti_right (by simp) matXJ_anti
    · exact kron_anti_right rfl matXZ_anti
    · exact kron_anti_right (by simp) matZJ_anti
    · exact kron_anti_right rfl (by rw [add_comm]; exact matXZ_anti)

private lemma quatL_comm_quatR (i j : Fin 3) : quatL i * quatR j = quatR j * quatL i := by
  fin_cases i <;> fin_cases j <;> simp only [quatL, quatR]
  · simp [kron_mul]
  · simp [kron_mul]
  · simp [kron_mul]
  · simp [kron_mul]
  · exact kron_comm_of_anti matXJ_anti (by rw [add_comm]; exact matXJ_anti)
  · exact kron_comm_of_anti matXJ_anti (by rw [add_comm]; exact matZJ_anti)
  · simp [kron_mul]
  · exact kron_comm_of_anti matZJ_anti (by rw [add_comm]; exact matXJ_anti)
  · exact kron_comm_of_anti matZJ_anti (by rw [add_comm]; exact matZJ_anti)

private lemma quatL_vol : quatL 0 * quatL 1 * quatL 2 = 1 := by
  simp only [quatL, kron_mul, Matrix.one_mul, Matrix.mul_assoc,
    matX_mul_matZ, matJ_sq, neg_kron, kron_neg, neg_neg, kron_one_one]

private lemma quatR_vol : quatR 0 * quatR 1 * quatR 2 = 1 := by
  simp only [quatR, kron_mul, Matrix.one_mul, Matrix.mul_assoc,
    matX_mul_matZ, matJ_sq, neg_kron, kron_neg, neg_neg, kron_one_one]

/-- `Cl_{0, 2} ≅ ℍ` as `4 × 4` real matrices with chirality `Z ⊗ I₂`. -/
def cl02GradedRep : GradedCliffordRep 2 Cl4Idx where
  gen i := quatL ⟨i.1, by omega⟩
  rel := ⟨fun i => quatL_rel.1 ⟨i.1, by omega⟩,
    fun i j hij => quatL_rel.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hij (Fin.ext (by simpa using h)))⟩
  chirality := kron matZ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  chirality_sq := by rw [kron_mul, matZ_sq, Matrix.one_mul, kron_one_one]
  chirality_anticomm i := by
    fin_cases i <;> simp only [quatL]
    · exact kron_anti_left matZJ_anti (by simp)
    · exact kron_anti_left (by rw [add_comm]; exact matXZ_anti) (by simp)

/-- `Cl_{0, 3}` irreducible `4 × 4` rep (`ℍ`, `ω₃ = +I₄`) and faithful `8 × 8` rep (`ℍ ⊕ ℍ`). -/
def cl03Irrep : CliffordRep 3 Cl4Idx := ⟨quatL, quatL_rel⟩

def cl03FaithfulRep : CliffordRep 3 Cl8BlockIdx where
  gen i := kron matZ (quatL i)
  rel := ⟨fun i => by rw [kron_mul, matZ_sq, quatL_rel.1 i, kron_neg, kron_one_one],
    fun i j hij => kron_anti_right rfl (quatL_rel.2 i j hij)⟩

theorem cl03Faithful_vol :
    cl03FaithfulRep.gen 0 * cl03FaithfulRep.gen 1 * cl03FaithfulRep.gen 2 =
      kron matZ (1 : Matrix Cl4Idx Cl4Idx ℝ) := by
  simp only [cl03FaithfulRep, kron_mul, matZ_sq, Matrix.one_mul, quatL_vol]

/-- `Cl_{0, 4} ≅ M₂(ℍ)` as `8 × 8` real matrices with chirality `X ⊗ I₄`. -/
def cl04Gen (i : Fin 4) : Matrix Cl8BlockIdx Cl8BlockIdx ℝ :=
  if h : i.1 < 3 then kron matZ (quatL ⟨i.1, h⟩) else kron matJ (1 : Matrix Cl4Idx Cl4Idx ℝ)

def cl04GradedRep : GradedCliffordRep 4 Cl8BlockIdx where
  gen := cl04Gen
  rel := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases hi : i.1 < 3
      · simp only [cl04Gen, hi, ↓reduceDIte, kron_mul, matZ_sq, quatL_rel.1, kron_neg, kron_one_one]
      · simp only [cl04Gen, hi, ↓reduceDIte, kron_mul, matJ_sq, Matrix.one_mul, neg_kron, kron_one_one]
    · by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
      · simp only [cl04Gen, hi, hj, ↓reduceDIte]
        exact kron_anti_right rfl (quatL_rel.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using h))))
      · simp only [cl04Gen, hi, hj, ↓reduceDIte]; exact kron_anti_left matZJ_anti (by simp)
      · simp only [cl04Gen, hi, hj, ↓reduceDIte]; exact kron_anti_left (by rw [add_comm]; exact matZJ_anti) (by simp)
      · exact absurd (Fin.ext (by omega)) hij
  chirality := kron matX (1 : Matrix Cl4Idx Cl4Idx ℝ)
  chirality_sq := by rw [kron_mul, matX_sq, Matrix.one_mul, kron_one_one]
  chirality_anticomm i := by
    by_cases hi : i.1 < 3
    · simp only [cl04Gen, hi, ↓reduceDIte]; exact kron_anti_left matXZ_anti (by simp)
    · simp only [cl04Gen, hi, ↓reduceDIte]; exact kron_anti_left matXJ_anti (by simp)

theorem cl04_vol_sq :
    let ω := cl04Gen 0 * cl04Gen 1 * cl04Gen 2 * cl04Gen 3
    ω = -kron matX (1 : Matrix Cl4Idx Cl4Idx ℝ) ∧ ω * ω = 1 := by
  have e0 : cl04Gen 0 = kron matZ (quatL 0) := by simp [cl04Gen]
  have e1 : cl04Gen 1 = kron matZ (quatL 1) := by simp [cl04Gen]
  have e2 : cl04Gen 2 = kron matZ (quatL 2) := by simp [cl04Gen]
  have e3 : cl04Gen 3 = kron matJ (1 : Matrix Cl4Idx Cl4Idx ℝ) := by simp [cl04Gen]
  have hω : cl04Gen 0 * cl04Gen 1 * cl04Gen 2 * cl04Gen 3 =
      -kron matX (1 : Matrix Cl4Idx Cl4Idx ℝ) := by
    rw [e0, e1, e2, e3]
    simp only [kron_mul, matZ_sq, Matrix.one_mul, Matrix.mul_one, matZ_mul_matJ, quatL_vol, neg_kron]
  exact ⟨hω, by rw [hω, neg_mul_neg, kron_mul, matX_sq, Matrix.one_mul, kron_one_one]⟩

/-- `Cl_{0, 7}` irreducible `8 × 8` real matrix representation via `ℍ_L` and `ℍ_R`. -/
def cl07Gen (i : Fin 7) : Matrix Cl8BlockIdx Cl8BlockIdx ℝ :=
  if h0 : i.1 = 0 then kron matJ (1 : Matrix Cl4Idx Cl4Idx ℝ)
  else if h3 : i.1 < 4 then kron matX (quatL ⟨i.1 - 1, by omega⟩)
  else kron matZ (quatR ⟨i.1 - 4, by omega⟩)

def cl07Rep : CliffordRep 7 Cl8BlockIdx where
  gen := cl07Gen
  rel := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases h0 : i.1 = 0
      · simp only [cl07Gen, h0, ↓reduceDIte, kron_mul, matJ_sq, Matrix.one_mul, neg_kron, kron_one_one]
      · by_cases h3 : i.1 < 4
        · simp only [cl07Gen, h0, h3, ↓reduceDIte, kron_mul, matX_sq, quatL_rel.1, kron_neg, kron_one_one]
        · simp only [cl07Gen, h0, h3, ↓reduceDIte, kron_mul, matZ_sq, quatR_rel.1, kron_neg, kron_one_one]
    · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact absurd (Fin.ext (by omega)) hij
      · by_cases hj3 : j.1 < 4
        · simp only [cl07Gen, hi0, hj0, hj3, ↓reduceDIte]
          exact kron_anti_left (by rw [add_comm]; exact matXJ_anti) (by simp)
        · simp only [cl07Gen, hi0, hj0, hj3, ↓reduceDIte]
          exact kron_anti_left (by rw [add_comm]; exact matZJ_anti) (by simp)
      · by_cases hi3 : i.1 < 4
        · simp only [cl07Gen, hi0, hj0, hi3, ↓reduceDIte]; exact kron_anti_left matXJ_anti (by simp)
        · simp only [cl07Gen, hi0, hj0, hi3, ↓reduceDIte]; exact kron_anti_left matZJ_anti (by simp)
      · by_cases hi3 : i.1 < 4 <;> by_cases hj3 : j.1 < 4
        · simp only [cl07Gen, hi0, hj0, hi3, hj3, ↓reduceDIte]
          exact kron_anti_right rfl (quatL_rel.2 _ _ (fun h => hij (Fin.ext (by simp at h; omega))))
        · simp only [cl07Gen, hi0, hj0, hi3, hj3, ↓reduceDIte]
          exact kron_anti_left matXZ_anti (quatL_comm_quatR _ _)
        · simp only [cl07Gen, hi0, hj0, hi3, hj3, ↓reduceDIte]
          exact kron_anti_left (by rw [add_comm]; exact matXZ_anti) (quatL_comm_quatR _ _).symm
        · simp only [cl07Gen, hi0, hj0, hi3, hj3, ↓reduceDIte]
          exact kron_anti_right rfl (quatR_rel.2 _ _ (fun h => hij (Fin.ext (by simp at h; omega))))

private lemma cl07Gen_sq (i : Fin 7) : cl07Gen i * cl07Gen i = -1 := cl07Rep.rel.1 i

private lemma cl07_vol :
    cl07Gen 0 * cl07Gen 1 * cl07Gen 2 * cl07Gen 3 * cl07Gen 4 * cl07Gen 5 * cl07Gen 6 = -1 := by
  have h1 : matJ * matX * matX * matX * matZ * matZ * matZ = -1 := by
    calc matJ * matX * matX * matX * matZ * matZ * matZ
        = matJ * (matX * matX) * matX * (matZ * matZ) * matZ := by simp only [Matrix.mul_assoc]
      _ = matJ * (matX * matZ) := by rw [matX_sq, matZ_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = -1 := by rw [matX_mul_matZ, matJ_sq]
  have h2 : (1 : Matrix Cl4Idx Cl4Idx ℝ) * quatL 0 * quatL 1 * quatL 2 * quatR 0 * quatR 1 * quatR 2 = 1 := by
    calc (1 : Matrix Cl4Idx Cl4Idx ℝ) * quatL 0 * quatL 1 * quatL 2 * quatR 0 * quatR 1 * quatR 2
        = (quatL 0 * quatL 1 * quatL 2) * (quatR 0 * quatR 1 * quatR 2) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [quatL_vol, quatR_vol, Matrix.one_mul]
  have e0 : cl07Gen 0 = kron matJ (1 : Matrix Cl4Idx Cl4Idx ℝ) := by simp [cl07Gen]
  have e1 : cl07Gen 1 = kron matX (quatL 0) := by simp [cl07Gen]
  have e2 : cl07Gen 2 = kron matX (quatL 1) := by simp [cl07Gen]
  have e3 : cl07Gen 3 = kron matX (quatL 2) := by simp [cl07Gen]
  have e4 : cl07Gen 4 = kron matZ (quatR 0) := by simp [cl07Gen]
  have e5 : cl07Gen 5 = kron matZ (quatR 1) := by simp [cl07Gen]
  have e6 : cl07Gen 6 = kron matZ (quatR 2) := by simp [cl07Gen]
  rw [e0, e1, e2, e3, e4, e5, e6]; simp only [kron_mul]; rw [h1, h2, neg_kron, kron_one_one]

/-- `Cl_{0, 8} ≅ M₁₆(ℝ)` explicit `16 × 16` real matrix generators `e₀, …, e₇`. -/
def cl08Gen (j : Fin 8) : Matrix Cl16Idx Cl16Idx ℝ :=
  if h : j.1 < 7 then kron matX (cl07Gen ⟨j.1, h⟩) else kron matJ (1 : Matrix Cl8BlockIdx Cl8BlockIdx ℝ)

/-- Volume element `ω₈ = e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇` of `Cl_{0, 8}`. -/
def cl08Vol : Matrix Cl16Idx Cl16Idx ℝ :=
  cl08Gen 0 * cl08Gen 1 * cl08Gen 2 * cl08Gen 3 * cl08Gen 4 * cl08Gen 5 * cl08Gen 6 * cl08Gen 7

theorem cl08Vol_eq : cl08Vol = -kron matZ (1 : Matrix Cl8BlockIdx Cl8BlockIdx ℝ) := by
  have hX7J : matX * matX * matX * matX * matX * matX * matX * matJ = matZ := by
    calc matX * matX * matX * matX * matX * matX * matX * matJ
        = (matX * matX) * (matX * matX) * (matX * matX) * (matX * matJ) := by simp only [Matrix.mul_assoc]
      _ = matZ := by rw [matX_sq, matX_mul_matJ]; simp only [Matrix.one_mul]
  have g0 : cl08Gen 0 = kron matX (cl07Gen 0) := by simp [cl08Gen]
  have g1 : cl08Gen 1 = kron matX (cl07Gen 1) := by simp [cl08Gen]
  have g2 : cl08Gen 2 = kron matX (cl07Gen 2) := by simp [cl08Gen]
  have g3 : cl08Gen 3 = kron matX (cl07Gen 3) := by simp [cl08Gen]
  have g4 : cl08Gen 4 = kron matX (cl07Gen 4) := by simp [cl08Gen]
  have g5 : cl08Gen 5 = kron matX (cl07Gen 5) := by simp [cl08Gen]
  have g6 : cl08Gen 6 = kron matX (cl07Gen 6) := by simp [cl08Gen]
  have g7 : cl08Gen 7 = kron matJ (1 : Matrix Cl8BlockIdx Cl8BlockIdx ℝ) := by simp [cl08Gen]
  unfold cl08Vol; rw [g0, g1, g2, g3, g4, g5, g6, g7]
  simp only [kron_mul]; rw [hX7J, cl07_vol, Matrix.neg_mul, Matrix.one_mul, kron_neg]

/-- `Cl_{0, 8}` graded `16 × 16` real matrix representation with `ω₈² = +I₁₆`. -/
def cl08GradedRep : GradedCliffordRep 8 Cl16Idx where
  gen := cl08Gen
  rel := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases hi : i.1 < 7
      · simp only [cl08Gen, hi, ↓reduceDIte, kron_mul, matX_sq, cl07Gen_sq, kron_neg, kron_one_one]
      · simp only [cl08Gen, hi, ↓reduceDIte, kron_mul, matJ_sq, Matrix.one_mul, neg_kron, kron_one_one]
    · by_cases hi : i.1 < 7 <;> by_cases hj : j.1 < 7
      · simp only [cl08Gen, hi, hj, ↓reduceDIte]
        exact kron_anti_right rfl (cl07Rep.rel.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using h))))
      · simp only [cl08Gen, hi, hj, ↓reduceDIte]; exact kron_anti_left matXJ_anti (by simp)
      · simp only [cl08Gen, hi, hj, ↓reduceDIte]; exact kron_anti_left (by rw [add_comm]; exact matXJ_anti) (by simp)
      · exact absurd (Fin.ext (by omega)) hij
  chirality := cl08Vol
  chirality_sq := by rw [cl08Vol_eq, neg_mul_neg, kron_mul, matZ_sq, Matrix.one_mul, kron_one_one]
  chirality_anticomm j := by
    rw [cl08Vol_eq]
    by_cases hj : j.1 < 7
    · simp only [cl08Gen, hj, ↓reduceDIte, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, neg_eq_zero]
      exact kron_anti_left (by rw [add_comm]; exact matXZ_anti) (by simp)
    · simp only [cl08Gen, hj, ↓reduceDIte, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, neg_eq_zero]
      exact kron_anti_left matZJ_anti (by simp)

theorem cl08Gen_sq (j : Fin 8) : cl08Gen j * cl08Gen j = -1 := cl08GradedRep.rel.1 j
theorem cl08Vol_sq : cl08Vol * cl08Vol = 1 := cl08GradedRep.chirality_sq

/-! ### 3. Kronecker Periodicity & Radon–Hurwitz Minimal Real Dimensions -/

/-- **Graded Kronecker Periodicity:** `Cl_{0, k}` in dim `d` extends to `Cl_{0, k+8}` in dim `16 * d`
via `e_i ⊗ I₁₆` (`i < k`), `γ ⊗ E_j` (`j < 8`), and chirality `γ ⊗ ω₈`. -/
def gradedKroneckerPeriod8 {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : GradedCliffordRep k ι) : GradedCliffordRep (k + 8) (ι × Cl16Idx) where
  gen m :=
    if h : m.1 < k then kron (R.gen ⟨m.1, h⟩) (1 : Matrix Cl16Idx Cl16Idx ℝ)
    else kron R.chirality (cl08Gen ⟨m.1 - k, by omega⟩)
  rel := by
    refine ⟨fun m => ?_, fun m n hmn => ?_⟩
    · by_cases hm : m.1 < k
      · simp only [hm, ↓reduceDIte, kron_mul, R.rel.1 ⟨m.1, hm⟩, Matrix.one_mul, neg_kron, kron_one_one]
      · simp only [hm, ↓reduceDIte, kron_mul, R.chirality_sq, cl08Gen_sq, kron_neg, kron_one_one]
    · by_cases hm : m.1 < k <;> by_cases hn : n.1 < k
      · simp only [hm, hn, ↓reduceDIte]
        exact kron_anti_left (R.rel.2 ⟨m.1, hm⟩ ⟨n.1, hn⟩ (fun h => hmn (Fin.ext (by simpa using h)))) (by simp)
      · simp only [hm, hn, ↓reduceDIte]
        exact kron_anti_left (by rw [add_comm]; exact R.chirality_anticomm ⟨m.1, hm⟩) (by simp)
      · simp only [hm, hn, ↓reduceDIte]
        exact kron_anti_left (R.chirality_anticomm ⟨n.1, hn⟩) (by simp)
      · simp only [hm, hn, ↓reduceDIte]
        exact kron_anti_right rfl
          (cl08GradedRep.rel.2 ⟨m.1 - k, by omega⟩ ⟨n.1 - k, by omega⟩ (fun h => hmn (Fin.ext (by simp at h; omega))))
  chirality := kron R.chirality cl08Vol
  chirality_sq := by rw [kron_mul, R.chirality_sq, cl08Vol_sq, kron_one_one]
  chirality_anticomm m := by
    by_cases hm : m.1 < k
    · simp only [hm, ↓reduceDIte]; exact kron_anti_left (R.chirality_anticomm ⟨m.1, hm⟩) (by simp)
    · simp only [hm, ↓reduceDIte]; exact kron_anti_right rfl (cl08GradedRep.chirality_anticomm ⟨m.1 - k, by omega⟩)

/-- **Ungraded Kronecker Periodicity:** `Cl_{0, k}` in dim `d` extends to `Cl_{0, k+8}` in dim `16 * d`
via `e_i ⊗ ω₈` (`i < k`) and `I_d ⊗ E_j` (`j < 8`). -/
def ungradedKroneckerPeriod8 {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : CliffordRep k ι) : CliffordRep (k + 8) (ι × Cl16Idx) where
  gen m :=
    if h : m.1 < k then kron (R.gen ⟨m.1, h⟩) cl08Vol
    else kron (1 : Matrix ι ι ℝ) (cl08Gen ⟨m.1 - k, by omega⟩)
  rel := by
    refine ⟨fun m => ?_, fun m n hmn => ?_⟩
    · by_cases hm : m.1 < k
      · simp only [hm, ↓reduceDIte, kron_mul, R.rel.1 ⟨m.1, hm⟩, cl08Vol_sq, neg_kron, kron_one_one]
      · simp only [hm, ↓reduceDIte, kron_mul, Matrix.one_mul, cl08Gen_sq, kron_neg, kron_one_one]
    · by_cases hm : m.1 < k <;> by_cases hn : n.1 < k
      · simp only [hm, hn, ↓reduceDIte]
        exact kron_anti_left (R.rel.2 ⟨m.1, hm⟩ ⟨n.1, hn⟩ (fun h => hmn (Fin.ext (by simpa using h)))) rfl
      · simp only [hm, hn, ↓reduceDIte]; exact kron_anti_right (by simp) (cl08GradedRep.chirality_anticomm ⟨n.1 - k, by omega⟩)
      · simp only [hm, hn, ↓reduceDIte]
        exact kron_anti_right (by simp) (by rw [add_comm]; exact cl08GradedRep.chirality_anticomm ⟨m.1 - k, by omega⟩)
      · simp only [hm, hn, ↓reduceDIte]
        exact kron_anti_right (by simp)
          (cl08GradedRep.rel.2 ⟨m.1 - k, by omega⟩ ⟨n.1 - k, by omega⟩ (fun h => hmn (Fin.ext (by simp at h; omega))))

/-- Radon–Hurwitz minimal irreducible real representation dimensions `a_k` of `Cl_{0, k}`:
`1, 2, 4, 4, 8, 8, 8, 8` with `a_{k+8} = 16 * a_k`. -/
def radonHurwitzDim : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 4 | 4 => 8 | 5 => 8 | 6 => 8 | 7 => 8
  | k + 8 => 16 * radonHurwitzDim k

theorem radonHurwitzDim_add_eight (k : ℕ) : radonHurwitzDim (k + 8) = 16 * radonHurwitzDim k := rfl

theorem radonHurwitzDim_pos : ∀ k, 0 < radonHurwitzDim k
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | k + 8 => Nat.mul_pos (by decide) (radonHurwitzDim_pos k)

def cliffordRepSpace : ℕ → Type
  | 0 => Fin 1 | 1 => Fin 2 | 2 | 3 => Cl4Idx | 4 | 5 | 6 | 7 => Cl8BlockIdx
  | k + 8 => cliffordRepSpace k × Cl16Idx

instance cliffordRepSpaceFintype : ∀ k, Fintype (cliffordRepSpace k)
  | 0 => inferInstanceAs (Fintype (Fin 1)) | 1 => inferInstanceAs (Fintype (Fin 2))
  | 2 | 3 => inferInstanceAs (Fintype Cl4Idx) | 4 | 5 | 6 | 7 => inferInstanceAs (Fintype Cl8BlockIdx)
  | k + 8 => @instFintypeProd _ _ (cliffordRepSpaceFintype k) inferInstance

instance cliffordRepSpaceDecEq : ∀ k, DecidableEq (cliffordRepSpace k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1)) | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | 2 | 3 => inferInstanceAs (DecidableEq Cl4Idx) | 4 | 5 | 6 | 7 => inferInstanceAs (DecidableEq Cl8BlockIdx)
  | k + 8 => @instDecidableEqProd _ _ (cliffordRepSpaceDecEq k) inferInstance

theorem card_cliffordRepSpace : ∀ k, Fintype.card (cliffordRepSpace k) = radonHurwitzDim k
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | k + 8 => by
      change Fintype.card (cliffordRepSpace k × Cl16Idx) = 16 * radonHurwitzDim k
      rw [Fintype.card_prod, card_cliffordRepSpace k, show Fintype.card Cl16Idx = 16 by decide, Nat.mul_comm]

private def restrictRep {m n : ℕ} (h : m ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : CliffordRep n ι) : CliffordRep m ι where
  gen i := R.gen ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩
  rel := ⟨fun i => R.rel.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩,
    fun i j hij => R.rel.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩
      (fun heq => hij (Fin.ext (by simpa using heq)))⟩

/-- Explicit real matrix representation of `Cl_{0, k}` in exact minimal dimension `radonHurwitzDim k`. -/
def minimalCliffordRep : ∀ k, CliffordRep k (cliffordRepSpace k)
  | 0 => ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | 1 => cl01GradedRep.toCliffordRep
  | 2 => cl02GradedRep.toCliffordRep
  | 3 => cl03Irrep
  | 4 => restrictRep (by decide : 4 ≤ 7) cl07Rep
  | 5 => restrictRep (by decide : 5 ≤ 7) cl07Rep
  | 6 => restrictRep (by decide : 6 ≤ 7) cl07Rep
  | 7 => cl07Rep
  | k + 8 => ungradedKroneckerPeriod8 (minimalCliffordRep k)

end EverythingIsALie.Lie.ABSCliffordMatrices
