/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingWeylCubicBridge

/-!
# Infinite Classical Family `D_n = Orthogonal.typeD (Fin n) ℚ` (`n ≥ 4`, Including `SO(10)`):
# Uniform `[LieAlgebra.IsKilling]` & Unconditional All-Rep Cubic Anomaly Freedom

1. Uniform `typeDRootSpaceDecomp n`, biorthogonal `typeDBasis n`, and splitting Cartan `typeDCartanLie n` (`§1–§2`).
2. Exact Cartan Killing form `κ(H_i, H_j) = (4n - 4) δ_{ij}` and uniform `typeD_isKilling` (`n ≥ 3`, `n ≥ 2`) (`§3`).
3. Simple `D_n` `sl₂`-triples realizing `dnSimples n` in `(IsKilling.rootSystem (typeDCartanLie n)).weylGroup`
   and unconditional `so_even_ge_eight_all_fin_dim_reps_anomaly_free` (ALL `n ≥ 4`, ZERO hypotheses on `ρ`),
   specializing in one line to `SO(8)`, `SO(10)` (`-1 ∉ W(D₅)`), `SO(12)`, and `so' (Fin n) (Fin n) ℚ` (`§4`).
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Uniform Block-Matrix Characterization & Generators of `Orthogonal.typeD (Fin n) ℚ` -/
section TypeDGenerators
/-- Construct `fromBlocks A B C (-Aᵀ) ∈ Orthogonal.typeD (Fin n) ℚ` for skew `B, C`. -/
def typeDMk {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℚ) (hB : Bᵀ = -B) (hC : Cᵀ = -C) :
    Orthogonal.typeD (Fin n) ℚ :=
  ⟨Matrix.fromBlocks A B C (-Aᵀ), by
    rw [Orthogonal.typeD, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Orthogonal.JD, Matrix.fromBlocks_neg, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.transpose_neg, Matrix.transpose_transpose, hB, hC]; simp⟩
private lemma typeD_block_rel {n : ℕ} (X : Orthogonal.typeD (Fin n) ℚ) (i j : Fin n) :
    X.val (Sum.inr i) (Sum.inr j) = -X.val (Sum.inl j) (Sum.inl i) ∧
    X.val (Sum.inl j) (Sum.inr i) = -X.val (Sum.inl i) (Sum.inr j) ∧
    X.val (Sum.inr j) (Sum.inl i) = -X.val (Sum.inr i) (Sum.inl j) := by
  have hX : X.valᵀ * Orthogonal.JD (Fin n) ℚ + Orthogonal.JD (Fin n) ℚ * X.val = 0 := by
    have h : X.val ∈ skewAdjointMatricesLieSubalgebra (Orthogonal.JD (Fin n) ℚ) := X.property
    rwa [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero] at h
  have h1 := congrFun (congrFun hX (Sum.inl i)) (Sum.inr j); have h2 := congrFun (congrFun hX (Sum.inr i)) (Sum.inr j)
  have h3 := congrFun (congrFun hX (Sum.inl i)) (Sum.inl j)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    Orthogonal.JD, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    mul_ite, mul_one, ite_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma skewSingle_transpose {n : ℕ} (i j : Fin n) :
    (Matrix.single i j (1 : ℚ) - Matrix.single j i (1 : ℚ))ᵀ = -(Matrix.single i j (1 : ℚ) - Matrix.single j i (1 : ℚ)) := by
  ext a b; simp [Matrix.single_apply, and_comm]
private lemma single_transpose_eq {n : ℕ} (i j : Fin n) : (Matrix.single i j (1 : ℚ))ᵀ = Matrix.single j i (1 : ℚ) := by
  ext a b; simp [Matrix.single_apply, and_comm]
/-- Cartan generator `H_i = fromBlocks (E_{ii}) 0 0 (-E_{ii})` of `D_n`. -/
def typeDH (n : ℕ) (i : Fin n) : Orthogonal.typeD (Fin n) ℚ := typeDMk (Matrix.single i i 1) 0 0 (by simp) (by simp)
/-- Root vector `E_{i,j}` (`e_i - e_j`, `i ≠ j`) in `D_n`. -/
def typeDE (n : ℕ) (i j : Fin n) : Orthogonal.typeD (Fin n) ℚ := typeDMk (Matrix.single i j 1) 0 0 (by simp) (by simp)
/-- Root vector `B_{i,j}` (`e_i + e_j`, `i < j`) in `D_n`. -/
def typeDB (n : ℕ) (i j : Fin n) : Orthogonal.typeD (Fin n) ℚ :=
  typeDMk 0 (Matrix.single i j 1 - Matrix.single j i 1) 0 (skewSingle_transpose i j) (by simp)
/-- Root vector `C_{i,j}` (`-(e_i + e_j)`, `i < j`) in `D_n`. -/
def typeDC (n : ℕ) (i j : Fin n) : Orthogonal.typeD (Fin n) ℚ :=
  typeDMk 0 0 (Matrix.single i j 1 - Matrix.single j i 1) (by simp) (skewSingle_transpose i j)
/-- Diagonal Cartan submodule `𝔥 = span {H_0, …, H_{n-1}}` of `Orthogonal.typeD (Fin n) ℚ`. -/
def typeDCartan (n : ℕ) : Submodule ℚ (Orthogonal.typeD (Fin n) ℚ) := Submodule.span ℚ (Set.range (typeDH n))
lemma typeDH_mem_cartan (n : ℕ) (i : Fin n) : typeDH n i ∈ typeDCartan n := Submodule.subset_span ⟨i, rfl⟩
/-- Diagonal coordinate linear functional `d_i(X) = X_{(inl i, inl i)}` on `D_n`. -/
def typeDDiagCoord (n : ℕ) (i : Fin n) : Orthogonal.typeD (Fin n) ℚ →ₗ[ℚ] ℚ :=
  ⟨⟨fun X => X.val (Sum.inl i) (Sum.inl i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] private lemma typeDDiagCoord_apply {n : ℕ} (i : Fin n) (X : Orthogonal.typeD (Fin n) ℚ) :
    typeDDiagCoord n i X = X.val (Sum.inl i) (Sum.inl i) := rfl
private lemma typeDCartan_val_eq_fromBlocks {n : ℕ} (h : typeDCartan n) :
    h.1.val = Matrix.fromBlocks (Matrix.diagonal fun i => h.1.val (Sum.inl i) (Sum.inl i)) 0 0
      (-Matrix.diagonal fun i => h.1.val (Sum.inl i) (Sum.inl i)) := by
  have hex : ∃ d : Fin n → ℚ, h.1.val = Matrix.fromBlocks (Matrix.diagonal d) 0 0 (-Matrix.diagonal d) := by
    refine Submodule.span_induction ?_ ⟨0, by ext (a | a) (b | b) <;> simp⟩ ?_ ?_ h.2
    · rintro _ ⟨i, rfl⟩; refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      ext (a | a) (b | b) <;> simp [typeDH, typeDMk, Matrix.single_apply, Matrix.diagonal_apply] <;>
        by_cases h1 : i = a <;> by_cases h2 : a = b <;> simp [h1, h2, eq_comm]
    · rintro _ _ _ _ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩; refine ⟨d₁ + d₂, ?_⟩
      change _ + _ = _; rw [hd₁, hd₂]; ext (a | a) (b | b) <;> (simp [Matrix.diagonal_apply]; try split_ifs <;> ring)
    · rintro c _ _ ⟨d, hd⟩; refine ⟨c • d, ?_⟩
      change c • _ = _; rw [hd]; ext (a | a) (b | b) <;> (simp [Matrix.diagonal_apply]; try split_ifs <;> ring)
  obtain ⟨d, hd⟩ := hex; have hd_eq : d = fun i => h.1.val (Sum.inl i) (Sum.inl i) := by funext i; rw [hd]; simp
  rw [← hd_eq]; exact hd
private lemma typeDCartan_abelian (n : ℕ) (h₁ h₂ : typeDCartan n) :
    ⁅(h₁ : Orthogonal.typeD (Fin n) ℚ), (h₂ : Orthogonal.typeD (Fin n) ℚ)⁆ = 0 := by
  apply Subtype.ext; change h₁.1.val * h₂.1.val - h₂.1.val * h₁.1.val = 0
  rw [typeDCartan_val_eq_fromBlocks h₁, typeDCartan_val_eq_fromBlocks h₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (a | a) (b | b) <;> simp [Matrix.diagonal_mul_diagonal, mul_comm]
private lemma bracket_cartan_typeDE {n : ℕ} (h : typeDCartan n) (i j : Fin n) :
    ⁅(h : Orthogonal.typeD (Fin n) ℚ), typeDE n i j⁆ = (h.1.val (Sum.inl i) (Sum.inl i) - h.1.val (Sum.inl j) (Sum.inl j)) • typeDE n i j := by
  apply Subtype.ext; change h.1.val * (typeDE n i j).val - (typeDE n i j).val * h.1.val = _; rw [typeDCartan_val_eq_fromBlocks h]
  simp only [typeDE, typeDMk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  ext (a | a) (b | b) <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  · by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
  · by_cases ha : i = b <;> by_cases hb : j = a <;> simp [ha, hb]
private lemma bracket_cartan_typeDB {n : ℕ} (h : typeDCartan n) (i j : Fin n) :
    ⁅(h : Orthogonal.typeD (Fin n) ℚ), typeDB n i j⁆ = (h.1.val (Sum.inl i) (Sum.inl i) + h.1.val (Sum.inl j) (Sum.inl j)) • typeDB n i j := by
  apply Subtype.ext; change h.1.val * (typeDB n i j).val - (typeDB n i j).val * h.1.val = _; rw [typeDCartan_val_eq_fromBlocks h]
  simp only [typeDB, typeDMk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
  ext (a | a) (b | b) <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  by_cases ha : i = a <;> by_cases hb : j = b <;> by_cases hc : j = a <;> by_cases hd : i = b <;> simp [ha, hb, hc, hd] <;> ring
private lemma bracket_cartan_typeDC {n : ℕ} (h : typeDCartan n) (i j : Fin n) :
    ⁅(h : Orthogonal.typeD (Fin n) ℚ), typeDC n i j⁆ = (-(h.1.val (Sum.inl i) (Sum.inl i) + h.1.val (Sum.inl j) (Sum.inl j))) • typeDC n i j := by
  apply Subtype.ext; change h.1.val * (typeDC n i j).val - (typeDC n i j).val * h.1.val = _; rw [typeDCartan_val_eq_fromBlocks h]
  simp only [typeDC, typeDMk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
  ext (a | a) (b | b) <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  by_cases ha : i = a <;> by_cases hb : j = b <;> by_cases hc : j = a <;> by_cases hd : i = b <;> simp [ha, hb, hc, hd] <;> ring
lemma bracket_typeDE_swap {n : ℕ} (i j : Fin n) : ⁅typeDE n i j, typeDE n j i⁆ = typeDH n i - typeDH n j := by
  apply Subtype.ext; change (typeDE n i j).val * (typeDE n j i).val - (typeDE n j i).val * (typeDE n i j).val = _
  simp only [typeDE, typeDH, typeDMk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, single_transpose_eq, Matrix.single_mul_single_same, mul_one]
  ext (a | a) (b | b) <;> simp [sub_eq_add_neg, add_comm]
lemma bracket_typeDB_typeDC {n : ℕ} {i j : Fin n} (hij : i ≠ j) : ⁅typeDB n i j, typeDC n i j⁆ = -(typeDH n i + typeDH n j) := by
  apply Subtype.ext; change (typeDB n i j).val * (typeDC n i j).val - (typeDC n i j).val * (typeDB n i j).val = _
  have hM : (Matrix.single i j (1 : ℚ) - Matrix.single j i (1 : ℚ)) * (Matrix.single i j (1 : ℚ) - Matrix.single j i (1 : ℚ)) =
      -(Matrix.single i i (1 : ℚ) + Matrix.single j j (1 : ℚ)) := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne (h := hij.symm), Matrix.single_mul_single_of_ne (h := hij), mul_one]; abel
  simp only [typeDB, typeDC, typeDH, typeDMk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hM, single_transpose_eq]
  ext (a | a) (b | b) <;> (simp; try ring)
end TypeDGenerators

/-! ### 2. Uniform Root-Space Decomposition, Biorthogonal Basis & Splitting Cartan Subalgebra -/
section TypeDRootDecomp
/-- Root index type of `D_n = Orthogonal.typeD (Fin n) ℚ` (`2n(n - 1)` roots total). -/
abbrev TypeDRootIdx (n : ℕ) :=
  {p : Fin n × Fin n // p.1 ≠ p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}
/-- Root vector indexed by `TypeDRootIdx n`. -/
def typeDRootVec (n : ℕ) : TypeDRootIdx n → Orthogonal.typeD (Fin n) ℚ
  | Sum.inl p => typeDE n p.1.1 p.1.2 | Sum.inr (Sum.inl p) => typeDB n p.1.1 p.1.2 | Sum.inr (Sum.inr p) => typeDC n p.1.1 p.1.2
/-- Root linear functional `α : typeDCartan n →ₗ[ℚ] ℚ` indexed by `TypeDRootIdx n`. -/
def typeDRoot (n : ℕ) : TypeDRootIdx n → (typeDCartan n →ₗ[ℚ] ℚ)
  | Sum.inl p => ((typeDDiagCoord n p.1.1) - (typeDDiagCoord n p.1.2)).comp (typeDCartan n).subtype
  | Sum.inr (Sum.inl p) => ((typeDDiagCoord n p.1.1) + (typeDDiagCoord n p.1.2)).comp (typeDCartan n).subtype
  | Sum.inr (Sum.inr p) => (-((typeDDiagCoord n p.1.1) + (typeDDiagCoord n p.1.2))).comp (typeDCartan n).subtype
/-- Matrix coordinate corresponding to each basis index of `D_n`. -/
def typeDProjIdx (n : ℕ) : Fin n ⊕ TypeDRootIdx n → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)
  | Sum.inl i => (Sum.inl i, Sum.inl i) | Sum.inr (Sum.inl p) => (Sum.inl p.1.1, Sum.inl p.1.2)
  | Sum.inr (Sum.inr (Sum.inl p)) => (Sum.inl p.1.1, Sum.inr p.1.2) | Sum.inr (Sum.inr (Sum.inr p)) => (Sum.inr p.1.1, Sum.inl p.1.2)
/-- Dual coordinate projections on `Fin n ⊕ TypeDRootIdx n`. -/
def typeDProj (n : ℕ) (a : Fin n ⊕ TypeDRootIdx n) : Orthogonal.typeD (Fin n) ℚ →ₗ[ℚ] ℚ :=
  ⟨⟨fun X => X.val (typeDProjIdx n a).1 (typeDProjIdx n a).2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] private lemma typeDProj_apply {n : ℕ} (a : Fin n ⊕ TypeDRootIdx n) (X : Orthogonal.typeD (Fin n) ℚ) :
    typeDProj n a X = X.val (typeDProjIdx n a).1 (typeDProjIdx n a).2 := rfl
private lemma typeDProj_dual (n : ℕ) (a b : Fin n ⊕ TypeDRootIdx n) :
    typeDProj n a (Sum.elim (typeDH n) (typeDRootVec n) b) = if a = b then 1 else 0 := by
  rcases a with i | (⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)) <;>
    rcases b with i' | (⟨⟨i', j'⟩, hij'⟩ | (⟨⟨i', j'⟩, hij'⟩ | ⟨⟨i', j'⟩, hij'⟩)) <;>
    simp only [Sum.elim_inl, Sum.elim_inr, typeDProj_apply, typeDProjIdx, typeDRootVec, typeDH, typeDE, typeDB, typeDC,
      typeDMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Matrix.sub_apply, Matrix.single_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  · by_cases h : i = i' <;> simp [h, eq_comm]
  · simp [show ¬(i' = i ∧ j' = i) from fun ⟨h1, h2⟩ => hij' (h1.trans h2.symm)]
  · simp [show ¬(i' = i ∧ i' = j) from fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)]
  · by_cases h : i' = i ∧ j' = j; · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h, show (⟨(i, j), hij⟩ : {p : Fin n × Fin n // p.1 ≠ p.2}) ≠ ⟨(i', j'), hij'⟩ from fun e => h (by cases e; exact ⟨rfl, rfl⟩)]
  · have hno : ¬(j' = i ∧ i' = j) := fun ⟨h1, h2⟩ => lt_asymm hij (h1 ▸ h2 ▸ hij')
    by_cases h : i' = i ∧ j' = j; · rcases h with ⟨rfl, rfl⟩; simp [hno]
    · simp [h, hno, show (⟨(i, j), hij⟩ : {p : Fin n × Fin n // p.1 < p.2}) ≠ ⟨(i', j'), hij'⟩ from fun e => h (by cases e; exact ⟨rfl, rfl⟩)]
  · have hno : ¬(j' = i ∧ i' = j) := fun ⟨h1, h2⟩ => lt_asymm hij (h1 ▸ h2 ▸ hij')
    by_cases h : i' = i ∧ j' = j; · rcases h with ⟨rfl, rfl⟩; simp [hno]
    · simp [h, hno, show (⟨(i, j), hij⟩ : {p : Fin n × Fin n // p.1 < p.2}) ≠ ⟨(i', j'), hij'⟩ from fun e => h (by cases e; exact ⟨rfl, rfl⟩)]
private lemma sum_lt_skew_eval {n : ℕ} (M : Fin n → Fin n → ℚ) (hM : ∀ i j, M j i = -M i j) (a b : Fin n) :
    M a b = ∑ x : {p : Fin n × Fin n // p.1 < p.2},
      M x.1.1 x.1.2 * ((if x.1.1 = a ∧ x.1.2 = b then (1 : ℚ) else 0) - if x.1.2 = a ∧ x.1.1 = b then 1 else 0) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Finset.sum_eq_single (⟨(a, b), hab⟩ : {p : Fin n × Fin n // p.1 < p.2})]; · simp [ne_of_lt hab]
    · intro x _ hx; simp [show ¬(x.1.1 = a ∧ x.1.2 = b) from fun ⟨e1, e2⟩ => hx (Subtype.ext (Prod.ext e1 e2)),
        show ¬(x.1.2 = a ∧ x.1.1 = b) from fun ⟨e1, e2⟩ => lt_asymm hab (e2 ▸ e1 ▸ x.2)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [show M a a = 0 by linarith [hM a a]]; symm; exact Finset.sum_eq_zero fun x _ => by
      simp [show ¬(x.1.1 = a ∧ x.1.2 = a) from fun ⟨e1, e2⟩ => ne_of_lt x.2 (e1.trans e2.symm),
        show ¬(x.1.2 = a ∧ x.1.1 = a) from fun ⟨e1, e2⟩ => ne_of_lt x.2 (e2.trans e1.symm)]
  · rw [Finset.sum_eq_single (⟨(b, a), hba⟩ : {p : Fin n × Fin n // p.1 < p.2})]; · simp [ne_of_lt hba, hM b a]
    · intro x _ hx; simp [show ¬(x.1.1 = a ∧ x.1.2 = b) from fun ⟨e1, e2⟩ => lt_asymm hba (e1 ▸ e2 ▸ x.2),
        show ¬(x.1.2 = a ∧ x.1.1 = b) from fun ⟨e1, e2⟩ => hx (Subtype.ext (Prod.ext e2 e1))]
    · intro h; exact absurd (Finset.mem_univ _) h
private lemma sum_diag_add_offdiag {n : ℕ} (M : Fin n → Fin n → ℚ) (a b : Fin n) :
    M a b = (∑ i : Fin n, M i i * (if i = a ∧ i = b then (1 : ℚ) else 0)) +
      ∑ x : {p : Fin n × Fin n // p.1 ≠ p.2}, M x.1.1 x.1.2 * (if x.1.1 = a ∧ x.1.2 = b then (1 : ℚ) else 0) := by
  by_cases hab : a = b
  · subst hab; rw [show ∑ x : {p : Fin n × Fin n // p.1 ≠ p.2}, M x.1.1 x.1.2 * (if x.1.1 = a ∧ x.1.2 = a then (1 : ℚ) else 0) = 0 from
      Finset.sum_eq_zero fun x _ => by simp [show ¬(x.1.1 = a ∧ x.1.2 = a) from fun ⟨h1, h2⟩ => x.2 (h1.trans h2.symm)], add_zero]; simp [Finset.sum_ite_eq']
  · rw [show ∑ i : Fin n, M i i * (if i = a ∧ i = b then (1 : ℚ) else 0) = 0 from
      Finset.sum_eq_zero fun i _ => by simp [show ¬(i = a ∧ i = b) from fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)], zero_add,
      Finset.sum_eq_single (⟨(a, b), hab⟩ : {p : Fin n × Fin n // p.1 ≠ p.2})]; · simp
    · intro x _ hx; simp [show ¬(x.1.1 = a ∧ x.1.2 = b) from fun ⟨h1, h2⟩ => hx (Subtype.ext (Prod.ext h1 h2))]
    · intro h; exact absurd (Finset.mem_univ _) h
private lemma typeD_decompose (n : ℕ) (X : Orthogonal.typeD (Fin n) ℚ) :
    X = (∑ i : Fin n, X.val (Sum.inl i) (Sum.inl i) • typeDH n i) + ∑ α : TypeDRootIdx n, typeDProj n (Sum.inr α) X • typeDRootVec n α := by
  apply Subtype.ext; ext (a | a) (b | b) <;>
    simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Fintype.sum_sum_type,
      Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, typeDH, typeDRootVec, typeDE, typeDB,
      typeDC, typeDMk, typeDProj_apply, typeDProjIdx, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.sub_apply, Matrix.single_apply, neg_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  · exact sum_diag_add_offdiag (fun i j => X.val (Sum.inl i) (Sum.inl j)) a b
  · exact sum_lt_skew_eval (fun i j => X.val (Sum.inl i) (Sum.inr j)) (fun i j => (typeD_block_rel X i j).2.1) a b
  · exact sum_lt_skew_eval (fun i j => X.val (Sum.inr i) (Sum.inl j)) (fun i j => (typeD_block_rel X i j).2.2) a b
  · rw [(typeD_block_rel X a b).1]; simp only [mul_neg, Finset.sum_neg_distrib, ← neg_add]
    congr 1; exact sum_diag_add_offdiag (fun i j => X.val (Sum.inl i) (Sum.inl j)) b a
private lemma typeDCartan_eq_sum {n : ℕ} (h : typeDCartan n) :
    (h : Orthogonal.typeD (Fin n) ℚ) = ∑ i : Fin n, h.1.val (Sum.inl i) (Sum.inl i) • typeDH n i := by
  have h0 : ∀ α : TypeDRootIdx n, typeDProj n (Sum.inr α) h.1 = 0 := fun α => by
    have hv := typeDCartan_val_eq_fromBlocks h
    rcases α with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
    · change h.1.val (Sum.inl i) (Sum.inl j) = 0; rw [hv]; exact Matrix.diagonal_apply_ne (fun k => h.1.val (Sum.inl k) (Sum.inl k)) hij
    · change h.1.val (Sum.inl i) (Sum.inr j) = 0; rw [hv]; rfl
    · change h.1.val (Sum.inr i) (Sum.inl j) = 0; rw [hv]; rfl
  simpa [h0] using typeD_decompose n h.1
/-- Regular Cartan element `hReg = ∑ (i + 1) H_i` on which every `D_n` root is nonzero. -/
def typeDReg (n : ℕ) : typeDCartan n :=
  ⟨∑ i : Fin n, ((i.1 : ℚ) + 1) • typeDH n i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (typeDH_mem_cartan n i)⟩
private lemma typeDReg_coord (n : ℕ) (i : Fin n) : (typeDReg n).1.val (Sum.inl i) (Sum.inl i) = (i.1 : ℚ) + 1 := by
  simp [typeDReg, typeDH, typeDMk, Matrix.sum_apply, Matrix.single_apply, Finset.sum_ite_eq']
private lemma typeDRoot_typeDReg_ne_zero (n : ℕ) (α : TypeDRootIdx n) : typeDRoot n α (typeDReg n) ≠ 0 := by
  rcases α with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
  · change (typeDReg n).1.val (Sum.inl i) (Sum.inl i) - (typeDReg n).1.val (Sum.inl j) (Sum.inl j) ≠ 0
    rw [typeDReg_coord, typeDReg_coord]; intro h; exact hij (Fin.ext (by exact_mod_cast (show (i.1 : ℚ) = (j.1 : ℚ) by linarith)))
  · change (typeDReg n).1.val (Sum.inl i) (Sum.inl i) + (typeDReg n).1.val (Sum.inl j) (Sum.inl j) ≠ 0
    rw [typeDReg_coord, typeDReg_coord]; positivity
  · change -((typeDReg n).1.val (Sum.inl i) (Sum.inl i) + (typeDReg n).1.val (Sum.inl j) (Sum.inl j)) ≠ 0
    rw [typeDReg_coord, typeDReg_coord]; linarith [Nat.cast_nonneg (α := ℚ) i.1, Nat.cast_nonneg (α := ℚ) j.1]
/-- **Uniform `RootSpaceDecomp` of `Orthogonal.typeD (Fin n) ℚ` for ALL `n : ℕ`.** -/
def typeDRootSpaceDecomp (n : ℕ) : RootSpaceDecomp (Orthogonal.typeD (Fin n) ℚ) (TypeDRootIdx n) where
  H := typeDCartan n; H_abelian := typeDCartan_abelian n; vec := typeDRootVec n; root := typeDRoot n
  isRootVec α h := by
    rcases α with ⟨⟨i, j⟩, _⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
    exacts [bracket_cartan_typeDE h i j, bracket_cartan_typeDB h i j, bracket_cartan_typeDC h i j]
  root_ne_zero α h0 := typeDRoot_typeDReg_ne_zero n α (by simpa using LinearMap.congr_fun h0 (typeDReg n))
  zero_weight_mem_H z hz := by
    have hdec := typeD_decompose n z; set h₀ := ∑ i : Fin n, z.val (Sum.inl i) (Sum.inl i) • typeDH n i
    have hh₀ : h₀ ∈ typeDCartan n := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (typeDH_mem_cartan n i)
    have hsum0 : ∑ α : TypeDRootIdx n, (typeDProj n (Sum.inr α) z * typeDRoot n α (typeDReg n)) • typeDRootVec n α = 0 := by
      have h0 := hz (typeDReg n); conv_lhs at h0 => rw [hdec]
      rw [lie_add, typeDCartan_abelian n (typeDReg n) ⟨h₀, hh₀⟩, zero_add, lie_sum] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun α _ => ?_; rw [lie_smul]
      have hrv : ⁅((typeDReg n) : Orthogonal.typeD (Fin n) ℚ), typeDRootVec n α⁆ = typeDRoot n α (typeDReg n) • typeDRootVec n α := by
        rcases α with ⟨⟨i, j⟩, _⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
        exacts [bracket_cartan_typeDE (typeDReg n) i j, bracket_cartan_typeDB (typeDReg n) i j, bracket_cartan_typeDC (typeDReg n) i j]
      rw [hrv, smul_smul]
    have hc : ∀ β : TypeDRootIdx n, typeDProj n (Sum.inr β) z = 0 := fun β => by
      have hp := congrArg (typeDProj n (Sum.inr β)) hsum0; rw [map_sum, map_zero] at hp
      have hterm : ∀ α, typeDProj n (Sum.inr β) ((typeDProj n (Sum.inr α) z * typeDRoot n α (typeDReg n)) • typeDRootVec n α) =
          if β = α then typeDProj n (Sum.inr α) z * typeDRoot n α (typeDReg n) else 0 := fun α => by
        rw [map_smul, smul_eq_mul]; have hd := typeDProj_dual n (Sum.inr β) (Sum.inr α)
        simp only [Sum.elim_inr, Sum.inr.injEq] at hd; rw [hd]; split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp
      exact (mul_eq_zero.mp hp).resolve_right (typeDRoot_typeDReg_ne_zero n β)
    rw [hdec, Finset.sum_eq_zero fun α _ => by rw [hc α, zero_smul], add_zero]; exact hh₀
  span_eq_top := by
    rw [eq_top_iff]; intro z _; rw [typeD_decompose n z]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (typeDH_mem_cartan n i))
      (Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
/-- Biorthogonal `ℚ`-basis of `Orthogonal.typeD (Fin n) ℚ` indexed by `Fin n ⊕ TypeDRootIdx n`. -/
noncomputable def typeDBasis (n : ℕ) : Module.Basis (Fin n ⊕ TypeDRootIdx n) ℚ (Orthogonal.typeD (Fin n) ℚ) := by
  have hli : LinearIndependent ℚ (Sum.elim (typeDH n) (typeDRootVec n)) := Fintype.linearIndependent_iff.mpr fun c hc a => by
    have hp := congrArg (typeDProj n a) hc
    simp only [map_sum, map_smul, map_zero, typeDProj_dual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp; exact hp
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim (typeDH n) (typeDRootVec n))) := by
    rw [← (typeDRootSpaceDecomp n).span_eq_top]
    exact sup_le (Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩) (Submodule.span_mono fun _ ⟨α, hα⟩ => ⟨Sum.inr α, hα⟩)
  exact Module.Basis.mk hli hsp
private lemma typeDBasis_apply (n : ℕ) (a : Fin n ⊕ TypeDRootIdx n) : typeDBasis n a = Sum.elim (typeDH n) (typeDRootVec n) a := by simp [typeDBasis]
private def reindexDecomp {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ} (D : RootSpaceDecomp L ι) (e : ι ≃ Fin m) : RootSpaceDecomp L (Fin m) where
  H := D.H; H_abelian := D.H_abelian; zero_weight_mem_H := D.zero_weight_mem_H
  vec k := D.vec (e.symm k); root k := D.root (e.symm k); root_ne_zero k := D.root_ne_zero (e.symm k); isRootVec k := D.isRootVec (e.symm k)
  span_eq_top := by rw [show Set.range (fun k => D.vec (e.symm k)) = Set.range D.vec by ext x; exact ⟨fun ⟨k, hk⟩ => ⟨e.symm k, hk⟩, fun ⟨i, hi⟩ => ⟨e i, by simp [hi]⟩⟩]; exact D.span_eq_top
/-- The splitting diagonal Cartan `LieSubalgebra` of `Orthogonal.typeD (Fin n) ℚ`. -/
def typeDCartanLie (n : ℕ) : LieSubalgebra ℚ (Orthogonal.typeD (Fin n) ℚ) := cartanLieOfDecomp (typeDRootSpaceDecomp n)
instance typeDCartanLie_isTriangularizable (n : ℕ) : LieModule.IsTriangularizable ℚ (typeDCartanLie n) (Orthogonal.typeD (Fin n) ℚ) :=
  cartanLieOfDecomp_isTriangularizable (typeDRootSpaceDecomp n)
instance typeDCartanLie_isCartanSubalgebra (n : ℕ) : (typeDCartanLie n).IsCartanSubalgebra := by
  let e := Fintype.equivFin (TypeDRootIdx n); let bFin := (typeDBasis n).reindex (Equiv.sumCongr (Equiv.refl (Fin n)) e)
  exact cartanLieOfDecomp_isCartan (reindexDecomp (typeDRootSpaceDecomp n) e) bFin
    (fun i => by simp [bFin, Module.Basis.reindex_apply, typeDBasis_apply, reindexDecomp, typeDRootSpaceDecomp, typeDH_mem_cartan])
    (fun k => by simp [bFin, Module.Basis.reindex_apply, typeDBasis_apply, reindexDecomp, typeDRootSpaceDecomp])
    (typeDReg n) (fun k => typeDRoot_typeDReg_ne_zero n (e.symm k))
end TypeDRootDecomp

/-! ### 3. Exact Cartan Killing Form `(4n - 4) δ_{ij}` & Uniform `[LieAlgebra.IsKilling]` (`n ≥ 2`) -/
section TypeDIsKilling
private lemma typeDRoot_eval_typeDH (n : ℕ) (α : TypeDRootIdx n) (i : Fin n) :
    typeDRoot n α ⟨typeDH n i, typeDH_mem_cartan n i⟩ =
      match α with
      | Sum.inl p => (if p.1.1 = i then (1 : ℚ) else 0) - (if p.1.2 = i then 1 else 0)
      | Sum.inr (Sum.inl p) => (if p.1.1 = i then (1 : ℚ) else 0) + (if p.1.2 = i then 1 else 0)
      | Sum.inr (Sum.inr p) => -((if p.1.1 = i then (1 : ℚ) else 0) + (if p.1.2 = i then 1 else 0)) := by
  rcases α with ⟨⟨a, b⟩, _⟩ | (⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩) <;>
    simp [typeDRoot, typeDDiagCoord_apply, typeDH, typeDMk, Matrix.single_apply, eq_comm]
private lemma sum_subtype_lt_add_lt {n : ℕ} (g : Fin n × Fin n → ℚ) (hsym : ∀ a b, g (a, b) = g (b, a)) :
    (∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1) + (∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1) =
    (∑ a : Fin n, ∑ b : Fin n, g (a, b)) - ∑ a : Fin n, g (a, a) := by
  have hswap : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1 = ∑ p : {p : Fin n × Fin n // p.2 < p.1}, g p.1 :=
    Fintype.sum_equiv ⟨fun p => ⟨(p.1.2, p.1.1), p.2⟩, fun p => ⟨(p.1.2, p.1.1), p.2⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun p => hsym p.1.1 p.1.2
  rw [show (∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1) + (∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1) =
    (∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1) + (∑ p : {p : Fin n × Fin n // p.2 < p.1}, g p.1) from congrArg (_ + ·) hswap]
  have h1 : ∀ P : Fin n × Fin n → Prop, [DecidablePred P] → ∑ p : {p : Fin n × Fin n // P p}, g p.1 = ∑ p : Fin n × Fin n, if P p then g p else 0 :=
    fun P _ => by rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp), Finset.sum_filter]
  have hdiag : ∑ a : Fin n, g (a, a) = ∑ p : Fin n × Fin n, if p.1 = p.2 then g p else 0 := by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun a _ => by simp
  rw [h1 (fun p => p.1 < p.2), h1 (fun p => p.2 < p.1), ← Finset.sum_add_distrib, ← Fintype.sum_prod_type', hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_; rcases lt_trichotomy a b with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, lt_asymm]
private lemma sum_delta_same {n : ℕ} (i j : Fin n) :
    ∑ a : Fin n, (if a = i then if a = j then (1 : ℚ) else 0 else 0) = if i = j then 1 else 0 := by
  by_cases hij : i = j; · subst hij; simp
  · simp only [hij, ↓reduceIte]; exact Finset.sum_eq_zero fun a _ => by split_ifs with h1 h2 <;> simp_all
private lemma sum_delta_pair {n : ℕ} (i j : Fin n) (s : ℚ) :
    ∑ a : Fin n, ∑ b : Fin n, ((if a = i then (1 : ℚ) else 0) + s * (if b = i then 1 else 0)) *
      ((if a = j then (1 : ℚ) else 0) + s * (if b = j then 1 else 0)) = (1 + s ^ 2) * (n : ℚ) * (if i = j then 1 else 0) + 2 * s := by
  have hexp : ∀ a b : Fin n, ((if a = i then (1 : ℚ) else 0) + s * (if b = i then 1 else 0)) *
      ((if a = j then (1 : ℚ) else 0) + s * (if b = j then 1 else 0)) =
      (if a = i then if a = j then (1 : ℚ) else 0 else 0) + s * (if a = i then if b = j then 1 else 0 else 0) +
      s * (if b = i then if a = j then 1 else 0 else 0) + s ^ 2 * (if b = i then if b = j then 1 else 0 else 0) :=
    fun a b => by split_ifs <;> ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_delta_same]
  have s2 : ∑ a : Fin n, ∑ b : Fin n, (if a = i then if b = j then (1 : ℚ) else 0 else 0) = 1 := by simp
  have s3 : ∑ a : Fin n, ∑ b : Fin n, (if b = i then if a = j then (1 : ℚ) else 0 else 0) = 1 := by simp
  rw [s2, s3]; ring
/-- Exact Cartan root-squared sum for `D_n`: `∑_α α(H_i) α(H_j) = (4n - 4) δ_{ij}` for ALL `n : ℕ`. -/
lemma typeD_root_sum_eq (n : ℕ) (i j : Fin n) :
    ∑ α : TypeDRootIdx n, typeDRoot n α ⟨typeDH n i, typeDH_mem_cartan n i⟩ *
      typeDRoot n α ⟨typeDH n j, typeDH_mem_cartan n j⟩ = if i = j then (4 * (n : ℚ) - 4) else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  let f : Fin n × Fin n → ℚ := fun p => ((if p.1 = i then (1 : ℚ) else 0) + (-1) * (if p.2 = i then 1 else 0)) * ((if p.1 = j then (1 : ℚ) else 0) + (-1) * (if p.2 = j then 1 else 0))
  let g : Fin n × Fin n → ℚ := fun p => ((if p.1 = i then (1 : ℚ) else 0) + (1 : ℚ) * (if p.2 = i then 1 else 0)) * ((if p.1 = j then (1 : ℚ) else 0) + (1 : ℚ) * (if p.2 = j then 1 else 0))
  have hE : ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, typeDRoot n (Sum.inl p) ⟨typeDH n i, typeDH_mem_cartan n i⟩ *
      typeDRoot n (Sum.inl p) ⟨typeDH n j, typeDH_mem_cartan n j⟩ = 2 * (n : ℚ) * (if i = j then 1 else 0) - 2 := by
    calc _ = ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, f p.1 := Finset.sum_congr rfl fun p _ => by simp only [f, typeDRoot_eval_typeDH]; ring
      _ = ∑ a : Fin n, ∑ b : Fin n, f (a, b) := by
          rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) (fun _ => by simp), Finset.sum_filter, ← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_; by_cases hab : a = b
          · subst hab; simp only [ne_eq, not_true_eq_false, ↓reduceIte, f]; split_ifs <;> ring
          · simp [hab]
      _ = _ := by rw [sum_delta_pair i j (-1)]; ring
  have hBC : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, typeDRoot n (Sum.inr (Sum.inl p)) ⟨typeDH n i, typeDH_mem_cartan n i⟩ *
        typeDRoot n (Sum.inr (Sum.inl p)) ⟨typeDH n j, typeDH_mem_cartan n j⟩) +
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, typeDRoot n (Sum.inr (Sum.inr p)) ⟨typeDH n i, typeDH_mem_cartan n i⟩ *
        typeDRoot n (Sum.inr (Sum.inr p)) ⟨typeDH n j, typeDH_mem_cartan n j⟩) = (2 * (n : ℚ) - 4) * (if i = j then 1 else 0) + 2 := by
    have hB : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, typeDRoot n (Sum.inr (Sum.inl p)) ⟨typeDH n i, typeDH_mem_cartan n i⟩ *
        typeDRoot n (Sum.inr (Sum.inl p)) ⟨typeDH n j, typeDH_mem_cartan n j⟩ = g p.1 := fun p => by simp only [g, typeDRoot_eval_typeDH, one_mul]
    have hC : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, typeDRoot n (Sum.inr (Sum.inr p)) ⟨typeDH n i, typeDH_mem_cartan n i⟩ *
        typeDRoot n (Sum.inr (Sum.inr p)) ⟨typeDH n j, typeDH_mem_cartan n j⟩ = g p.1 := fun p => by simp only [g, typeDRoot_eval_typeDH, neg_mul_neg, one_mul]
    have hdiag : ∑ a : Fin n, g (a, a) = 4 * (if i = j then 1 else 0) := by
      have hg : ∀ a : Fin n, g (a, a) = 4 * (if a = i then if a = j then (1 : ℚ) else 0 else 0) := fun a => by simp only [g]; split_ifs <;> ring
      simp only [hg, ← Finset.mul_sum, sum_delta_same]
    simp_rw [hB, hC]; rw [sum_subtype_lt_add_lt g (fun a b => by simp only [g]; ring), hdiag, sum_delta_pair i j 1]; ring
  rw [hE, hBC]; split_ifs <;> ring
private def typeDPair (n : ℕ) : TypeDRootIdx n → TypeDRootIdx n
  | Sum.inl ⟨(i, j), hij⟩ => Sum.inl ⟨(j, i), hij.symm⟩ | Sum.inr (Sum.inl p) => Sum.inr (Sum.inr p) | Sum.inr (Sum.inr p) => Sum.inr (Sum.inl p)
private lemma typeDRoot_injective (n : ℕ) : Function.Injective (typeDRoot n) := by
  intro α β h
  have ev : ∀ k : Fin n, typeDRoot n α ⟨typeDH n k, typeDH_mem_cartan n k⟩ = typeDRoot n β ⟨typeDH n k, typeDH_mem_cartan n k⟩ := fun k => LinearMap.congr_fun h _
  have hpair : ∀ {i j i' j' : Fin n}, i < j → i' < j' → ((if i' = i then (1 : ℚ) else 0) + (if j' = i then 1 else 0) = 1) →
      ((if i' = j then (1 : ℚ) else 0) + (if j' = j then 1 else 0) = 1) → i = i' ∧ j = j' := fun {i j i' j'} hij hij' hi hj => by
    have h1 : i' = i ∨ j' = i := by by_contra hne; push Not at hne; simp [hne.1, hne.2] at hi
    have h2 : i' = j ∨ j' = j := by by_contra hne; push Not at hne; simp [hne.1, hne.2] at hj
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [absurd rfl (ne_of_lt hij), ⟨rfl, rfl⟩, absurd hij' (lt_asymm hij), absurd rfl (ne_of_lt hij)]
  rcases α with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩) <;> rcases β with ⟨⟨i', j'⟩, hij'⟩ | (⟨⟨i', j'⟩, hij'⟩ | ⟨⟨i', j'⟩, hij'⟩)
  · have hi := ev i; have hj := ev j; simp only [typeDRoot_eval_typeDH, ↓reduceIte, hij.symm, hij, sub_zero, zero_sub] at hi hj
    have h1 : i' = i := by by_contra hne; simp only [hne, ↓reduceIte, zero_sub] at hi; split_ifs at hi <;> norm_num at hi
    have h2 : j' = j := by by_contra hne; simp only [hne, ↓reduceIte, sub_zero] at hj; split_ifs at hj <;> norm_num at hj
    subst h1; subst h2; rfl
  · exfalso; have hj := ev j; simp only [typeDRoot_eval_typeDH, ↓reduceIte, hij] at hj; split_ifs at hj <;> norm_num at hj
  · exfalso; have hi := ev i; simp only [typeDRoot_eval_typeDH, ↓reduceIte, hij.symm] at hi; split_ifs at hi <;> norm_num at hi
  · exfalso; have hj := ev j'; simp only [typeDRoot_eval_typeDH, ↓reduceIte, hij'] at hj; split_ifs at hj <;> norm_num at hj
  · have hi := ev i; have hj := ev j; simp only [typeDRoot_eval_typeDH, ↓reduceIte, ne_of_lt hij, ne_of_gt hij, add_zero, zero_add] at hi hj
    obtain ⟨rfl, rfl⟩ := hpair hij hij' hi.symm hj.symm; rfl
  · exfalso; have hi := ev i; simp only [typeDRoot_eval_typeDH, ↓reduceIte, ne_of_gt hij] at hi; split_ifs at hi <;> norm_num at hi
  · exfalso; have hi := ev i'; simp only [typeDRoot_eval_typeDH, ↓reduceIte, hij'.symm] at hi; split_ifs at hi <;> norm_num at hi
  · exfalso; have hi := ev i; simp only [typeDRoot_eval_typeDH, ↓reduceIte, ne_of_gt hij] at hi; split_ifs at hi <;> norm_num at hi
  · have hi := ev i; have hj := ev j; simp only [typeDRoot_eval_typeDH, ↓reduceIte, ne_of_lt hij, ne_of_gt hij, add_zero, zero_add, neg_inj] at hi hj
    obtain ⟨rfl, rfl⟩ := hpair hij hij' hi.symm hj.symm; rfl
/-- Exact Cartan Killing form on `Orthogonal.typeD (Fin n) ℚ`: `κ(H_i, H_j) = (4n - 4) δ_{ij}`. -/
theorem typeD_killingForm_typeDH (n : ℕ) (i j : Fin n) :
    killingForm ℚ (Orthogonal.typeD (Fin n) ℚ) (typeDH n i) (typeDH n j) = if i = j then (4 * (n : ℚ) - 4) else 0 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (typeDBasis n), Matrix.trace, Fintype.sum_sum_type]
  have hL : ∑ a : Fin n, Matrix.diag (LinearMap.toMatrix (typeDBasis n) (typeDBasis n)
      (LieAlgebra.ad ℚ _ (typeDH n i) ∘ₗ LieAlgebra.ad ℚ _ (typeDH n j))) (Sum.inl a) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply, typeDBasis_apply,
      typeDCartan_abelian n ⟨typeDH n j, typeDH_mem_cartan n j⟩ ⟨typeDH n a, typeDH_mem_cartan n a⟩]
  rw [hL, zero_add, ← typeD_root_sum_eq n i j]; refine Finset.sum_congr rfl fun α _ => ?_
  have hact : (LieAlgebra.ad ℚ _ (typeDH n i) ∘ₗ LieAlgebra.ad ℚ _ (typeDH n j)) (typeDBasis n (Sum.inr α)) =
      (typeDRoot n α ⟨typeDH n i, typeDH_mem_cartan n i⟩ * typeDRoot n α ⟨typeDH n j, typeDH_mem_cartan n j⟩) • typeDBasis n (Sum.inr α) := by
    change ⁅typeDH n i, ⁅typeDH n j, typeDBasis n (Sum.inr α)⁆⁆ = _; rw [typeDBasis_apply, Sum.elim_inr]
    have hj : ⁅typeDH n j, typeDRootVec n α⁆ = typeDRoot n α ⟨typeDH n j, typeDH_mem_cartan n j⟩ • typeDRootVec n α := (typeDRootSpaceDecomp n).isRootVec α ⟨typeDH n j, typeDH_mem_cartan n j⟩
    have hi : ⁅typeDH n i, typeDRootVec n α⁆ = typeDRoot n α ⟨typeDH n i, typeDH_mem_cartan n i⟩ • typeDRootVec n α := (typeDRootSpaceDecomp n).isRootVec α ⟨typeDH n i, typeDH_mem_cartan n i⟩
    rw [hj, lie_smul, hi, smul_smul, mul_comm]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hact, map_smul, (typeDBasis n).repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
/-- **Uniform `[LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ)]` for ALL `n ≥ 2`.** -/
theorem typeD_isKilling_of_two_le (n : ℕ) (hn : 2 ≤ n) : LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ) := by
  let e := Fintype.equivFin (TypeDRootIdx n); let Dfin := reindexDecomp (typeDRootSpaceDecomp n) e
  let bFin := (typeDBasis n).reindex (Equiv.sumCongr (Equiv.refl (Fin n)) e)
  have hbInl : ∀ i : Fin n, bFin (Sum.inl i) = typeDH n i := fun i => by simp [bFin, Module.Basis.reindex_apply, typeDBasis_apply]
  have hbH : ∀ i : Fin n, bFin (Sum.inl i) ∈ Dfin.H := fun i => hbInl i ▸ typeDH_mem_cartan n i
  have hbV : ∀ k, bFin (Sum.inr k) = Dfin.vec k := fun k => by simp [bFin, Module.Basis.reindex_apply, typeDBasis_apply, Dfin, reindexDecomp, typeDRootSpaceDecomp]
  have h4n : (4 * (n : ℚ) - 4) ≠ 0 := by have hq : (2 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn; linarith
  refine isKilling_of_rootBasis Dfin bFin hbH hbV (fun k => e (typeDPair n (e.symm k)))
    (fun k => by
      change typeDRoot n (e.symm (e (typeDPair n (e.symm k)))) = -typeDRoot n (e.symm k); rw [Equiv.symm_apply_apply]
      ext h; rcases e.symm k with ⟨⟨i, j⟩, _⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩) <;> simp [typeDPair, typeDRoot])
    (fun k₁ k₂ hk => e.symm.injective (typeDRoot_injective n hk)) (fun c hc j => ?_) (fun k => ?_)
  · have hj := hc j
    have hsum : ∀ a : Fin n, ∑ k, Dfin.root k ⟨bFin (Sum.inl a), hbH a⟩ * Dfin.root k ⟨bFin (Sum.inl j), hbH j⟩ = if a = j then (4 * (n : ℚ) - 4) else 0 := fun a => by
      simp_rw [show ∀ k, Dfin.root k ⟨bFin (Sum.inl a), hbH a⟩ * Dfin.root k ⟨bFin (Sum.inl j), hbH j⟩ =
        typeDRoot n (e.symm k) ⟨typeDH n a, typeDH_mem_cartan n a⟩ * typeDRoot n (e.symm k) ⟨typeDH n j, typeDH_mem_cartan n j⟩ from
        fun k => by simp only [Dfin, reindexDecomp, typeDRootSpaceDecomp, hbInl]; rfl]
      rw [Equiv.sum_comp e.symm (fun α => typeDRoot n α ⟨typeDH n a, typeDH_mem_cartan n a⟩ * typeDRoot n α ⟨typeDH n j, typeDH_mem_cartan n j⟩)]
      exact typeD_root_sum_eq n a j
    simp only [hsum, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj; exact (mul_eq_zero.mp hj).resolve_right h4n
  · simp only [Dfin, reindexDecomp, typeDRootSpaceDecomp, Equiv.symm_apply_apply]
    rcases e.symm k with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
    · exact ⟨⟨typeDH n j, typeDH_mem_cartan n j⟩, by change killingForm ℚ _ (typeDH n j) ⁅typeDE n j i, typeDE n i j⁆ ≠ 0; rw [bracket_typeDE_swap, map_sub, typeD_killingForm_typeDH, typeD_killingForm_typeDH]; simp [hij.symm, h4n]⟩
    · exact ⟨⟨typeDH n i, typeDH_mem_cartan n i⟩, by change killingForm ℚ _ (typeDH n i) ⁅typeDC n i j, typeDB n i j⁆ ≠ 0; rw [← lie_skew, bracket_typeDB_typeDC (ne_of_lt hij), neg_neg, map_add, typeD_killingForm_typeDH, typeD_killingForm_typeDH]; simp [ne_of_lt hij, h4n]⟩
    · exact ⟨⟨typeDH n i, typeDH_mem_cartan n i⟩, by change killingForm ℚ _ (typeDH n i) ⁅typeDB n i j, typeDC n i j⁆ ≠ 0; rw [bracket_typeDB_typeDC (ne_of_lt hij), map_neg, map_add, typeD_killingForm_typeDH, typeD_killingForm_typeDH]; simp [ne_of_lt hij]; exact fun h => h4n (by linarith)⟩
/-- **Uniform `[LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ)]` for ALL `n ≥ 3`.** -/
theorem typeD_isKilling (n : ℕ) (hn : 3 ≤ n) : LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ) := typeD_isKilling_of_two_le n (by omega)
/-- Typeclass instance `[LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ)]` whenever `n - 1 ≠ 0` (`n ≥ 2`). -/
instance instIsKillingTypeD (n : ℕ) [NeZero (n - 1)] : LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ) :=
  typeD_isKilling_of_two_le n (by have h := NeZero.ne (n - 1); omega)
end TypeDIsKilling

/-! ### 4. Simple `D_n` `sl₂`-Triples & Unconditional All-Rep Anomaly Freedom (`n ≥ 4`, `SO(8)`, `SO(10)`, `SO(12)`) -/
section TypeDAllRepsAnomalyFree
/-- Linear equivalence `typeDCartanLie n ≃ₗ[ℚ] (Fin n → ℚ)` extracting diagonal coordinates. -/
def typeDCartanEquiv (n : ℕ) : typeDCartanLie n ≃ₗ[ℚ] (Fin n → ℚ) where
  toFun h i := h.1.val (Sum.inl i) (Sum.inl i)
  invFun x := ⟨∑ i : Fin n, x i • typeDH n i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (typeDH_mem_cartan n i)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv h := Subtype.ext (typeDCartan_eq_sum ⟨h.1, h.2⟩).symm
  right_inv x := by funext i; simp [typeDH, typeDMk, Matrix.sum_apply, Matrix.single_apply, Finset.sum_ite_eq']
@[simp] private lemma typeDCartanEquiv_apply {n : ℕ} (h : typeDCartanLie n) (i : Fin n) :
    typeDCartanEquiv n h i = h.1.val (Sum.inl i) (Sum.inl i) := rfl
private lemma weyl_reflection_of_sl2Triple {L : Type*} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L] [LieAlgebra.IsKilling ℚ L]
    (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L] {hA : H} {e f : L}
    (ht : IsSl2Triple (hA : L) e f) (α : H → ℚ) (he : ∀ h : H, ⁅(h : L), e⁆ = α h • e) (hf : ∀ h : H, ⁅(h : L), f⁆ = (-α h) • f) :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H, w.coweightMap h = h - α h • hA := by
  let P := LieAlgebra.IsKilling.rootSystem H
  have he_mem : e ∈ LieAlgebra.rootSpace H α := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, he h]⟩
  have hf_mem : f ∈ LieAlgebra.rootSpace H (-α) := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, Pi.neg_apply, hf h]⟩
  let wt : LieModule.Weight ℚ H L := ⟨α, fun hbot => ht.e_ne_zero (by simpa [hbot] using he_mem)⟩
  have h1 := he hA; rw [ht.lie_h_e_smul (R := ℚ)] at h1
  have hα_hA : α hA = 2 := smul_left_injective ℚ ht.e_ne_zero h1.symm
  have hw_nz : wt.IsNonZero := fun hz => by have h0 : α hA = 0 := congrFun hz.eq hA; rw [hα_hA] at h0; norm_num at h0
  let r : H.root := ⟨wt, by simpa [LieSubalgebra.root] using hw_nz⟩
  have hcor : P.coroot r = hA := Subtype.ext (ht.h_eq_coroot hw_nz he_mem hf_mem).symm
  refine ⟨RootPairing.Equiv.reflection P r, P.reflection_mem_weylGroup r, fun h => ?_⟩
  change P.coreflection r h = h - α h • hA; rw [RootPairing.coreflection_apply, hcor]; rfl
private lemma reflect_sub_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → ℚ) (k : Fin n) :
    reflect (cartanBasisVec a - cartanBasisVec b) x k = x k - (x a - x b) * ((if k = a then 1 else 0) - (if k = b then 1 else 0)) := by
  have h1 : wdot (fun _ => 1) (cartanBasisVec a - cartanBasisVec b) x = x a - x b := by simp [wdot, cartanBasisVec, sub_mul, Finset.sum_sub_distrib]
  have h2 : wdot (fun _ => 1) (cartanBasisVec a - cartanBasisVec b) (cartanBasisVec a - cartanBasisVec b) = 2 := by simp [wdot, cartanBasisVec, mul_sub, Finset.sum_sub_distrib, hab, hab.symm]; ring
  simp only [reflect, wreflect, h1, h2, Pi.sub_apply, cartanBasisVec]; ring
private lemma reflect_add_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → ℚ) (k : Fin n) :
    reflect (cartanBasisVec a + cartanBasisVec b) x k = x k - (x a + x b) * ((if k = a then 1 else 0) + (if k = b then 1 else 0)) := by
  have h1 : wdot (fun _ => 1) (cartanBasisVec a + cartanBasisVec b) x = x a + x b := by simp [wdot, cartanBasisVec, add_mul, Finset.sum_add_distrib]
  have h2 : wdot (fun _ => 1) (cartanBasisVec a + cartanBasisVec b) (cartanBasisVec a + cartanBasisVec b) = 2 := by simp [wdot, cartanBasisVec, mul_add, Finset.sum_add_distrib, hab, hab.symm]; ring
  simp only [reflect, wreflect, h1, h2, Pi.add_apply, cartanBasisVec]; ring
/-- Every simple reflection in `dnSimples n` is realized inside `(IsKilling.rootSystem (typeDCartanLie n)).weylGroup`. -/
theorem typeD_simple_reflections_in_weylGroup (n : ℕ) (hn : 2 ≤ n) [LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ)] :
    ∀ f ∈ dnSimples n hn, ∃ w ∈ (LieAlgebra.IsKilling.rootSystem (typeDCartanLie n)).weylGroup,
      ∀ h : typeDCartanLie n, typeDCartanEquiv n (w.coweightMap h) = f (typeDCartanEquiv n h) := by
  rintro f (⟨i, hi, rfl⟩ | rfl)
  · let a : Fin n := ⟨i, by omega⟩; let b : Fin n := ⟨i + 1, hi⟩; have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    let hA : typeDCartanLie n := ⟨typeDH n a - typeDH n b, Submodule.sub_mem _ (typeDH_mem_cartan n a) (typeDH_mem_cartan n b)⟩
    have hA_val : ∀ k : Fin n, hA.1.val (Sum.inl k) (Sum.inl k) = (if k = a then 1 else 0) - (if k = b then 1 else 0) :=
      fun k => by simp [hA, typeDH, typeDMk, Matrix.single_apply, eq_comm]
    have ht : IsSl2Triple (hA : Orthogonal.typeD (Fin n) ℚ) (typeDE n a b) (typeDE n b a) :=
      ⟨fun hz => by have := congrArg (fun M : Orthogonal.typeD (Fin n) ℚ => M.val (Sum.inl a) (Sum.inl a)) hz; simp [hA_val, hab] at this,
       bracket_typeDE_swap a b,
       by rw [bracket_cartan_typeDE ⟨hA.1, hA.2⟩ a b, hA_val a, hA_val b]; simp [hab, hab.symm]; module,
       by rw [bracket_cartan_typeDE ⟨hA.1, hA.2⟩ b a, hA_val a, hA_val b]; simp [hab, hab.symm]; module⟩
    obtain ⟨w, hw, hwf⟩ := weyl_reflection_of_sl2Triple (typeDCartanLie n) ht
      (fun h => typeDCartanEquiv n h a - typeDCartanEquiv n h b) (fun h => bracket_cartan_typeDE ⟨h.1, h.2⟩ a b)
      (fun h => by rw [bracket_cartan_typeDE ⟨h.1, h.2⟩ b a]; congr 1; simp only [typeDCartanEquiv_apply]; ring)
    refine ⟨w, hw, fun h => ?_⟩; funext k; rw [hwf h, reflect_sub_apply hab]
    change h.1.val (Sum.inl k) (Sum.inl k) - (h.1.val (Sum.inl a) (Sum.inl a) - h.1.val (Sum.inl b) (Sum.inl b)) * hA.1.val (Sum.inl k) (Sum.inl k) = _; rw [hA_val k]; rfl
  · let a : Fin n := ⟨n - 2, by omega⟩; let b : Fin n := ⟨n - 1, by omega⟩; have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
    let hA : typeDCartanLie n := ⟨typeDH n a + typeDH n b, Submodule.add_mem _ (typeDH_mem_cartan n a) (typeDH_mem_cartan n b)⟩
    have hA_val : ∀ k : Fin n, hA.1.val (Sum.inl k) (Sum.inl k) = (if k = a then 1 else 0) + (if k = b then 1 else 0) :=
      fun k => by simp [hA, typeDH, typeDMk, Matrix.single_apply, eq_comm]
    have ht : IsSl2Triple (hA : Orthogonal.typeD (Fin n) ℚ) (typeDB n a b) (-typeDC n a b) :=
      ⟨fun hz => by have := congrArg (fun M : Orthogonal.typeD (Fin n) ℚ => M.val (Sum.inl a) (Sum.inl a)) hz; simp [hA_val, hab] at this,
       by rw [lie_neg, bracket_typeDB_typeDC hab, neg_neg],
       by rw [bracket_cartan_typeDB ⟨hA.1, hA.2⟩ a b, hA_val a, hA_val b]; simp [hab, hab.symm]; module,
       by rw [lie_neg, bracket_cartan_typeDC ⟨hA.1, hA.2⟩ a b, hA_val a, hA_val b]; simp [hab, hab.symm]; module⟩
    obtain ⟨w, hw, hwf⟩ := weyl_reflection_of_sl2Triple (typeDCartanLie n) ht
      (fun h => typeDCartanEquiv n h a + typeDCartanEquiv n h b) (fun h => bracket_cartan_typeDB ⟨h.1, h.2⟩ a b)
      (fun h => by rw [lie_neg, bracket_cartan_typeDC ⟨h.1, h.2⟩ a b, smul_neg]; rfl)
    refine ⟨w, hw, fun h => ?_⟩; funext k; rw [hwf h, reflect_add_apply hab]
    change h.1.val (Sum.inl k) (Sum.inl k) - (h.1.val (Sum.inl a) (Sum.inl a) + h.1.val (Sum.inl b) (Sum.inl b)) * hA.1.val (Sum.inl k) (Sum.inl k) = _; rw [hA_val k]; rfl

/-- **Headline Infinite-Family Theorem (`D_n = Orthogonal.typeD (Fin n) ℚ`, ALL `n ≥ 4`, Including `SO(10)`):**
For EVERY `n ≥ 4` and EVERY finite-dimensional `ρ : Orthogonal.typeD (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V`
(ZERO hypotheses on `ρ`!), `repSymCubicTraceK ℚ ρ x y z = 0` and `Tr_V((ρ x)³) = 0` — covering
BOTH `D_{2k}` (`-1 ∈ W`) and `D_{2k+1}` (`-1 ∉ W`, notably `SO(10) = D₅`) uniformly. -/
theorem so_even_ge_eight_all_fin_dim_reps_anomaly_free (n : ℕ) (hn : 4 ≤ n) {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Orthogonal.typeD (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.typeD (Fin n) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.typeD (Fin n) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) := by
  have : LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ) := typeD_isKilling n (by omega)
  exact isKilling_D_ge_four_all_reps_anomaly_free (typeDCartanLie n) hn (typeDCartanEquiv n) (typeD_simple_reflections_in_weylGroup n (by omega)) ρ
/-- Transfer corollary onto Mathlib's split-signature `Orthogonal.so' (Fin n) (Fin n) ℚ` (`n ≥ 4`). -/
theorem so'_even_ge_eight_all_fin_dim_reps_anomaly_free (n : ℕ) (hn : 4 ≤ n) {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Orthogonal.so' (Fin n) (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.so' (Fin n) (Fin n) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.so' (Fin n) (Fin n) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) := by
  let e := Orthogonal.typeDEquivSo' (Fin n) ℚ; obtain ⟨hAll, hCube⟩ := so_even_ge_eight_all_fin_dim_reps_anomaly_free n hn (ρ.comp e.toLieHom)
  exact ⟨fun x y z => by simpa [repSymCubicTraceK, e.apply_symm_apply] using hAll (e.symm x) (e.symm y) (e.symm z), fun x => by simpa [e.apply_symm_apply] using hCube (e.symm x)⟩
/-- **Headline Corollary (`SO(8) = D₄`):** every finite-dimensional rep of `Orthogonal.typeD (Fin 4) ℚ` is anomaly-free. -/
theorem so8_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Orthogonal.typeD (Fin 4) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.typeD (Fin 4) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.typeD (Fin 4) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  so_even_ge_eight_all_fin_dim_reps_anomaly_free 4 (by omega) ρ
/-- **Headline Corollary (`SO(10) = D₅` GUT, `-1 ∉ W(D₅)`):** every finite-dimensional rep of `Orthogonal.typeD (Fin 5) ℚ` is anomaly-free. -/
theorem so10_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Orthogonal.typeD (Fin 5) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.typeD (Fin 5) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.typeD (Fin 5) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  so_even_ge_eight_all_fin_dim_reps_anomaly_free 5 (by omega) ρ
/-- **Headline Corollary (`SO(12) = D₆`):** every finite-dimensional rep of `Orthogonal.typeD (Fin 6) ℚ` is anomaly-free. -/
theorem so12_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : Orthogonal.typeD (Fin 6) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : Orthogonal.typeD (Fin 6) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : Orthogonal.typeD (Fin 6) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  so_even_ge_eight_all_fin_dim_reps_anomaly_free 6 (by omega) ρ
/-- Non-vacuity witness: `so10_all_fin_dim_reps_anomaly_free` on the defining 10D vector rep of `SO(10)`. -/
theorem so10_stdRep_unconditional_anomaly_free :
    (∀ x y z : Orthogonal.typeD (Fin 5) ℚ, repSymCubicTraceK ℚ (matLieSubalgebraStdRep (Orthogonal.typeD (Fin 5) ℚ)) x y z = 0) ∧
    (∀ x : Orthogonal.typeD (Fin 5) ℚ, LinearMap.trace ℚ (Fin 5 ⊕ Fin 5 → ℚ) ((matLieSubalgebraStdRep (Orthogonal.typeD (Fin 5) ℚ) x) ^ 3) = 0) :=
  so10_all_fin_dim_reps_anomaly_free (matLieSubalgebraStdRep (Orthogonal.typeD (Fin 5) ℚ))
end TypeDAllRepsAnomalyFree
end EverythingIsALie.Lie.Anomalies