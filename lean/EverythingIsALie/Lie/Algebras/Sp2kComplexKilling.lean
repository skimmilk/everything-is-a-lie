/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Basic

/-!
# All-Rank Complex Symplectic Lie Algebra `sp(2k, ℂ)`: Chevalley Basis, Killing Form, and Cartan Subalgebra

Establishes uniformly for every `k : ℕ`:
1. `Sp2kC k := LieAlgebra.Symplectic.sp (Fin k) ℂ` with Chevalley generators (`sp2kH`, `sp2kE`,
   `sp2kB`, `sp2kC`), conjugate-transpose involution `sp2kConjTranspose`, and `sp2k_decomp`.
2. Exact all-rank Killing form `killingForm ℂ (Sp2kC k) X Y = (2 * k + 2) * Tr(X * Y)` and
   `[LieAlgebra.IsKilling ℂ (Sp2kC k)]`.
3. Diagonal Cartan subalgebra `sp2kCartanLie k` (`[IsCartanSubalgebra]`), weight functionals
   `sp2kWtFun`, and exact Cartan bracket formulas on `sp2kE`, `sp2kB`, and `sp2kC`.
-/

namespace EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module

noncomputable section

abbrev Sp2kC (k : ℕ) := LieAlgebra.Symplectic.sp (Fin k) ℂ
private abbrev Mat2kS (k : ℕ) := Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ
private abbrev MatkC (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

/-! ### 1. Matrix Characterization, Chevalley Basis, and Decomposition -/

lemma sp2k_mem_iff {k : ℕ} (M : Mat2kS k) :
    M ∈ Sp2kC k ↔ Mᵀ * Matrix.J (Fin k) ℂ + Matrix.J (Fin k) ℂ * M = 0 := by
  rw [Sp2kC, Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma sp2kMk_mem {k : ℕ} (A B C : MatkC k) (hB : Bᵀ = B) (hC : Cᵀ = C) :
    Matrix.fromBlocks A B C (-Aᵀ) ∈ Sp2kC k := by
  rw [sp2k_mem_iff, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp [hB, hC, ← Matrix.fromBlocks_zero]

/-- Construct `fromBlocks A B C (-Aᵀ) ∈ sp(2k, ℂ)` for symmetric `B, C`. -/
def sp2kMk {k : ℕ} (A B C : MatkC k) (hB : Bᵀ = B) (hC : Cᵀ = C) : Sp2kC k :=
  ⟨Matrix.fromBlocks A B C (-Aᵀ), sp2kMk_mem A B C hB hC⟩

lemma sp2k_entry_relations {k : ℕ} (X : Sp2kC k) :
    (∀ i j : Fin k, X.val (Sum.inr i) (Sum.inr j) = -X.val (Sum.inl j) (Sum.inl i)) ∧
    (∀ i j : Fin k, X.val (Sum.inl i) (Sum.inr j) = X.val (Sum.inl j) (Sum.inr i)) ∧
    (∀ i j : Fin k, X.val (Sum.inr i) (Sum.inl j) = X.val (Sum.inr j) (Sum.inl i)) := by
  have h0 := (sp2k_mem_iff X.val).mp X.2
  rw [← Matrix.fromBlocks_toBlocks X.val, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero] at h0
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero] at h0
  obtain ⟨hC, hAD, _, hB⟩ := Matrix.fromBlocks_inj.mp h0
  exact ⟨fun i j => by have h := congrFun (congrFun hAD i) j; simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] at h; linear_combination -h,
    fun i j => by have h := congrFun (congrFun hB j) i; simp [Matrix.toBlocks₁₂] at h; linear_combination -h,
    fun i j => by have h := congrFun (congrFun hC i) j; simp [Matrix.toBlocks₂₁] at h; linear_combination -h⟩

/-- Symmetric unit matrix in `Mat_k(ℂ)` with `1` at `(i, j)` and `(j, i)`. -/
def sp2kSymSingle {k : ℕ} (i j : Fin k) : MatkC k :=
  Matrix.of fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (1 : ℂ) else 0
private lemma sp2kSymSingle_T {k : ℕ} (i j : Fin k) : (sp2kSymSingle i j)ᵀ = sp2kSymSingle i j := by
  ext a b; simp [sp2kSymSingle, or_comm, and_comm]

/-- Standard Chevalley basis elements of `Sp2kC k = sp(2k, ℂ)`. -/
def sp2kH {k : ℕ} (i : Fin k) : Sp2kC k := sp2kMk (Matrix.single i i 1) 0 0 Matrix.transpose_zero Matrix.transpose_zero
def sp2kE {k : ℕ} (i j : Fin k) : Sp2kC k := sp2kMk (Matrix.single i j 1) 0 0 Matrix.transpose_zero Matrix.transpose_zero
def sp2kB {k : ℕ} (i j : Fin k) : Sp2kC k := sp2kMk 0 (sp2kSymSingle i j) 0 (sp2kSymSingle_T i j) Matrix.transpose_zero
def sp2kC {k : ℕ} (i j : Fin k) : Sp2kC k := sp2kMk 0 0 (sp2kSymSingle i j) Matrix.transpose_zero (sp2kSymSingle_T i j)

abbrev Sp2kLeIdx (k : ℕ) := {p : Fin k × Fin k // p.1 ≤ p.2}
private abbrev Sp2kBasisIdx (k : ℕ) := (Fin k × Fin k) ⊕ (Sp2kLeIdx k ⊕ Sp2kLeIdx k)

lemma sp2k_sum_val {k : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Sp2kC k) :
    (∑ x ∈ s, g x).val = ∑ x ∈ s, (g x).val := by
  classical induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((g a).val + ·) ih

/-- Conjugate transpose preserves `Sp2kC k = sp(2k, ℂ)`. -/
def sp2kConjTranspose {k : ℕ} (X : Sp2kC k) : Sp2kC k :=
  ⟨X.valᴴ, (sp2k_mem_iff X.valᴴ).mpr <| by
    obtain ⟨hAD, hB, hC⟩ := sp2k_entry_relations X
    ext (i | i) (j | j) <;>
      simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.conjTranspose_apply, Matrix.one_apply, hAD, hB, hC]⟩

private lemma sp2k_symSingle_sum {k : ℕ} (f : Sp2kLeIdx k → ℂ) (r c : Fin k) :
    ∑ p : Sp2kLeIdx k, f p * (if (r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1) then (1 : ℂ) else 0) =
      f (if h : r ≤ c then ⟨(r, c), h⟩ else ⟨(c, r), le_of_not_ge h⟩) := by
  let p₀ : Sp2kLeIdx k := if h : r ≤ c then ⟨(r, c), h⟩ else ⟨(c, r), le_of_not_ge h⟩
  rw [Finset.sum_eq_single p₀]
  · by_cases h : r ≤ c <;> simp [p₀, h]
  · intro p _ hp
    have hnot : ¬((r = p.1.1 ∧ c = p.1.2) ∨ (r = p.1.2 ∧ c = p.1.1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hp (Subtype.ext (by dsimp only [p₀]; split_ifs with h; { exact Prod.ext h1.symm h2.symm }; { exfalso; exact h (h1 ▸ h2 ▸ p.2) }))
      · exact hp (Subtype.ext (by
          dsimp only [p₀]; split_ifs with h
          · have : r = c := le_antisymm h (h1 ▸ h2 ▸ p.2); exact Prod.ext (h2.symm.trans this.symm) (h1.symm.trans this)
          · exact Prod.ext h2.symm h1.symm))
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit Chevalley decomposition of every element `X ∈ sp(2k, ℂ)`. -/
lemma sp2k_decomp {k : ℕ} (X : Sp2kC k) :
    X = (∑ p : Fin k × Fin k, X.val (Sum.inl p.1) (Sum.inl p.2) • sp2kE p.1 p.2) +
        (∑ p : Sp2kLeIdx k, X.val (Sum.inl p.1.1) (Sum.inr p.1.2) • sp2kB p.1.1 p.1.2) +
        (∑ p : Sp2kLeIdx k, X.val (Sum.inr p.1.1) (Sum.inl p.1.2) • sp2kC p.1.1 p.1.2) := by
  obtain ⟨hAD, hB, hC⟩ := sp2k_entry_relations X
  apply Subtype.ext; ext a b
  change X.val a b = (∑ p : Fin k × Fin k, X.val (Sum.inl p.1) (Sum.inl p.2) • sp2kE p.1 p.2).val a b +
    (∑ p : Sp2kLeIdx k, X.val (Sum.inl p.1.1) (Sum.inr p.1.2) • sp2kB p.1.1 p.1.2).val a b +
    (∑ p : Sp2kLeIdx k, X.val (Sum.inr p.1.1) (Sum.inl p.1.2) • sp2kC p.1.1 p.1.2).val a b
  rw [sp2k_sum_val, sp2k_sum_val, sp2k_sum_val, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
  rcases a with r | r <;> rcases b with c | c
  · simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kE, sp2kB, sp2kC, sp2kMk,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (r, c) (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
      (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
  · simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kE, sp2kB, sp2kC, sp2kMk,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sp2kSymSingle, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [sp2k_symSingle_sum (fun p => X.val (Sum.inl p.1.1) (Sum.inr p.1.2)) r c]; split_ifs <;> simp [hB]
  · simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kE, sp2kB, sp2kC, sp2kMk,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, sp2kSymSingle, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [sp2k_symSingle_sum (fun p => X.val (Sum.inr p.1.1) (Sum.inl p.1.2)) r c]; split_ifs <;> simp [hC]
  · simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kE, sp2kB, sp2kC, sp2kMk,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, mul_zero, neg_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (c, r) (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
      (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single, hAD]

/-! ### 2. Exact All-Rank Killing Form and `[LieAlgebra.IsKilling ℂ (Sp2kC k)]` -/

private def sp2kBasisVec {k : ℕ} : Sp2kBasisIdx k → Sp2kC k
  | Sum.inl p => sp2kE p.1 p.2 | Sum.inr (Sum.inl p) => sp2kB p.1.1 p.1.2 | Sum.inr (Sum.inr p) => sp2kC p.1.1 p.1.2

private def sp2kCoordEquiv (k : ℕ) : Sp2kC k ≃ₗ[ℂ] (Sp2kBasisIdx k → ℂ) where
  toFun X
    | Sum.inl p => X.val (Sum.inl p.1) (Sum.inl p.2)
    | Sum.inr (Sum.inl p) => X.val (Sum.inl p.1.1) (Sum.inr p.1.2)
    | Sum.inr (Sum.inr p) => X.val (Sum.inr p.1.1) (Sum.inl p.1.2)
  invFun f := ∑ idx : Sp2kBasisIdx k, f idx • sp2kBasisVec idx
  left_inv X := by dsimp only; rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]; exact (sp2k_decomp X).symm
  right_inv f := by
    dsimp only; ext idx; rcases idx with ⟨r, c⟩ | ⟨⟨r, c⟩, hrc⟩ | ⟨⟨r, c⟩, hrc⟩
    · change (∑ idx : Sp2kBasisIdx k, f idx • sp2kBasisVec idx).val (Sum.inl r) (Sum.inl c) = f (Sum.inl (r, c))
      rw [sp2k_sum_val, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [sp2kBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kE, sp2kB, sp2kC, sp2kMk,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (r, c) (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
        (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
    · change (∑ idx : Sp2kBasisIdx k, f idx • sp2kBasisVec idx).val (Sum.inl r) (Sum.inr c) = f (Sum.inr (Sum.inl ⟨(r, c), hrc⟩))
      rw [sp2k_sum_val, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [sp2kBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kE, sp2kB, sp2kC, sp2kMk,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sp2kSymSingle, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
      rw [sp2k_symSingle_sum (fun p => f (Sum.inr (Sum.inl p))) r c, dif_pos hrc]
    · change (∑ idx : Sp2kBasisIdx k, f idx • sp2kBasisVec idx).val (Sum.inr r) (Sum.inl c) = f (Sum.inr (Sum.inr ⟨(r, c), hrc⟩))
      rw [sp2k_sum_val, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [sp2kBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kE, sp2kB, sp2kC, sp2kMk,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, sp2kSymSingle, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [sp2k_symSingle_sum (fun p => f (Sum.inr (Sum.inr p))) r c, dif_pos hrc]
  map_add' _ _ := by ext idx; rcases idx with _ | _ | _ <;> rfl
  map_smul' _ _ := by ext idx; rcases idx with _ | _ | _ <;> rfl

private def sp2kBasis (k : ℕ) : Module.Basis (Sp2kBasisIdx k) ℂ (Sp2kC k) := Basis.ofEquivFun (sp2kCoordEquiv k)
private lemma sp2kBasis_eq {k : ℕ} (idx : Sp2kBasisIdx k) : sp2kBasis k idx = sp2kBasisVec idx := by
  have hL : sp2kBasis k idx = (sp2kCoordEquiv k).symm (Pi.single idx 1) := by
    apply (sp2kCoordEquiv k).injective; rw [(sp2kCoordEquiv k).apply_symm_apply]; ext j
    rw [sp2kBasis, ← Basis.ofEquivFun_repr_apply, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]; simp [eq_comm]
  rw [hL]; change ∑ j : Sp2kBasisIdx k, Pi.single (M := fun _ => ℂ) idx (1 : ℂ) j • sp2kBasisVec j = sp2kBasisVec idx
  rw [Finset.sum_eq_single idx (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp

private def sp2kB2 {k : ℕ} (i j : Fin k) : Sp2kC k :=
  sp2kMk 0 (Matrix.single i j 1 + Matrix.single j i 1) 0 (by ext a b; simp [Matrix.single, and_comm, add_comm]) Matrix.transpose_zero
private def sp2kC2 {k : ℕ} (i j : Fin k) : Sp2kC k :=
  sp2kMk 0 0 (Matrix.single i j 1 + Matrix.single j i 1) Matrix.transpose_zero (by ext a b; simp [Matrix.single, and_comm, add_comm])

private lemma sp2kB2_eq {k : ℕ} (i j : Fin k) : sp2kB2 i j = if i = j then (2 : ℂ) • sp2kB i j else sp2kB i j := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; apply Subtype.ext; ext (a | a) (b | b) <;> simp [sp2kB2, sp2kB, sp2kMk, sp2kSymSingle, Matrix.single]
    by_cases h : i = a ∧ i = b; · obtain ⟨rfl, rfl⟩ := h; simp; norm_num
    · have h' : ¬(a = i ∧ b = i) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp [h, h']
  · rw [if_neg hij]; apply Subtype.ext; ext (a | a) (b | b) <;> simp [sp2kB2, sp2kB, sp2kMk, sp2kSymSingle, Matrix.single]
    by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; simp [hij, Ne.symm hij]
    · by_cases h2 : j = a ∧ i = b; · obtain ⟨rfl, rfl⟩ := h2; simp [hij, Ne.symm hij]
      · have h1' : ¬(a = i ∧ b = j) := fun ⟨ha, hb⟩ => h1 ⟨ha.symm, hb.symm⟩
        have h2' : ¬(a = j ∧ b = i) := fun ⟨ha, hb⟩ => h2 ⟨ha.symm, hb.symm⟩
        simp [h1, h2, h1', h2']

private lemma sp2kC2_eq {k : ℕ} (i j : Fin k) : sp2kC2 i j = if i = j then (2 : ℂ) • sp2kC i j else sp2kC i j := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; apply Subtype.ext; ext (a | a) (b | b) <;> simp [sp2kC2, sp2kC, sp2kMk, sp2kSymSingle, Matrix.single]
    by_cases h : i = a ∧ i = b; · obtain ⟨rfl, rfl⟩ := h; simp; norm_num
    · have h' : ¬(a = i ∧ b = i) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
      simp [h, h']
  · rw [if_neg hij]; apply Subtype.ext; ext (a | a) (b | b) <;> simp [sp2kC2, sp2kC, sp2kMk, sp2kSymSingle, Matrix.single]
    by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; simp [hij, Ne.symm hij]
    · by_cases h2 : j = a ∧ i = b; · obtain ⟨rfl, rfl⟩ := h2; simp [hij, Ne.symm hij]
      · have h1' : ¬(a = i ∧ b = j) := fun ⟨ha, hb⟩ => h1 ⟨ha.symm, hb.symm⟩
        have h2' : ¬(a = j ∧ b = i) := fun ⟨ha, hb⟩ => h2 ⟨ha.symm, hb.symm⟩
        simp [h1, h2, h1', h2']

private lemma sum_le_twice {k : ℕ} (f : Fin k → Fin k → ℂ) (hsym : ∀ i j, f j i = f i j) :
    2 * (∑ p : Sp2kLeIdx k, f p.1.1 p.1.2) = (∑ i : Fin k, ∑ j : Fin k, f i j) + ∑ i : Fin k, f i i := by
  have h1 : ∑ p : Sp2kLeIdx k, f p.1.1 p.1.2 = ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2), f p.1 p.2 :=
    (Finset.sum_subtype _ (fun _ => by simp) fun p : Fin k × Fin k => f p.1 p.2).symm
  have hsplit : Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≤ p.2) =
      Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2) ∪ Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2) := by
    ext p; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2 :=
    Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩) (fun p _ => (hsym p.1 p.2).symm)
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2), f p.1 p.2 = ∑ i : Fin k, f i i :=
    Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
      (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩) (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
  have hall : ∑ i : Fin k, ∑ j : Fin k, f i j = (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p.1 p.2) + (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2), f p.1 p.2) := by
    rw [← Fintype.sum_prod_type']
    have hunion : (Finset.univ : Finset (Fin k × Fin k)) = (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) ∪ Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2) := by
      ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)
    conv_lhs => rw [hunion]
    rw [Finset.sum_union, Finset.sum_union]
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    · exact Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_gt h1 h2⟩
  rw [h1, hsplit, Finset.sum_union hdisj, hall, hgt, hdiag]; ring

private lemma sp2k_ad2_val {k : ℕ} (X Y Z : Sp2kC k) :
    ⁅X, ⁅Y, Z⁆⁆.val = X.val * Y.val * Z.val - X.val * Z.val * Y.val - Y.val * Z.val * X.val + Z.val * (Y.val * X.val) := by
  change X.val * (Y.val * Z.val - Z.val * Y.val) - (Y.val * Z.val - Z.val * Y.val) * X.val = _
  simp only [mul_sub, sub_mul, Matrix.mul_assoc]; abel

private lemma sp2k_mul_single_E {k : ℕ} (P Q : Mat2kS k) (i j r c : Fin k) :
    (P * (sp2kE i j).val * Q) (Sum.inl r) (Sum.inl c) =
      P (Sum.inl r) (Sum.inl i) * Q (Sum.inl j) (Sum.inl c) - P (Sum.inl r) (Sum.inr j) * Q (Sum.inr i) (Sum.inl c) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, sp2kE, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.single, Matrix.of_apply, mul_zero, add_zero, zero_add, mul_ite, mul_one, mul_neg, neg_mul,
    Finset.sum_const_zero, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp [Finset.sum_ite_eq]

private lemma sp2k_mul_single_B2 {k : ℕ} (P Q : Mat2kS k) (i j r c : Fin k) :
    (P * (sp2kB2 i j).val * Q) (Sum.inl r) (Sum.inr c) =
      P (Sum.inl r) (Sum.inl i) * Q (Sum.inr j) (Sum.inr c) + P (Sum.inl r) (Sum.inl j) * Q (Sum.inr i) (Sum.inr c) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, sp2kB2, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.single, Matrix.of_apply, neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_const_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sp2k_mul_single_C2 {k : ℕ} (P Q : Mat2kS k) (i j r c : Fin k) :
    (P * (sp2kC2 i j).val * Q) (Sum.inr r) (Sum.inl c) =
      P (Sum.inr r) (Sum.inr i) * Q (Sum.inl j) (Sum.inl c) + P (Sum.inr r) (Sum.inr j) * Q (Sum.inl i) (Sum.inl c) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, sp2kC2, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.single, Matrix.of_apply, neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_const_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact all-rank Killing form identity `killingForm ℂ (Sp2kC k) X Y = (2 * k + 2) * Tr(X * Y)`. -/
theorem sp2k_killingForm_eq {k : ℕ} (X Y : Sp2kC k) :
    killingForm ℂ (Sp2kC k) X Y = (2 * k + 2 : ℂ) * Matrix.trace (X.val * Y.val) := by
  obtain ⟨hXAD, hXB, hXC⟩ := sp2k_entry_relations X; obtain ⟨hYAD, hYB, hYC⟩ := sp2k_entry_relations Y
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ (sp2kBasis k), Matrix.trace]
  have hdiag (idx : Sp2kBasisIdx k) :
      LinearMap.toMatrix (sp2kBasis k) (sp2kBasis k) (LieAlgebra.ad ℂ (Sp2kC k) X ∘ₗ LieAlgebra.ad ℂ (Sp2kC k) Y) idx idx =
        sp2kCoordEquiv k ⁅X, ⁅Y, sp2kBasisVec idx⁆⁆ idx := by
    rw [LinearMap.toMatrix_apply, sp2kBasis_eq, sp2kBasis, Basis.ofEquivFun_repr_apply]; rfl
  simp_rw [Matrix.diag_apply, hdiag, Fintype.sum_sum_type]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have hBsum : 2 * (∑ p : Sp2kLeIdx k, ⁅X, ⁅Y, sp2kB p.1.1 p.1.2⁆⁆.val (Sum.inl p.1.1) (Sum.inr p.1.2)) =
      ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, sp2kB2 i j⁆⁆.val (Sum.inl i) (Sum.inr j) := by
    have hsym (i j : Fin k) : ⁅X, ⁅Y, sp2kB j i⁆⁆.val (Sum.inl j) (Sum.inr i) = ⁅X, ⁅Y, sp2kB i j⁆⁆.val (Sum.inl i) (Sum.inr j) := by
      rw [show sp2kB j i = sp2kB i j from Subtype.ext <| by ext (a | a) (b | b) <;> simp [sp2kB, sp2kMk, sp2kSymSingle, or_comm]]
      exact (sp2k_entry_relations _).2.1 j i
    rw [sum_le_twice (fun i j => ⁅X, ⁅Y, sp2kB i j⁆⁆.val (Sum.inl i) (Sum.inr j)) hsym]
    have h2 (i j : Fin k) : ⁅X, ⁅Y, sp2kB2 i j⁆⁆.val (Sum.inl i) (Sum.inr j) =
        ⁅X, ⁅Y, sp2kB i j⁆⁆.val (Sum.inl i) (Sum.inr j) + if i = j then ⁅X, ⁅Y, sp2kB i j⁆⁆.val (Sum.inl i) (Sum.inr j) else 0 := by
      rw [sp2kB2_eq]; split_ifs with h; { rw [lie_smul, lie_smul]; change (2 : ℂ) * _ = _; ring }; rw [add_zero]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hCsum : 2 * (∑ p : Sp2kLeIdx k, ⁅X, ⁅Y, sp2kC p.1.1 p.1.2⁆⁆.val (Sum.inr p.1.1) (Sum.inl p.1.2)) =
      ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, sp2kC2 i j⁆⁆.val (Sum.inr i) (Sum.inl j) := by
    have hsym (i j : Fin k) : ⁅X, ⁅Y, sp2kC j i⁆⁆.val (Sum.inr j) (Sum.inl i) = ⁅X, ⁅Y, sp2kC i j⁆⁆.val (Sum.inr i) (Sum.inl j) := by
      rw [show sp2kC j i = sp2kC i j from Subtype.ext <| by ext (a | a) (b | b) <;> simp [sp2kC, sp2kMk, sp2kSymSingle, or_comm]]
      exact (sp2k_entry_relations _).2.2 j i
    rw [sum_le_twice (fun i j => ⁅X, ⁅Y, sp2kC i j⁆⁆.val (Sum.inr i) (Sum.inl j)) hsym]
    have h2 (i j : Fin k) : ⁅X, ⁅Y, sp2kC2 i j⁆⁆.val (Sum.inr i) (Sum.inl j) =
        ⁅X, ⁅Y, sp2kC i j⁆⁆.val (Sum.inr i) (Sum.inl j) + if i = j then ⁅X, ⁅Y, sp2kC i j⁆⁆.val (Sum.inr i) (Sum.inl j) else 0 := by
      rw [sp2kC2_eq]; split_ifs with h; { rw [lie_smul, lie_smul]; change (2 : ℂ) * _ = _; ring }; rw [add_zero]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change 2 * ((∑ p : Fin k × Fin k, ⁅X, ⁅Y, sp2kE p.1 p.2⁆⁆.val (Sum.inl p.1) (Sum.inl p.2)) +
      ((∑ p : Sp2kLeIdx k, ⁅X, ⁅Y, sp2kB p.1.1 p.1.2⁆⁆.val (Sum.inl p.1.1) (Sum.inr p.1.2)) +
       (∑ p : Sp2kLeIdx k, ⁅X, ⁅Y, sp2kC p.1.1 p.1.2⁆⁆.val (Sum.inr p.1.1) (Sum.inl p.1.2)))) = _
  rw [mul_add, mul_add, hBsum, hCsum, Fintype.sum_prod_type]
  set AA : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl i) (Sum.inl j) * Y.val (Sum.inl j) (Sum.inl i)
  set BC : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl i) (Sum.inr j) * Y.val (Sum.inr j) (Sum.inl i)
  set CB : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr i) (Sum.inl j) * Y.val (Sum.inl j) (Sum.inr i)
  set sX : ℂ := ∑ i : Fin k, X.val (Sum.inl i) (Sum.inl i); set sY : ℂ := ∑ i : Fin k, Y.val (Sum.inl i) (Sum.inl i)
  have hXY1 : ∑ i : Fin k, (X.val * Y.val) (Sum.inl i) (Sum.inl i) = AA + BC := by simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl
  have hXY2 : ∑ i : Fin k, (X.val * Y.val) (Sum.inr i) (Sum.inr i) = CB + AA := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib, hXAD, hYAD, neg_mul, mul_neg, neg_neg]
    congr 1; rw [Finset.sum_comm]
  have hYX1 : ∑ i : Fin k, (Y.val * X.val) (Sum.inl i) (Sum.inl i) = AA + CB := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
    congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hYX2 : ∑ i : Fin k, (Y.val * X.val) (Sum.inr i) (Sum.inr i) = BC + AA := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib, hXAD, hYAD, neg_mul, mul_neg, neg_neg]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hTr : Matrix.trace (X.val * Y.val) = 2 * AA + BC + CB := by
    rw [Matrix.trace, Fintype.sum_sum_type]; simp only [Matrix.diag_apply]; rw [hXY1, hXY2]; ring
  have hs1 : ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) = sX * sY := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hs2 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) = sX * sY := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hE : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, sp2kE i j⁆⁆.val (Sum.inl i) (Sum.inl j) = (k : ℂ) * (AA + BC) + (k : ℂ) * (AA + CB) - 2 * sX * sY + BC + CB := by
    have ht (i j : Fin k) : ⁅X, ⁅Y, sp2kE i j⁆⁆.val (Sum.inl i) (Sum.inl j) = (X.val * Y.val) (Sum.inl i) (Sum.inl i) + (Y.val * X.val) (Sum.inl j) (Sum.inl j) -
        X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) + X.val (Sum.inl i) (Sum.inr j) * Y.val (Sum.inr j) (Sum.inl i) -
        Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) + Y.val (Sum.inl i) (Sum.inr j) * X.val (Sum.inr j) (Sum.inl i) := by
      rw [sp2k_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := sp2k_mul_single_E (X.val * Y.val) 1 i j i j; have h2 := sp2k_mul_single_E X.val Y.val i j i j
      have h3 := sp2k_mul_single_E Y.val X.val i j i j; have h4 := sp2k_mul_single_E 1 (Y.val * X.val) i j i j
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, not_false_eq_true, mul_one, one_mul, mul_zero, zero_mul, sub_zero, hYC i j, hXC i j] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl i) (Sum.inr j) * X.val (Sum.inr j) (Sum.inl i) = CB := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY1, hYX1, hs1, hs2, hs3]; ring
  have hB : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, sp2kB2 i j⁆⁆.val (Sum.inl i) (Sum.inr j) = ((k : ℂ) + 1) * (AA + BC) + ((k : ℂ) + 1) * (BC + AA) + 2 * sX * sY + 2 * AA := by
    have ht (i j : Fin k) : ⁅X, ⁅Y, sp2kB2 i j⁆⁆.val (Sum.inl i) (Sum.inr j) = ((X.val * Y.val) (Sum.inl i) (Sum.inl i) + if i = j then (X.val * Y.val) (Sum.inl i) (Sum.inl i) else 0) +
        ((Y.val * X.val) (Sum.inr j) (Sum.inr j) + if i = j then (Y.val * X.val) (Sum.inr i) (Sum.inr i) else 0) +
        X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) + X.val (Sum.inl i) (Sum.inl j) * Y.val (Sum.inl j) (Sum.inl i) +
        Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) + Y.val (Sum.inl i) (Sum.inl j) * X.val (Sum.inl j) (Sum.inl i) := by
      rw [sp2k_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := sp2k_mul_single_B2 (X.val * Y.val) 1 i j i j; have h2 := sp2k_mul_single_B2 X.val Y.val i j i j
      have h3 := sp2k_mul_single_B2 Y.val X.val i j i j; have h4 := sp2k_mul_single_B2 1 (Y.val * X.val) i j i j
      simp only [Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, hXAD, hYAD] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; by_cases h : i = j <;> [ (subst h; simp; ring); (simp [h]; ring) ]
    simp only [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl i) (Sum.inl j) * X.val (Sum.inl j) (Sum.inl i) = AA := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY1, hYX2, hs1, hs2, hs3]; ring
  have hC : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, sp2kC2 i j⁆⁆.val (Sum.inr i) (Sum.inl j) = ((k : ℂ) + 1) * (CB + AA) + ((k : ℂ) + 1) * (AA + CB) + 2 * sX * sY + 2 * AA := by
    have ht (i j : Fin k) : ⁅X, ⁅Y, sp2kC2 i j⁆⁆.val (Sum.inr i) (Sum.inl j) = ((X.val * Y.val) (Sum.inr i) (Sum.inr i) + if i = j then (X.val * Y.val) (Sum.inr i) (Sum.inr i) else 0) +
        ((Y.val * X.val) (Sum.inl j) (Sum.inl j) + if i = j then (Y.val * X.val) (Sum.inl i) (Sum.inl i) else 0) +
        X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) + X.val (Sum.inl j) (Sum.inl i) * Y.val (Sum.inl i) (Sum.inl j) +
        Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) + Y.val (Sum.inl j) (Sum.inl i) * X.val (Sum.inl i) (Sum.inl j) := by
      rw [sp2k_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := sp2k_mul_single_C2 (X.val * Y.val) 1 i j i j; have h2 := sp2k_mul_single_C2 X.val Y.val i j i j
      have h3 := sp2k_mul_single_C2 Y.val X.val i j i j; have h4 := sp2k_mul_single_C2 1 (Y.val * X.val) i j i j
      simp only [Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, hXAD, hYAD] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; by_cases h : i = j <;> [ (subst h; simp; ring); (simp [h]; ring) ]
    simp only [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl j) (Sum.inl i) * Y.val (Sum.inl i) (Sum.inl j) = AA := by rw [Finset.sum_comm]
    have hs4 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl j) (Sum.inl i) * X.val (Sum.inl i) (Sum.inl j) = AA := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY2, hYX1, hs1, hs2, hs3, hs4]; ring
  rw [hE, hB, hC, hTr]; ring

/-- All-rank `Sp2kC k = sp(2k, ℂ)` satisfies Mathlib's `LieAlgebra.IsKilling ℂ (Sp2kC k)`. -/
instance sp2kC_isKilling (k : ℕ) : LieAlgebra.IsKilling ℂ (Sp2kC k) := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have htr0 : Matrix.trace (A.val * A.valᴴ) = 0 := by
    have h0 := hA (sp2kConjTranspose A)
    rw [sp2k_killingForm_eq, show (sp2kConjTranspose A).val = A.valᴴ from rfl, Matrix.trace_mul_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (show 2 * k + 2 ≠ 0 by omega))
  have hre : ∑ i : Fin k ⊕ Fin k, ∑ j : Fin k ⊕ Fin k, ‖A.val i j‖ ^ 2 = 0 := by
    have h0 : (Matrix.trace (A.val * A.valᴴ)).re = 0 := by rw [htr0]; rfl
    rw [Matrix.trace, Complex.re_sum] at h0; refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.conjTranspose_apply, show A.val i j * star (A.val i j) = ((‖A.val i j‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.mul_conj']; norm_cast]
      exact (Complex.ofReal_re _).symm
  apply Subtype.ext; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A.val a b‖).mp hre i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖A.val i b‖).mp hi j (Finset.mem_univ j)))

/-! ### 3. Diagonal Cartan Subalgebra, Weight Functionals, and Cartan Brackets -/

/-- Diagonal Cartan subalgebra `sp2kCartanLie k ⊂ Sp2kC k`. -/
def sp2kCartanLie (k : ℕ) : LieSubalgebra ℂ (Sp2kC k) where
  carrier := {H : Sp2kC k | ∀ a b : Fin k ⊕ Fin k, a ≠ b → H.val a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy a b hab := by change x.val a b + y.val a b = 0; rw [hx a b hab, hy a b hab, add_zero]
  smul_mem' c {x} hx a b hab := by change c * x.val a b = 0; rw [hx a b hab, mul_zero]
  lie_mem' {x y} hx hy := by
    have h0 : ⁅x, y⁆ = 0 := Subtype.ext <| Matrix.ext fun a b => by
      change (x.val * y.val - y.val * x.val) a b = 0; simp only [Matrix.sub_apply, Matrix.mul_apply]
      by_cases hab : a = b
      · subst hab; rw [Finset.sum_eq_single a (fun r _ hr => by rw [hx a r hr.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single a (fun r _ hr => by rw [hy a r hr.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]; ring
      · rw [Finset.sum_eq_zero fun r _ => by by_cases hr : r = a <;> [ (subst hr; rw [hy r b hab, mul_zero]); rw [hx a r (Ne.symm hr), zero_mul] ],
          Finset.sum_eq_zero fun r _ => by by_cases hr : r = a <;> [ (subst hr; rw [hx r b hab, mul_zero]); rw [hy a r (Ne.symm hr), zero_mul] ], sub_self]
    rw [h0]; intro _ _ _; rfl

lemma sp2kCartan_val_eq_diagonal {k : ℕ} (H : sp2kCartanLie k) :
    H.1.val = Matrix.diagonal (Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i))) := by
  obtain ⟨hAD, _, _⟩ := sp2k_entry_relations H.1
  ext a b; by_cases hab : a = b; · subst hab; rcases a with i | i <;> simp [hAD]
  · simp [H.2 a b hab, hab]

instance sp2kCartanLie_isLieAbelian (k : ℕ) : IsLieAbelian (sp2kCartanLie k) :=
  ⟨fun x y => Subtype.ext <| Subtype.ext <| by
    change x.1.val * y.1.val - y.1.val * x.1.val = 0
    rw [sp2kCartan_val_eq_diagonal x, sp2kCartan_val_eq_diagonal y, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
    congr 1; ext a; ring⟩

/-- Basis Cartan element `H_i ∈ sp2kCartanLie k`. -/
def sp2kCartanH {k : ℕ} (i : Fin k) : sp2kCartanLie k :=
  ⟨sp2kH i, fun a b hab => by
    rcases a with a | a <;> rcases b with b | b <;> simp [sp2kH, sp2kMk, Matrix.single]
    · intro h1 h2; exact hab (by subst h1; subst h2; rfl)
    · intro h1 h2; exact hab (by subst h1; subst h2; rfl)⟩

private lemma sp2k_sum_H_val {k : ℕ} (c : Fin k → ℂ) :
    (∑ i : Fin k, c i • sp2kH i).val = Matrix.diagonal (Sum.elim c (fun i => -c i)) := by
  rw [sp2k_sum_val]; ext (a | a) (b | b) <;>
    simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, sp2kH, sp2kMk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply,
      Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hab]; exact Finset.sum_eq_zero fun i _ => by by_cases ha : i = a <;> [ (subst ha; simp [hab]); simp [ha] ]
  · by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hab]; exact Finset.sum_eq_zero fun i _ => by by_cases ha : i = a <;> [ (subst ha; simp [hab]); simp [ha] ]

lemma sp2kCartan_decomp {k : ℕ} (H : sp2kCartanLie k) :
    (H : Sp2kC k) = ∑ i : Fin k, H.1.val (Sum.inl i) (Sum.inl i) • sp2kH i :=
  Subtype.ext <| (sp2kCartan_val_eq_diagonal H).trans (sp2k_sum_H_val _).symm

instance sp2kCartanLie_isCartanSubalgebra (k : ℕ) : (sp2kCartanLie k).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    let Hreg : sp2kCartanLie k := ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℂ) • sp2kCartanH i
    have hmem : ⁅z, (Hreg : Sp2kC k)⁆ ∈ sp2kCartanLie k := (LieSubalgebra.mem_normalizer_iff _ _).mp hz Hreg.1 Hreg.2
    have hreg_diag : Hreg.1.val = Matrix.diagonal (Sum.elim (fun i : Fin k => ((i.1 + 1 : ℕ) : ℂ)) (fun i : Fin k => -((i.1 + 1 : ℕ) : ℂ))) := by
      have h1 : (Hreg : Sp2kC k) = ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℂ) • sp2kH i := by simp [Hreg, sp2kCartanH]
      rw [h1, sp2k_sum_H_val]
    intro a b hab; have h0 : (z.val * Hreg.1.val - Hreg.1.val * z.val) a b = 0 := hmem a b hab
    rw [hreg_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h0
    let d : Fin k ⊕ Fin k → ℂ := Sum.elim (fun i : Fin k => ((i.1 + 1 : ℕ) : ℂ)) (fun i : Fin k => -((i.1 + 1 : ℕ) : ℂ))
    have hne : d b - d a ≠ 0 := by
      rcases a with a | a <;> rcases b with b | b
      · simp only [d, Sum.elim_inl, sub_ne_zero]; intro heq; exact hab (congrArg Sum.inl (Fin.ext (by have := Nat.cast_injective (R := ℂ) heq; omega)).symm)
      · simp only [d, Sum.elim_inl, Sum.elim_inr, sub_eq_add_neg, ← neg_add, neg_ne_zero]; exact_mod_cast (show (b.1 + 1 + (a.1 + 1) : ℕ) ≠ 0 by omega)
      · simp only [d, Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add]; exact_mod_cast (show (b.1 + 1 + (a.1 + 1) : ℕ) ≠ 0 by omega)
      · simp only [d, Sum.elim_inr, sub_ne_zero]; intro heq; have heq' : ((b.1 + 1 : ℕ) : ℂ) = ((a.1 + 1 : ℕ) : ℂ) := neg_inj.mp heq
        exact hab (congrArg Sum.inr (Fin.ext (by have := Nat.cast_injective (R := ℂ) heq'; omega)).symm)
    exact (mul_eq_zero.mp (show (d b - d a) * z.val a b = 0 by linear_combination h0)).resolve_left hne

/-- Weight functional `H ↦ ∑ i, c i * H_{inl i, inl i}` on `sp2kCartanLie k`. -/
def sp2kWtFun {k : ℕ} (c : Fin k → ℂ) : Module.Dual ℂ (sp2kCartanLie k) where
  toFun H := ∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)
  map_add' x y := by change ∑ i : Fin k, c i * (x.1.val (Sum.inl i) (Sum.inl i) + y.1.val (Sum.inl i) (Sum.inl i)) = _; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    change ∑ i : Fin k, c i * (r * x.1.val (Sum.inl i) (Sum.inl i)) = r * ∑ i : Fin k, c i * x.1.val (Sum.inl i) (Sum.inl i)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] lemma sp2kWtFun_H {k : ℕ} (c : Fin k → ℂ) (i : Fin k) : sp2kWtFun c (sp2kCartanH i) = c i := by
  simp only [sp2kWtFun, LinearMap.coe_mk, AddHom.coe_mk, sp2kCartanH, sp2kH, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp

lemma sp2kWtFun_ext_dual {k : ℕ} (μ : Module.Dual ℂ (sp2kCartanLie k)) : μ = sp2kWtFun (fun i => μ (sp2kCartanH i)) := LinearMap.ext fun H => by
  have hH : H = ∑ i : Fin k, H.1.val (Sum.inl i) (Sum.inl i) • sp2kCartanH i := Subtype.ext <| (sp2kCartan_decomp H).trans (by simp [sp2kCartanH])
  conv_lhs => rw [hH, map_sum]
  simp only [map_smul, smul_eq_mul, sp2kWtFun, LinearMap.coe_mk, AddHom.coe_mk]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma sp2k_bracket_H_aux {k : ℕ} (H : sp2kCartanLie k) (X : Sp2kC k) (c : Fin k → ℂ)
    (h : ∀ a b : Fin k ⊕ Fin k, (Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i)) a -
       Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i)) b) * X.val a b = (sp2kWtFun c H) * X.val a b) :
    ⁅(H : Sp2kC k), X⁆ = sp2kWtFun c H • X := by
  apply Subtype.ext; ext a b; change (H.1.val * X.val - X.val * H.1.val) a b = sp2kWtFun c H * X.val a b
  conv_lhs => rw [sp2kCartan_val_eq_diagonal H]
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; linear_combination h a b

lemma sp2k_cartan_bracket_E {k : ℕ} (H : sp2kCartanLie k) (i j : Fin k) :
    ⁅(H : Sp2kC k), sp2kE i j⁆ = sp2kWtFun (Pi.single i 1 - Pi.single j 1) H • sp2kE i j :=
  sp2k_bracket_H_aux H (sp2kE i j) (Pi.single i 1 - Pi.single j 1) fun a b => by
    have hv : sp2kWtFun (Pi.single i 1 - Pi.single j 1) H = H.1.val (Sum.inl i) (Sum.inl i) - H.1.val (Sum.inl j) (Sum.inl j) := by
      simp [sp2kWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    rw [hv]; rcases a with a | a <;> rcases b with b | b <;>
      simp only [sp2kE, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero]
    · by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; simp
      · simp [h1]
    · by_cases h1 : i = b ∧ j = a; · obtain ⟨rfl, rfl⟩ := h1; simp; ring
      · simp [h1]

lemma sp2k_cartan_bracket_B {k : ℕ} (H : sp2kCartanLie k) (i j : Fin k) :
    ⁅(H : Sp2kC k), sp2kB i j⁆ = sp2kWtFun (Pi.single i 1 + Pi.single j 1) H • sp2kB i j :=
  sp2k_bracket_H_aux H (sp2kB i j) (Pi.single i 1 + Pi.single j 1) fun a b => by
    have hv : sp2kWtFun (Pi.single i 1 + Pi.single j 1) H = H.1.val (Sum.inl i) (Sum.inl i) + H.1.val (Sum.inl j) (Sum.inl j) := by
      simp [sp2kWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hv]; rcases a with a | a <;> rcases b with b | b <;>
      simp only [sp2kB, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, sp2kSymSingle, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, neg_zero]
    by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i); · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp; try ring)
    · simp [h1]

lemma sp2k_cartan_bracket_C {k : ℕ} (H : sp2kCartanLie k) (i j : Fin k) :
    ⁅(H : Sp2kC k), sp2kC i j⁆ = sp2kWtFun (-(Pi.single i 1 + Pi.single j 1)) H • sp2kC i j :=
  sp2k_bracket_H_aux H (sp2kC i j) (-(Pi.single i 1 + Pi.single j 1)) fun a b => by
    have hv : sp2kWtFun (-(Pi.single i 1 + Pi.single j 1)) H = -(H.1.val (Sum.inl i) (Sum.inl i) + H.1.val (Sum.inl j) (Sum.inl j)) := by
      simp [sp2kWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hv]; rcases a with a | a <;> rcases b with b | b <;>
      simp only [sp2kC, sp2kMk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, sp2kSymSingle, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, neg_zero]
    by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i); · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp; try ring)
    · simp [h1]

lemma sp2k_mem_rootSpace {k : ℕ} {X : Sp2kC k} {c : Fin k → ℂ}
    (hbr : ∀ H : sp2kCartanLie k, ⁅(H : Sp2kC k), X⁆ = sp2kWtFun c H • X) :
    X ∈ rootSpace (sp2kCartanLie k) (⇑(sp2kWtFun c)) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(H : Sp2kC k), X⁆ - sp2kWtFun c H • X = 0; rw [hbr H, sub_self]⟩

end
end EverythingIsALie.Lie.Algebras