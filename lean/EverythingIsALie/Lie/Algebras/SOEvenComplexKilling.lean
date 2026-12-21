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
# All-Rank Complex Even Orthogonal Lie Algebra `so(2k, ℂ)`: Chevalley Basis, Killing Form, and Cartan Subalgebra

Establishes uniformly for every `k : ℕ`:
1. `SOEvenC k := LieAlgebra.Orthogonal.typeD (Fin k) ℂ` with Chevalley generators (`soEvenH`,
   `soEvenE`, `soEvenB`, `soEvenC`), conjugate-transpose involution `soEvenConjTranspose`,
   and explicit decomposition `soEven_decomp`.
2. Exact all-rank Killing form `killingForm ℂ (SOEvenC k) X Y = (2 * k - 2) * Tr(X * Y)` and
   `[LieAlgebra.IsKilling ℂ (SOEvenC k)]` for every `k ≥ 2`.
3. Diagonal Cartan subalgebra `soEvenCartanLie k` (`[IsCartanSubalgebra]`), weight functionals
   `soEvenWtFun`, and exact Cartan bracket formulas on `soEvenE`, `soEvenB`, and `soEvenC`.
-/

namespace EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module

noncomputable section

abbrev SOEvenC (k : ℕ) := LieAlgebra.Orthogonal.typeD (Fin k) ℂ
private abbrev Mat2kD (k : ℕ) := Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ
private abbrev MatkD (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

/-! ### 1. Matrix Characterization, Chevalley Basis, and Decomposition -/

lemma soEven_mem_iff {k : ℕ} (M : Mat2kD k) :
    M ∈ SOEvenC k ↔ Mᵀ * Orthogonal.JD (Fin k) ℂ + Orthogonal.JD (Fin k) ℂ * M = 0 := by
  rw [SOEvenC, Orthogonal.typeD, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma soEvenMk_mem {k : ℕ} (A B C : MatkD k) :
    Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ) ∈ SOEvenC k := by
  rw [soEven_mem_iff, Orthogonal.JD, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp [← Matrix.fromBlocks_zero]

/-- Block constructor for elements of `SOEvenC k = Orthogonal.typeD (Fin k) ℂ`. -/
def soEvenMk {k : ℕ} (A B C : MatkD k) : SOEvenC k :=
  ⟨Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ), soEvenMk_mem A B C⟩

@[simp] lemma soEvenMk_ll {k : ℕ} {A B C : MatkD k} (i j : Fin k) :
    (soEvenMk A B C).val (Sum.inl i) (Sum.inl j) = A i j := rfl
@[simp] lemma soEvenMk_lr {k : ℕ} {A B C : MatkD k} (i j : Fin k) :
    (soEvenMk A B C).val (Sum.inl i) (Sum.inr j) = B i j - B j i := rfl
@[simp] lemma soEvenMk_rl {k : ℕ} {A B C : MatkD k} (i j : Fin k) :
    (soEvenMk A B C).val (Sum.inr i) (Sum.inl j) = C i j - C j i := rfl
@[simp] lemma soEvenMk_rr {k : ℕ} {A B C : MatkD k} (i j : Fin k) :
    (soEvenMk A B C).val (Sum.inr i) (Sum.inr j) = -A j i := rfl

lemma soEven_entry_relations {k : ℕ} (X : SOEvenC k) :
    (∀ i j : Fin k, X.val (Sum.inr i) (Sum.inr j) = -X.val (Sum.inl j) (Sum.inl i)) ∧
    (∀ i j : Fin k, X.val (Sum.inl i) (Sum.inr j) = -X.val (Sum.inl j) (Sum.inr i)) ∧
    (∀ i j : Fin k, X.val (Sum.inr i) (Sum.inl j) = -X.val (Sum.inr j) (Sum.inl i)) := by
  have atE : ∀ p q : Fin k ⊕ Fin k,
      (X.valᵀ * Orthogonal.JD (Fin k) ℂ + Orthogonal.JD (Fin k) ℂ * X.val) p q = 0 :=
    fun p q => by rw [(soEven_mem_iff X.val).mp X.2]; rfl
  refine ⟨fun i j => by have h := atE (Sum.inl i) (Sum.inr j); simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h,
    fun i j => by have h := atE (Sum.inr i) (Sum.inr j); simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h,
    fun i j => by have h := atE (Sum.inl i) (Sum.inl j); simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h⟩

/-- Standard Chevalley basis elements of `SOEvenC k = so(2k, ℂ)`. -/
def soEvenH {k : ℕ} (i : Fin k) : SOEvenC k := soEvenMk (Matrix.single i i 1) 0 0
def soEvenE {k : ℕ} (i j : Fin k) : SOEvenC k := soEvenMk (Matrix.single i j 1) 0 0
def soEvenB {k : ℕ} (i j : Fin k) : SOEvenC k := soEvenMk 0 (Matrix.single i j 1) 0
def soEvenC {k : ℕ} (i j : Fin k) : SOEvenC k := soEvenMk 0 0 (Matrix.single i j 1)

abbrev SOEvenLtIdx (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
private abbrev SOEvenBasisIdx (k : ℕ) := (Fin k × Fin k) ⊕ (SOEvenLtIdx k ⊕ SOEvenLtIdx k)

lemma soEven_sum_val {k : ℕ} {ι : Type*} (s : Finset ι) (g : ι → SOEvenC k) :
    (∑ x ∈ s, g x).val = ∑ x ∈ s, (g x).val := by
  classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((g a).val + ·) ih

/-- Conjugate transpose preserves `SOEvenC k = so(2k, ℂ)`. -/
def soEvenConjTranspose {k : ℕ} (X : SOEvenC k) : SOEvenC k :=
  ⟨X.valᴴ, (soEven_mem_iff X.valᴴ).mpr <| by
    obtain ⟨hDD, hBB, hCC⟩ := soEven_entry_relations X
    ext (i | i) (j | j) <;>
      simp only [Orthogonal.JD, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.one_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add, mul_ite, mul_one, ite_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    · rw [hBB j i, star_neg, add_neg_cancel]
    · rw [hDD j i, star_neg, add_neg_cancel]
    · rw [hDD i j, star_neg, neg_add_cancel]
    · rw [hCC j i, star_neg, add_neg_cancel]⟩

private lemma soEven_skewSingle_sum {k : ℕ} (f : SOEvenLtIdx k → ℂ) (r c : Fin k) :
    ∑ p : SOEvenLtIdx k,
        f p * (Matrix.single p.1.1 p.1.2 (1 : ℂ) r c - Matrix.single p.1.1 p.1.2 (1 : ℂ) c r) =
      if h : r < c then f ⟨(r, c), h⟩ else if h' : c < r then -f ⟨(c, r), h'⟩ else 0 := by
  rcases lt_trichotomy r c with hlt | rfl | hgt
  · rw [dif_pos hlt, Finset.sum_eq_single ⟨(r, c), hlt⟩]
    · simp [Matrix.single, ne_of_lt hlt, ne_of_gt hlt]
    · intro p _ hp
      have h1 : ¬(p.1.1 = r ∧ p.1.2 = c) := fun ⟨a, b⟩ => hp (Subtype.ext (Prod.ext a b))
      have h2 : ¬(p.1.1 = c ∧ p.1.2 = r) := fun ⟨a, b⟩ => by have := p.2; omega
      simp [Matrix.single, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg (lt_irrefl r), dif_neg (lt_irrefl r)]
    exact Finset.sum_eq_zero fun p _ => by simp [Matrix.single]
  · rw [dif_neg (not_lt.mpr (le_of_lt hgt)), dif_pos hgt, Finset.sum_eq_single ⟨(c, r), hgt⟩]
    · simp [Matrix.single, ne_of_lt hgt, ne_of_gt hgt]
    · intro p _ hp
      have h1 : ¬(p.1.1 = r ∧ p.1.2 = c) := fun ⟨a, b⟩ => by have := p.2; omega
      have h2 : ¬(p.1.1 = c ∧ p.1.2 = r) := fun ⟨a, b⟩ => hp (Subtype.ext (Prod.ext a b))
      simp [Matrix.single, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit Chevalley decomposition of every element `X ∈ so(2k, ℂ)`. -/
lemma soEven_decomp {k : ℕ} (X : SOEvenC k) :
    X = (∑ p : Fin k × Fin k, X.val (Sum.inl p.1) (Sum.inl p.2) • soEvenE p.1 p.2) +
        (∑ p : SOEvenLtIdx k, X.val (Sum.inl p.1.1) (Sum.inr p.1.2) • soEvenB p.1.1 p.1.2) +
        (∑ p : SOEvenLtIdx k, X.val (Sum.inr p.1.1) (Sum.inl p.1.2) • soEvenC p.1.1 p.1.2) := by
  obtain ⟨hDD, hBB, hCC⟩ := soEven_entry_relations X
  apply Subtype.ext; ext a b
  change X.val a b = (∑ p : Fin k × Fin k, X.val (Sum.inl p.1) (Sum.inl p.2) • soEvenE p.1 p.2).val a b +
    (∑ p : SOEvenLtIdx k, X.val (Sum.inl p.1.1) (Sum.inr p.1.2) • soEvenB p.1.1 p.1.2).val a b +
    (∑ p : SOEvenLtIdx k, X.val (Sum.inr p.1.1) (Sum.inl p.1.2) • soEvenC p.1.1 p.1.2).val a b
  rw [soEven_sum_val, soEven_sum_val, soEven_sum_val, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
  rcases a with r | r <;> rcases b with c | c <;>
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soEvenE, soEvenB, soEvenC,
      soEvenMk_ll, soEvenMk_lr, soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply, sub_zero, neg_zero,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · rw [Finset.sum_eq_single (r, c)
      (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
      (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
  · rw [soEven_skewSingle_sum (fun p => X.val (Sum.inl p.1.1) (Sum.inr p.1.2)) r c]
    split_ifs with h1 h2; · rfl
    · exact hBB r c
    · have hrc : r = c := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst hrc; linear_combination hBB r r / 2
  · rw [soEven_skewSingle_sum (fun p => X.val (Sum.inr p.1.1) (Sum.inl p.1.2)) r c]
    split_ifs with h1 h2; · rfl
    · exact hCC r c
    · have hrc : r = c := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst hrc; linear_combination hCC r r / 2
  · rw [Finset.sum_eq_single (c, r)
      (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
      (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single, hDD]

/-! ### 2. Exact All-Rank Killing Form and `[LieAlgebra.IsKilling ℂ (SOEvenC k)]` -/

private def soEvenBasisVec {k : ℕ} : SOEvenBasisIdx k → SOEvenC k
  | Sum.inl p => soEvenE p.1 p.2 | Sum.inr (Sum.inl p) => soEvenB p.1.1 p.1.2 | Sum.inr (Sum.inr p) => soEvenC p.1.1 p.1.2

private def soEvenCoordEquiv (k : ℕ) : SOEvenC k ≃ₗ[ℂ] (SOEvenBasisIdx k → ℂ) where
  toFun X
    | Sum.inl p => X.val (Sum.inl p.1) (Sum.inl p.2)
    | Sum.inr (Sum.inl p) => X.val (Sum.inl p.1.1) (Sum.inr p.1.2)
    | Sum.inr (Sum.inr p) => X.val (Sum.inr p.1.1) (Sum.inl p.1.2)
  invFun f := ∑ idx : SOEvenBasisIdx k, f idx • soEvenBasisVec idx
  left_inv X := by
    dsimp only; rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    exact (soEven_decomp X).symm
  right_inv f := by
    dsimp only; ext idx; rcases idx with ⟨r, c⟩ | ⟨⟨r, c⟩, hrc⟩ | ⟨⟨r, c⟩, hrc⟩
    · change (∑ idx : SOEvenBasisIdx k, f idx • soEvenBasisVec idx).val (Sum.inl r) (Sum.inl c) = _
      rw [soEven_sum_val, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [soEvenBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soEvenE, soEvenB,
        soEvenC, soEvenMk_ll, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (r, c)
        (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
        (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
    · change (∑ idx : SOEvenBasisIdx k, f idx • soEvenBasisVec idx).val (Sum.inl r) (Sum.inr c) = _
      rw [soEven_sum_val, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [soEvenBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soEvenE, soEvenB,
        soEvenC, soEvenMk_lr, Matrix.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero]
      rw [soEven_skewSingle_sum (fun p => f (Sum.inr (Sum.inl p))) r c, dif_pos hrc]
    · change (∑ idx : SOEvenBasisIdx k, f idx • soEvenBasisVec idx).val (Sum.inr r) (Sum.inl c) = _
      rw [soEven_sum_val, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [soEvenBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soEvenE, soEvenB,
        soEvenC, soEvenMk_rl, Matrix.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero,
        zero_add]
      rw [soEven_skewSingle_sum (fun p => f (Sum.inr (Sum.inr p))) r c, dif_pos hrc]
  map_add' _ _ := by ext idx; rcases idx with _ | _ | _ <;> rfl
  map_smul' _ _ := by ext idx; rcases idx with _ | _ | _ <;> rfl

private def soEvenBasis (k : ℕ) : Module.Basis (SOEvenBasisIdx k) ℂ (SOEvenC k) :=
  Basis.ofEquivFun (soEvenCoordEquiv k)
private lemma soEvenBasis_eq {k : ℕ} (idx : SOEvenBasisIdx k) :
    soEvenBasis k idx = soEvenBasisVec idx := by
  have hL : soEvenBasis k idx = (soEvenCoordEquiv k).symm (Pi.single idx 1) := by
    apply (soEvenCoordEquiv k).injective; rw [(soEvenCoordEquiv k).apply_symm_apply]; ext j
    rw [soEvenBasis, ← Basis.ofEquivFun_repr_apply, Basis.repr_self, Finsupp.single_apply,
      Pi.single_apply]; simp [eq_comm]
  rw [hL]
  change ∑ j : SOEvenBasisIdx k, Pi.single (M := fun _ => ℂ) idx (1 : ℂ) j • soEvenBasisVec j = _
  rw [Finset.sum_eq_single idx (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun h => absurd (Finset.mem_univ _) h)]; simp

private lemma soEven_sum_lt_twice {k : ℕ} (f : Fin k → Fin k → ℂ)
    (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, f j i = f i j) :
    2 * (∑ p : SOEvenLtIdx k, f p.1.1 p.1.2) = ∑ i : Fin k, ∑ j : Fin k, f i j := by
  have h1 : ∑ p : SOEvenLtIdx k, f p.1.1 p.1.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2 :=
    (Finset.sum_subtype _ (fun _ => by simp) fun p : Fin k × Fin k => f p.1 p.2).symm
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2 :=
    Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun p _ => (hsym p.1 p.2).symm)
  rw [h1, two_mul, show (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p.1 p.2) from congrArg (_ + ·) hgt.symm,
    ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2),
    ← Fintype.sum_prod_type']
  exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
    rw [le_antisymm
      (not_lt.mp fun h => hp (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      (not_lt.mp fun h => hp (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))),
      hdiag]

private lemma soEven_ad2_val {k : ℕ} (X Y Z : SOEvenC k) :
    ⁅X, ⁅Y, Z⁆⁆.val =
      X.val * Y.val * Z.val - X.val * Z.val * Y.val - Y.val * Z.val * X.val + Z.val * (Y.val * X.val) := by
  change X.val * (Y.val * Z.val - Z.val * Y.val) - (Y.val * Z.val - Z.val * Y.val) * X.val = _
  simp only [mul_sub, sub_mul, Matrix.mul_assoc]; abel

private lemma soEven_mul_E {k : ℕ} (M N : Mat2kD k) (i j r c : Fin k) :
    (M * (soEvenE i j).val * N) (Sum.inl r) (Sum.inl c) =
      M (Sum.inl r) (Sum.inl i) * N (Sum.inl j) (Sum.inl c) -
      M (Sum.inl r) (Sum.inr j) * N (Sum.inr i) (Sum.inl c) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soEvenE, soEvenMk_ll, soEvenMk_lr,
    soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply, Matrix.single, Matrix.of_apply, sub_self,
    mul_zero, add_zero, zero_add, mul_ite, mul_one, mul_neg, neg_mul,
    Finset.sum_const_zero, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp only [ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma soEven_mul_B {k : ℕ} (M N : Mat2kD k) (i j r c : Fin k) :
    (M * (soEvenB i j).val * N) (Sum.inl r) (Sum.inr c) =
      M (Sum.inl r) (Sum.inl i) * N (Sum.inr j) (Sum.inr c) -
      M (Sum.inl r) (Sum.inl j) * N (Sum.inr i) (Sum.inr c) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soEvenB, soEvenMk_ll, soEvenMk_lr,
    soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply, Matrix.single, Matrix.of_apply, sub_zero,
    neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_sub, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_const_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma soEven_mul_C {k : ℕ} (M N : Mat2kD k) (i j r c : Fin k) :
    (M * (soEvenC i j).val * N) (Sum.inr r) (Sum.inl c) =
      M (Sum.inr r) (Sum.inr i) * N (Sum.inl j) (Sum.inl c) -
      M (Sum.inr r) (Sum.inr j) * N (Sum.inl i) (Sum.inl c) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soEvenC, soEvenMk_ll, soEvenMk_lr,
    soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply, Matrix.single, Matrix.of_apply, sub_zero,
    neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_sub, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_const_zero]
  simp only [ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact all-rank Killing form identity `killingForm ℂ (SOEvenC k) X Y = (2 * k - 2) * Tr(X * Y)`. -/
theorem soEven_killingForm_eq {k : ℕ} (X Y : SOEvenC k) :
    killingForm ℂ (SOEvenC k) X Y = (2 * (k : ℂ) - 2) * Matrix.trace (X.val * Y.val) := by
  obtain ⟨hXDD, hXBB, hXCC⟩ := soEven_entry_relations X
  obtain ⟨hYDD, hYBB, hYCC⟩ := soEven_entry_relations Y
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ (soEvenBasis k), Matrix.trace]
  have hdiag (idx : SOEvenBasisIdx k) :
      LinearMap.toMatrix (soEvenBasis k) (soEvenBasis k)
        (LieAlgebra.ad ℂ (SOEvenC k) X ∘ₗ LieAlgebra.ad ℂ (SOEvenC k) Y) idx idx =
        soEvenCoordEquiv k ⁅X, ⁅Y, soEvenBasisVec idx⁆⁆ idx := by
    rw [LinearMap.toMatrix_apply, soEvenBasis_eq, soEvenBasis, Basis.ofEquivFun_repr_apply]; rfl
  simp_rw [Matrix.diag_apply, hdiag, Fintype.sum_sum_type]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have hBsum : 2 * (∑ p : SOEvenLtIdx k, ⁅X, ⁅Y, soEvenB p.1.1 p.1.2⁆⁆.val (Sum.inl p.1.1) (Sum.inr p.1.2)) =
      ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soEvenB i j⁆⁆.val (Sum.inl i) (Sum.inr j) := by
    refine soEven_sum_lt_twice (fun i j => ⁅X, ⁅Y, soEvenB i j⁆⁆.val (Sum.inl i) (Sum.inr j)) (fun i => by
      have h0 : soEvenB i i = 0 := Subtype.ext <| by ext (a | a) (b | b) <;> simp [soEvenB, Matrix.single, and_comm]
      rw [h0, lie_zero, lie_zero]; rfl) fun i j => ?_
    have hsw : soEvenB j i = -soEvenB i j := Subtype.ext <| by
      ext (a | a) (b | b) <;> simp [soEvenB, Matrix.single, and_comm]
    rw [hsw, lie_neg, lie_neg]; change -(⁅X, ⁅Y, soEvenB i j⁆⁆.val (Sum.inl j) (Sum.inr i)) = _
    rw [(soEven_entry_relations _).2.1 j i, neg_neg]
  have hCsum : 2 * (∑ p : SOEvenLtIdx k, ⁅X, ⁅Y, soEvenC p.1.1 p.1.2⁆⁆.val (Sum.inr p.1.1) (Sum.inl p.1.2)) =
      ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soEvenC i j⁆⁆.val (Sum.inr i) (Sum.inl j) := by
    refine soEven_sum_lt_twice (fun i j => ⁅X, ⁅Y, soEvenC i j⁆⁆.val (Sum.inr i) (Sum.inl j)) (fun i => by
      have h0 : soEvenC i i = 0 := Subtype.ext <| by ext (a | a) (b | b) <;> simp [soEvenC, Matrix.single, and_comm]
      rw [h0, lie_zero, lie_zero]; rfl) fun i j => ?_
    have hsw : soEvenC j i = -soEvenC i j := Subtype.ext <| by
      ext (a | a) (b | b) <;> simp [soEvenC, Matrix.single, and_comm]
    rw [hsw, lie_neg, lie_neg]; change -(⁅X, ⁅Y, soEvenC i j⁆⁆.val (Sum.inr j) (Sum.inl i)) = _
    rw [(soEven_entry_relations _).2.2 j i, neg_neg]
  change 2 * ((∑ p : Fin k × Fin k, ⁅X, ⁅Y, soEvenE p.1 p.2⁆⁆.val (Sum.inl p.1) (Sum.inl p.2)) +
      ((∑ p : SOEvenLtIdx k, ⁅X, ⁅Y, soEvenB p.1.1 p.1.2⁆⁆.val (Sum.inl p.1.1) (Sum.inr p.1.2)) +
       (∑ p : SOEvenLtIdx k, ⁅X, ⁅Y, soEvenC p.1.1 p.1.2⁆⁆.val (Sum.inr p.1.1) (Sum.inl p.1.2)))) = _
  rw [mul_add, mul_add, hBsum, hCsum, Fintype.sum_prod_type]
  set AA : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl i) (Sum.inl j) * Y.val (Sum.inl j) (Sum.inl i)
  set BC : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl i) (Sum.inr j) * Y.val (Sum.inr j) (Sum.inl i)
  set CB : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr i) (Sum.inl j) * Y.val (Sum.inl j) (Sum.inr i)
  set sX : ℂ := ∑ i : Fin k, X.val (Sum.inl i) (Sum.inl i); set sY : ℂ := ∑ i : Fin k, Y.val (Sum.inl i) (Sum.inl i)
  have hXY1 : ∑ i : Fin k, (X.val * Y.val) (Sum.inl i) (Sum.inl i) = AA + BC := by simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl
  have hXY2 : ∑ i : Fin k, (X.val * Y.val) (Sum.inr i) (Sum.inr i) = CB + AA := by simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib, hXDD, hYDD, neg_mul, mul_neg, neg_neg]; congr 1; rw [Finset.sum_comm]
  have hYX1 : ∑ i : Fin k, (Y.val * X.val) (Sum.inl i) (Sum.inl i) = AA + CB := by simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]; congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hYX2 : ∑ i : Fin k, (Y.val * X.val) (Sum.inr i) (Sum.inr i) = BC + AA := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib, hXDD, hYDD, neg_mul, mul_neg, neg_neg]
    congr 1; · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hTr : Matrix.trace (X.val * Y.val) = 2 * AA + BC + CB := by
    rw [Matrix.trace, Fintype.sum_sum_type]; simp only [Matrix.diag_apply]; rw [hXY1, hXY2]; ring
  have hs1 : ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) = sX * sY := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hs2 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) = sX * sY := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hE : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soEvenE i j⁆⁆.val (Sum.inl i) (Sum.inl j) =
      (k : ℂ) * (AA + BC) + (k : ℂ) * (AA + CB) - 2 * sX * sY - BC - CB := by
    have ht (i j : Fin k) : ⁅X, ⁅Y, soEvenE i j⁆⁆.val (Sum.inl i) (Sum.inl j) =
        (X.val * Y.val) (Sum.inl i) (Sum.inl i) + (Y.val * X.val) (Sum.inl j) (Sum.inl j) -
        X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) -
        X.val (Sum.inl i) (Sum.inr j) * Y.val (Sum.inr j) (Sum.inl i) -
        Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) -
        Y.val (Sum.inl i) (Sum.inr j) * X.val (Sum.inr j) (Sum.inl i) := by
      rw [soEven_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := soEven_mul_E (X.val * Y.val) 1 i j i j; have h2 := soEven_mul_E X.val Y.val i j i j
      have h3 := soEven_mul_E Y.val X.val i j i j; have h4 := soEven_mul_E 1 (Y.val * X.val) i j i j
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Sum.inl_ne_inr, Sum.inr_ne_inl,
        not_false_eq_true, mul_one, one_mul, mul_zero, zero_mul, sub_zero, hYCC i j, hXCC i j] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl i) (Sum.inr j) * X.val (Sum.inr j) (Sum.inl i) = CB := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY1, hYX1, hs1, hs2, hs3]; ring
  have hB : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soEvenB i j⁆⁆.val (Sum.inl i) (Sum.inr j) =
      ((k : ℂ) - 1) * (AA + BC) + ((k : ℂ) - 1) * (BC + AA) + 2 * sX * sY - 2 * AA := by
    have ht (i j : Fin k) : ⁅X, ⁅Y, soEvenB i j⁆⁆.val (Sum.inl i) (Sum.inr j) =
        ((X.val * Y.val) (Sum.inl i) (Sum.inl i) - if i = j then (X.val * Y.val) (Sum.inl i) (Sum.inl i) else 0) +
        ((Y.val * X.val) (Sum.inr j) (Sum.inr j) - if i = j then (Y.val * X.val) (Sum.inr i) (Sum.inr i) else 0) +
        X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) -
        X.val (Sum.inl i) (Sum.inl j) * Y.val (Sum.inl j) (Sum.inl i) +
        Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) -
        Y.val (Sum.inl i) (Sum.inl j) * X.val (Sum.inl j) (Sum.inl i) := by
      rw [soEven_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := soEven_mul_B (X.val * Y.val) 1 i j i j; have h2 := soEven_mul_B X.val Y.val i j i j
      have h3 := soEven_mul_B Y.val X.val i j i j; have h4 := soEven_mul_B 1 (Y.val * X.val) i j i j
      simp only [Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, mul_ite, ite_mul, mul_one, one_mul,
        mul_zero, zero_mul, hXDD, hYDD] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; by_cases h : i = j; · subst h; simp
      · simp [h]; ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl i) (Sum.inl j) * X.val (Sum.inl j) (Sum.inl i) = AA := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY1, hYX2, hs1, hs2, hs3]; ring
  have hC : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soEvenC i j⁆⁆.val (Sum.inr i) (Sum.inl j) =
      ((k : ℂ) - 1) * (CB + AA) + ((k : ℂ) - 1) * (AA + CB) + 2 * sX * sY - 2 * AA := by
    have ht (i j : Fin k) : ⁅X, ⁅Y, soEvenC i j⁆⁆.val (Sum.inr i) (Sum.inl j) =
        ((X.val * Y.val) (Sum.inr i) (Sum.inr i) - if i = j then (X.val * Y.val) (Sum.inr i) (Sum.inr i) else 0) +
        ((Y.val * X.val) (Sum.inl j) (Sum.inl j) - if i = j then (Y.val * X.val) (Sum.inl i) (Sum.inl i) else 0) +
        X.val (Sum.inl i) (Sum.inl i) * Y.val (Sum.inl j) (Sum.inl j) -
        X.val (Sum.inl j) (Sum.inl i) * Y.val (Sum.inl i) (Sum.inl j) +
        Y.val (Sum.inl i) (Sum.inl i) * X.val (Sum.inl j) (Sum.inl j) -
        Y.val (Sum.inl j) (Sum.inl i) * X.val (Sum.inl i) (Sum.inl j) := by
      rw [soEven_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := soEven_mul_C (X.val * Y.val) 1 i j i j; have h2 := soEven_mul_C X.val Y.val i j i j
      have h3 := soEven_mul_C Y.val X.val i j i j; have h4 := soEven_mul_C 1 (Y.val * X.val) i j i j
      simp only [Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, mul_ite, ite_mul, mul_one, one_mul,
        mul_zero, zero_mul, hXDD, hYDD] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]; by_cases h : i = j; · subst h; simp
      · simp [h]; ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inl j) (Sum.inl i) * Y.val (Sum.inl i) (Sum.inl j) = AA := by
      rw [Finset.sum_comm]
    have hs4 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inl j) (Sum.inl i) * X.val (Sum.inl i) (Sum.inl j) = AA :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY2, hYX1, hs1, hs2, hs3, hs4]; ring
  rw [hE, hB, hC, hTr]; ring

/-- Every `SOEvenC k = so(2k, ℂ)` (`k ≥ 2`) satisfies Mathlib's `LieAlgebra.IsKilling ℂ (SOEvenC k)`. -/
theorem soEvenC_isKilling (k : ℕ) (hk : 2 ≤ k) : LieAlgebra.IsKilling ℂ (SOEvenC k) := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have h2k : (2 * (k : ℂ) - 2) ≠ 0 := fun h0 => by
    have hN : 2 * k = 2 := Nat.cast_injective (R := ℂ) (by push_cast; linear_combination h0)
    omega
  have htr0 : Matrix.trace (A.val * A.valᴴ) = 0 := by
    have h0 := hA (soEvenConjTranspose A)
    rw [soEven_killingForm_eq, show (soEvenConjTranspose A).val = A.valᴴ from rfl, Matrix.trace_mul_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left h2k
  have hre : ∑ i : Fin k ⊕ Fin k, ∑ j : Fin k ⊕ Fin k, ‖A.val i j‖ ^ 2 = 0 := by
    have h0 : (Matrix.trace (A.val * A.valᴴ)).re = 0 := by rw [htr0]; rfl
    rw [Matrix.trace, Complex.re_sum] at h0; refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.conjTranspose_apply, show A.val i j * star (A.val i j) = ((‖A.val i j‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.star_def, Complex.mul_conj']; norm_cast]
      exact (Complex.ofReal_re _).symm
  apply Subtype.ext; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A.val a b‖).mp hre i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖A.val i b‖).mp hi j (Finset.mem_univ j)))

instance soEvenC_isKilling_inst (k : ℕ) [NeZero (k - 1)] : LieAlgebra.IsKilling ℂ (SOEvenC k) :=
  soEvenC_isKilling k (by have h := NeZero.ne (k - 1); omega)

/-! ### 3. Diagonal Cartan Subalgebra, Weight Functionals, and Cartan Brackets -/

/-- Diagonal Cartan subalgebra `soEvenCartanLie k ⊂ SOEvenC k`. -/
def soEvenCartanLie (k : ℕ) : LieSubalgebra ℂ (SOEvenC k) where
  carrier := {H : SOEvenC k | ∀ a b : Fin k ⊕ Fin k, a ≠ b → H.val a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy a b hab := by change x.val a b + y.val a b = 0; rw [hx a b hab, hy a b hab, add_zero]
  smul_mem' c {x} hx a b hab := by change c * x.val a b = 0; rw [hx a b hab, mul_zero]
  lie_mem' {x y} hx hy := by
    have h0 : ⁅x, y⁆ = 0 := Subtype.ext <| Matrix.ext fun a b => by
      change (x.val * y.val - y.val * x.val) a b = 0; simp only [Matrix.sub_apply, Matrix.mul_apply]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a (fun r _ hr => by rw [hx a r hr.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single a (fun r _ hr => by rw [hy a r hr.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]; ring
      · rw [Finset.sum_eq_zero fun r _ => by by_cases hr : r = a <;> [ (subst hr; rw [hy r b hab, mul_zero]); rw [hx a r (Ne.symm hr), zero_mul] ],
          Finset.sum_eq_zero fun r _ => by by_cases hr : r = a <;> [ (subst hr; rw [hx r b hab, mul_zero]); rw [hy a r (Ne.symm hr), zero_mul] ], sub_self]
    rw [h0]; intro _ _ _; rfl

lemma soEvenCartan_val_eq_diagonal {k : ℕ} (H : soEvenCartanLie k) :
    H.1.val = Matrix.diagonal (Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i))) := by
  obtain ⟨hDD, _, _⟩ := soEven_entry_relations H.1
  ext a b; by_cases hab : a = b; · subst hab; rcases a with i | i <;> simp [hDD]
  · simp [H.2 a b hab, hab]

instance soEvenCartanLie_isLieAbelian (k : ℕ) : IsLieAbelian (soEvenCartanLie k) :=
  ⟨fun x y => Subtype.ext <| Subtype.ext <| by
    change x.1.val * y.1.val - y.1.val * x.1.val = 0
    rw [soEvenCartan_val_eq_diagonal x, soEvenCartan_val_eq_diagonal y, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, sub_eq_zero]; congr 1; ext a; ring⟩

/-- Basis Cartan element `H_i ∈ soEvenCartanLie k`. -/
def soEvenCartanH {k : ℕ} (i : Fin k) : soEvenCartanLie k :=
  ⟨soEvenH i, fun a b hab => by
    rcases a with a | a <;> rcases b with b | b <;> simp [soEvenH, Matrix.single]
    · intro h1 h2; exact hab (by subst h1; subst h2; rfl)
    · intro h1 h2; exact hab (by subst h1; subst h2; rfl)⟩

private lemma soEven_sum_H_val {k : ℕ} (c : Fin k → ℂ) :
    (∑ i : Fin k, c i • soEvenH i).val = Matrix.diagonal (Sum.elim c (fun i => -c i)) := by
  rw [soEven_sum_val]; ext (a | a) (b | b) <;>
    simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soEvenH,
      soEvenMk_ll, soEvenMk_lr, soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply, Matrix.single,
      Matrix.of_apply, Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, sub_zero, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]
  · by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hab]; exact Finset.sum_eq_zero fun i _ => by by_cases ha : i = a <;> [ (subst ha; simp [hab]); simp [ha] ]
  · by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hab]; exact Finset.sum_eq_zero fun i _ => by by_cases ha : i = a <;> [ (subst ha; simp [hab]); simp [ha] ]

lemma soEvenCartan_decomp {k : ℕ} (H : soEvenCartanLie k) :
    (H : SOEvenC k) = ∑ i : Fin k, H.1.val (Sum.inl i) (Sum.inl i) • soEvenH i :=
  Subtype.ext <| (soEvenCartan_val_eq_diagonal H).trans (soEven_sum_H_val _).symm

instance soEvenCartanLie_isCartanSubalgebra (k : ℕ) : (soEvenCartanLie k).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    let Hreg : soEvenCartanLie k := ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℂ) • soEvenCartanH i
    have hmem : ⁅z, (Hreg : SOEvenC k)⁆ ∈ soEvenCartanLie k :=
      (LieSubalgebra.mem_normalizer_iff _ _).mp hz Hreg.1 Hreg.2
    let d : Fin k ⊕ Fin k → ℂ :=
      Sum.elim (fun i : Fin k => ((i.1 + 1 : ℕ) : ℂ)) (fun i : Fin k => -((i.1 + 1 : ℕ) : ℂ))
    have hreg_diag : Hreg.1.val = Matrix.diagonal d := by
      have h1 : (Hreg : SOEvenC k) = ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℂ) • soEvenH i := by simp [Hreg, soEvenCartanH]
      rw [h1, soEven_sum_H_val]
    intro a b hab; have h0 : (z.val * Hreg.1.val - Hreg.1.val * z.val) a b = 0 := hmem a b hab
    rw [hreg_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h0
    have hne : d b - d a ≠ 0 := by
      rcases a with a | a <;> rcases b with b | b
      · simp only [d, Sum.elim_inl, sub_ne_zero]; intro heq
        exact hab (congrArg Sum.inl (Fin.ext (by have := Nat.cast_injective (R := ℂ) heq; omega)).symm)
      · simp only [d, Sum.elim_inl, Sum.elim_inr, sub_eq_add_neg, ← neg_add, neg_ne_zero]
        exact_mod_cast (show (b.1 + 1 + (a.1 + 1) : ℕ) ≠ 0 by omega)
      · simp only [d, Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add]
        exact_mod_cast (show (b.1 + 1 + (a.1 + 1) : ℕ) ≠ 0 by omega)
      · simp only [d, Sum.elim_inr, sub_ne_zero]; intro heq
        have heq' : ((b.1 + 1 : ℕ) : ℂ) = ((a.1 + 1 : ℕ) : ℂ) := neg_inj.mp heq
        exact hab (congrArg Sum.inr (Fin.ext (by have := Nat.cast_injective (R := ℂ) heq'; omega)).symm)
    exact (mul_eq_zero.mp (show (d b - d a) * z.val a b = 0 by linear_combination h0)).resolve_left hne

/-- Weight functional `H ↦ ∑ i, c i * H_{inl i, inl i}` on `soEvenCartanLie k`. -/
def soEvenWtFun {k : ℕ} (c : Fin k → ℂ) : Module.Dual ℂ (soEvenCartanLie k) where
  toFun H := ∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)
  map_add' x y := by
    change ∑ i : Fin k, c i * (x.1.val (Sum.inl i) (Sum.inl i) + y.1.val (Sum.inl i) (Sum.inl i)) = _
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    change ∑ i : Fin k, c i * (r * x.1.val (Sum.inl i) (Sum.inl i)) =
      r * ∑ i : Fin k, c i * x.1.val (Sum.inl i) (Sum.inl i)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] lemma soEvenWtFun_H {k : ℕ} (c : Fin k → ℂ) (i : Fin k) :
    soEvenWtFun c (soEvenCartanH i) = c i := by
  simp only [soEvenWtFun, LinearMap.coe_mk, AddHom.coe_mk, soEvenCartanH, soEvenH, soEvenMk_ll,
    Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp

lemma soEvenWtFun_ext_dual {k : ℕ} (μ : Module.Dual ℂ (soEvenCartanLie k)) :
    μ = soEvenWtFun (fun i => μ (soEvenCartanH i)) := LinearMap.ext fun H => by
  have hH : H = ∑ i : Fin k, H.1.val (Sum.inl i) (Sum.inl i) • soEvenCartanH i :=
    Subtype.ext <| (soEvenCartan_decomp H).trans (by simp [soEvenCartanH])
  conv_lhs => rw [hH, map_sum]
  simp only [map_smul, smul_eq_mul, soEvenWtFun, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma soEven_bracket_H_aux {k : ℕ} (H : soEvenCartanLie k) (X : SOEvenC k) (c : Fin k → ℂ)
    (h : ∀ a b : Fin k ⊕ Fin k,
      (Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i)) a -
       Sum.elim (fun i => H.1.val (Sum.inl i) (Sum.inl i)) (fun i => -H.1.val (Sum.inl i) (Sum.inl i)) b) * X.val a b =
       (soEvenWtFun c H) * X.val a b) :
    ⁅(H : SOEvenC k), X⁆ = soEvenWtFun c H • X := by
  apply Subtype.ext; ext a b; change (H.1.val * X.val - X.val * H.1.val) a b = soEvenWtFun c H * X.val a b
  conv_lhs => rw [soEvenCartan_val_eq_diagonal H]
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; linear_combination h a b

lemma soEven_cartan_bracket_E {k : ℕ} (H : soEvenCartanLie k) (i j : Fin k) :
    ⁅(H : SOEvenC k), soEvenE i j⁆ = soEvenWtFun (Pi.single i 1 - Pi.single j 1) H • soEvenE i j :=
  soEven_bracket_H_aux H (soEvenE i j) (Pi.single i 1 - Pi.single j 1) fun a b => by
    have hv : soEvenWtFun (Pi.single i 1 - Pi.single j 1) H =
        H.1.val (Sum.inl i) (Sum.inl i) - H.1.val (Sum.inl j) (Sum.inl j) := by
      simp [soEvenWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    rw [hv]; rcases a with a | a <;> rcases b with b | b <;>
      simp only [soEvenE, soEvenMk_ll, soEvenMk_lr, soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply,
        Matrix.single, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, sub_zero, mul_zero]
    · by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; simp
      · simp [h1]
    · by_cases h1 : i = b ∧ j = a; · obtain ⟨rfl, rfl⟩ := h1; simp; ring
      · simp [h1]

lemma soEven_cartan_bracket_B {k : ℕ} (H : soEvenCartanLie k) (i j : Fin k) :
    ⁅(H : SOEvenC k), soEvenB i j⁆ = soEvenWtFun (Pi.single i 1 + Pi.single j 1) H • soEvenB i j :=
  soEven_bracket_H_aux H (soEvenB i j) (Pi.single i 1 + Pi.single j 1) fun a b => by
    have hv : soEvenWtFun (Pi.single i 1 + Pi.single j 1) H =
        H.1.val (Sum.inl i) (Sum.inl i) + H.1.val (Sum.inl j) (Sum.inl j) := by
      simp [soEvenWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hv]; rcases a with a | a <;> rcases b with b | b <;>
      simp only [soEvenB, soEvenMk_ll, soEvenMk_lr, soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply,
        Matrix.single, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, sub_zero, neg_zero, mul_zero]
    by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; simp [sub_neg_eq_add]
    · by_cases h2 : i = b ∧ j = a; · obtain ⟨rfl, rfl⟩ := h2; simp [sub_neg_eq_add, add_comm]
      · simp [h1, h2]

lemma soEven_cartan_bracket_C {k : ℕ} (H : soEvenCartanLie k) (i j : Fin k) :
    ⁅(H : SOEvenC k), soEvenC i j⁆ = soEvenWtFun (-(Pi.single i 1 + Pi.single j 1)) H • soEvenC i j :=
  soEven_bracket_H_aux H (soEvenC i j) (-(Pi.single i 1 + Pi.single j 1)) fun a b => by
    have hv : soEvenWtFun (-(Pi.single i 1 + Pi.single j 1)) H =
        -(H.1.val (Sum.inl i) (Sum.inl i) + H.1.val (Sum.inl j) (Sum.inl j)) := by
      simp [soEvenWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hv]; rcases a with a | a <;> rcases b with b | b <;>
      simp only [soEvenC, soEvenMk_ll, soEvenMk_lr, soEvenMk_rl, soEvenMk_rr, Matrix.zero_apply,
        Matrix.single, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, sub_zero, neg_zero, mul_zero]
    by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; simp; left; ring
    · by_cases h2 : i = b ∧ j = a; · obtain ⟨rfl, rfl⟩ := h2; simp; left; ring
      · simp [h1, h2]

lemma soEven_mem_rootSpace {k : ℕ} {X : SOEvenC k} {c : Fin k → ℂ}
    (hbr : ∀ H : soEvenCartanLie k, ⁅(H : SOEvenC k), X⁆ = soEvenWtFun c H • X) :
    X ∈ rootSpace (soEvenCartanLie k) (⇑(soEvenWtFun c)) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(H : SOEvenC k), X⁆ - soEvenWtFun c H • X = 0; rw [hbr H, sub_self]⟩

end
end EverythingIsALie.Lie.Algebras