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
# All-Rank Complex Odd Orthogonal Lie Algebra `so(2k + 1, ℂ)`: Chevalley Basis, Killing Form, and Cartan Subalgebra

Establishes uniformly for every `k : ℕ`:
1. `SOOddC k := LieAlgebra.Orthogonal.typeB (Fin k) ℂ` with Chevalley generators (`soOddH`,
   `soOddE`, `soOddB`, `soOddC`, `soOddP`, `soOddQ`), Hermitian-form involution
   `soOddConjTranspose`, and explicit decomposition `soOdd_decomp`.
2. Exact all-rank Killing form `killingForm ℂ (SOOddC k) X Y = (2 * k - 1) * Tr(X * Y)` and
   `[LieAlgebra.IsKilling ℂ (SOOddC k)]`.
3. Diagonal Cartan subalgebra `soOddCartanLie k` (`[IsCartanSubalgebra]`), weight functionals
   `soOddWtFun`, and exact Cartan bracket formulas on all Chevalley generators.
-/

namespace EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule Module

noncomputable section

abbrev SOOddIdx (k : ℕ) := Unit ⊕ (Fin k ⊕ Fin k)
abbrev SOOddC (k : ℕ) := LieAlgebra.Orthogonal.typeB (Fin k) ℂ
private abbrev MatSOOdd (k : ℕ) := Matrix (SOOddIdx k) (SOOddIdx k) ℂ
private abbrev MatkB (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

/-! ### 1. Matrix Characterization, Chevalley Basis, and Decomposition -/

lemma soOdd_mem_iff {k : ℕ} (M : MatSOOdd k) :
    M ∈ SOOddC k ↔ Mᵀ * Orthogonal.JB (Fin k) ℂ + Orthogonal.JB (Fin k) ℂ * M = 0 := by
  rw [SOOddC, Orthogonal.typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]
private lemma soOddMk_mem {k : ℕ} (r₁ r₂ : Fin k → ℂ) (A B C : MatkB k) :
    Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) (Matrix.of fun _ => Sum.elim r₁ r₂)
      (Matrix.of fun x _ => Sum.elim ((-2 : ℂ) • r₂) ((-2 : ℂ) • r₁) x) (Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ)) ∈ SOOddC k := by
  rw [soOdd_mem_iff, Orthogonal.JB, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  have h12 : (Matrix.of fun x (_ : Unit) => Sum.elim ((-2 : ℂ) • r₂) ((-2 : ℂ) • r₁) x)ᵀ * Orthogonal.JD (Fin k) ℂ + ((2 : ℂ) • (1 : Matrix Unit Unit ℂ)) * Matrix.of (fun _ => Sum.elim r₁ r₂) = 0 := by
    ext ⟨⟩ (i | i) <;> simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h21 : (Matrix.of fun (_ : Unit) => Sum.elim r₁ r₂)ᵀ * ((2 : ℂ) • (1 : Matrix Unit Unit ℂ)) + Orthogonal.JD (Fin k) ℂ * Matrix.of (fun x (_ : Unit) => Sum.elim ((-2 : ℂ) • r₂) ((-2 : ℂ) • r₁) x) = 0 := by
    ext (i | i) ⟨⟩ <;> simp [Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have h22 : (Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ))ᵀ * Orthogonal.JD (Fin k) ℂ + Orthogonal.JD (Fin k) ℂ * Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ) = 0 := by
    rw [Orthogonal.JD, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp [← Matrix.fromBlocks_zero]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]; rw [h12, h21, h22, Matrix.fromBlocks_zero]
/-- Block constructor for elements of `SOOddC k = Orthogonal.typeB (Fin k) ℂ`. -/
def soOddMk {k : ℕ} (r₁ r₂ : Fin k → ℂ) (A B C : MatkB k) : SOOddC k :=
  ⟨Matrix.fromBlocks 0 (Matrix.of fun _ => Sum.elim r₁ r₂) (Matrix.of fun x _ => Sum.elim ((-2 : ℂ) • r₂) ((-2 : ℂ) • r₁) x)
    (Matrix.fromBlocks A (B - Bᵀ) (C - Cᵀ) (-Aᵀ)), soOddMk_mem r₁ r₂ A B C⟩

@[simp] lemma soOddMk_11 {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (u v : Unit) : (soOddMk r₁ r₂ A B C).val (Sum.inl u) (Sum.inl v) = 0 := rfl
@[simp] lemma soOddMk_12l {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (u : Unit) (j : Fin k) : (soOddMk r₁ r₂ A B C).val (Sum.inl u) (Sum.inr (Sum.inl j)) = r₁ j := rfl
@[simp] lemma soOddMk_12r {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (u : Unit) (j : Fin k) : (soOddMk r₁ r₂ A B C).val (Sum.inl u) (Sum.inr (Sum.inr j)) = r₂ j := rfl
@[simp] lemma soOddMk_21l {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (i : Fin k) (v : Unit) : (soOddMk r₁ r₂ A B C).val (Sum.inr (Sum.inl i)) (Sum.inl v) = -2 * r₂ i := rfl
@[simp] lemma soOddMk_21r {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (i : Fin k) (v : Unit) : (soOddMk r₁ r₂ A B C).val (Sum.inr (Sum.inr i)) (Sum.inl v) = -2 * r₁ i := rfl
@[simp] lemma soOddMk_22ll {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (i j : Fin k) : (soOddMk r₁ r₂ A B C).val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = A i j := rfl
@[simp] lemma soOddMk_22lr {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (i j : Fin k) : (soOddMk r₁ r₂ A B C).val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = B i j - B j i := rfl
@[simp] lemma soOddMk_22rl {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (i j : Fin k) : (soOddMk r₁ r₂ A B C).val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = C i j - C j i := rfl
@[simp] lemma soOddMk_22rr {k : ℕ} {r₁ r₂ : Fin k → ℂ} {A B C : MatkB k} (i j : Fin k) : (soOddMk r₁ r₂ A B C).val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = -A j i := rfl

lemma soOdd_entry_relations {k : ℕ} (X : SOOddC k) :
    (∀ u v : Unit, X.val (Sum.inl u) (Sum.inl v) = 0) ∧
    (∀ (u : Unit) (i : Fin k), X.val (Sum.inr (Sum.inl i)) (Sum.inl u) = -2 * X.val (Sum.inl u) (Sum.inr (Sum.inr i))) ∧
    (∀ (u : Unit) (i : Fin k), X.val (Sum.inr (Sum.inr i)) (Sum.inl u) = -2 * X.val (Sum.inl u) (Sum.inr (Sum.inl i))) ∧
    (∀ i j : Fin k, X.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = -X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i))) ∧
    (∀ i j : Fin k, X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = -X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i))) ∧
    (∀ i j : Fin k, X.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = -X.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i))) := by
  have atE : ∀ p q : SOOddIdx k, (X.valᵀ * Orthogonal.JB (Fin k) ℂ + Orthogonal.JB (Fin k) ℂ * X.val) p q = 0 :=
    fun p q => by rw [(soOdd_mem_iff X.val).mp X.2]; rfl
  refine ⟨fun ⟨⟩ ⟨⟩ => by have h := atE (Sum.inl ()) (Sum.inl ()); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type] at h; linear_combination h / 4,
    fun ⟨⟩ i => by have h := atE (Sum.inl ()) (Sum.inr (Sum.inr i)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h,
    fun ⟨⟩ i => by have h := atE (Sum.inl ()) (Sum.inr (Sum.inl i)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h,
    fun i j => by have h := atE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h,
    fun i j => by have h := atE (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h,
    fun i j => by have h := atE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)); simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h; linear_combination h⟩

/-- Standard Chevalley basis elements of `SOOddC k = so(2k + 1, ℂ)`. -/
def soOddH {k : ℕ} (i : Fin k) : SOOddC k := soOddMk 0 0 (Matrix.single i i 1) 0 0
def soOddE {k : ℕ} (i j : Fin k) : SOOddC k := soOddMk 0 0 (Matrix.single i j 1) 0 0
def soOddB {k : ℕ} (i j : Fin k) : SOOddC k := soOddMk 0 0 0 (Matrix.single i j 1) 0
def soOddC {k : ℕ} (i j : Fin k) : SOOddC k := soOddMk 0 0 0 0 (Matrix.single i j 1)
def soOddP {k : ℕ} (i : Fin k) : SOOddC k := soOddMk 0 (Pi.single i 1) 0 0 0
def soOddQ {k : ℕ} (i : Fin k) : SOOddC k := soOddMk (Pi.single i 1) 0 0 0 0

abbrev SOOddLtIdx (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
private abbrev SOOddBasisIdx (k : ℕ) := (Fin k × Fin k) ⊕ ((SOOddLtIdx k ⊕ SOOddLtIdx k) ⊕ (Fin k ⊕ Fin k))

private lemma soOdd_add_val {k : ℕ} (x y : SOOddC k) : (x + y).val = x.val + y.val := rfl
lemma soOdd_sum_val {k : ℕ} {ι : Type*} (s : Finset ι) (g : ι → SOOddC k) :
    (∑ x ∈ s, g x).val = ∑ x ∈ s, (g x).val := by
  classical induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((g a).val + ·) ih

/-- Metric weight `d(inl ()) = 2`, `d(inr _) = 1` for the `JB`-compatible Hermitian adjoint. -/
def soOddMetricWt {k : ℕ} : SOOddIdx k → ℝ | Sum.inl _ => 2 | Sum.inr _ => 1

/-- `JB`-compatible Hermitian adjoint `X ↦ D⁻² Xᴴ D²` preserving `SOOddC k = so(2k + 1, ℂ)`. -/
def soOddConjTranspose {k : ℕ} (X : SOOddC k) : SOOddC k :=
  ⟨Matrix.of fun p q => ((soOddMetricWt q / soOddMetricWt p : ℝ) : ℂ) * star (X.val q p),
    (soOdd_mem_iff _).mpr <| by
      obtain ⟨hU, hC1, hC2, hDD, hBB, hCC⟩ := soOdd_entry_relations X
      ext (⟨⟩ | i | i) (⟨⟩ | j | j) <;>
        simp [Orthogonal.JB, Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, soOddMetricWt]
      · rw [hU]; simp
      · rw [hC1 () j]; simp [map_ofNat]
      · rw [hC2 () j]; simp [map_ofNat]
      · rw [hC1 () i]; simp [map_ofNat]; ring
      · rw [hBB i j]; simp
      · rw [hDD j i]; simp
      · rw [hC2 () i]; simp [map_ofNat]; ring
      · rw [hDD i j]; simp
      · rw [hCC i j]; simp⟩

private lemma soOdd_skewSingle_sum {k : ℕ} (f : SOOddLtIdx k → ℂ) (r c : Fin k) :
    ∑ p : SOOddLtIdx k, f p * (Matrix.single p.1.1 p.1.2 (1 : ℂ) r c - Matrix.single p.1.1 p.1.2 (1 : ℂ) c r) =
      if h : r < c then f ⟨(r, c), h⟩ else if h' : c < r then -f ⟨(c, r), h'⟩ else 0 := by
  rcases lt_trichotomy r c with hlt | rfl | hgt
  · rw [dif_pos hlt, Finset.sum_eq_single ⟨(r, c), hlt⟩]
    · simp [Matrix.single, ne_of_lt hlt, ne_of_gt hlt]
    · intro p _ hp
      simp [Matrix.single, show ¬(p.1.1 = r ∧ p.1.2 = c) from fun ⟨a, b⟩ => hp (Subtype.ext (Prod.ext a b)),
        show ¬(p.1.1 = c ∧ p.1.2 = r) from fun ⟨a, b⟩ => by have := p.2; omega]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg (lt_irrefl r), dif_neg (lt_irrefl r)]; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single]
  · rw [dif_neg (not_lt.mpr (le_of_lt hgt)), dif_pos hgt, Finset.sum_eq_single ⟨(c, r), hgt⟩]
    · simp [Matrix.single, ne_of_lt hgt, ne_of_gt hgt]
    · intro p _ hp
      simp [Matrix.single, show ¬(p.1.1 = r ∧ p.1.2 = c) from fun ⟨a, b⟩ => by have := p.2; omega,
        show ¬(p.1.1 = c ∧ p.1.2 = r) from fun ⟨a, b⟩ => hp (Subtype.ext (Prod.ext a b))]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit Chevalley decomposition of every element `X ∈ so(2k + 1, ℂ)`. -/
lemma soOdd_decomp {k : ℕ} (X : SOOddC k) :
    X = (∑ p : Fin k × Fin k, X.val (Sum.inr (Sum.inl p.1)) (Sum.inr (Sum.inl p.2)) • soOddE p.1 p.2) +
        (∑ p : SOOddLtIdx k, X.val (Sum.inr (Sum.inl p.1.1)) (Sum.inr (Sum.inr p.1.2)) • soOddB p.1.1 p.1.2) +
        (∑ p : SOOddLtIdx k, X.val (Sum.inr (Sum.inr p.1.1)) (Sum.inr (Sum.inl p.1.2)) • soOddC p.1.1 p.1.2) +
        (∑ i : Fin k, X.val (Sum.inl ()) (Sum.inr (Sum.inr i)) • soOddP i) +
        (∑ i : Fin k, X.val (Sum.inl ()) (Sum.inr (Sum.inl i)) • soOddQ i) := by
  obtain ⟨hU, hC1, hC2, hDD, hBB, hCC⟩ := soOdd_entry_relations X
  apply Subtype.ext; ext (⟨⟩ | r | r) (⟨⟩ | c | c) <;>
    simp only [soOdd_add_val, Matrix.add_apply, soOdd_sum_val, Matrix.sum_apply, SetLike.val_smul,
      Matrix.smul_apply, smul_eq_mul, soOddE, soOddB, soOddC, soOddP, soOddQ, soOddMk_11, soOddMk_12l,
      soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr,
      Pi.zero_apply, Matrix.zero_apply, sub_zero, neg_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · exact hU () ()
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]
  · rw [hC1 () r]; simp [Pi.single_apply]; ring
  · rw [Finset.sum_eq_single (r, c) (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
      (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
  · rw [soOdd_skewSingle_sum (fun p => X.val (Sum.inr (Sum.inl p.1.1)) (Sum.inr (Sum.inr p.1.2))) r c]
    split_ifs with h1 h2; · rfl
    · rw [hBB r c]
    · have hrc : r = c := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst hrc; linear_combination (hBB r r) / 2
  · rw [hC2 () r]; simp [Pi.single_apply]; ring
  · rw [soOdd_skewSingle_sum (fun p => X.val (Sum.inr (Sum.inr p.1.1)) (Sum.inr (Sum.inl p.1.2))) r c]
    split_ifs with h1 h2; · rfl
    · rw [hCC r c]
    · have hrc : r = c := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst hrc; linear_combination (hCC r r) / 2
  · rw [Finset.sum_eq_single (c, r) (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp)
      (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single, hDD]

/-! ### 2. Exact All-Rank Killing Form and `[LieAlgebra.IsKilling ℂ (SOOddC k)]` -/

private def soOddBasisVec {k : ℕ} : SOOddBasisIdx k → SOOddC k
  | Sum.inl p => soOddE p.1 p.2 | Sum.inr (Sum.inl (Sum.inl p)) => soOddB p.1.1 p.1.2
  | Sum.inr (Sum.inl (Sum.inr p)) => soOddC p.1.1 p.1.2
  | Sum.inr (Sum.inr (Sum.inl i)) => soOddP i | Sum.inr (Sum.inr (Sum.inr i)) => soOddQ i

private def soOddCoordEquiv (k : ℕ) : SOOddC k ≃ₗ[ℂ] (SOOddBasisIdx k → ℂ) where
  toFun X
    | Sum.inl p => X.val (Sum.inr (Sum.inl p.1)) (Sum.inr (Sum.inl p.2))
    | Sum.inr (Sum.inl (Sum.inl p)) => X.val (Sum.inr (Sum.inl p.1.1)) (Sum.inr (Sum.inr p.1.2))
    | Sum.inr (Sum.inl (Sum.inr p)) => X.val (Sum.inr (Sum.inr p.1.1)) (Sum.inr (Sum.inl p.1.2))
    | Sum.inr (Sum.inr (Sum.inl i)) => X.val (Sum.inl ()) (Sum.inr (Sum.inr i))
    | Sum.inr (Sum.inr (Sum.inr i)) => X.val (Sum.inl ()) (Sum.inr (Sum.inl i))
  invFun f := ∑ idx : SOOddBasisIdx k, f idx • soOddBasisVec idx
  left_inv X := by dsimp only; simp only [Fintype.sum_sum_type]; rw [← add_assoc, ← add_assoc, ← add_assoc]; exact (soOdd_decomp X).symm
  right_inv f := by
    dsimp only; ext idx; rcases idx with ⟨r, c⟩ | (⟨⟨r, c⟩, hrc⟩ | ⟨⟨r, c⟩, hrc⟩) | (i | i)
    · change (∑ idx : SOOddBasisIdx k, f idx • soOddBasisVec idx).val (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl c)) = _
      rw [soOdd_sum_val, Matrix.sum_apply]; simp only [Fintype.sum_sum_type, soOddBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soOddE, soOddB, soOddC, soOddP, soOddQ, soOddMk_22ll, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (r, c) (fun p _ hp => by simp [Matrix.single]; intro h1 h2; exact absurd (Prod.ext h1 h2) hp) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
    · change (∑ idx : SOOddBasisIdx k, f idx • soOddBasisVec idx).val (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inr c)) = _
      rw [soOdd_sum_val, Matrix.sum_apply]; simp only [Fintype.sum_sum_type, soOddBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soOddE, soOddB, soOddC, soOddP, soOddQ, soOddMk_22lr, Matrix.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [soOdd_skewSingle_sum (fun p => f (Sum.inr (Sum.inl (Sum.inl p)))) r c, dif_pos hrc]
    · change (∑ idx : SOOddBasisIdx k, f idx • soOddBasisVec idx).val (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl c)) = _
      rw [soOdd_sum_val, Matrix.sum_apply]; simp only [Fintype.sum_sum_type, soOddBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soOddE, soOddB, soOddC, soOddP, soOddQ, soOddMk_22rl, Matrix.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [soOdd_skewSingle_sum (fun p => f (Sum.inr (Sum.inl (Sum.inr p)))) r c, dif_pos hrc]
    · change (∑ idx : SOOddBasisIdx k, f idx • soOddBasisVec idx).val (Sum.inl ()) (Sum.inr (Sum.inr i)) = _
      rw [soOdd_sum_val, Matrix.sum_apply]; simp only [Fintype.sum_sum_type, soOddBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soOddE, soOddB, soOddC, soOddP, soOddQ, soOddMk_12r, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · change (∑ idx : SOOddBasisIdx k, f idx • soOddBasisVec idx).val (Sum.inl ()) (Sum.inr (Sum.inl i)) = _
      rw [soOdd_sum_val, Matrix.sum_apply]; simp only [Fintype.sum_sum_type, soOddBasisVec, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soOddE, soOddB, soOddC, soOddP, soOddQ, soOddMk_12l, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  map_add' _ _ := by ext idx; rcases idx with _ | (_ | _) | (_ | _) <;> rfl
  map_smul' _ _ := by ext idx; rcases idx with _ | (_ | _) | (_ | _) <;> rfl

private def soOddBasis (k : ℕ) : Module.Basis (SOOddBasisIdx k) ℂ (SOOddC k) := Basis.ofEquivFun (soOddCoordEquiv k)
instance soOddC_finite (k : ℕ) : Module.Finite ℂ (SOOddC k) := Module.Finite.of_basis (soOddBasis k)
private lemma soOddBasis_eq {k : ℕ} (idx : SOOddBasisIdx k) : soOddBasis k idx = soOddBasisVec idx := by
  have hL : soOddBasis k idx = (soOddCoordEquiv k).symm (Pi.single idx 1) := by
    apply (soOddCoordEquiv k).injective; rw [(soOddCoordEquiv k).apply_symm_apply]; ext j
    rw [soOddBasis, ← Basis.ofEquivFun_repr_apply, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]; simp [eq_comm]
  rw [hL]; change ∑ j : SOOddBasisIdx k, Pi.single (M := fun _ => ℂ) idx (1 : ℂ) j • soOddBasisVec j = soOddBasisVec idx
  rw [Finset.sum_eq_single idx (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp

private lemma soOdd_sum_lt_twice {k : ℕ} (f : Fin k → Fin k → ℂ) (hdiag : ∀ i, f i i = 0) (hsym : ∀ i j, f j i = f i j) :
    2 * (∑ p : SOOddLtIdx k, f p.1.1 p.1.2) = ∑ i : Fin k, ∑ j : Fin k, f i j := by
  have h1 : ∑ p : SOOddLtIdx k, f p.1.1 p.1.2 = ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2 :=
    (Finset.sum_subtype _ (fun _ => by simp) fun p : Fin k × Fin k => f p.1 p.2).symm
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p.1 p.2 = ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), f p.1 p.2 :=
    Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩) (fun p _ => (hsym p.1 p.2).symm)
  rw [h1, two_mul]; conv_lhs => rhs; rw [← hgt]
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2), ← Fintype.sum_prod_type']
  exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
    rw [le_antisymm (not_lt.mp fun h => hp (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      (not_lt.mp fun h => hp (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))), hdiag]

private lemma soOdd_ad2_val {k : ℕ} (X Y Z : SOOddC k) :
    ⁅X, ⁅Y, Z⁆⁆.val = X.val * Y.val * Z.val - X.val * Z.val * Y.val - Y.val * Z.val * X.val + Z.val * (Y.val * X.val) := by
  change X.val * (Y.val * Z.val - Z.val * Y.val) - (Y.val * Z.val - Z.val * Y.val) * X.val = _
  simp only [mul_sub, sub_mul, Matrix.mul_assoc]; abel

private lemma soOdd_mul_E {k : ℕ} (M N : MatSOOdd k) (i j r c : Fin k) :
    (M * (soOddE i j).val * N) (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl c)) = M (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl i)) * N (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl c)) - M (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inr j)) * N (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl c)) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soOddE, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Matrix.single, Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add, mul_ite, mul_one, mul_neg, Finset.sum_const_zero, Finset.sum_neg_distrib, sub_eq_add_neg, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; simp [Finset.sum_ite_eq]
private lemma soOdd_mul_B {k : ℕ} (M N : MatSOOdd k) (i j r c : Fin k) :
    (M * (soOddB i j).val * N) (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inr c)) = M (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl i)) * N (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr c)) - M (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl j)) * N (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr c)) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soOddB, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Matrix.single, Matrix.of_apply, sub_zero, neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const_zero, ite_and, mul_ite, ite_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; simp [Finset.sum_ite_eq]
private lemma soOdd_mul_C {k : ℕ} (M N : MatSOOdd k) (i j r c : Fin k) :
    (M * (soOddC i j).val * N) (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl c)) = M (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inr i)) * N (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl c)) - M (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inr j)) * N (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl c)) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soOddC, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Matrix.single, Matrix.of_apply, sub_zero, neg_zero, mul_zero, zero_mul, add_zero, zero_add, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_const_zero, ite_and, mul_ite, ite_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; simp [Finset.sum_ite_eq]
private lemma soOdd_mul_P {k : ℕ} (M N : MatSOOdd k) (i : Fin k) :
    (M * (soOddP i).val * N) (Sum.inl ()) (Sum.inr (Sum.inr i)) = M (Sum.inl ()) (Sum.inl ()) * N (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) - 2 * M (Sum.inl ()) (Sum.inr (Sum.inl i)) * N (Sum.inl ()) (Sum.inr (Sum.inr i)) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soOddP, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Pi.single_apply, sub_zero, neg_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, Finset.univ_unique, Finset.sum_singleton, mul_ite, ite_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
private lemma soOdd_mul_Q {k : ℕ} (M N : MatSOOdd k) (i : Fin k) :
    (M * (soOddQ i).val * N) (Sum.inl ()) (Sum.inr (Sum.inl i)) = M (Sum.inl ()) (Sum.inl ()) * N (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) - 2 * M (Sum.inl ()) (Sum.inr (Sum.inr i)) * N (Sum.inl ()) (Sum.inr (Sum.inl i)) := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, soOddQ, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Pi.single_apply, sub_zero, neg_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, Finset.univ_unique, Finset.sum_singleton, mul_ite, ite_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
private lemma soOdd_ad2_E_term {k : ℕ} (X Y : SOOddC k) (i j : Fin k) :
    ⁅X, ⁅Y, soOddE i j⁆⁆.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = (X.val * Y.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) + (Y.val * X.val) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) * Y.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) - Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) * X.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) := by
  have hXCC := (soOdd_entry_relations X).2.2.2.2.2; have hYCC := (soOdd_entry_relations Y).2.2.2.2.2
  rw [soOdd_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
  have h1 := soOdd_mul_E (X.val * Y.val) 1 i j i j; have h2 := soOdd_mul_E X.val Y.val i j i j; have h3 := soOdd_mul_E Y.val X.val i j i j; have h4 := soOdd_mul_E 1 (Y.val * X.val) i j i j
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, not_false_eq_true, mul_one, one_mul, mul_zero, zero_mul, sub_zero, hYCC i j, hXCC i j] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
private lemma soOdd_ad2_B_term {k : ℕ} (X Y : SOOddC k) (i j : Fin k) :
    ⁅X, ⁅Y, soOddB i j⁆⁆.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = ((X.val * Y.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) - if i = j then (X.val * Y.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) else 0) + ((Y.val * X.val) (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j)) - if i = j then (Y.val * X.val) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) else 0) + X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) * Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) + Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) := by
  have hXDD := (soOdd_entry_relations X).2.2.2.1; have hYDD := (soOdd_entry_relations Y).2.2.2.1
  rw [soOdd_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
  have h1 := soOdd_mul_B (X.val * Y.val) 1 i j i j; have h2 := soOdd_mul_B X.val Y.val i j i j; have h3 := soOdd_mul_B Y.val X.val i j i j; have h4 := soOdd_mul_B 1 (Y.val * X.val) i j i j
  simp only [Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, hXDD, hYDD] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; by_cases h : i = j <;> [ (subst h; simp); (simp [h]; ring) ]
private lemma soOdd_ad2_C_term {k : ℕ} (X Y : SOOddC k) (i j : Fin k) :
    ⁅X, ⁅Y, soOddC i j⁆⁆.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = ((X.val * Y.val) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) - if i = j then (X.val * Y.val) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) else 0) + ((Y.val * X.val) (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - if i = j then (Y.val * X.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) else 0) + X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) * Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) + Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) - Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) * X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := by
  have hXDD := (soOdd_entry_relations X).2.2.2.1; have hYDD := (soOdd_entry_relations Y).2.2.2.1
  rw [soOdd_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
  have h1 := soOdd_mul_C (X.val * Y.val) 1 i j i j; have h2 := soOdd_mul_C X.val Y.val i j i j; have h3 := soOdd_mul_C Y.val X.val i j i j; have h4 := soOdd_mul_C 1 (Y.val * X.val) i j i j
  simp only [Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, hXDD, hYDD] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; by_cases h : i = j <;> [ (subst h; simp); (simp [h]; ring) ]

/-- Exact all-rank Killing form identity `killingForm ℂ (SOOddC k) X Y = (2 * k - 1) * Tr(X * Y)`. -/
theorem soOdd_killingForm_eq {k : ℕ} (X Y : SOOddC k) :
    killingForm ℂ (SOOddC k) X Y = (2 * (k : ℂ) - 1) * Matrix.trace (X.val * Y.val) := by
  obtain ⟨hXU, hXC1, hXC2, hXDD, _, _⟩ := soOdd_entry_relations X
  obtain ⟨hYU, hYC1, hYC2, hYDD, _, _⟩ := soOdd_entry_relations Y
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ (soOddBasis k), Matrix.trace]
  have hdiag (idx : SOOddBasisIdx k) :
      LinearMap.toMatrix (soOddBasis k) (soOddBasis k) (LieAlgebra.ad ℂ (SOOddC k) X ∘ₗ LieAlgebra.ad ℂ (SOOddC k) Y) idx idx =
        soOddCoordEquiv k ⁅X, ⁅Y, soOddBasisVec idx⁆⁆ idx := by
    rw [LinearMap.toMatrix_apply, soOddBasis_eq, soOddBasis, Basis.ofEquivFun_repr_apply]; rfl
  simp_rw [Matrix.diag_apply, hdiag, Fintype.sum_sum_type]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have hBsum : 2 * (∑ p : SOOddLtIdx k, ⁅X, ⁅Y, soOddB p.1.1 p.1.2⁆⁆.val (Sum.inr (Sum.inl p.1.1)) (Sum.inr (Sum.inr p.1.2))) =
      ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soOddB i j⁆⁆.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by
    refine soOdd_sum_lt_twice (fun i j => ⁅X, ⁅Y, soOddB i j⁆⁆.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))) (fun i => by
      have h0 : soOddB i i = 0 := Subtype.ext <| by ext (u | a | a) (v | b | b) <;> simp [soOddB, Matrix.single, and_comm]
      rw [h0, lie_zero, lie_zero]; rfl) fun i j => ?_
    have hsw : soOddB j i = -soOddB i j := Subtype.ext <| by ext (u | a | a) (v | b | b) <;> simp [soOddB, Matrix.single, and_comm]
    rw [hsw, lie_neg, lie_neg]; change -(⁅X, ⁅Y, soOddB i j⁆⁆.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i))) = _
    rw [(soOdd_entry_relations _).2.2.2.2.1 j i, neg_neg]
  have hCsum : 2 * (∑ p : SOOddLtIdx k, ⁅X, ⁅Y, soOddC p.1.1 p.1.2⁆⁆.val (Sum.inr (Sum.inr p.1.1)) (Sum.inr (Sum.inl p.1.2))) =
      ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soOddC i j⁆⁆.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) := by
    refine soOdd_sum_lt_twice (fun i j => ⁅X, ⁅Y, soOddC i j⁆⁆.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j))) (fun i => by
      have h0 : soOddC i i = 0 := Subtype.ext <| by ext (u | a | a) (v | b | b) <;> simp [soOddC, Matrix.single, and_comm]
      rw [h0, lie_zero, lie_zero]; rfl) fun i j => ?_
    have hsw : soOddC j i = -soOddC i j := Subtype.ext <| by ext (u | a | a) (v | b | b) <;> simp [soOddC, Matrix.single, and_comm]
    rw [hsw, lie_neg, lie_neg]; change -(⁅X, ⁅Y, soOddC i j⁆⁆.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i))) = _
    rw [(soOdd_entry_relations _).2.2.2.2.2 j i, neg_neg]
  change 2 * ((∑ p : Fin k × Fin k, ⁅X, ⁅Y, soOddE p.1 p.2⁆⁆.val (Sum.inr (Sum.inl p.1)) (Sum.inr (Sum.inl p.2))) +
      (((∑ p : SOOddLtIdx k, ⁅X, ⁅Y, soOddB p.1.1 p.1.2⁆⁆.val (Sum.inr (Sum.inl p.1.1)) (Sum.inr (Sum.inr p.1.2))) +
        (∑ p : SOOddLtIdx k, ⁅X, ⁅Y, soOddC p.1.1 p.1.2⁆⁆.val (Sum.inr (Sum.inr p.1.1)) (Sum.inr (Sum.inl p.1.2)))) +
       ((∑ i : Fin k, ⁅X, ⁅Y, soOddP i⁆⁆.val (Sum.inl ()) (Sum.inr (Sum.inr i))) +
        (∑ i : Fin k, ⁅X, ⁅Y, soOddQ i⁆⁆.val (Sum.inl ()) (Sum.inr (Sum.inl i)))))) = _
  rw [mul_add, mul_add, mul_add, mul_add, hBsum, hCsum, Fintype.sum_prod_type]
  set AA : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) * Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i))
  set BC : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) * Y.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i))
  set CB : ℂ := ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) * Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i))
  set PQ : ℂ := ∑ i : Fin k, X.val (Sum.inl ()) (Sum.inr (Sum.inl i)) * Y.val (Sum.inl ()) (Sum.inr (Sum.inr i))
  set QP : ℂ := ∑ i : Fin k, X.val (Sum.inl ()) (Sum.inr (Sum.inr i)) * Y.val (Sum.inl ()) (Sum.inr (Sum.inl i))
  set sX : ℂ := ∑ i : Fin k, X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))
  set sY : ℂ := ∑ i : Fin k, Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))
  have hXY0 : (X.val * Y.val) (Sum.inl ()) (Sum.inl ()) = -2 * PQ - 2 * QP := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hXU, hYU, hYC1, hYC2, mul_zero, zero_add]
    simp only [show ∀ a b : ℂ, a * (-2 * b) = -2 * (a * b) by intros; ring, ← Finset.mul_sum]; ring
  have hXY1 : ∑ i : Fin k, (X.val * Y.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) = AA + BC - 2 * QP := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_add_distrib, hXC1]
    simp only [show ∀ a b : ℂ, -2 * a * b = -2 * (a * b) by intros; ring, ← Finset.mul_sum]; ring
  have hXY2 : ∑ i : Fin k, (X.val * Y.val) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) = CB + AA - 2 * PQ := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Finset.sum_add_distrib, hXC2, hXDD, hYDD, neg_mul, mul_neg, neg_neg]
    have h1 : ∑ i : Fin k, -(2 * X.val (Sum.inl ()) (Sum.inr (Sum.inl i)) * Y.val (Sum.inl ()) (Sum.inr (Sum.inr i))) = -2 * PQ := by
      simp only [show ∀ a b : ℂ, -(2 * a * b) = -2 * (a * b) by intros; ring, ← Finset.mul_sum]; rfl
    have h2 : ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) * Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = AA := by rw [Finset.sum_comm]
    rw [h1, h2]; ring
  have hYX1 : ∑ i : Fin k, (Y.val * X.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) = AA + CB - 2 * PQ := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Finset.sum_add_distrib, hYC1]
    have h1 : ∑ i : Fin k, -2 * Y.val (Sum.inl ()) (Sum.inr (Sum.inr i)) * X.val (Sum.inl ()) (Sum.inr (Sum.inl i)) = -2 * PQ := by
      simp only [show ∀ a b : ℂ, -2 * a * b = -2 * (b * a) by intros; ring, ← Finset.mul_sum]; rfl
    have h2 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) = AA := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) * X.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) = CB := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, h3]; ring
  have hYX2 : ∑ i : Fin k, (Y.val * X.val) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) = BC + AA - 2 * QP := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Finset.sum_add_distrib, hYC2, hXDD, hYDD, neg_mul, mul_neg, neg_neg]
    have h1 : ∑ i : Fin k, -(2 * Y.val (Sum.inl ()) (Sum.inr (Sum.inl i)) * X.val (Sum.inl ()) (Sum.inr (Sum.inr i))) = -2 * QP := by
      simp only [show ∀ a b : ℂ, -(2 * a * b) = -2 * (b * a) by intros; ring, ← Finset.mul_sum]; rfl
    have h2 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = BC := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) * X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = AA :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2, h3]; ring
  have hTr : Matrix.trace (X.val * Y.val) = 2 * AA + BC + CB - 4 * PQ - 4 * QP := by
    rw [Matrix.trace, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    simp only [Matrix.diag_apply]; rw [hXY0, hXY1, hXY2]; ring
  have hs1 : ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) = sX * sY := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hs2 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) = sX * sY := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hE : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soOddE i j⁆⁆.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = (k : ℂ) * (AA + BC - 2 * QP) + (k : ℂ) * (AA + CB - 2 * PQ) - 2 * sX * sY - BC - CB := by
    simp only [soOdd_ad2_E_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) * X.val (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) = CB := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY1, hYX1, hs1, hs2, hs3]; ring
  have hB : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soOddB i j⁆⁆.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = ((k : ℂ) - 1) * (AA + BC - 2 * QP) + ((k : ℂ) - 1) * (BC + AA - 2 * QP) + 2 * sX * sY - 2 * AA := by
    simp only [soOdd_ad2_B_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) * X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) = AA := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY1, hYX2, hs1, hs2, hs3]; ring
  have hC : ∑ i : Fin k, ∑ j : Fin k, ⁅X, ⁅Y, soOddC i j⁆⁆.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = ((k : ℂ) - 1) * (CB + AA - 2 * PQ) + ((k : ℂ) - 1) * (AA + CB - 2 * PQ) + 2 * sX * sY - 2 * AA := by
    simp only [soOdd_ad2_C_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hs3 : ∑ i : Fin k, ∑ j : Fin k, X.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) * Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = AA := by rw [Finset.sum_comm]
    have hs4 : ∑ i : Fin k, ∑ j : Fin k, Y.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) * X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = AA := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, hXY2, hYX1, hs1, hs2, hs3, hs4]; ring
  have hP : ∑ i : Fin k, ⁅X, ⁅Y, soOddP i⁆⁆.val (Sum.inl ()) (Sum.inr (Sum.inr i)) = (k : ℂ) * (-2 * PQ - 2 * QP) + 2 * PQ + 2 * QP + (BC + AA - 2 * QP) := by
    have ht (i : Fin k) : ⁅X, ⁅Y, soOddP i⁆⁆.val (Sum.inl ()) (Sum.inr (Sum.inr i)) = (X.val * Y.val) (Sum.inl ()) (Sum.inl ()) + 2 * (X.val (Sum.inl ()) (Sum.inr (Sum.inl i)) * Y.val (Sum.inl ()) (Sum.inr (Sum.inr i))) + 2 * (X.val (Sum.inl ()) (Sum.inr (Sum.inr i)) * Y.val (Sum.inl ()) (Sum.inr (Sum.inl i))) + (Y.val * X.val) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) := by
      rw [soOdd_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := soOdd_mul_P (X.val * Y.val) 1 i; have h2 := soOdd_mul_P X.val Y.val i; have h3 := soOdd_mul_P Y.val X.val i; have h4 := soOdd_mul_P 1 (Y.val * X.val) i
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Sum.inl_ne_inr, not_false_eq_true, mul_one, one_mul, mul_zero, zero_mul, sub_zero, hXU, hYU] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; rw [hXY0, hYX2]
  have hQ : ∑ i : Fin k, ⁅X, ⁅Y, soOddQ i⁆⁆.val (Sum.inl ()) (Sum.inr (Sum.inl i)) = (k : ℂ) * (-2 * PQ - 2 * QP) + 2 * QP + 2 * PQ + (AA + CB - 2 * PQ) := by
    have ht (i : Fin k) : ⁅X, ⁅Y, soOddQ i⁆⁆.val (Sum.inl ()) (Sum.inr (Sum.inl i)) = (X.val * Y.val) (Sum.inl ()) (Sum.inl ()) + 2 * (X.val (Sum.inl ()) (Sum.inr (Sum.inr i)) * Y.val (Sum.inl ()) (Sum.inr (Sum.inl i))) + 2 * (X.val (Sum.inl ()) (Sum.inr (Sum.inl i)) * Y.val (Sum.inl ()) (Sum.inr (Sum.inr i))) + (Y.val * X.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) := by
      rw [soOdd_ad2_val]; simp only [Matrix.add_apply, Matrix.sub_apply]
      have h1 := soOdd_mul_Q (X.val * Y.val) 1 i; have h2 := soOdd_mul_Q X.val Y.val i; have h3 := soOdd_mul_Q Y.val X.val i; have h4 := soOdd_mul_Q 1 (Y.val * X.val) i
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Sum.inl_ne_inr, not_false_eq_true, mul_one, one_mul, mul_zero, zero_mul, sub_zero, hXU, hYU] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; rw [hXY0, hYX1]
  rw [hE, hB, hC, hP, hQ, hTr]; ring

/-- All-rank `SOOddC k = so(2k + 1, ℂ)` satisfies Mathlib's `LieAlgebra.IsKilling ℂ (SOOddC k)`. -/
instance soOddC_isKilling (k : ℕ) : LieAlgebra.IsKilling ℂ (SOOddC k) := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have h2k : (2 * (k : ℂ) - 1) ≠ 0 := fun h0 => by
    have hN : 2 * k = 1 := Nat.cast_injective (R := ℂ) (by push_cast; linear_combination h0); omega
  have htr0 : Matrix.trace (A.val * (soOddConjTranspose A).val) = 0 := by
    have h0 := hA (soOddConjTranspose A); rw [soOdd_killingForm_eq, Matrix.trace_mul_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left h2k
  have hwt_pos (p : SOOddIdx k) : 0 < soOddMetricWt p := by rcases p with _ | _ <;> norm_num [soOddMetricWt]
  have hre : ∑ p : SOOddIdx k, ∑ q : SOOddIdx k, (soOddMetricWt p / soOddMetricWt q) * ‖A.val p q‖ ^ 2 = 0 := by
    have h0 : (Matrix.trace (A.val * (soOddConjTranspose A).val)).re = 0 := by rw [htr0]; rfl
    rw [Matrix.trace, Complex.re_sum] at h0; refine (Finset.sum_congr rfl fun p _ => ?_).trans h0
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change _ = (A.val p q * (((soOddMetricWt p / soOddMetricWt q : ℝ) : ℂ) * star (A.val p q))).re
    rw [show A.val p q * (((soOddMetricWt p / soOddMetricWt q : ℝ) : ℂ) * star (A.val p q)) =
        (((soOddMetricWt p / soOddMetricWt q) * ‖A.val p q‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def, mul_left_comm, Complex.mul_conj']]
    exact (Complex.ofReal_re _).symm
  apply Subtype.ext; ext p q
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (div_nonneg (le_of_lt (hwt_pos a)) (le_of_lt (hwt_pos b))) (sq_nonneg _)).mp hre p (Finset.mem_univ p)
  have hq := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_nonneg (div_nonneg (le_of_lt (hwt_pos p)) (le_of_lt (hwt_pos b))) (sq_nonneg _)).mp hp q (Finset.mem_univ q)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left (ne_of_gt (div_pos (hwt_pos p) (hwt_pos q)))))

/-! ### 3. Diagonal Cartan Subalgebra, Weight Functionals, and Cartan Brackets -/

/-- Diagonal Cartan subalgebra `soOddCartanLie k ⊂ SOOddC k`. -/
def soOddCartanLie (k : ℕ) : LieSubalgebra ℂ (SOOddC k) where
  carrier := {H : SOOddC k | ∀ a b : SOOddIdx k, a ≠ b → H.val a b = 0}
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

/-- Diagonal entry profile `0` on `inl ()`, `c i` on `inr (inl i)`, `-c i` on `inr (inr i)`. -/
def soOddDiagFn {k : ℕ} (c : Fin k → ℂ) : SOOddIdx k → ℂ
  | Sum.inl _ => 0 | Sum.inr (Sum.inl i) => c i | Sum.inr (Sum.inr i) => -c i

lemma soOddCartan_val_eq_diagonal {k : ℕ} (H : soOddCartanLie k) :
    H.1.val = Matrix.diagonal (soOddDiagFn fun i => H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) := by
  obtain ⟨hU, _, _, hDD, _, _⟩ := soOdd_entry_relations H.1
  ext a b; by_cases hab : a = b
  · subst hab; rcases a with u | i | i <;> simp [soOddDiagFn, hU, hDD]
  · simp [H.2 a b hab, hab]

instance soOddCartanLie_isLieAbelian (k : ℕ) : IsLieAbelian (soOddCartanLie k) :=
  ⟨fun x y => Subtype.ext <| Subtype.ext <| by
    change x.1.val * y.1.val - y.1.val * x.1.val = 0
    rw [soOddCartan_val_eq_diagonal x, soOddCartan_val_eq_diagonal y, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
    congr 1; ext a; ring⟩

/-- Basis Cartan element `H_i ∈ soOddCartanLie k`. -/
def soOddCartanH {k : ℕ} (i : Fin k) : soOddCartanLie k :=
  ⟨soOddH i, fun a b hab => by
    rcases a with u | a | a <;> rcases b with v | b | b <;> simp [soOddH, Matrix.single]
    · intro h1 h2; exact hab (by subst h1; subst h2; rfl)
    · intro h1 h2; exact hab (by subst h1; subst h2; rfl)⟩

private lemma soOdd_sum_H_val {k : ℕ} (c : Fin k → ℂ) :
    (∑ i : Fin k, c i • soOddH i).val = Matrix.diagonal (soOddDiagFn c) := by
  rw [soOdd_sum_val]; ext (u | a | a) (v | b | b) <;>
    simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, soOddH, soOddMk_11, soOddMk_12l,
      soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply,
      Matrix.zero_apply, Matrix.single, Matrix.of_apply, Matrix.diagonal_apply, soOddDiagFn, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, sub_zero, mul_zero, Finset.sum_const_zero, ↓reduceIte]
  · by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hab]; exact Finset.sum_eq_zero fun i _ => by by_cases ha : i = a <;> [ (subst ha; simp [hab]); simp [ha] ]
  · by_cases hab : a = b
    · subst hab; rw [if_pos rfl, Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hab]; exact Finset.sum_eq_zero fun i _ => by by_cases ha : i = a <;> [ (subst ha; simp [hab]); simp [ha] ]

lemma soOddCartan_decomp {k : ℕ} (H : soOddCartanLie k) :
    (H : SOOddC k) = ∑ i : Fin k, H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) • soOddH i :=
  Subtype.ext <| (soOddCartan_val_eq_diagonal H).trans (soOdd_sum_H_val _).symm

instance soOddCartanLie_isCartanSubalgebra (k : ℕ) : (soOddCartanLie k).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    let Hreg : soOddCartanLie k := ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℂ) • soOddCartanH i
    have hmem : ⁅z, (Hreg : SOOddC k)⁆ ∈ soOddCartanLie k := (LieSubalgebra.mem_normalizer_iff _ _).mp hz Hreg.1 Hreg.2
    let d : SOOddIdx k → ℂ := soOddDiagFn fun i : Fin k => ((i.1 + 1 : ℕ) : ℂ)
    have hreg_diag : Hreg.1.val = Matrix.diagonal d := by
      have h1 : (Hreg : SOOddC k) = ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℂ) • soOddH i := by simp [Hreg, soOddCartanH]
      rw [h1, soOdd_sum_H_val]
    intro a b hab; have h0 : (z.val * Hreg.1.val - Hreg.1.val * z.val) a b = 0 := hmem a b hab
    rw [hreg_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h0
    have hne : d b - d a ≠ 0 := by
      rcases a with ⟨⟩ | a | a <;> rcases b with ⟨⟩ | b | b
      · exact absurd rfl hab
      · simp only [d, soOddDiagFn, sub_zero]; exact_mod_cast (show b.1 + 1 ≠ 0 by omega)
      · simp only [d, soOddDiagFn, sub_zero, neg_ne_zero]; exact_mod_cast (show b.1 + 1 ≠ 0 by omega)
      · simp only [d, soOddDiagFn, zero_sub, neg_ne_zero]; exact_mod_cast (show a.1 + 1 ≠ 0 by omega)
      · simp only [d, soOddDiagFn, sub_ne_zero]; intro heq
        exact hab (congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext (by have := Nat.cast_injective (R := ℂ) heq; omega)).symm)
      · simp only [d, soOddDiagFn, sub_eq_add_neg, ← neg_add, neg_ne_zero]; exact_mod_cast (show (b.1 + 1 + (a.1 + 1) : ℕ) ≠ 0 by omega)
      · simp only [d, soOddDiagFn, zero_sub, neg_neg]; exact_mod_cast (show a.1 + 1 ≠ 0 by omega)
      · simp only [d, soOddDiagFn, sub_neg_eq_add]; exact_mod_cast (show (b.1 + 1 + (a.1 + 1) : ℕ) ≠ 0 by omega)
      · simp only [d, soOddDiagFn, sub_ne_zero]; intro heq
        have heq' : ((b.1 + 1 : ℕ) : ℂ) = ((a.1 + 1 : ℕ) : ℂ) := neg_inj.mp heq
        exact hab (congrArg (fun x => Sum.inr (Sum.inr x)) (Fin.ext (by have := Nat.cast_injective (R := ℂ) heq'; omega)).symm)
    exact (mul_eq_zero.mp (show (d b - d a) * z.val a b = 0 by linear_combination h0)).resolve_left hne

/-- Weight functional `H ↦ ∑ i, c i * H_{inr (inl i), inr (inl i)}` on `soOddCartanLie k`. -/
def soOddWtFun {k : ℕ} (c : Fin k → ℂ) : Module.Dual ℂ (soOddCartanLie k) where
  toFun H := ∑ i : Fin k, c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))
  map_add' x y := by change ∑ i : Fin k, c i * (x.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) + y.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) = _; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by change ∑ i : Fin k, c i * (r * x.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) = r * _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] lemma soOddWtFun_H {k : ℕ} (c : Fin k → ℂ) (i : Fin k) : soOddWtFun c (soOddCartanH i) = c i := by
  simp only [soOddWtFun, LinearMap.coe_mk, AddHom.coe_mk, soOddCartanH, soOddH, soOddMk_22ll, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp

lemma soOddWtFun_ext_dual {k : ℕ} (μ : Module.Dual ℂ (soOddCartanLie k)) : μ = soOddWtFun (fun i => μ (soOddCartanH i)) := LinearMap.ext fun H => by
  have hH : H = ∑ i : Fin k, H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) • soOddCartanH i := Subtype.ext <| (soOddCartan_decomp H).trans (by simp [soOddCartanH])
  conv_lhs => rw [hH, map_sum]
  simp only [map_smul, smul_eq_mul, soOddWtFun, LinearMap.coe_mk, AddHom.coe_mk]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma soOdd_bracket_H_aux {k : ℕ} (H : soOddCartanLie k) (X : SOOddC k) (c : Fin k → ℂ)
    (h : ∀ a b : SOOddIdx k, (soOddDiagFn (fun i => H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) a -
       soOddDiagFn (fun i => H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) b) * X.val a b = (soOddWtFun c H) * X.val a b) :
    ⁅(H : SOOddC k), X⁆ = soOddWtFun c H • X := by
  apply Subtype.ext; ext a b; change (H.1.val * X.val - X.val * H.1.val) a b = soOddWtFun c H * X.val a b
  conv_lhs => rw [soOddCartan_val_eq_diagonal H]
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; linear_combination h a b

lemma soOdd_cartan_bracket_E {k : ℕ} (H : soOddCartanLie k) (i j : Fin k) :
    ⁅(H : SOOddC k), soOddE i j⁆ = soOddWtFun (Pi.single i 1 - Pi.single j 1) H • soOddE i j :=
  soOdd_bracket_H_aux H (soOddE i j) (Pi.single i 1 - Pi.single j 1) fun a b => by
    have hv : soOddWtFun (Pi.single i 1 - Pi.single j 1) H = H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) - H.1.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) := by
      simp [soOddWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    rw [hv]; rcases a with u | a | a <;> rcases b with v | b | b <;>
      simp only [soOddE, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Matrix.single, Matrix.of_apply, soOddDiagFn, sub_zero, mul_zero]
    · by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; simp
      · simp [h1]
    · by_cases h1 : i = b ∧ j = a; · obtain ⟨rfl, rfl⟩ := h1; simp; ring
      · simp [h1]

lemma soOdd_cartan_bracket_B {k : ℕ} (H : soOddCartanLie k) (i j : Fin k) :
    ⁅(H : SOOddC k), soOddB i j⁆ = soOddWtFun (Pi.single i 1 + Pi.single j 1) H • soOddB i j :=
  soOdd_bracket_H_aux H (soOddB i j) (Pi.single i 1 + Pi.single j 1) fun a b => by
    have hv : soOddWtFun (Pi.single i 1 + Pi.single j 1) H = H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) + H.1.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) := by
      simp [soOddWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hv]; rcases a with u | a | a <;> rcases b with v | b | b <;>
      simp only [soOddB, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Matrix.single, Matrix.of_apply, soOddDiagFn, sub_zero, neg_zero, mul_zero]
    by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; ring
    · by_cases h2 : i = b ∧ j = a; · obtain ⟨rfl, rfl⟩ := h2; ring
      · simp [h1, h2]

lemma soOdd_cartan_bracket_C {k : ℕ} (H : soOddCartanLie k) (i j : Fin k) :
    ⁅(H : SOOddC k), soOddC i j⁆ = soOddWtFun (-(Pi.single i 1 + Pi.single j 1)) H • soOddC i j :=
  soOdd_bracket_H_aux H (soOddC i j) (-(Pi.single i 1 + Pi.single j 1)) fun a b => by
    have hv : soOddWtFun (-(Pi.single i 1 + Pi.single j 1)) H = -(H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) + H.1.val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j))) := by
      simp [soOddWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hv]; rcases a with u | a | a <;> rcases b with v | b | b <;>
      simp only [soOddC, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Matrix.single, Matrix.of_apply, soOddDiagFn, sub_zero, neg_zero, mul_zero]
    by_cases h1 : i = a ∧ j = b; · obtain ⟨rfl, rfl⟩ := h1; ring
    · by_cases h2 : i = b ∧ j = a; · obtain ⟨rfl, rfl⟩ := h2; ring
      · simp [h1, h2]

lemma soOdd_cartan_bracket_P {k : ℕ} (H : soOddCartanLie k) (i : Fin k) :
    ⁅(H : SOOddC k), soOddP i⁆ = soOddWtFun (Pi.single i 1) H • soOddP i :=
  soOdd_bracket_H_aux H (soOddP i) (Pi.single i 1) fun a b => by
    have hv : soOddWtFun (Pi.single i 1) H = H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) := by simp [soOddWtFun, Pi.single_apply]
    rw [hv]; rcases a with u | a | a <;> rcases b with v | b | b <;>
      simp only [soOddP, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Pi.single_apply, soOddDiagFn, sub_zero, neg_zero, mul_zero]
    · by_cases h : b = i <;> [ (subst h; simp); simp [h] ]
    · by_cases h : a = i <;> [ (subst h; simp); simp [h] ]

lemma soOdd_cartan_bracket_Q {k : ℕ} (H : soOddCartanLie k) (i : Fin k) :
    ⁅(H : SOOddC k), soOddQ i⁆ = soOddWtFun (-(Pi.single i 1)) H • soOddQ i :=
  soOdd_bracket_H_aux H (soOddQ i) (-(Pi.single i 1)) fun a b => by
    have hv : soOddWtFun (-(Pi.single i 1)) H = -H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) := by simp [soOddWtFun, Pi.single_apply]
    rw [hv]; rcases a with u | a | a <;> rcases b with v | b | b <;>
      simp only [soOddQ, soOddMk_11, soOddMk_12l, soOddMk_12r, soOddMk_21l, soOddMk_21r, soOddMk_22ll, soOddMk_22lr, soOddMk_22rl, soOddMk_22rr, Pi.zero_apply, Matrix.zero_apply, Pi.single_apply, soOddDiagFn, sub_zero, neg_zero, mul_zero]
    · by_cases h : b = i <;> [ (subst h; simp); simp [h] ]
    · by_cases h : a = i <;> [ (subst h; simp); simp [h] ]

lemma soOdd_mem_rootSpace {k : ℕ} {X : SOOddC k} {c : Fin k → ℂ}
    (hbr : ∀ H : soOddCartanLie k, ⁅(H : SOOddC k), X⁆ = soOddWtFun c H • X) :
    X ∈ rootSpace (soOddCartanLie k) (⇑(soOddWtFun c)) :=
  (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(H : SOOddC k), X⁆ - soOddWtFun c H • X = 0; rw [hbr H, sub_self]⟩

end
end EverythingIsALie.Lie.Algebras