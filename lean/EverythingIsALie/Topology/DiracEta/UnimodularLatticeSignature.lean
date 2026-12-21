/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.GaussianPoissonSummation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Unimodular Symmetric Integer Lattices, Signature, and Characteristic (Wu) Vectors

This module defines the real signature `latticeSignature Q` of a symmetric integer matrix `Q`
from the eigenvalues of `Q.map Int.cast`, proves block-sum additivity, negation, positive-definite
signature, existence and uniqueness mod 2 of characteristic (Wu) vectors, elementary mod-8
invariance of `wᵀ Q w`, and the spectral eigenvalue-prefactor limit needed for Van der Blij's
theorem.
-/

namespace EverythingIsALie.Topology.VanDerBlij

open Matrix Complex Real MeasureTheory Filter _root_.Topology
open scoped Matrix BigOperators Real

noncomputable section

/-- Real matrix obtained by casting an integer matrix entrywise into `ℝ`. -/
def latticeReal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Q.map Int.cast

lemma isHermitian_latticeReal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) :
    (latticeReal Q).IsHermitian := by
  ext i j
  simp only [latticeReal, conjTranspose_apply, map_apply, star_trivial]
  exact congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hSymm i) j)

/-- Signature `σ(Q) = b₊ - b₋` of a symmetric integer matrix `Q`, defined from the eigenvalues of
`Q.map Int.cast` (and `0` for non-symmetric matrices). -/
def latticeSignature {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : ℤ := by
  classical
  exact if h : (latticeReal Q).IsHermitian then
    ((Finset.univ.filter fun i => 0 < h.eigenvalues i).card : ℤ) -
      ((Finset.univ.filter fun i => h.eigenvalues i < 0).card : ℤ)
  else 0

lemma latticeSignature_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) :
    latticeSignature Q =
      ((Finset.univ.filter fun i => 0 < (isHermitian_latticeReal hSymm).eigenvalues i).card : ℤ) -
        ((Finset.univ.filter fun i => (isHermitian_latticeReal hSymm).eigenvalues i < 0).card : ℤ) := by
  classical
  unfold latticeSignature
  rw [dif_pos (isHermitian_latticeReal hSymm)]

lemma latticeSignature_eq_charpoly_roots {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) :
    latticeSignature Q =
      (((latticeReal Q).charpoly.roots.filter (0 < ·)).card : ℤ) -
        (((latticeReal Q).charpoly.roots.filter (· < 0)).card : ℤ) := by
  classical
  rw [latticeSignature_eq hSymm]
  have hroots := (isHermitian_latticeReal hSymm).roots_charpoly_eq_eigenvalues
  have hcomp : (RCLike.ofReal ∘ (isHermitian_latticeReal hSymm).eigenvalues) =
      (isHermitian_latticeReal hSymm).eigenvalues := rfl
  rw [hroots, hcomp, Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
  rfl

lemma det_sq_eq_one_of_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hUnim : IsUnit Q.det) :
    Q.det * Q.det = 1 := by
  rcases Int.isUnit_iff.mp hUnim with h | h <;> simp [h]

lemma abs_det_latticeReal_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hUnim : IsUnit Q.det) :
    |(latticeReal Q).det| = 1 := by
  have hmap : (latticeReal Q).det = (Q.det : ℝ) := by
    simpa [latticeReal] using (Int.castRingHom ℝ).map_det Q |>.symm
  rw [hmap]
  rcases Int.isUnit_iff.mp hUnim with h | h <;> simp [h]

lemma prod_abs_eigenvalues_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    ∏ i : Fin n, |(isHermitian_latticeReal hSymm).eigenvalues i| = 1 := by
  rw [← Finset.abs_prod]
  have hcast : (∏ i : Fin n, (isHermitian_latticeReal hSymm).eigenvalues i) =
      (latticeReal Q).det := (isHermitian_latticeReal hSymm).det_eq_prod_eigenvalues.symm
  rw [hcast]
  exact abs_det_latticeReal_eq_one hUnim

lemma eigenvalues_ne_zero_of_isUnit_det {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) (i : Fin n) :
    (isHermitian_latticeReal hSymm).eigenvalues i ≠ 0 := by
  intro hi
  have hprod := prod_abs_eigenvalues_eq_one hSymm hUnim
  have hzero : ∏ j : Fin n, |(isHermitian_latticeReal hSymm).eigenvalues j| = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  linarith

lemma latticeSignature_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hPos : (latticeReal Q).PosDef) : latticeSignature Q = n := by
  classical
  have hSymm : Q.IsSymm := by
    ext i j
    have hH := congrFun (congrFun hPos.isHermitian i) j
    simp only [latticeReal, conjTranspose_apply, map_apply, star_trivial] at hH
    exact Int.cast_injective hH
  rw [latticeSignature_eq hSymm]
  have hpos_all : ∀ i : Fin n, 0 < (isHermitian_latticeReal hSymm).eigenvalues i :=
    fun i => hPos.eigenvalues_pos i
  have h1 : (Finset.univ.filter fun i : Fin n =>
      0 < (isHermitian_latticeReal hSymm).eigenvalues i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hpos_all i
  have h2 : (Finset.univ.filter fun i : Fin n =>
      (isHermitian_latticeReal hSymm).eigenvalues i < 0) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_lt.mpr (hpos_all i).le
  simp [h1, h2]

lemma latticeSignature_neg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) :
    latticeSignature (-Q) = -latticeSignature Q := by
  classical
  have hSymmNeg : (-Q).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_neg, hSymm.eq]
  rw [latticeSignature_eq_charpoly_roots hSymmNeg, latticeSignature_eq_charpoly_roots hSymm]
  have hneg : latticeReal (-Q) = -latticeReal Q := by ext i j; simp [latticeReal]
  have hchar : (latticeReal (-Q)).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (-(isHermitian_latticeReal hSymm).eigenvalues i)) := by
    rw [hneg]
    have hdiag : -latticeReal Q =
        Unitary.conjStarAlgAut ℝ _ (isHermitian_latticeReal hSymm).eigenvectorUnitary
          (diagonal fun i => -(isHermitian_latticeReal hSymm).eigenvalues i) := by
      conv_lhs => rw [(isHermitian_latticeReal hSymm).spectral_theorem]
      rw [← map_neg]; congr 1; ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
    conv_lhs => rw [hdiag, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
    simp [charpoly_diagonal]
  have hroots_neg : (latticeReal (-Q)).charpoly.roots =
      Multiset.map (fun x => -x) (latticeReal Q).charpoly.roots := by
    rw [hchar, Polynomial.roots_prod]
    · have h1 := (isHermitian_latticeReal hSymm).roots_charpoly_eq_eigenvalues
      have hcomp : (RCLike.ofReal ∘ (isHermitian_latticeReal hSymm).eigenvalues) =
          (isHermitian_latticeReal hSymm).eigenvalues := rfl
      rw [h1, hcomp, Multiset.map_map]
      simp
    · simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
      exact fun _ => Polynomial.X_sub_C_ne_zero _
  rw [hroots_neg, Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
  simp only [Function.comp_def, neg_pos, neg_lt_zero]
  ring

/-- Block-diagonal direct sum `A ⊕ B` of integer matrices, indexed by `Fin (m + k)`. -/
def latticeBlockSum {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (m + k)) (Fin (m + k)) ℤ :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv

lemma latticeBlockSum_isSymm {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℤ}
    {B : Matrix (Fin k) (Fin k) ℤ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (latticeBlockSum A B).IsSymm := by
  ext i j; simp only [latticeBlockSum, transpose_apply, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [hA.apply, hB.apply]

lemma latticeBlockSum_det {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin k) (Fin k) ℤ) : (latticeBlockSum A B).det = A.det * B.det := by
  rw [latticeBlockSum, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

lemma latticeBlockSum_even {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℤ}
    {B : Matrix (Fin k) (Fin k) ℤ}
    (hA : ∀ x : Fin m → ℤ, (2 : ℤ) ∣ x ⬝ᵥ (A *ᵥ x))
    (hB : ∀ y : Fin k → ℤ, (2 : ℤ) ∣ y ⬝ᵥ (B *ᵥ y)) :
    ∀ z : Fin (m + k) → ℤ, (2 : ℤ) ∣ z ⬝ᵥ (latticeBlockSum A B *ᵥ z) := by
  intro z
  let x : Fin m → ℤ := fun i => z (finSumFinEquiv (Sum.inl i))
  let y : Fin k → ℤ := fun j => z (finSumFinEquiv (Sum.inr j))
  have hsplit : z ⬝ᵥ (latticeBlockSum A B *ᵥ z) = x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (B *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, latticeBlockSum, reindex_apply, submatrix_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp_rw [← finSumFinEquiv.sum_comp]
    simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, x, y]
  rw [hsplit]
  exact dvd_add (hA x) (hB y)

lemma latticeSignature_blockSum {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℤ}
    {B : Matrix (Fin k) (Fin k) ℤ} (hA : A.IsSymm) (hB : B.IsSymm) :
    latticeSignature (latticeBlockSum A B) = latticeSignature A + latticeSignature B := by
  classical
  have hAB : (latticeBlockSum A B).IsSymm := latticeBlockSum_isSymm hA hB
  rw [latticeSignature_eq_charpoly_roots hAB, latticeSignature_eq_charpoly_roots hA,
    latticeSignature_eq_charpoly_roots hB]
  have hreal : latticeReal (latticeBlockSum A B) =
      (Matrix.fromBlocks (latticeReal A) 0 0 (latticeReal B)).reindex
        finSumFinEquiv finSumFinEquiv := by
    ext i j; simp only [latticeReal, latticeBlockSum, map_apply, reindex_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp
  have hcp : (latticeReal (latticeBlockSum A B)).charpoly =
      (latticeReal A).charpoly * (latticeReal B).charpoly := by
    rw [hreal, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hne : (latticeReal A).charpoly * (latticeReal B).charpoly ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [hcp, Polynomial.roots_mul hne, Multiset.filter_add, Multiset.filter_add,
    Multiset.card_add, Multiset.card_add]
  push_cast; ring

/-- A vector `w : Fin n → ℤ` is **characteristic** (a Wu vector) for `Q` if
`xᵀ Q x ≡ xᵀ Q w (mod 2)` for every `x ∈ ℤⁿ`. -/
def IsCharacteristic {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) : Prop :=
  ∀ x : Fin n → ℤ, (x ⬝ᵥ (Q *ᵥ x)) % 2 = (x ⬝ᵥ (Q *ᵥ w)) % 2

lemma quad_mod_two_eq_diag {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm)
    (x : Fin n → ℤ) : (x ⬝ᵥ (Q *ᵥ x)) % 2 = (x ⬝ᵥ Matrix.diag Q) % 2 := by
  have hdiff : (2 : ℤ) ∣ (x ⬝ᵥ (Q *ᵥ x) - x ⬝ᵥ Matrix.diag Q) := by
    have hsplit : x ⬝ᵥ (Q *ᵥ x) - x ⬝ᵥ Matrix.diag Q =
        (∑ i : Fin n, Q i i * (x i * (x i - 1))) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * Q i j * x j := by
      have h1 : x ⬝ᵥ (Q *ᵥ x) =
          (∑ i : Fin n, x i * (Q i i * x i)) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * (Q i j * x j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ =>
          (Finset.add_sum_erase Finset.univ (fun j => x i * (Q i j * x j)) (Finset.mem_univ i)).symm
      rw [h1]; simp only [dotProduct, Matrix.diag, mul_assoc]
      have hdiag : (∑ i : Fin n, x i * (Q i i * x i)) - ∑ i : Fin n, x i * Q i i =
          ∑ i : Fin n, Q i i * (x i * (x i - 1)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith [hdiag]
    rw [hsplit]; refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
      rcases Int.even_or_odd (x i) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (x i - 1), by rw [hk]; ring⟩
      · exact ⟨x i * k, by rw [hk]; ring⟩
    · have hoff : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * Q i j * x j =
          2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), x i * Q i j * x j := by
        have hpart : ∀ i : Fin n,
            ∑ j ∈ Finset.univ.erase i, x i * Q i j * x j =
            (∑ j ∈ Finset.univ.filter (fun j => i < j), x i * Q i j * x j) +
            (∑ j ∈ Finset.univ.filter (fun j => j < i), x i * Q i j * x j) := fun i => by
          rw [← Finset.sum_union]
          · congr 1; ext j
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
              Finset.mem_filter, true_and]
            exact ⟨fun hji => (lt_or_gt_of_ne hji).symm,
              fun h => h.elim ne_of_gt ne_of_lt⟩
          · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
        simp_rw [hpart, Finset.sum_add_distrib]
        have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), x i * Q i j * x j =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), x i * Q i j * x j := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i < j <;> simp [hij, hSymm.apply j i, mul_comm, mul_left_comm]
        rw [hswap, two_mul]
      rw [hoff]; exact dvd_mul_right 2 _
  omega

/-- Every unimodular symmetric integer matrix admits a characteristic vector. -/
theorem exists_characteristic {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    ∃ w : Fin n → ℤ, IsCharacteristic Q w := by
  refine ⟨Q.det • (Q.adjugate *ᵥ Matrix.diag Q), fun x => ?_⟩
  rw [quad_mod_two_eq_diag hSymm]
  have hQw : Q *ᵥ (Q.det • (Q.adjugate *ᵥ Matrix.diag Q)) = Matrix.diag Q := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, det_sq_eq_one_of_isUnit hUnim, one_smul]
  rw [hQw]

/-- Any two characteristic vectors of a unimodular symmetric lattice differ by an even vector. -/
theorem characteristic_unique_mod_two {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hUnim : IsUnit Q.det) {w₁ w₂ : Fin n → ℤ}
    (h₁ : IsCharacteristic Q w₁) (h₂ : IsCharacteristic Q w₂) :
    ∃ u : Fin n → ℤ, w₂ = w₁ + 2 • u := by
  have heven : ∀ i : Fin n, (2 : ℤ) ∣ (Q *ᵥ (w₂ - w₁)) i := by
    intro i
    have hi := (h₁ (Pi.single i 1)).symm.trans (h₂ (Pi.single i 1))
    have hdot : Pi.single i (1 : ℤ) ⬝ᵥ (Q *ᵥ (w₂ - w₁)) = (Q *ᵥ (w₂ - w₁)) i := by
      simp [dotProduct, Pi.single_apply]
    have hsub : (Q *ᵥ (w₂ - w₁)) i =
        (Pi.single i 1 ⬝ᵥ (Q *ᵥ w₂)) - (Pi.single i 1 ⬝ᵥ (Q *ᵥ w₁)) := by
      rw [← hdot, Matrix.mulVec_sub, dotProduct_sub]
    omega
  choose v hv using heven
  refine ⟨Q.det • (Q.adjugate *ᵥ v), ?_⟩
  have hQv : Q *ᵥ (w₂ - w₁) = 2 • v := by ext i; simpa [Pi.smul_apply, smul_eq_mul] using hv i
  have hdiff : w₂ - w₁ = 2 • (Q.det • (Q.adjugate *ᵥ v)) := by
    calc w₂ - w₁ = (Q.det * Q.det) • (w₂ - w₁) := by rw [det_sq_eq_one_of_isUnit hUnim, one_smul]
      _ = Q.det • (Q.adjugate *ᵥ (Q *ᵥ (w₂ - w₁))) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      _ = Q.det • (Q.adjugate *ᵥ (2 • v)) := by rw [hQv]
      _ = 2 • (Q.det • (Q.adjugate *ᵥ v)) := by rw [Matrix.mulVec_smul, smul_comm]
  ext i
  have := congrFun hdiff i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

/-- Elementary mod-8 invariance of `wᵀ Q w` across all characteristic vectors `w` of `Q`. -/
theorem characteristic_self_pairing_mod_eight {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) {w₁ w₂ : Fin n → ℤ}
    (h₁ : IsCharacteristic Q w₁) (h₂ : IsCharacteristic Q w₂) :
    (8 : ℤ) ∣ (w₂ ⬝ᵥ (Q *ᵥ w₂) - w₁ ⬝ᵥ (Q *ᵥ w₁)) := by
  obtain ⟨u, rfl⟩ := characteristic_unique_mod_two hUnim h₁ h₂
  have hsym_dot : w₁ ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ w₁) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
  have hexpand : (w₁ + 2 • u) ⬝ᵥ (Q *ᵥ (w₁ + 2 • u)) - w₁ ⬝ᵥ (Q *ᵥ w₁) =
      4 * (u ⬝ᵥ (Q *ᵥ u) + u ⬝ᵥ (Q *ᵥ w₁)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, hsym_dot]
    ring
  rw [hexpand]
  have hu := h₁ u
  have heven : (2 : ℤ) ∣ (u ⬝ᵥ (Q *ᵥ u) + u ⬝ᵥ (Q *ᵥ w₁)) := by omega
  rcases heven with ⟨k, hk⟩
  exact ⟨k, by linarith⟩

/-- Orthogonal change-of-variables formula in the eigenbasis of a real Hermitian matrix. -/
lemma integral_orth_comp {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (F : (Fin n → ℝ) → ℂ) :
    (∫ x : Fin n → ℝ, F x) =
      ∫ y : Fin n → ℝ, F ((hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    hM.eigenvectorBasis.repr.symm
  have hL_apply : ∀ (y : Fin n → ℝ), (WithLp.ofLp (L (WithLp.toLp 2 y))) = U *ᵥ y := by
    intro y; ext i
    have hrepr : L (WithLp.toLp 2 y) = ∑ j : Fin n, y j • hM.eigenvectorBasis j := by
      simpa [L] using (hM.eigenvectorBasis.sum_repr_symm (WithLp.toLp 2 y)).symm
    rw [hrepr]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h1 := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding (fun v : EuclideanSpace ℝ (Fin n) => F (WithLp.ofLp v))
  have h2 := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun v : EuclideanSpace ℝ (Fin n) => F (WithLp.ofLp v))
  have h3 := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun v : EuclideanSpace ℝ (Fin n) => F (WithLp.ofLp (L v)))
  calc (∫ x : Fin n → ℝ, F x)
      = ∫ v : EuclideanSpace ℝ (Fin n), F (WithLp.ofLp v) := h1
    _ = ∫ v : EuclideanSpace ℝ (Fin n), F (WithLp.ofLp (L v)) := h2.symm
    _ = ∫ y : Fin n → ℝ, F (WithLp.ofLp (L (WithLp.toLp 2 y))) := h3.symm
    _ = ∫ y : Fin n → ℝ, F (U *ᵥ y) := by simp_rw [hL_apply]

lemma cpow_neg_I_mul_real (lam : ℝ) (hlam : lam ≠ 0) :
    (-I * (lam : ℂ)) ^ (-(1 / 2 : ℂ)) =
      ((|lam| : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (π * I / 4 * (if 0 < lam then (1 : ℂ) else -1)) := by
  have hz_ne : -I * (lam : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hlam)
  have hnorm : ‖-I * (lam : ℂ)‖ = |lam| := by simp
  have hre : (-I * (lam : ℂ)).re = 0 := by simp
  have him : (-I * (lam : ℂ)).im = -lam := by simp
  have habs_pos : (0 : ℝ) < |lam| := abs_pos.mpr hlam
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs_pos.ne')]
  rw [← Complex.exp_add]; congr 1
  rw [Complex.log, hnorm, ← Complex.ofReal_log habs_pos.le]
  by_cases hpos : 0 < lam
  · have harg : (-I * (lam : ℂ)).arg = -(π / 2) :=
      Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, by linarith⟩
    rw [harg, if_pos hpos]; push_cast; ring
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
    have harg : (-I * (lam : ℂ)).arg = π / 2 :=
      Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, by linarith⟩
    rw [harg, if_neg hpos]; push_cast; ring

/-- Spectral prefactor limit `∏ j, (t - i λ_j)^(-1/2) → exp (π i σ(Q) / 4)` as `t → 0⁺`. -/
lemma tendsto_eigenvalue_prefactor {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    Tendsto
      (fun t : ℝ =>
        ∏ j : Fin n, ((t : ℂ) - I * ((isHermitian_latticeReal hSymm).eigenvalues j : ℂ)) ^ (-(1 / 2 : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (π * I / 4 * (latticeSignature Q : ℂ)))) := by
  let lam := (isHermitian_latticeReal hSymm).eigenvalues
  have hne : ∀ j : Fin n, lam j ≠ 0 := eigenvalues_ne_zero_of_isUnit_det hSymm hUnim
  have hterm : ∀ j : Fin n,
      Tendsto (fun t : ℝ => ((t : ℂ) - I * (lam j : ℂ)) ^ (-(1 / 2 : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((-I * (lam j : ℂ)) ^ (-(1 / 2 : ℂ)))) := by
    intro j
    have hlin : Tendsto (fun t : ℝ => (t : ℂ) - I * (lam j : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-I * (lam j : ℂ))) := by
      have h0 : ((0 : ℝ) : ℂ) - I * (lam j : ℂ) = -I * (lam j : ℂ) := by simp
      rw [← h0]
      exact ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    have hslit : (-I * (lam j : ℂ)) ∈ Complex.slitPlane :=
      Or.inr (by simpa using neg_ne_zero.mpr (hne j))
    exact hlin.cpow tendsto_const_nhds hslit
  have hprod_lim := tendsto_finsetProd Finset.univ (fun j _ => hterm j)
  suffices hval : (∏ j : Fin n, (-I * (lam j : ℂ)) ^ (-(1 / 2 : ℂ))) =
      Complex.exp (π * I / 4 * (latticeSignature Q : ℂ)) by
    rwa [hval] at hprod_lim
  simp_rw [fun j => cpow_neg_I_mul_real (lam j) (hne j), Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hmag : (∏ j : Fin n, ((|lam j| : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) = 1 := by
    have h1 : ∀ j : Fin n, ((|lam j| : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) =
        (((|lam j| ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) := fun j => by
      simpa using (Complex.ofReal_cpow (abs_nonneg (lam j)) (-(1 / 2 : ℝ))).symm
    simp_rw [h1]
    rw [← Complex.ofReal_prod, Real.finsetProd_rpow Finset.univ (fun j => |lam j|) (fun j _ => abs_nonneg (lam j)),
      prod_abs_eigenvalues_eq_one hSymm hUnim, Real.one_rpow, Complex.ofReal_one]
  have hphase : (∑ j : Fin n, π * I / 4 * (if 0 < lam j then (1 : ℂ) else -1)) =
      π * I / 4 * (latticeSignature Q : ℂ) := by
    classical
    rw [← Finset.mul_sum]; congr 1
    rw [latticeSignature_eq hSymm]
    have hsum_int : (∑ j : Fin n, (if 0 < lam j then (1 : ℤ) else -1)) =
        ((Finset.univ.filter fun i => 0 < lam i).card : ℤ) -
          ((Finset.univ.filter fun i => lam i < 0).card : ℤ) := by
      have hsplit : ∀ j : Fin n, (if 0 < lam j then (1 : ℤ) else -1) =
          (if 0 < lam j then 1 else 0) - (if lam j < 0 then 1 else 0) := fun j => by
        by_cases hp : 0 < lam j
        · simp [hp, not_lt.mpr hp.le]
        · have hn : lam j < 0 := lt_of_le_of_ne (not_lt.mp hp) (hne j)
          simp [hp, hn]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
    have hcast : (∑ j : Fin n, (if 0 < lam j then (1 : ℂ) else -1)) =
        ((∑ j : Fin n, (if 0 < lam j then (1 : ℤ) else -1) : ℤ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hcast, hsum_int]
  rw [hmag, one_mul, hphase]

/-- Exact spectral evaluation of the Fourier transform of the lattice Gaussian
`exp (-π t ‖x‖² + π i xᵀ Q x - π i xᵀ Q w)` in the real eigenbasis of `Q`. -/
lemma fourier_lattice_gaussian_eq {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℤ}
    (hSymm : Q.IsSymm) (w : Fin N → ℤ) {t : ℝ} (ht : 0 < t) (m : Fin N → ℝ) :
    (∫ x : Fin N → ℝ,
        Complex.exp (-2 * π * I * ∑ i : Fin N, (m i : ℂ) * (x i : ℂ)) *
          gaussFn ((t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - I • (Q.map (Int.cast : ℤ → ℂ)))
            (fun i => -(I / 2) * ((Q *ᵥ w) i : ℂ)) x) =
      (∏ j : Fin N, ((t : ℂ) - I * ((isHermitian_latticeReal hSymm).eigenvalues j : ℂ)) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (∑ j : Fin N,
          -π / (4 * ((t : ℂ) - I * ((isHermitian_latticeReal hSymm).eigenvalues j : ℂ))) *
            ((((isHermitian_latticeReal hSymm).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ
              (latticeReal Q *ᵥ (fun i => (w i : ℝ)) + (2 : ℝ) • m)) j : ℝ) ^ 2) := by
  let hH := isHermitian_latticeReal hSymm
  let lam : Fin N → ℝ := hH.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  let A : Matrix (Fin N) (Fin N) ℂ := (t : ℂ) • 1 - I • (Q.map (Int.cast : ℤ → ℂ))
  let b_w : Fin N → ℂ := fun i => -(I / 2) * ((Q *ᵥ w) i : ℂ)
  let u : Fin N → ℝ := Uᵀ *ᵥ (latticeReal Q *ᵥ (fun i => (w i : ℝ)) + (2 : ℝ) • m)
  have hUUT : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : latticeReal Q = U * diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  rw [integral_orth_comp hH]
  have h_integrand : ∀ y : Fin N → ℝ,
      Complex.exp (-2 * π * I * ∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) * gaussFn A b_w (U *ᵥ y) =
        Complex.exp (-∑ j : Fin N, (π * ((t : ℂ) - I * (lam j : ℂ))) * (y j : ℂ) ^ 2 +
          ∑ j : Fin N, (-π * I * (u j : ℂ)) * (y j : ℂ)) := by
    intro y
    rw [gaussFn, ← Complex.exp_add]; congr 1
    have hUy_norm : (∑ i : Fin N, ((U *ᵥ y) i : ℂ) ^ 2) = ∑ j : Fin N, (y j : ℂ) ^ 2 := by
      have hr : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
      have hr' : ∑ i : Fin N, (U *ᵥ y) i ^ 2 = ∑ j : Fin N, y j ^ 2 := by simpa [dotProduct, sq] using hr
      exact_mod_cast hr'
    have hUy_Q : (∑ i : Fin N, ∑ j : Fin N, (Q i j : ℂ) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
        ∑ j : Fin N, (lam j : ℂ) * (y j : ℂ) ^ 2 := by
      have hr : (U *ᵥ y) ⬝ᵥ (latticeReal Q *ᵥ (U *ᵥ y)) = ∑ j : Fin N, lam j * (y j) ^ 2 := by
        calc (U *ᵥ y) ⬝ᵥ (latticeReal Q *ᵥ (U *ᵥ y))
            = (U *ᵥ y) ⬝ᵥ (U *ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ (U *ᵥ y)))) := by
              rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (Uᵀ *ᵥ (U *ᵥ y)) ⬝ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ (U *ᵥ y))) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = y ⬝ᵥ (diagonal lam *ᵥ y) := by rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
          _ = ∑ j : Fin N, lam j * (y j) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              exact Finset.sum_congr rfl fun j _ => by ring
      have hcast_lhs : (∑ i : Fin N, ∑ j : Fin N, (Q i j : ℂ) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
          (((U *ᵥ y) ⬝ᵥ (latticeReal Q *ᵥ (U *ᵥ y)) : ℝ) : ℂ) := by
        let v : Fin N → ℝ := U *ᵥ y
        change (∑ i : Fin N, ∑ j : Fin N, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ)) =
          ((v ⬝ᵥ (latticeReal Q *ᵥ v) : ℝ) : ℂ)
        simp only [dotProduct, Matrix.mulVec, latticeReal, map_apply,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hcast_lhs, hr]; push_cast; rfl
    have hquad_y : quadC A (U *ᵥ y) = ∑ j : Fin N, ((t : ℂ) - I * (lam j : ℂ)) * (y j : ℂ) ^ 2 := by
      simp only [quadC, A, Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin N, ∑ j : Fin N, (t : ℂ) * (if i = j then 1 else 0) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
          (t : ℂ) * ∑ j : Fin N, (y j : ℂ) ^ 2 := by
        rw [← hUy_norm, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [sq, mul_assoc]
      have h2 : (∑ i : Fin N, ∑ j : Fin N, I * (Q i j : ℂ) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
          I * ∑ j : Fin N, (lam j : ℂ) * (y j : ℂ) ^ 2 := by
        rw [← hUy_Q, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, Finset.mul_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have hlin_y : -2 * π * I * (∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) + 2 * π * linC b_w (U *ᵥ y) =
        ∑ j : Fin N, (-π * I * (u j : ℂ)) * (y j : ℂ) := by
      have hr : (latticeReal Q *ᵥ (fun i => (w i : ℝ)) + (2 : ℝ) • m) ⬝ᵥ (U *ᵥ y) = u ⬝ᵥ y := by
        dsimp only [u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hQw_cast : ∀ i : Fin N, ((Q *ᵥ w) i : ℝ) = (latticeReal Q *ᵥ (fun j => (w j : ℝ))) i := fun i => by
        simp [latticeReal, Matrix.mulVec, dotProduct]
      have hsum_c : (∑ i : Fin N, ((((Q *ᵥ w) i : ℝ) + 2 * m i : ℝ) : ℂ) * ((U *ᵥ y) i : ℂ)) =
          ∑ j : Fin N, (u j : ℂ) * (y j : ℂ) := by
        have hL : (∑ i : Fin N, ((((Q *ᵥ w) i : ℝ) + 2 * m i : ℝ) : ℂ) * ((U *ᵥ y) i : ℂ)) =
            ((((latticeReal Q *ᵥ (fun j => (w j : ℝ)) + (2 : ℝ) • m) ⬝ᵥ (U *ᵥ y) : ℝ) : ℂ)) := by
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hQw_cast,
            Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
        rw [hL, hr]; simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      calc -2 * π * I * (∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) + 2 * π * linC b_w (U *ᵥ y)
          = -π * I * ∑ i : Fin N, ((((Q *ᵥ w) i : ℝ) + 2 * m i : ℝ) : ℂ) * ((U *ᵥ y) i : ℂ) := by
            simp only [linC, b_w, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.ofReal_add,
              Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = -π * I * ∑ j : Fin N, (u j : ℂ) * (y j : ℂ) := by rw [hsum_c]
        _ = ∑ j : Fin N, (-π * I * (u j : ℂ)) * (y j : ℂ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    calc -2 * π * I * (∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) +
          (-π * quadC A (U *ᵥ y) + 2 * π * linC b_w (U *ᵥ y))
        = -π * quadC A (U *ᵥ y) +
          (-2 * π * I * (∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) + 2 * π * linC b_w (U *ᵥ y)) := by ring
      _ = -∑ j : Fin N, (π * ((t : ℂ) - I * (lam j : ℂ))) * (y j : ℂ) ^ 2 +
          ∑ j : Fin N, (-π * I * (u j : ℂ)) * (y j : ℂ) := by
          rw [hquad_y, hlin_y, Finset.mul_sum]; congr 1; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  change (∫ y : Fin N → ℝ, Complex.exp (-2 * π * I * ∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) *
    gaussFn A b_w (U *ᵥ y)) = _
  simp_rw [h_integrand]
  have hb_pos : ∀ j : Fin N, 0 < (π * ((t : ℂ) - I * (lam j : ℂ))).re := fun j => by
    rw [Complex.re_ofReal_mul]
    have hre : ((t : ℂ) - I * (lam j : ℂ)).re = t := by simp
    rw [hre]; exact mul_pos pi_pos ht
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb_pos, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hdiv : (π : ℂ) / (π * ((t : ℂ) - I * (lam j : ℂ))) = ((t : ℂ) - I * (lam j : ℂ))⁻¹ := by
      rw [div_mul_eq_div_div, div_self (Complex.ofReal_ne_zero.mpr pi_ne_zero), one_div]
    have harg : ((t : ℂ) - I * (lam j : ℂ)).arg ≠ π := by
      intro h; have := Complex.arg_eq_pi_iff.mp h
      have hre : ((t : ℂ) - I * (lam j : ℂ)).re = t := by simp
      linarith [this.1]
    rw [hdiv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hne_z : (t : ℂ) - I * (lam j : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    dsimp only [u, U, lam, hH]
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, hne_z]
    ring_nf; simp only [Complex.I_sq]; ring

end

end EverythingIsALie.Topology.VanDerBlij
