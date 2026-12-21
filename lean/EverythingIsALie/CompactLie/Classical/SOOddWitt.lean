/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Algebras.SOOddComplexRootSystem
import EverythingIsALie.CompactLie.Classical.SUNExteriorGivens

/-!
# Unitary Witt-Basis Embedding for All-Rank `CompactSO (2 * k + 1)` and `SOOddC k`

Constructs uniformly for every `k : ℕ`:
1. The weight-ordered index bijection `soOddIdxEquiv k : SOOddIdx k ≃ Fin (2 * k + 1)`, the rescaled
   matrix realization `soOddStdMat k`, and the Lie algebra embedding `soOddToSL k : SOOddC k →ₗ⁅ℂ⁆ SL (2 * k + 1)`
   inducing the `SOOddC k`-module structure on `TensorSpace (2 * k + 1) ks`.
2. The unitary Witt change-of-basis matrix `soOddWittMat k` (`Wᴴ W = 1`, `Wᵀ W = soOddJ1 k`),
   the group homomorphisms `soOddToSU k : CompactSO (2 * k + 1) →* CompactSU (2 * k + 1)` and
   `soOddToUnitary k : CompactSO (2 * k + 1) →* Matrix.unitaryGroup (Fin (2 * k + 1)) ℂ`, and
   exact diagonalization of `soOddTorus k θ` (`soOddToSU_torus`).
3. The Lie-algebra pullback `soOddOfSkew k` sending complex skew-symmetric matrices `Aᵀ = -A` into
   `SOOddC k` with exact left inverse `soOddOfSkew_stdMat`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule EverythingIsALie.Lie.SUNRepBridge

noncomputable section

private abbrev MatOddC (k : ℕ) := Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ
private abbrev MatOddR (k : ℕ) := Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ

/-! ### 1. Index Ordering, `soOddStdMat`, `soOddToSL`, and `SOOddC k` Action on Exterior Tensors -/

/-- Index bijection `Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1)` ordering weights `+ε_0, …, +ε_{k-1}, 0, -ε_{k-1}, …, -ε_0`. -/
def soOddIdxEquiv (k : ℕ) : SOOddIdx k ≃ Fin (2 * k + 1) where
  toFun | Sum.inl _ => ⟨k, by omega⟩ | Sum.inr (Sum.inl j) => ⟨j.1, by omega⟩ | Sum.inr (Sum.inr j) => ⟨2 * k - j.1, by omega⟩
  invFun m := if h1 : m.1 < k then Sum.inr (Sum.inl ⟨m.1, h1⟩) else if h2 : m.1 = k then Sum.inl () else Sum.inr (Sum.inr ⟨2 * k - m.1, by have := m.isLt; omega⟩)
  left_inv | Sum.inl ⟨⟩ => by simp
           | Sum.inr (Sum.inl j) => by simp [j.isLt]
           | Sum.inr (Sum.inr j) => by have := j.isLt; simp only [show ¬(2 * k - j.1 < k) by omega, show ¬(2 * k - j.1 = k) by omega, ↓reduceDIte]; congr 2; ext; dsimp; omega
  right_inv m := by by_cases h1 : m.1 < k; · simp [h1]
                    · by_cases h2 : m.1 = k; · simp [h2]; ext; exact h2.symm
                      · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega

def soOddScaleDiag (k : ℕ) : SOOddIdx k → ℂ | Sum.inl _ => (Real.sqrt 2 : ℂ) | Sum.inr _ => 1
def soOddScaleInvDiag (k : ℕ) : SOOddIdx k → ℂ | Sum.inl _ => ((Real.sqrt 2 : ℂ))⁻¹ | Sum.inr _ => 1

private lemma soOddSqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
lemma soOddSqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
private lemma soOddScale_mul_inv (k : ℕ) : Matrix.diagonal (soOddScaleDiag k) * Matrix.diagonal (soOddScaleInvDiag k) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext x; rcases x with _ | _ <;> simp [soOddScaleDiag, soOddScaleInvDiag]
private lemma soOddScale_inv_mul (k : ℕ) : Matrix.diagonal (soOddScaleInvDiag k) * Matrix.diagonal (soOddScaleDiag k) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext x; rcases x with _ | _ <;> simp [soOddScaleDiag, soOddScaleInvDiag]

private abbrev soOddReindex (k : ℕ) := Matrix.reindexAlgEquiv ℂ ℂ (soOddIdxEquiv k)

/-- Reindexed, `D`-rescaled matrix `D X D⁻¹` in `Mat_{2k+1}(ℂ)` for `X ∈ SOOddC k`. -/
def soOddStdMat (k : ℕ) (X : SOOddC k) : MatOddC k :=
  soOddReindex k (Matrix.diagonal (soOddScaleDiag k) * X.val * Matrix.diagonal (soOddScaleInvDiag k))

lemma soOddStdMat_add (k : ℕ) (X Y : SOOddC k) : soOddStdMat k (X + Y) = soOddStdMat k X + soOddStdMat k Y := by
  unfold soOddStdMat; change soOddReindex k (Matrix.diagonal _ * (X.val + Y.val) * Matrix.diagonal _) = _
  rw [Matrix.mul_add, Matrix.add_mul, map_add]
lemma soOddStdMat_smul (k : ℕ) (c : ℂ) (X : SOOddC k) : soOddStdMat k (c • X) = c • soOddStdMat k X := by
  unfold soOddStdMat; change soOddReindex k (Matrix.diagonal _ * (c • X.val) * Matrix.diagonal _) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]
lemma soOddStdMat_bracket (k : ℕ) (X Y : SOOddC k) :
    soOddStdMat k ⁅X, Y⁆ = soOddStdMat k X * soOddStdMat k Y - soOddStdMat k Y * soOddStdMat k X := by
  let f (A : Matrix (SOOddIdx k) (SOOddIdx k) ℂ) := Matrix.diagonal (soOddScaleDiag k) * A * Matrix.diagonal (soOddScaleInvDiag k)
  have hm (A B : Matrix (SOOddIdx k) (SOOddIdx k) ℂ) : f (A * B) = f A * f B := by
    simp only [f, Matrix.mul_assoc]; congr 2; rw [← Matrix.mul_assoc (Matrix.diagonal (soOddScaleInvDiag k)), soOddScale_inv_mul, Matrix.one_mul]
  change soOddReindex k (f (X.val * Y.val - Y.val * X.val)) = soOddReindex k (f X.val) * soOddReindex k (f Y.val) - soOddReindex k (f Y.val) * soOddReindex k (f X.val)
  have hsub : f (X.val * Y.val - Y.val * X.val) = f X.val * f Y.val - f Y.val * f X.val := by
    simp only [f, Matrix.mul_sub, Matrix.sub_mul]; exact congrArg₂ (· - ·) (hm X.val Y.val) (hm Y.val X.val)
  rw [hsub, map_sub, map_mul (soOddReindex k) (f X.val) (f Y.val), map_mul (soOddReindex k) (f Y.val) (f X.val)]

lemma soOddStdMat_conjTranspose (k : ℕ) (X : SOOddC k) : (soOddStdMat k X)ᴴ = soOddStdMat k (soOddConjTranspose X) := by
  change ((Matrix.diagonal (soOddScaleDiag k) * X.val * Matrix.diagonal (soOddScaleInvDiag k)).reindex (soOddIdxEquiv k) (soOddIdxEquiv k))ᴴ =
    (Matrix.diagonal (soOddScaleDiag k) * (soOddConjTranspose X).val * Matrix.diagonal (soOddScaleInvDiag k)).reindex (soOddIdxEquiv k) (soOddIdxEquiv k)
  rw [Matrix.conjTranspose_reindex]; congr 1
  ext p q; simp only [Matrix.conjTranspose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, soOddConjTranspose, Matrix.of_apply, star_mul',
    show ∀ x : SOOddIdx k, star (soOddScaleDiag k x) = soOddScaleDiag k x from fun x => by rcases x with _ | _ <;> simp [soOddScaleDiag],
    show ∀ x : SOOddIdx k, star (soOddScaleInvDiag k x) = soOddScaleInvDiag k x from fun x => by rcases x with _ | _ <;> simp [soOddScaleInvDiag]]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := soOddSqrt2_ne
  rcases p with _ | _ <;> rcases q with _ | _ <;> simp [soOddScaleDiag, soOddScaleInvDiag, soOddMetricWt]
  · field_simp [hsq]; linear_combination -((starRingEnd ℂ) (X.val _ _)) * soOddSqrt2_sq
  · field_simp [hsq]; linear_combination ((starRingEnd ℂ) (X.val _ _)) * soOddSqrt2_sq

private lemma soOddStdMat_trace (k : ℕ) (X : SOOddC k) : Matrix.trace (soOddStdMat k X) = 0 := by
  have htr : Matrix.trace (soOddStdMat k X) = Matrix.trace (Matrix.diagonal (soOddScaleDiag k) * X.val * Matrix.diagonal (soOddScaleInvDiag k)) := by
    simp only [soOddStdMat, soOddReindex, Matrix.coe_reindexAlgEquiv, Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (soOddIdxEquiv k).symm (fun p => (Matrix.diagonal (soOddScaleDiag k) * X.val * Matrix.diagonal (soOddScaleInvDiag k)) p p)
  rw [htr, Matrix.trace_mul_cycle, soOddScale_inv_mul, Matrix.one_mul]
  obtain ⟨hU, _, _, hDD, _, _⟩ := soOdd_entry_relations X
  rw [Matrix.trace, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [Matrix.diag_apply, PUnit.default_eq_unit, hU, hDD, zero_add, Finset.sum_neg_distrib, add_neg_cancel]

/-- Lie algebra embedding `SOOddC k →ₗ⁅ℂ⁆ SL (2 * k + 1)` via `soOddStdMat k`. -/
def soOddToSL (k : ℕ) : SOOddC k →ₗ⁅ℂ⁆ SL (2 * k + 1) where
  toFun X := ⟨soOddStdMat k X, LinearMap.mem_ker.mpr (soOddStdMat_trace k X)⟩
  map_add' X Y := Subtype.ext (soOddStdMat_add k X Y)
  map_smul' c X := Subtype.ext (soOddStdMat_smul k c X)
  map_lie' {X Y} := Subtype.ext (soOddStdMat_bracket k X Y)

instance instLieRingModuleSOOddTensor (k : ℕ) (ks : List ℕ) : LieRingModule (SOOddC k) (TensorSpace (2 * k + 1) ks) where
  bracket X v := ⁅soOddToSL k X, v⁆
  add_lie X Y v := by rw [map_add, add_lie]
  lie_add X u v := lie_add _ u v
  leibniz_lie X Y v := by rw [LieHom.map_lie, leibniz_lie]

instance instLieModuleSOOddTensor (k : ℕ) (ks : List ℕ) : LieModule ℂ (SOOddC k) (TensorSpace (2 * k + 1) ks) where
  smul_lie c X v := by change ⁅soOddToSL k (c • X), v⁆ = _; rw [map_smul, smul_lie]; rfl
  lie_smul c X v := lie_smul c (soOddToSL k X) v

/-! ### 2. Unitary Witt Basis `soOddWittMat`, Group Embeddings, and Torus Diagonalization -/

/-- Anti-diagonal symmetric form `J₁` (`a + b = 2k`) in `Mat_{2k+1}(ℂ)`. -/
def soOddJ1 (k : ℕ) : MatOddC k := Matrix.of fun a b => if a.1 + b.1 = 2 * k then 1 else 0

/-- Unitary Witt change-of-basis matrix `W ∈ U(2k + 1)` diagonalizing `soOddTorus k θ`. -/
def soOddWittMat (k : ℕ) : MatOddC k :=
  let s : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  Matrix.of fun r c =>
    if c.1 < k then if r.1 = 2 * c.1 then s else if r.1 = 2 * c.1 + 1 then -Complex.I * s else 0
    else if c.1 = k then if r.1 = 2 * k then 1 else 0
    else if r.1 = 2 * (2 * k - c.1) then s else if r.1 = 2 * (2 * k - c.1) + 1 then Complex.I * s else 0

private lemma soOdd_invSqrt2_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by rw [← mul_inv, soOddSqrt2_sq]

private lemma soOdd_sum_pair (k j : ℕ) (hj : j < k) (f : Fin (2 * k + 1) → ℂ)
    (hf : ∀ r : Fin (2 * k + 1), r.1 ≠ 2 * j → r.1 ≠ 2 * j + 1 → f r = 0) :
    ∑ r : Fin (2 * k + 1), f r = f ⟨2 * j, by omega⟩ + f ⟨2 * j + 1, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩} : Finset (Fin (2 * k + 1))))
    (fun r _ hr => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hr; exact hf r hr.1 hr.2),
    Finset.sum_pair (by simp [Fin.ext_iff])]

private lemma soOddWitt_col_dot (k : ℕ) (φ : ℂ → ℂ) (ε : ℂ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hs : φ ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹)
    (hI : φ (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹) = ε * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹))
    (hnI : φ (-Complex.I * ((Real.sqrt 2 : ℂ))⁻¹) = -ε * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹))
    (a b : Fin (2 * k + 1)) :
    ∑ r : Fin (2 * k + 1), φ (soOddWittMat k r a) * soOddWittMat k r b =
      if a = b then if a.1 = k then 1 else (1 - ε) / 2
      else if a.1 + b.1 = 2 * k then (1 + ε) / 2 else 0 := by
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 2⁻¹ := by rw [sq, soOdd_invSqrt2_sq]
  have halg1 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ + (-ε * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹)) * (-Complex.I * ((Real.sqrt 2 : ℂ))⁻¹) = (1 - ε) / 2 := by
    calc _ = ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * (1 + ε * Complex.I ^ 2) := by ring
      _ = (1 - ε) / 2 := by rw [h2, Complex.I_sq]; ring
  have halg2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ + (-ε * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹)) * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹) = (1 + ε) / 2 := by
    calc _ = ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * (1 - ε * Complex.I ^ 2) := by ring
      _ = (1 + ε) / 2 := by rw [h2, Complex.I_sq]; ring
  have halg3 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ + (ε * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹)) * (-Complex.I * ((Real.sqrt 2 : ℂ))⁻¹) = (1 + ε) / 2 := by
    calc _ = ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * (1 - ε * Complex.I ^ 2) := by ring
      _ = (1 + ε) / 2 := by rw [h2, Complex.I_sq]; ring
  have halg4 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ + (ε * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹)) * (Complex.I * ((Real.sqrt 2 : ℂ))⁻¹) = (1 - ε) / 2 := by
    calc _ = ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * (1 + ε * Complex.I ^ 2) := by ring
      _ = (1 - ε) / 2 := by rw [h2, Complex.I_sq]; ring
  by_cases ha : a.1 < k
  · rw [soOdd_sum_pair k a.1 ha _ fun r h1' h2' => by simp [soOddWittMat, ha, h1', h2', h0]]
    simp only [soOddWittMat, Matrix.of_apply, ha, ↓reduceIte, Nat.add_eq_left, one_ne_zero, hs, hnI]
    by_cases hb : b.1 < k
    · by_cases hab : a = b
      · subst hab; simp only [hb, show a.1 ≠ k by omega, ↓reduceIte, Nat.add_eq_left, one_ne_zero]; exact halg1
      · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        simp only [hb, hab, show a.1 + b.1 ≠ 2 * k by omega, ↓reduceIte, show 2 * a.1 ≠ 2 * b.1 by omega, show 2 * a.1 ≠ 2 * b.1 + 1 by omega,
          show 2 * a.1 + 1 ≠ 2 * b.1 by omega, show 2 * a.1 + 1 ≠ 2 * b.1 + 1 by omega, mul_zero, add_zero]
    · by_cases hbk : b.1 = k
      · simp only [hbk, show a ≠ b from fun h => by subst h; omega, lt_irrefl, show a.1 + k ≠ 2 * k by omega, ↓reduceIte,
          show 2 * a.1 ≠ 2 * k by omega, show 2 * a.1 + 1 ≠ 2 * k by omega, mul_zero, add_zero]
      · have hab : a ≠ b := fun h => by subst h; omega
        by_cases hsum : a.1 + b.1 = 2 * k
        · simp only [hb, hbk, hab, hsum, ↓reduceIte, show 2 * (2 * k - b.1) = 2 * a.1 by omega, show 2 * a.1 + 1 ≠ 2 * a.1 by omega]; exact halg2
        · simp only [hb, hbk, hab, hsum, ↓reduceIte, show 2 * a.1 ≠ 2 * (2 * k - b.1) by omega, show 2 * a.1 ≠ 2 * (2 * k - b.1) + 1 by omega,
            show 2 * a.1 + 1 ≠ 2 * (2 * k - b.1) by omega, show 2 * a.1 + 1 ≠ 2 * (2 * k - b.1) + 1 by omega, mul_zero, add_zero]
  · by_cases hak : a.1 = k
    · rw [Finset.sum_eq_single ⟨2 * k, by omega⟩ (fun r _ hr => by simp [soOddWittMat, hak, show r.1 ≠ 2 * k from fun h => hr (Fin.ext h), h0]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [soOddWittMat, Matrix.of_apply, hak, lt_irrefl, ↓reduceIte, h1, one_mul]
      by_cases hb : b.1 < k
      · simp only [hb, show a ≠ b from fun h => by subst h; omega, show k + b.1 ≠ 2 * k by omega, ↓reduceIte,
          show 2 * k ≠ 2 * b.1 by omega, show 2 * k ≠ 2 * b.1 + 1 by omega]
      · by_cases hbk : b.1 = k
        · have hab : a = b := Fin.ext (hak.trans hbk.symm); simp [hbk, hab]
        · simp only [hb, hbk, show a ≠ b from fun h => by subst h; omega, show k + b.1 ≠ 2 * k by omega, ↓reduceIte,
            show 2 * k ≠ 2 * (2 * k - b.1) by omega, show 2 * k ≠ 2 * (2 * k - b.1) + 1 by omega]
    · have ha' : 2 * k - a.1 < k := by have := a.isLt; omega
      rw [soOdd_sum_pair k (2 * k - a.1) ha' _ fun r h1' h2' => by simp [soOddWittMat, ha, hak, h1', h2', h0]]
      simp only [soOddWittMat, Matrix.of_apply, ha, hak, ↓reduceIte, Nat.add_eq_left, one_ne_zero, hs, hI]
      by_cases hb : b.1 < k
      · have hab : a ≠ b := fun h => by subst h; omega
        by_cases hsum : a.1 + b.1 = 2 * k
        · simp only [hb, hab, hsum, ↓reduceIte, show 2 * (2 * k - a.1) = 2 * b.1 by omega, show 2 * b.1 + 1 ≠ 2 * b.1 by omega]; exact halg3
        · simp only [hb, hab, hsum, ↓reduceIte, show 2 * (2 * k - a.1) ≠ 2 * b.1 by omega, show 2 * (2 * k - a.1) ≠ 2 * b.1 + 1 by omega,
            show 2 * (2 * k - a.1) + 1 ≠ 2 * b.1 by omega, show 2 * (2 * k - a.1) + 1 ≠ 2 * b.1 + 1 by omega, mul_zero, add_zero]
      · by_cases hbk : b.1 = k
        · simp only [hbk, show a ≠ b from fun h => by subst h; omega, lt_irrefl, show a.1 + k ≠ 2 * k by omega, ↓reduceIte,
            show 2 * (2 * k - a.1) ≠ 2 * k by omega, show 2 * (2 * k - a.1) + 1 ≠ 2 * k by omega, mul_zero, add_zero]
        · by_cases hab : a = b
          · subst hab; simp only [hb, hbk, ↓reduceIte, Nat.add_eq_left, one_ne_zero]; exact halg4
          · have hne : 2 * k - a.1 ≠ 2 * k - b.1 := by intro h; exact hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
            simp only [hb, hbk, hab, show a.1 + b.1 ≠ 2 * k by omega, ↓reduceIte, show 2 * (2 * k - a.1) ≠ 2 * (2 * k - b.1) by omega,
              show 2 * (2 * k - a.1) ≠ 2 * (2 * k - b.1) + 1 by omega, show 2 * (2 * k - a.1) + 1 ≠ 2 * (2 * k - b.1) by omega,
              show 2 * (2 * k - a.1) + 1 ≠ 2 * (2 * k - b.1) + 1 by omega, mul_zero, add_zero]

lemma soOddWittMat_conjTranspose_mul (k : ℕ) : (soOddWittMat k)ᴴ * soOddWittMat k = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have h := soOddWitt_col_dot k star (-1) (by simp) (by simp) (by simp)
    (by simp [star_mul']) (by simp [star_mul']) a b
  simpa [Matrix.conjTranspose_apply, show (1 - (-1 : ℂ)) / 2 = 1 by norm_num, show (1 + (-1 : ℂ)) / 2 = 0 by norm_num] using h

lemma soOddWittMat_mul_conjTranspose (k : ℕ) : soOddWittMat k * (soOddWittMat k)ᴴ = 1 :=
  mul_eq_one_comm.mp (soOddWittMat_conjTranspose_mul k)

lemma soOddWittMat_transpose_mul (k : ℕ) : (soOddWittMat k)ᵀ * soOddWittMat k = soOddJ1 k := by
  ext a b; rw [Matrix.mul_apply, soOddJ1, Matrix.of_apply]
  have h := soOddWitt_col_dot k id 1 rfl rfl rfl (by simp) (by simp) a b
  rw [show (∑ r : Fin (2 * k + 1), (soOddWittMat k)ᵀ a r * soOddWittMat k r b) = ∑ r, id (soOddWittMat k r a) * soOddWittMat k r b from rfl, h]
  by_cases hab : a = b
  · subst hab; by_cases hak : a.1 = k <;> simp [hak, show a.1 + a.1 = 2 * k ↔ a.1 = k by omega]; omega
  · by_cases hsum : a.1 + b.1 = 2 * k <;> simp [hab, hsum]

/-- Unitary Witt-basis embedding `CompactSO (2 * k + 1) →* CompactSU (2 * k + 1)` and `Matrix.unitaryGroup`. -/
def soOddToSU (k : ℕ) : CompactSO (2 * k + 1) →* CompactSU (2 * k + 1) where
  toFun O := ⟨(soOddWittMat k)ᴴ * O.1.1.map Complex.ofRealHom * soOddWittMat k, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hOO : O.1.1.map Complex.ofRealHom * (O.1.1.map Complex.ofRealHom)ᴴ = 1 := by
      have h1 : O.1.1 * O.1.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp O.1.2
      have hH : (O.1.1.map Complex.ofRealHom)ᴴ = O.1.1ᵀ.map Complex.ofRealHom := by ext i j; simp [Matrix.conjTranspose_apply]
      rw [hH, ← Matrix.map_mul, h1, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (soOddWittMat k), soOddWittMat_mul_conjTranspose, Matrix.one_mul,
        ← Matrix.mul_assoc (O.1.1.map Complex.ofRealHom), hOO, Matrix.one_mul, soOddWittMat_conjTranspose_mul]
    · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, soOddWittMat_conjTranspose_mul, Matrix.det_one, one_mul]
      change (Complex.ofRealHom.mapMatrix O.1.1).det = 1; rw [← RingHom.map_det, O.2, map_one]⟩
  map_one' := Subtype.ext <| by
    change (soOddWittMat k)ᴴ * (1 : MatOddR k).map Complex.ofRealHom * soOddWittMat k = 1
    rw [Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.mul_one, soOddWittMat_conjTranspose_mul]
  map_mul' O₁ O₂ := Subtype.ext <| by
    change (soOddWittMat k)ᴴ * (O₁.1.1 * O₂.1.1).map Complex.ofRealHom * soOddWittMat k =
      ((soOddWittMat k)ᴴ * O₁.1.1.map Complex.ofRealHom * soOddWittMat k) * ((soOddWittMat k)ᴴ * O₂.1.1.map Complex.ofRealHom * soOddWittMat k)
    rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]; congr 2
    rw [← Matrix.mul_assoc (soOddWittMat k), soOddWittMat_mul_conjTranspose, Matrix.one_mul]

def soOddToUnitary (k : ℕ) : CompactSO (2 * k + 1) →* Matrix.unitaryGroup (Fin (2 * k + 1)) ℂ where
  toFun O := ⟨(soOddToSU k O).1, (Matrix.mem_specialUnitaryGroup_iff.mp (soOddToSU k O).2).1⟩
  map_one' := Subtype.ext <| by change (soOddToSU k 1).1 = 1; rw [map_one]; rfl
  map_mul' O₁ O₂ := Subtype.ext <| by change (soOddToSU k (O₁ * O₂)).1 = (soOddToSU k O₁).1 * (soOddToSU k O₂).1; rw [map_mul]; rfl

private lemma finSumFinEquiv_symm_lt {m n : ℕ} {x : Fin (m + n)} (hx : x.1 < m) : finSumFinEquiv.symm x = Sum.inl ⟨x.1, hx⟩ :=
  finSumFinEquiv.injective (by simp [finSumFinEquiv_apply_left])
private lemma finSumFinEquiv_symm_ge {m n : ℕ} {x : Fin (m + n)} (hx : ¬x.1 < m) : finSumFinEquiv.symm x = Sum.inr ⟨x.1 - m, by omega⟩ :=
  finSumFinEquiv.injective (by simp [finSumFinEquiv_apply_right, Fin.ext_iff]; omega)

private lemma soEvenTorus_apply : ∀ (k : ℕ) (θ : Fin k → ℝ) (r c : Fin (2 * k)),
    (soEvenTorus k θ).1.1 r c =
      if h : r.1 / 2 < k ∧ c.1 / 2 = r.1 / 2 then
        if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then Real.cos (θ ⟨r.1 / 2, h.1⟩)
        else if r.1 % 2 = 0 ∧ c.1 % 2 = 1 then -Real.sin (θ ⟨r.1 / 2, h.1⟩)
        else if r.1 % 2 = 1 ∧ c.1 % 2 = 0 then Real.sin (θ ⟨r.1 / 2, h.1⟩)
        else Real.cos (θ ⟨r.1 / 2, h.1⟩)
      else 0
  | 0, _, r, _ => Fin.elim0 r
  | k + 1, θ, r, c => by
    change (Matrix.fromBlocks (soEvenTorus k (Fin.init θ)).1.1 0 0 (rot2SO (θ (Fin.last k))).1.1) (finSumFinEquiv.symm r) (finSumFinEquiv.symm c) = _
    by_cases hr : r.1 < 2 * k <;> by_cases hc : c.1 < 2 * k
    · rw [finSumFinEquiv_symm_lt hr, finSumFinEquiv_symm_lt hc, Matrix.fromBlocks_apply₁₁, soEvenTorus_apply k (Fin.init θ)]
      have hr2 : r.1 / 2 < k := by omega
      by_cases hdiv : c.1 / 2 = r.1 / 2
      · rw [dif_pos ⟨hr2, hdiv⟩, dif_pos ⟨by omega, hdiv⟩]; rfl
      · rw [dif_neg (fun h => hdiv h.2), dif_neg (fun h => hdiv h.2)]
    · rw [finSumFinEquiv_symm_lt hr, finSumFinEquiv_symm_ge hc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, dif_neg (by intro ⟨_, h⟩; omega)]
    · rw [finSumFinEquiv_symm_ge hr, finSumFinEquiv_symm_lt hc, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, dif_neg (by intro ⟨_, h⟩; omega)]
    · rw [finSumFinEquiv_symm_ge hr, finSumFinEquiv_symm_ge hc, Matrix.fromBlocks_apply₂₂]
      have hdiv : r.1 / 2 < k + 1 ∧ c.1 / 2 = r.1 / 2 := ⟨by have := r.isLt; omega, by have := r.isLt; have := c.isLt; omega⟩
      rw [dif_pos hdiv, show (⟨r.1 / 2, hdiv.1⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by dsimp; have := r.isLt; omega)]
      have hr2 : r.1 - 2 * k = 0 ∨ r.1 - 2 * k = 1 := by have := r.isLt; omega
      have hc2 : c.1 - 2 * k = 0 ∨ c.1 - 2 * k = 1 := by have := c.isLt; omega
      rcases hr2 with h1 | h1 <;> rcases hc2 with h2 | h2
      · simp [rot2SO, show (⟨r.1 - 2 * k, by have := r.isLt; omega⟩ : Fin 2) = 0 from Fin.ext h1,
          show (⟨c.1 - 2 * k, by have := c.isLt; omega⟩ : Fin 2) = 0 from Fin.ext h2, show r.1 % 2 = 0 by omega, show c.1 % 2 = 0 by omega]
      · simp [rot2SO, show (⟨r.1 - 2 * k, by have := r.isLt; omega⟩ : Fin 2) = 0 from Fin.ext h1,
          show (⟨c.1 - 2 * k, by have := c.isLt; omega⟩ : Fin 2) = 1 from Fin.ext h2, show r.1 % 2 = 0 by omega, show c.1 % 2 = 1 by omega]
      · simp [rot2SO, show (⟨r.1 - 2 * k, by have := r.isLt; omega⟩ : Fin 2) = 1 from Fin.ext h1,
          show (⟨c.1 - 2 * k, by have := c.isLt; omega⟩ : Fin 2) = 0 from Fin.ext h2, show r.1 % 2 = 1 by omega, show c.1 % 2 = 0 by omega]
      · simp [rot2SO, show (⟨r.1 - 2 * k, by have := r.isLt; omega⟩ : Fin 2) = 1 from Fin.ext h1,
          show (⟨c.1 - 2 * k, by have := c.isLt; omega⟩ : Fin 2) = 1 from Fin.ext h2, show r.1 % 2 = 1 by omega, show c.1 % 2 = 1 by omega]

private lemma soOddTorus_apply (k : ℕ) (θ : Fin k → ℝ) (r c : Fin (2 * k + 1)) :
    (soOddTorus k θ).1.1 r c =
      if h : r.1 < 2 * k ∧ c.1 < 2 * k then (soEvenTorus k θ).1.1 ⟨r.1, h.1⟩ ⟨c.1, h.2⟩
      else if r.1 = 2 * k ∧ c.1 = 2 * k then 1 else 0 := by
  change (Matrix.fromBlocks (soEvenTorus k θ).1.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) (finSumFinEquiv.symm r) (finSumFinEquiv.symm c) = _
  by_cases hr : r.1 < 2 * k <;> by_cases hc : c.1 < 2 * k
  · rw [finSumFinEquiv_symm_lt hr, finSumFinEquiv_symm_lt hc, Matrix.fromBlocks_apply₁₁, dif_pos ⟨hr, hc⟩]
  · rw [finSumFinEquiv_symm_lt hr, finSumFinEquiv_symm_ge hc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, dif_neg (by omega), if_neg (by omega)]
  · rw [finSumFinEquiv_symm_ge hr, finSumFinEquiv_symm_lt hc, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, dif_neg (by omega), if_neg (by omega)]
  · rw [finSumFinEquiv_symm_ge hr, finSumFinEquiv_symm_ge hc, Matrix.fromBlocks_apply₂₂, dif_neg (by omega),
      if_pos ⟨by have := r.isLt; omega, by have := c.isLt; omega⟩]
    rw [Subsingleton.elim (⟨r.1 - 2 * k, by have := r.isLt; omega⟩ : Fin 1) ⟨c.1 - 2 * k, by have := c.isLt; omega⟩, Matrix.one_apply_eq]

/-- Torus eigenvalue vector `(e^{iθ_0}, …, e^{iθ_{k-1}}, 1, e^{-iθ_{k-1}}, …, e^{-iθ_0})`. -/
def soOddTorusDiagFin (k : ℕ) (θ : Fin k → ℝ) (c : Fin (2 * k + 1)) : ℂ :=
  if h : c.1 < k then Complex.exp ((θ ⟨c.1, h⟩ : ℂ) * Complex.I)
  else if h2 : c.1 = k then 1 else Complex.exp (-((θ ⟨2 * k - c.1, by have := c.isLt; omega⟩ : ℂ) * Complex.I))

lemma soOddToSU_torus (k : ℕ) (θ : Fin k → ℝ) :
    (soOddToSU k (soOddTorus k θ)).1 = Matrix.diagonal (soOddTorusDiagFin k θ) := by
  suffices hmul : (soOddTorus k θ).1.1.map Complex.ofRealHom * soOddWittMat k = soOddWittMat k * Matrix.diagonal (soOddTorusDiagFin k θ) by
    change (soOddWittMat k)ᴴ * (soOddTorus k θ).1.1.map Complex.ofRealHom * soOddWittMat k = _
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, soOddWittMat_conjTranspose_mul, Matrix.one_mul]
  ext r c; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have hexpP (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) = Real.cos t + Real.sin t * Complex.I := by rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexpN (t : ℝ) : Complex.exp (-((t : ℂ) * Complex.I)) = Real.cos t - Real.sin t * Complex.I := by
    rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hcol (j : Fin k) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
      ((soOddTorus k θ).1.1.map Complex.ofRealHom r ⟨2 * j.1, by omega⟩ * ((Real.sqrt 2 : ℂ))⁻¹ +
       (soOddTorus k θ).1.1.map Complex.ofRealHom r ⟨2 * j.1 + 1, by omega⟩ * (ε * Complex.I * ((Real.sqrt 2 : ℂ))⁻¹)) =
      (if r.1 = 2 * j.1 then ((Real.sqrt 2 : ℂ))⁻¹ else if r.1 = 2 * j.1 + 1 then ε * Complex.I * ((Real.sqrt 2 : ℂ))⁻¹ else 0) *
        (Real.cos (θ j) - ε * Real.sin (θ j) * Complex.I) := by
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, soOddTorus_apply]
    by_cases hr : r.1 < 2 * k
    · simp only [hr, show 2 * j.1 < 2 * k by omega, show 2 * j.1 + 1 < 2 * k by omega, and_self, ↓reduceDIte, soEvenTorus_apply]
      by_cases h1 : r.1 = 2 * j.1
      · simp only [h1, show 2 * j.1 / 2 = j.1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega, show 2 * j.1 % 2 = 0 by omega,
          show (2 * j.1 + 1) % 2 = 1 by omega, j.isLt, and_self, and_false, one_ne_zero, ↓reduceDIte, ↓reduceIte]
        push_cast; ring
      · by_cases h2 : r.1 = 2 * j.1 + 1
        · simp only [h2, show 2 * j.1 / 2 = j.1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega, show 2 * j.1 % 2 = 0 by omega,
            show (2 * j.1 + 1) % 2 = 1 by omega, show 2 * j.1 + 1 ≠ 2 * j.1 by omega, j.isLt, and_self, false_and, and_false,
            zero_ne_one, one_ne_zero, ↓reduceDIte, ↓reduceIte]
          push_cast; rcases hε with rfl | rfl <;> linear_combination Complex.sin (θ j : ℂ) * ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I_sq
        · simp only [h1, h2, ↓reduceIte, zero_mul]
          have hd1 : ¬(r.1 / 2 < k ∧ 2 * j.1 / 2 = r.1 / 2) := fun ⟨_, h⟩ => by omega
          have hd2 : ¬(r.1 / 2 < k ∧ (2 * j.1 + 1) / 2 = r.1 / 2) := fun ⟨_, h⟩ => by omega
          rw [dif_neg hd1, dif_neg hd2]; simp
    · simp [hr, show r.1 ≠ 2 * j.1 by omega, show r.1 ≠ 2 * j.1 + 1 by omega, show 2 * j.1 ≠ 2 * k by omega, show 2 * j.1 + 1 ≠ 2 * k by omega]
  by_cases hc : c.1 < k
  · rw [soOdd_sum_pair k c.1 hc _ fun x h1 h2 => by simp [soOddWittMat, hc, h1, h2]]
    simp only [soOddWittMat, Matrix.of_apply, hc, ↓reduceIte, Nat.add_eq_left, one_ne_zero, soOddTorusDiagFin, hexpP]
    have h := hcol ⟨c.1, hc⟩ (-1) (Or.inr rfl); simpa [neg_mul, one_mul, sub_neg_eq_add] using h
  · by_cases hck : c.1 = k
    · rw [Finset.sum_eq_single ⟨2 * k, by omega⟩ (fun x _ hx => by simp [soOddWittMat, hck, show x.1 ≠ 2 * k from fun h => hx (Fin.ext h)]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, soOddTorus_apply, soOddWittMat, Matrix.of_apply, hck, lt_irrefl, ↓reduceIte, soOddTorusDiagFin, mul_one, and_false, ↓reduceDIte]
      by_cases hr : r.1 = 2 * k <;> simp [hr]
    · have hc' : 2 * k - c.1 < k := by have := c.isLt; omega
      rw [soOdd_sum_pair k (2 * k - c.1) hc' _ fun x h1 h2 => by simp [soOddWittMat, hc, hck, h1, h2]]
      simp only [soOddWittMat, Matrix.of_apply, hc, hck, ↓reduceIte, Nat.add_eq_left, one_ne_zero, soOddTorusDiagFin, hexpN]
      have h := hcol ⟨2 * k - c.1, hc'⟩ 1 (Or.inl rfl); simpa [one_mul] using h

/-! ### 3. Anti-Diagonal Form `soOddJ1` and Skew-Symmetric Pullback `soOddOfSkew` -/

lemma soOddJ1_sq (k : ℕ) : soOddJ1 k * soOddJ1 k = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have ha := a.isLt
  rw [Finset.sum_eq_single ⟨2 * k - a.1, by omega⟩
    (fun x _ hx => by rw [soOddJ1, Matrix.of_apply, if_neg (fun h => hx (Fin.ext (by dsimp; omega))), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [soOddJ1, Matrix.of_apply, show a.1 + (2 * k - a.1) = 2 * k by omega, ↓reduceIte, one_mul, Fin.ext_iff]
  by_cases h : a.1 = b.1 <;> [ simp [h, show 2 * k - b.1 + b.1 = 2 * k by omega]; simp [h, show 2 * k - a.1 + b.1 ≠ 2 * k by omega] ]

private lemma soOddJB_eq_J1 (k : ℕ) :
    Orthogonal.JB (Fin k) ℂ = Matrix.diagonal (soOddScaleDiag k) * (soOddJ1 k).reindex (soOddIdxEquiv k).symm (soOddIdxEquiv k).symm * Matrix.diagonal (soOddScaleDiag k) := by
  ext (⟨⟩ | i | i) (⟨⟩ | j | j) <;>
    simp only [Orthogonal.JB, Orthogonal.JD, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      soOddScaleDiag, soOddJ1, soOddIdxEquiv, Equiv.coe_fn_mk, Matrix.of_apply, mul_one, one_mul]
  · simp [show k + k = 2 * k by omega, soOddSqrt2_sq]
  · simp [show k + j.1 ≠ 2 * k by omega]
  · simp [show k + (2 * k - j.1) ≠ 2 * k by omega]
  · simp [show i.1 + k ≠ 2 * k by omega]
  · simp [show i.1 + j.1 ≠ 2 * k by omega]
  · by_cases h : i = j
    · subst h; simp [show i.1 + (2 * k - i.1) = 2 * k by omega]
    · simp [h, show i.1 + (2 * k - j.1) ≠ 2 * k by intro heq; exact h (Fin.ext (by omega))]
  · simp [show 2 * k - i.1 + k ≠ 2 * k by omega]
  · by_cases h : i = j
    · subst h; simp [show 2 * k - i.1 + i.1 = 2 * k by omega]
    · simp [h, show 2 * k - i.1 + j.1 ≠ 2 * k by intro heq; exact h (Fin.ext (by omega))]
  · simp [show 2 * k - i.1 + (2 * k - j.1) ≠ 2 * k by omega]

private lemma soOddWittMat_transpose (k : ℕ) : (soOddWittMat k)ᵀ = soOddJ1 k * (soOddWittMat k)ᴴ := by
  rw [← soOddWittMat_transpose_mul k, Matrix.mul_assoc, soOddWittMat_mul_conjTranspose, Matrix.mul_one]

private lemma soOddWittMat_conjTranspose_transpose (k : ℕ) : (soOddWittMat k)ᴴᵀ = soOddWittMat k * soOddJ1 k := by
  have h1 : (soOddWittMat k)ᴴ * (soOddWittMat k)ᴴᵀ = soOddJ1 k := by
    have := congrArg (Matrix.map · (starRingEnd ℂ)) (soOddWittMat_transpose_mul k)
    have hJ1r : (soOddJ1 k).map (starRingEnd ℂ) = soOddJ1 k := by ext a b; simp [soOddJ1]
    rw [Matrix.map_mul, hJ1r] at this; exact this
  rw [← h1, ← Matrix.mul_assoc, soOddWittMat_mul_conjTranspose, Matrix.one_mul]

/-- Pullback of any skew-symmetric `A : Mat_{2k+1}(ℂ)` (`Aᵀ = -A`) into `SOOddC k` via `Wᴴ A W`. -/
def soOddOfSkew (k : ℕ) (A : MatOddC k) (hA : Aᵀ = -A) : SOOddC k :=
  let Y := (soOddWittMat k)ᴴ * A * soOddWittMat k
  let Yr := (soOddReindex k).symm Y
  ⟨Matrix.diagonal (soOddScaleInvDiag k) * Yr * Matrix.diagonal (soOddScaleDiag k), by
    rw [soOdd_mem_iff]
    have hYJ : Yᵀ * soOddJ1 k + soOddJ1 k * Y = 0 := by
      simp only [Y, Matrix.transpose_mul, hA, soOddWittMat_transpose, soOddWittMat_conjTranspose_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [soOddJ1_sq, Matrix.mul_one, neg_add_cancel]
    have hYrT : Yrᵀ = (soOddReindex k).symm Yᵀ := by ext p q; rfl
    have hYJ' : Yrᵀ * (soOddReindex k).symm (soOddJ1 k) + (soOddReindex k).symm (soOddJ1 k) * Yr = 0 := by
      rw [hYrT, ← map_mul, ← map_mul, ← map_add, hYJ, map_zero]
    let D := Matrix.diagonal (soOddScaleDiag k); let Di := Matrix.diagonal (soOddScaleInvDiag k); let Jr := (soOddReindex k).symm (soOddJ1 k)
    have hJB : Orthogonal.JB (Fin k) ℂ = D * Jr * D := soOddJB_eq_J1 k
    rw [hJB]; change (Di * Yr * D)ᵀ * (D * Jr * D) + D * Jr * D * (Di * Yr * D) = 0
    have h1 : (Di * Yr * D)ᵀ * (D * Jr * D) = D * (Yrᵀ * Jr) * D := by
      simp only [Matrix.transpose_mul, D, Di, Matrix.diagonal_transpose, Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc (Matrix.diagonal (soOddScaleInvDiag k)), soOddScale_inv_mul, Matrix.one_mul]
    have h2 : D * Jr * D * (Di * Yr * D) = D * (Jr * Yr) * D := by
      simp only [D, Di, Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc (Matrix.diagonal (soOddScaleDiag k)), soOddScale_mul_inv, Matrix.one_mul]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hYJ', Matrix.mul_zero, Matrix.zero_mul]⟩

lemma soOddStdMat_ofSkew (k : ℕ) (A : MatOddC k) (hA : Aᵀ = -A) :
    soOddStdMat k (soOddOfSkew k A hA) = (soOddWittMat k)ᴴ * A * soOddWittMat k := by
  unfold soOddStdMat soOddOfSkew; dsimp only
  rw [← Matrix.mul_assoc (Matrix.diagonal (soOddScaleDiag k)), ← Matrix.mul_assoc (Matrix.diagonal (soOddScaleDiag k)),
    soOddScale_mul_inv, Matrix.one_mul, Matrix.mul_assoc, soOddScale_mul_inv, Matrix.mul_one, AlgEquiv.apply_symm_apply]

lemma soOdd_skew_of_stdMat (k : ℕ) (X : SOOddC k) :
    (soOddWittMat k * soOddStdMat k X * (soOddWittMat k)ᴴ)ᵀ = -(soOddWittMat k * soOddStdMat k X * (soOddWittMat k)ᴴ) := by
  let D := Matrix.diagonal (soOddScaleDiag k); let Di := Matrix.diagonal (soOddScaleInvDiag k); let Jr := (soOddReindex k).symm (soOddJ1 k)
  have hYJ : (soOddStdMat k X)ᵀ * soOddJ1 k + soOddJ1 k * soOddStdMat k X = 0 := by
    have hJB : Orthogonal.JB (Fin k) ℂ = D * Jr * D := soOddJB_eq_J1 k
    have h0 : X.valᵀ * (D * Jr * D) + D * Jr * D * X.val = 0 := by have h := (soOdd_mem_iff X.val).mp X.2; rwa [hJB] at h
    have hmul : Di * (X.valᵀ * (D * Jr * D) + D * Jr * D * X.val) * Di = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul] at hmul
    have hL : Di * (X.valᵀ * (D * Jr * D)) * Di = (D * X.val * Di)ᵀ * Jr := by
      simp only [Matrix.transpose_mul, D, Di, Matrix.diagonal_transpose, Matrix.mul_assoc]
      congr 3; rw [soOddScale_mul_inv, Matrix.mul_one]
    have hR : Di * (D * Jr * D * X.val) * Di = Jr * (D * X.val * Di) := by
      simp only [D, Di, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Matrix.diagonal (soOddScaleInvDiag k)), soOddScale_inv_mul, Matrix.one_mul]
    rw [hL, hR] at hmul
    have hre := congrArg (soOddReindex k) hmul
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, map_zero] at hre
    have hT : soOddReindex k (D * X.val * Di)ᵀ = (soOddStdMat k X)ᵀ := by ext p q; rfl
    rwa [hT] at hre
  have hYT : soOddJ1 k * (soOddStdMat k X)ᵀ * soOddJ1 k = -soOddStdMat k X := by
    have h1 := congrArg (fun M => soOddJ1 k * M) hYJ
    rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc (soOddJ1 k) (soOddJ1 k), soOddJ1_sq, Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_left (by simpa [Matrix.mul_assoc] using h1)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, soOddWittMat_conjTranspose_transpose, soOddWittMat_transpose]
  calc soOddWittMat k * soOddJ1 k * ((soOddStdMat k X)ᵀ * (soOddJ1 k * (soOddWittMat k)ᴴ))
      = soOddWittMat k * (soOddJ1 k * (soOddStdMat k X)ᵀ * soOddJ1 k) * (soOddWittMat k)ᴴ := by simp only [Matrix.mul_assoc]
    _ = -(soOddWittMat k * soOddStdMat k X * (soOddWittMat k)ᴴ) := by rw [hYT, Matrix.mul_neg, Matrix.neg_mul]

lemma soOddOfSkew_stdMat (k : ℕ) (X : SOOddC k) :
    soOddOfSkew k (soOddWittMat k * soOddStdMat k X * (soOddWittMat k)ᴴ) (soOdd_skew_of_stdMat k X) = X := by
  apply Subtype.ext
  have hW : (soOddWittMat k)ᴴ * (soOddWittMat k * soOddStdMat k X * (soOddWittMat k)ᴴ) * soOddWittMat k = soOddStdMat k X := by
    simp only [Matrix.mul_assoc]; rw [soOddWittMat_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc, soOddWittMat_conjTranspose_mul, Matrix.one_mul]
  change Matrix.diagonal (soOddScaleInvDiag k) * (soOddReindex k).symm _ * Matrix.diagonal (soOddScaleDiag k) = X.val
  rw [hW, soOddStdMat, AlgEquiv.symm_apply_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, soOddScale_inv_mul, Matrix.one_mul, Matrix.mul_assoc, soOddScale_inv_mul, Matrix.mul_one]

lemma soOddOfSkew_add (k : ℕ) (A B : MatOddC k) (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    soOddOfSkew k (A + B) (by rw [Matrix.transpose_add, hA, hB, neg_add]) = soOddOfSkew k A hA + soOddOfSkew k B hB := by
  apply Subtype.ext; change Matrix.diagonal _ * (soOddReindex k).symm _ * Matrix.diagonal _ = _
  rw [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.mul_add, Matrix.add_mul]; rfl

lemma soOddOfSkew_smul (k : ℕ) (c : ℂ) (A : MatOddC k) (hA : Aᵀ = -A) :
    soOddOfSkew k (c • A) (by rw [Matrix.transpose_smul, hA, smul_neg]) = c • soOddOfSkew k A hA := by
  apply Subtype.ext; change Matrix.diagonal _ * (soOddReindex k).symm _ * Matrix.diagonal _ = _
  rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

end
end EverythingIsALie.CompactLie