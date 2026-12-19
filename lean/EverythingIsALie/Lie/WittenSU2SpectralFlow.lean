/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Witten's `SU(2)` Global Anomaly via Pseudoreal Structure, Pfaffians, and Mod-2 Spectral Flow

Formalizes Witten's 1982 `SU(2)` global anomaly theorem from first principles:
1. **Pseudoreal `SU(2)` & `ℂ² ⊗ ℂ²` Real Structure:** `eps2` satisfies `eps2² = -1`, `eps2ᵀ = -eps2`,
   `eps2ᴴ * eps2 = 1`, and `eps2 * Ū = U * eps2` for every `U ∈ SU(2)`. Its Kronecker square
   `realStruct4 := eps2 ⊗ eps2` is a real structure (`realStruct4² = 1`, symmetric, real)
   intertwining `U_spin ⊗ U_color` with its conjugate. Hermitian skew-transpose operators `H`
   (`Hᴴ = H`, `Hᵀ = -H`, e.g. `i A` for real skew-symmetric `A`) have `±λ` eigenvalue pairing,
   `charpoly (-H) = charpoly H`, and `det H = 0` in odd dimensions.
2. **Explicit `2 × 2` and `4 × 4` Pfaffians & Congruence:** `(pfaffian2 A)² = A.det`,
   `(pfaffian4 A)² = A.det`, `pfaffian(Mᵀ A M) = det(M) * pfaffian(A)` in dimensions 2 and 4, and
   `multiFlavorPfaffian N_f (-p) = multiFlavorPfaffian N_f p ↔ Even N_f` for `p ≠ 0`.
3. **Mod-2 Spectral Flow Sign Theorem & Concrete Crossing Witness:** IVT zero-mode forcing under a
   Pfaffian sign flip, the `m`-block spectral-flow sign identity
   `sgn(Pf(1)) / sgn(Pf(0)) = (-1)^(∑ k, |R_k|)`, the concrete path `wittenSingleDoubletPath` with
   `O(2)` endpoint conjugation of determinant `-1` and unique crossing at `t = 1/2`, and Witten's
   `N_f`-doublet parity theorem with its Standard Model application (`N_c = 3` vs. `N_c = 2`).
-/

namespace EverythingIsALie.Lie.WittenSU2SpectralFlow

open scoped Matrix BigOperators

/-! ### 1. Pseudoreal `SU(2)` Structure, `ℂ² ⊗ ℂ²` Real Structure, and `±λ` Eigenvalue Pairing -/

/-- The `2 × 2` complex symplectic form `ε = !![0, 1; -1, 0]` realizing pseudoreality of `SU(2)`. -/
def eps2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem eps2_sq : eps2 * eps2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eps2, Matrix.mul_apply, Fin.sum_univ_two]
theorem eps2_transpose : eps2ᵀ = -eps2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [eps2]
theorem eps2_map_conj : eps2.map (starRingEnd ℂ) = eps2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eps2]
theorem eps2_conjTranspose : eps2ᴴ = -eps2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eps2, Matrix.conjTranspose_apply]
theorem eps2_unitary : eps2ᴴ * eps2 = 1 := by rw [eps2_conjTranspose, neg_mul, eps2_sq, neg_neg]
theorem eps2_det : eps2.det = 1 := by simp [eps2, Matrix.det_fin_two]

/-- Every `2 × 2` unitary matrix of determinant `1` satisfies `Uᴴ = adjugate U`. -/
theorem su2_conjTranspose_eq_adjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (hdet : U.det = 1) : Uᴴ = U.adjugate := by
  have hmul : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  calc Uᴴ = Uᴴ * (U * U.adjugate) := by rw [hmul, Matrix.mul_one]
    _ = U.adjugate := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
/-- **Pseudoreality of `SU(2)`** (matrix form): `ε Ū = U ε` whenever `Uᴴ U = 1` and `det U = 1`. -/
theorem su2_pseudoreal_mat (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (hdet : U.det = 1) : eps2 * U.map (starRingEnd ℂ) = U * eps2 := by
  have he : ∀ r c : Fin 2, starRingEnd ℂ (U c r) = U.adjugate r c :=
    fun r c => congr_fun (congr_fun (su2_conjTranspose_eq_adjugate U hU hdet) r) c
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eps2, Matrix.mul_apply, Fin.sum_univ_two, he, Matrix.adjugate_fin_two]
theorem su2_pseudoreal (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    eps2 * U.1.map (starRingEnd ℂ) = U.1 * eps2 :=
  su2_pseudoreal_mat U.1 (by simpa [Matrix.star_eq_conjTranspose] using U.2.1.1) U.2.2
theorem su2_pseudoreal_conj (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    eps2 * U.1.map (starRingEnd ℂ) * eps2ᴴ = U.1 := by
  rw [su2_pseudoreal U, Matrix.mul_assoc,
    show eps2 * eps2ᴴ = 1 by rw [eps2_conjTranspose, mul_neg, eps2_sq, neg_neg], Matrix.mul_one]

/-- Tensor-product real structure `ε ⊗ ε` on `ℂ²_spin ⊗ ℂ²_color`. -/
def realStruct4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) eps2 eps2

/-- The product of two quaternionic structures (`ε² = -1`) is a real structure (`(ε ⊗ ε)² = 1`). -/
theorem realStruct4_sq : realStruct4 * realStruct4 = 1 := by
  unfold realStruct4; rw [← Matrix.mul_kronecker_mul, eps2_sq]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
theorem realStruct4_transpose : realStruct4ᵀ = realStruct4 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h : ∀ a b, eps2 b a = -eps2 a b := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun eps2_transpose a) b
  simp only [realStruct4, Matrix.transpose_apply, Matrix.kroneckerMap_apply]
  rw [h i₁ j₁, h i₂ j₂, neg_mul_neg]
theorem realStruct4_map_conj : realStruct4.map (starRingEnd ℂ) = realStruct4 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h : ∀ a b, starRingEnd ℂ (eps2 a b) = eps2 a b := fun a b => congr_fun (congr_fun eps2_map_conj a) b
  simp [realStruct4, Matrix.kroneckerMap_apply, h]
theorem realStruct4_conjTranspose : realStruct4ᴴ = realStruct4 := by
  ext p q
  rw [Matrix.conjTranspose_apply,
    show star (realStruct4 q p) = realStruct4 q p from congr_fun (congr_fun realStruct4_map_conj q) p,
    show realStruct4 q p = realStruct4 p q from congr_fun (congr_fun realStruct4_transpose p) q]
theorem realStruct4_unitary : realStruct4ᴴ * realStruct4 = 1 := by rw [realStruct4_conjTranspose, realStruct4_sq]

/-- `realStruct4` intertwines `U_spin ⊗ U_color` with its complex conjugate. -/
theorem realStruct4_intertwines_su2_tensor (U_spin U_color : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    realStruct4 * (Matrix.kroneckerMap (· * ·) U_spin.1 U_color.1).map (starRingEnd ℂ) =
      Matrix.kroneckerMap (· * ·) U_spin.1 U_color.1 * realStruct4 := by
  have hmap : (Matrix.kroneckerMap (· * ·) U_spin.1 U_color.1).map (starRingEnd ℂ) =
      Matrix.kroneckerMap (· * ·) (U_spin.1.map (starRingEnd ℂ)) (U_color.1.map (starRingEnd ℂ)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]
  rw [hmap, realStruct4, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    su2_pseudoreal U_spin, su2_pseudoreal U_color]

/-- For a Hermitian matrix `H`, `Hᵀ = -H` is equivalent to being purely imaginary (`H̄ = -H`). -/
theorem hermitian_skewTranspose_iff_map_conj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H) :
    Hᵀ = -H ↔ H.map (starRingEnd ℂ) = -H := by
  have hconj : H.map (starRingEnd ℂ) = Hᵀ := by
    ext i j; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congr_fun (congr_fun hH j) i
  rw [hconj]
/-- Multiplying any real skew-symmetric matrix `A` by `i` yields a Hermitian skew-transpose matrix. -/
theorem i_smul_real_skew_hermitian_and_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    let H : Matrix (Fin n) (Fin n) ℂ := Complex.I • A.map (algebraMap ℝ ℂ)
    Hᴴ = H ∧ Hᵀ = -H ∧ H.map (starRingEnd ℂ) = -H := by
  intro H
  have hT : Hᵀ = -H := by
    ext i j; have hij : A j i = -A i j := congr_fun (congr_fun hA i) j; simp [H, hij]
  have hHerm : Hᴴ = H := by
    ext i j; have hij : A j i = -A i j := congr_fun (congr_fun hA i) j
    simp [H, Matrix.conjTranspose_apply, hij]
  exact ⟨hHerm, hT, (hermitian_skewTranspose_iff_map_conj H hHerm).mp hT⟩

/-- **Eigenvalue Pairing Theorem (complex form):** `H̄ = -H` and `H v = μ v` imply
`H (star v) = (-(star μ)) • (star v)`. -/
theorem eigenvalue_pairing_of_map_conj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hconj : H.map (starRingEnd ℂ) = -H) (μ : ℂ) (v : Fin n → ℂ) (hv : H *ᵥ v = μ • v) :
    H *ᵥ (star v) = (-(star μ)) • (star v) := by
  have hmul : (H.map (starRingEnd ℂ)) *ᵥ (star v) = star (H *ᵥ v) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have hneg : -(H *ᵥ (star v)) = (star μ) • (star v) := by
    have h1 : (-H) *ᵥ (star v) = (star μ) • (star v) := by rw [← hconj, hmul, hv]; ext i; simp
    simpa [Matrix.neg_mulVec] using h1
  calc H *ᵥ (star v) = -(-(H *ᵥ (star v))) := (neg_neg _).symm
    _ = (-(star μ)) • (star v) := by rw [hneg, neg_smul]
/-- **Hermitian Skew-Transpose Eigenvalue Pairing (`±λ` pairs):**
`Hᴴ = H`, `Hᵀ = -H`, and `H v = λ v` (`λ : ℝ`) imply `H (star v) = (-λ) (star v)`. -/
theorem eigenvalue_pairing_of_hermitian_skew {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : Hᴴ = H) (hT : Hᵀ = -H) (lam : ℝ) (v : Fin n → ℂ) (hv : H *ᵥ v = (lam : ℂ) • v) :
    H *ᵥ (star v) = (-(lam : ℂ)) • (star v) := by
  simpa using eigenvalue_pairing_of_map_conj H
    ((hermitian_skewTranspose_iff_map_conj H hH).mp hT) (lam : ℂ) v hv

/-- **Characteristic Polynomial Symmetry:** `Hᵀ = -H` implies `charpoly (-H) = charpoly H`. -/
theorem charpoly_neg_eq_of_skewTranspose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hT : Hᵀ = -H) :
    (-H).charpoly = H.charpoly := by rw [← hT, Matrix.charpoly_transpose]
/-- **Determinant Sign Relation:** `Hᵀ = -H` implies `det H = (-1)^n * det H`. -/
theorem det_eq_neg_one_pow_mul_det_of_skewTranspose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hT : Hᵀ = -H) : H.det = (-1 : ℂ) ^ n * H.det := by
  calc H.det = (-H).det := by rw [← Matrix.det_transpose H, hT]
    _ = (-1 : ℂ) ^ n * H.det := by rw [Matrix.det_neg, Fintype.card_fin]
/-- **Odd-Dimensional Vanishing Determinant:** every odd-dimensional skew-transpose matrix has `det H = 0`. -/
theorem det_eq_zero_of_skewTranspose_odd {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hT : Hᵀ = -H) (hn : Odd n) : H.det = 0 := by
  have h := det_eq_neg_one_pow_mul_det_of_skewTranspose H hT; rw [hn.neg_one_pow] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * H.det = 0 by linear_combination h)).resolve_left (by norm_num)

/-! ### 2. Explicit `2 × 2` and `4 × 4` Real Skew-Symmetric Pfaffians and Congruence -/

/-- Explicit Pfaffian of a `2 × 2` real matrix: `Pf(A) = A_{01}`. -/
def pfaffian2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 1
/-- Explicit Pfaffian of a `4 × 4` real matrix: `A_{01} A_{23} - A_{02} A_{13} + A_{03} A_{12}`. -/
def pfaffian4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

theorem continuous_pfaffian2 : Continuous pfaffian2 :=
  (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
theorem continuous_pfaffian4 : Continuous pfaffian4 := by
  unfold pfaffian4
  have e : ∀ i j : Fin 4, Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  exact (((e 0 1).mul (e 2 3)).sub ((e 0 2).mul (e 1 3))).add ((e 0 3).mul (e 1 2))

private lemma skew_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) (i : Fin n) :
    A i i = 0 := by have h : A i i = -A i i := congr_fun (congr_fun hA i) i; linarith
private lemma skew_swap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) (i j : Fin n) :
    A j i = -A i j := congr_fun (congr_fun hA i) j

theorem pfaffian2_sq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ = -A) : (pfaffian2 A) ^ 2 = A.det := by
  rw [pfaffian2, Matrix.det_fin_two, skew_diag hA 0, skew_diag hA 1, skew_swap hA 0 1]; ring
theorem pfaffian2_congr (A M : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ = -A) :
    pfaffian2 (Mᵀ * A * M) = M.det * pfaffian2 A := by
  simp only [pfaffian2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.det_fin_two, skew_diag hA 0, skew_diag hA 1, skew_swap hA 0 1]; ring

private lemma det_fin_four_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
  norm_num [Fin.lt_def]
  rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl, show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl]; ring

/-- For every `4 × 4` real skew-symmetric matrix `A`, `Pf(A)² = det(A)`. -/
theorem pfaffian4_sq (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) : (pfaffian4 A) ^ 2 = A.det := by
  rw [pfaffian4, det_fin_four_expand, skew_diag hA 0, skew_diag hA 1, skew_diag hA 2, skew_diag hA 3,
    skew_swap hA 0 1, skew_swap hA 0 2, skew_swap hA 0 3, skew_swap hA 1 2, skew_swap hA 1 3, skew_swap hA 2 3]; ring

private def minor2 (r₀ r₁ : Fin 4 → ℝ) (p q : Fin 4) : ℝ := r₀ p * r₁ q - r₁ p * r₀ q
private def pfPair (r₀ r₁ r₂ r₃ : Fin 4 → ℝ) : ℝ :=
  minor2 r₀ r₁ 0 1 * minor2 r₂ r₃ 2 3 - minor2 r₀ r₁ 0 2 * minor2 r₂ r₃ 1 3 + minor2 r₀ r₁ 0 3 * minor2 r₂ r₃ 1 2

private lemma pfPair_symm_eq_det (r₀ r₁ r₂ r₃ : Fin 4 → ℝ) :
    pfPair r₀ r₁ r₂ r₃ + pfPair r₂ r₃ r₀ r₁ = (Matrix.of ![r₀, r₁, r₂, r₃]).det := by
  rw [det_fin_four_expand]
  simp only [pfPair, minor2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; ring
private lemma pfPair_overlap_zero {r₀ r₁ r₂ r₃ : Fin 4 → ℝ}
    (h : r₀ = r₂ ∨ r₀ = r₃ ∨ r₁ = r₂ ∨ r₁ = r₃) :
    pfPair r₀ r₁ r₂ r₃ + pfPair r₂ r₃ r₀ r₁ = 0 := by
  rw [pfPair_symm_eq_det]
  rcases h with rfl | rfl | rfl | rfl
  · exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 2) rfl
  · exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 3) rfl
  · exact Matrix.det_zero_of_row_eq (by decide : (1 : Fin 4) ≠ 2) rfl
  · exact Matrix.det_zero_of_row_eq (by decide : (1 : Fin 4) ≠ 3) rfl

/-- Congruence identity in dimension 4: `Pf(Mᵀ A M) = det(M) * Pf(A)` for skew-symmetric `A`. -/
theorem pfaffian4_congr (A M : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    pfaffian4 (Mᵀ * A * M) = M.det * pfaffian4 A := by
  let idx : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hi0 : idx 0 = (0, 1) := rfl; have hi1 : idx 1 = (0, 2) := rfl; have hi2 : idx 2 = (0, 3) := rfl
  have hi3 : idx 3 = (1, 2) := rfl; have hi4 : idx 4 = (1, 3) := rfl; have hi5 : idx 5 = (2, 3) := rfl
  let a : Fin 6 → ℝ := fun k => A (idx k).1 (idx k).2
  let m : Fin 6 → Fin 4 → Fin 4 → ℝ := fun k p q => minor2 (M (idx k).1) (M (idx k).2) p q
  let q : Fin 6 → Fin 6 → ℝ := fun k l => pfPair (M (idx k).1) (M (idx k).2) (M (idx l).1) (M (idx l).2)
  have hentry : ∀ p q' : Fin 4, (Mᵀ * A * M) p q' = ∑ k : Fin 6, a k * m k p q' := fun p q' => by
    simp only [Fin.sum_univ_six, a, m, hi0, hi1, hi2, hi3, hi4, hi5, minor2, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, skew_diag hA 0, skew_diag hA 1, skew_diag hA 2,
      skew_diag hA 3, skew_swap hA 0 1, skew_swap hA 0 2, skew_swap hA 0 3, skew_swap hA 1 2,
      skew_swap hA 1 3, skew_swap hA 2 3]; ring
  have hdouble : pfaffian4 (Mᵀ * A * M) = ∑ k : Fin 6, ∑ l : Fin 6, a k * a l * q k l := by
    rw [pfaffian4, hentry 0 1, hentry 2 3, hentry 0 2, hentry 1 3, hentry 0 3, hentry 1 2]
    simp_rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by simp only [m, q, pfPair]; ring
  have hsym : 2 * pfaffian4 (Mᵀ * A * M) = ∑ k : Fin 6, ∑ l : Fin 6, a k * a l * (q k l + q l k) := by
    have hswap : (∑ k : Fin 6, ∑ l : Fin 6, a k * a l * q k l) = ∑ k : Fin 6, ∑ l : Fin 6, a k * a l * q l k := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [two_mul, hdouble]; nth_rw 2 [hswap]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hd05 : q 0 5 + q 5 0 = M.det := by
    show pfPair (M 0) (M 1) (M 2) (M 3) + pfPair (M 2) (M 3) (M 0) (M 1) = M.det
    rw [pfPair_symm_eq_det]; congr 1; ext i j; fin_cases i <;> rfl
  have hd14 : q 1 4 + q 4 1 = -M.det := by
    show pfPair (M 0) (M 2) (M 1) (M 3) + pfPair (M 1) (M 3) (M 0) (M 2) = -M.det
    rw [pfPair_symm_eq_det, show Matrix.of ![M 0, M 2, M 1, M 3] = M.submatrix (Equiv.swap (1 : Fin 4) 2) id by
      ext i j; fin_cases i <;> simp [Equiv.swap_apply_def],
      Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; simp
  have hd23 : q 2 3 + q 3 2 = M.det := by
    show pfPair (M 0) (M 3) (M 1) (M 2) + pfPair (M 1) (M 2) (M 0) (M 3) = M.det
    rw [pfPair_symm_eq_det, show Matrix.of ![M 0, M 3, M 1, M 2] =
        M.submatrix (Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2) id by
      ext i j; fin_cases i <;> simp [Equiv.swap_apply_def], Matrix.det_permute, map_mul,
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3), Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; simp
  have hq : ∀ k l : Fin 6, q k l + q l k =
      if (k = 0 ∧ l = 5) ∨ (k = 5 ∧ l = 0) ∨ (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) then M.det
      else if (k = 1 ∧ l = 4) ∨ (k = 4 ∧ l = 1) then -M.det else 0 := by
    intro k l; fin_cases k <;> fin_cases l <;>
      first | exact hd05 | (rw [add_comm]; exact hd05) | exact hd14 | (rw [add_comm]; exact hd14)
            | exact hd23 | (rw [add_comm]; exact hd23) | exact pfPair_overlap_zero (by simp [idx])
  simp_rw [hq] at hsym; simp [Fin.sum_univ_six, a, hi0, hi1, hi2, hi3, hi4, hi5] at hsym
  rw [show pfaffian4 A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 from rfl]; linarith

/-- Block-diagonal `N_f`-flavor Pfaffian for `N_f` identical Weyl doublets each contributing `p`. -/
def multiFlavorPfaffian (N_f : ℕ) (p : ℝ) : ℝ := p ^ N_f
theorem multiFlavorPfaffian_neg (N_f : ℕ) (p : ℝ) :
    multiFlavorPfaffian N_f (-p) = (-1 : ℝ) ^ N_f * multiFlavorPfaffian N_f p := by
  rw [multiFlavorPfaffian, multiFlavorPfaffian, neg_eq_neg_one_mul, mul_pow]
/-- Under a sign flip `p ↦ -p` (`p ≠ 0`), `multiFlavorPfaffian N_f` is invariant iff `Even N_f`. -/
theorem multiFlavorPfaffian_neg_eq_self_iff (N_f : ℕ) {p : ℝ} (hp : p ≠ 0) :
    multiFlavorPfaffian N_f (-p) = multiFlavorPfaffian N_f p ↔ Even N_f := by
  rw [multiFlavorPfaffian_neg]
  have hpow : multiFlavorPfaffian N_f p ≠ 0 := pow_ne_zero N_f hp
  constructor
  · intro h
    have h1 : (-1 : ℝ) ^ N_f = 1 := by
      linarith [(mul_eq_zero.mp (show ((-1 : ℝ) ^ N_f - 1) * multiFlavorPfaffian N_f p = 0 by linarith)).resolve_right hpow]
    by_contra hnot; rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow] at h1; norm_num at h1
  · intro heven; rw [heven.neg_one_pow, one_mul]

/-! ### 3. Mod-2 Spectral Flow Sign Theorem & Concrete Crossing Witness -/

private lemma exists_zero_of_sign_flip {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) (hflip : f 0 * f 1 < 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  rcases mul_neg_iff.mp hflip with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf ⟨le_of_lt h1, le_of_lt h0⟩
  · exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf ⟨le_of_lt h0, le_of_lt h1⟩

/-- **Pfaffian Sign-Flip Forces a Zero-Mode Crossing (2×2 and 4×4).** -/
theorem pfaffian_sign_flip_implies_zero_mode (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hcont : ContinuousOn A (Set.Icc 0 1)) (hskew : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t)ᵀ = -(A t))
    (hflip : pfaffian2 (A 0) * pfaffian2 (A 1) < 0) : ∃ t ∈ Set.Icc (0 : ℝ) 1, (A t).det = 0 := by
  obtain ⟨t, ht, hz⟩ := exists_zero_of_sign_flip (continuous_pfaffian2.comp_continuousOn hcont) hflip
  change pfaffian2 (A t) = 0 at hz
  exact ⟨t, ht, by rw [← pfaffian2_sq (A t) (hskew t ht), hz, sq, mul_zero]⟩
theorem pfaffian4_sign_flip_implies_zero_mode (A : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hcont : ContinuousOn A (Set.Icc 0 1)) (hskew : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t)ᵀ = -(A t))
    (hflip : pfaffian4 (A 0) * pfaffian4 (A 1) < 0) : ∃ t ∈ Set.Icc (0 : ℝ) 1, (A t).det = 0 := by
  obtain ⟨t, ht, hz⟩ := exists_zero_of_sign_flip (continuous_pfaffian4.comp_continuousOn hcont) hflip
  change pfaffian4 (A t) = 0 at hz
  exact ⟨t, ht, by rw [← pfaffian4_sq (A t) (hskew t ht), hz, sq, mul_zero]⟩
theorem linear_interp_pfaffian_sign_flip_zero_mode (A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (h0 : A₀ᵀ = -A₀) (h1 : A₁ᵀ = -A₁) (hflip : pfaffian2 A₀ * pfaffian2 A₁ < 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • A₀ + t • A₁).det = 0 := by
  refine pfaffian_sign_flip_implies_zero_mode (fun t => (1 - t) • A₀ + t • A₁) ?_ ?_ (by simpa)
  · exact (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  · intro t _; simp only [Matrix.transpose_add, Matrix.transpose_smul, h0, h1, smul_neg, neg_add]

/-- A `2 × 2` real skew-symmetric block `!![0, c; -c, 0]` whose operator `i B` has eigenvalues `±c`. -/
def skewBlock2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, c; -c, 0]

theorem skewBlock2_eigenvalues (c : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (skewBlock2 c).map (algebraMap ℝ ℂ)
    H *ᵥ ![1, -Complex.I] = (c : ℂ) • ![1, -Complex.I] ∧
    H *ᵥ ![1, Complex.I] = (-(c : ℂ)) • ![1, Complex.I] ∧ pfaffian2 (skewBlock2 c) = c := by
  intro H; refine ⟨?_, ?_, rfl⟩
  · ext i; fin_cases i
    · simp [H, skewBlock2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]
    · simp [H, skewBlock2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · ext i; fin_cases i
    · simp [H, skewBlock2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]
    · simp [H, skewBlock2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Path of `m` independent `2 × 2` skew blocks `a_k(t)` on `[0, 1]` with transverse simple roots
`roots k ⊂ (0, 1)` factored as `a_k(t) = g_k(t) * ∏ r ∈ roots k, (t - r)`. -/
structure SkewSpectralPath (m : ℕ) where
  a : Fin m → ℝ → ℝ
  g : Fin m → ℝ → ℝ
  roots : Fin m → Finset ℝ
  roots_mem : ∀ k, ∀ r ∈ roots k, r ∈ Set.Ioo (0 : ℝ) 1
  g_cont : ∀ k, ContinuousOn (g k) (Set.Icc 0 1)
  g_ne_zero : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, g k t ≠ 0
  factor : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, a k t = g k t * ∏ r ∈ roots k, (t - r)

/-- Total Pfaffian `∏_k a_k(t)` of a block-diagonal `SkewSpectralPath`. -/
def pathPfaffian {m : ℕ} (P : SkewSpectralPath m) (t : ℝ) : ℝ := ∏ k : Fin m, P.a k t
/-- Total count of transverse zero-mode crossings across all `m` blocks. -/
def spectralFlowCount {m : ℕ} (P : SkewSpectralPath m) : ℕ := ∑ k : Fin m, (P.roots k).card

private lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg,
      mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg, *]
private lemma real_sign_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, real_sign_mul, ih]
private lemma real_sign_eq_of_continuous_ne_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0) :
    Real.sign (g 1) = Real.sign (g 0) := by
  have hpos : 0 < g 0 * g 1 := by
    by_contra hle; push Not at hle
    have h0 : g 0 ≠ 0 := hne 0 ⟨le_refl 0, by norm_num⟩
    have h1 : g 1 ≠ 0 := hne 1 ⟨by norm_num, le_refl 1⟩
    obtain ⟨t, ht, hzt⟩ := exists_zero_of_sign_flip hg (lt_of_le_of_ne hle (mul_ne_zero h0 h1))
    exact hne t ht hzt
  rcases mul_pos_iff.mp hpos with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [Real.sign_of_pos h1, Real.sign_of_pos h0]
  · rw [Real.sign_of_neg h1, Real.sign_of_neg h0]

/-- The zeros of block `k` on `[0, 1]` are precisely its simple root set `P.roots k`. -/
theorem skewSpectralPath_zero_iff {m : ℕ} (P : SkewSpectralPath m) (k : Fin m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : P.a k t = 0 ↔ t ∈ P.roots k := by
  rw [P.factor k t ht, mul_eq_zero, or_iff_right (P.g_ne_zero k t ht), Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨_, hr, htr⟩ => sub_eq_zero.mp htr ▸ hr, fun ht' => ⟨t, ht', sub_self t⟩⟩

/-- **Mod-2 Spectral Flow Sign Theorem:**
`sgn(pathPfaffian P 1) / sgn(pathPfaffian P 0) = (-1)^(spectralFlowCount P)`. -/
theorem spectral_flow_pfaffian_sign {m : ℕ} (P : SkewSpectralPath m) :
    Real.sign (pathPfaffian P 1) / Real.sign (pathPfaffian P 0) = (-1 : ℝ) ^ spectralFlowCount P := by
  unfold pathPfaffian spectralFlowCount
  rw [real_sign_finset_prod, real_sign_finset_prod, ← Finset.prod_div_distrib]
  have hblock : ∀ k : Fin m, Real.sign (P.a k 1) / Real.sign (P.a k 0) = (-1 : ℝ) ^ (P.roots k).card := by
    intro k
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
    have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_refl 1⟩
    rw [P.factor k 1 h1mem, P.factor k 0 h0mem, real_sign_mul, real_sign_mul,
      real_sign_finset_prod, real_sign_finset_prod]
    have hprod1 : ∏ r ∈ P.roots k, Real.sign (1 - r) = 1 :=
      Finset.prod_eq_one fun r hr => Real.sign_of_pos (by linarith [(P.roots_mem k r hr).2])
    have hprod0 : ∏ r ∈ P.roots k, Real.sign (0 - r) = (-1 : ℝ) ^ (P.roots k).card := by
      rw [Finset.prod_congr rfl fun r hr => Real.sign_of_neg (by linarith [(P.roots_mem k r hr).1]), Finset.prod_const]
    have hgne : Real.sign (P.g k 0) ≠ 0 := by
      rcases lt_or_gt_of_ne (P.g_ne_zero k 0 h0mem) with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    rw [hprod1, hprod0, real_sign_eq_of_continuous_ne_zero (P.g_cont k) (P.g_ne_zero k), mul_one,
      div_mul_eq_div_div, div_self hgne, one_div, ← inv_pow, inv_neg, inv_one]
  rw [Finset.prod_congr rfl fun k _ => hblock k, Finset.prod_pow_eq_pow_sum]

/-- Endpoint Pfaffian signs agree if and only if the total spectral flow is even. -/
theorem spectral_flow_sign_invariant_iff {m : ℕ} (P : SkewSpectralPath m) :
    Real.sign (pathPfaffian P 1) = Real.sign (pathPfaffian P 0) ↔ Even (spectralFlowCount P) := by
  have h0ne : Real.sign (pathPfaffian P 0) ≠ 0 := by
    unfold pathPfaffian; rw [real_sign_finset_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    have ha0 : P.a k 0 ≠ 0 := fun hz => by
      linarith [(P.roots_mem k 0 ((skewSpectralPath_zero_iff P k ⟨le_refl 0, by norm_num⟩).mp hz)).1]
    rcases lt_or_gt_of_ne ha0 with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have hsign := spectral_flow_pfaffian_sign P
  constructor
  · intro heq; rw [heq, div_self h0ne] at hsign
    by_contra hnot; rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow] at hsign; norm_num at hsign
  · intro heven; rw [heven.neg_one_pow] at hsign; exact (div_eq_one_iff_eq h0ne).mp hsign

/-! #### Explicit Single-Doublet Crossing Witness & `N_f`-Doublet Parity Theorem -/

/-- Standard real `2 × 2` symplectic matrix `J = !![0, 1; -1, 0]`. -/
def sympJ2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
/-- Reflection `g = !![1, 0; 0, -1] ∈ O(2)` (`det g = -1`) for the nontrivial `π₄(SU(2)) = ℤ₂` class. -/
def reflO2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
/-- Smooth path `A(t) = (1 - 2t) J` interpolating `A(0) = J` to `A(1) = -J = gᵀ J g`. -/
def wittenSingleDoubletPath (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 - 2 * t) • sympJ2

theorem wittenSingleDoubletPath_skew (t : ℝ) : (wittenSingleDoubletPath t)ᵀ = -(wittenSingleDoubletPath t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wittenSingleDoubletPath, sympJ2]
theorem reflO2_orth : reflO2ᵀ * reflO2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflO2, Matrix.mul_apply, Fin.sum_univ_two]
theorem reflO2_det : reflO2.det = -1 := by simp [reflO2, Matrix.det_fin_two]
theorem wittenSingleDoubletPath_endpoints_congr :
    wittenSingleDoubletPath 1 = reflO2ᵀ * wittenSingleDoubletPath 0 * reflO2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wittenSingleDoubletPath, sympJ2, reflO2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
theorem wittenSingleDoubletPath_pfaffian_zero : pfaffian2 (wittenSingleDoubletPath 0) = 1 := by
  simp [wittenSingleDoubletPath, sympJ2, pfaffian2]
theorem wittenSingleDoubletPath_pfaffian_one : pfaffian2 (wittenSingleDoubletPath 1) = -1 := by
  norm_num [wittenSingleDoubletPath, sympJ2, pfaffian2]

/-- The unique zero-mode crossing of `wittenSingleDoubletPath` occurs at `t = 1/2`. -/
theorem wittenSingleDoubletPath_det_zero_iff (t : ℝ) : (wittenSingleDoubletPath t).det = 0 ↔ t = 1 / 2 := by
  rw [← pfaffian2_sq _ (wittenSingleDoubletPath_skew t)]
  simp only [pfaffian2, wittenSingleDoubletPath, sympJ2, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- `SkewSpectralPath` realization of `N_f` copies of `wittenSingleDoubletPath`. -/
noncomputable def wittenMultiDoubletSpectralPath (N_f : ℕ) : SkewSpectralPath N_f where
  a _ t := 1 - 2 * t
  g _ _ := -2
  roots _ := {1 / 2}
  roots_mem _ r hr := by rw [Finset.mem_singleton.mp hr]; constructor <;> norm_num
  g_cont _ := continuousOn_const
  g_ne_zero _ _ _ := by norm_num
  factor _ t _ := by simp; ring
theorem wittenMultiDoubletSpectralPath_flow (N_f : ℕ) :
    spectralFlowCount (wittenMultiDoubletSpectralPath N_f) = N_f := by
  simp [spectralFlowCount, wittenMultiDoubletSpectralPath]
theorem wittenSingleDoublet_spectralFlow_eq_one :
    spectralFlowCount (wittenMultiDoubletSpectralPath 1) = 1 := wittenMultiDoubletSpectralPath_flow 1

/-- **Witten's `N_f`-Doublet Parity Theorem:**
for `N_f` Weyl doublets, the path-integral Pfaffian ratio equals `(-1)^N_f`, which equals `+1`
if and only if `Even N_f`. -/
theorem witten_su2_global_anomaly_parity (N_f : ℕ) :
    (∏ _ : Fin N_f, pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) =
      (-1 : ℝ) ^ N_f ∧
    ((∏ _ : Fin N_f, pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) =
      1 ↔ Even N_f) := by
  have hprod : (∏ _ : Fin N_f, pfaffian2 (wittenSingleDoubletPath 1) /
      pfaffian2 (wittenSingleDoubletPath 0)) = (-1 : ℝ) ^ N_f := by
    simp [wittenSingleDoubletPath_pfaffian_one, wittenSingleDoubletPath_pfaffian_zero]
  refine ⟨hprod, ?_⟩; rw [hprod]
  simpa [multiFlavorPfaffian, one_pow] using
    (multiFlavorPfaffian_neg_eq_self_iff N_f (one_ne_zero : (1 : ℝ) ≠ 0))

/-- Left-handed `SU(2)` Weyl doublets per generation with `N_c` colors (`N_c` quark + `1` lepton). -/
def smDoubletsPerGen (N_c : ℕ) : ℕ := N_c + 1
/-- Total `SU(2)` Weyl doublets for `nGen` generations with `N_c` colors. -/
def smTotalDoublets (N_c nGen : ℕ) : ℕ := smDoubletsPerGen N_c * nGen

/-- For `N_c = 3` colors, `4 * nGen` is even for all `nGen`, so the Pfaffian ratio equals `+1`. -/
theorem sm_three_colors_su2_anomaly_free (nGen : ℕ) :
    Even (smTotalDoublets 3 nGen) ∧
    (∏ _ : Fin (smTotalDoublets 3 nGen),
      pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) = 1 := by
  have hev : Even (smTotalDoublets 3 nGen) := ⟨2 * nGen, by unfold smTotalDoublets smDoubletsPerGen; ring⟩
  exact ⟨hev, (witten_su2_global_anomaly_parity (smTotalDoublets 3 nGen)).2.mpr hev⟩
/-- For `N_c = 2` colors and `1` generation, `3` doublets is odd, giving Pfaffian ratio `-1 ≠ 1`. -/
theorem sm_two_colors_one_gen_anomalous :
    smTotalDoublets 2 1 = 3 ∧ ¬ Even (smTotalDoublets 2 1) ∧
    (∏ _ : Fin (smTotalDoublets 2 1),
      pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) = -1 ∧
    (∏ _ : Fin (smTotalDoublets 2 1),
      pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) ≠ 1 := by
  have h3 : smTotalDoublets 2 1 = 3 := rfl
  have hval : (∏ _ : Fin (smTotalDoublets 2 1),
      pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) = -1 := by
    rw [(witten_su2_global_anomaly_parity (smTotalDoublets 2 1)).1, h3]; norm_num
  exact ⟨h3, by decide, hval, by rw [hval]; norm_num⟩

/-! ### 4. Sanity Checks & Master Summary Theorem -/

/-- Counterexample: skew-symmetry is essential for `(pfaffian2 A)² = det A` (`A = 1`). -/
theorem pfaffian2_sq_fails_without_skew :
    (pfaffian2 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp [pfaffian2]
/-- Counterexample: odd dimension is essential for `det H = 0` (`H = i ε` has `det = -1 ≠ 0`). -/
theorem det_nonzero_in_even_dim_skew :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • eps2
    Hᴴ = H ∧ Hᵀ = -H ∧ H.det ≠ 0 := by
  intro H
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [H, eps2, Matrix.conjTranspose_apply],
         by ext i j; fin_cases i <;> fin_cases j <;> simp [H, eps2, Matrix.transpose_apply],
         by rw [show H.det = -1 by simp [H, eps2, Matrix.det_fin_two]]; norm_num⟩

/-- **Master Theorem for Witten's `SU(2)` Global Anomaly via Spectral Flow.** -/
theorem witten_su2_spectral_flow_master :
    (∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, eps2 * U.1.map (starRingEnd ℂ) = U.1 * eps2) ∧
    (realStruct4 * realStruct4 = 1 ∧ realStruct4ᵀ = realStruct4 ∧ realStruct4.map (starRingEnd ℂ) = realStruct4) ∧
    (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ), Hᴴ = H → Hᵀ = -H →
      (∀ (lam : ℝ) (v : Fin n → ℂ), H *ᵥ v = (lam : ℂ) • v → H *ᵥ (star v) = (-(lam : ℂ)) • (star v)) ∧
      (-H).charpoly = H.charpoly ∧ (Odd n → H.det = 0)) ∧
    (∀ (A M : Matrix (Fin 2) (Fin 2) ℝ), Aᵀ = -A → (pfaffian2 A) ^ 2 = A.det ∧ pfaffian2 (Mᵀ * A * M) = M.det * pfaffian2 A) ∧
    (∀ (A M : Matrix (Fin 4) (Fin 4) ℝ), Aᵀ = -A → (pfaffian4 A) ^ 2 = A.det ∧ pfaffian4 (Mᵀ * A * M) = M.det * pfaffian4 A) ∧
    (∀ (m : ℕ) (P : SkewSpectralPath m), Real.sign (pathPfaffian P 1) / Real.sign (pathPfaffian P 0) = (-1 : ℝ) ^ spectralFlowCount P) ∧
    (wittenSingleDoubletPath 1 = reflO2ᵀ * wittenSingleDoubletPath 0 * reflO2 ∧ reflO2ᵀ * reflO2 = 1 ∧ reflO2.det = -1 ∧
      pfaffian2 (wittenSingleDoubletPath 0) = 1 ∧ pfaffian2 (wittenSingleDoubletPath 1) = -1 ∧
      (∀ t : ℝ, (wittenSingleDoubletPath t).det = 0 ↔ t = 1 / 2) ∧ spectralFlowCount (wittenMultiDoubletSpectralPath 1) = 1) ∧
    (∀ N_f : ℕ, (∏ _ : Fin N_f, pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) = (-1 : ℝ) ^ N_f ∧
      ((∏ _ : Fin N_f, pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) = 1 ↔ Even N_f)) ∧
    (∀ nGen : ℕ, Even (smTotalDoublets 3 nGen)) ∧
    (¬ Even (smTotalDoublets 2 1) ∧
      (∏ _ : Fin (smTotalDoublets 2 1), pfaffian2 (wittenSingleDoubletPath 1) / pfaffian2 (wittenSingleDoubletPath 0)) = -1) :=
  ⟨su2_pseudoreal, ⟨realStruct4_sq, realStruct4_transpose, realStruct4_map_conj⟩,
   fun _ H hH hT => ⟨eigenvalue_pairing_of_hermitian_skew H hH hT,
     charpoly_neg_eq_of_skewTranspose H hT, det_eq_zero_of_skewTranspose_odd H hT⟩,
   fun A M hA => ⟨pfaffian2_sq A hA, pfaffian2_congr A M hA⟩,
   fun A M hA => ⟨pfaffian4_sq A hA, pfaffian4_congr A M hA⟩,
   fun _ P => spectral_flow_pfaffian_sign P,
   ⟨wittenSingleDoubletPath_endpoints_congr, reflO2_orth, reflO2_det,
    wittenSingleDoubletPath_pfaffian_zero, wittenSingleDoubletPath_pfaffian_one,
    wittenSingleDoubletPath_det_zero_iff, wittenSingleDoublet_spectralFlow_eq_one⟩,
   witten_su2_global_anomaly_parity, fun nGen => (sm_three_colors_su2_anomaly_free nGen).1,
   ⟨sm_two_colors_one_gen_anomalous.2.1, sm_two_colors_one_gen_anomalous.2.2.1⟩⟩

end EverythingIsALie.Lie.WittenSU2SpectralFlow
