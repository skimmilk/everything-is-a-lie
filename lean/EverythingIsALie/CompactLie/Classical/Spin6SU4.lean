/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.GroupCharacters
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Compact Lie Group Double Cover `Spin(6) = SU(4) → SO(6)`

Constructs `spin6ToSO6 : SU(4) →* SO(6)` via `A ↦ U A Uᵀ` on the 6-dimensional Hodge-self-dual
real subspace of `Λ²(ℂ⁴) ≅ ℂ⁶`, proves `det(Λ² M) = (det M)³` for all `M ∈ M₄(ℂ)` via
diagonal-and-transvection induction, and establishes the exact `ℤ₂` kernel, the `ℤ₄ → ℤ₂` center
map `i · I₄ ↦ -I₆`, and the compact character identity
`χ₆(spin6ToSO6 U) = ((Tr U)² - Tr(U²)) / 2 = χ_{Λ²(4)}(U)`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Mat6C := Matrix (Fin 6) (Fin 6) ℂ
private abbrev Mat6R := Matrix (Fin 6) (Fin 6) ℝ

/-! ### 1. Compact `SO(6)` and Central Elements of `SU(4)` and `SO(6)` -/

/-- Compact special orthogonal group `SO(6) = {O ∈ O(6) | det O = 1}`. -/
abbrev CompactSO6 := {O : Matrix.orthogonalGroup (Fin 6) ℝ // O.1.det = 1}

instance (priority := low) instGroupCompactSO6 : Group CompactSO6 where
  one := ⟨1, Matrix.det_one⟩
  mul O₁ O₂ := ⟨O₁.1 * O₂.1, by simp [Matrix.det_mul, O₁.2, O₂.2]⟩
  inv O := ⟨O.1⁻¹, by change O.1.1ᵀ.det = 1; rw [Matrix.det_transpose, O.2]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

/-- The central involution `-I₄ ∈ SU(4)`. -/
def su4NegOne : CompactSU 4 :=
  ⟨(-1 : Mat4), ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), by simp [Matrix.det_neg]; norm_num⟩⟩
/-- The order-4 generator `i · I₄ ∈ Z(SU(4))`. -/
def su4CenterI : CompactSU 4 :=
  ⟨Complex.I • (1 : Mat4), ⟨Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, star_smul, star_one, Matrix.smul_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_I]
    by_cases h : i = j <;> simp [h, Complex.I_mul_I]),
    by change (Complex.I • (1 : Mat4)).det = 1; simp [pow_succ]⟩⟩
/-- The central involution `-I₆ ∈ SO(6)`. -/
def so6NegOne : CompactSO6 :=
  ⟨⟨(-1 : Mat6R), by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩, by simp [Matrix.det_neg]; norm_num⟩

theorem su4NegOne_ne_one : su4NegOne ≠ 1 := fun h => by
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp [su4NegOne] at h00; norm_num at h00
theorem su4NegOne_sq : su4NegOne * su4NegOne = 1 := by ext i j; simp [su4NegOne]
theorem su4CenterI_sq : su4CenterI ^ 2 = su4NegOne := by
  rw [sq]; ext i j
  change ((Complex.I • (1 : Mat4)) * (Complex.I • (1 : Mat4))) i j = (-1 : Mat4) i j
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.I_mul_I]; simp
theorem su4CenterI_pow_four : su4CenterI ^ 4 = 1 := by
  rw [show su4CenterI ^ 4 = su4CenterI ^ 2 * su4CenterI ^ 2 by rw [← pow_add],
    su4CenterI_sq, su4NegOne_sq]
theorem su4CenterI_center (U : CompactSU 4) : su4CenterI * U = U * su4CenterI := by
  ext i j; change ((Complex.I • (1 : Mat4)) * U.1) i j = (U.1 * (Complex.I • (1 : Mat4))) i j; simp
theorem so6NegOne_ne_one : so6NegOne ≠ 1 := fun h => by
  have h00 := congrFun (congrFun (congrArg (fun O : CompactSO6 => O.1.1) h) 0) 0
  change (-1 : Mat6R) 0 0 = (1 : Mat6R) 0 0 at h00; simp at h00; norm_num at h00
theorem so6NegOne_sq : so6NegOne ^ 2 = 1 := by
  rw [sq]; apply Subtype.ext; apply Subtype.ext; change (-1 : Mat6R) * (-1 : Mat6R) = 1; simp

/-! ### 2. Hodge-Self-Dual Real Subspace of `Λ²(ℂ⁴)` and Pfaffian Invariance -/

/-- Explicit `ℝ`-linear embedding of `ℝ⁶` onto the Hodge-self-dual subspace of complex `4 × 4`
skew-symmetric matrices (`A₂₃ = conj A₀₁`, `A₃₁ = conj A₀₂`, `A₁₂ = conj A₀₃`). -/
def skew4Mat (x : Fin 6 → ℝ) : Mat4 :=
  ![![0, (x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I, (x 4 : ℂ) + (x 5 : ℂ) * Complex.I],
    ![-((x 0 : ℂ) + (x 1 : ℂ) * Complex.I), 0, (x 4 : ℂ) - (x 5 : ℂ) * Complex.I, -((x 2 : ℂ) - (x 3 : ℂ) * Complex.I)],
    ![-((x 2 : ℂ) + (x 3 : ℂ) * Complex.I), -((x 4 : ℂ) - (x 5 : ℂ) * Complex.I), 0, (x 0 : ℂ) - (x 1 : ℂ) * Complex.I],
    ![-((x 4 : ℂ) + (x 5 : ℂ) * Complex.I), (x 2 : ℂ) - (x 3 : ℂ) * Complex.I, -((x 0 : ℂ) - (x 1 : ℂ) * Complex.I), 0]]

/-- Coordinate extraction inverse to `skew4Mat` on Hodge-self-dual skew-symmetric matrices. -/
def unskew4 (A : Mat4) : Fin 6 → ℝ := ![(A 0 1).re, (A 0 1).im, (A 0 2).re, (A 0 2).im, (A 0 3).re, (A 0 3).im]
/-- Pfaffian of a `4 × 4` skew-symmetric complex matrix. -/
def pfaff4 (A : Mat4) : ℂ := A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2
/-- Polarized symmetric bilinear Pfaffian form on `4 × 4` complex matrices. -/
noncomputable def pfBilin4 (A B : Mat4) : ℂ :=
  (1 / 2 : ℂ) * (A 0 1 * B 2 3 + A 2 3 * B 0 1 - A 0 2 * B 1 3 - A 1 3 * B 0 2 + A 0 3 * B 1 2 + A 1 2 * B 0 3)

lemma skew4Mat_transpose (x : Fin 6 → ℝ) : (skew4Mat x)ᵀ = -(skew4Mat x) := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply]; fin_cases i <;> fin_cases j <;> simp [skew4Mat]
lemma skew4Mat_add (x y : Fin 6 → ℝ) : skew4Mat (x + y) = skew4Mat x + skew4Mat y := by
  ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [skew4Mat] <;> ring
lemma skew4Mat_smul (r : ℝ) (x : Fin 6 → ℝ) : skew4Mat (r • x) = (r : ℂ) • skew4Mat x := by
  ext i j; rw [Matrix.smul_apply]; fin_cases i <;> fin_cases j <;> simp [skew4Mat] <;> ring
lemma unskew4_skew4Mat (x : Fin 6 → ℝ) : unskew4 (skew4Mat x) = x := by
  funext i; fin_cases i <;> simp [unskew4, skew4Mat]
lemma unskew4_add (A B : Mat4) : unskew4 (A + B) = unskew4 A + unskew4 B := by
  funext i; fin_cases i <;> simp [unskew4]
lemma unskew4_smul (r : ℝ) (A : Mat4) : unskew4 ((r : ℂ) • A) = r • unskew4 A := by
  funext i; fin_cases i <;> simp [unskew4]

private lemma skew_diag_zero (A : Mat4) (hA : Aᵀ = -A) (i : Fin 4) : A i i = 0 := by
  have h : A i i = -A i i := by simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) i
  exact (mul_eq_zero.mp (show (2 : ℂ) * A i i = 0 by linear_combination h)).resolve_left (by norm_num)

private lemma trace_conjTranspose_skew (A B : Mat4) (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    (1 / 4 : ℂ) * (Aᴴ * B).trace =
      (1 / 2 : ℂ) * (star (A 0 1) * B 0 1 + star (A 2 3) * B 2 3 +
        star (A 0 2) * B 0 2 + star (A 1 3) * B 1 3 +
        star (A 0 3) * B 0 3 + star (A 1 2) * B 1 2) := by
  have hAt : ∀ i j, A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  have hBt : ∀ i j, B j i = -B i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hB i) j
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_four, skew_diag_zero A hA, hAt 0 1, hAt 0 2, hAt 0 3, hAt 1 2, hAt 1 3, hAt 2 3,
    hBt 0 1, hBt 0 2, hBt 0 3, hBt 1 2, hBt 1 3, hBt 2 3, star_zero, star_neg]; ring

/-- Exact Pfaffian formula on the Hodge-self-dual subspace: `Pf(skew4Mat x) = ∑ i, x_i²`. -/
theorem pfaff4_skew4Mat (x : Fin 6 → ℝ) :
    pfaff4 (skew4Mat x) = ((∑ i : Fin 6, (x i) ^ 2 : ℝ) : ℂ) := by
  simp only [pfaff4, skew4Mat, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_add, Complex.ofReal_pow]
  linear_combination -((x 1 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2 + (x 5 : ℂ) ^ 2) * Complex.I_sq

/-- Exact Euclidean inner product via Hermitian trace: `(1/4) Tr(A(x)ᴴ A(y)) = x · y`. -/
theorem trace_conjTranspose_skew4Mat (x y : Fin 6 → ℝ) :
    (1 / 4 : ℂ) * ((skew4Mat x)ᴴ * skew4Mat y).trace = ((dotProduct x y : ℝ) : ℂ) := by
  rw [trace_conjTranspose_skew _ _ (skew4Mat_transpose x) (skew4Mat_transpose y)]
  simp only [Fin.sum_univ_six, dotProduct, skew4Mat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.star_def, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -((x 1 : ℂ) * (y 1 : ℂ) + (x 3 : ℂ) * (y 3 : ℂ) +
    (x 5 : ℂ) * (y 5 : ℂ)) * Complex.I_sq

private lemma pfBilin4_eq_trace_skew4Mat (x : Fin 6 → ℝ) (B : Mat4) (hB : Bᵀ = -B) :
    pfBilin4 (skew4Mat x) B = (1 / 4 : ℂ) * ((skew4Mat x)ᴴ * B).trace := by
  rw [trace_conjTranspose_skew _ _ (skew4Mat_transpose x) hB]
  simp only [pfBilin4, skew4Mat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.star_def, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private def skewPair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
private def elemSkew (a b : Fin 4) : Mat4 := Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)
private lemma elemSkew_transpose (a b : Fin 4) : (elemSkew a b)ᵀ = -elemSkew a b := by
  ext i j; simp [elemSkew, Matrix.single_apply, and_comm]

private lemma skew4Mat_unskew4_of_pfBilin (A : Mat4) (hA : Aᵀ = -A)
    (hpf : ∀ B : Mat4, Bᵀ = -B → pfBilin4 A B = (1 / 4 : ℂ) * (Aᴴ * B).trace) :
    skew4Mat (unskew4 A) = A := by
  have hAt : ∀ i j, A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  have hE : ∀ a b : Fin 4, pfBilin4 A (elemSkew a b) =
      (1 / 2 : ℂ) * (star (A 0 1) * elemSkew a b 0 1 + star (A 2 3) * elemSkew a b 2 3 +
        star (A 0 2) * elemSkew a b 0 2 + star (A 1 3) * elemSkew a b 1 3 +
        star (A 0 3) * elemSkew a b 0 3 + star (A 1 2) * elemSkew a b 1 2) := fun a b => by
    rw [hpf _ (elemSkew_transpose a b), trace_conjTranspose_skew _ _ hA (elemSkew_transpose a b)]
  have h01 : A 2 3 = star (A 0 1) := by have h := hE 0 1; simp [pfBilin4, elemSkew] at h; exact h
  have h02 : A 1 3 = -star (A 0 2) := by
    have h := hE 0 2; simp [pfBilin4, elemSkew] at h; rw [Complex.star_def]; linear_combination -2 * h
  have h03 : A 1 2 = star (A 0 3) := by have h := hE 0 3; simp [pfBilin4, elemSkew] at h; exact h
  have hconj : ∀ z : ℂ, (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z := fun z => by
    apply Complex.ext <;> simp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [skew4Mat, unskew4, Complex.re_add_im, hconj, skew_diag_zero A hA, h01, h02, h03,
      hAt 0 1, hAt 0 2, hAt 0 3, hAt 1 2, hAt 1 3, hAt 2 3]

private lemma mul_elemSkew_apply (M : Mat4) (a b i j : Fin 4) :
    (M * elemSkew a b) i j = (if b = j then M i a else 0) - (if a = j then M i b else 0) := by
  rw [elemSkew, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp [Matrix.single_apply, mul_ite, ite_and, Finset.sum_ite_eq]
private lemma elemSkew_mul_apply (M : Mat4) (a b i j : Fin 4) :
    (elemSkew a b * M) i j = (if a = i then M b j else 0) - (if b = i then M a j else 0) := by
  rw [elemSkew, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp [Matrix.single_apply, ite_mul, ite_and, Finset.sum_ite_eq]
private lemma mul_elemSkew_mul_transpose (M : Mat4) (a b i j : Fin 4) :
    (M * elemSkew a b * Mᵀ) i j = M i a * M j b - M i b * M j a := by
  rw [Matrix.mul_apply]; simp_rw [mul_elemSkew_apply, Matrix.transpose_apply]
  simp [sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]

private lemma pfBilin4_elemSkew_conj (M : Mat4) (a b c d : Fin 4) :
    pfBilin4 (M * elemSkew a b * Mᵀ) (M * elemSkew c d * Mᵀ) =
      M.det * pfBilin4 (elemSkew a b) (elemSkew c d) := by
  let colMat : Mat4 → Mat4 := fun N => Matrix.of fun i j => N i (![a, b, c, d] j)
  have hlap : ∀ N : Mat4,
      (2 : ℂ) * pfBilin4 (N * elemSkew a b * Nᵀ) (N * elemSkew c d * Nᵀ) = (colMat N).det := by
    intro N; rw [Matrix.det_succ_row_zero]
    simp [pfBilin4, mul_elemSkew_mul_transpose, Fin.sum_univ_four, Matrix.det_fin_three,
      Fin.succAbove, colMat]; ring
  have hfac : colMat M = M * colMat 1 := by
    ext i j; simp [colMat, Matrix.mul_apply, Matrix.one_apply]
  have h1 := hlap 1; simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h1
  have hM := hlap M; rw [hfac, Matrix.det_mul, ← h1] at hM
  linear_combination (1 / 2 : ℂ) * hM

private lemma skew_eq_sum_elemSkew (A : Mat4) (hA : Aᵀ = -A) :
    A = ∑ k : Fin 6, A (skewPair k).1 (skewPair k).2 • elemSkew (skewPair k).1 (skewPair k).2 := by
  have hAt : ∀ i j, A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_six, skewPair, elemSkew, skew_diag_zero A hA,
      hAt 0 1, hAt 0 2, hAt 0 3, hAt 1 2, hAt 1 3, hAt 2 3]

private lemma pfBilin4_symm (A B : Mat4) : pfBilin4 A B = pfBilin4 B A := by simp [pfBilin4]; ring

private lemma pfBilin4_sum_left {ι : Type*} (s : Finset ι) (f : ι → Mat4) (B : Mat4) :
    pfBilin4 (∑ i ∈ s, f i) B = ∑ i ∈ s, pfBilin4 (f i) B := by
  classical
  induction s using Finset.induction with
  | empty => simp [pfBilin4]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [pfBilin4]; ring

/-- Polarized Pfaffian covariance: `pfBilin4 (M A Mᵀ) (M B Mᵀ) = det(M) · pfBilin4 A B`. -/
theorem pfBilin4_conj (M A B : Mat4) (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    pfBilin4 (M * A * Mᵀ) (M * B * Mᵀ) = M.det * pfBilin4 A B := by
  have hsr : ∀ (s : Finset (Fin 6)) (X : Mat4) (f : Fin 6 → Mat4),
      pfBilin4 X (∑ i ∈ s, f i) = ∑ i ∈ s, pfBilin4 X (f i) := fun s X f => by
    simp_rw [pfBilin4_symm X]; exact pfBilin4_sum_left s f X
  have hsl : ∀ c (X Y : Mat4), pfBilin4 (c • X) Y = c * pfBilin4 X Y := fun c X Y => by
    simp [pfBilin4]; ring
  have hsr' : ∀ c (X Y : Mat4), pfBilin4 X (c • Y) = c * pfBilin4 X Y := fun c X Y => by
    rw [pfBilin4_symm, hsl, pfBilin4_symm]
  conv_lhs => rw [skew_eq_sum_elemSkew A hA, skew_eq_sum_elemSkew B hB]
  conv_rhs => rw [skew_eq_sum_elemSkew A hA, skew_eq_sum_elemSkew B hB]
  simp only [Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    pfBilin4_sum_left, hsr, hsl, hsr', pfBilin4_elemSkew_conj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Exact Pfaffian covariance `Pf(M A Mᵀ) = det(M) · Pf(A)` for every `M ∈ M₄(ℂ)` and skew `A`. -/
theorem pfaff4_conj (M A : Mat4) (hA : Aᵀ = -A) : pfaff4 (M * A * Mᵀ) = M.det * pfaff4 A := by
  have h : ∀ X : Mat4, pfBilin4 X X = pfaff4 X := fun X => by simp [pfBilin4, pfaff4]; ring
  rw [← h, ← h, pfBilin4_conj M A A hA hA]

private lemma conjTranspose_conj_eq (U A : Mat4) : (U * A * Uᵀ)ᴴ = (star U)ᵀ * Aᴴ * star U := by
  have hst : (Uᵀ)ᴴ = (star U)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hst,
    Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

/-- Every `U ∈ SU(4)` preserves the Hodge-self-dual real subspace `range skew4Mat`. -/
theorem skew4Mat_invariance (U : CompactSU 4) (x : Fin 6 → ℝ) :
    skew4Mat (unskew4 (U.1 * skew4Mat x * U.1ᵀ)) = U.1 * skew4Mat x * U.1ᵀ := by
  have hUA_skew : (U.1 * skew4Mat x * U.1ᵀ)ᵀ = -(U.1 * skew4Mat x * U.1ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      skew4Mat_transpose x]; simp [Matrix.mul_assoc]
  apply skew4Mat_unskew4_of_pfBilin _ hUA_skew; intro B hB
  let B' : Mat4 := star U.1 * B * (star U.1)ᵀ
  have hB'_skew : B'ᵀ = -B' := by
    simp only [B', Matrix.transpose_mul, Matrix.transpose_transpose, hB]; simp [Matrix.mul_assoc]
  have hUstar : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2.1
  have hUdet : U.1.det = 1 := U.2.2
  have hUB' : U.1 * B' * U.1ᵀ = B := by
    calc U.1 * (star U.1 * B * (star U.1)ᵀ) * U.1ᵀ
        = (U.1 * star U.1) * B * (U.1 * star U.1)ᵀ := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = B := by rw [hUstar, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have htr : ((U.1 * skew4Mat x * U.1ᵀ)ᴴ * B).trace = ((skew4Mat x)ᴴ * B').trace := by
    rw [conjTranspose_conj_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp [B', Matrix.mul_assoc]
  calc pfBilin4 (U.1 * skew4Mat x * U.1ᵀ) B
      = pfBilin4 (U.1 * skew4Mat x * U.1ᵀ) (U.1 * B' * U.1ᵀ) := by rw [hUB']
    _ = U.1.det * pfBilin4 (skew4Mat x) B' := pfBilin4_conj U.1 _ _ (skew4Mat_transpose x) hB'_skew
    _ = (1 / 4 : ℂ) * ((skew4Mat x)ᴴ * B').trace := by
        rw [hUdet, one_mul, pfBilin4_eq_trace_skew4Mat x B' hB'_skew]
    _ = (1 / 4 : ℂ) * ((U.1 * skew4Mat x * U.1ᵀ)ᴴ * B).trace := by rw [htr]

/-! ### 3. The `Λ²` Action, `det(Λ² M) = (det M)³`, and `spin6ToSO6` -/

/-- The `6 × 6` complex matrix of `A ↦ M A Mᵀ` on `Λ²(ℂ⁴)` in the standard basis `skewPair`. -/
def antisym2Mat (M : Mat4) : Mat6C :=
  Matrix.of fun r c =>
    M (skewPair r).1 (skewPair c).1 * M (skewPair r).2 (skewPair c).2 -
    M (skewPair r).1 (skewPair c).2 * M (skewPair r).2 (skewPair c).1

private def coord6 (A : Mat4) : Fin 6 → ℂ := fun r => A (skewPair r).1 (skewPair r).2

private lemma coord6_conj (M A : Mat4) (hA : Aᵀ = -A) :
    coord6 (M * A * Mᵀ) = antisym2Mat M *ᵥ coord6 A := by
  funext r; conv_lhs => rw [skew_eq_sum_elemSkew A hA]
  simp only [coord6, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_elemSkew_mul_transpose,
    Matrix.mulVec, dotProduct, antisym2Mat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun c _ => by ring

private lemma antisym2Mat_mul (M₁ M₂ : Mat4) :
    antisym2Mat (M₁ * M₂) = antisym2Mat M₁ * antisym2Mat M₂ := by
  ext r c; let E := elemSkew (skewPair c).1 (skewPair c).2
  have hE : Eᵀ = -E := elemSkew_transpose _ _
  have hc : coord6 E = Pi.single c (1 : ℂ) := by
    funext k; fin_cases c <;> fin_cases k <;> simp [E, coord6, elemSkew, skewPair]
  have h1 := congrFun (coord6_conj (M₁ * M₂) E hE) r
  have h2 := congrFun (coord6_conj M₁ (M₂ * E * M₂ᵀ) (by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hE]
    simp [Matrix.mul_assoc])) r
  have hassoc : (M₁ * M₂) * E * (M₁ * M₂)ᵀ = M₁ * (M₂ * E * M₂ᵀ) * M₁ᵀ := by
    rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
  rw [hassoc] at h1; rw [coord6_conj M₂ E hE, Matrix.mulVec_mulVec] at h2
  have heq : (antisym2Mat (M₁ * M₂) *ᵥ Pi.single c (1 : ℂ)) r =
      ((antisym2Mat M₁ * antisym2Mat M₂) *ᵥ Pi.single c (1 : ℂ)) r := by
    rw [← hc]; exact h1.symm.trans h2
  simpa [Matrix.mulVec_single] using heq

private lemma antisym2Mat_det_diagonal (d : Fin 4 → ℂ) :
    (antisym2Mat (Matrix.diagonal d)).det = (Matrix.diagonal d).det ^ 3 := by
  have hdiag : antisym2Mat (Matrix.diagonal d) =
      Matrix.diagonal fun k : Fin 6 => d (skewPair k).1 * d (skewPair k).2 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [antisym2Mat, skewPair, Matrix.diagonal]
  rw [hdiag, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_six, Fin.prod_univ_four]
  simp only [skewPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma transvection_apply (t : Matrix.TransvectionStruct (Fin 4) ℂ) (x y : Fin 4) :
    t.toMatrix x y = (if x = y then 1 else 0) + (if t.i = x ∧ t.j = y then t.c else 0) := by
  simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.one_apply, Matrix.single_apply]

private lemma antisym2Mat_det_unitUpper (M : Mat4) (h1 : ∀ a, M a a = 1)
    (h0 : ∀ x y : Fin 4, y < x → M x y = 0) : (antisym2Mat M).det = 1 := by
  have htri : (antisym2Mat M).BlockTriangular id := by
    intro r c hrc; fin_cases r <;> fin_cases c <;> try exact absurd hrc (by decide)
    all_goals simp [antisym2Mat, skewPair, h0]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun r _ => by
    have hlt : (skewPair r).1 < (skewPair r).2 := by fin_cases r <;> decide
    simp [antisym2Mat, h1, h0 _ _ hlt]

private lemma antisym2Mat_det_transvection (t : Matrix.TransvectionStruct (Fin 4) ℂ) :
    (antisym2Mat t.toMatrix).det = 1 := by
  have h1 : ∀ a : Fin 4, t.toMatrix a a = 1 := fun a => by
    rw [transvection_apply, if_pos rfl, if_neg (by rintro ⟨rfl, h⟩; exact t.hij h.symm), add_zero]
  rcases lt_or_gt_of_ne t.hij with hij | hji
  · exact antisym2Mat_det_unitUpper t.toMatrix h1 fun x y hxy => by
      rw [transvection_apply, if_neg (ne_of_gt hxy), if_neg (by rintro ⟨rfl, rfl⟩; omega), add_zero]
  · have hT : (antisym2Mat t.toMatrix)ᵀ = antisym2Mat t.toMatrixᵀ := by
      ext r c; simp [antisym2Mat]; ring
    rw [← Matrix.det_transpose, hT]
    exact antisym2Mat_det_unitUpper t.toMatrixᵀ h1 fun x y hxy => by
      rw [Matrix.transpose_apply, transvection_apply, if_neg (ne_of_lt hxy),
        if_neg (by rintro ⟨rfl, rfl⟩; omega), add_zero]

/-- Exact determinant identity `det(Λ² M) = (det M)³` for every `4 × 4` complex matrix `M`. -/
theorem antisym2Mat_det (M : Mat4) : (antisym2Mat M).det = M.det ^ 3 := by
  refine Matrix.diagonal_transvection_induction (fun N => (antisym2Mat N).det = N.det ^ 3) M
    (fun D _ => antisym2Mat_det_diagonal D) (fun t => ?_) (fun A B hA hB => ?_)
  · rw [antisym2Mat_det_transvection t, t.det, one_pow]
  · rw [antisym2Mat_mul, Matrix.det_mul, hA, hB, Matrix.det_mul, mul_pow]

/-- Real linear action of `U ∈ SU(4)` on `ℝ⁶` induced by `A ↦ U A Uᵀ` on `range skew4Mat`. -/
def spin6Action (U : CompactSU 4) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := unskew4 (U.1 * skew4Mat x * U.1ᵀ)
  map_add' x y := by rw [skew4Mat_add, Matrix.mul_add, Matrix.add_mul, unskew4_add]
  map_smul' r x := by rw [skew4Mat_smul, Matrix.mul_smul, Matrix.smul_mul, unskew4_smul]; rfl

/-- The `6 × 6` real matrix representing `spin6Action U` in the standard basis of `ℝ⁶`. -/
noncomputable def spin6Mat (U : CompactSU 4) : Mat6R := LinearMap.toMatrix' (spin6Action U)
private lemma spin6Mat_mulVec (U : CompactSU 4) (x : Fin 6 → ℝ) :
    spin6Mat U *ᵥ x = spin6Action U x := by simp [spin6Mat]
private lemma spin6Action_dotProduct (U : CompactSU 4) (x y : Fin 6 → ℝ) :
    dotProduct (spin6Action U x) (spin6Action U y) = dotProduct x y := by
  apply Complex.ofReal_injective
  rw [← trace_conjTranspose_skew4Mat, ← trace_conjTranspose_skew4Mat]
  change (1 / 4 : ℂ) * ((skew4Mat (unskew4 (U.1 * skew4Mat x * U.1ᵀ)))ᴴ *
      skew4Mat (unskew4 (U.1 * skew4Mat y * U.1ᵀ))).trace = _
  rw [skew4Mat_invariance U x, skew4Mat_invariance U y, conjTranspose_conj_eq]
  have hstarU : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  have hUT : U.1ᵀ * (star U.1)ᵀ = 1 := by rw [← Matrix.transpose_mul, hstarU, Matrix.transpose_one]
  congr 1
  calc ((star U.1)ᵀ * (skew4Mat x)ᴴ * star U.1 * (U.1 * skew4Mat y * U.1ᵀ)).trace
      = ((star U.1)ᵀ * ((skew4Mat x)ᴴ * (star U.1 * U.1) * skew4Mat y * U.1ᵀ)).trace := by simp [Matrix.mul_assoc]
    _ = ((skew4Mat x)ᴴ * skew4Mat y * (U.1ᵀ * (star U.1)ᵀ)).trace := by
        rw [hstarU, Matrix.mul_one, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    _ = ((skew4Mat x)ᴴ * skew4Mat y).trace := by rw [hUT, Matrix.mul_one]
private lemma spin6Mat_mem_orthogonalGroup (U : CompactSU 4) :
    spin6Mat U ∈ Matrix.orthogonalGroup (Fin 6) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have hij : ((spin6Mat U)ᵀ * spin6Mat U) i j =
      dotProduct (spin6Mat U *ᵥ Pi.single i (1 : ℝ)) (spin6Mat U *ᵥ Pi.single j (1 : ℝ)) := by
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec_single]
  rw [hij, spin6Mat_mulVec, spin6Mat_mulVec, spin6Action_dotProduct]
  simp [dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]

private def hodgeBasisMat : Mat6C :=
  ![![1, Complex.I, 0, 0, 0, 0], ![0, 0, 1, Complex.I, 0, 0], ![0, 0, 0, 0, 1, Complex.I],
    ![0, 0, 0, 0, 1, -Complex.I], ![0, 0, -1, Complex.I, 0, 0], ![1, -Complex.I, 0, 0, 0, 0]]
private noncomputable def hodgeBasisMatInv : Mat6C :=
  ![![(1 / 2 : ℂ), 0, 0, 0, 0, (1 / 2 : ℂ)], ![-(Complex.I / 2), 0, 0, 0, 0, Complex.I / 2],
    ![0, (1 / 2 : ℂ), 0, 0, -(1 / 2 : ℂ), 0], ![0, -(Complex.I / 2), 0, 0, -(Complex.I / 2), 0],
    ![0, 0, (1 / 2 : ℂ), (1 / 2 : ℂ), 0, 0], ![0, 0, -(Complex.I / 2), Complex.I / 2, 0, 0]]

private lemma hodgeBasisMat_mul_inv : hodgeBasisMat * hodgeBasisMatInv = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    (simp [hodgeBasisMat, hodgeBasisMatInv, ← mul_div_assoc, Complex.I_mul_I]; try norm_num)
private lemma hodgeBasisMatInv_mul : hodgeBasisMatInv * hodgeBasisMat = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    (simp [hodgeBasisMat, hodgeBasisMatInv, div_mul_eq_mul_div, Complex.I_mul_I]; try norm_num)
private lemma coord6_skew4Mat (x : Fin 6 → ℝ) :
    coord6 (skew4Mat x) = hodgeBasisMat *ᵥ fun k => (x k : ℂ) := by
  funext r; fin_cases r <;>
    simp [coord6, skewPair, skew4Mat, hodgeBasisMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

private lemma antisym2Mat_conj_spin6Mat (U : CompactSU 4) :
    (spin6Mat U).map Complex.ofReal = hodgeBasisMatInv * antisym2Mat U.1 * hodgeBasisMat := by
  have hcomm : antisym2Mat U.1 * hodgeBasisMat = hodgeBasisMat * (spin6Mat U).map Complex.ofReal := by
    ext r k
    have hcol : ∀ i : Fin 6, hodgeBasisMat i k = coord6 (skew4Mat (Pi.single k (1 : ℝ))) i := fun i => by
      rw [coord6_skew4Mat]; simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite Complex.ofReal]
    have hlhs : (antisym2Mat U.1 * hodgeBasisMat) r k =
        coord6 (U.1 * skew4Mat (Pi.single k (1 : ℝ)) * U.1ᵀ) r := by
      rw [coord6_conj U.1 _ (skew4Mat_transpose _)]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol]
    rw [hlhs, ← skew4Mat_invariance U (Pi.single k 1), coord6_skew4Mat]
    have hact : ∀ i : Fin 6,
        unskew4 (U.1 * skew4Mat (Pi.single k (1 : ℝ)) * U.1ᵀ) i = spin6Mat U i k := fun i => by
      simpa [spin6Action, Matrix.mulVec_single] using (congrFun (spin6Mat_mulVec U (Pi.single k 1)) i).symm
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hact]
  calc (spin6Mat U).map Complex.ofReal
      = (hodgeBasisMatInv * hodgeBasisMat) * (spin6Mat U).map Complex.ofReal := by
        rw [hodgeBasisMatInv_mul, Matrix.one_mul]
    _ = hodgeBasisMatInv * antisym2Mat U.1 * hodgeBasisMat := by
        rw [Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]

private lemma spin6Mat_det (U : CompactSU 4) : (spin6Mat U).det = 1 := by
  apply Complex.ofReal_injective; have hUdet : U.1.det = 1 := U.2.2
  have hmap : ((spin6Mat U).det : ℂ) = ((spin6Mat U).map Complex.ofReal).det :=
    Complex.ofRealHom.map_det (spin6Mat U)
  rw [hmap, antisym2Mat_conj_spin6Mat, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, hodgeBasisMatInv_mul, Matrix.det_one, one_mul, antisym2Mat_det, hUdet,
    one_pow, Complex.ofReal_one]
private lemma spin6Mat_one : spin6Mat 1 = 1 := by
  ext i j; simpa [spin6Action, unskew4_skew4Mat, Matrix.mulVec_single, Pi.single_apply,
    Matrix.one_apply, eq_comm] using congrFun (spin6Mat_mulVec 1 (Pi.single j (1 : ℝ))) i
private lemma spin6Mat_mul (U V : CompactSU 4) : spin6Mat (U * V) = spin6Mat U * spin6Mat V := by
  ext i j; have h1 := congrFun (spin6Mat_mulVec (U * V) (Pi.single j (1 : ℝ))) i
  have hact : spin6Action (U * V) (Pi.single j (1 : ℝ)) =
      spin6Action U (spin6Action V (Pi.single j (1 : ℝ))) := by
    change unskew4 ((U.1 * V.1) * skew4Mat (Pi.single j 1) * (U.1 * V.1)ᵀ) =
      unskew4 (U.1 * skew4Mat (unskew4 (V.1 * skew4Mat (Pi.single j 1) * V.1ᵀ)) * U.1ᵀ)
    rw [skew4Mat_invariance V, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
  rw [hact, ← spin6Mat_mulVec U, ← spin6Mat_mulVec V, Matrix.mulVec_mulVec] at h1
  simpa [Matrix.mulVec_single] using h1

/-- The compact Lie group double cover `Spin(6) = SU(4) → SO(6)`. -/
noncomputable def spin6ToSO6 : CompactSU 4 →* CompactSO6 where
  toFun U := ⟨⟨spin6Mat U, spin6Mat_mem_orthogonalGroup U⟩, spin6Mat_det U⟩
  map_one' := Subtype.ext (Subtype.ext spin6Mat_one)
  map_mul' U V := Subtype.ext (Subtype.ext (spin6Mat_mul U V))

/-! ### 4. Double-Cover Kernel, Center Map `ℤ₄ → ℤ₂`, and Exact Character Identity -/

/-- Exact double-cover kernel `ℤ₂`: `spin6ToSO6 U = 1 ↔ U = 1 ∨ U = -I₄`. -/
theorem spin6ToSO6_ker_iff (U : CompactSU 4) :
    spin6ToSO6 U = 1 ↔ U = 1 ∨ U = su4NegOne := by
  constructor
  · intro h
    have hmat : spin6Mat U = 1 := congrArg (fun O : CompactSO6 => O.1.1) h
    have hanti : antisym2Mat U.1 = 1 := by
      have hc := antisym2Mat_conj_spin6Mat U
      rw [hmat, show (1 : Mat6R).map Complex.ofReal = 1 from by
        ext i j; simp [Matrix.one_apply, apply_ite Complex.ofReal]] at hc
      calc antisym2Mat U.1 = hodgeBasisMat * (hodgeBasisMatInv * antisym2Mat U.1 * hodgeBasisMat) *
            hodgeBasisMatInv := by
              simp only [← Matrix.mul_assoc, hodgeBasisMat_mul_inv, Matrix.one_mul]
              rw [Matrix.mul_assoc, hodgeBasisMat_mul_inv, Matrix.mul_one]
        _ = 1 := by rw [← hc, Matrix.mul_one, hodgeBasisMat_mul_inv]
    have hconj : ∀ a b : Fin 4, U.1 * elemSkew a b * U.1ᵀ = elemSkew a b := fun a b => by
      have hskew : (U.1 * elemSkew a b * U.1ᵀ)ᵀ = -(U.1 * elemSkew a b * U.1ᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          elemSkew_transpose]; simp [Matrix.mul_assoc]
      have hcoord : coord6 (U.1 * elemSkew a b * U.1ᵀ) = coord6 (elemSkew a b) := by
        rw [coord6_conj U.1 _ (elemSkew_transpose a b), hanti, Matrix.one_mulVec]
      conv_lhs => rw [skew_eq_sum_elemSkew (U.1 * elemSkew a b * U.1ᵀ) hskew]
      conv_rhs => rw [skew_eq_sum_elemSkew (elemSkew a b) (elemSkew_transpose a b)]
      exact Finset.sum_congr rfl fun k _ => by
        rw [show (U.1 * elemSkew a b * U.1ᵀ) (skewPair k).1 (skewPair k).2 =
          (elemSkew a b) (skewPair k).1 (skewPair k).2 from congrFun hcoord k]
    have hstarT : U.1ᵀ * (star U.1)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mem_unitaryGroup_iff'.mp U.2.1, Matrix.transpose_one]
    have hcomm : ∀ a b : Fin 4, U.1 * elemSkew a b = elemSkew a b * (star U.1)ᵀ := fun a b => by
      conv_rhs => rw [← hconj a b]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hstarT, Matrix.mul_one]
    have hoff : ∀ i a : Fin 4, i ≠ a → U.1 i a = 0 := fun i a hia => by
      obtain ⟨b, hbi, hba⟩ : ∃ b : Fin 4, b ≠ i ∧ b ≠ a := by
        fin_cases i <;> fin_cases a <;> first | exact absurd rfl hia | decide
      have he := congrFun (congrFun (hcomm a b) i) b
      rw [mul_elemSkew_apply, elemSkew_mul_apply] at he; simpa [hia.symm, hba.symm, hbi] using he
    have hprod : ∀ a b : Fin 4, a ≠ b → U.1 a a * U.1 b b = 1 := fun a b hab => by
      have he := congrFun (congrFun (hconj a b) a) b
      rw [mul_elemSkew_mul_transpose, hoff a b hab, hoff b a hab.symm] at he
      simpa [elemSkew, Matrix.single_apply, hab, hab.symm] using he
    have hd01 := hprod 0 1 (by decide); have hd02 := hprod 0 2 (by decide)
    have hd03 := hprod 0 3 (by decide); have hd12 := hprod 1 2 (by decide)
    have h12 : U.1 1 1 = U.1 2 2 := by linear_combination U.1 2 2 * hd01 - U.1 1 1 * hd02
    have h13 : U.1 1 1 = U.1 3 3 := by linear_combination U.1 3 3 * hd01 - U.1 1 1 * hd03
    rcases mul_self_eq_one_iff.mp (show U.1 1 1 * U.1 1 1 = 1 by rwa [← h12] at hd12) with h1 | h1
    · left; have h0 : U.1 0 0 = 1 := by rwa [h1, mul_one] at hd01
      ext i j; fin_cases i <;> fin_cases j <;>
        first | exact hoff _ _ (by decide) | simp [h0, h1, ← h12, ← h13]
    · right; have h0 : U.1 0 0 = -1 := by rw [h1, mul_neg_one] at hd01; exact neg_eq_iff_eq_neg.mp hd01
      ext i j; fin_cases i <;> fin_cases j <;> simp [su4NegOne, hoff, h0, h1, ← h12, ← h13]
  · rintro (rfl | rfl)
    · exact map_one spin6ToSO6
    · apply Subtype.ext; apply Subtype.ext; change spin6Mat su4NegOne = 1; ext i j
      simpa [spin6Action, su4NegOne, unskew4_skew4Mat, Matrix.mulVec_single,
        Pi.single_apply, Matrix.one_apply, eq_comm] using
        congrFun (spin6Mat_mulVec su4NegOne (Pi.single j (1 : ℝ))) i

/-- The order-4 center element `i · I₄ ∈ Z(SU(4))` maps to `-I₆ ∈ Z(SO(6))`. -/
theorem spin6ToSO6_center_i : spin6ToSO6 su4CenterI = so6NegOne := by
  apply Subtype.ext; apply Subtype.ext; change spin6Mat su4CenterI = -1; ext i j
  have hmul := congrFun (spin6Mat_mulVec su4CenterI (Pi.single j (1 : ℝ))) i
  have hact : spin6Action su4CenterI (Pi.single j (1 : ℝ)) = -(Pi.single j (1 : ℝ)) := by
    change unskew4 ((Complex.I • (1 : Mat4)) * skew4Mat (Pi.single j 1) *
      (Complex.I • (1 : Mat4))ᵀ) = _
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.I_mul_I]
    have hneg : ((-1 : ℂ) • skew4Mat (Pi.single j (1 : ℝ))) = skew4Mat (-(Pi.single j (1 : ℝ))) := by
      simpa using (skew4Mat_smul (-1 : ℝ) (Pi.single j (1 : ℝ))).symm
    rw [hneg, unskew4_skew4Mat]
  rw [hact] at hmul; simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hmul

/-- Exact compact-group character identity: for every `U ∈ SU(4)`, the `SO(6)` vector character
of `spin6ToSO6 U` equals the `Λ²(ℂ⁴)` character `((Tr U)² - Tr(U²)) / 2`. -/
theorem spin6ToSO6_trace_eq (U : CompactSU 4) :
    ((spin6ToSO6 U).1.1.trace : ℂ) = ((U.1.trace) ^ 2 - (U.1 * U.1).trace) / 2 := by
  have hmap : ((spin6ToSO6 U).1.1.trace : ℂ) = ((spin6Mat U).map Complex.ofReal).trace := by
    simp [spin6ToSO6, Matrix.trace]
  rw [hmap, antisym2Mat_conj_spin6Mat, Matrix.trace_mul_cycle, hodgeBasisMat_mul_inv, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, antisym2Mat, Matrix.of_apply, Matrix.mul_apply,
    Fin.sum_univ_six, Fin.sum_univ_four, skewPair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring
/-- Direct bridge between the `SO(6)` vector character and `groupChar (suAntisym2GroupRep 4)`. -/
theorem spin6ToSO6_trace_eq_antisym2_char (U : CompactSU 4) :
    ((spin6ToSO6 U).1.1.trace : ℂ) = groupChar (suAntisym2GroupRep 4) U := by
  rw [spin6ToSO6_trace_eq, char_suAntisym2GroupRep]

/-- Master summary of the compact Lie group double cover `Spin(6) = SU(4) → SO(6)`. -/
theorem compact_spin6_su4_master :
    (∀ U : CompactSU 4, spin6ToSO6 U = 1 ↔ U = 1 ∨ U = su4NegOne) ∧
    su4NegOne ≠ 1 ∧ su4NegOne * su4NegOne = 1 ∧
    su4CenterI ^ 2 = su4NegOne ∧ su4CenterI ^ 4 = 1 ∧
    (∀ U : CompactSU 4, su4CenterI * U = U * su4CenterI) ∧
    spin6ToSO6 su4CenterI = so6NegOne ∧ so6NegOne ≠ 1 ∧ so6NegOne ^ 2 = 1 ∧
    (∀ U : CompactSU 4,
      ((spin6ToSO6 U).1.1.trace : ℂ) = ((U.1.trace) ^ 2 - (U.1 * U.1).trace) / 2 ∧
      ((spin6ToSO6 U).1.1.trace : ℂ) = groupChar (suAntisym2GroupRep 4) U) ∧
    (∀ x : Fin 6 → ℝ, pfaff4 (skew4Mat x) = ((∑ i : Fin 6, (x i) ^ 2 : ℝ) : ℂ)) :=
  ⟨spin6ToSO6_ker_iff, su4NegOne_ne_one, su4NegOne_sq, su4CenterI_sq, su4CenterI_pow_four,
    su4CenterI_center, spin6ToSO6_center_i, so6NegOne_ne_one, so6NegOne_sq,
    fun U => ⟨spin6ToSO6_trace_eq U, spin6ToSO6_trace_eq_antisym2_char U⟩, pfaff4_skew4Mat⟩

end EverythingIsALie.CompactLie