/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.Orbits
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# 4D Lorentz Double Cover `SL(2, ℂ) → SO⁺(1, 3)` and Chiral Dirac–Weyl Algebra

1. **Pauli–Hermitian 4-Vector Isomorphism:** `ℝ`-linear equivalence `hermMatEquiv` between
   `ℝ^{1,3}` (`Fin 4 → ℝ`) and `2 × 2` complex Hermitian matrices, with `det (hermMat x) = minkowskiQuad x`.
2. **Restricted Lorentz Group `SO⁺(1, 3)` & Double Cover `sl2cToLorentz`:** Explicit group
   homomorphism `SL(2, ℂ) →* SO⁺(1, 3)` preserving `η = diag(+1, -1, -1, -1)`, properness
   (`det = 1`), and orthochronicity (`1 ≤ Λ 0 0`), with exact `ℤ₂` kernel `{±1}`, character
   `Tr₄(Λ(A)) = ‖Tr₂(A)‖²`, and `SU(2) → SO(3)` spatial restriction.
3. **4D Minkowski Clifford / Dirac–Weyl Algebra `Cl_{1,3}(ℂ)`:** Chiral-basis gamma matrices
   `{γ^μ, γ^ν} = 2 η^{μν} I₄`, chirality `γ⁵ = i γ⁰ γ¹ γ² γ³ = diag(-1, -1, 1, 1)`, bispinor
   representation `S(A) = blockDiag(A, (Aᴴ)⁻¹)` satisfying Lorentz covariance
   `S(A) γ^μ S(A)⁻¹ = ∑ ν, Λ(A)_{ν μ} γ^ν`, chirality preservation `[S(A), γ⁵] = 0`, and `S(-1) = -I₄`.
-/

namespace EverythingIsALie.Spacetime.Symmetries
open EverythingIsALie.Spacetime.Wigner
open Complex Matrix
open scoped Matrix
noncomputable section

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  have hs0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have hs1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by ext i; fin_cases i <;> rfl
  have hs2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by ext i; fin_cases i <;> rfl
  have hs3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by ext i; fin_cases i <;> rfl
  have hsu : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hsu,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]; ring

private lemma mul_two_c (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma transpose_two_c (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma conj_two_c (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] * !![a, b; c, d]ᴴ =
      !![(a * e + b * g) * star a + (a * f + b * h) * star b,
         (a * e + b * g) * star c + (a * f + b * h) * star d;
         (c * e + d * g) * star a + (c * f + d * h) * star b,
         (c * e + d * g) * star c + (c * f + d * h) * star d] := by
  rw [show (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![star a, star c; star b, star d] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply], mul_two_c, mul_two_c]

/-! ### Section 1: Minkowski Metric and Pauli–Hermitian 4-Vector Equivalence -/

/-- 4D Minkowski metric `η = diag(+1, -1, -1, -1)` and quadratic form `x₀² - x₁² - x₂² - x₃²`. -/
def etaDiag : Fin 4 → ℝ := ![1, -1, -1, -1]
def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal etaDiag
def minkowskiQuad (x : Fin 4 → ℝ) : ℝ := x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
lemma eta_transpose : etaᵀ = eta := by ext i j; fin_cases i <;> fin_cases j <;> simp [eta, etaDiag]
lemma eta_mul_eta : eta * eta = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]
lemma eta_det : eta.det = -1 := by simp [eta, etaDiag, Matrix.det_diagonal, Fin.prod_univ_four]
lemma dotProduct_eta_mulVec (x : Fin 4 → ℝ) : dotProduct x (eta *ᵥ x) = minkowskiQuad x := by
  simp [eta, etaDiag, minkowskiQuad, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring

/-- Standard Pauli basis `σ⁰ = I₂, σ¹, σ², σ³` and conjugate basis `σ̄⁰ = I₂, σ̄ⁱ = -σⁱ`. -/
def pauliSigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1] | 1 => !![0, 1; 1, 0] | 2 => !![0, -I; I, 0] | 3 => !![1, 0; 0, -1]
def pauliSigmaBar (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := (etaDiag μ : ℂ) • pauliSigma μ

/-- Pauli–Hermitian map `hermMat` and explicit inverse `unherm` between `ℝ^{1,3}` and `Herm₂(ℂ)`. -/
def hermMat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x 0 : ℂ) + (x 3 : ℂ), (x 1 : ℂ) - I * (x 2 : ℂ);
     (x 1 : ℂ) + I * (x 2 : ℂ), (x 0 : ℂ) - (x 3 : ℂ)]
def unherm (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0 + M 1 1).re / 2, (M 0 1).re, -(M 0 1).im, (M 0 0 - M 1 1).re / 2]

lemma hermMat_eq_pauliMat (x : Fin 4 → ℝ) : hermMat x = pauliMat x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMat, pauliMat, mul_comm]
theorem hermMat_isHermitian (x : Fin 4 → ℝ) : (hermMat x)ᴴ = hermMat x := by
  rw [hermMat_eq_pauliMat]; exact pauliMat_isHermitian x
theorem det_hermMat (x : Fin 4 → ℝ) : (hermMat x).det = (minkowskiQuad x : ℂ) := by
  rw [hermMat_eq_pauliMat, show minkowskiQuad x = minkNormSq x from (minkNormSq_eq x).symm]
  exact pauliMat_det x
theorem hermMat_eq_sum_pauliSigma (x : Fin 4 → ℝ) : hermMat x = ∑ μ : Fin 4, (x μ : ℂ) • pauliSigma μ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMat, pauliSigma, Fin.sum_univ_four] <;> ring
lemma hermMat_single (μ : Fin 4) : hermMat (Pi.single μ 1) = pauliSigma μ := by
  rw [hermMat_eq_sum_pauliSigma]; fin_cases μ <;> simp [Pi.single_apply]
theorem unherm_hermMat (x : Fin 4 → ℝ) : unherm (hermMat x) = x := by
  rw [hermMat_eq_pauliMat]; exact fromPauliMat_pauliMat x
theorem hermMat_unherm {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Mᴴ = M) : hermMat (unherm M) = M := by
  rw [hermMat_eq_pauliMat]; exact pauliMat_fromPauliMat hM
lemma unherm_add (M N : Matrix (Fin 2) (Fin 2) ℂ) : unherm (M + N) = unherm M + unherm N := by
  ext i; fin_cases i <;> simp [unherm] <;> ring
lemma unherm_smul_real (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : unherm ((c : ℂ) • M) = c • unherm M := by
  ext i; fin_cases i <;> simp [unherm] <;> ring

/-- Real subspace of `2 × 2` complex Hermitian matrices and equivalence `ℝ^{1,3} ≃ₗ[ℝ] Herm₂(ℂ)`. -/
def hermSubspace : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { M | Mᴴ = M }
  add_mem' {M N} hM hN := by
    change Mᴴ = M at hM; change Nᴴ = N at hN; change (M + N)ᴴ = M + N; rw [Matrix.conjTranspose_add, hM, hN]
  zero_mem' := by change (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 0; simp
  smul_mem' c {M} hM := by
    change Mᴴ = M at hM; change ((c : ℂ) • M)ᴴ = (c : ℂ) • M; rw [Matrix.conjTranspose_smul, hM]; simp

def hermMatEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] hermSubspace where
  toFun x := ⟨hermMat x, hermMat_isHermitian x⟩
  invFun M := unherm M.1
  map_add' x y := Subtype.ext (by
    change hermMat (x + y) = hermMat x + hermMat y; simp only [hermMat_eq_pauliMat]; exact pauliMat_add x y)
  map_smul' c x := Subtype.ext (by
    change hermMat (c • x) = (c : ℂ) • hermMat x; simp only [hermMat_eq_pauliMat]; exact pauliMat_smul c x)
  left_inv := unherm_hermMat
  right_inv M := Subtype.ext (hermMat_unherm M.2)

/-! ### Section 2: `SL(2, ℂ) → SO⁺(1, 3)` Double Cover, Kernel, Character, and `SU(2) → SO(3)` -/

private lemma lorentz_right_inv {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ * eta * M = eta) :
    M * (eta * Mᵀ * eta) = 1 := by
  have hL : (eta * Mᵀ * eta) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, eta_mul_eta]
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hL, Matrix.det_one]))
  have hinv : eta * Mᵀ * eta = M⁻¹ := by
    calc eta * Mᵀ * eta = ((eta * Mᵀ * eta) * M) * M⁻¹ := by simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.mul_one]
      _ = M⁻¹ := by rw [hL, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv M hdet]

private lemma orthochronous_mul_aux {M N : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : Mᵀ * eta * M = eta) (hN : Nᵀ * eta * N = eta) (hM0 : 0 < M 0 0) (hN0 : 0 < N 0 0) :
    0 < (M * N) 0 0 := by
  have hM_row : M * eta * Mᵀ = eta := by
    simpa [Matrix.mul_assoc, eta_mul_eta] using congr_arg (· * eta) (lorentz_right_inv hM)
  have hu : M 0 0 ^ 2 - M 0 1 ^ 2 - M 0 2 ^ 2 - M 0 3 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hM_row 0) 0; simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have hv : N 0 0 ^ 2 - N 1 0 ^ 2 - N 2 0 ^ 2 - N 3 0 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hN 0) 0; simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  set s := M 0 1 * N 1 0 + M 0 2 * N 2 0 + M 0 3 * N 3 0
  have hcs : s ^ 2 ≤ (M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2) * (N 1 0 ^ 2 + N 2 0 ^ 2 + N 3 0 ^ 2) := by
    nlinarith [sq_nonneg (M 0 1 * N 2 0 - M 0 2 * N 1 0), sq_nonneg (M 0 1 * N 3 0 - M 0 3 * N 1 0),
               sq_nonneg (M 0 2 * N 3 0 - M 0 3 * N 2 0)]
  have h1 : 0 ≤ M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 := by positivity
  have h2 : 0 ≤ N 1 0 ^ 2 + N 2 0 ^ 2 + N 3 0 ^ 2 := by positivity
  have hmn : (M * N) 0 0 = M 0 0 * N 0 0 + s := by simp [Matrix.mul_apply, Fin.sum_univ_four, s]; ring
  nlinarith [mul_pos hM0 hN0]

/-- The restricted (proper orthochronous) Lorentz group `SO⁺(1, 3)`. -/
@[ext] structure RestrictedLorentzGroup where
  val : Matrix (Fin 4) (Fin 4) ℝ
  lorentz : valᵀ * eta * val = eta
  det_eq_one : val.det = 1
  orthochronous : 0 < val 0 0

instance : Group RestrictedLorentzGroup where
  one := ⟨1, by simp, Matrix.det_one, by simp⟩
  mul Λ₁ Λ₂ := ⟨Λ₁.val * Λ₂.val,
    by calc (Λ₁.val * Λ₂.val)ᵀ * eta * (Λ₁.val * Λ₂.val)
          = Λ₂.valᵀ * (Λ₁.valᵀ * eta * Λ₁.val) * Λ₂.val := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = eta := by rw [Λ₁.lorentz, Λ₂.lorentz],
    by rw [Matrix.det_mul, Λ₁.det_eq_one, Λ₂.det_eq_one, mul_one],
    orthochronous_mul_aux Λ₁.lorentz Λ₂.lorentz Λ₁.orthochronous Λ₂.orthochronous⟩
  inv Λ := ⟨eta * Λ.valᵀ * eta,
    by calc (eta * Λ.valᵀ * eta)ᵀ * eta * (eta * Λ.valᵀ * eta)
          = eta * (Λ.val * (eta * Λ.valᵀ * eta)) := by simp [Matrix.transpose_mul, eta_transpose, Matrix.mul_assoc, eta_mul_eta]
        _ = eta := by rw [lorentz_right_inv Λ.lorentz, Matrix.mul_one],
    by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Λ.det_eq_one, eta_det]; ring,
    by simpa [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] using Λ.orthochronous⟩
  mul_assoc _ _ _ := RestrictedLorentzGroup.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := RestrictedLorentzGroup.ext (Matrix.one_mul _)
  mul_one _ := RestrictedLorentzGroup.ext (Matrix.mul_one _)
  inv_mul_cancel Λ := RestrictedLorentzGroup.ext (by
    change (eta * Λ.valᵀ * eta) * Λ.val = 1
    calc (eta * Λ.valᵀ * eta) * Λ.val = eta * (Λ.valᵀ * eta * Λ.val) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Λ.lorentz, eta_mul_eta])

/-- Real `4 × 4` Lorentz transformation matrix induced by `A ∈ SL(2, ℂ)`. -/
def lorentzMat (A : SL2C) : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν => unherm (A.1 * pauliSigma ν * A.1ᴴ) μ

theorem lorentzMat_mulVec_eq_unherm (A : SL2C) (x : Fin 4 → ℝ) :
    lorentzMat A *ᵥ x = unherm (A.1 * hermMat x * A.1ᴴ) := by
  have hsum : A.1 * hermMat x * A.1ᴴ = ∑ ν : Fin 4, (x ν : ℂ) • (A.1 * pauliSigma ν * A.1ᴴ) := by
    rw [hermMat_eq_sum_pauliSigma, Matrix.mul_sum, Matrix.sum_mul]; exact Finset.sum_congr rfl fun ν _ => by simp
  rw [hsum, Fin.sum_univ_four, unherm_add, unherm_add, unherm_add,
    unherm_smul_real, unherm_smul_real, unherm_smul_real, unherm_smul_real]
  ext μ; simp [Matrix.mulVec, dotProduct, lorentzMat, Fin.sum_univ_four, mul_comm]

theorem hermMat_lorentzMat_mulVec (A : SL2C) (x : Fin 4 → ℝ) :
    hermMat (lorentzMat A *ᵥ x) = A.1 * hermMat x * A.1ᴴ := by
  rw [lorentzMat_mulVec_eq_unherm]
  exact hermMat_unherm (by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hermMat_isHermitian])

theorem lorentzMat_mulVec_eq_sl2Act (A : SL2C) (x : Fin 4 → ℝ) : lorentzMat A *ᵥ x = sl2Act A x := by
  rw [lorentzMat_mulVec_eq_unherm, hermMat_eq_pauliMat]; rfl
theorem lorentzMat_one : lorentzMat 1 = 1 := by
  ext μ ν; have h := congr_fun (lorentzMat_mulVec_eq_sl2Act 1 (Pi.single ν 1)) μ
  rw [sl2Act_one] at h; simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using h
theorem lorentzMat_mul (A B : SL2C) : lorentzMat (A * B) = lorentzMat A * lorentzMat B := by
  ext μ ν
  have h : (lorentzMat (A * B) *ᵥ Pi.single ν 1) μ = ((lorentzMat A * lorentzMat B) *ᵥ Pi.single ν 1) μ := by
    rw [← Matrix.mulVec_mulVec, lorentzMat_mulVec_eq_sl2Act, lorentzMat_mulVec_eq_sl2Act,
      lorentzMat_mulVec_eq_sl2Act, sl2Act_mul]
  simpa [Matrix.mulVec_single] using h

theorem lorentzMat_preserves_minkowski (A : SL2C) : (lorentzMat A)ᵀ * eta * lorentzMat A = eta := by
  set M := (lorentzMat A)ᵀ * eta * lorentzMat A
  have hsym : Mᵀ = M := by simp [M, Matrix.transpose_mul, eta_transpose, Matrix.mul_assoc]
  have hquad (x : Fin 4 → ℝ) : dotProduct x (M *ᵥ x) = dotProduct x (eta *ᵥ x) := by
    have h1 : dotProduct x (M *ᵥ x) = minkowskiQuad (lorentzMat A *ᵥ x) := by
      rw [← dotProduct_eta_mulVec]; simp only [M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, dotProduct_eta_mulVec, lorentzMat_mulVec_eq_sl2Act, show minkowskiQuad _ = minkNormSq _ from (minkNormSq_eq _).symm,
      show minkowskiQuad x = minkNormSq x from (minkNormSq_eq x).symm, sl2Act_preserves_minkNormSq]
  have hbilin (x y : Fin 4 → ℝ) : dotProduct x (M *ᵥ y) = dotProduct x (eta *ᵥ y) := by
    have hxy := hquad (x + y); have hx := hquad x; have hy := hquad y
    have hMxy : dotProduct y (M *ᵥ x) = dotProduct x (M *ᵥ y) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    have hExy : dotProduct y (eta *ᵥ x) = dotProduct x (eta *ᵥ y) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, eta_transpose, dotProduct_comm]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hxy; linarith
  ext i j; simpa [Matrix.mulVec_single, dotProduct_single] using hbilin (Pi.single i 1) (Pi.single j 1)

lemma lorentzMat_00_eq (A : SL2C) :
    lorentzMat A 0 0 =
      (Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) + Complex.normSq (A.1 1 0) + Complex.normSq (A.1 1 1)) / 2 := by
  have hp0 : pauliSigma 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  simp only [lorentzMat, hp0, Matrix.mul_one, unherm, Matrix.cons_val_zero]
  simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.normSq_apply]; ring
lemma lorentzMat_00_sub_one (A : SL2C) :
    lorentzMat A 0 0 - 1 =
      (Complex.normSq (A.1 0 0 - star (A.1 1 1)) + Complex.normSq (A.1 0 1 + star (A.1 1 0))) / 2 := by
  rw [lorentzMat_00_eq]
  have hdet : (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0).re = 1 := by
    have h := congr_arg Complex.re A.2; rw [Matrix.det_fin_two] at h; simpa using h
  simp only [Complex.sub_re, Complex.mul_re] at hdet
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; linarith
theorem lorentzMat_orthochronous (A : SL2C) : 1 ≤ lorentzMat A 0 0 := by
  linarith [lorentzMat_00_sub_one A, Complex.normSq_nonneg (A.1 0 0 - star (A.1 1 1)),
            Complex.normSq_nonneg (A.1 0 1 + star (A.1 1 0))]

private def swapSL2C : SL2C := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
private def diagSL2C (z : ℂ) (hz : z ≠ 0) : SL2C := ⟨!![z, 0; 0, z⁻¹], by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hz]⟩
private def upperSL2C (z : ℂ) : SL2C := ⟨!![1, z; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
private def lowerSL2C (z : ℂ) : SL2C := ⟨!![1, 0; z, 1], by rw [Matrix.det_fin_two]; simp⟩
private lemma neg_swapSL2C_val : (-swapSL2C.1 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapSL2C]

private lemma lorentzMat_swapSL2C_det : (lorentzMat swapSL2C).det = 1 := by
  have hmat : lorentzMat swapSL2C = Matrix.diagonal ![1, -1, 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [lorentzMat, swapSL2C, pauliSigma]; rw [conj_two_c]; simp [unherm]; try norm_num)
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]; simp

private lemma lorentzMat_diagSL2C_det (z : ℂ) (hz : z ≠ 0) : (lorentzMat (diagSL2C z hz)).det = 1 := by
  set n := Complex.normSq z; have hn : n ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  set a : ℝ := (n + n⁻¹) / 2; set b : ℝ := (n - n⁻¹) / 2
  set c : ℝ := (z.re ^ 2 - z.im ^ 2) / n; set s : ℝ := 2 * z.re * z.im / n
  have hns : z.re ^ 2 + z.im ^ 2 = n := by simp [n, Complex.normSq_apply]; ring
  have hmat : lorentzMat (diagSL2C z hz) = !![a, 0, 0, b; 0, c, s, 0; 0, -s, c, 0; b, 0, 0, a] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [lorentzMat, diagSL2C, pauliSigma]; rw [conj_two_c];
       simp [unherm, Complex.inv_re, Complex.inv_im, a, b, c, s]) <;>
      (simp only [show Complex.normSq z = n from rfl]; field_simp [hn]) <;>
      ((try simp only [← hns]); ring)
  rw [hmat, det_fin_four]
  have hab : a ^ 2 - b ^ 2 = 1 := by simp only [a, b]; field_simp [hn]; ring
  have hcs : c ^ 2 + s ^ 2 = 1 := by simp only [c, s]; field_simp [hn]; nlinarith [hns]
  simp; linear_combination (c ^ 2 + s ^ 2) * hab + hcs

private lemma lorentzMat_upperSL2C_det (z : ℂ) : (lorentzMat (upperSL2C z)).det = 1 := by
  set u := z.re; set v := z.im; set n := u ^ 2 + v ^ 2
  have hmat : lorentzMat (upperSL2C z) =
      !![1 + n / 2, u, -v, -(n / 2); u, 1, 0, -u; -v, 0, 1, v; n / 2, u, -v, 1 - n / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [lorentzMat, upperSL2C, pauliSigma]; rw [conj_two_c]; simp [unherm, u, v, n]; try ring)
  rw [hmat, det_fin_four]; simp; ring

private lemma lorentzMat_lowerSL2C_det (z : ℂ) : (lorentzMat (lowerSL2C z)).det = 1 := by
  have heq : lowerSL2C z = (-swapSL2C) * upperSL2C (-z) * swapSL2C := by
    apply Subtype.ext; change (lowerSL2C z).1 = (-swapSL2C.1) * (upperSL2C (-z)).1 * swapSL2C.1
    rw [neg_swapSL2C_val, lowerSL2C, upperSL2C, swapSL2C, mul_two_c, mul_two_c]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hneg : lorentzMat (-swapSL2C) = lorentzMat swapSL2C := by ext μ ν; simp [lorentzMat]
  rw [heq, lorentzMat_mul, lorentzMat_mul, hneg, Matrix.det_mul, Matrix.det_mul,
    lorentzMat_swapSL2C_det, lorentzMat_upperSL2C_det]; ring

/-- Properness: every `A ∈ SL(2, ℂ)` maps to a matrix of determinant `+1`. -/
theorem lorentzMat_det (A : SL2C) : (lorentzMat A).det = 1 := by
  by_cases ha : A.1 0 0 ≠ 0
  · have hfac : A = lowerSL2C (A.1 1 0 / A.1 0 0) * diagSL2C (A.1 0 0) ha * upperSL2C (A.1 0 1 / A.1 0 0) := by
      apply Subtype.ext; have hdet := A.2; rw [Matrix.det_fin_two] at hdet
      change A.1 = (lowerSL2C _).1 * (diagSL2C _ ha).1 * (upperSL2C _).1
      rw [lowerSL2C, diagSL2C, upperSL2C, mul_two_c, mul_two_c]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha]
      linear_combination hdet
    rw [hfac, lorentzMat_mul, lorentzMat_mul, Matrix.det_mul, Matrix.det_mul,
      lorentzMat_lowerSL2C_det, lorentzMat_diagSL2C_det, lorentzMat_upperSL2C_det]; ring
  · push Not at ha
    have hc : A.1 1 0 ≠ 0 := fun hc0 => by have hdet := A.2; rw [Matrix.det_fin_two, ha, hc0] at hdet; simp at hdet
    have hmc : -A.1 1 0 ≠ 0 := neg_ne_zero.mpr hc
    have hfac : A = swapSL2C * diagSL2C (-A.1 1 0) hmc * upperSL2C (A.1 1 1 / A.1 1 0) := by
      apply Subtype.ext; have hdet := A.2; rw [Matrix.det_fin_two, ha, zero_mul, zero_sub] at hdet
      change A.1 = swapSL2C.1 * (diagSL2C _ hmc).1 * (upperSL2C _).1
      rw [swapSL2C, diagSL2C, upperSL2C, mul_two_c, mul_two_c]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha] <;> field_simp [hc]
      linear_combination -hdet
    rw [hfac, lorentzMat_mul, lorentzMat_mul, Matrix.det_mul, Matrix.det_mul,
      lorentzMat_swapSL2C_det, lorentzMat_diagSL2C_det, lorentzMat_upperSL2C_det]; ring

/-- The double-cover group homomorphism `SL(2, ℂ) →* SO⁺(1, 3)`. -/
def sl2cToLorentz : Matrix.SpecialLinearGroup (Fin 2) ℂ →* RestrictedLorentzGroup where
  toFun A := ⟨lorentzMat A, lorentzMat_preserves_minkowski A, lorentzMat_det A,
    lt_of_lt_of_le zero_lt_one (lorentzMat_orthochronous A)⟩
  map_one' := RestrictedLorentzGroup.ext lorentzMat_one
  map_mul' A B := RestrictedLorentzGroup.ext (lorentzMat_mul A B)

/-- Exact `ℤ₂` kernel of the spinor Lorentz cover on `4 × 4` matrices and on `SO⁺(1, 3)`. -/
theorem lorentzMat_eq_one_iff (A : SL2C) : lorentzMat A = 1 ↔ A = 1 ∨ A = -1 := by
  rw [← sl2Act_kernel_iff]
  refine ⟨fun h p => by rw [← lorentzMat_mulVec_eq_sl2Act, h, Matrix.one_mulVec], fun h => ?_⟩
  ext μ ν; have hp := congr_fun (h (Pi.single ν 1)) μ
  rw [← lorentzMat_mulVec_eq_sl2Act] at hp; simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using hp

theorem sl2cToLorentz_ker_iff (A : SL2C) : sl2cToLorentz A = 1 ↔ A = 1 ∨ A = -1 := by
  rw [← lorentzMat_eq_one_iff]
  exact ⟨fun h => congr_arg RestrictedLorentzGroup.val h, fun h => RestrictedLorentzGroup.ext h⟩

/-- Exact character identity `Tr₄(Λ(A)) = ‖Tr₂(A)‖²` (`(1/2, 0) ⊗ (0, 1/2) = 4`). -/
theorem lorentzMat_trace_eq (A : SL2C) : (lorentzMat A).trace = Complex.normSq A.1.trace := by
  rw [Matrix.trace, Matrix.trace_fin_two, Fin.sum_univ_four]; simp only [Matrix.diag_apply, lorentzMat, pauliSigma]
  rw [Matrix.eta_fin_two A.1, conj_two_c, conj_two_c, conj_two_c, conj_two_c]
  simp [unherm, Complex.normSq_apply]; ring

/-- Spatial `3 × 3` block of a `4 × 4` Lorentz matrix. -/
def spatialBlock (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => Λ i.succ j.succ

/-- Exact characterization of `SU(2) ⊂ SL(2, ℂ)` as the `Λ₀₀ = 1` stabilizer. -/
theorem lorentzMat_00_eq_one_iff (A : SL2C) : lorentzMat A 0 0 = 1 ↔ A.1 * A.1ᴴ = 1 := by
  constructor
  · intro h; have h0 := lorentzMat_00_sub_one A; rw [h, sub_self] at h0
    have h1 : A.1 0 0 = star (A.1 1 1) := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (A.1 0 0 - star (A.1 1 1)), Complex.normSq_nonneg (A.1 0 1 + star (A.1 1 0))]))
    have h2 : A.1 0 1 = -star (A.1 1 0) := eq_neg_of_add_eq_zero_left (Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (A.1 0 0 - star (A.1 1 1)), Complex.normSq_nonneg (A.1 0 1 + star (A.1 1 0))]))
    have h1s : starRingEnd ℂ (A.1 0 0) = A.1 1 1 := by rw [← Complex.star_def, h1, star_star]
    have h2s : starRingEnd ℂ (A.1 0 1) = -A.1 1 0 := by rw [← Complex.star_def, h2, star_neg, star_star]
    have h1r : starRingEnd ℂ (A.1 1 1) = A.1 0 0 := by rw [← Complex.star_def, ← h1]
    have h2r : starRingEnd ℂ (A.1 1 0) = -A.1 0 1 := by rw [← Complex.star_def, h2, neg_neg]
    have hdet := A.2; rw [Matrix.det_fin_two] at hdet
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, h1s, h2s, h1r, h2r] <;>
      first | linear_combination hdet | ring
  · intro hU
    have hp0 : pauliSigma 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma]
    simp [lorentzMat, hp0, hU, unherm]

/-- Restriction of `SL(2, ℂ) → SO⁺(1, 3)` to `SU(2)` fixes the time axis and lands in `SO(3)`. -/
theorem lorentzMat_su2_spatial_so3 {A : SL2C} (hU : A.1 * A.1ᴴ = 1) :
    lorentzMat A 0 0 = 1 ∧ (∀ i : Fin 3, lorentzMat A i.succ 0 = 0 ∧ lorentzMat A 0 i.succ = 0) ∧
    (spatialBlock (lorentzMat A))ᵀ * spatialBlock (lorentzMat A) = 1 ∧ (spatialBlock (lorentzMat A)).det = 1 := by
  have h00 : lorentzMat A 0 0 = 1 := (lorentzMat_00_eq_one_iff A).mpr hU
  have hp0 : pauliSigma 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  have hcol : ∀ i : Fin 3, lorentzMat A i.succ 0 = 0 := fun i => by fin_cases i <;> simp [lorentzMat, hp0, hU, unherm]
  have h10 : lorentzMat A 1 0 = 0 := hcol 0; have h20 : lorentzMat A 2 0 = 0 := hcol 1
  have h30 : lorentzMat A 3 0 = 0 := hcol 2; have hM := lorentzMat_preserves_minkowski A
  have hrow : ∀ j : Fin 3, lorentzMat A 0 j.succ = 0 := by
    intro j; have h := congr_fun (congr_fun hM 0) j.succ
    simp only [eta, etaDiag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four] at h
    fin_cases j <;> (simp [h00, h10, h20, h30] at h; exact h)
  have horth : (spatialBlock (lorentzMat A))ᵀ * spatialBlock (lorentzMat A) = 1 := by
    ext i j; have h := congr_fun (congr_fun hM i.succ) j.succ
    simp only [eta, etaDiag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, hrow i, hrow j] at h
    simp only [spatialBlock, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
  have hdet : (spatialBlock (lorentzMat A)).det = 1 := by
    have hd := lorentzMat_det A; rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at hd
    have h01 : lorentzMat A 0 1 = 0 := hrow 0; have h02 : lorentzMat A 0 2 = 0 := hrow 1
    have h03 : lorentzMat A 0 3 = 0 := hrow 2
    have hsub : (lorentzMat A).submatrix Fin.succ Fin.succ = spatialBlock (lorentzMat A) := rfl
    simp [h00, h01, h02, h03, hsub] at hd; exact hd
  exact ⟨h00, fun i => ⟨hcol i, hrow i⟩, horth, hdet⟩

/-! ### Section 3: 4D Chiral Weyl-Basis Dirac Algebra `Cl_{1,3}(ℂ)` and Bispinor Covariance -/

/-- Assemble four `2 × 2` blocks into a `4 × 4` complex matrix. -/
def block4 (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![A 0 0, A 0 1, B 0 0, B 0 1; A 1 0, A 1 1, B 1 0, B 1 1;
     C 0 0, C 0 1, D 0 0, D 0 1; C 1 0, C 1 1, D 1 0, D 1 1]
private lemma block4_mul (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
    block4 A B C D * block4 E F G H = block4 (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
private lemma block4_add (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
    block4 A B C D + block4 E F G H = block4 (A + E) (B + F) (C + G) (D + H) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
private lemma block4_smul (c : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    c • block4 A B C D = block4 (c • A) (c • B) (c • C) (c • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
private lemma block4_one : block4 1 0 0 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
private lemma block4_zero : block4 0 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
private lemma block4_sum (A B C D : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ ν : Fin 4, block4 (A ν) (B ν) (C ν) (D ν) = block4 (∑ ν, A ν) (∑ ν, B ν) (∑ ν, C ν) (∑ ν, D ν) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Fin.sum_univ_four]
private lemma block4_diag_det (A D : Matrix (Fin 2) (Fin 2) ℂ) : (block4 A 0 0 D).det = A.det * D.det := by
  rw [det_fin_four, Matrix.det_fin_two, Matrix.det_fin_two]; simp [block4]; ring
private lemma pauliSigma_pauliSigmaBar_anticomm (μ ν : Fin 4) :
    pauliSigma μ * pauliSigmaBar ν + pauliSigma ν * pauliSigmaBar μ = (2 * eta μ ν : ℂ) • 1 := by
  fin_cases μ <;> fin_cases ν <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma, pauliSigmaBar, eta, etaDiag] <;> ring)
private lemma pauliSigmaBar_pauliSigma_anticomm (μ ν : Fin 4) :
    pauliSigmaBar μ * pauliSigma ν + pauliSigmaBar ν * pauliSigma μ = (2 * eta μ ν : ℂ) • 1 := by
  fin_cases μ <;> fin_cases ν <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma, pauliSigmaBar, eta, etaDiag] <;> ring)

/-- Chiral (Weyl-basis) 4D Dirac gamma matrices `γ^μ = [[0, σ^μ], [σ̄^μ, 0]]` and chirality `γ⁵`. -/
def diracGamma (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := block4 0 (pauliSigma μ) (pauliSigmaBar μ) 0
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ := I • (diracGamma 0 * diracGamma 1 * diracGamma 2 * diracGamma 3)

/-- 4D Minkowski Clifford algebra relation `{γ^μ, γ^ν} = 2 η^{μν} I₄`. -/
theorem dirac_clifford_relation (μ ν : Fin 4) :
    diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ = (2 * eta μ ν : ℂ) • 1 := by
  simp only [diracGamma, block4_mul, block4_add, zero_mul, mul_zero, zero_add, add_zero,
    pauliSigma_pauliSigmaBar_anticomm, pauliSigmaBar_pauliSigma_anticomm]
  rw [← block4_one, block4_smul, smul_zero]

/-- Chiral-basis block form `γ⁵ = diag(-I₂, +I₂)`, involution `(γ⁵)² = 1`, and `{γ⁵, γ^μ} = 0`. -/
theorem gamma5_eq_block4 : gamma5 = block4 (-1) 0 0 1 := by
  simp only [gamma5, diracGamma, block4_mul, block4_smul, zero_mul, mul_zero, zero_add, add_zero, smul_zero]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma, pauliSigmaBar, etaDiag])
theorem gamma5_sq : gamma5 * gamma5 = 1 := by rw [gamma5_eq_block4, block4_mul]; simp [block4_one]
theorem gamma5_anticomm (μ : Fin 4) : gamma5 * diracGamma μ + diracGamma μ * gamma5 = 0 := by
  rw [gamma5_eq_block4, diracGamma, block4_mul, block4_mul, block4_add]; simp [block4_zero]

/-- Dirac bispinor representation `S(A) = blockDiag(A, (Aᴴ)⁻¹)` (`(1/2, 0) ⊕ (0, 1/2)`). -/
def diracSpinorMat (A : SL2C) : Matrix (Fin 4) (Fin 4) ℂ := block4 A.1 0 0 (A⁻¹).1ᴴ
theorem diracSpinorMat_one : diracSpinorMat 1 = 1 := by simp [diracSpinorMat, block4_one]
theorem diracSpinorMat_mul (A B : SL2C) : diracSpinorMat (A * B) = diracSpinorMat A * diracSpinorMat B := by
  simp only [diracSpinorMat, block4_mul, zero_mul, mul_zero, add_zero, zero_add]
  congr 1; rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
theorem diracSpinorMat_det (A : SL2C) : (diracSpinorMat A).det = 1 := by
  rw [diracSpinorMat, block4_diag_det, A.2, Matrix.det_conjTranspose, (A⁻¹).2]; simp
def diracSpinorRep : SL2C →* Matrix.SpecialLinearGroup (Fin 4) ℂ where
  toFun A := ⟨diracSpinorMat A, diracSpinorMat_det A⟩
  map_one' := Subtype.ext diracSpinorMat_one
  map_mul' A B := Subtype.ext (diracSpinorMat_mul A B)
theorem diracSpinorMat_inv (A : SL2C) : (diracSpinorMat A)⁻¹ = diracSpinorMat A⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← diracSpinorMat_mul, mul_inv_cancel, diracSpinorMat_one])
theorem diracSpinor_comm_gamma5 (A : SL2C) : diracSpinorMat A * gamma5 = gamma5 * diracSpinorMat A := by
  rw [diracSpinorMat, gamma5_eq_block4, block4_mul, block4_mul]; simp
theorem diracSpinor_neg_one : diracSpinorMat (-1) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracSpinorMat, block4]

private lemma sl2c_sigma_action (A : SL2C) (μ : Fin 4) :
    A.1 * pauliSigma μ * A.1ᴴ = ∑ ν : Fin 4, (lorentzMat A ν μ : ℂ) • pauliSigma ν := by
  have h := hermMat_lorentzMat_mulVec A (Pi.single μ 1)
  rw [hermMat_single, hermMat_eq_sum_pauliSigma] at h
  rw [← h]; exact Finset.sum_congr rfl fun ν _ => by simp [Matrix.mulVec_single]
private lemma pauliSigmaBar_eq_swap (μ : Fin 4) :
    pauliSigmaBar μ = swapSL2C.1 * (pauliSigma μ)ᵀ * (-swapSL2C.1) := by
  rw [neg_swapSL2C_val]
  fin_cases μ <;> (
    simp only [pauliSigma, pauliSigmaBar, etaDiag, swapSL2C, transpose_two_c]
    rw [mul_two_c, mul_two_c]
    ext i j; fin_cases i <;> fin_cases j <;> simp)
private lemma sl2c_inv_eq_swap (A : SL2C) : (A⁻¹).1 = swapSL2C.1 * A.1ᵀ * (-swapSL2C.1) := by
  have hmul : A.1 * (swapSL2C.1 * A.1ᵀ * (-swapSL2C.1)) = 1 := by
    have hdet := A.2; rw [Matrix.det_fin_two] at hdet
    rw [neg_swapSL2C_val, Matrix.eta_fin_two A.1, transpose_two_c, swapSL2C, mul_two_c, mul_two_c, mul_two_c]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination hdet | ring
  have h := congr_arg ((A⁻¹).1 * ·) hmul
  rw [← Matrix.mul_assoc, show (A⁻¹).1 * A.1 = 1 from congr_arg Subtype.val (inv_mul_cancel A),
    Matrix.one_mul, Matrix.mul_one] at h; exact h.symm
private lemma sl2c_sigmaBar_action (A : SL2C) (μ : Fin 4) :
    (A⁻¹).1ᴴ * pauliSigmaBar μ * (A⁻¹).1 = ∑ ν : Fin 4, (lorentzMat A ν μ : ℂ) • pauliSigmaBar ν := by
  have hsw1 : (-swapSL2C.1) * swapSL2C.1 = 1 := by
    rw [neg_swapSL2C_val, swapSL2C, mul_two_c]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hswH : swapSL2C.1ᴴ = -swapSL2C.1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [swapSL2C, conjTranspose_apply]
  have hinvH : (A⁻¹).1ᴴ = swapSL2C.1 * (A.1ᴴ)ᵀ * (-swapSL2C.1) := by
    rw [sl2c_inv_eq_swap A, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
      hswH, neg_neg, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose, Matrix.mul_assoc]
  calc (A⁻¹).1ᴴ * pauliSigmaBar μ * (A⁻¹).1
      = swapSL2C.1 * ((A.1ᴴ)ᵀ * (pauliSigma μ)ᵀ * A.1ᵀ) * (-swapSL2C.1) := by
          rw [hinvH, pauliSigmaBar_eq_swap μ, sl2c_inv_eq_swap A]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (-swapSL2C.1) swapSL2C.1, hsw1, Matrix.one_mul,
              ← Matrix.mul_assoc (-swapSL2C.1) swapSL2C.1, hsw1, Matrix.one_mul]
    _ = swapSL2C.1 * (∑ ν : Fin 4, (lorentzMat A ν μ : ℂ) • pauliSigma ν)ᵀ * (-swapSL2C.1) := by
          rw [← sl2c_sigma_action A μ]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ∑ ν : Fin 4, (lorentzMat A ν μ : ℂ) • pauliSigmaBar ν := by
          rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← pauliSigmaBar_eq_swap ν]

/-- **Dirac Bispinor Lorentz Covariance:** `S(A) γ^μ S(A)⁻¹ = ∑ ν, Λ(A)_{ν μ} γ^ν`. -/
theorem diracSpinorRep_covariant (A : SL2C) (μ : Fin 4) :
    diracSpinorMat A * diracGamma μ * (diracSpinorMat A)⁻¹ =
      ∑ ν : Fin 4, (lorentzMat A ν μ : ℂ) • diracGamma ν := by
  rw [diracSpinorMat_inv, diracSpinorMat, diracSpinorMat, diracGamma, inv_inv, block4_mul, block4_mul]
  simp only [zero_mul, mul_zero, add_zero, zero_add, sl2c_sigma_action, sl2c_sigmaBar_action]
  simp only [diracGamma, block4_smul, smul_zero, block4_sum, Finset.sum_const_zero]

/-! ### Section 4: Concrete Sanity Checks and Master Bridge Summary -/

/-- Non-trivial witnesses: `180°` spatial rotation `diag(i, -i) ∈ SU(2)` has `Λ₀₀ = 1, Tr₄ = 0`,
while the boost `diag(2, 1/2) ∈ SL(2, ℂ)` has `Λ₀₀ = 17/8 > 1`. -/
theorem lorentz_sl2c_sanity_witnesses :
    let rotPi : SL2C := ⟨!![I, 0; 0, -I], by rw [Matrix.det_fin_two]; simp⟩
    let boost : SL2C := ⟨!![2, 0; 0, (2 : ℂ)⁻¹], by rw [Matrix.det_fin_two]; norm_num⟩
    rotPi.1 * rotPi.1ᴴ = 1 ∧ lorentzMat rotPi 0 0 = 1 ∧ (lorentzMat rotPi).trace = 0 ∧
      lorentzMat boost 0 0 = 17 / 8 := by
  intro rotPi boost; refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rotPi, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [lorentzMat_00_eq rotPi]; simp [rotPi, Complex.normSq_apply]
  · rw [lorentzMat_trace_eq rotPi, Matrix.trace_fin_two]; simp [rotPi]
  · rw [lorentzMat_00_eq boost]; simp [boost, Complex.normSq_apply]; norm_num

/-- Master summary bundling the 4D Lorentz double cover `SL(2, ℂ) → SO⁺(1, 3)`, its `ℤ₂` kernel,
character identity, `SU(2) → SO(3)` restriction, and chiral Dirac–Weyl Clifford covariance. -/
theorem lorentz_sl2c_spinor_bridge_master :
    (∀ x : Fin 4 → ℝ, (hermMat x).det = (minkowskiQuad x : ℂ)) ∧
    (∀ A : SL2C, (lorentzMat A)ᵀ * eta * lorentzMat A = eta ∧ (lorentzMat A).det = 1 ∧ 1 ≤ lorentzMat A 0 0) ∧
    (∀ A : SL2C, sl2cToLorentz A = 1 ↔ A = 1 ∨ A = -1) ∧
    (∀ A : SL2C, (lorentzMat A).trace = Complex.normSq A.1.trace) ∧
    (∀ A : SL2C, A.1 * A.1ᴴ = 1 → lorentzMat A 0 0 = 1 ∧
      (spatialBlock (lorentzMat A))ᵀ * spatialBlock (lorentzMat A) = 1 ∧ (spatialBlock (lorentzMat A)).det = 1) ∧
    (∀ μ ν : Fin 4, diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ = (2 * eta μ ν : ℂ) • 1) ∧
    (gamma5 * gamma5 = 1 ∧ ∀ μ : Fin 4, gamma5 * diracGamma μ + diracGamma μ * gamma5 = 0) ∧
    (∀ (A : SL2C) (μ : Fin 4), diracSpinorMat A * diracGamma μ * (diracSpinorMat A)⁻¹ =
      ∑ ν : Fin 4, (lorentzMat A ν μ : ℂ) • diracGamma ν) ∧
    (∀ A : SL2C, diracSpinorMat A * gamma5 = gamma5 * diracSpinorMat A) ∧
    (diracSpinorMat (-1) = -1 ∧ lorentzMat (-1) = 1) :=
  ⟨det_hermMat, fun A => ⟨lorentzMat_preserves_minkowski A, lorentzMat_det A, lorentzMat_orthochronous A⟩,
   sl2cToLorentz_ker_iff, lorentzMat_trace_eq,
   fun _ hU => let ⟨h0, _, ho, hd⟩ := lorentzMat_su2_spatial_so3 hU; ⟨h0, ho, hd⟩,
   dirac_clifford_relation, ⟨gamma5_sq, gamma5_anticomm⟩, diracSpinorRep_covariant, diracSpinor_comm_gamma5,
   ⟨diracSpinor_neg_one, (lorentzMat_eq_one_iff (-1)).mpr (Or.inr rfl)⟩⟩

end
end EverythingIsALie.Spacetime.Symmetries