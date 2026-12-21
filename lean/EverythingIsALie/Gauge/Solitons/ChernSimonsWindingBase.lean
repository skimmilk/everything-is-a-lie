/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# 3D `SU(2)` Quaternions, Pauli Algebra, and Maurer–Cartan Winding Density

First-principles algebraic and differential-geometric foundation for 3D `SU(2)`
gauge theory on Euclidean three-space `Fin 3 → ℝ`:

1. 3D Levi-Civita symbol `eps3`, Pauli matrices `σ₁, σ₂, σ₃`, and the `su(2)` Lie
   algebra map `su2Lie v = i (v · σ)`, with the exact triple-product trace identity
   `Tr((i u · σ)(i v · σ)(i w · σ)) = 2 det(u, v, w)`.
2. Explicit `2 × 2` matrix realization `su2OfQuat` of quaternions and `SU(2)`,
   proving `det = ∑ q_μ²`, `Uᴴ * U = (∑ q_μ²) • 1`, `U⁻¹ = Uᴴ` on the unit 3-sphere,
   and the exact quaternion multiplication law `su2OfQuat q * su2OfQuat p = su2OfQuat (quatMul q p)`.
3. Continuous bilinear/linear matrix operators (`matMulBL`, `matAdjCLM`, `matTraceCLM`) and
   Fréchet partial derivatives `partialDeriv` on `(Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ`.
4. The left-invariant Maurer–Cartan 1-form `L_i = gᴴ ∂_i g` and Wess–Zumino / Maurer–Cartan
   winding density `wzDensity`, with exact left- and right-invariance under constant `U ∈ SU(2)`.
-/

noncomputable section

namespace EverythingIsALie.Gauge.ChernSimonsWindingBase

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Elementwise
open Matrix

/-- `2 × 2` complex matrices. -/
abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

/-! ## Section 1: Levi-Civita Symbol, Pauli Matrices, and `su(2)` -/

private def sgn3 (a b : Fin 3) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

/-- 3D Levi-Civita symbol with integer values. -/
def eps3Int (a b c : Fin 3) : ℤ :=
  sgn3 a b * sgn3 a c * sgn3 b c

/-- 3D Levi-Civita symbol `ε_{abc}` over `ℝ`. -/
def eps3 (a b c : Fin 3) : ℝ := (eps3Int a b c : ℝ)

lemma eps3Int_swap12 (a b c : Fin 3) : eps3Int b a c = -eps3Int a b c := by
  revert a b c; decide

lemma eps3Int_swap23 (a b c : Fin 3) : eps3Int a c b = -eps3Int a b c := by
  revert a b c; decide

lemma eps3Int_swap13 (a b c : Fin 3) : eps3Int c b a = -eps3Int a b c := by
  revert a b c; decide

lemma eps3Int_cycle (a b c : Fin 3) : eps3Int b c a = eps3Int a b c := by
  revert a b c; decide

lemma eps3_swap12 (a b c : Fin 3) : eps3 b a c = -eps3 a b c := by
  unfold eps3; rw [eps3Int_swap12, Int.cast_neg]

lemma eps3_swap23 (a b c : Fin 3) : eps3 a c b = -eps3 a b c := by
  unfold eps3; rw [eps3Int_swap23, Int.cast_neg]

lemma eps3_swap13 (a b c : Fin 3) : eps3 c b a = -eps3 a b c := by
  unfold eps3; rw [eps3Int_swap13, Int.cast_neg]

lemma eps3_cycle (a b c : Fin 3) : eps3 b c a = eps3 a b c := by
  unfold eps3; rw [eps3Int_cycle]

lemma eps3_zero_one_two : eps3 0 1 2 = 1 := by
  have h : eps3Int 0 1 2 = 1 := by decide
  unfold eps3; rw [h]; norm_num

/-- First Pauli matrix `σ₁`. -/
def pauli1 : Mat2C := !![0, 1; 1, 0]

/-- Second Pauli matrix `σ₂`. -/
def pauli2 : Mat2C := !![0, -Complex.I; Complex.I, 0]

/-- Third Pauli matrix `σ₃`. -/
def pauli3 : Mat2C := !![1, 0; 0, -1]

/-- Real `3 × 3` determinant of three column vectors `u, v, w : Fin 3 → ℝ`. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The `su(2)` Lie algebra element `i (v₁ σ₁ + v₂ σ₂ + v₃ σ₃)` for `v : Fin 3 → ℝ`. -/
def su2Lie (v : Fin 3 → ℝ) : Mat2C :=
  Complex.I • ((v 0 : ℂ) • pauli1 + (v 1 : ℂ) • pauli2 + (v 2 : ℂ) • pauli3)

lemma su2Lie_apply (v : Fin 3 → ℝ) :
    su2Lie v = !![Complex.I * (v 2 : ℂ), (v 1 : ℂ) + Complex.I * (v 0 : ℂ);
                  -(v 1 : ℂ) + Complex.I * (v 0 : ℂ), -Complex.I * (v 2 : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [su2Lie, pauli1, pauli2, pauli3]

lemma su2Lie_conjTranspose (v : Fin 3 → ℝ) : (su2Lie v)ᴴ = -su2Lie v := by
  rw [su2Lie_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Matrix.conjTranspose_apply]

lemma su2Lie_mul_self (v : Fin 3 → ℝ) :
    su2Lie v * su2Lie v = -(((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ) • (1 : Mat2C)) := by
  rw [su2Lie_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_pow] <;> ring

/-- Exact triple-product trace in `su(2)`: `Tr((i u · σ)(i v · σ)(i w · σ)) = 2 det(u, v, w)`. -/
theorem trace_su2Lie_triple (u v w : Fin 3 → ℝ) :
    (su2Lie u * su2Lie v * su2Lie w).trace = ((2 * det3 u v w : ℝ) : ℂ) := by
  simp only [su2Lie_apply, det3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Antisymmetrized `su(2)` triple trace equals `12 det(v₀, v₁, v₂)`. -/
theorem sum_eps3_trace_su2Lie_triple (v : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (eps3 i j k : ℂ) * (su2Lie (v i) * su2Lie (v j) * su2Lie (v k)).trace =
        ((12 * det3 (v 0) (v 1) (v 2) : ℝ) : ℂ) := by
  simp_rw [trace_su2Lie_triple]
  simp only [Fin.sum_univ_three, eps3, eps3Int, sgn3, det3]
  norm_num
  push_cast
  ring

/-- 3D cross product `u × v` on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Product law in `su(2)`: `(i u · σ)(i v · σ) = -(u · v) I - i (u × v) · σ`. -/
lemma su2Lie_mul_su2Lie (u v : Fin 3 → ℝ) :
    su2Lie u * su2Lie v =
      -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2) • (1 : Mat2C) - su2Lie (cross3 u v) := by
  rw [su2Lie_apply, su2Lie_apply, su2Lie_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, cross3, Complex.real_smul] <;> ring

/-- The `su(2)` Lie algebra embedding `v ↦ i (v · σ)` as a continuous `ℝ`-linear map. -/
def su2LieCLM : (Fin 3 → ℝ) →L[ℝ] Mat2C :=
  LinearMap.mkContinuous
    { toFun := su2Lie
      map_add' := fun u v => by
        ext i j; rw [su2Lie_apply, su2Lie_apply, su2Lie_apply]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun t v => by
        ext i j; rw [su2Lie_apply, su2Lie_apply]
        fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring }
    2 (fun v => by
      rw [Matrix.norm_le_iff (by positivity)]
      intro i j
      have h0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
      have h1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
      have h2 : ‖v 2‖ ≤ ‖v‖ := norm_le_pi_norm v 2
      change ‖su2Lie v i j‖ ≤ 2 * ‖v‖
      rw [su2Lie_apply]
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
      · calc ‖Complex.I * (v 2 : ℂ)‖ = ‖v 2‖ := by simp
          _ ≤ 2 * ‖v‖ := by linarith [norm_nonneg v]
      · calc ‖(v 1 : ℂ) + Complex.I * (v 0 : ℂ)‖ ≤ ‖(v 1 : ℂ)‖ + ‖Complex.I * (v 0 : ℂ)‖ :=
              norm_add_le _ _
          _ = ‖v 1‖ + ‖v 0‖ := by simp
          _ ≤ 2 * ‖v‖ := by linarith
      · calc ‖-(v 1 : ℂ) + Complex.I * (v 0 : ℂ)‖ ≤ ‖-(v 1 : ℂ)‖ + ‖Complex.I * (v 0 : ℂ)‖ :=
              norm_add_le _ _
          _ = ‖v 1‖ + ‖v 0‖ := by simp
          _ ≤ 2 * ‖v‖ := by linarith
      · calc ‖-Complex.I * (v 2 : ℂ)‖ = ‖v 2‖ := by simp
          _ ≤ 2 * ‖v‖ := by linarith [norm_nonneg v])

/-- Exact polynomial determinant identity for radial hedgehog frames `p x_k x + q e_k + t (x × e_k)`. -/
lemma det3_hedgehog_poly (x : Fin 3 → ℝ) (p q t : ℝ) :
    det3
      (fun a => p * x 0 * x a + q * (if (0 : Fin 3) = a then 1 else 0) +
        t * cross3 x (Pi.single 0 1) a)
      (fun a => p * x 1 * x a + q * (if (1 : Fin 3) = a then 1 else 0) +
        t * cross3 x (Pi.single 1 1) a)
      (fun a => p * x 2 * x a + q * (if (2 : Fin 3) = a then 1 else 0) +
        t * cross3 x (Pi.single 2 1) a) =
      (q + p * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) *
        (q ^ 2 + t ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
  simp [det3, cross3]
  ring

/-! ## Section 2: Quaternions and Concrete `SU(2)` Matrices -/

/-- Squared Euclidean norm of a quaternion `q : Fin 4 → ℝ`. -/
def quatNormSq (q : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, (q μ) ^ 2

/-- Quaternion conjugation `q̄ = (q₀, -q₁, -q₂, -q₃)`. -/
def quatConj (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, -q 1, -q 2, -q 3]

/-- Quaternion multiplication compatible with `su2OfQuat q * su2OfQuat p = su2OfQuat (quatMul q p)`. -/
def quatMul (q p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0 * p 0 - q 1 * p 1 - q 2 * p 2 - q 3 * p 3,
    q 0 * p 1 + q 1 * p 0 - q 2 * p 3 + q 3 * p 2,
    q 0 * p 2 + q 2 * p 0 - q 3 * p 1 + q 1 * p 3,
    q 0 * p 3 + q 3 * p 0 - q 1 * p 2 + q 2 * p 1]

/-- Realization of a quaternion `q : Fin 4 → ℝ` as a `2 × 2` complex matrix
`q₀ I + i (q₁ σ₁ + q₂ σ₂ + q₃ σ₃)`. -/
def su2OfQuat (q : Fin 4 → ℝ) : Mat2C :=
  (q 0 : ℂ) • (1 : Mat2C) +
    Complex.I • ((q 1 : ℂ) • pauli1 + (q 2 : ℂ) • pauli2 + (q 3 : ℂ) • pauli3)

lemma su2OfQuat_apply (q : Fin 4 → ℝ) :
    su2OfQuat q =
      !![(q 0 : ℂ) + Complex.I * (q 3 : ℂ), (q 2 : ℂ) + Complex.I * (q 1 : ℂ);
         -(q 2 : ℂ) + Complex.I * (q 1 : ℂ), (q 0 : ℂ) - Complex.I * (q 3 : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [su2OfQuat, pauli1, pauli2, pauli3]

lemma su2OfQuat_det (q : Fin 4 → ℝ) :
    (su2OfQuat q).det = (quatNormSq q : ℂ) := by
  rw [su2OfQuat_apply, Matrix.det_fin_two_of]
  simp only [quatNormSq, Fin.sum_univ_four, Complex.ofReal_add, Complex.ofReal_pow]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma su2OfQuat_conjTranspose (q : Fin 4 → ℝ) :
    (su2OfQuat q)ᴴ = su2OfQuat (quatConj q) := by
  rw [su2OfQuat_apply, su2OfQuat_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [Matrix.conjTranspose_apply, quatConj]; try ring)

theorem su2OfQuat_mul (q p : Fin 4 → ℝ) :
    su2OfQuat q * su2OfQuat p = su2OfQuat (quatMul q p) := by
  rw [su2OfQuat_apply, su2OfQuat_apply, su2OfQuat_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, quatMul]; ring_nf; simp [Complex.I_sq]; ring)

theorem su2OfQuat_conjTranspose_mul_self (q : Fin 4 → ℝ) :
    (su2OfQuat q)ᴴ * su2OfQuat q = (quatNormSq q : ℂ) • (1 : Mat2C) := by
  rw [su2OfQuat_conjTranspose, su2OfQuat_mul, su2OfQuat_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [quatConj, quatMul, quatNormSq, Fin.sum_univ_four]; try ring)

theorem su2OfQuat_mul_conjTranspose_self (q : Fin 4 → ℝ) :
    su2OfQuat q * (su2OfQuat q)ᴴ = (quatNormSq q : ℂ) • (1 : Mat2C) := by
  rw [su2OfQuat_conjTranspose, su2OfQuat_mul, su2OfQuat_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [quatConj, quatMul, quatNormSq, Fin.sum_univ_four]; try ring)

theorem su2OfQuat_inv_eq_conjTranspose {q : Fin 4 → ℝ} (hq : quatNormSq q = 1) :
    (su2OfQuat q)⁻¹ = (su2OfQuat q)ᴴ := by
  apply Matrix.inv_eq_left_inv
  rw [su2OfQuat_conjTranspose_mul_self, hq, Complex.ofReal_one, one_smul]

/-- Concrete membership in `SU(2)`: unitary `2 × 2` complex matrix of determinant `1`. -/
def IsSU2 (U : Mat2C) : Prop :=
  Uᴴ * U = 1 ∧ U.det = 1

lemma IsSU2.mul_conjTranspose_self {U : Mat2C} (hU : IsSU2 U) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hU.1

lemma isSU2_su2OfQuat {q : Fin 4 → ℝ} (hq : quatNormSq q = 1) : IsSU2 (su2OfQuat q) := by
  refine ⟨?_, ?_⟩
  · rw [su2OfQuat_conjTranspose_mul_self, hq, Complex.ofReal_one, one_smul]
  · rw [su2OfQuat_det, hq, Complex.ofReal_one]

lemma isSU2_one : IsSU2 (1 : Mat2C) := by simp [IsSU2]

lemma isSU2_conjTranspose {U : Mat2C} (hU : IsSU2 U) : IsSU2 Uᴴ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose, hU.mul_conjTranspose_self]
  · rw [Matrix.det_conjTranspose, hU.2, star_one]

lemma isSU2_mul {U V : Mat2C} (hU : IsSU2 U) (hV : IsSU2 V) : IsSU2 (U * V) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V, hU.1,
      Matrix.one_mul, hV.1]
  · rw [Matrix.det_mul, hU.2, hV.2, mul_one]

/-! ## Section 3: Continuous Matrix Operators and Fréchet Partial Derivatives -/

/-- Directional partial derivative `∂_i f(x) = Df(x)(e_i)` for a map on `Fin 3 → ℝ`. -/
def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (i : Fin 3) (x : Fin 3 → ℝ) : E :=
  fderiv ℝ f x (Pi.single i 1)

/-- Matrix multiplication on `Mat2C` as a continuous `ℝ`-bilinear map. -/
def matMulBL : Mat2C →L[ℝ] Mat2C →L[ℝ] Mat2C :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun A B : Mat2C => A * B)
      (fun A₁ A₂ B => Matrix.add_mul A₁ A₂ B)
      (fun r A B => by ext a b; simp [Matrix.mul_apply, mul_assoc])
      (fun A B₁ B₂ => Matrix.mul_add A B₁ B₂)
      (fun r A B => by ext a b; simp [Matrix.mul_apply, mul_left_comm]))
    2 (fun A B => by
      rw [Matrix.norm_le_iff (by positivity)]
      intro a b
      calc ‖(A * B) a b‖ = ‖∑ c : Fin 2, A a c * B c b‖ := by simp [Matrix.mul_apply]
        _ ≤ ∑ c : Fin 2, ‖A a c * B c b‖ := norm_sum_le _ _
        _ ≤ ∑ _c : Fin 2, ‖A‖ * ‖B‖ := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [norm_mul]
            exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
              (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
        _ = 2 * ‖A‖ * ‖B‖ := by simp; ring)

/-- Conjugate transpose on `Mat2C` as a continuous `ℝ`-linear map. -/
def matAdjCLM : Mat2C →L[ℝ] Mat2C :=
  LinearMap.mkContinuous
    { toFun := fun A => Aᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by
        ext a b; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
    1 (fun A => by
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg _)]
      intro a b
      simpa [Matrix.conjTranspose_apply] using
        Matrix.norm_entry_le_entrywise_sup_norm A (i := b) (j := a))

/-- Matrix trace on `Mat2C` as a continuous `ℝ`-linear map. -/
def matTraceCLM : Mat2C →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => A.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r A => by
        simp [Matrix.trace, Matrix.diag, Complex.real_smul] }
    2 (fun A => by
      calc ‖A.trace‖ = ‖∑ a : Fin 2, A a a‖ := rfl
        _ ≤ ∑ a : Fin 2, ‖A a a‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin 2, ‖A‖ :=
            Finset.sum_le_sum fun a _ => Matrix.norm_entry_le_entrywise_sup_norm A
        _ = 2 * ‖A‖ := by simp)

lemma partialDeriv_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 3 → ℝ) → E} {df : (Fin 3 → ℝ) →L[ℝ] E} {x : Fin 3 → ℝ}
    (hf : HasFDerivAt f df x) (i : Fin 3) :
    partialDeriv f i x = df (Pi.single i 1) := by
  rw [partialDeriv, hf.fderiv]

lemma partialDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv (fun y => f y + g y) i x = partialDeriv f i x + partialDeriv g i x := by
  simpa [partialDeriv] using
    congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] E => L (Pi.single i 1)) (fderiv_fun_add hf hg)

lemma partialDeriv_const_mul_complex {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (c : ℂ)
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv (fun y => c * f y) i x = c * partialDeriv f i x := by
  have hL : HasFDerivAt (fun y => c * f y)
      ((ContinuousLinearMap.lsmul ℝ ℂ c).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.lsmul ℝ ℂ c).hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt hL i]; rfl

lemma partialDeriv_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 3) :
    partialDeriv (fun y => ∑ a ∈ s, f a y) i x = ∑ a ∈ s, partialDeriv (f a) i x := by
  have hF : HasFDerivAt (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt hF i]; simp [partialDeriv]

lemma matMulBL_apply (A B : Mat2C) : matMulBL A B = A * B := rfl

lemma hasFDerivAt_mat_mul {f g : (Fin 3 → ℝ) → Mat2C} {df dg : (Fin 3 → ℝ) →L[ℝ] Mat2C}
    {x : Fin 3 → ℝ} (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y => f y * g y)
      ((matMulBL.isBoundedBilinearMap.deriv (f x, g x)).comp (df.prod dg)) x := by
  change HasFDerivAt ((fun p : Mat2C × Mat2C => matMulBL p.1 p.2) ∘ fun y => (f y, g y)) _ x
  exact (matMulBL.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)

lemma differentiableAt_mat_mul {f g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x :=
  (hasFDerivAt_mat_mul hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

lemma partialDeriv_mat_mul {f g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv (fun y => f y * g y) i x =
      partialDeriv f i x * g x + f x * partialDeriv g i x := by
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_mat_mul hf.hasFDerivAt hg.hasFDerivAt) i]
  change matMulBL (f x) (partialDeriv g i x) + matMulBL (partialDeriv f i x) (g x) = _
  rw [matMulBL_apply, matMulBL_apply, add_comm]

lemma differentiableAt_mat_conjTranspose {f : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y)ᴴ) x :=
  (matAdjCLM.hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt

lemma differentiableAt_mat_trace {f : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).trace) x :=
  (matTraceCLM.hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt

lemma partialDeriv_mat_trace {f : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv (fun y => (f y).trace) i x = (partialDeriv f i x).trace := by
  have h : HasFDerivAt (fun y => (f y).trace) (matTraceCLM.comp (fderiv ℝ f x)) x :=
    matTraceCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt h i]; rfl

lemma partialDeriv_mat_const_mul {f : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (C : Mat2C) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv (fun y => C * f y) i x = C * partialDeriv f i x := by
  rw [partialDeriv_mat_mul (differentiableAt_const C) hf i]; simp [partialDeriv]

lemma partialDeriv_mat_mul_const {f : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (C : Mat2C) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv (fun y => f y * C) i x = partialDeriv f i x * C := by
  rw [partialDeriv_mat_mul hf (differentiableAt_const C) i]; simp [partialDeriv]

/-- Derivative of the adjoint of a unitary matrix field: `∂_i (gᴴ) = - gᴴ (∂_i g) gᴴ`. -/
lemma partialDeriv_unitary_conjTranspose {g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg_unit : ∀ y, (g y)ᴴ * g y = 1) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv (fun y => (g y)ᴴ) i x = -(g x)ᴴ * partialDeriv g i x * (g x)ᴴ := by
  have hzero : partialDeriv (fun y => (g y)ᴴ * g y) i x = 0 := by
    rw [show (fun y => (g y)ᴴ * g y) = fun _ => (1 : Mat2C) from funext hg_unit]
    simp [partialDeriv]
  rw [partialDeriv_mat_mul (differentiableAt_mat_conjTranspose hg) hg i] at hzero
  have hR : g x * (g x)ᴴ = 1 := mul_eq_one_comm.mp (hg_unit x)
  have hmul := congrArg (fun M => M * (g x)ᴴ) hzero
  simp only [Matrix.add_mul, Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.zero_mul] at hmul
  have heq : partialDeriv (fun y => (g y)ᴴ) i x = -((g x)ᴴ * (partialDeriv g i x * (g x)ᴴ)) :=
    eq_neg_of_add_eq_zero_left hmul
  rw [heq, ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.neg_mul]

/-- Symmetry of mixed second partial derivatives for a `C²` map. -/
lemma partialDeriv_comm_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    partialDeriv (partialDeriv f k) j x = partialDeriv (partialDeriv f j) k x := by
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp : ∀ l : Fin 3,
      HasFDerivAt (partialDeriv f l)
        ((ContinuousLinearMap.apply ℝ E (Pi.single l 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    fun l => by
      change HasFDerivAt ((fun L : (Fin 3 → ℝ) →L[ℝ] E => L (Pi.single l 1)) ∘ fderiv ℝ f) _ x
      exact (ContinuousLinearMap.apply ℝ E (Pi.single l 1)).hasFDerivAt.comp x hfd.hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt (hcomp k) j, partialDeriv_of_hasFDerivAt (hcomp j) k]
  exact hsym (Pi.single j 1) (Pi.single k 1)

/-- Differentiability of each first partial derivative of a `C²` map. -/
lemma differentiableAt_partialDeriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (k : Fin 3) :
    DifferentiableAt ℝ (partialDeriv f k) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ E (Pi.single k 1)).hasFDerivAt.comp x
    hfd.hasFDerivAt).differentiableAt

/-! ## Section 4: Maurer–Cartan Winding Density and Left/Right Invariance -/

/-- Left-invariant Maurer–Cartan 1-form `L_i(x) = g(x)ᴴ ∂_i g(x)`. -/
def mcForm (g : (Fin 3 → ℝ) → Mat2C) (i : Fin 3) (x : Fin 3 → ℝ) : Mat2C :=
  (g x)ᴴ * partialDeriv g i x

/-- Unnormalized complex Maurer–Cartan 3-form trace `∑ ε_{ijk} Tr(L_i L_j L_k)`. -/
def wzTraceSum (g : (Fin 3 → ℝ) → Mat2C) (x : Fin 3 → ℝ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    (eps3 i j k : ℂ) * (mcForm g i x * mcForm g j x * mcForm g k x).trace

/-- Normalized real Maurer–Cartan / Wess–Zumino winding density on `ℝ³`:
`wzDensity g x = (1 / (24 π²)) ∑ ε_{ijk} Re Tr((gᴴ ∂_i g)(gᴴ ∂_j g)(gᴴ ∂_k g))`. -/
def wzDensity (g : (Fin 3 → ℝ) → Mat2C) (x : Fin 3 → ℝ) : ℝ :=
  (1 / (24 * Real.pi ^ 2)) * (wzTraceSum g x).re

lemma wzDensity_eq_sum (g : (Fin 3 → ℝ) → Mat2C) (x : Fin 3 → ℝ) :
    wzDensity g x =
      (1 / (24 * Real.pi ^ 2)) *
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          eps3 i j k * (mcForm g i x * mcForm g j x * mcForm g k x).trace.re := by
  simp only [wzDensity, wzTraceSum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma mcForm_left_mul {U : Mat2C} (hU : Uᴴ * U = 1) {g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    mcForm (fun y => U * g y) i x = mcForm g i x := by
  simp only [mcForm, partialDeriv_mat_const_mul U hg i, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

/-- Exact left-invariance of `wzDensity` under constant `U ∈ SU(2)`. -/
theorem wzDensity_left_mul {U : Mat2C} (hU : Uᴴ * U = 1) {g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    wzDensity (fun y => U * g y) x = wzDensity g x := by
  simp only [wzDensity, wzTraceSum, mcForm_left_mul hU hg]

lemma mcForm_right_mul (U : Mat2C) {g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    mcForm (fun y => g y * U) i x = Uᴴ * mcForm g i x * U := by
  simp only [mcForm, partialDeriv_mat_mul_const U hg i, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Exact right-invariance of `wzDensity` under constant `U ∈ SU(2)`. -/
theorem wzDensity_right_mul {U : Mat2C} (hU : Uᴴ * U = 1) {g : (Fin 3 → ℝ) → Mat2C} {x : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    wzDensity (fun y => g y * U) x = wzDensity g x := by
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have htr : wzTraceSum (fun y => g y * U) x = wzTraceSum g x := by
    unfold wzTraceSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => congrArg ((eps3 i j k : ℂ) * ·) ?_
    rw [mcForm_right_mul U hg i, mcForm_right_mul U hg j, mcForm_right_mul U hg k]
    have hprod :
        (Uᴴ * mcForm g i x * U) * (Uᴴ * mcForm g j x * U) * (Uᴴ * mcForm g k x * U) =
          Uᴴ * (mcForm g i x * mcForm g j x * mcForm g k x) * U := by
      calc _ = Uᴴ * mcForm g i x * (U * Uᴴ) * mcForm g j x * (U * Uᴴ) * mcForm g k x * U := by
                simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUR, Matrix.one_mul]
  simp only [wzDensity, htr]

/-! ## Section 5: Euclidean Norm on `Fin 3 → ℝ` and Radial Derivatives -/

/-- Squared Euclidean norm `r²(x) = x₀² + x₁² + x₂²` on `Fin 3 → ℝ`. -/
def r2 (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (x i) ^ 2

/-- Euclidean norm `r(x) = √(x₀² + x₁² + x₂²)` on `Fin 3 → ℝ`. -/
def eucNorm (x : Fin 3 → ℝ) : ℝ := Real.sqrt (r2 x)

lemma r2_nonneg (x : Fin 3 → ℝ) : 0 ≤ r2 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma r2_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < r2 x := by
  have hne : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  rcases hne with ⟨i, hi⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun j : Fin 3 => (x j) ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

lemma eucNorm_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < eucNorm x :=
  Real.sqrt_pos.mpr (r2_pos_of_ne_zero hx)

lemma eucNorm_sq (x : Fin 3 → ℝ) : (eucNorm x) ^ 2 = r2 x :=
  Real.sq_sqrt (r2_nonneg x)

/-- Coordinate projection `Fin 3 → ℝ →L[ℝ] ℝ`. -/
abbrev proj3 (l : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l

lemma hasFDerivAt_r2 (x : Fin 3 → ℝ) :
    HasFDerivAt r2 (∑ l : Fin 3, (2 * x l) • proj3 l) x := by
  unfold r2
  have hterm : ∀ l : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => (y l) ^ 2) ((2 * x l) • proj3 l) x :=
    fun l => by simpa [pow_one, mul_smul] using (proj3 l).hasFDerivAt.pow 2
  simpa using HasFDerivAt.fun_sum fun l _ => hterm l

lemma hasFDerivAt_eucNorm {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    HasFDerivAt eucNorm ((1 / (2 * eucNorm x)) • ∑ l : Fin 3, (2 * x l) • proj3 l) x := by
  change HasFDerivAt (Real.sqrt ∘ r2) _ x
  exact (Real.hasDerivAt_sqrt (r2_pos_of_ne_zero hx).ne').comp_hasFDerivAt x (hasFDerivAt_r2 x)

lemma partialDeriv_eucNorm {x : Fin 3 → ℝ} (hx : x ≠ 0) (k : Fin 3) :
    partialDeriv eucNorm k x = x k / eucNorm x := by
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_eucNorm hx) k]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, proj3,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [(eucNorm_pos_of_ne_zero hx).ne']

end EverythingIsALie.Gauge.ChernSimonsWindingBase
