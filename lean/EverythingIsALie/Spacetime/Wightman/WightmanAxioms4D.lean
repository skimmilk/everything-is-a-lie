/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.DiscreteLorentzAndDiracCPT
import EverythingIsALie.Spacetime.Wigner.SNAGExistence
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# 4D Wightman Axioms, Complex Lorentz Extended Tube, and Spinor Representations

1. **Complexified Minkowski Space & Extended Tube:** Light cones `ClosedForwardCone`,
   `OpenForwardCone`, forward tube `ForwardTube = {z | -Im z ∈ V₊}`, `SL(2, ℂ) × SL(2, ℂ)`
   complex Lorentz action `complexLorentzAct` extending `sl2Act`, extended tube `ExtendedTube`,
   explicit Jost-point embedding `spacelike_mem_extendedTube`, and `minkQuadC ≠ 0` on `ExtendedTube`.
2. **Finite-Dimensional `SL(2, ℂ)` Spinor Representations (`SpinorRep d`):** Holomorphic
   `SL(2, ℂ) × SL(2, ℂ)` representations with real restriction `ρ(A) = ρ_ℂ(A, (A⁻¹)ᴴ)`,
   adjoint compatibility `ρ(A)ᴴ = ρ_ℂ(Aᴴ, A⁻¹)`, central spin parity `ρ(-1) = (-1)^s • 1`,
   tensor product combinator realizing all `(j₁, j₂)` representations, and concrete instances
   for scalar `(0, 0)`, left/right Weyl `(1/2, 0)` & `(0, 1/2)`, Dirac `(1/2, 0) ⊕ (0, 1/2)`,
   and 4-vector `(1/2, 1/2)`.
3. **Schwartz Test Functions & 4D Wightman Field Theory (`WightmanField4D`):** Poincaré action
   on `TestFn4D := SchwartzMap Momentum ℂ`, Minkowski Fourier transforms, Källén–Lehmann
   2-point spectral structure `KallenLehmannTwoPoint`, full Wightman axioms (unitary Poincaré
   representation, SNAG forward-cone spectral condition, invariant vacuum, dense Poincaré-invariant
   domain, adjoint relation, Poincaré covariance, 2-point positivity), and locality predicates.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner
open Matrix MeasureTheory
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

private lemma mul_two_mat (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Section 1: Light Cones, Forward Tube, and `SL(2, ℂ) × SL(2, ℂ)` Extended Tube -/

/-- Closed forward light cone `V̄₊ = { p ∈ ℝ^{1,3} | p₀ ≥ 0 ∧ p² ≥ 0 }`. -/
def ClosedForwardCone : Set Momentum := { p | 0 ≤ p 0 ∧ 0 ≤ minkNormSq p }
/-- Open forward light cone `V₊ = { y ∈ ℝ^{1,3} | y₀ > 0 ∧ y² > 0 }`. -/
def OpenForwardCone : Set Momentum := { y | 0 < y 0 ∧ 0 < minkNormSq y }
/-- Spacelike region `{ ξ ∈ ℝ^{1,3} | ξ² < 0 }`. -/
def SpacelikeSet : Set Momentum := { ξ | minkNormSq ξ < 0 }
/-- Forward tube `𝒯₁ = { z ∈ ℂ⁴ | -Im z ∈ V₊ }`. -/
def ForwardTube : Set (Fin 4 → ℂ) := { z | (fun μ => -(z μ).im) ∈ OpenForwardCone }
/-- Real embedding `ℝ⁴ ↪ ℂ⁴` and purely imaginary timelike point `(-i r, 0, 0, 0) ∈ 𝒯₁`. -/
def realVecC (x : Momentum) : Fin 4 → ℂ := fun μ => (x μ : ℂ)
def pureImagTime (r : ℝ) : Fin 4 → ℂ := fun μ => if μ = 0 then -I * (r : ℂ) else 0
/-- Complexified Minkowski bilinear pairing `p · z` and quadratic form `z²`. -/
def minkDotC (p : Momentum) (z : Fin 4 → ℂ) : ℂ :=
  (p 0 : ℂ) * z 0 - (p 1 : ℂ) * z 1 - (p 2 : ℂ) * z 2 - (p 3 : ℂ) * z 3
def minkQuadC (z : Fin 4 → ℂ) : ℂ := z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2

lemma minkQuadC_realVecC (x : Momentum) : minkQuadC (realVecC x) = (minkNormSq x : ℂ) := by
  simp only [minkQuadC, realVecC, minkNormSq_eq]; push_cast; ring
lemma minkQuadC_neg (z : Fin 4 → ℂ) : minkQuadC (-z) = minkQuadC z := by
  simp only [minkQuadC, Pi.neg_apply]; ring
lemma minkQuadC_pureImagTime (r : ℝ) : minkQuadC (pureImagTime r) = -((r : ℂ) ^ 2) := by
  simp [minkQuadC, pureImagTime]; linear_combination ((r : ℂ) ^ 2) * Complex.I_sq
lemma minkDotC_pureImagTime (p : Momentum) (r : ℝ) :
    -I * minkDotC p (pureImagTime r) = (-(r * p 0) : ℝ) := by
  simp [minkDotC, pureImagTime]; linear_combination (p 0 : ℂ) * (r : ℂ) * Complex.I_sq
lemma pureImagTime_mem_forwardTube {r : ℝ} (hr : 0 < r) : pureImagTime r ∈ ForwardTube :=
  ⟨by simp [pureImagTime, hr], by simp [minkNormSq_eq, pureImagTime]; positivity⟩
lemma closedForwardCone_measurable : MeasurableSet ClosedForwardCone := by
  have hcont : Continuous minkNormSq := by unfold minkNormSq minkDot; fun_prop
  exact (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
    (isClosed_le continuous_const hcont).measurableSet

/-- Positive lower bound `p · y ≥ (y₀ - √(y₁² + y₂² + y₃²)) p₀ ≥ 0` for `p ∈ V̄₊, y ∈ V₊`. -/
theorem minkDot_nonneg_of_forwardCone {p y : Momentum}
    (hp : p ∈ ClosedForwardCone) (hy : y ∈ OpenForwardCone) :
    (y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) * p 0 ≤ minkDot p y ∧
      0 < y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
  have hy2 := hy.2; rw [minkNormSq_eq] at hy2
  have hp2 := hp.2; rw [minkNormSq_eq] at hp2
  have hsy_lt : Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) < y 0 := by
    rw [← Real.sqrt_sq hy.1.le]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hcs : (p 1 * y 1 + p 2 * y 2 + p 3 * y 3) ^ 2 ≤
      (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
    nlinarith [sq_nonneg (p 1 * y 2 - p 2 * y 1), sq_nonneg (p 1 * y 3 - p 3 * y 1),
               sq_nonneg (p 2 * y 3 - p 3 * y 2)]
  have hcs2 : (p 1 * y 1 + p 2 * y 2 + p 3 * y 3) ^ 2 ≤
      (p 0 * Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hnn : 0 ≤ p 0 * Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := mul_nonneg hp.1 (Real.sqrt_nonneg _)
  have hdot_le : p 1 * y 1 + p 2 * y 2 + p 3 * y 3 ≤ p 0 * Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
    nlinarith [sq_nonneg (p 1 * y 1 + p 2 * y 2 + p 3 * y 3 - p 0 * Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2))]
  exact ⟨by unfold minkDot; linarith, by linarith⟩

/-- Complexified Pauli matrices `z_μ σ^μ`, `z_μ σ̄^μ`, and inverse `unhermC`. -/
def hermMatC (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 0 + z 3, z 1 - I * z 2; z 1 + I * z 2, z 0 - z 3]
def hermMatBarC (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 0 - z 3, -(z 1 - I * z 2); -(z 1 + I * z 2), z 0 + z 3]
def unhermC (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2, I * (M 0 1 - M 1 0) / 2, (M 0 0 - M 1 1) / 2]

lemma hermMatC_realVecC (x : Momentum) : hermMatC (realVecC x) = hermMat x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatC, realVecC, hermMat]
lemma hermMatC_neg (z : Fin 4 → ℂ) : hermMatC (-z) = -hermMatC z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatC] <;> ring
lemma hermMatBarC_neg (z : Fin 4 → ℂ) : hermMatBarC (-z) = -hermMatBarC z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatBarC] <;> ring
lemma hermMatC_pureImagTime (r : ℝ) :
    hermMatC (pureImagTime r) = (-I * (r : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatC, pureImagTime]
lemma hermMatBarC_pureImagTime (r : ℝ) :
    hermMatBarC (pureImagTime r) = (-I * (r : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatBarC, pureImagTime]
lemma unhermC_hermMatC (z : Fin 4 → ℂ) : unhermC (hermMatC z) = z := by
  ext μ; fin_cases μ <;> simp [unhermC, hermMatC]; ring_nf; simp [Complex.I_sq]
lemma hermMatC_unhermC (M : Matrix (Fin 2) (Fin 2) ℂ) : hermMatC (unhermC M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatC, unhermC] <;> ring_nf <;>
    (simp [Complex.I_sq]; ring)
lemma det_hermMatC (z : Fin 4 → ℂ) : (hermMatC z).det = minkQuadC z := by
  rw [hermMatC, Matrix.det_fin_two, minkQuadC]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (z 2) ^ 2 * Complex.I_sq

/-- Automorphism `A ↦ (A⁻¹)ᴴ` of `SL(2, ℂ)` and real embedding `SL(2, ℂ) ↪ SL(2, ℂ) × SL(2, ℂ)`. -/
def sl2cAdjInv : SL2C →* SL2C where
  toFun A := ⟨(A⁻¹).1ᴴ, by rw [Matrix.det_conjTranspose, (A⁻¹).2]; simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (by
    change ((A * B)⁻¹).1ᴴ = (A⁻¹).1ᴴ * (B⁻¹).1ᴴ
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul])
lemma sl2cAdjInv_inv (A : SL2C) : (sl2cAdjInv A)⁻¹.1 = A.1ᴴ := by
  have hmul : (sl2cAdjInv A).1 * A.1ᴴ = 1 := by
    change (A⁻¹).1ᴴ * A.1ᴴ = 1
    rw [← Matrix.conjTranspose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; simp
  have h := congr_arg ((sl2cAdjInv A)⁻¹.1 * ·) hmul
  rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at h; exact h.symm
lemma sl2cAdjInv_neg_one : sl2cAdjInv (-1) = -1 :=
  Subtype.ext (by change ((-1 : SL2C)⁻¹).1ᴴ = (-1 : SL2C).1; simp)
def realSL2CEmbed : SL2C →* SL2C × SL2C where
  toFun A := (A, sl2cAdjInv A)
  map_one' := Prod.ext rfl sl2cAdjInv.map_one
  map_mul' A B := Prod.ext rfl (sl2cAdjInv.map_mul A B)
lemma realSL2CEmbed_neg_one : realSL2CEmbed (-1) = (-1, -1) := Prod.ext rfl sl2cAdjInv_neg_one

/-- Complex Lorentz action of `SL(2, ℂ) × SL(2, ℂ)` on `ℂ⁴` via `Z ↦ A Z B⁻¹`. -/
def complexLorentzAct (A B : SL2C) (z : Fin 4 → ℂ) : Fin 4 → ℂ := unhermC (A.1 * hermMatC z * (B⁻¹).1)
lemma hermMatC_complexLorentzAct (A B : SL2C) (z : Fin 4 → ℂ) :
    hermMatC (complexLorentzAct A B z) = A.1 * hermMatC z * (B⁻¹).1 := hermMatC_unhermC _
lemma complexLorentzAct_one (z : Fin 4 → ℂ) : complexLorentzAct 1 1 z = z := by
  simp [complexLorentzAct, unhermC_hermMatC]
lemma complexLorentzAct_mul (A₁ B₁ A₂ B₂ : SL2C) (z : Fin 4 → ℂ) :
    complexLorentzAct (A₁ * A₂) (B₁ * B₂) z = complexLorentzAct A₁ B₁ (complexLorentzAct A₂ B₂ z) := by
  unfold complexLorentzAct
  rw [hermMatC_unhermC, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]; simp only [Matrix.mul_assoc]
lemma complexLorentzAct_preserves_minkQuadC (A B : SL2C) (z : Fin 4 → ℂ) :
    minkQuadC (complexLorentzAct A B z) = minkQuadC z := by
  rw [← det_hermMatC, hermMatC_complexLorentzAct, Matrix.det_mul, Matrix.det_mul,
    A.2, (B⁻¹).2, det_hermMatC]; ring
lemma complexLorentzAct_real_eq_sl2Act (A : SL2C) (x : Momentum) :
    complexLorentzAct A (sl2cAdjInv A) (realVecC x) = realVecC (sl2Act A x) := by
  have h : hermMatC (complexLorentzAct A (sl2cAdjInv A) (realVecC x)) = hermMatC (realVecC (sl2Act A x)) := by
    rw [hermMatC_complexLorentzAct, sl2cAdjInv_inv, hermMatC_realVecC, hermMatC_realVecC,
      ← lorentzMat_mulVec_eq_sl2Act, hermMat_lorentzMat_mulVec]
  simpa [unhermC_hermMatC] using congr_arg unhermC h
lemma complexLorentzAct_neg_one_one (z : Fin 4 → ℂ) : complexLorentzAct (-1) 1 z = -z := by
  have h : hermMatC (complexLorentzAct (-1) 1 z) = hermMatC (-z) := by
    rw [hermMatC_complexLorentzAct, hermMatC_neg]; simp
  simpa [unhermC_hermMatC] using congr_arg unhermC h

lemma hermMatBarC_complexLorentzAct (A B : SL2C) (z : Fin 4 → ℂ) :
    hermMatBarC (complexLorentzAct A B z) = B.1 * hermMatBarC z * (A⁻¹).1 := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hnegS : -S = !![0, -1; 1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS1 : (-S) * S = 1 := by rw [hnegS, mul_two_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have htr (a b c d : ℂ) : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = !![a, c; b, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hbar (w : Fin 4 → ℂ) : hermMatBarC w = S * (hermMatC w)ᵀ * (-S) := by
    rw [hermMatC, htr, hnegS, mul_two_mat, mul_two_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatBarC]
  have hinv (X : SL2C) : (X⁻¹).1 = S * X.1ᵀ * (-S) := by
    have hmul : X.1 * (S * X.1ᵀ * (-S)) = 1 := by
      have hd := X.2; rw [Matrix.det_fin_two] at hd
      rw [Matrix.eta_fin_two X.1, htr, hnegS, mul_two_mat, mul_two_mat, mul_two_mat]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination hd | ring
    have h := congr_arg ((X⁻¹).1 * ·) hmul
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at h; exact h.symm
  have hB : B.1 = S * (B⁻¹).1ᵀ * (-S) := by simpa using hinv B⁻¹
  rw [hbar, hermMatC_complexLorentzAct, hB, hbar z, hinv A]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (-S) S, hS1, Matrix.one_mul, ← Matrix.mul_assoc (-S) S, hS1, Matrix.one_mul]

/-- The complex Lorentz matrix `Λ_ℂ(A, B) ∈ Mat₄(ℂ)` representing `complexLorentzAct A B`. -/
def complexLorentzMat (A B : SL2C) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ν => complexLorentzAct A B (Pi.single ν 1) μ

lemma complexLorentzMat_mulVec (A B : SL2C) (z : Fin 4 → ℂ) :
    complexLorentzMat A B *ᵥ z = complexLorentzAct A B z := by
  have hlin : hermMatC z = ∑ ν : Fin 4, z ν • hermMatC (Pi.single ν 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatC, Fin.sum_univ_four, Pi.single_apply] <;> ring
  have hsum : A.1 * hermMatC z * (B⁻¹).1 =
      ∑ ν : Fin 4, z ν • (A.1 * hermMatC (Pi.single ν 1) * (B⁻¹).1) := by
    rw [hlin, Matrix.mul_sum, Matrix.sum_mul]; exact Finset.sum_congr rfl fun ν _ => by simp
  have hunh (M N : Matrix (Fin 2) (Fin 2) ℂ) : unhermC (M + N) = unhermC M + unhermC N := by
    ext μ; fin_cases μ <;> simp [unhermC] <;> ring
  have hsmul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : unhermC (c • M) = c • unhermC M := by
    ext μ; fin_cases μ <;> simp [unhermC] <;> ring
  unfold complexLorentzAct
  rw [hsum, Fin.sum_univ_four, hunh, hunh, hunh, hsmul, hsmul, hsmul, hsmul]
  ext μ; simp [Matrix.mulVec, dotProduct, complexLorentzMat, complexLorentzAct, Fin.sum_univ_four, mul_comm]

lemma complexLorentzMat_one : complexLorentzMat 1 1 = 1 := by
  ext μ ν; have h := congr_fun (complexLorentzMat_mulVec 1 1 (Pi.single ν 1)) μ
  rw [complexLorentzAct_one] at h; simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using h
lemma complexLorentzMat_mul (A₁ B₁ A₂ B₂ : SL2C) :
    complexLorentzMat (A₁ * A₂) (B₁ * B₂) = complexLorentzMat A₁ B₁ * complexLorentzMat A₂ B₂ := by
  ext μ ν
  have h : (complexLorentzMat (A₁ * A₂) (B₁ * B₂) *ᵥ Pi.single ν 1) μ =
      ((complexLorentzMat A₁ B₁ * complexLorentzMat A₂ B₂) *ᵥ Pi.single ν 1) μ := by
    rw [← Matrix.mulVec_mulVec, complexLorentzMat_mulVec, complexLorentzMat_mulVec,
      complexLorentzMat_mulVec, complexLorentzAct_mul]
  simpa [Matrix.mulVec_single] using h
lemma complexLorentzMat_real (A : SL2C) :
    complexLorentzMat A (sl2cAdjInv A) = (lorentzMat A).map Complex.ofReal := by
  ext μ ν; have h := congr_fun (complexLorentzAct_real_eq_sl2Act A (Pi.single ν 1)) μ
  have h1 : realVecC (Pi.single ν 1) = Pi.single ν 1 := by ext k; by_cases hk : k = ν <;> simp [realVecC, hk]
  rw [h1, ← lorentzMat_mulVec_eq_sl2Act] at h; simpa [complexLorentzMat, realVecC, Matrix.mulVec_single] using h

lemma complexLorentzMat_real_conjTranspose (A : SL2C) :
    (complexLorentzMat A (sl2cAdjInv A))ᴴ = complexLorentzMat (sl2cAdjInv A)⁻¹ A⁻¹ := by
  have htr (x y : Momentum) :
      (hermMat x * hermMat y).trace = (2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) : ℂ) := by
    simp [hermMat, Matrix.trace_fin_two]; linear_combination -2 * (x 2 : ℂ) * (y 2 : ℂ) * Complex.I_sq
  have hdual (x y : Momentum) :
      (hermMatC (complexLorentzAct (sl2cAdjInv A)⁻¹ A⁻¹ (realVecC x)) * hermMat y).trace =
      (hermMat x * hermMat (lorentzMat A *ᵥ y)).trace := by
    rw [hermMatC_complexLorentzAct, sl2cAdjInv_inv, hermMatC_realVecC, hermMat_lorentzMat_mulVec, inv_inv]
    let M : Matrix (Fin 2) (Fin 2) ℂ := A.1
    have hcy := Matrix.trace_mul_comm Mᴴ (hermMat x * M * hermMat y)
    simpa only [M, Matrix.mul_assoc] using hcy
  ext μ ν
  rw [Matrix.conjTranspose_apply, complexLorentzMat_real, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  have hxy := hdual (Pi.single ν 1) (Pi.single μ 1)
  have hR : (hermMat (Pi.single ν 1) * hermMat (lorentzMat A *ᵥ Pi.single μ 1)).trace =
      2 * (lorentzMat A ν μ : ℂ) := by rw [htr]; fin_cases ν <;> simp [Matrix.mulVec_single]
  have hL : (hermMatC (complexLorentzAct (sl2cAdjInv A)⁻¹ A⁻¹ (realVecC (Pi.single ν 1))) *
      hermMat (Pi.single μ 1)).trace = 2 * complexLorentzMat (sl2cAdjInv A)⁻¹ A⁻¹ μ ν := by
    set w := complexLorentzAct (sl2cAdjInv A)⁻¹ A⁻¹ (realVecC (Pi.single ν 1))
    have hw : w μ = complexLorentzMat (sl2cAdjInv A)⁻¹ A⁻¹ μ ν := by
      have h1 : realVecC (Pi.single ν 1) = Pi.single ν 1 := by ext k; by_cases hk : k = ν <;> simp [realVecC, hk]
      simp [w, h1, complexLorentzMat]
    rw [← hw]; fin_cases μ <;> simp [hermMatC, hermMat, Matrix.trace_fin_two] <;> ring_nf; simp [Complex.I_sq]
  rw [hL, hR] at hxy; exact (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hxy).symm

/-- Extended tube `𝒯₁' = (SL(2, ℂ) × SL(2, ℂ)) · 𝒯₁` and Jost-point witness `diag(i, -i)`. -/
def ExtendedTube : Set (Fin 4 → ℂ) := { w | ∃ A B : SL2C, ∃ z ∈ ForwardTube, w = complexLorentzAct A B z }
lemma forwardTube_subset_extendedTube : ForwardTube ⊆ ExtendedTube :=
  fun z hz => ⟨1, 1, z, hz, (complexLorentzAct_one z).symm⟩
lemma extendedTube_invariant {w : Fin 4 → ℂ} (hw : w ∈ ExtendedTube) (A B : SL2C) :
    complexLorentzAct A B w ∈ ExtendedTube := by
  rcases hw with ⟨A', B', z, hz, rfl⟩; exact ⟨A * A', B * B', z, hz, (complexLorentzAct_mul A B A' B' z).symm⟩
def jostPointSL2C : SL2C := ⟨!![I, 0; 0, -I], by rw [Matrix.det_fin_two]; simp⟩

lemma jost_point_from_forwardTube (r : ℝ) :
    complexLorentzAct jostPointSL2C 1 (pureImagTime r) = realVecC (tachyonicRep r) := by
  have h : hermMatC (complexLorentzAct jostPointSL2C 1 (pureImagTime r)) =
      hermMatC (realVecC (tachyonicRep r)) := by
    rw [hermMatC_complexLorentzAct, hermMatC_pureImagTime, hermMatC_realVecC]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jostPointSL2C, hermMat, tachyonicRep, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination -(r : ℂ) * Complex.I_sq | linear_combination (r : ℂ) * Complex.I_sq
  simpa [unhermC_hermMatC] using congr_arg unhermC h

/-- Every real spacelike vector is a Jost point lying in the extended tube `𝒯₁'`. -/
theorem spacelike_mem_extendedTube {ξ : Momentum} (hξ : ξ ∈ SpacelikeSet) :
    realVecC ξ ∈ ExtendedTube := by
  obtain ⟨A, hA⟩ := sl2Act_tachyonic_transitive hξ
  set r := Real.sqrt (-minkNormSq ξ)
  refine ⟨A * jostPointSL2C, sl2cAdjInv A, pureImagTime r,
    pureImagTime_mem_forwardTube (Real.sqrt_pos.mpr (neg_pos.mpr hξ)), ?_⟩
  have h1 := complexLorentzAct_mul A (sl2cAdjInv A) jostPointSL2C 1 (pureImagTime r)
  rw [mul_one] at h1; rw [h1, jost_point_from_forwardTube, complexLorentzAct_real_eq_sl2Act, hA]

/-- The complex Minkowski quadratic form never vanishes on `ForwardTube` or `ExtendedTube`. -/
theorem minkQuadC_ne_zero_of_mem_forwardTube {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) : minkQuadC z ≠ 0 := by
  intro h0; set x : Momentum := fun μ => (z μ).re; set y : Momentum := fun μ => -(z μ).im
  have hz_eq (μ : Fin 4) : z μ = (x μ : ℂ) - I * (y μ : ℂ) := by apply Complex.ext <;> simp [x, y]
  have hre : minkNormSq x - minkNormSq y = 0 := by
    have h := congr_arg Complex.re h0; simp only [minkQuadC, hz_eq, Complex.zero_re] at h
    simp only [minkNormSq_eq, sq] at h ⊢; simp [Complex.mul_re, Complex.mul_im] at h; linarith
  have him : minkDot x y = 0 := by
    have h := congr_arg Complex.im h0; simp only [minkQuadC, hz_eq, Complex.zero_im] at h
    simp only [minkDot, sq] at h ⊢; simp [Complex.mul_re, Complex.mul_im] at h; linarith
  have hy_pos : 0 < minkNormSq y := hz.2; have hx_pos : 0 < minkNormSq x := by linarith
  have hcs : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
    nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
               sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hxy_eq : x 0 * y 0 = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by unfold minkDot at him; linarith
  rw [minkNormSq_eq] at hy_pos hx_pos
  have hmul : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) < x 0 ^ 2 * y 0 ^ 2 := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  rw [← hxy_eq] at hcs; nlinarith [mul_pow (x 0) (y 0) 2]

theorem minkQuadC_ne_zero_of_mem_extendedTube {w : Fin 4 → ℂ} (hw : w ∈ ExtendedTube) : minkQuadC w ≠ 0 := by
  rcases hw with ⟨A, B, z, hz, rfl⟩
  rw [complexLorentzAct_preserves_minkQuadC]; exact minkQuadC_ne_zero_of_mem_forwardTube hz

/-! ### Section 2: Finite-Dimensional `SL(2, ℂ)` Spinor Representations -/

/-- Finite-dimensional `SL(2, ℂ)` spinor representation with holomorphic `SL(2, ℂ) × SL(2, ℂ)`
extension and exact central parity `ρ(-1) = (-1)^parity • 1` (`Even parity` = integer spin,
`Odd parity` = half-integer spin). -/
structure SpinorRep (d : ℕ) where
  holoRep : SL2C × SL2C →* Matrix (Fin d) (Fin d) ℂ
  parity : ℕ
  adj_compat : ∀ A : SL2C, (holoRep (A, sl2cAdjInv A))ᴴ = holoRep ((sl2cAdjInv A)⁻¹, A⁻¹)
  map_neg_one : holoRep (-1, -1) = ((-1 : ℂ) ^ parity) • (1 : Matrix (Fin d) (Fin d) ℂ)

namespace SpinorRep
variable {d : ℕ} (ρ : SpinorRep d)

/-- Real `SL(2, ℂ)` restriction `A ↦ ρ_ℂ(A, (A⁻¹)ᴴ)` and holomorphic adjoint `ρ_ℂ(B⁻¹, A⁻¹)`. -/
def toRealRep : SL2C →* Matrix (Fin d) (Fin d) ℂ := ρ.holoRep.comp realSL2CEmbed
def adjHoloRep (A B : SL2C) : Matrix (Fin d) (Fin d) ℂ := ρ.holoRep (B⁻¹, A⁻¹)

lemma toRealRep_neg_one : ρ.toRealRep (-1) = ((-1 : ℂ) ^ ρ.parity) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp only [toRealRep, MonoidHom.comp_apply, realSL2CEmbed_neg_one, ρ.map_neg_one]
lemma adjHoloRep_real (A : SL2C) : ρ.adjHoloRep A (sl2cAdjInv A) = (ρ.toRealRep A)ᴴ := (ρ.adj_compat A).symm
lemma holoRep_mul_inv (A B : SL2C) : ρ.holoRep (A, B) * ρ.holoRep (A⁻¹, B⁻¹) = 1 := by
  rw [← map_mul]; exact show ρ.holoRep ((A * A⁻¹, B * B⁻¹)) = 1 by rw [mul_inv_cancel, mul_inv_cancel]; exact map_one _
lemma holoRep_inv_mul (A B : SL2C) : ρ.holoRep (A⁻¹, B⁻¹) * ρ.holoRep (A, B) = 1 := by
  rw [← map_mul]; exact show ρ.holoRep ((A⁻¹ * A, B⁻¹ * B)) = 1 by rw [inv_mul_cancel, inv_mul_cancel]; exact map_one _
lemma adjHoloRep_mul_inv (A B : SL2C) : ρ.adjHoloRep A B * ρ.adjHoloRep A⁻¹ B⁻¹ = 1 := by
  simp only [adjHoloRep, inv_inv, ← map_mul]
  exact show ρ.holoRep ((B⁻¹ * B, A⁻¹ * A)) = 1 by rw [inv_mul_cancel, inv_mul_cancel]; exact map_one _
lemma adjHoloRep_inv_mul (A B : SL2C) : ρ.adjHoloRep A⁻¹ B⁻¹ * ρ.adjHoloRep A B = 1 := by
  simp only [adjHoloRep, inv_inv, ← map_mul]
  exact show ρ.holoRep ((B * B⁻¹, A * A⁻¹)) = 1 by rw [mul_inv_cancel, mul_inv_cancel]; exact map_one _
lemma holo_adj_neg_one_one :
    ρ.adjHoloRep (-1) 1 * ρ.holoRep (-1, 1) = ((-1 : ℂ) ^ ρ.parity) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp only [adjHoloRep, inv_one, inv_neg, ← map_mul]
  change ρ.holoRep (1 * (-1), (-1) * 1) = _; simp [ρ.map_neg_one]
lemma holoRep_neg_one_one_comm (A B : SL2C) :
    ρ.holoRep (-1, 1) * ρ.holoRep (A, B) = ρ.holoRep (A, B) * ρ.holoRep (-1, 1) := by
  rw [← map_mul, ← map_mul]; congr 1; ext <;> simp
lemma adjHoloRep_neg_one_one_comm (A B : SL2C) :
    ρ.adjHoloRep A B * ρ.adjHoloRep (-1) 1 = ρ.adjHoloRep (-1) 1 * ρ.adjHoloRep A B := by
  simp only [adjHoloRep, inv_one, inv_neg, ← map_mul]; congr 1; ext <;> simp

/-- Tensor product of spinor representations `(j₁, j₂) ⊗ (j₁', j₂')`, adding spin parities. -/
def tensorProd {d₁ d₂ : ℕ} (ρ₁ : SpinorRep d₁) (ρ₂ : SpinorRep d₂) : SpinorRep (d₁ * d₂) where
  holoRep :=
    { toFun := fun g i j =>
        ρ₁.holoRep g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        ρ₂.holoRep g (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      map_one' := by
        ext i j; simp only [map_one, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
            fun he => h (finProdFinEquiv.symm.injective he)
          by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
          · rw [if_neg h, if_neg (fun h2 => hne (Prod.ext h1 h2)), mul_zero]
          · rw [if_neg h, if_neg h1, zero_mul]
      map_mul' := fun g₁ g₂ => by
        ext i j; simp only [map_mul, Matrix.mul_apply]
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
        refine Finset.sum_congr rfl fun k _ => by ring }
  parity := ρ₁.parity + ρ₂.parity
  adj_compat := fun A => by
    ext i j
    change star (ρ₁.holoRep (A, sl2cAdjInv A) (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).1 *
      ρ₂.holoRep (A, sl2cAdjInv A) (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2) =
      ρ₁.holoRep ((sl2cAdjInv A)⁻¹, A⁻¹) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      ρ₂.holoRep ((sl2cAdjInv A)⁻¹, A⁻¹) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    rw [star_mul']
    have h1 := congr_fun (congr_fun (ρ₁.adj_compat A) (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1
    have h2 := congr_fun (congr_fun (ρ₂.adj_compat A) (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
    simp only [Matrix.conjTranspose_apply] at h1 h2; rw [h1, h2]
  map_neg_one := by
    ext i j
    change ρ₁.holoRep (-1, -1) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      ρ₂.holoRep (-1, -1) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 = _
    simp only [ρ₁.map_neg_one, ρ₂.map_neg_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pow_add]
    by_cases h : i = j
    · subst h; simp
    · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
        fun he => h (finProdFinEquiv.symm.injective he)
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · rw [if_neg h, if_neg (fun h2 => hne (Prod.ext h1 h2))]; simp
      · rw [if_neg h, if_neg h1]; simp
end SpinorRep

/-- Scalar `(0, 0)`, left Weyl `(1/2, 0)`, right Weyl `(0, 1/2)`, Dirac `(1/2, 0) ⊕ (0, 1/2)`,
and 4-vector `(1/2, 1/2)` spinor representations. -/
def scalarSpinorRep : SpinorRep 1 :=
  ⟨{ toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => by simp }, 0, fun _ => by simp, by simp⟩
def weylLeftSpinorRep : SpinorRep 2 :=
  ⟨{ toFun := fun g => g.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl }, 1, fun A => (sl2cAdjInv_inv A).symm, by simp⟩
def weylRightSpinorRep : SpinorRep 2 :=
  ⟨{ toFun := fun g => g.2.1, map_one' := rfl, map_mul' := fun _ _ => rfl }, 1,
    fun _ => Matrix.conjTranspose_conjTranspose _, by simp⟩
private lemma block4_conjTranspose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (block4 A B C D)ᴴ = block4 Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.conjTranspose_apply]
def diracSpinorRep4D : SpinorRep 4 where
  holoRep :=
    { toFun := fun g => block4 g.1.1 0 0 g.2.1
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
      map_mul' := fun g₁ g₂ => by ext i j; fin_cases i <;> fin_cases j <;>
        simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] }
  parity := 1
  adj_compat A := by
    change (block4 A.1 0 0 (A⁻¹).1ᴴ)ᴴ = block4 (sl2cAdjInv A)⁻¹.1 0 0 (A⁻¹).1
    rw [block4_conjTranspose, Matrix.conjTranspose_zero, sl2cAdjInv_inv, Matrix.conjTranspose_conjTranspose]
  map_neg_one := by ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

lemma diracSpinorRep4D_toRealRep (A : SL2C) : diracSpinorRep4D.toRealRep A = diracSpinorMat A := rfl
lemma diracSpinorRep4D_holo_neg_one_one : diracSpinorRep4D.holoRep (-1, 1) = gamma5 := by
  rw [gamma5_eq_block4]; rfl
lemma diracSpinorRep4D_adj_neg_one_one : diracSpinorRep4D.adjHoloRep (-1) 1 = -gamma5 := by
  rw [gamma5_eq_block4]; ext i j; fin_cases i <;> fin_cases j <;> simp [SpinorRep.adjHoloRep, diracSpinorRep4D, block4]

def vectorSpinorRep : SpinorRep 4 where
  holoRep :=
    { toFun := fun g => complexLorentzMat g.1 g.2
      map_one' := complexLorentzMat_one
      map_mul' := fun g₁ g₂ => complexLorentzMat_mul g₁.1 g₁.2 g₂.1 g₂.2 }
  parity := 2
  adj_compat := complexLorentzMat_real_conjTranspose
  map_neg_one := by
    ext μ ν
    have h : complexLorentzAct (-1) (-1) (Pi.single ν 1) = Pi.single ν 1 := by
      have hm : hermMatC (complexLorentzAct (-1) (-1) (Pi.single ν 1)) = hermMatC (Pi.single ν 1) := by
        rw [hermMatC_complexLorentzAct]; simp
      simpa [unhermC_hermMatC] using congr_arg unhermC hm
    simp [complexLorentzMat, h, Pi.single_apply, Matrix.one_apply]

lemma vectorSpinorRep_toRealRep (A : SL2C) :
    vectorSpinorRep.toRealRep A = (lorentzMat A).map Complex.ofReal := complexLorentzMat_real A

/-- General `(j₁, j₂)` spinor tensor representation `(1/2, 0)^{\otimes n₁} \otimes (0, 1/2)^{\otimes n₂}`
with spin parity `n₁ + n₂ = 2 j₁ + 2 j₂`. -/
def spinorPowerLeft : (n : ℕ) → SpinorRep (2 ^ n)
  | 0 => scalarSpinorRep
  | n + 1 => (spinorPowerLeft n).tensorProd weylLeftSpinorRep
def spinorPowerRight : (n : ℕ) → SpinorRep (2 ^ n)
  | 0 => scalarSpinorRep
  | n + 1 => (spinorPowerRight n).tensorProd weylRightSpinorRep
lemma spinorPowerLeft_parity (n : ℕ) : (spinorPowerLeft n).parity = n := by
  induction n with | zero => rfl | succ n ih => exact congr_arg (· + 1) ih
lemma spinorPowerRight_parity (n : ℕ) : (spinorPowerRight n).parity = n := by
  induction n with | zero => rfl | succ n ih => exact congr_arg (· + 1) ih
def generalSpinorRep (n₁ n₂ : ℕ) : SpinorRep (2 ^ n₁ * 2 ^ n₂) :=
  (spinorPowerLeft n₁).tensorProd (spinorPowerRight n₂)
lemma generalSpinorRep_parity (n₁ n₂ : ℕ) : (generalSpinorRep n₁ n₂).parity = n₁ + n₂ := by
  change (spinorPowerLeft n₁).parity + (spinorPowerRight n₂).parity = n₁ + n₂
  rw [spinorPowerLeft_parity, spinorPowerRight_parity]

/-! ### Section 3: Schwartz Test Functions, Poincaré Action, and Minkowski Fourier Transforms -/

/-- Smooth rapidly decaying test functions `𝓢(ℝ⁴, ℂ)`. -/
abbrev TestFn4D := SchwartzMap Momentum ℂ
/-- Continuous `ℝ`-linear equivalence `x ↦ sl2Act A x` on Minkowski spacetime. -/
def sl2ActCLE (A : SL2C) : Momentum ≃L[ℝ] Momentum :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := sl2Act A, invFun := sl2Act A⁻¹
      map_add' := sl2Act_add A, map_smul' := sl2Act_smul A
      left_inv := fun x => by rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one]
      right_inv := fun x => by rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] }
/-- Poincaré pullback `(g · f)(x) = f(Λ(A)⁻¹ (x - a))` and complex conjugation on `TestFn4D`. -/
def poincareTestAct (g : PoincareCover) (f : TestFn4D) : TestFn4D :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (sl2ActCLE g.rot⁻¹) f).compSubConstCLM ℂ g.trans
lemma poincareTestAct_apply (g : PoincareCover) (f : TestFn4D) (x : Momentum) :
    poincareTestAct g f x = f (sl2Act g.rot⁻¹ (x - g.trans)) := rfl
def conjTestFn (f : TestFn4D) : TestFn4D := f.postcompCLM Complex.conjCLE.toContinuousLinearMap
lemma conjTestFn_apply (f : TestFn4D) (x : Momentum) : conjTestFn f x = star (f x) := rfl
/-- Positive- and negative-frequency Minkowski Fourier transforms and spacelike separation. -/
def minkFourierPos (f : TestFn4D) (p : Momentum) : ℂ :=
  ∫ x : Momentum, f x * Complex.exp (I * (minkDot p x : ℂ))
def minkFourierNeg (f : TestFn4D) (p : Momentum) : ℂ :=
  ∫ x : Momentum, f x * Complex.exp (-I * (minkDot p x : ℂ))
def SpacelikeSeparated (f g : TestFn4D) : Prop :=
  ∀ x y : Momentum, f x ≠ 0 → g y ≠ 0 → (x - y) ∈ SpacelikeSet

/-! ### Section 4: Källén–Lehmann 2-Point Structure and 4D Wightman Field Theory -/

/-- Covariant 2-point Wightman kernel on the extended tube backed by positive diagonal
Laplace-tempered spectral measures supported on the closed forward light cone `V̄₊`. -/
structure KallenLehmannTwoPoint {d : ℕ} (ρ : SpinorRep d) where
  W_plus : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ
  W_minus : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ
  μ_plus : Fin d → Measure Momentum
  μ_minus : Fin d → Measure Momentum
  support_plus : ∀ α, μ_plus α ClosedForwardConeᶜ = 0
  support_minus : ∀ α, μ_minus α ClosedForwardConeᶜ = 0
  tempered_plus : ∀ α (r : ℝ), 0 < r → Integrable (fun p : Momentum => Real.exp (-r * p 0)) (μ_plus α)
  tempered_minus : ∀ α (r : ℝ), 0 < r → Integrable (fun p : Momentum => Real.exp (-r * p 0)) (μ_minus α)
  covariant_plus : ∀ (A B : SL2C) {z : Fin 4 → ℂ}, z ∈ ExtendedTube →
    W_plus (complexLorentzAct A B z) = ρ.holoRep (A, B) * W_plus z * ρ.adjHoloRep A B
  covariant_minus : ∀ (A B : SL2C) {z : Fin 4 → ℂ}, z ∈ ExtendedTube →
    W_minus (complexLorentzAct A B z) = ρ.holoRep (A, B) * W_minus z * ρ.adjHoloRep A B
  diag_laplace_plus : ∀ α (r : ℝ), 0 < r →
    W_plus (pureImagTime r) α α = ((∫ p : Momentum, Real.exp (-r * p 0) ∂(μ_plus α) : ℝ) : ℂ)
  diag_laplace_minus : ∀ α (r : ℝ), 0 < r →
    W_minus (pureImagTime r) α α = ((∫ p : Momentum, Real.exp (-r * p 0) ∂(μ_minus α) : ℝ) : ℂ)

/-- Any full forward-tube spectral representation `W(z)_{αα} = ∫ e^{-i p · z} dμ_α(p)` immediately
implies the `pureImagTime` Laplace identity `diag_laplace`. -/
theorem diag_laplace_of_forwardTube_spectral {μ : Measure Momentum} {r : ℝ}
    (hint : Integrable (fun p : Momentum => Real.exp (-r * p 0)) μ) :
    (∫ p : Momentum, Complex.exp (-I * minkDotC p (pureImagTime r)) ∂μ) =
      ((∫ p : Momentum, Real.exp (-r * p 0) ∂μ : ℝ) : ℂ) := by
  have heq : (fun p : Momentum => Complex.exp (-I * minkDotC p (pureImagTime r))) =
      fun p : Momentum => ((Real.exp (-r * p 0) : ℝ) : ℂ) := by
    funext p; rw [minkDotC_pureImagTime, ← Complex.ofReal_exp]; congr 2; ring
  rw [heq]; exact Complex.ofRealCLM.integral_comp_comm hint

/-- Positivity of the diagonal Laplace transform on `pureImagTime r`: vanishing iff `μ = 0`. -/
lemma laplace_integral_eq_zero_iff {μ : Measure Momentum} {r : ℝ}
    (hint : Integrable (fun p : Momentum => Real.exp (-r * p 0)) μ) :
    (∫ p : Momentum, Real.exp (-r * p 0) ∂μ) = 0 ↔ μ = 0 := by
  constructor
  · intro h0
    have hae : (fun p : Momentum => Real.exp (-r * p 0)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun p => (Real.exp_pos _).le) hint).mp h0
    exact Measure.measure_univ_eq_zero.mp (measure_mono_null (fun p _ => (Real.exp_pos _).ne') (ae_iff.mp hae))
  · rintro rfl; simp

/-- Spacelike commutation and anticommutation locality of a 2-point function. -/
def SatisfiesSpacelikeComm {d : ℕ} {ρ : SpinorRep d} (W : KallenLehmannTwoPoint ρ) : Prop :=
  ∀ ξ ∈ SpacelikeSet, W.W_plus (realVecC ξ) - W.W_minus (realVecC (-ξ)) = 0
def SatisfiesSpacelikeAnticomm {d : ℕ} {ρ : SpinorRep d} (W : KallenLehmannTwoPoint ρ) : Prop :=
  ∀ ξ ∈ SpacelikeSet, W.W_plus (realVecC ξ) + W.W_minus (realVecC (-ξ)) = 0

/-- 4D Wightman quantum field theory transforming in `ρ : SpinorRep d` on a Hilbert space `H`. -/
structure WightmanField4D {d : ℕ} (ρ : SpinorRep d) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : PoincareCover →* (H →ₗᵢ[ℂ] H)
  U_trans_cont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ
  spectral_condition : (snagCovariantMomentumPVM U U_trans_cont).E ClosedForwardCone = 1
  Ω : H
  Ω_norm : ‖Ω‖ = 1
  Ω_inv : ∀ g : PoincareCover, U g Ω = Ω
  domain : Submodule ℂ H
  domain_dense : Dense (domain : Set H)
  Ω_mem_domain : Ω ∈ domain
  domain_poincare_inv : ∀ (g : PoincareCover) {ψ : H}, ψ ∈ domain → U g ψ ∈ domain
  field : Fin d → TestFn4D → (domain →ₗ[ℂ] domain)
  fieldAdj : Fin d → TestFn4D → (domain →ₗ[ℂ] domain)
  field_adj_inner : ∀ (α : Fin d) (f : TestFn4D) (ψ χ : domain),
    ⟪(field α f ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (fieldAdj α (conjTestFn f) χ : H)⟫_ℂ
  poincare_covariant : ∀ (g : PoincareCover) (α : Fin d) (f : TestFn4D) (ψ : domain),
    U g (field α f ψ : H) =
      ∑ β : Fin d, (ρ.toRealRep g.rot⁻¹ α β) •
        (field β (poincareTestAct g f) ⟨U g (ψ : H), domain_poincare_inv g ψ.2⟩ : H)
  twoPoint : KallenLehmannTwoPoint ρ
  norm_sq_field_vac : ∀ (α : Fin d) (f : TestFn4D),
    ‖(field α f ⟨Ω, Ω_mem_domain⟩ : H)‖ ^ 2 =
      ∫ p : Momentum, ‖minkFourierPos f p‖ ^ 2 ∂(twoPoint.μ_minus α)
  norm_sq_fieldAdj_vac : ∀ (α : Fin d) (f : TestFn4D),
    ‖(fieldAdj α f ⟨Ω, Ω_mem_domain⟩ : H)‖ ^ 2 =
      ∫ p : Momentum, ‖minkFourierPos f p‖ ^ 2 ∂(twoPoint.μ_plus α)

/-- Operator-level spacelike commutation and anticommutation on the Wightman domain. -/
def OpSpacelikeComm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) : Prop :=
  ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    F.field α f (F.fieldAdj β g ψ) - F.fieldAdj β g (F.field α f ψ) = 0

def OpSpacelikeAnticomm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) : Prop :=
  ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    F.field α f (F.fieldAdj β g ψ) + F.fieldAdj β g (F.field α f ψ) = 0

end
end EverythingIsALie.Spacetime.Wightman
