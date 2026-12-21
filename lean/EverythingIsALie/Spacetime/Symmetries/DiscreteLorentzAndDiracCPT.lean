/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.LorentzSL2CSpinorBridge
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Full Lorentz Group `O(1, 3)` Components, `P / C / CPT` on 4D Dirac Spinors, and Majorana–Weyl Equivalence

1. **Four Components of `O(1, 3)`:** Full Lorentz group `FullLorentzGroup` (`Λᵀ η Λ = η`),
   discrete generators `parityMat`, `timeRevMat`, `ptMat`, dichotomy `det Λ ∈ {±1}` and `Λ₀₀² ≥ 1`,
   surjective homomorphism `lorentzComponent : O(1, 3) →* ℤˣ × ℤˣ` with kernel `SO⁺(1, 3)`,
   and quotient isomorphism `O(1, 3) / SO⁺(1, 3) ≃* ℤˣ × ℤˣ`.
2. **Chirality Projectors & Parity `P = γ⁰`:** `P_L = (1 - γ⁵)/2`, `P_R = (1 + γ⁵)/2` cut out
   `SL(2, ℂ)`-invariant Weyl subspaces `(1/2, 0)` and `(0, 1/2)`; `γ⁰` implements spatial parity on
   `γ^μ`, swaps chirality, conjugates `S(A)` to `S((A†)⁻¹)`, and admits no 2D chiral intertwiner.
3. **Charge Conjugation `C`, Majorana–Weyl Equivalence, and `CPT`:** Antilinear involution
   `ψ ↦ (i γ²) *ᵥ star ψ` intertwining `S(A)` and flipping chirality; `SL(2, ℂ)`-equivariant
   `ℝ`-linear isomorphism `majoranaSubspace ≃ₗ[ℝ] (Fin 2 → ℂ)` (real dimension 4); non-existence
   of nonzero 4D Majorana–Weyl spinors; and algebraic `CPT` (`γ⁵ γ^μ (γ⁵)⁻¹ = -γ^μ`).
-/

namespace EverythingIsALie.Spacetime.Symmetries
open EverythingIsALie.Spacetime.Wigner
open Complex Matrix
open scoped Matrix
noncomputable section

/-! ### Section 1: Full Lorentz Group `O(1, 3)` and Four-Component Decomposition -/

/-- The full 4D Lorentz group `O(1, 3) = { Λ ∈ Mat₄(ℝ) | Λᵀ η Λ = η }`. -/
@[ext] structure FullLorentzGroup where
  val : Matrix (Fin 4) (Fin 4) ℝ
  lorentz : valᵀ * eta * val = eta

private lemma fullLorentz_right_inv {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ * eta * M = eta) :
    M * (eta * Mᵀ * eta) = 1 := by
  have hL : (eta * Mᵀ * eta) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, eta_mul_eta]
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hL, Matrix.det_one]))
  have hinv : eta * Mᵀ * eta = M⁻¹ := by
    calc eta * Mᵀ * eta = ((eta * Mᵀ * eta) * M) * M⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.mul_one]
      _ = M⁻¹ := by rw [hL, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv M hdet]

lemma fullLorentz_row_lorentz (Λ : FullLorentzGroup) : Λ.val * eta * Λ.valᵀ = eta := by
  simpa [Matrix.mul_assoc, eta_mul_eta] using congr_arg (· * eta) (fullLorentz_right_inv Λ.lorentz)

instance : Group FullLorentzGroup where
  one := ⟨1, by simp⟩
  mul Λ₁ Λ₂ := ⟨Λ₁.val * Λ₂.val, by
    calc (Λ₁.val * Λ₂.val)ᵀ * eta * (Λ₁.val * Λ₂.val)
        = Λ₂.valᵀ * (Λ₁.valᵀ * eta * Λ₁.val) * Λ₂.val := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = eta := by rw [Λ₁.lorentz, Λ₂.lorentz]⟩
  inv Λ := ⟨eta * Λ.valᵀ * eta, by
    calc (eta * Λ.valᵀ * eta)ᵀ * eta * (eta * Λ.valᵀ * eta)
        = eta * (Λ.val * (eta * Λ.valᵀ * eta)) := by simp [Matrix.transpose_mul, eta_transpose, Matrix.mul_assoc, eta_mul_eta]
      _ = eta := by rw [fullLorentz_right_inv Λ.lorentz, Matrix.mul_one]⟩
  mul_assoc _ _ _ := FullLorentzGroup.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := FullLorentzGroup.ext (Matrix.one_mul _)
  mul_one _ := FullLorentzGroup.ext (Matrix.mul_one _)
  inv_mul_cancel Λ := FullLorentzGroup.ext (by
    change (eta * Λ.valᵀ * eta) * Λ.val = 1
    calc (eta * Λ.valᵀ * eta) * Λ.val = eta * (Λ.valᵀ * eta * Λ.val) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Λ.lorentz, eta_mul_eta])

/-- Spatial parity `P = diag(1, -1, -1, -1)`, time reversal `T = diag(-1, 1, 1, 1)`, and total inversion `PT = -I₄`. -/
def parityMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]
def timeRevMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
def ptMat : Matrix (Fin 4) (Fin 4) ℝ := -1
def parityLorentz : FullLorentzGroup := ⟨parityMat, by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parityMat, eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]⟩
def timeRevLorentz : FullLorentzGroup := ⟨timeRevMat, by
  ext i j; fin_cases i <;> fin_cases j <;> simp [timeRevMat, eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]⟩
def ptLorentz : FullLorentzGroup := ⟨ptMat, by simp [ptMat]⟩

theorem fullLorentz_det_sq (Λ : FullLorentzGroup) : Λ.val.det ^ 2 = 1 := by
  have h := congr_arg Matrix.det Λ.lorentz
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, eta_det] at h; nlinarith
theorem fullLorentz_det_eq_one_or_neg_one (Λ : FullLorentzGroup) :
    Λ.val.det = 1 ∨ Λ.val.det = -1 := sq_eq_one_iff.mp (fullLorentz_det_sq Λ)
theorem fullLorentz_00_sq_ge_one (Λ : FullLorentzGroup) : 1 ≤ Λ.val 0 0 ^ 2 := by
  have h := congr_fun (congr_fun Λ.lorentz 0) 0
  simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] at h
  nlinarith [sq_nonneg (Λ.val 1 0), sq_nonneg (Λ.val 2 0), sq_nonneg (Λ.val 3 0)]
theorem fullLorentz_00_dichotomy (Λ : FullLorentzGroup) : 1 ≤ Λ.val 0 0 ∨ Λ.val 0 0 ≤ -1 := by
  have h := fullLorentz_00_sq_ge_one Λ
  rcases le_or_gt 0 (Λ.val 0 0) with h0 | h0 <;> [left; right] <;> nlinarith

/-- The `(0, 0)` entry of a product of Lorentz matrices has the same sign as `Λ₁ 0 0 * Λ₂ 0 0`. -/
theorem fullLorentz_00_mul_sign_pos (Λ₁ Λ₂ : FullLorentzGroup) :
    0 < (Λ₁ * Λ₂).val 0 0 * (Λ₁.val 0 0 * Λ₂.val 0 0) := by
  have hu : Λ₁.val 0 0 ^ 2 - Λ₁.val 0 1 ^ 2 - Λ₁.val 0 2 ^ 2 - Λ₁.val 0 3 ^ 2 = 1 := by
    have h := congr_fun (congr_fun (fullLorentz_row_lorentz Λ₁) 0) 0
    simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  have hv : Λ₂.val 0 0 ^ 2 - Λ₂.val 1 0 ^ 2 - Λ₂.val 2 0 ^ 2 - Λ₂.val 3 0 ^ 2 = 1 := by
    have h := congr_fun (congr_fun Λ₂.lorentz 0) 0
    simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
  set s := Λ₁.val 0 1 * Λ₂.val 1 0 + Λ₁.val 0 2 * Λ₂.val 2 0 + Λ₁.val 0 3 * Λ₂.val 3 0
  have hcs : s ^ 2 ≤ (Λ₁.val 0 1 ^ 2 + Λ₁.val 0 2 ^ 2 + Λ₁.val 0 3 ^ 2) *
      (Λ₂.val 1 0 ^ 2 + Λ₂.val 2 0 ^ 2 + Λ₂.val 3 0 ^ 2) := by
    nlinarith [sq_nonneg (Λ₁.val 0 1 * Λ₂.val 2 0 - Λ₁.val 0 2 * Λ₂.val 1 0),
               sq_nonneg (Λ₁.val 0 1 * Λ₂.val 3 0 - Λ₁.val 0 3 * Λ₂.val 1 0),
               sq_nonneg (Λ₁.val 0 2 * Λ₂.val 3 0 - Λ₁.val 0 3 * Λ₂.val 2 0)]
  have hmn : (Λ₁ * Λ₂).val 0 0 = Λ₁.val 0 0 * Λ₂.val 0 0 + s := by
    change (Λ₁.val * Λ₂.val) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_four, s]; ring
  have h1 := fullLorentz_00_sq_ge_one Λ₁; have h2 := fullLorentz_00_sq_ge_one Λ₂
  have hs2 : s ^ 2 < (Λ₁.val 0 0 * Λ₂.val 0 0) ^ 2 := by nlinarith
  rw [hmn]; nlinarith [sq_nonneg (Λ₁.val 0 0 * Λ₂.val 0 0 + s)]

private def detSign (Λ : FullLorentzGroup) : ℤˣ := if 0 < Λ.val.det then 1 else -1
private def timeSign (Λ : FullLorentzGroup) : ℤˣ := if 0 < Λ.val 0 0 then 1 else -1

private lemma detSign_mul (Λ₁ Λ₂ : FullLorentzGroup) : detSign (Λ₁ * Λ₂) = detSign Λ₁ * detSign Λ₂ := by
  have hd : (Λ₁ * Λ₂).val.det = Λ₁.val.det * Λ₂.val.det := Matrix.det_mul Λ₁.val Λ₂.val
  rcases fullLorentz_det_eq_one_or_neg_one Λ₁ with h1 | h1 <;>
    rcases fullLorentz_det_eq_one_or_neg_one Λ₂ with h2 | h2 <;> (simp [detSign, hd, h1, h2]; try norm_num)

private lemma timeSign_mul (Λ₁ Λ₂ : FullLorentzGroup) : timeSign (Λ₁ * Λ₂) = timeSign Λ₁ * timeSign Λ₂ := by
  have hp := fullLorentz_00_mul_sign_pos Λ₁ Λ₂
  rcases fullLorentz_00_dichotomy Λ₁ with h1 | h1 <;> rcases fullLorentz_00_dichotomy Λ₂ with h2 | h2
  · have : 0 < Λ₁.val 0 0 * Λ₂.val 0 0 := by nlinarith
    simp [timeSign, show 0 < (Λ₁ * Λ₂).val 0 0 by nlinarith, show 0 < Λ₁.val 0 0 by linarith, show 0 < Λ₂.val 0 0 by linarith]
  · have : Λ₁.val 0 0 * Λ₂.val 0 0 < 0 := by nlinarith
    simp [timeSign, show ¬ 0 < (Λ₁ * Λ₂).val 0 0 by nlinarith, show 0 < Λ₁.val 0 0 by linarith, show ¬ 0 < Λ₂.val 0 0 by linarith]
  · have : Λ₁.val 0 0 * Λ₂.val 0 0 < 0 := by nlinarith
    simp [timeSign, show ¬ 0 < (Λ₁ * Λ₂).val 0 0 by nlinarith, show ¬ 0 < Λ₁.val 0 0 by linarith, show 0 < Λ₂.val 0 0 by linarith]
  · have : 0 < Λ₁.val 0 0 * Λ₂.val 0 0 := by nlinarith
    simp [timeSign, show 0 < (Λ₁ * Λ₂).val 0 0 by nlinarith, show ¬ 0 < Λ₁.val 0 0 by linarith, show ¬ 0 < Λ₂.val 0 0 by linarith]

/-- Group homomorphism `O(1, 3) →* ℤˣ × ℤˣ` sending `Λ ↦ (det Λ, sgn (Λ 0 0))`. -/
def lorentzComponent : FullLorentzGroup →* (ℤˣ × ℤˣ) where
  toFun Λ := (detSign Λ, timeSign Λ)
  map_one' := by ext <;> simp [detSign, timeSign, show (1 : FullLorentzGroup).val = 1 from rfl]
  map_mul' Λ₁ Λ₂ := Prod.ext (detSign_mul Λ₁ Λ₂) (timeSign_mul Λ₁ Λ₂)

lemma lorentzComponent_parity : lorentzComponent parityLorentz = (-1, 1) := by
  have hd : parityMat.det = -1 := by simp [parityMat, Matrix.det_diagonal, Fin.prod_univ_four]
  exact Prod.ext (by simp [lorentzComponent, detSign, parityLorentz, hd]) (by simp [lorentzComponent, timeSign, parityLorentz, parityMat])
lemma lorentzComponent_timeRev : lorentzComponent timeRevLorentz = (-1, -1) := by
  have hd : timeRevMat.det = -1 := by simp [timeRevMat, Matrix.det_diagonal, Fin.prod_univ_four]
  exact Prod.ext (by simp [lorentzComponent, detSign, timeRevLorentz, hd]) (by simp [lorentzComponent, timeSign, timeRevLorentz, timeRevMat])
lemma lorentzComponent_pt : lorentzComponent ptLorentz = (1, -1) := by
  have hd : ptMat.det = 1 := by simp [ptMat, Matrix.det_neg]; norm_num
  exact Prod.ext (by simp [lorentzComponent, detSign, ptLorentz, hd]) (by simp [lorentzComponent, timeSign, ptLorentz, ptMat])

/-- Surjectivity onto all four Lorentz components `ℤˣ × ℤˣ`, witnessed by `1, P, T, PT`. -/
theorem lorentzComponent_surjective : Function.Surjective lorentzComponent := by
  rintro ⟨a, b⟩
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · exact ⟨1, lorentzComponent.map_one⟩
  · exact ⟨ptLorentz, lorentzComponent_pt⟩
  · exact ⟨parityLorentz, lorentzComponent_parity⟩
  · exact ⟨timeRevLorentz, lorentzComponent_timeRev⟩

/-- Proper orthochronous predicate `det Λ = 1 ∧ 1 ≤ Λ 0 0` and kernel characterization. -/
def ProperOrthochronous (Λ : FullLorentzGroup) : Prop := Λ.val.det = 1 ∧ 1 ≤ Λ.val 0 0

theorem lorentzComponent_ker_iff (Λ : FullLorentzGroup) :
    Λ ∈ lorentzComponent.ker ↔ ProperOrthochronous Λ := by
  rw [MonoidHom.mem_ker, Prod.ext_iff]
  refine ⟨fun ⟨hd, ht⟩ => ?_, fun ⟨hd, ht⟩ =>
    ⟨by change detSign Λ = 1; simp [detSign, hd], by change timeSign Λ = 1; simp [timeSign, show 0 < Λ.val 0 0 by linarith]⟩⟩
  change detSign Λ = 1 at hd; change timeSign Λ = 1 at ht
  exact ⟨(fullLorentz_det_eq_one_or_neg_one Λ).resolve_right (fun h => by simp [detSign, h] at hd),
         (fullLorentz_00_dichotomy Λ).resolve_right (fun h => by simp [timeSign, show ¬ 0 < Λ.val 0 0 by linarith] at ht)⟩

/-- Canonical embedding `SO⁺(1, 3) ↪ O(1, 3)` identifying `SO⁺(1, 3)` with `ker(lorentzComponent)`. -/
def restrictedToFull : RestrictedLorentzGroup →* FullLorentzGroup where
  toFun Λ := ⟨Λ.val, Λ.lorentz⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem restrictedToFull_injective : Function.Injective restrictedToFull :=
  fun _ _ h => RestrictedLorentzGroup.ext (congr_arg FullLorentzGroup.val h)
theorem lorentzComponent_ker_eq_range : lorentzComponent.ker = restrictedToFull.range := by
  ext Λ; rw [lorentzComponent_ker_iff]
  refine ⟨fun ⟨hd, ht⟩ => ⟨⟨Λ.val, Λ.lorentz, hd, by linarith⟩, rfl⟩, fun ⟨Λ', h⟩ => ?_⟩
  subst h; have h0 : 1 ≤ Λ'.val 0 0 ∨ Λ'.val 0 0 ≤ -1 := fullLorentz_00_dichotomy (restrictedToFull Λ')
  exact ⟨Λ'.det_eq_one, h0.resolve_right (by linarith [Λ'.orthochronous])⟩
/-- Exact four-component quotient isomorphism `O(1, 3) / SO⁺(1, 3) ≃* ℤˣ × ℤˣ`. -/
def lorentzComponentsEquiv : FullLorentzGroup ⧸ lorentzComponent.ker ≃* ℤˣ × ℤˣ :=
  QuotientGroup.quotientKerEquivOfSurjective lorentzComponent lorentzComponent_surjective

/-! ### Section 2: Chirality Projectors `P_L`, `P_R` and `SL(2, ℂ)`-Invariant Weyl Subspaces -/

private lemma block4_mul' (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
    block4 A B C D * block4 E F G H =
      block4 (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

/-- Left- and right-handed chirality projectors `P_L = (1 - γ⁵)/2` and `P_R = (1 + γ⁵)/2`. -/
def projL : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • (1 - gamma5)
def projR : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℂ)⁻¹ • (1 + gamma5)
theorem projL_eq_block4 : projL = block4 1 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projL, gamma5_eq_block4, block4] <;> norm_num
theorem projR_eq_block4 : projR = block4 0 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projR, gamma5_eq_block4, block4] <;> norm_num
theorem projL_sq : projL * projL = projL := by rw [projL_eq_block4, block4_mul']; simp
theorem projR_sq : projR * projR = projR := by rw [projR_eq_block4, block4_mul']; simp
theorem projL_add_projR : projL + projR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projL_eq_block4, projR_eq_block4, block4]
theorem projL_mul_projR : projL * projR = 0 := by
  rw [projL_eq_block4, projR_eq_block4, block4_mul']; ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
theorem projR_mul_projL : projR * projL = 0 := by
  rw [projL_eq_block4, projR_eq_block4, block4_mul']; ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
theorem gamma5_mul_projL : gamma5 * projL = -projL := by
  rw [gamma5_eq_block4, projL_eq_block4, block4_mul']; ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
theorem gamma5_mul_projR : gamma5 * projR = projR := by
  rw [gamma5_eq_block4, projR_eq_block4, block4_mul']; ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
theorem diracSpinor_comm_projL (A : SL2C) : diracSpinorMat A * projL = projL * diracSpinorMat A := by
  rw [diracSpinorMat, projL_eq_block4, block4_mul', block4_mul']; simp
theorem diracSpinor_comm_projR (A : SL2C) : diracSpinorMat A * projR = projR * diracSpinorMat A := by
  rw [diracSpinorMat, projR_eq_block4, block4_mul', block4_mul']; simp

/-- Left-handed `(1/2, 0)` and right-handed `(0, 1/2)` Weyl subspaces of `ℂ⁴`. -/
def weylLeftSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := { ψ | projL *ᵥ ψ = ψ }
  add_mem' {x y} hx hy := by change projL *ᵥ (x + y) = x + y; rw [Matrix.mulVec_add, hx, hy]
  zero_mem' := by change projL *ᵥ 0 = 0; simp
  smul_mem' c {x} hx := by change projL *ᵥ (c • x) = c • x; rw [Matrix.mulVec_smul, hx]
def weylRightSubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := { ψ | projR *ᵥ ψ = ψ }
  add_mem' {x y} hx hy := by change projR *ᵥ (x + y) = x + y; rw [Matrix.mulVec_add, hx, hy]
  zero_mem' := by change projR *ᵥ 0 = 0; simp
  smul_mem' c {x} hx := by change projR *ᵥ (c • x) = c • x; rw [Matrix.mulVec_smul, hx]

theorem diracSpinor_preserves_weylLeft (A : SL2C) {ψ : Fin 4 → ℂ} (hψ : ψ ∈ weylLeftSubspace) :
    diracSpinorMat A *ᵥ ψ ∈ weylLeftSubspace := by
  change projL *ᵥ (diracSpinorMat A *ᵥ ψ) = diracSpinorMat A *ᵥ ψ
  rw [Matrix.mulVec_mulVec, ← diracSpinor_comm_projL, ← Matrix.mulVec_mulVec, hψ]
theorem diracSpinor_preserves_weylRight (A : SL2C) {ψ : Fin 4 → ℂ} (hψ : ψ ∈ weylRightSubspace) :
    diracSpinorMat A *ᵥ ψ ∈ weylRightSubspace := by
  change projR *ᵥ (diracSpinorMat A *ᵥ ψ) = diracSpinorMat A *ᵥ ψ
  rw [Matrix.mulVec_mulVec, ← diracSpinor_comm_projR, ← Matrix.mulVec_mulVec, hψ]

lemma mem_weylLeftSubspace_iff (ψ : Fin 4 → ℂ) : ψ ∈ weylLeftSubspace ↔ ψ 2 = 0 ∧ ψ 3 = 0 := by
  change projL *ᵥ ψ = ψ ↔ _
  refine ⟨fun h => ?_, fun ⟨h2, h3⟩ => by
    ext i; fin_cases i <;> simp [projL_eq_block4, block4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, h3]⟩
  have h2 := congr_fun h 2; have h3 := congr_fun h 3
  simp [projL_eq_block4, block4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h2 h3; exact ⟨h2.symm, h3.symm⟩
lemma mem_weylRightSubspace_iff (ψ : Fin 4 → ℂ) : ψ ∈ weylRightSubspace ↔ ψ 0 = 0 ∧ ψ 1 = 0 := by
  change projR *ᵥ ψ = ψ ↔ _
  refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => by
    ext i; fin_cases i <;> simp [projR_eq_block4, block4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1]⟩
  have h0 := congr_fun h 0; have h1 := congr_fun h 1
  simp [projR_eq_block4, block4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1; exact ⟨h0.symm, h1.symm⟩

/-! ### Section 3: Spatial Parity `P = γ⁰` on 4D Dirac Spinors -/

/-- Spinor parity matrix `P = γ⁰ = [[0, I₂], [I₂, 0]]`. -/
def paritySpinorMat : Matrix (Fin 4) (Fin 4) ℂ := diracGamma 0
theorem paritySpinorMat_sq : paritySpinorMat * paritySpinorMat = 1 :=
  smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by
    simpa [paritySpinorMat, eta, etaDiag, two_smul] using dirac_clifford_relation 0 0)
theorem paritySpinorMat_inv : paritySpinorMat⁻¹ = paritySpinorMat := Matrix.inv_eq_right_inv paritySpinorMat_sq

theorem paritySpinorMat_conj_gamma (μ : Fin 4) :
    paritySpinorMat * diracGamma μ * paritySpinorMat⁻¹ = (parityMat μ μ : ℂ) • diracGamma μ := by
  have hg0 : diracGamma 0 * diracGamma 0 = 1 := paritySpinorMat_sq
  rw [paritySpinorMat_inv]
  by_cases hμ : μ = 0
  · subst hμ; simp [paritySpinorMat, parityMat, hg0]
  · have hη : eta 0 μ = 0 := by fin_cases μ <;> simp_all [eta, etaDiag]
    have hcl := dirac_clifford_relation 0 μ; rw [hη] at hcl; simp at hcl
    have ha : diracGamma 0 * diracGamma μ = -(diracGamma μ * diracGamma 0) := eq_neg_of_add_eq_zero_left hcl
    have hp : parityMat μ μ = -1 := by fin_cases μ <;> simp_all [parityMat]
    simp [paritySpinorMat, hp, ha, Matrix.mul_assoc, hg0]

theorem paritySpinorMat_anticomm_gamma5 :
    paritySpinorMat * gamma5 = -(gamma5 * paritySpinorMat) := eq_neg_of_add_eq_zero_right (gamma5_anticomm 0)
theorem paritySpinorMat_swaps_projectors :
    paritySpinorMat * projL = projR * paritySpinorMat ∧ paritySpinorMat * projR = projL * paritySpinorMat :=
  ⟨by rw [projL, projR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, paritySpinorMat_anticomm_gamma5, sub_neg_eq_add],
   by rw [projL, projR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, paritySpinorMat_anticomm_gamma5, sub_eq_add_neg]⟩

/-- Outer automorphism `A ↦ (A†)⁻¹` of `SL(2, ℂ)` exchanging `(1/2, 0)` and `(0, 1/2)`. -/
def sl2cParity (A : SL2C) : SL2C := ⟨(A⁻¹).1ᴴ, by rw [Matrix.det_conjTranspose, (A⁻¹).2]; simp⟩

theorem sl2cParity_val_eq_inv_conjTranspose (A : SL2C) : (sl2cParity A).1 = (A.1ᴴ)⁻¹ :=
  (Matrix.inv_eq_right_inv (by
    rw [sl2cParity, ← Matrix.conjTranspose_mul, show (A⁻¹).1 * A.1 = 1 from congr_arg Subtype.val (inv_mul_cancel A),
      Matrix.conjTranspose_one])).symm

theorem sl2cParity_inv_val_conjTranspose (A : SL2C) : ((sl2cParity A)⁻¹).1ᴴ = A.1 := by
  have hmul : (sl2cParity A).1 * A.1ᴴ = 1 := by
    rw [sl2cParity, ← Matrix.conjTranspose_mul, show A.1 * (A⁻¹).1 = 1 from congr_arg Subtype.val (mul_inv_cancel A),
      Matrix.conjTranspose_one]
  have hinv : ((sl2cParity A)⁻¹).1 = A.1ᴴ := by
    calc ((sl2cParity A)⁻¹).1 = ((sl2cParity A)⁻¹).1 * ((sl2cParity A).1 * A.1ᴴ) := by rw [hmul, Matrix.mul_one]
      _ = A.1ᴴ := by rw [← Matrix.mul_assoc, show ((sl2cParity A)⁻¹).1 * (sl2cParity A).1 = 1 from
            congr_arg Subtype.val (inv_mul_cancel (sl2cParity A)), Matrix.one_mul]
  rw [hinv, Matrix.conjTranspose_conjTranspose]

/-- Parity conjugates the Dirac bispinor representation by `A ↦ (A†)⁻¹`, preserving `(1/2, 0) ⊕ (0, 1/2)`. -/
theorem paritySpinorMat_conj_diracSpinor (A : SL2C) :
    paritySpinorMat * diracSpinorMat A * paritySpinorMat⁻¹ = diracSpinorMat (sl2cParity A) := by
  have hp : paritySpinorMat = block4 0 1 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [paritySpinorMat, diracGamma, pauliSigma, pauliSigmaBar, etaDiag, block4]
  rw [paritySpinorMat_inv, hp, diracSpinorMat, diracSpinorMat, sl2cParity_inv_val_conjTranspose, block4_mul', block4_mul']
  simp [sl2cParity]

/-- No invertible `2 × 2` matrix intertwines the chiral representations `A ↦ A` and `A ↦ (A†)⁻¹`. -/
theorem no_chiral_parity_intertwiner :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, IsUnit M.det ∧ ∀ A : SL2C, M * A.1 = (A⁻¹).1ᴴ * M := by
  rintro ⟨M, hM, hinter⟩
  let A : SL2C := ⟨!![2 * I, 0; 0, -(I / 2)], by rw [Matrix.det_fin_two]; simp; ring_nf; rw [Complex.I_sq]; norm_num⟩
  have hA : M * A.1 * M⁻¹ = (A⁻¹).1ᴴ := by rw [hinter A, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.mul_one]
  have htr : A.1.trace = ((A⁻¹).1ᴴ).trace := by
    calc A.1.trace = (M * A.1 * M⁻¹).trace := by rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul M hM, Matrix.one_mul]
      _ = ((A⁻¹).1ᴴ).trace := congr_arg Matrix.trace hA
  have hinvA : (A⁻¹).1 = !![-(I / 2), 0; 0, 2 * I] := by
    have hm : A.1 * !![-(I / 2), 0; 0, 2 * I] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp
    have h := congr_arg ((A⁻¹).1 * ·) hm
    rw [← Matrix.mul_assoc, show (A⁻¹).1 * A.1 = 1 from congr_arg Subtype.val (inv_mul_cancel A),
      Matrix.one_mul, Matrix.mul_one] at h; exact h.symm
  rw [hinvA] at htr; have him := congr_arg Complex.im htr
  simp [A, Matrix.trace_fin_two] at him; linarith

/-! ### Section 4: Charge Conjugation `C`, Majorana–Weyl Equivalence, and Algebraic `CPT` -/

/-- Charge conjugation matrix `C = i γ² = [[0, i σ₂], [-i σ₂, 0]]` in the chiral Weyl basis. -/
def chargeConjMat : Matrix (Fin 4) (Fin 4) ℂ := I • diracGamma 2
private def eps2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
theorem chargeConjMat_eq_block4 : chargeConjMat = block4 0 eps2 (-eps2) 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chargeConjMat, diracGamma, pauliSigma, pauliSigmaBar, etaDiag, block4, eps2]
theorem chargeConjMat_real : chargeConjMat.map star = chargeConjMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chargeConjMat_eq_block4, block4, eps2]
theorem chargeConjMat_sq : chargeConjMat * chargeConjMat = 1 := by
  rw [chargeConjMat_eq_block4, block4_mul']; ext i j; fin_cases i <;> fin_cases j <;> simp [block4, eps2]
theorem chargeConjMat_inv : chargeConjMat⁻¹ = chargeConjMat := Matrix.inv_eq_right_inv chargeConjMat_sq

/-- Antilinear charge conjugation operator `ψ ↦ C *ᵥ star ψ` on 4D Dirac spinors. -/
def chargeConjOp (ψ : Fin 4 → ℂ) : Fin 4 → ℂ := chargeConjMat *ᵥ star ψ
private lemma star_mulVec (M : Matrix (Fin 4) (Fin 4) ℂ) (ψ : Fin 4 → ℂ) :
    star (M *ᵥ ψ) = M.map star *ᵥ star ψ := by ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Involution: `C² = +1` on 4D Dirac spinors. -/
theorem chargeConjOp_involutive (ψ : Fin 4 → ℂ) : chargeConjOp (chargeConjOp ψ) = ψ := by
  unfold chargeConjOp
  rw [star_mulVec, chargeConjMat_real, star_star, Matrix.mulVec_mulVec, chargeConjMat_sq, Matrix.one_mulVec]

private lemma sl2c_eps_intertwine (A : SL2C) :
    eps2 * (A⁻¹).1ᵀ = A.1 * eps2 ∧ (-eps2) * A.1.map star = (A⁻¹).1ᴴ * (-eps2) := by
  have hdet := A.2; rw [Matrix.det_fin_two] at hdet
  have hinv : (A⁻¹).1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
    have hm : A.1 * !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hdet | ring
    have h := congr_arg ((A⁻¹).1 * ·) hm
    rw [← Matrix.mul_assoc, show (A⁻¹).1 * A.1 = 1 from congr_arg Subtype.val (inv_mul_cancel A),
      Matrix.one_mul, Matrix.mul_one] at h; exact h.symm
  constructor <;> (rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [eps2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply])

/-- Charge conjugation intertwines the Dirac bispinor representation identically for every `A ∈ SL(2, ℂ)`. -/
theorem chargeConjOp_intertwines_diracSpinor (A : SL2C) (ψ : Fin 4 → ℂ) :
    chargeConjOp (diracSpinorMat A *ᵥ ψ) = diracSpinorMat A *ᵥ chargeConjOp ψ := by
  unfold chargeConjOp; rw [star_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
  have hmap : (diracSpinorMat A).map star = block4 (A.1.map star) 0 0 (A⁻¹).1ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diracSpinorMat, block4, conjTranspose_apply]
  rw [hmap, chargeConjMat_eq_block4, diracSpinorMat, block4_mul', block4_mul']
  simp only [zero_mul, mul_zero, add_zero, zero_add, (sl2c_eps_intertwine A).1, (sl2c_eps_intertwine A).2]

/-- 4D charge conjugation anticommutes with `γ⁵` and therefore flips chirality (`L ↔ R`). -/
theorem chargeConjOp_anticomm_gamma5 (ψ : Fin 4 → ℂ) :
    chargeConjOp (gamma5 *ᵥ ψ) = -(gamma5 *ᵥ chargeConjOp ψ) := by
  unfold chargeConjOp
  have hg5r : gamma5.map star = gamma5 := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma5_eq_block4, block4]
  have hanti : chargeConjMat * gamma5 = -(gamma5 * chargeConjMat) := by
    rw [chargeConjMat, Matrix.smul_mul, Matrix.mul_smul, eq_neg_of_add_eq_zero_right (gamma5_anticomm 2), smul_neg]
  rw [star_mulVec, hg5r, Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

theorem chargeConjOp_swaps_chirality (ψ : Fin 4 → ℂ) :
    chargeConjOp (projL *ᵥ ψ) = projR *ᵥ chargeConjOp ψ ∧
      chargeConjOp (projR *ᵥ ψ) = projL *ᵥ chargeConjOp ψ := by
  have hsmul (r : ℝ) (u : Fin 4 → ℂ) : chargeConjOp ((r : ℂ) • u) = (r : ℂ) • chargeConjOp u := by simp [chargeConjOp, Matrix.mulVec_smul]
  have hhalf : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  refine ⟨?_, ?_⟩ <;> simp only [projL, projR, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  · rw [hhalf, hsmul, show chargeConjOp (ψ - gamma5 *ᵥ ψ) = chargeConjOp ψ - chargeConjOp (gamma5 *ᵥ ψ) by
      simp [chargeConjOp, Matrix.mulVec_sub], chargeConjOp_anticomm_gamma5, sub_neg_eq_add]
  · rw [hhalf, hsmul, show chargeConjOp (ψ + gamma5 *ᵥ ψ) = chargeConjOp ψ + chargeConjOp (gamma5 *ᵥ ψ) by
      simp [chargeConjOp, Matrix.mulVec_add], chargeConjOp_anticomm_gamma5, sub_eq_add_neg]

theorem chargeConjMat_conj_gamma (μ : Fin 4) :
    chargeConjMat * (diracGamma μ).map star * chargeConjMat⁻¹ = -diracGamma μ := by
  have hg2sq : diracGamma 2 * diracGamma 2 = -1 := smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by
    simpa [eta, etaDiag, two_smul] using dirac_clifford_relation 2 2)
  rw [chargeConjMat_inv, chargeConjMat]
  by_cases hμ : μ = 2
  · subst hμ
    have hst : (diracGamma 2).map star = -diracGamma 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma, pauliSigma, pauliSigmaBar, etaDiag, block4]
    rw [hst, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg, hg2sq, Matrix.neg_mul, Matrix.one_mul]
  · have hst : (diracGamma μ).map star = diracGamma μ := by
      fin_cases μ <;> (try contradiction) <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma, pauliSigma, pauliSigmaBar, etaDiag, block4])
    have hη : eta 2 μ = 0 := by fin_cases μ <;> simp_all [eta, etaDiag]
    have hcl := dirac_clifford_relation 2 μ; rw [hη] at hcl; simp at hcl
    have ha : diracGamma 2 * diracGamma μ = -(diracGamma μ * diracGamma 2) := eq_neg_of_add_eq_zero_left hcl
    rw [hst, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_one_smul,
      ha, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hg2sq, Matrix.mul_neg, Matrix.mul_one]

/-- Real `SL(2, ℂ)`-invariant subspace of 4D Majorana spinors `{ ψ ∈ ℂ⁴ | C(ψ) = ψ }`. -/
def majoranaSubspace : Submodule ℝ (Fin 4 → ℂ) where
  carrier := { ψ | chargeConjOp ψ = ψ }
  add_mem' {x y} hx hy := by
    change chargeConjOp (x + y) = x + y
    simp only [chargeConjOp, star_add, Matrix.mulVec_add]; exact congrArg₂ (· + ·) hx hy
  zero_mem' := by change chargeConjOp 0 = 0; simp [chargeConjOp]
  smul_mem' r {x} hx := by
    change chargeConjOp ((r : ℂ) • x) = (r : ℂ) • x
    simpa [chargeConjOp, Matrix.mulVec_smul] using congr_arg ((r : ℂ) • ·) hx

theorem majorana_sl2c_invariant (A : SL2C) {ψ : Fin 4 → ℂ} (hψ : ψ ∈ majoranaSubspace) :
    diracSpinorMat A *ᵥ ψ ∈ majoranaSubspace := by
  change chargeConjOp (diracSpinorMat A *ᵥ ψ) = diracSpinorMat A *ᵥ ψ
  rw [chargeConjOp_intertwines_diracSpinor, hψ]

lemma mem_majoranaSubspace_iff (ψ : Fin 4 → ℂ) :
    ψ ∈ majoranaSubspace ↔ ψ 2 = -star (ψ 1) ∧ ψ 3 = star (ψ 0) := by
  change chargeConjOp ψ = ψ ↔ _
  refine ⟨fun h => ?_, fun ⟨h2, h3⟩ => by
    ext i; fin_cases i <;> simp [chargeConjOp, chargeConjMat_eq_block4, block4, eps2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, h3]⟩
  have h2 := congr_fun h 2; have h3 := congr_fun h 3
  simp [chargeConjOp, chargeConjMat_eq_block4, block4, eps2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h2 h3
  exact ⟨h2.symm, h3.symm⟩

/-- Explicit `ℝ`-linear equivalence between 4D Majorana spinors and 2-component left-handed Weyl spinors. -/
def majoranaWeylLeftEquiv : majoranaSubspace ≃ₗ[ℝ] (Fin 2 → ℂ) where
  toFun ψ := ![ψ.1 0, ψ.1 1]
  invFun u := ⟨![u 0, u 1, -star (u 1), star (u 0)], (mem_majoranaSubspace_iff _).mpr ⟨rfl, rfl⟩⟩
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv ψ := Subtype.ext (by
    rcases (mem_majoranaSubspace_iff ψ.1).mp ψ.2 with ⟨h2, h3⟩; ext i; fin_cases i <;> simp [h2, h3])
  right_inv _ := by ext i; fin_cases i <;> simp

/-- `SL(2, ℂ)`-equivariance and real dimension 4 of the 4D Majorana ↔ left-Weyl isomorphism. -/
theorem majoranaWeylLeftEquiv_sl2c_equivariant (A : SL2C) (ψ : majoranaSubspace) :
    majoranaWeylLeftEquiv ⟨diracSpinorMat A *ᵥ ψ.1, majorana_sl2c_invariant A ψ.2⟩ =
      A.1 *ᵥ majoranaWeylLeftEquiv ψ := by
  ext i; fin_cases i <;> simp [majoranaWeylLeftEquiv, diracSpinorMat, block4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
theorem majoranaSubspace_finrank : Module.finrank ℝ majoranaSubspace = 4 := by
  rw [majoranaWeylLeftEquiv.finrank_eq, Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]

/-- Non-existence of nonzero 4D Majorana–Weyl spinors (left-handed and right-handed). -/
theorem no_nonzero_majorana_weyl_left (ψ : Fin 4 → ℂ)
    (hM : chargeConjOp ψ = ψ) (hL : projL *ᵥ ψ = ψ) : ψ = 0 := by
  rcases (mem_majoranaSubspace_iff ψ).mp hM with ⟨h2, h3⟩
  rcases (mem_weylLeftSubspace_iff ψ).mp hL with ⟨z2, z3⟩
  ext i; fin_cases i
  · simpa using congr_arg star (by rw [← h3, z3] : star (ψ 0) = 0)
  · simpa using congr_arg star (by simpa using h2.symm.trans z2 : star (ψ 1) = 0)
  · exact z2
  · exact z3
theorem no_nonzero_majorana_weyl_right (ψ : Fin 4 → ℂ)
    (hM : chargeConjOp ψ = ψ) (hR : projR *ᵥ ψ = ψ) : ψ = 0 := by
  rcases (mem_majoranaSubspace_iff ψ).mp hM with ⟨h2, h3⟩
  rcases (mem_weylRightSubspace_iff ψ).mp hR with ⟨z0, z1⟩
  ext i; fin_cases i
  · exact z0
  · exact z1
  · simp [h2, z1]
  · simp [h3, z0]

/-- Algebraic `CPT` inversion (`γ⁵` implements `PT = -I₄` on `γ^μ` and commutes with `SL(2, ℂ)`). -/
theorem gamma5_inv : gamma5⁻¹ = gamma5 := Matrix.inv_eq_right_inv gamma5_sq
theorem cpt_conj_gamma (μ : Fin 4) : gamma5 * diracGamma μ * gamma5⁻¹ = -diracGamma μ := by
  rw [gamma5_inv, eq_neg_of_add_eq_zero_left (gamma5_anticomm μ), Matrix.neg_mul, Matrix.mul_assoc, gamma5_sq, Matrix.mul_one]
theorem cpt_conj_gamma_ptMat (μ : Fin 4) :
    gamma5 * diracGamma μ * gamma5⁻¹ = ∑ ν : Fin 4, (ptMat ν μ : ℂ) • diracGamma ν := by
  rw [cpt_conj_gamma]; fin_cases μ <;> simp [ptMat, Fin.sum_univ_four]
theorem cpt_conj_diracSpinor (A : SL2C) : gamma5 * diracSpinorMat A * gamma5⁻¹ = diracSpinorMat A := by
  rw [gamma5_inv, ← diracSpinor_comm_gamma5 A, Matrix.mul_assoc, gamma5_sq, Matrix.mul_one]

/-! ### Section 5: Concrete Sanity Witnesses and Master Summary -/

/-- Non-trivial witnesses: nonzero Majorana spinor `![1, 0, 0, 1]` and left Weyl spinor `![1, 0, 0, 0]`
mapped to right-handed chirality by both `P` and `C`. -/
theorem discrete_lorentz_cpt_sanity_witnesses :
    let ψM : Fin 4 → ℂ := ![1, 0, 0, 1]
    let ψL : Fin 4 → ℂ := ![1, 0, 0, 0]
    ψM ∈ majoranaSubspace ∧ ψM ≠ 0 ∧
      ψL ∈ weylLeftSubspace ∧ paritySpinorMat *ᵥ ψL ∈ weylRightSubspace ∧
      chargeConjOp ψL ∈ weylRightSubspace := by
  intro ψM ψL
  refine ⟨(mem_majoranaSubspace_iff ψM).mpr (by simp [ψM]), fun h => by have := congr_fun h 0; simp [ψM] at this,
    (mem_weylLeftSubspace_iff ψL).mpr (by simp [ψL]), ?_, ?_⟩
  · change projR *ᵥ (paritySpinorMat *ᵥ ψL) = paritySpinorMat *ᵥ ψL
    rw [Matrix.mulVec_mulVec, ← paritySpinorMat_swaps_projectors.1, ← Matrix.mulVec_mulVec,
      (mem_weylLeftSubspace_iff ψL).mpr (by simp [ψL])]
  · change projR *ᵥ chargeConjOp ψL = chargeConjOp ψL
    rw [← (chargeConjOp_swaps_chirality ψL).1, (mem_weylLeftSubspace_iff ψL).mpr (by simp [ψL])]

/-- Master summary of the four `O(1, 3)` components, chirality projectors, `P / C / CPT` actions on
4D Dirac–Weyl spinors, and the 4D Majorana–Weyl equivalence and obstruction. -/
theorem discrete_lorentz_dirac_cpt_master :
    (∀ Λ : FullLorentzGroup, (Λ.val.det = 1 ∨ Λ.val.det = -1) ∧ (1 ≤ Λ.val 0 0 ∨ Λ.val 0 0 ≤ -1)) ∧
    Function.Surjective lorentzComponent ∧
    (∀ Λ : FullLorentzGroup, Λ ∈ lorentzComponent.ker ↔ ProperOrthochronous Λ) ∧
    (gamma5 * gamma5 = 1 ∧ (∀ μ : Fin 4, gamma5 * diracGamma μ + diracGamma μ * gamma5 = 0) ∧
      ∀ A : SL2C, diracSpinorMat A * gamma5 = gamma5 * diracSpinorMat A) ∧
    (projL * projL = projL ∧ projR * projR = projR ∧ projL + projR = 1 ∧ projL * projR = 0) ∧
    ((∀ μ : Fin 4, paritySpinorMat * diracGamma μ * paritySpinorMat⁻¹ = (parityMat μ μ : ℂ) • diracGamma μ) ∧
      paritySpinorMat * gamma5 = -(gamma5 * paritySpinorMat) ∧
      (∀ A : SL2C, paritySpinorMat * diracSpinorMat A * paritySpinorMat⁻¹ = diracSpinorMat (sl2cParity A)) ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, IsUnit M.det ∧ ∀ A : SL2C, M * A.1 = (A⁻¹).1ᴴ * M) ∧
    ((∀ ψ : Fin 4 → ℂ, chargeConjOp (chargeConjOp ψ) = ψ) ∧
      (∀ (A : SL2C) (ψ : Fin 4 → ℂ), chargeConjOp (diracSpinorMat A *ᵥ ψ) = diracSpinorMat A *ᵥ chargeConjOp ψ) ∧
      (∀ ψ : Fin 4 → ℂ, chargeConjOp (gamma5 *ᵥ ψ) = -(gamma5 *ᵥ chargeConjOp ψ))) ∧
    (Module.finrank ℝ majoranaSubspace = 4 ∧
      (∀ (A : SL2C) (ψ : majoranaSubspace),
        majoranaWeylLeftEquiv ⟨diracSpinorMat A *ᵥ ψ.1, majorana_sl2c_invariant A ψ.2⟩ =
          A.1 *ᵥ majoranaWeylLeftEquiv ψ) ∧
      (∀ ψ : Fin 4 → ℂ, chargeConjOp ψ = ψ → projL *ᵥ ψ = ψ → ψ = 0)) ∧
    ((∀ μ : Fin 4, gamma5 * diracGamma μ * gamma5⁻¹ = -diracGamma μ) ∧
      ∀ A : SL2C, gamma5 * diracSpinorMat A * gamma5⁻¹ = diracSpinorMat A) :=
  ⟨fun Λ => ⟨fullLorentz_det_eq_one_or_neg_one Λ, fullLorentz_00_dichotomy Λ⟩,
   lorentzComponent_surjective, lorentzComponent_ker_iff,
   ⟨gamma5_sq, gamma5_anticomm, diracSpinor_comm_gamma5⟩,
   ⟨projL_sq, projR_sq, projL_add_projR, projL_mul_projR⟩,
   ⟨paritySpinorMat_conj_gamma, paritySpinorMat_anticomm_gamma5,
    paritySpinorMat_conj_diracSpinor, no_chiral_parity_intertwiner⟩,
   ⟨chargeConjOp_involutive, chargeConjOp_intertwines_diracSpinor, chargeConjOp_anticomm_gamma5⟩,
   ⟨majoranaSubspace_finrank, majoranaWeylLeftEquiv_sl2c_equivariant, no_nonzero_majorana_weyl_left⟩,
   ⟨cpt_conj_gamma, cpt_conj_diracSpinor⟩⟩

end
end EverythingIsALie.Spacetime.Symmetries