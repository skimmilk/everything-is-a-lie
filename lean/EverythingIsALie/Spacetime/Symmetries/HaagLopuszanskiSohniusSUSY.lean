/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.PoincarePauliLubanski
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Algebraic Core of Haag–Łopuszański–Sohnius and 4D Super-Poincaré Algebra

1. **4D `𝒩 = 1` Super-Poincaré Algebra & Super-Jacobi Identity:** `ℤ₂`-graded superalgebra with
   even part the complexified Poincaré algebra of 4D spacetime (10 generators) and odd part four
   Weyl supercharges `Q_α, Q̄_{β̇}` (`10 + 4 = 14` generators), satisfying `{Q_α, Q̄_{β̇}} = 2 σ^μ_{αβ̇} P_μ`
   and the full `ℤ₂`-graded Super-Jacobi identity across `(B, B, B)`, `(B, B, F)`, `(B, F, F)`, `(F, F, F)`.
2. **SUSY Energy Positivity & Spontaneous Breaking:** `4 H = ∑_α (Q_α Q_α† + Q_α† Q_α)`, hence
   `0 ≤ Re ⟨ψ, H ψ⟩`, and `⟨ψ, H ψ⟩ = 0` iff all supercharges annihilate `ψ`.
3. **Boson–Fermion Degeneracy & Witten Index:** `V_B(E) ≃ₗ[ℂ] V_F(E)` for every `E ≠ 0`, and
   `dim V_B - dim V_F = dim V_B(0) - dim V_F(0)`.
4. **`𝒩`-Extended Central Charges & Exact `𝒩 = 2` BPS Bound:** `Z^{AB} = -Z^{BA}` (`dim = N(N-1)/2`,
   vanishing for `𝒩 = 1`), and `‖Z‖ ≤ M` with exact 1/2-BPS saturation iff `A_α ψ = A_α† ψ = 0`.
-/

namespace EverythingIsALie.Spacetime.Symmetries
open EverythingIsALie.Spacetime.Wigner
open Complex Matrix
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### Section 1: 4D `𝒩 = 1` Super-Poincaré Algebra and Full `ℤ₂`-Graded Super-Jacobi Identity -/

/-- Complex Minkowski metric `η = diag(+1, -1, -1, -1)` over `ℂ`. -/
def etaC : Matrix (Fin 4) (Fin 4) ℂ := eta.map Complex.ofReal
private lemma lorentzC_comm_skew {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : Xᵀ * etaC + etaC * X = 0) (hY : Yᵀ * etaC + etaC * Y = 0) : (X * Y - Y * X)ᵀ * etaC + etaC * (X * Y - Y * X) = 0 := by
  have hX' := eq_neg_of_add_eq_zero_left hX; have hY' := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc, hX', hY', Matrix.mul_neg]
  rw [← Matrix.mul_assoc Yᵀ etaC X, hY', Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ etaC Y, hX', Matrix.neg_mul, Matrix.mul_assoc]; abel
/-- Complexified 6-generator Lorentz Lie algebra `so(1, 3)_ℂ = {X ∈ M₄(ℂ) | Xᵀ η + η X = 0}`. -/
def LorentzAlgC : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := { X | Xᵀ * etaC + etaC * X = 0 }; zero_mem' := by simp
  add_mem' {X Y} hX hY := by change (X + Y)ᵀ * etaC + etaC * (X + Y) = 0; rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, show (Xᵀ * etaC + Yᵀ * etaC) + (etaC * X + etaC * Y) = (Xᵀ * etaC + etaC * X) + (Yᵀ * etaC + etaC * Y) by abel, hX, hY, add_zero]
  smul_mem' c {X} hX := by change (c • X)ᵀ * etaC + etaC * (c • X) = 0; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
  lie_mem' hX hY := lorentzC_comm_skew hX hY
private def mkLorentzMatC (v : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![0, v 0, v 1, v 2; v 0, 0, v 3, v 4; v 1, -v 3, 0, v 5; v 2, -v 4, -v 5, 0]
/-- Explicit `ℂ`-linear equivalence `so(1, 3)_ℂ ≃ₗ[ℂ] ℂ⁶`. -/
def lorentzAlgCEquivFin6 : LorentzAlgC ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun X := ![X.1 0 1, X.1 0 2, X.1 0 3, X.1 1 2, X.1 1 3, X.1 2 3]
  invFun v := ⟨mkLorentzMatC v, by ext i j; fin_cases i <;> fin_cases j <;> simp [mkLorentzMatC, etaC, eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]⟩
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  left_inv X := Subtype.ext (by
    have hE (i j : Fin 4) : X.1 j i * (etaDiag j : ℂ) + (etaDiag i : ℂ) * X.1 i j = 0 := by
      have hij := congr_fun (congr_fun X.2 i) j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, etaC, eta, Matrix.map_apply, Matrix.diagonal_apply, Fin.sum_univ_four] at hij
      fin_cases i <;> fin_cases j <;> simpa [etaDiag] using hij
    have hdiag (i : Fin 4) : X.1 i i = 0 := (mul_eq_zero.mp (show (2 : ℂ) * (etaDiag i : ℂ) * X.1 i i = 0 by linear_combination hE i i)).resolve_left (by fin_cases i <;> simp [etaDiag])
    have h01 := hE 0 1; have h02 := hE 0 2; have h03 := hE 0 3; have h12 := hE 1 2; have h13 := hE 1 3; have h23 := hE 2 3
    simp only [etaDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one, Complex.ofReal_neg] at h01 h02 h03 h12 h13 h23
    have h10 : X.1 1 0 = X.1 0 1 := by linear_combination -h01
    have h20 : X.1 2 0 = X.1 0 2 := by linear_combination -h02
    have h30 : X.1 3 0 = X.1 0 3 := by linear_combination -h03
    have h21 : X.1 2 1 = -X.1 1 2 := by linear_combination -h12
    have h31 : X.1 3 1 = -X.1 1 3 := by linear_combination -h13
    have h32 : X.1 3 2 = -X.1 2 3 := by linear_combination -h23
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkLorentzMatC, hdiag, h10, h20, h30, h21, h31, h32])
  right_inv _ := by ext k; fin_cases k <;> rfl

theorem finrank_lorentzAlgC : Module.finrank ℂ LorentzAlgC = 6 := by rw [lorentzAlgCEquivFin6.finrank_eq, Module.finrank_fin_fun]
private lemma map_ofReal_skew {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : Xᵀ * eta + eta * X = 0) :
    (X.map Complex.ofReal)ᵀ * etaC + etaC * X.map Complex.ofReal = 0 := by
  have h := congr_arg (Matrix.map · Complex.ofReal) hX
  ext i j; simpa [etaC, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] using congr_fun (congr_fun h i) j
def lorentzGenC (μ ν : Fin 4) : LorentzAlgC := ⟨(lorentzGenMat μ ν).map Complex.ofReal, map_ofReal_skew (lorentzGenMat_skew μ ν)⟩

/-- Even sector (complexified Poincaré algebra of 4D spacetime, 10 generators), odd Weyl sector
(4 generators), and full 4D `𝒩 = 1` super-Poincaré space (`10 + 4 = 14` generators). -/
abbrev SuperEven := LorentzAlgC × (Fin 4 → ℂ)
abbrev SuperOdd := (Fin 2 → ℂ) × (Fin 2 → ℂ)
abbrev SuperPoincare := SuperEven × SuperOdd
theorem finrank_superPoincare :
    Module.finrank ℂ SuperEven = 10 ∧ Module.finrank ℂ SuperOdd = 4 ∧ Module.finrank ℂ SuperPoincare = 14 := by
  have : FiniteDimensional ℂ LorentzAlgC := lorentzAlgCEquivFin6.symm.finiteDimensional
  have hE : Module.finrank ℂ SuperEven = 10 := by rw [Module.finrank_prod, finrank_lorentzAlgC, Module.finrank_fin_fun]
  have hO : Module.finrank ℂ SuperOdd = 4 := by rw [Module.finrank_prod, Module.finrank_fin_fun]
  exact ⟨hE, hO, by rw [Module.finrank_prod, hE, hO]⟩
def superM (μ ν : Fin 4) : SuperEven := (lorentzGenC μ ν, 0)
def superP (μ : Fin 4) : SuperEven := (0, Pi.single μ 1)
def superPUp (μ : Fin 4) : SuperEven := (etaDiag μ : ℂ) • superP μ
def superQ (α : Fin 2) : SuperOdd := (Pi.single α 1, 0)
def superQBar (β : Fin 2) : SuperOdd := (0, Pi.single β 1)

/-- Left-handed `(1/2, 0)` and right-handed `(0, 1/2)` Weyl actions of `so(1, 3)_ℂ`. -/
def weylL (L : LorentzAlgC) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(L.1 0 1 • weylUpperM 0 1 + L.1 0 2 • weylUpperM 0 2 + L.1 0 3 • weylUpperM 0 3 + L.1 1 2 • weylUpperM 1 2 + L.1 1 3 • weylUpperM 1 3 + L.1 2 3 • weylUpperM 2 3)
def weylR (L : LorentzAlgC) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(L.1 0 1 • weylLowerM 0 1 + L.1 0 2 • weylLowerM 0 2 + L.1 0 3 • weylLowerM 0 3 + L.1 1 2 • weylLowerM 1 2 + L.1 1 3 • weylLowerM 1 3 + L.1 2 3 • weylLowerM 2 3)
private lemma weylL_eq_mat (L : LorentzAlgC) : weylL L = !![(L.1 0 3 + I * L.1 1 2) / 2, (L.1 0 1 - I * L.1 0 2 - L.1 1 3 + I * L.1 2 3) / 2; (L.1 0 1 + I * L.1 0 2 + L.1 1 3 + I * L.1 2 3) / 2, -(L.1 0 3 + I * L.1 1 2) / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [weylL, weylUpperM, pauliSigma, pauliSigmaBar, etaDiag]; ring_nf)
private lemma weylR_eq_mat (L : LorentzAlgC) : weylR L = !![(-L.1 0 3 + I * L.1 1 2) / 2, (-L.1 0 1 + I * L.1 0 2 - L.1 1 3 + I * L.1 2 3) / 2; (-L.1 0 1 - I * L.1 0 2 + L.1 1 3 + I * L.1 2 3) / 2, -(-L.1 0 3 + I * L.1 1 2) / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [weylR, weylLowerM, pauliSigma, pauliSigmaBar, etaDiag]; ring_nf)
private lemma weylL_gen (μ ν : Fin 4) : weylL (lorentzGenC μ ν) = weylUpperM μ ν := by
  fin_cases μ <;> fin_cases ν <;> (ext i j; fin_cases i <;> fin_cases j <;> (simp [weylL_eq_mat, lorentzGenC, lorentzGenMat, eta, etaDiag, weylUpperM, pauliSigma, pauliSigmaBar]; try ring))
private lemma weylR_gen (μ ν : Fin 4) : weylR (lorentzGenC μ ν) = weylLowerM μ ν := by
  fin_cases μ <;> fin_cases ν <;> (ext i j; fin_cases i <;> fin_cases j <;> (simp [weylR_eq_mat, lorentzGenC, lorentzGenMat, eta, etaDiag, weylLowerM, pauliSigma, pauliSigmaBar]; try ring))
private lemma lorentzC_val_eq (L : LorentzAlgC) : L.1 = mkLorentzMatC ![L.1 0 1, L.1 0 2, L.1 0 3, L.1 1 2, L.1 1 3, L.1 2 3] := congr_arg Subtype.val (lorentzAlgCEquivFin6.left_inv L).symm
private lemma weylL_bracket (X Y : LorentzAlgC) : weylL ⁅X, Y⁆ = weylL X * weylL Y - weylL Y * weylL X := by
  have hXY : ⁅X, Y⁆.1 = X.1 * Y.1 - Y.1 * X.1 := rfl
  rw [weylL_eq_mat, weylL_eq_mat, weylL_eq_mat, hXY, lorentzC_val_eq X, lorentzC_val_eq Y]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [mkLorentzMatC]; ring_nf; simp only [Complex.I_sq]; ring)
private lemma weylR_bracket (X Y : LorentzAlgC) : weylR ⁅X, Y⁆ = weylR X * weylR Y - weylR Y * weylR X := by
  have hXY : ⁅X, Y⁆.1 = X.1 * Y.1 - Y.1 * X.1 := rfl
  rw [weylR_eq_mat, weylR_eq_mat, weylR_eq_mat, hXY, lorentzC_val_eq X, lorentzC_val_eq Y]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [mkLorentzMatC]; ring_nf; simp only [Complex.I_sq]; ring)
private lemma weyl_sigmaBar_cov (L : LorentzAlgC) (τ : Fin 4) : ∑ ρ : Fin 4, L.1 τ ρ • pauliSigmaBar ρ = -(weylL L) * pauliSigmaBar τ + pauliSigmaBar τ * weylR L := by
  rw [weylL_eq_mat, weylR_eq_mat, lorentzC_val_eq L]
  fin_cases τ <;> (ext i j; fin_cases i <;> fin_cases j <;> (simp [mkLorentzMatC, pauliSigmaBar, pauliSigma, etaDiag, Fin.sum_univ_four]; ring_nf; try (simp only [Complex.I_sq]; ring)))

/-- `ℤ₂`-graded super-Poincaré brackets `[B, B]`, `[B, F]`, `[F, B]`, and `{F, F}`. -/
def bracketBB (B₁ B₂ : SuperEven) : SuperEven := (⁅B₁.1, B₂.1⁆, B₁.1.1 *ᵥ B₂.2 - B₂.1.1 *ᵥ B₁.2)
def bracketBF (B : SuperEven) (F : SuperOdd) : SuperOdd := (-(weylL B.1)ᵀ *ᵥ F.1, weylR B.1 *ᵥ F.2)
def bracketFB (F : SuperOdd) (B : SuperEven) : SuperOdd := -bracketBF B F
def anticommFF (F₁ F₂ : SuperOdd) : SuperEven :=
  (0, fun τ => 2 * (dotProduct F₁.1 (pauliSigmaBar τ *ᵥ F₂.2) + dotProduct F₂.1 (pauliSigmaBar τ *ᵥ F₁.2)))
def poincareToSuperEven (X : PoincareAlg) : SuperEven :=
  (⟨(block4Of5 X.1).map Complex.ofReal, map_ofReal_skew X.2.1⟩, fun μ => (transOf5 X.1 μ : ℂ))
theorem poincareToSuperEven_bracket (X Y : PoincareAlg) :
    bracketBB (poincareToSuperEven X) (poincareToSuperEven Y) = poincareToSuperEven ⁅X, Y⁆ := by
  have hB : block4Of5 ⁅X, Y⁆.1 = block4Of5 X.1 * block4Of5 Y.1 - block4Of5 Y.1 * block4Of5 X.1 := by
    ext i j; change (X.1 * Y.1 - Y.1 * X.1) i.castSucc j.castSucc = _
    simp [block4Of5, Matrix.mul_apply, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, X.2.2, Y.2.2]
  have hT : transOf5 ⁅X, Y⁆.1 = block4Of5 X.1 *ᵥ transOf5 Y.1 - block4Of5 Y.1 *ᵥ transOf5 X.1 := by
    ext i; change (X.1 * Y.1 - Y.1 * X.1) i.castSucc 4 = _
    simp [transOf5, block4Of5, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, X.2.2, Y.2.2]
  refine Prod.ext (Subtype.ext (by ext i j; change ((block4Of5 X.1).map Complex.ofReal * (block4Of5 Y.1).map Complex.ofReal - (block4Of5 Y.1).map Complex.ofReal * (block4Of5 X.1).map Complex.ofReal) i j = ((block4Of5 ⁅X, Y⁆.1).map Complex.ofReal) i j; rw [hB]; simp [Matrix.mul_apply, Fin.sum_univ_four]))
    (by ext i; change ((block4Of5 X.1).map Complex.ofReal *ᵥ (fun μ => (transOf5 Y.1 μ : ℂ)) - (block4Of5 Y.1).map Complex.ofReal *ᵥ (fun μ => (transOf5 X.1 μ : ℂ))) i = (transOf5 ⁅X, Y⁆.1 i : ℂ); rw [hT]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four])

/-- Explicit 4D `𝒩 = 1` super-Poincaré generator brackets, including `{Q_α, Q̄_{β̇}} = 2 σ^μ_{αβ̇} P_μ`. -/
theorem superPoincare_generator_brackets (μ ν : Fin 4) (α β : Fin 2) :
    bracketBF (superP μ) (superQ α) = 0 ∧ bracketBF (superP μ) (superQBar β) = 0 ∧
    bracketBF (superM μ ν) (superQ α) = (-(weylUpperM μ ν)ᵀ *ᵥ Pi.single α 1, 0) ∧
    bracketBF (superM μ ν) (superQBar β) = (0, weylLowerM μ ν *ᵥ Pi.single β 1) ∧
    anticommFF (superQ α) (superQ β) = 0 ∧ anticommFF (superQBar α) (superQBar β) = 0 ∧
    anticommFF (superQ α) (superQBar β) = (2 : ℂ) • ∑ ρ : Fin 4, pauliSigma ρ α β • superPUp ρ := by
  have h0L : weylL 0 = 0 := by simp [weylL]
  have h0R : weylR 0 = 0 := by simp [weylR]
  exact ⟨by simp [bracketBF, superP, h0L, h0R], by simp [bracketBF, superP, h0L, h0R],
    by simp [bracketBF, superM, superQ, weylL_gen], by simp [bracketBF, superM, superQBar, weylR_gen],
    by ext <;> simp [anticommFF, superQ], by ext <;> simp [anticommFF, superQBar],
    Prod.ext (by simp [anticommFF, superPUp, superP, Prod.fst_sum]) (by ext τ; simp [anticommFF, superQ, superQBar, superPUp, superP, pauliSigmaBar, Prod.snd_sum, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply, mul_comm])⟩

theorem bracketBB_antisymm (B₁ B₂ : SuperEven) : bracketBB B₂ B₁ = -bracketBB B₁ B₂ :=
  Prod.ext (lie_skew B₂.1 B₁.1).symm (by change B₂.1.1 *ᵥ B₁.2 - B₁.1.1 *ᵥ B₂.2 = -(B₁.1.1 *ᵥ B₂.2 - B₂.1.1 *ᵥ B₁.2); abel)
theorem anticommFF_symm (F₁ F₂ : SuperOdd) : anticommFF F₁ F₂ = anticommFF F₂ F₁ :=
  Prod.ext rfl (funext fun τ => by simp [anticommFF, add_comm])

/-- **Super-Jacobi `(B, B, B)` sector:** Bosonic Poincaré Jacobi identity. -/
theorem superJacobi_BBB (B₁ B₂ B₃ : SuperEven) :
    bracketBB B₁ (bracketBB B₂ B₃) + bracketBB B₂ (bracketBB B₃ B₁) + bracketBB B₃ (bracketBB B₁ B₂) = 0 :=
  Prod.ext (lie_jacobi B₁.1 B₂.1 B₃.1) (by
    change (B₁.1.1 *ᵥ (B₂.1.1 *ᵥ B₃.2 - B₃.1.1 *ᵥ B₂.2) - (B₂.1.1 * B₃.1.1 - B₃.1.1 * B₂.1.1) *ᵥ B₁.2) +
      (B₂.1.1 *ᵥ (B₃.1.1 *ᵥ B₁.2 - B₁.1.1 *ᵥ B₃.2) - (B₃.1.1 * B₁.1.1 - B₁.1.1 * B₃.1.1) *ᵥ B₂.2) +
      (B₃.1.1 *ᵥ (B₁.1.1 *ᵥ B₂.2 - B₂.1.1 *ᵥ B₁.2) - (B₁.1.1 * B₂.1.1 - B₂.1.1 * B₁.1.1) *ᵥ B₃.2) = 0
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]; abel)

/-- **Super-Jacobi `(B, B, F)` sector:** Weyl spinor representation homomorphism. -/
theorem superJacobi_BBF (B₁ B₂ : SuperEven) (F : SuperOdd) :
    bracketBF B₁ (bracketBF B₂ F) + bracketBF B₂ (bracketFB F B₁) + bracketFB F (bracketBB B₁ B₂) = 0 :=
  Prod.ext (by
    change -(weylL B₁.1)ᵀ *ᵥ (-(weylL B₂.1)ᵀ *ᵥ F.1) + -(weylL B₂.1)ᵀ *ᵥ -(-(weylL B₁.1)ᵀ *ᵥ F.1) + -(-(weylL ⁅B₁.1, B₂.1⁆)ᵀ *ᵥ F.1) = 0
    rw [weylL_bracket, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.sub_mulVec]; abel)
  (by change weylR B₁.1 *ᵥ (weylR B₂.1 *ᵥ F.2) + weylR B₂.1 *ᵥ -(weylR B₁.1 *ᵥ F.2) + -(weylR ⁅B₁.1, B₂.1⁆ *ᵥ F.2) = 0
      rw [weylR_bracket]; simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mulVec]; abel)

/-- **Super-Jacobi `(B, F, F)` sector:** Lorentz covariance of `{Q_α, Q̄_{β̇}} = 2 σ^μ_{αβ̇} P_μ`. -/
theorem superJacobi_BFF (B : SuperEven) (F₁ F₂ : SuperOdd) :
    bracketBB B (anticommFF F₁ F₂) = anticommFF (bracketBF B F₁) F₂ + anticommFF F₁ (bracketBF B F₂) := by
  have hpair (q qbar : Fin 2 → ℂ) (τ : Fin 4) : (B.1.1 *ᵥ fun ρ => dotProduct q (pauliSigmaBar ρ *ᵥ qbar)) τ =
      dotProduct (-(weylL B.1)ᵀ *ᵥ q) (pauliSigmaBar τ *ᵥ qbar) + dotProduct q (pauliSigmaBar τ *ᵥ (weylR B.1 *ᵥ qbar)) := by
    have h1 : (B.1.1 *ᵥ fun ρ => dotProduct q (pauliSigmaBar ρ *ᵥ qbar)) τ = dotProduct q ((∑ ρ : Fin 4, B.1.1 τ ρ • pauliSigmaBar ρ) *ᵥ qbar) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => by ring
    rw [h1, weyl_sigmaBar_cov B.1 τ, Matrix.add_mulVec, dotProduct_add]; congr 1
    · rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    · rw [Matrix.mulVec_mulVec]
  refine Prod.ext (by simp [bracketBB, anticommFF]) (funext fun τ => ?_)
  have hlin : (B.1.1 *ᵥ fun ρ => 2 * (dotProduct F₁.1 (pauliSigmaBar ρ *ᵥ F₂.2) + dotProduct F₂.1 (pauliSigmaBar ρ *ᵥ F₁.2))) τ =
      2 * ((B.1.1 *ᵥ fun ρ => dotProduct F₁.1 (pauliSigmaBar ρ *ᵥ F₂.2)) τ + (B.1.1 *ᵥ fun ρ => dotProduct F₂.1 (pauliSigmaBar ρ *ᵥ F₁.2)) τ) := by
    change ∑ x, B.1.1 τ x * (2 * (dotProduct F₁.1 (pauliSigmaBar x *ᵥ F₂.2) + dotProduct F₂.1 (pauliSigmaBar x *ᵥ F₁.2))) =
      2 * ((∑ x, B.1.1 τ x * dotProduct F₁.1 (pauliSigmaBar x *ᵥ F₂.2)) + (∑ x, B.1.1 τ x * dotProduct F₂.1 (pauliSigmaBar x *ᵥ F₁.2)))
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  change (B.1.1 *ᵥ fun ρ => 2 * (dotProduct F₁.1 (pauliSigmaBar ρ *ᵥ F₂.2) + dotProduct F₂.1 (pauliSigmaBar ρ *ᵥ F₁.2))) τ - ((0 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ B.2) τ =
    2 * (dotProduct (-(weylL B.1)ᵀ *ᵥ F₁.1) (pauliSigmaBar τ *ᵥ F₂.2) + dotProduct F₂.1 (pauliSigmaBar τ *ᵥ (weylR B.1 *ᵥ F₁.2))) +
    2 * (dotProduct F₁.1 (pauliSigmaBar τ *ᵥ (weylR B.1 *ᵥ F₂.2)) + dotProduct (-(weylL B.1)ᵀ *ᵥ F₂.1) (pauliSigmaBar τ *ᵥ F₁.2))
  rw [hlin, hpair F₁.1 F₂.2 τ, hpair F₂.1 F₁.2 τ]; simp only [Matrix.zero_mulVec, Pi.zero_apply, sub_zero]; ring

/-- **Super-Jacobi `(F, F, F)` sector:** Vanishes because translations commute with supercharges. -/
theorem superJacobi_FFF (F₁ F₂ F₃ : SuperOdd) :
    bracketFB F₁ (anticommFF F₂ F₃) + bracketFB F₂ (anticommFF F₃ F₁) + bracketFB F₃ (anticommFF F₁ F₂) = 0 := by
  have h0 (F A B : SuperOdd) : bracketFB F (anticommFF A B) = 0 := by simp [bracketFB, bracketBF, anticommFF, weylL, weylR]
  rw [h0, h0, h0, add_zero, add_zero]

/-! ### Section 2: SUSY Energy Positivity and Spontaneous Breaking Criterion -/

/-- Any complex inner-product space carrying a 4D `𝒩 = 1` supersymmetry operator representation. -/
structure SUSYRep (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  H : Module.End ℂ V
  P : Fin 3 → Module.End ℂ V
  Q : Fin 2 → Module.End ℂ V
  Qadj : Fin 2 → Module.End ℂ V
  isAdjoint : ∀ (α : Fin 2) (u v : V), inner ℂ u (Q α v) = inner ℂ (Qadj α u) v
  anticomm : ∀ (α β : Fin 2), Q α * Qadj β + Qadj β * Q α = (2 : ℂ) • ((if α = β then H else 0) + ∑ i : Fin 3, pauliSigma i.succ α β • P i)

private lemma adj_symm {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {A : V →ₗ[ℂ] W} {Aadj : W →ₗ[ℂ] V} (hadj : ∀ u v, inner ℂ u (A v) = inner ℂ (Aadj u) v) (x : V) (y : W) :
    inner ℂ x (Aadj y) = inner ℂ (A x) y := by
  calc inner ℂ x (Aadj y) = starRingEnd ℂ (inner ℂ (Aadj y) x) := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ (inner ℂ y (A x)) := by rw [hadj]
    _ = inner ℂ (A x) y := inner_conj_symm _ _
private lemma inner_mul_adj_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A Aadj : Module.End ℂ V}
    (hadj : ∀ u v : V, inner ℂ u (A v) = inner ℂ (Aadj u) v) (ψ : V) :
    inner ℂ ψ ((A * Aadj + Aadj * A) ψ) = ((‖A ψ‖ ^ 2 + ‖Aadj ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : inner ℂ ψ (A (Aadj ψ)) = ((‖Aadj ψ‖ ^ 2 : ℝ) : ℂ) := by rw [hadj ψ (Aadj ψ), inner_self_eq_norm_sq_to_K]; simp
  have h2 : inner ℂ ψ (Aadj (A ψ)) = ((‖A ψ‖ ^ 2 : ℝ) : ℂ) := by rw [adj_symm hadj ψ (A ψ), inner_self_eq_norm_sq_to_K]; simp
  simp only [LinearMap.add_apply, Module.End.mul_apply, inner_add_right, h1, h2]; push_cast; ring

/-- Exact Hamiltonian trace identity `4 H = (Q_0 Q_0† + Q_0† Q_0) + (Q_1 Q_1† + Q_1† Q_1)`. -/
theorem susy_hamiltonian_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : SUSYRep V) :
    (4 : ℂ) • ρ.H = (ρ.Q 0 * ρ.Qadj 0 + ρ.Qadj 0 * ρ.Q 0) + (ρ.Q 1 * ρ.Qadj 1 + ρ.Qadj 1 * ρ.Q 1) := by
  have h0 := ρ.anticomm 0 0; have h1 := ρ.anticomm 1 1
  simp only [↓reduceIte, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
    pauliSigma, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul, neg_smul, add_zero, zero_add] at h0 h1
  rw [h0, h1, ← smul_add, show (ρ.H + ρ.P 2) + (ρ.H + -ρ.P 2) = (2 : ℂ) • ρ.H by module, smul_smul]; norm_num
/-- Exact energy expectation `⟨ψ, H ψ⟩ = (‖Q_0 ψ‖² + ‖Q_0† ψ‖² + ‖Q_1 ψ‖² + ‖Q_1† ψ‖²) / 4`. -/
theorem susy_energy_expectation_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : SUSYRep V) (ψ : V) :
    inner ℂ ψ (ρ.H ψ) = (((‖ρ.Q 0 ψ‖ ^ 2 + ‖ρ.Qadj 0 ψ‖ ^ 2 + ‖ρ.Q 1 ψ‖ ^ 2 + ‖ρ.Qadj 1 ψ‖ ^ 2) / 4 : ℝ) : ℂ) := by
  have heq := congr_arg (fun T : Module.End ℂ V => inner ℂ ψ (T ψ)) (susy_hamiltonian_sum ρ)
  rw [LinearMap.smul_apply, inner_smul_right, LinearMap.add_apply, inner_add_right,
    inner_mul_adj_self (ρ.isAdjoint 0) ψ, inner_mul_adj_self (ρ.isAdjoint 1) ψ] at heq
  push_cast at heq ⊢; linear_combination heq / 4
/-- **SUSY Energy Positivity:** Every state satisfies `0 ≤ Re ⟨ψ, H ψ⟩`. -/
theorem susy_energy_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : SUSYRep V) (ψ : V) :
    0 ≤ (inner ℂ ψ (ρ.H ψ)).re := by rw [susy_energy_expectation_eq, Complex.ofReal_re]; positivity
/-- **Spontaneous SUSY Breaking Criterion:** `⟨ψ, H ψ⟩ = 0` iff all supercharges annihilate `ψ`. -/
theorem susy_vacuum_iff_annihilated {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : SUSYRep V) (ψ : V) :
    inner ℂ ψ (ρ.H ψ) = 0 ↔ ρ.Q 0 ψ = 0 ∧ ρ.Qadj 0 ψ = 0 ∧ ρ.Q 1 ψ = 0 ∧ ρ.Qadj 1 ψ = 0 := by
  rw [susy_energy_expectation_eq, Complex.ofReal_eq_zero]
  refine ⟨fun h => ?_, fun ⟨h0, h0a, h1, h1a⟩ => by simp [h0, h0a, h1, h1a]⟩
  have h0 := sq_nonneg ‖ρ.Q 0 ψ‖; have h0a := sq_nonneg ‖ρ.Qadj 0 ψ‖; have h1 := sq_nonneg ‖ρ.Q 1 ψ‖; have h1a := sq_nonneg ‖ρ.Qadj 1 ψ‖
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩

/-! ### Section 3: Equal Boson–Fermion Degeneracy and the Witten Index -/

/-- `ℤ₂`-graded inner-product space `V_B ⊕ V_F` with Hermitian odd supercharge `S (b, f) = (S_FB f, S_BF b)`. -/
structure GradedSUSYSpace (V_B V_F : Type*) [NormedAddCommGroup V_B] [InnerProductSpace ℂ V_B]
    [NormedAddCommGroup V_F] [InnerProductSpace ℂ V_F] where
  S_BF : V_B →ₗ[ℂ] V_F
  S_FB : V_F →ₗ[ℂ] V_B
  isAdjoint : ∀ (b : V_B) (f : V_F), inner ℂ f (S_BF b) = inner ℂ (S_FB f) b

namespace GradedSUSYSpace
variable {V_B V_F : Type*} [NormedAddCommGroup V_B] [InnerProductSpace ℂ V_B] [NormedAddCommGroup V_F] [InnerProductSpace ℂ V_F] (G : GradedSUSYSpace V_B V_F)
def H_B : Module.End ℂ V_B := G.S_FB.comp G.S_BF
def H_F : Module.End ℂ V_F := G.S_BF.comp G.S_FB
def S : Module.End ℂ (V_B × V_F) := ⟨⟨fun p => (G.S_FB p.2, G.S_BF p.1), fun _ _ => by simp⟩, fun _ _ => by simp⟩
theorem S_sq_apply (b : V_B) (f : V_F) : (G.S * G.S) (b, f) = (G.H_B b, G.H_F f) := rfl
def bosonEigenspace (E : ℂ) : Submodule ℂ V_B := LinearMap.ker (G.H_B - E • LinearMap.id)
def fermionEigenspace (E : ℂ) : Submodule ℂ V_F := LinearMap.ker (G.H_F - E • LinearMap.id)
/-- Explicit `ℂ`-linear isomorphism `V_B(E) ≃ₗ[ℂ] V_F(E)` induced by `S` for every `E ≠ 0`. -/
def susyEigenspaceEquiv {E : ℂ} (hE : E ≠ 0) : G.bosonEigenspace E ≃ₗ[ℂ] G.fermionEigenspace E where
  toFun b := ⟨G.S_BF b.1, by have hb : G.S_FB (G.S_BF b.1) = E • b.1 := sub_eq_zero.mp b.2; change G.S_BF (G.S_FB (G.S_BF b.1)) - E • G.S_BF b.1 = 0; rw [hb, map_smul, sub_self]⟩
  invFun f := ⟨E⁻¹ • G.S_FB f.1, by have hf : G.S_BF (G.S_FB f.1) = E • f.1 := sub_eq_zero.mp f.2; change G.S_FB (G.S_BF (E⁻¹ • G.S_FB f.1)) - E • (E⁻¹ • G.S_FB f.1) = 0; rw [map_smul, map_smul, hf, map_smul, smul_smul, smul_smul, mul_comm E⁻¹ E, sub_self]⟩
  map_add' _ _ := Subtype.ext (map_add G.S_BF _ _)
  map_smul' _ _ := Subtype.ext (map_smul G.S_BF _ _)
  left_inv b := Subtype.ext (by have hb : G.S_FB (G.S_BF b.1) = E • b.1 := sub_eq_zero.mp b.2; change E⁻¹ • G.S_FB (G.S_BF b.1) = b.1; rw [hb, smul_smul, inv_mul_cancel₀ hE, one_smul])
  right_inv f := Subtype.ext (by have hf : G.S_BF (G.S_FB f.1) = E • f.1 := sub_eq_zero.mp f.2; change G.S_BF (E⁻¹ • G.S_FB f.1) = f.1; rw [map_smul, hf, smul_smul, inv_mul_cancel₀ hE, one_smul])
private lemma ker_H_B_eq : LinearMap.ker G.H_B = LinearMap.ker G.S_BF := by
  ext b; simp only [LinearMap.mem_ker, H_B, LinearMap.comp_apply]
  exact ⟨fun h => inner_self_eq_zero.mp (by rw [G.isAdjoint b (G.S_BF b), h, inner_zero_left]), fun h => by rw [h, map_zero]⟩
private lemma ker_H_F_eq : LinearMap.ker G.H_F = LinearMap.ker G.S_FB := by
  ext f; simp only [LinearMap.mem_ker, H_F, LinearMap.comp_apply]
  exact ⟨fun h => inner_self_eq_zero.mp (by rw [← G.isAdjoint (G.S_FB f) f, h, inner_zero_right]), fun h => by rw [h, map_zero]⟩
/-- **Equal Boson–Fermion Degeneracy & Witten Index:** Every nonzero level has equal bosonic and
fermionic multiplicity, and `Tr((-1)^F) = dim V_B - dim V_F = dim V_B(0) - dim V_F(0)`. -/
theorem susy_boson_fermion_degeneracy [FiniteDimensional ℂ V_B] [FiniteDimensional ℂ V_F] :
    (∀ E : ℂ, E ≠ 0 → Module.finrank ℂ (G.bosonEigenspace E) = Module.finrank ℂ (G.fermionEigenspace E)) ∧
    ((Module.finrank ℂ V_B : ℤ) - (Module.finrank ℂ V_F : ℤ) =
      (Module.finrank ℂ (G.bosonEigenspace 0) : ℤ) - (Module.finrank ℂ (G.fermionEigenspace 0) : ℤ)) := by
  refine ⟨fun E hE => (G.susyEigenspaceEquiv hE).finrank_eq, ?_⟩
  have hB0 : G.bosonEigenspace 0 = LinearMap.ker G.S_BF := by simp [bosonEigenspace, ker_H_B_eq]
  have hF0 : G.fermionEigenspace 0 = LinearMap.ker G.S_FB := by simp [fermionEigenspace, ker_H_F_eq]
  have hle1 : Module.finrank ℂ (LinearMap.range G.S_FB) ≤ Module.finrank ℂ (LinearMap.range G.S_BF) :=
    LinearMap.finrank_le_finrank_of_injective (f := (G.S_BF.codRestrict _ (LinearMap.mem_range_self G.S_BF)).comp (Submodule.subtype _))
      ((injective_iff_map_eq_zero _).mpr fun ⟨_, f, rfl⟩ h0 => Subtype.ext (by have hk : f ∈ LinearMap.ker G.H_F := congr_arg Subtype.val h0; rw [G.ker_H_F_eq] at hk; exact hk))
  have hle2 : Module.finrank ℂ (LinearMap.range G.S_BF) ≤ Module.finrank ℂ (LinearMap.range G.S_FB) :=
    LinearMap.finrank_le_finrank_of_injective (f := (G.S_FB.codRestrict _ (LinearMap.mem_range_self G.S_FB)).comp (Submodule.subtype _))
      ((injective_iff_map_eq_zero _).mpr fun ⟨_, b, rfl⟩ h0 => Subtype.ext (by have hk : b ∈ LinearMap.ker G.H_B := congr_arg Subtype.val h0; rw [G.ker_H_B_eq] at hk; exact hk))
  have hB := LinearMap.finrank_range_add_finrank_ker G.S_BF; have hF := LinearMap.finrank_range_add_finrank_ker G.S_FB
  rw [hB0, hF0]; omega
end GradedSUSYSpace

/-! ### Section 4: `𝒩`-Extended Central Charges and Exact `𝒩 = 2` BPS Mass Bound -/

/-- Two-dimensional antisymmetric spinor metric `ε_{αβ}` (`ε_{01} = 1, ε_{10} = -1`). -/
def eps2 : Fin 2 → Fin 2 → ℂ | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
lemma eps2_antisymm (α β : Fin 2) : eps2 β α = -eps2 α β := by fin_cases α <;> fin_cases β <;> simp [eps2]
/-- In `𝒩`-extended 4D SUSY, `{Q_α^A, Q_β^B} = ε_{αβ} Z^{AB}` forces `Z^{AB} = -Z^{BA}`. -/
theorem centralCharge_antisymm {N : ℕ} {R : Type*} [Ring R] [Module ℂ R] (Q : Fin N → Fin 2 → R) (Z : Fin N → Fin N → R)
    (h : ∀ A B α β, Q A α * Q B β + Q B β * Q A α = eps2 α β • Z A B) (A B : Fin N) : Z A B = -Z B A := by
  have h1 := h A B 0 1; have h2 := h B A 1 0; simp only [eps2, one_smul, neg_smul] at h1 h2; rw [add_comm] at h2; rw [← h1, h2]
/-- Immediate corollary for `𝒩 = 1`: no central charge can exist (`Z^{00} = 0`). -/
theorem n1_centralCharge_zero {R : Type*} [Ring R] [Module ℂ R] (Q : Fin 1 → Fin 2 → R) (Z : Fin 1 → Fin 1 → R)
    (h : ∀ A B α β, Q A α * Q B β + Q B β * Q A α = eps2 α β • Z A B) : Z 0 0 = 0 := by
  have h2 : (2 : ℂ) • Z 0 0 = 0 := by rw [two_smul]; nth_rw 1 [centralCharge_antisymm Q Z h 0 0]; exact neg_add_cancel (Z 0 0)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
/-- Space of antisymmetric `N × N` complex central charge matrices `Zᵀ = -Z`. -/
def CentralChargeSpace (N : ℕ) : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := { Z | Zᵀ = -Z }
  add_mem' {X Y} hX hY := by change (X + Y)ᵀ = -(X + Y); rw [Matrix.transpose_add, hX, hY, neg_add]
  zero_mem' := by change (0 : Matrix (Fin N) (Fin N) ℂ)ᵀ = -0; simp
  smul_mem' c {X} hX := by change (c • X)ᵀ = -(c • X); rw [Matrix.transpose_smul, hX, smul_neg]
/-- Exact central charge count: `dim_ℂ CentralChargeSpace N = N (N - 1) / 2` (`0` for `N = 1`, `1` for `N = 2`). -/
theorem finrank_centralChargeSpace (N : ℕ) : Module.finrank ℂ (CentralChargeSpace N) = N * (N - 1) / 2 := by
  let Upper := { p : Fin N × Fin N // p.1 < p.2 }
  let e : CentralChargeSpace N ≃ₗ[ℂ] (Upper → ℂ) :=
    { toFun := fun Z p => Z.1 p.1.1 p.1.2
      invFun := fun f => ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if h' : j < i then -f ⟨(j, i), h'⟩ else 0, by
        ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]; by_cases h1 : i < j
        · simp [h1, not_lt_of_gt h1]
        · by_cases h2 : j < i <;> simp [h1, h2]⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun Z => Subtype.ext (by
        ext i j; have hZ : Z.1 j i = -Z.1 i j := congr_fun (congr_fun Z.2 i) j; simp only [Matrix.of_apply]; by_cases h1 : i < j
        · simp [h1]
        · by_cases h2 : j < i
          · simp [h1, h2, hZ]
          · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1); subst hij
            simp [(mul_eq_zero.mp (show (2 : ℂ) * Z.1 i i = 0 by linear_combination hZ)).resolve_left two_ne_zero])
      right_inv := fun f => by ext ⟨⟨i, j⟩, h⟩; simp [h] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hpart : Fintype.card Upper + Fintype.card Upper + N = N * N := by
    let Lower := { p : Fin N × Fin N // p.2 < p.1 }; let Diag := { p : Fin N × Fin N // p.1 = p.2 }
    have hswap : Fintype.card Upper = Fintype.card Lower := Fintype.card_congr ⟨fun ⟨p, h⟩ => ⟨(p.2, p.1), h⟩, fun ⟨p, h⟩ => ⟨(p.2, p.1), h⟩, fun _ => rfl, fun _ => rfl⟩
    have hdiag : Fintype.card Diag = N := (Fintype.card_congr ⟨fun ⟨p, _⟩ => p.1, fun i => ⟨(i, i), rfl⟩, fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h), fun _ => rfl⟩).trans (Fintype.card_fin N)
    have hsum : Fintype.card Upper + Fintype.card Lower + Fintype.card Diag = Fintype.card (Fin N × Fin N) := by
      rw [← Fintype.card_sum, ← Fintype.card_sum]
      refine Fintype.card_congr ⟨fun x => match x with | .inl (.inl u) => u.1 | .inl (.inr l) => l.1 | .inr d => d.1,
        fun p => if h1 : p.1 < p.2 then .inl (.inl ⟨p, h1⟩) else if h2 : p.2 < p.1 then .inl (.inr ⟨p, h2⟩) else .inr ⟨p, le_antisymm (not_lt.mp h2) (not_lt.mp h1)⟩, ?_, ?_⟩
      · rintro ((⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) | ⟨⟨i, j⟩, h⟩)
        · simp [h]
        · simp [h, not_lt_of_gt h]
        · have hij : i = j := h; simp [show ¬ i < j from by rw [hij]; exact lt_irrefl _, show ¬ j < i from by rw [hij]; exact lt_irrefl _]
      · intro ⟨i, j⟩; by_cases h1 : i < j <;> [simp [h1]; by_cases h2 : j < i <;> simp [h1, h2]]
    rw [Fintype.card_prod, Fintype.card_fin, ← hswap, hdiag] at hsum; exact hsum
  have h2 : 2 * Fintype.card Upper = N * (N - 1) := by cases N with | zero => omega | succ n => simp [Nat.mul_succ, Nat.succ_mul] at hpart ⊢; omega
  omega

/-- Rest-frame `P = (M, 0, 0, 0)` representation of `𝒩 = 2` SUSY with central charge `Z ∈ ℂ`. -/
structure N2RestFrameRep (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  M : ℝ
  Z : ℂ
  Q : Fin 2 → Fin 2 → Module.End ℂ V
  Qadj : Fin 2 → Fin 2 → Module.End ℂ V
  isAdjoint : ∀ (A α : Fin 2) (u v : V), inner ℂ u (Q A α v) = inner ℂ (Qadj A α u) v
  anticomm_QQadj : ∀ (A B α β : Fin 2), Q A α * Qadj B β + Qadj B β * Q A α = if A = B ∧ α = β then (2 * (M : ℂ)) • 1 else 0
  anticomm_QQ : ∀ (A B α β : Fin 2), Q A α * Q B β + Q B β * Q A α = (2 * eps2 α β * eps2 A B * Z) • 1

namespace N2RestFrameRep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : N2RestFrameRep V)
def bpsPhase (Z : ℂ) : ℂ := if Z = 0 then 1 else -(Z / (‖Z‖ : ℂ))
def bpsOp (α : Fin 2) : Module.End ℂ V := ρ.Q 0 α + bpsPhase ρ.Z • ∑ β : Fin 2, eps2 α β • ρ.Qadj 1 β
def bpsOpAdj (α : Fin 2) : Module.End ℂ V := ρ.Qadj 0 α + starRingEnd ℂ (bpsPhase ρ.Z) • ∑ β : Fin 2, eps2 α β • ρ.Q 1 β
private lemma bpsPhase_props (Z : ℂ) :
    bpsPhase Z * starRingEnd ℂ (bpsPhase Z) = 1 ∧ starRingEnd ℂ (bpsPhase Z) * Z = -(‖Z‖ : ℂ) ∧ bpsPhase Z * starRingEnd ℂ Z = -(‖Z‖ : ℂ) := by
  by_cases hZ : Z = 0
  · simp [bpsPhase, hZ]
  · have hn : (‖Z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZ)
    have hmul : starRingEnd ℂ Z * Z = ((‖Z‖ : ℂ) ^ 2) := by rw [Complex.conj_mul', ← Complex.ofReal_pow]
    have hmul' : Z * starRingEnd ℂ Z = ((‖Z‖ : ℂ) ^ 2) := by rw [mul_comm, hmul]
    simp only [bpsPhase, hZ, ↓reduceIte, map_neg, map_div₀, Complex.conj_ofReal]
    exact ⟨by field_simp [hn]; exact hmul', by field_simp [hn]; exact congr_arg Neg.neg hmul, by field_simp [hn]; exact congr_arg Neg.neg hmul'⟩
private lemma bpsOp_isAdjoint (α : Fin 2) (u v : V) : inner ℂ u (ρ.bpsOp α v) = inner ℂ (ρ.bpsOpAdj α u) v := by
  have heps (β : Fin 2) : starRingEnd ℂ (eps2 α β) = eps2 α β := by fin_cases α <;> fin_cases β <;> simp [eps2]
  simp only [bpsOp, bpsOpAdj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_add_right,
    inner_add_left, inner_smul_right, inner_smul_left, inner_sum, sum_inner, ρ.isAdjoint, adj_symm (ρ.isAdjoint _ _), heps, starRingEnd_self_apply]
private lemma anticomm_QadjQadj (A B α β : Fin 2) :
    ρ.Qadj A α * ρ.Qadj B β + ρ.Qadj B β * ρ.Qadj A α = (2 * eps2 α β * eps2 A B * starRingEnd ℂ ρ.Z) • 1 := by
  ext v; apply ext_inner_left ℂ; intro u
  have heps1 : starRingEnd ℂ (eps2 α β) = eps2 α β := by fin_cases α <;> fin_cases β <;> simp [eps2]
  have heps2 : starRingEnd ℂ (eps2 A B) = eps2 A B := by fin_cases A <;> fin_cases B <;> simp [eps2]
  calc inner ℂ u ((ρ.Qadj A α * ρ.Qadj B β + ρ.Qadj B β * ρ.Qadj A α) v)
      = inner ℂ ((ρ.Q B β * ρ.Q A α + ρ.Q A α * ρ.Q B β) u) v := by simp [LinearMap.add_apply, Module.End.mul_apply, inner_add_right, inner_add_left, adj_symm (ρ.isAdjoint _ _)]
    _ = inner ℂ ((2 * eps2 α β * eps2 A B * ρ.Z) • u) v := by rw [add_comm, ρ.anticomm_QQ A B α β]; rfl
    _ = inner ℂ u (((2 * eps2 α β * eps2 A B * starRingEnd ℂ ρ.Z) • (1 : Module.End ℂ V)) v) := by simp [inner_smul_left, inner_smul_right, heps1, heps2, map_ofNat]
/-- Exact Bogomol'nyi anticommutator `{A_α, A_α†} = 4 (M - ‖Z‖) · 1`. -/
theorem bpsOp_anticomm (α : Fin 2) : ρ.bpsOp α * ρ.bpsOpAdj α + ρ.bpsOpAdj α * ρ.bpsOp α = (4 * ((ρ.M - ‖ρ.Z‖ : ℝ) : ℂ)) • 1 := by
  set u := bpsPhase ρ.Z; obtain ⟨hu1, huZ, huZb⟩ := bpsPhase_props ρ.Z
  have h00 := ρ.anticomm_QQadj 0 0 0 0; have h01 := ρ.anticomm_QQadj 0 0 1 1; have h10 := ρ.anticomm_QQadj 1 1 0 0; have h11 := ρ.anticomm_QQadj 1 1 1 1
  have hQQ01 := ρ.anticomm_QQ 0 1 0 1; have hQQ10 := ρ.anticomm_QQ 0 1 1 0; have hQb01 := ρ.anticomm_QadjQadj 1 0 1 0; have hQb10 := ρ.anticomm_QadjQadj 1 0 0 1
  simp only [↓reduceIte, and_self, eps2, mul_one, mul_neg, neg_mul, neg_neg] at h00 h01 h10 h11 hQQ01 hQQ10 hQb01 hQb10
  match α with
  | 0 =>
    rw [show ρ.bpsOp 0 = ρ.Q 0 0 + u • ρ.Qadj 1 1 by simp [bpsOp, u, Fin.sum_univ_two, eps2], show ρ.bpsOpAdj 0 = ρ.Qadj 0 0 + starRingEnd ℂ u • ρ.Q 1 1 by simp [bpsOpAdj, u, Fin.sum_univ_two, eps2]]
    calc _ = (ρ.Q 0 0 * ρ.Qadj 0 0 + ρ.Qadj 0 0 * ρ.Q 0 0) + starRingEnd ℂ u • (ρ.Q 0 0 * ρ.Q 1 1 + ρ.Q 1 1 * ρ.Q 0 0) + u • (ρ.Qadj 1 1 * ρ.Qadj 0 0 + ρ.Qadj 0 0 * ρ.Qadj 1 1) + (u * starRingEnd ℂ u) • (ρ.Q 1 1 * ρ.Qadj 1 1 + ρ.Qadj 1 1 * ρ.Q 1 1) := by simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_add, mul_comm (starRingEnd ℂ u) u]; abel
      _ = _ := by rw [h00, hQQ01, hQb01, h11, hu1, one_smul, smul_smul, smul_smul, ← add_smul, ← add_smul, ← add_smul]; congr 1; push_cast; linear_combination 2 * huZ + 2 * huZb
  | 1 =>
    rw [show ρ.bpsOp 1 = ρ.Q 0 1 - u • ρ.Qadj 1 0 by simp [bpsOp, u, Fin.sum_univ_two, eps2, sub_eq_add_neg], show ρ.bpsOpAdj 1 = ρ.Qadj 0 1 - starRingEnd ℂ u • ρ.Q 1 0 by simp [bpsOpAdj, u, Fin.sum_univ_two, eps2, sub_eq_add_neg]]
    calc _ = (ρ.Q 0 1 * ρ.Qadj 0 1 + ρ.Qadj 0 1 * ρ.Q 0 1) - starRingEnd ℂ u • (ρ.Q 0 1 * ρ.Q 1 0 + ρ.Q 1 0 * ρ.Q 0 1) - u • (ρ.Qadj 1 0 * ρ.Qadj 0 1 + ρ.Qadj 0 1 * ρ.Qadj 1 0) + (u * starRingEnd ℂ u) • (ρ.Q 1 0 * ρ.Qadj 1 0 + ρ.Qadj 1 0 * ρ.Q 1 0) := by simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_add, smul_sub, mul_comm (starRingEnd ℂ u) u]; abel
      _ = _ := by rw [h01, hQQ10, hQb10, h10, hu1, one_smul, smul_smul, smul_smul, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul, ← add_smul]; congr 1; push_cast; linear_combination 2 * huZ + 2 * huZb
/-- **Exact `𝒩 = 2` BPS Mass Bound & 1/2-BPS Shortening:** Every nonzero state satisfies `‖Z‖ ≤ M`,
with saturation `M = ‖Z‖` iff the Bogomol'nyi supercharges `A_α, A_α†` annihilate `ψ`. -/
theorem susy_n2_bps_mass_bound {ψ : V} (hψ : ψ ≠ 0) :
    ‖ρ.Z‖ ≤ ρ.M ∧ (ρ.M = ‖ρ.Z‖ ↔ ρ.bpsOp 0 ψ = 0 ∧ ρ.bpsOpAdj 0 ψ = 0 ∧ ρ.bpsOp 1 ψ = 0 ∧ ρ.bpsOpAdj 1 ψ = 0) := by
  have hid (α : Fin 2) : 4 * (ρ.M - ‖ρ.Z‖) * ‖ψ‖ ^ 2 = ‖ρ.bpsOp α ψ‖ ^ 2 + ‖ρ.bpsOpAdj α ψ‖ ^ 2 := by
    have h := congr_arg (fun T : Module.End ℂ V => (inner ℂ ψ (T ψ)).re) (ρ.bpsOp_anticomm α)
    rw [inner_mul_adj_self (ρ.bpsOp_isAdjoint α) ψ, Complex.ofReal_re] at h
    have hrhs : (inner ℂ ψ (((4 * ((ρ.M - ‖ρ.Z‖ : ℝ) : ℂ)) • (1 : Module.End ℂ V)) ψ)).re = 4 * (ρ.M - ‖ρ.Z‖) * ‖ψ‖ ^ 2 := by
      simp only [LinearMap.smul_apply, Module.End.one_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]; norm_cast
    linarith
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ); have h0 := hid 0; have h1 := hid 1
  have ha0 := sq_nonneg ‖ρ.bpsOp 0 ψ‖; have hb0 := sq_nonneg ‖ρ.bpsOpAdj 0 ψ‖; have ha1 := sq_nonneg ‖ρ.bpsOp 1 ψ‖; have hb1 := sq_nonneg ‖ρ.bpsOpAdj 1 ψ‖
  refine ⟨by nlinarith, ⟨fun heq => by
    rw [heq, sub_self, mul_zero, zero_mul] at h0 h1
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩,
    fun ⟨hA, hB, _, _⟩ => by simp only [hA, hB, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0; nlinarith⟩⟩
end N2RestFrameRep

/-! ### Section 5: Non-Vacuity Witnesses and Master Summary Theorem -/

private def osc0 : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0
private def osc1 : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 3 then -1 else 0
private def matToEnd4 (A : Matrix (Fin 4) (Fin 4) ℂ) : Module.End ℂ (EuclideanSpace ℂ (Fin 4)) :=
  ⟨⟨fun v => WithLp.toLp 2 (A *ᵥ v.ofLp), fun _ _ => by ext i; simp [Matrix.mulVec_add]⟩, fun _ _ => by ext i; simp [Matrix.mulVec_smul]⟩
private lemma matToEnd4_adj (A : Matrix (Fin 4) (Fin 4) ℂ) (u v : EuclideanSpace ℂ (Fin 4)) :
    inner ℂ u (matToEnd4 A v) = inner ℂ (matToEnd4 Aᴴ u) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, matToEnd4, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
    conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, Pi.star_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private lemma matToEnd4_anticomm {A B C : Matrix (Fin 4) (Fin 4) ℂ} (h : A * B + B * A = C) :
    matToEnd4 A * matToEnd4 B + matToEnd4 B * matToEnd4 A = matToEnd4 C := by ext v i; simp [matToEnd4, ← h, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Non-vacuity witnesses: a 4-state `M = 1/2` 1/2-BPS multiplet realizing both `SUSYRep` and
`N2RestFrameRep` (`M = ‖Z‖ = 1/2`), and a `2 + 1` graded space with Witten index `1`. -/
theorem susy_nonvacuity_witnesses :
    Nonempty (SUSYRep (EuclideanSpace ℂ (Fin 4))) ∧ (∃ ρ : N2RestFrameRep (EuclideanSpace ℂ (Fin 4)), ρ.M = 1 / 2 ∧ ‖ρ.Z‖ = 1 / 2) ∧
    (∃ G : GradedSUSYSpace (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 1)), (Module.finrank ℂ (G.bosonEigenspace 0) : ℤ) - (Module.finrank ℂ (G.fermionEigenspace 0) : ℤ) = 1) := by
  have hone : (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 4))) = matToEnd4 1 := by ext v i; simp [matToEnd4]
  have hzero : (0 : Module.End ℂ (EuclideanSpace ℂ (Fin 4))) = matToEnd4 0 := by ext v i; simp [matToEnd4]
  have hsmul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) : c • matToEnd4 A = matToEnd4 (c • A) := by ext v i; simp [matToEnd4, Matrix.smul_mulVec]
  have h00 : osc0 * osc0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [osc0, Matrix.mul_apply]
  have h11 : osc1 * osc1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [osc1, Matrix.mul_apply]
  have h01 : osc0 * osc1 + osc1 * osc0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [osc0, osc1, Matrix.mul_apply]
  have ha0 : osc0 * osc0ᴴ + osc0ᴴ * osc0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [osc0, Matrix.mul_apply, conjTranspose_apply]
  have ha1 : osc1 * osc1ᴴ + osc1ᴴ * osc1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [osc1, Matrix.mul_apply, conjTranspose_apply]
  have ha01 : osc0 * osc1ᴴ + osc1ᴴ * osc0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [osc0, osc1, Matrix.mul_apply, conjTranspose_apply]
  have h00H : osc0ᴴ * osc0ᴴ = 0 := by simpa [Matrix.conjTranspose_mul] using congr_arg Matrix.conjTranspose h00
  have h11H : osc1ᴴ * osc1ᴴ = 0 := by simpa [Matrix.conjTranspose_mul] using congr_arg Matrix.conjTranspose h11
  have h01H : osc0ᴴ * osc1ᴴ + osc1ᴴ * osc0ᴴ = 0 := by simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm] using congr_arg Matrix.conjTranspose h01
  have ha10 : osc1 * osc0ᴴ + osc0ᴴ * osc1 = 0 := by simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm] using congr_arg Matrix.conjTranspose ha01
  let qMat : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) ℂ | 0, 0 => osc0 | 0, 1 => osc1 | 1, 0 => -osc1ᴴ | 1, 1 => osc0ᴴ
  let hsusy : SUSYRep (EuclideanSpace ℂ (Fin 4)) :=
    { H := (1 / 2 : ℂ) • 1, P := fun _ => 0, Q := fun α => matToEnd4 (qMat 0 α), Qadj := fun α => matToEnd4 (qMat 0 α)ᴴ, isAdjoint := fun α => matToEnd4_adj (qMat 0 α)
      anticomm := fun α β => by
        rw [show (2 : ℂ) • ((if α = β then (1 / 2 : ℂ) • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 4))) else 0) + ∑ i : Fin 3, pauliSigma i.succ α β • (0 : Module.End ℂ (EuclideanSpace ℂ (Fin 4)))) = matToEnd4 (if α = β then 1 else 0) by simp only [smul_zero, Finset.sum_const_zero, add_zero]; split_ifs <;> [simp [smul_smul, hone]; (rw [smul_zero, hzero])]]
        refine matToEnd4_anticomm ?_; fin_cases α <;> fin_cases β <;> simp [qMat, ha0, ha1, ha01, ha10] }
  let hn2 : N2RestFrameRep (EuclideanSpace ℂ (Fin 4)) :=
    { M := 1 / 2, Z := (1 / 2 : ℂ), Q := fun A α => matToEnd4 (qMat A α), Qadj := fun A α => matToEnd4 (qMat A α)ᴴ, isAdjoint := fun A α => matToEnd4_adj (qMat A α)
      anticomm_QQadj := fun A B α β => by
        rw [show (if A = B ∧ α = β then (2 * ((1 / 2 : ℝ) : ℂ)) • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin 4))) else 0) = matToEnd4 (if A = B ∧ α = β then 1 else 0) by split_ifs <;> simp [hone, hzero]]
        refine matToEnd4_anticomm ?_; fin_cases A <;> fin_cases B <;> fin_cases α <;> fin_cases β <;>
          (simp [qMat, ← neg_add, h00, h11, h01, ha0, ha1, ha01, h00H, h11H, h01H, ha10]; try (rw [add_comm]; simp [h01, ha0, ha1]))
      anticomm_QQ := fun A B α β => by
        rw [hone, hsmul]; refine matToEnd4_anticomm ?_; fin_cases A <;> fin_cases B <;> fin_cases α <;> fin_cases β <;>
          (simp [qMat, eps2, ← neg_add, h00, h11, h01, ha0, ha1, ha01, h00H, h11H, h01H, ha10]; try (rw [add_comm]; simp [h01, ha0, ha10])) }
  let G : GradedSUSYSpace (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 1)) :=
    { S_BF := ⟨⟨fun b => WithLp.toLp 2 ![b.ofLp 1], fun _ _ => by ext i; fin_cases i; simp⟩, fun _ _ => by ext i; fin_cases i; simp⟩
      S_FB := ⟨⟨fun f => WithLp.toLp 2 ![0, f.ofLp 0], fun _ _ => by ext i; fin_cases i <;> simp⟩, fun _ _ => by ext i; fin_cases i <;> simp⟩
      isAdjoint := fun b f => by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] }
  refine ⟨⟨hsusy⟩, ⟨hn2, rfl, by norm_num [hn2]⟩, ⟨G, ?_⟩⟩
  have hW := G.susy_boson_fermion_degeneracy.2; simp at hW; omega

/-- Master summary bundling the algebraic core of Haag–Łopuszański–Sohnius and 4D supersymmetry. -/
theorem haag_lopuszanski_sohnius_master :
    (Module.finrank ℂ SuperEven = 10 ∧ Module.finrank ℂ SuperOdd = 4 ∧ Module.finrank ℂ SuperPoincare = 14) ∧
    (∀ B₁ B₂ B₃ : SuperEven, bracketBB B₁ (bracketBB B₂ B₃) + bracketBB B₂ (bracketBB B₃ B₁) + bracketBB B₃ (bracketBB B₁ B₂) = 0) ∧
    (∀ (B₁ B₂ : SuperEven) (F : SuperOdd), bracketBF B₁ (bracketBF B₂ F) + bracketBF B₂ (bracketFB F B₁) + bracketFB F (bracketBB B₁ B₂) = 0) ∧
    (∀ (B : SuperEven) (F₁ F₂ : SuperOdd), bracketBB B (anticommFF F₁ F₂) = anticommFF (bracketBF B F₁) F₂ + anticommFF F₁ (bracketBF B F₂)) ∧
    (∀ F₁ F₂ F₃ : SuperOdd, bracketFB F₁ (anticommFF F₂ F₃) + bracketFB F₂ (anticommFF F₃ F₁) + bracketFB F₃ (anticommFF F₁ F₂) = 0) ∧
    (∀ N : ℕ, Module.finrank ℂ (CentralChargeSpace N) = N * (N - 1) / 2) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : SUSYRep V) (ψ : V),
      0 ≤ (inner ℂ ψ (ρ.H ψ)).re ∧ (inner ℂ ψ (ρ.H ψ) = 0 ↔ ρ.Q 0 ψ = 0 ∧ ρ.Qadj 0 ψ = 0 ∧ ρ.Q 1 ψ = 0 ∧ ρ.Qadj 1 ψ = 0)) ∧
    (∀ {V_B V_F : Type} [NormedAddCommGroup V_B] [InnerProductSpace ℂ V_B] [NormedAddCommGroup V_F] [InnerProductSpace ℂ V_F]
      [FiniteDimensional ℂ V_B] [FiniteDimensional ℂ V_F] (G : GradedSUSYSpace V_B V_F),
      (∀ E : ℂ, E ≠ 0 → Module.finrank ℂ (G.bosonEigenspace E) = Module.finrank ℂ (G.fermionEigenspace E)) ∧
      ((Module.finrank ℂ V_B : ℤ) - (Module.finrank ℂ V_F : ℤ) = (Module.finrank ℂ (G.bosonEigenspace 0) : ℤ) - (Module.finrank ℂ (G.fermionEigenspace 0) : ℤ))) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : N2RestFrameRep V) {ψ : V}, ψ ≠ 0 →
      ‖ρ.Z‖ ≤ ρ.M ∧ (ρ.M = ‖ρ.Z‖ ↔ ρ.bpsOp 0 ψ = 0 ∧ ρ.bpsOpAdj 0 ψ = 0 ∧ ρ.bpsOp 1 ψ = 0 ∧ ρ.bpsOpAdj 1 ψ = 0)) :=
  ⟨finrank_superPoincare, superJacobi_BBB, superJacobi_BBF, superJacobi_BFF, superJacobi_FFF, finrank_centralChargeSpace,
   fun ρ ψ => ⟨susy_energy_nonneg ρ ψ, susy_vacuum_iff_annihilated ρ ψ⟩, fun G => G.susy_boson_fermion_degeneracy,
   fun ρ _ hψ => ρ.susy_n2_bps_mass_bound hψ⟩

end
end EverythingIsALie.Spacetime.Symmetries