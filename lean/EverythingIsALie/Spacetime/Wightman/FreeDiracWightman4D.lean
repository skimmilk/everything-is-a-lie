/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeScalarMicrocausality4D
import EverythingIsALie.Spacetime.Symmetries.DiscreteLorentzAndDiracCPT
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# 4D Free Massive Dirac Field on Fermionic CAR Fock Space

Constructs the concrete 4D free massive Dirac field on fermionic CAR Fock space and verifies its
exact Lorentz-covariant spinor structure, Dirac PDE, and Spin-Statistics microcausality:

1. **4D Dirac Spinor Projectors & Explicit Spinors:** Defines `diracSlash`, `diracPosProj`
   (`p\slash + m`), and `diracNegProj` (`p\slash - m`), proves exact `SL(2, ℂ)` covariance,
   factorizes `(p\slash ± m) γ⁰` via `massiveBoost` to establish Hermiticity, `Matrix.PosSemidef`,
   exact trace `4 ω_m(p)`, and explicit spinor completeness `∑_s u_s \bar{u}_s = p\slash + m`,
   `∑_s v_s \bar{v}_s = p\slash - m`.
2. **Fermionic CAR Fock Space & Free Massive Dirac Field:** Instantiates `FermionicFockDom m`
   on `Bool × Fin 2 × ℝ³`, proves exact CAR `{b, b†} = ⟪·, ·⟫`, `{d, d†} = ⟪·, ·⟫`, `{b, d†} = 0`,
   constructs `diracField` and `diracBarField`, verifies the exact Dirac Wightman 2-point function,
   exact Dirac PDE `(i γ^μ ∂_μ - m) S_+ = 0`, exact spacelike anticommutator vanishing
   `{ψ_α(f), \bar{ψ}_β(g)} = 0`, and the Spin-Statistics `(0, 0)` commutator vs anticommutator
   contrast formula.
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Matrix MeasureTheory Filter
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology ComplexOrder
noncomputable section

/-! ### Section 1: 4D Dirac Spinor Projectors, `SL(2, ℂ)` Covariance, Positivity, & Spinors -/

/-- Feynman slash `p\slash = ∑_μ p_μ γ^μ` and positive/negative-energy mass-shell projectors. -/
def diracSlash (p : Momentum) : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ : Fin 4, (p μ : ℂ) • diracGamma μ
def diracPosProj {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diracSlash (onShellFourMom hm p) + (m : ℂ) • 1
def diracNegProj {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diracSlash (onShellFourMom hm p) - (m : ℂ) • 1

lemma diracSlash_sq (p : Momentum) : diracSlash p * diracSlash p = (minkNormSq p : ℂ) • 1 := by
  have hdouble : 2 • (diracSlash p * diracSlash p) = (2 * minkNormSq p : ℂ) • 1 := by
    have h1 : diracSlash p * diracSlash p =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ((p μ : ℂ) * (p ν : ℂ)) • (diracGamma μ * diracGamma ν) := by
      unfold diracSlash
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [mul_comm]
    have h2 : diracSlash p * diracSlash p =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ((p μ : ℂ) * (p ν : ℂ)) • (diracGamma ν * diracGamma μ) := by
      rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [mul_comm]
    have hsum : diracSlash p * diracSlash p + diracSlash p * diracSlash p =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ((p μ : ℂ) * (p ν : ℂ)) • (diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ) := by
      calc diracSlash p * diracSlash p + diracSlash p * diracSlash p
          = (∑ μ : Fin 4, ∑ ν : Fin 4, ((p μ : ℂ) * (p ν : ℂ)) • (diracGamma μ * diracGamma ν)) +
            (∑ μ : Fin 4, ∑ ν : Fin 4, ((p μ : ℂ) * (p ν : ℂ)) • (diracGamma ν * diracGamma μ)) := by rw [← h1, ← h2]
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ((p μ : ℂ) * (p ν : ℂ)) • (diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun μ _ => by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ν _ => (smul_add _ _ _).symm
    rw [two_smul, hsum]; simp_rw [dirac_clifford_relation, smul_smul, ← Finset.sum_smul]
    congr 1; simp [Fin.sum_univ_four, eta, etaDiag, minkNormSq_eq]; ring
  ext i j; have hij := congr_fun (congr_fun hdouble i) j
  simp only [two_smul, Matrix.smul_apply, smul_eq_mul] at hij
  simp only [Matrix.smul_apply, smul_eq_mul]
  linear_combination (2 : ℂ)⁻¹ * hij

theorem diracPosProj_mul_diracNegProj {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    diracPosProj hm p * diracNegProj hm p = 0 := by
  unfold diracPosProj diracNegProj
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, diracSlash_sq, onShellFourMom_minkNormSq]
  ext i j; simp [sq]; ring

theorem diracNegProj_mul_diracPosProj {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    diracNegProj hm p * diracPosProj hm p = 0 := by
  unfold diracPosProj diracNegProj
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, diracSlash_sq, onShellFourMom_minkNormSq]
  ext i j; simp [sq]; ring

/-- **Exact `SL(2, ℂ)` Covariance of `diracSlash` and `diracPosProj`:**
`S(A) (p\slash + m) S(A)⁻¹ = (Λ(A) p)\slash + m`. -/
theorem diracSlash_covariant (A : SL2C) (p : Momentum) :
    diracSpinorMat A * diracSlash p * (diracSpinorMat A)⁻¹ = diracSlash (sl2Act A p) := by
  unfold diracSlash
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, diracSpinorRep_covariant, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_smul]; congr 1
  have h := congr_fun (lorentzMat_mulVec_eq_sl2Act A p) ν
  simp only [Matrix.mulVec, dotProduct] at h; rw [← h]; push_cast
  exact Finset.sum_congr rfl fun μ _ => mul_comm _ _

theorem diracPosProj_covariant {m : ℝ} (hm : 0 < m) (A : SL2C) (p : Fin 3 → ℝ) :
    diracSpinorMat A * diracPosProj hm p * (diracSpinorMat A)⁻¹ = diracPosProj hm (boostSpatial hm A p) := by
  have hinv : diracSpinorMat A * (diracSpinorMat A)⁻¹ = 1 := by
    rw [diracSpinorMat_inv, ← diracSpinorMat_mul, mul_inv_cancel, diracSpinorMat_one]
  unfold diracPosProj
  rw [Matrix.mul_add, Matrix.add_mul, diracSlash_covariant, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hinv]
  congr 2; unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl

private lemma diracGamma0_eq_block4 : diracGamma 0 = block4 0 1 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag]
private lemma diracGamma0_sq : diracGamma 0 * diracGamma 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma0_eq_block4, block4, Matrix.mul_apply, Fin.sum_univ_four]
private lemma block4_conjTranspose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : (block4 A B C D)ᴴ = block4 Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, conjTranspose_apply]
private lemma block4_mul' (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
    block4 A B C D * block4 E F G H = block4 (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

lemma diracGamma0_spinorMat_conjTranspose (A : SL2C) :
    (diracSpinorMat A)⁻¹ * diracGamma 0 = diracGamma 0 * (diracSpinorMat A)ᴴ := by
  rw [diracSpinorMat_inv, diracSpinorMat, diracSpinorMat, diracGamma0_eq_block4, block4_conjTranspose, block4_mul', block4_mul']; simp

/-- Explicit boost-constructed Dirac spinor matrices `U(p), V(p)` and polarization spinors `u_s(p), v_s(p)`. -/
def diracUMat {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt m : ℝ) : ℂ) • (diracSpinorMat (massiveBoost hm (massShellChart hm p)) * block4 1 0 1 0)
def diracVMat {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt m : ℝ) : ℂ) • (diracSpinorMat (massiveBoost hm (massShellChart hm p)) * block4 1 0 (-1) 0)
def uSpinor {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (s : Fin 2) (α : Fin 4) : ℂ := diracUMat hm p α ⟨s.val, by omega⟩
def vSpinor {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (s : Fin 2) (α : Fin 4) : ℂ := diracVMat hm p α ⟨s.val, by omega⟩
def uSpinorBar {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (s : Fin 2) (β : Fin 4) : ℂ :=
  ∑ γ : Fin 4, star (uSpinor hm p s γ) * diracGamma 0 γ β
def vSpinorBar {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (s : Fin 2) (β : Fin 4) : ℂ :=
  ∑ γ : Fin 4, star (vSpinor hm p s γ) * diracGamma 0 γ β

private lemma diracSlash_massiveRep (m : ℝ) : diracSlash (massiveRep m) = (m : ℂ) • diracGamma 0 := by
  unfold diracSlash; rw [Fin.sum_univ_four]; simp [massiveRep]

/-- **Exact Positive Factorization:** `(p\slash + m) γ⁰ = U(p) U(p)ᴴ` and `(p\slash - m) γ⁰ = V(p) V(p)ᴴ`. -/
theorem diracPosProj_mul_gamma0_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    diracPosProj hm p * diracGamma 0 = diracUMat hm p * (diracUMat hm p)ᴴ := by
  let L := massiveBoost hm (massShellChart hm p)
  have hslash : diracSlash (onShellFourMom hm p) = diracSpinorMat L * ((m : ℂ) • diracGamma 0) * (diracSpinorMat L)⁻¹ := by
    rw [← diracSlash_massiveRep, diracSlash_covariant, sl2Act_massiveBoost]; rfl
  have hinv : diracSpinorMat L * (diracSpinorMat L)⁻¹ = 1 := by
    rw [diracSpinorMat_inv, ← diracSpinorMat_mul, mul_inv_cancel, diracSpinorMat_one]
  have hm1 : diracSpinorMat L * ((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (diracSpinorMat L)⁻¹ = (m : ℂ) • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hinv]
  have h1 : diracPosProj hm p = diracSpinorMat L * ((m : ℂ) • (diracGamma 0 + 1)) * (diracSpinorMat L)⁻¹ := by
    calc diracPosProj hm p
        = diracSpinorMat L * ((m : ℂ) • diracGamma 0) * (diracSpinorMat L)⁻¹ +
            diracSpinorMat L * ((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (diracSpinorMat L)⁻¹ := by
          unfold diracPosProj; rw [hslash, hm1]
      _ = diracSpinorMat L * ((m : ℂ) • (diracGamma 0 + 1)) * (diracSpinorMat L)⁻¹ := by
          rw [smul_add, Matrix.mul_add, Matrix.add_mul]
  have hrest : (diracGamma 0 + 1) * diracGamma 0 = block4 1 0 1 0 * (block4 1 0 1 0)ᴴ := by
    rw [Matrix.add_mul, diracGamma0_sq, Matrix.one_mul, diracGamma0_eq_block4, block4_conjTranspose, block4_mul']
    ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
  have hsq : ((Real.sqrt m : ℝ) : ℂ) * ((Real.sqrt m : ℝ) : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
  calc diracPosProj hm p * diracGamma 0
      = diracSpinorMat L * (((m : ℂ) • (diracGamma 0 + 1)) * ((diracSpinorMat L)⁻¹ * diracGamma 0)) := by
        rw [h1, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (m : ℂ) • (diracSpinorMat L * ((diracGamma 0 + 1) * diracGamma 0) * (diracSpinorMat L)ᴴ) := by
        rw [diracGamma0_spinorMat_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = diracUMat hm p * (diracUMat hm p)ᴴ := by
        rw [hrest, diracUMat, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, show star ((Real.sqrt m : ℝ) : ℂ) = ((Real.sqrt m : ℝ) : ℂ) from Complex.conj_ofReal _, hsq]
        simp only [Matrix.mul_assoc]; rfl

theorem diracNegProj_mul_gamma0_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    diracNegProj hm p * diracGamma 0 = diracVMat hm p * (diracVMat hm p)ᴴ := by
  let L := massiveBoost hm (massShellChart hm p)
  have hslash : diracSlash (onShellFourMom hm p) = diracSpinorMat L * ((m : ℂ) • diracGamma 0) * (diracSpinorMat L)⁻¹ := by
    rw [← diracSlash_massiveRep, diracSlash_covariant, sl2Act_massiveBoost]; rfl
  have hinv : diracSpinorMat L * (diracSpinorMat L)⁻¹ = 1 := by
    rw [diracSpinorMat_inv, ← diracSpinorMat_mul, mul_inv_cancel, diracSpinorMat_one]
  have hm1 : diracSpinorMat L * ((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (diracSpinorMat L)⁻¹ = (m : ℂ) • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hinv]
  have h1 : diracNegProj hm p = diracSpinorMat L * ((m : ℂ) • (diracGamma 0 - 1)) * (diracSpinorMat L)⁻¹ := by
    calc diracNegProj hm p
        = diracSpinorMat L * ((m : ℂ) • diracGamma 0) * (diracSpinorMat L)⁻¹ -
            diracSpinorMat L * ((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (diracSpinorMat L)⁻¹ := by
          unfold diracNegProj; rw [hslash, hm1]
      _ = diracSpinorMat L * ((m : ℂ) • (diracGamma 0 - 1)) * (diracSpinorMat L)⁻¹ := by
          rw [smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hrest : (diracGamma 0 - 1) * diracGamma 0 = block4 1 0 (-1) 0 * (block4 1 0 (-1) 0)ᴴ := by
    rw [Matrix.sub_mul, diracGamma0_sq, Matrix.one_mul, diracGamma0_eq_block4, block4_conjTranspose, block4_mul']
    ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
  have hsq : ((Real.sqrt m : ℝ) : ℂ) * ((Real.sqrt m : ℝ) : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
  calc diracNegProj hm p * diracGamma 0
      = diracSpinorMat L * (((m : ℂ) • (diracGamma 0 - 1)) * ((diracSpinorMat L)⁻¹ * diracGamma 0)) := by
        rw [h1, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (m : ℂ) • (diracSpinorMat L * ((diracGamma 0 - 1) * diracGamma 0) * (diracSpinorMat L)ᴴ) := by
        rw [diracGamma0_spinorMat_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = diracVMat hm p * (diracVMat hm p)ᴴ := by
        rw [hrest, diracVMat, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, show star ((Real.sqrt m : ℝ) : ℂ) = ((Real.sqrt m : ℝ) : ℂ) from Complex.conj_ofReal _, hsq]
        simp only [Matrix.mul_assoc]; rfl

/-- **Hermiticity, Positive Semidefiniteness, & Exact Trace `4 ω_m(p)` of `(p\slash + m) γ⁰`.** -/
theorem diracPosProj_mul_gamma0_isHermitian {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (diracPosProj hm p * diracGamma 0).IsHermitian := by
  rw [diracPosProj_mul_gamma0_eq]; exact Matrix.isHermitian_mul_conjTranspose_self _

theorem diracPosProj_mul_gamma0_posSemidef {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (diracPosProj hm p * diracGamma 0).PosSemidef := by
  rw [diracPosProj_mul_gamma0_eq]
  simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self (diracUMat hm p)ᴴ

theorem trace_diracPosProj_mul_gamma0 {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (diracPosProj hm p * diracGamma 0).trace = ((4 * omegaMass m p : ℝ) : ℂ) := by
  unfold diracPosProj diracSlash
  rw [Matrix.add_mul, Matrix.sum_mul, Matrix.trace_add, Matrix.trace_sum, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  have htr0 : (diracGamma 0).trace = 0 := by simp [Matrix.trace, Fin.sum_univ_four, diracGamma0_eq_block4, block4]
  have htr_prod : ∀ μ : Fin 4, (diracGamma μ * diracGamma 0).trace = if μ = 0 then 4 else 0 := fun μ => by
    fin_cases μ
    · simp [Matrix.trace, Fin.sum_univ_four, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag]; norm_num
    · simp [Matrix.trace, Fin.sum_univ_four, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag]
    · simp [Matrix.trace, Fin.sum_univ_four, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag]
    · simp [Matrix.trace, Fin.sum_univ_four, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag]
  simp only [Matrix.smul_mul, Matrix.trace_smul, htr_prod, htr0, add_zero, Fin.sum_univ_four,
    Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq, smul_eq_mul, mul_zero, onShellFourMom_zero]
  push_cast; ring

/-- **Exact Spinor Completeness:** `∑_s u_s(p) \bar{u}_s(p) = p\slash + m` and `∑_s v_s(p) \bar{v}_s(p) = p\slash - m`. -/
private lemma mul_conjTranspose_col2_zero {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h2 : ∀ α, M α 2 = 0) (h3 : ∀ α, M α 3 = 0) (α γ : Fin 4) :
    (M * Mᴴ) α γ = ∑ s : Fin 2, M α ⟨s.val, by omega⟩ * star (M γ ⟨s.val, by omega⟩) := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, conjTranspose_apply, h2, h3]

theorem uSpinor_completeness {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (α β : Fin 4) :
    ∑ s : Fin 2, uSpinor hm p s α * uSpinorBar hm p s β = diracPosProj hm p α β := by
  have h2 : ∀ i, diracUMat hm p i 2 = 0 := fun i => by fin_cases i <;> simp [diracUMat, diracSpinorMat, block4]
  have h3 : ∀ i, diracUMat hm p i 3 = 0 := fun i => by fin_cases i <;> simp [diracUMat, diracSpinorMat, block4]
  have hsum : ∑ s : Fin 2, uSpinor hm p s α * uSpinorBar hm p s β = ((diracUMat hm p * (diracUMat hm p)ᴴ) * diracGamma 0) α β := by
    rw [Matrix.mul_apply]; simp only [uSpinorBar, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_; rw [mul_conjTranspose_col2_zero h2 h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by simp only [uSpinor]; ring
  rw [hsum, ← diracPosProj_mul_gamma0_eq, Matrix.mul_assoc, diracGamma0_sq, Matrix.mul_one]

theorem vSpinor_completeness {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (α β : Fin 4) :
    ∑ s : Fin 2, vSpinor hm p s α * vSpinorBar hm p s β = diracNegProj hm p α β := by
  have h2 : ∀ i, diracVMat hm p i 2 = 0 := fun i => by fin_cases i <;> simp [diracVMat, diracSpinorMat, block4]
  have h3 : ∀ i, diracVMat hm p i 3 = 0 := fun i => by fin_cases i <;> simp [diracVMat, diracSpinorMat, block4]
  have hsum : ∑ s : Fin 2, vSpinor hm p s α * vSpinorBar hm p s β = ((diracVMat hm p * (diracVMat hm p)ᴴ) * diracGamma 0) α β := by
    rw [Matrix.mul_apply]; simp only [vSpinorBar, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_; rw [mul_conjTranspose_col2_zero h2 h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by simp only [vSpinor]; ring
  rw [hsum, ← diracNegProj_mul_gamma0_eq, Matrix.mul_assoc, diracGamma0_sq, Matrix.mul_one]

/-! ### Section 2: Fermionic CAR Fock Space, Free Massive Dirac Field, PDE, & Spin-Statistics -/

/-- Fermionic 1-particle index `(isAntiparticle, spin, p⃗)` with `σ`-finite measure `count × count × onShellMeasure m`. -/
abbrev DiracModeIdx := Bool × Fin 2 × (Fin 3 → ℝ)
def diracModeMeasure (m : ℝ) : Measure DiracModeIdx :=
  (Measure.count : Measure Bool).prod ((Measure.count : Measure (Fin 2)).prod (onShellMeasure m))
instance instSigmaFiniteDiracModeMeasure (m : ℝ) : SigmaFinite (diracModeMeasure m) := by unfold diracModeMeasure; infer_instance

abbrev FermionicFockDom (m : ℝ) := FockDom (diracModeMeasure m) false
abbrev diracVac (m : ℝ) : FermionicFockDom m := fockVac (diracModeMeasure m) false
abbrev fermiCreate (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) : FermionicFockDom m →ₗ[ℂ] FermionicFockDom m := createOp (diracModeMeasure m) false ψ
abbrev fermiAnnihil (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) : FermionicFockDom m →ₗ[ℂ] FermionicFockDom m := annihilOp (diracModeMeasure m) false ψ

/-- **Exact Fermionic CAR:** `{c(ψ), c†(χ)} = ⟪ψ, χ⟫_ℂ · id`, `{c†(ψ), c†(χ)} = 0`, `{c(ψ), c(χ)} = 0`. -/
theorem fermi_car (m : ℝ) (ψ χ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiAnnihil m ψ (fermiCreate m χ Φ) + fermiCreate m χ (fermiAnnihil m ψ Φ) = ⟪ψ, χ⟫_ℂ • Φ := by
  simpa [statSign, sub_neg_eq_add] using annihilOp_createOp_relation (diracModeMeasure m) false ψ χ Φ
theorem fermi_create_anticomm (m : ℝ) (ψ χ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiCreate m ψ (fermiCreate m χ Φ) + fermiCreate m χ (fermiCreate m ψ Φ) = 0 := by
  have h := createOp_createOp_relation (diracModeMeasure m) false ψ χ Φ
  simp only [statSign, Bool.false_eq_true, ↓reduceIte, neg_one_smul] at h; rw [h, neg_add_cancel]
theorem fermi_annihil_anticomm (m : ℝ) (ψ χ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiAnnihil m ψ (fermiAnnihil m χ Φ) + fermiAnnihil m χ (fermiAnnihil m ψ Φ) = 0 := by
  have h := annihilOp_annihilOp_relation (diracModeMeasure m) false ψ χ Φ
  simp only [statSign, Bool.false_eq_true, ↓reduceIte, neg_one_smul] at h; rw [h, neg_add_cancel]

def diracSectorFn (isAnti : Bool) (ψ : Fin 2 → (Fin 3 → ℝ) → ℂ) : DiracModeIdx → ℂ :=
  fun x => if x.1 = isAnti then ψ x.2.1 x.2.2 else 0

private lemma ae_count_prod_of_forall {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] {ν : Measure β} [SigmaFinite ν] {P : α × β → Prop}
    (hP : ∀ a : α, ∀ᵐ b ∂ν, P (a, b)) : ∀ᵐ x ∂((Measure.count : Measure α).prod ν), P x := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ a : α, ({a} : Set α) ×ˢ {b | ¬ P (a, b)}) (fun x hx => ?_) ?_
  · exact Set.mem_iUnion.mpr ⟨x.1, Set.mem_prod.mpr ⟨rfl, hx⟩⟩
  · refine measure_iUnion_null fun a => ?_
    rw [Measure.prod_prod, Measure.count_singleton, one_mul]; exact ae_iff.mp (hP a)

private lemma forall_of_ae_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : α → Prop} (h : ∀ᵐ a ∂(Measure.count : Measure α), P a) (a : α) : P a := by
  by_contra ha
  have h0 : (Measure.count : Measure α) ({a} : Set α) = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ha) (ae_iff.mp h)
  simp at h0

lemma memLp_diracSectorFn {m : ℝ} (isAnti : Bool) {ψ : Fin 2 → (Fin 3 → ℝ) → ℂ}
    (hψ : ∀ s : Fin 2, MemLp (ψ s) 2 (onShellMeasure m)) : MemLp (diracSectorFn isAnti ψ) 2 (diracModeMeasure m) := by
  have hmeas : AEStronglyMeasurable (diracSectorFn isAnti ψ) (diracModeMeasure m) := by
    have hsm : ∀ s : Fin 2, StronglyMeasurable ((hψ s).1.mk (ψ s)) := fun s => (hψ s).1.stronglyMeasurable_mk
    refine ⟨fun x => if x.1 = isAnti then (hψ x.2.1).1.mk (ψ x.2.1) x.2.2 else 0, ?_, ?_⟩
    · refine StronglyMeasurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ stronglyMeasurable_const
      rw [show (fun x : DiracModeIdx => (hψ x.2.1).1.mk (ψ x.2.1) x.2.2) =
          fun x => if x.2.1 = 0 then (hψ 0).1.mk (ψ 0) x.2.2 else (hψ 1).1.mk (ψ 1) x.2.2 from
        funext fun x => by rcases x with ⟨b, s, p⟩; fin_cases s <;> simp]
      exact StronglyMeasurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
        ((hsm 0).comp_measurable (measurable_snd.comp measurable_snd)) ((hsm 1).comp_measurable (measurable_snd.comp measurable_snd))
    · unfold diracModeMeasure
      refine ae_count_prod_of_forall fun b => ae_count_prod_of_forall fun s => ?_
      filter_upwards [(hψ s).1.ae_eq_mk] with p hp; simp only [diracSectorFn]; split_ifs <;> simp [hp]
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_; unfold diracModeMeasure
  have h_fin2 : Integrable (fun y : Fin 2 × (Fin 3 → ℝ) => ‖ψ y.1 y.2‖ ^ 2) ((Measure.count : Measure (Fin 2)).prod (onShellMeasure m)) := by
    refine (integrable_prod_iff ?_).mpr ⟨ae_of_all _ fun s => (memLp_two_iff_integrable_sq_norm (hψ s).1).mp (hψ s), Integrable.of_finite⟩
    have hsm_fin2 : StronglyMeasurable fun y : Fin 2 × (Fin 3 → ℝ) => ‖(hψ y.1).1.mk (ψ y.1) y.2‖ ^ 2 := by
      have : (fun y : Fin 2 × (Fin 3 → ℝ) => ‖(hψ y.1).1.mk (ψ y.1) y.2‖ ^ 2) =
          fun y => if y.1 = 0 then ‖(hψ 0).1.mk (ψ 0) y.2‖ ^ 2 else ‖(hψ 1).1.mk (ψ 1) y.2‖ ^ 2 :=
        funext fun y => by rcases y with ⟨s, p⟩; fin_cases s <;> simp
      rw [this]; exact StronglyMeasurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        ((((hψ 0).1.stronglyMeasurable_mk.norm.pow 2).comp_measurable measurable_snd))
        ((((hψ 1).1.stronglyMeasurable_mk.norm.pow 2).comp_measurable measurable_snd))
    refine ⟨_, hsm_fin2, ae_count_prod_of_forall fun s => ?_⟩
    filter_upwards [(hψ s).1.ae_eq_mk] with p hp; simp [hp]
  refine (integrable_prod_iff (hmeas.norm.pow 2)).mpr ⟨ae_of_all _ fun b => ?_, Integrable.of_finite⟩
  by_cases hb : b = isAnti
  · subst hb; simpa [diracSectorFn] using h_fin2
  · simp [diracSectorFn, hb]

def diracModeLp (m : ℝ) (isAnti : Bool) {ψ : Fin 2 → (Fin 3 → ℝ) → ℂ}
    (hψ : ∀ s : Fin 2, MemLp (ψ s) 2 (onShellMeasure m)) : Lp ℂ 2 (diracModeMeasure m) := (memLp_diracSectorFn isAnti hψ).toLp _

lemma inner_diracModeLp_same {m : ℝ} (isAnti : Bool) {ψ χ : Fin 2 → (Fin 3 → ℝ) → ℂ}
    (hψ : ∀ s, MemLp (ψ s) 2 (onShellMeasure m)) (hχ : ∀ s, MemLp (χ s) 2 (onShellMeasure m)) :
    ⟪diracModeLp m isAnti hψ, diracModeLp m isAnti hχ⟫_ℂ = ∑ s : Fin 2, ∫ p : Fin 3 → ℝ, star (ψ s p) * χ s p ∂(onShellMeasure m) := by
  have hint : Integrable (fun x : DiracModeIdx => star (diracSectorFn isAnti ψ x) * diracSectorFn isAnti χ x) (diracModeMeasure m) :=
    ((memLp_diracSectorFn isAnti hψ).star).integrable_mul (memLp_diracSectorFn isAnti hχ)
  rw [L2.inner_def]
  have hcongr : (∫ x : DiracModeIdx, ⟪diracModeLp m isAnti hψ x, diracModeLp m isAnti hχ x⟫_ℂ ∂(diracModeMeasure m)) =
      ∫ x : DiracModeIdx, star (diracSectorFn isAnti ψ x) * diracSectorFn isAnti χ x ∂(diracModeMeasure m) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_diracSectorFn isAnti hψ).coeFn_toLp, (memLp_diracSectorFn isAnti hχ).coeFn_toLp] with x h1 h2
    rw [diracModeLp, diracModeLp, h1, h2]; simp [RCLike.inner_apply, mul_comm]
  rw [hcongr, diracModeMeasure, integral_prod _ hint, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [Finset.sum_eq_single isAnti (fun b _ hb => by simp [diracSectorFn, hb]) (by simp)]
  have hint2 : Integrable (fun y : Fin 2 × (Fin 3 → ℝ) => star (ψ y.1 y.2) * χ y.1 y.2)
      ((Measure.count : Measure (Fin 2)).prod (onShellMeasure m)) := by
    simpa [diracSectorFn] using forall_of_ae_count hint.prod_right_ae isAnti
  simp only [diracSectorFn, ↓reduceIte]
  rw [integral_prod _ hint2, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]

lemma inner_diracModeLp_diff {m : ℝ} {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) {ψ χ : Fin 2 → (Fin 3 → ℝ) → ℂ}
    (hψ : ∀ s, MemLp (ψ s) 2 (onShellMeasure m)) (hχ : ∀ s, MemLp (χ s) 2 (onShellMeasure m)) :
    ⟪diracModeLp m b₁ hψ, diracModeLp m b₂ hχ⟫_ℂ = 0 := by
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [(memLp_diracSectorFn b₁ hψ).coeFn_toLp, (memLp_diracSectorFn b₂ hχ).coeFn_toLp] with x h1 h2
  rw [diracModeLp, diracModeLp, h1, h2]; simp only [diracSectorFn]
  by_cases hx : x.1 = b₁
  · simp [hx, hne]
  · simp [hx]

abbrev bOp (m : ℝ) {ψ : Fin 2 → (Fin 3 → ℝ) → ℂ} (hψ : ∀ s, MemLp (ψ s) 2 (onShellMeasure m)) := fermiAnnihil m (diracModeLp m false hψ)
abbrev bDag (m : ℝ) {ψ : Fin 2 → (Fin 3 → ℝ) → ℂ} (hψ : ∀ s, MemLp (ψ s) 2 (onShellMeasure m)) := fermiCreate m (diracModeLp m false hψ)
abbrev dOp (m : ℝ) {ψ : Fin 2 → (Fin 3 → ℝ) → ℂ} (hψ : ∀ s, MemLp (ψ s) 2 (onShellMeasure m)) := fermiAnnihil m (diracModeLp m true hψ)
abbrev dDag (m : ℝ) {ψ : Fin 2 → (Fin 3 → ℝ) → ℂ} (hψ : ∀ s, MemLp (ψ s) 2 (onShellMeasure m)) := fermiCreate m (diracModeLp m true hψ)

theorem dirac_car_bdDag (m : ℝ) {ψ χ : Fin 2 → (Fin 3 → ℝ) → ℂ}
    (hψ : ∀ s, MemLp (ψ s) 2 (onShellMeasure m)) (hχ : ∀ s, MemLp (χ s) 2 (onShellMeasure m)) (Φ : FermionicFockDom m) :
    bOp m hψ (dDag m hχ Φ) + dDag m hχ (bOp m hψ Φ) = 0 := by
  rw [fermi_car, inner_diracModeLp_diff (by decide), zero_smul ℂ Φ]

/-- **4D Free Massive Dirac Wightman 2-Point Functions** `S_+` and `S_-`. -/
def freeDiracW2 {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : (Fin 4 → ℝ) → ℂ) : ℂ :=
  ∫ p : Fin 3 → ℝ, diracPosProj hm p α β * star (fourierOnShell hm f p) * fourierOnShell hm g p ∂(onShellMeasure m)
def freeDiracW2Anti {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : (Fin 4 → ℝ) → ℂ) : ℂ :=
  ∫ p : Fin 3 → ℝ, diracNegProj hm p α β * star (fourierOnShell hm g p) * fourierOnShell hm f p ∂(onShellMeasure m)

structure DiracTestFn4D {m : ℝ} (hm : 0 < m) where
  fn : (Fin 4 → ℝ) → ℂ
  mem_u : ∀ α s, MemLp (fun p => star (uSpinor hm p s α) * fourierOnShell hm (conjFn fn) p) 2 (onShellMeasure m)
  mem_ubar : ∀ β s, MemLp (fun p => uSpinorBar hm p s β * fourierOnShell hm fn p) 2 (onShellMeasure m)
  mem_v : ∀ α s, MemLp (fun p => vSpinor hm p s α * fourierOnShell hm fn p) 2 (onShellMeasure m)
  mem_vbar : ∀ β s, MemLp (fun p => star (vSpinorBar hm p s β) * fourierOnShell hm (conjFn fn) p) 2 (onShellMeasure m)

/-- **Constructive 4D Free Massive Dirac Field `ψ_α(f)` and Conjugate Field `\bar{ψ}_β(g)` on CAR Fock Space.** -/
def diracField {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : DiracTestFn4D hm) : FermionicFockDom m →ₗ[ℂ] FermionicFockDom m :=
  bOp m (f.mem_u α) + dDag m (f.mem_v α)
def diracBarField {m : ℝ} (hm : 0 < m) (β : Fin 4) (g : DiracTestFn4D hm) : FermionicFockDom m →ₗ[ℂ] FermionicFockDom m :=
  bDag m (g.mem_ubar β) + dOp m (g.mem_vbar β)

private lemma inner_u_eq_freeDiracW2 {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : DiracTestFn4D hm) :
    ⟪diracModeLp m false (f.mem_u α), diracModeLp m false (g.mem_ubar β)⟫_ℂ = freeDiracW2 hm α β (conjFn f.fn) g.fn := by
  have hi : ∀ s : Fin 2, Integrable (fun p : Fin 3 → ℝ =>
      star (star (uSpinor hm p s α) * fourierOnShell hm (conjFn f.fn) p) *
        (uSpinorBar hm p s β * fourierOnShell hm g.fn p)) (onShellMeasure m) :=
    fun s => ((f.mem_u α s).star).integrable_mul (g.mem_ubar β s)
  rw [inner_diracModeLp_same, ← integral_finsetSum _ fun s _ => hi s]
  unfold freeDiracW2; refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; rw [← uSpinor_completeness hm p α β, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by simp only [star_mul, star_star]; ring

private lemma inner_v_eq_freeDiracW2Anti {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : DiracTestFn4D hm) :
    ⟪diracModeLp m true (g.mem_vbar β), diracModeLp m true (f.mem_v α)⟫_ℂ = freeDiracW2Anti hm α β f.fn (conjFn g.fn) := by
  have hi : ∀ s : Fin 2, Integrable (fun p : Fin 3 → ℝ =>
      star (star (vSpinorBar hm p s β) * fourierOnShell hm (conjFn g.fn) p) *
        (vSpinor hm p s α * fourierOnShell hm f.fn p)) (onShellMeasure m) :=
    fun s => ((g.mem_vbar β s).star).integrable_mul (f.mem_v α s)
  rw [inner_diracModeLp_same, ← integral_finsetSum _ fun s _ => hi s]
  unfold freeDiracW2Anti; refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only; rw [← vSpinor_completeness hm p α β, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by simp only [star_mul, star_star]; ring

theorem diracField_w2_vac {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : DiracTestFn4D hm) :
    fockInner (diracModeMeasure m) (diracVac m) (diracField hm α f (diracBarField hm β g (diracVac m))) =
      freeDiracW2 hm α β (conjFn f.fn) g.fn := by
  simp only [diracField, diracBarField, LinearMap.add_apply, annihilOp_vac, add_zero, fockInner_add_right]
  have h2 : fockInner (diracModeMeasure m) (diracVac m) (dDag m (f.mem_v α) (bDag m (g.mem_ubar β) (diracVac m))) = 0 := by
    rw [← fockInner_annihilOp_left, annihilOp_vac, fockInner_zero_left]
  rw [h2, add_zero, fockInner_vac_annihil_create, inner_u_eq_freeDiracW2]

theorem diracBarField_w2_vac {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : DiracTestFn4D hm) :
    fockInner (diracModeMeasure m) (diracVac m) (diracBarField hm β g (diracField hm α f (diracVac m))) =
      freeDiracW2Anti hm α β f.fn (conjFn g.fn) := by
  simp only [diracField, diracBarField, LinearMap.add_apply, annihilOp_vac, zero_add, fockInner_add_right]
  have h2 : fockInner (diracModeMeasure m) (diracVac m) (bDag m (g.mem_ubar β) (dDag m (f.mem_v α) (diracVac m))) = 0 := by
    rw [← fockInner_annihilOp_left, annihilOp_vac, fockInner_zero_left]
  rw [h2, zero_add, fockInner_vac_annihil_create, inner_v_eq_freeDiracW2Anti]

/-- **Exact Fermionic Anticommutator:** `{ψ_α(f), \bar{ψ}_β(g)} Φ = (S_+^{α β}(f*, g) + S_-^{α β}(f, g*)) • Φ`. -/
theorem diracField_anticomm {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : DiracTestFn4D hm) (Φ : FermionicFockDom m) :
    diracField hm α f (diracBarField hm β g Φ) + diracBarField hm β g (diracField hm α f Φ) =
      (freeDiracW2 hm α β (conjFn f.fn) g.fn + freeDiracW2Anti hm α β f.fn (conjFn g.fn)) • Φ := by
  have hbb := fermi_car m (diracModeLp m false (f.mem_u α)) (diracModeLp m false (g.mem_ubar β)) Φ
  have hdd := fermi_car m (diracModeLp m true (g.mem_vbar β)) (diracModeLp m true (f.mem_v α)) Φ
  have hbd := fermi_annihil_anticomm m (diracModeLp m false (f.mem_u α)) (diracModeLp m true (g.mem_vbar β)) Φ
  have hdb := fermi_create_anticomm m (diracModeLp m true (f.mem_v α)) (diracModeLp m false (g.mem_ubar β)) Φ
  rw [inner_u_eq_freeDiracW2] at hbb; rw [inner_v_eq_freeDiracW2Anti] at hdd
  simp only [diracField, diracBarField, LinearMap.add_apply, map_add, add_smul]
  have hsum : (bOp m (f.mem_u α) (bDag m (g.mem_ubar β) Φ) + bDag m (g.mem_ubar β) (bOp m (f.mem_u α) Φ)) +
      (dOp m (g.mem_vbar β) (dDag m (f.mem_v α) Φ) + dDag m (f.mem_v α) (dOp m (g.mem_vbar β) Φ)) +
      (bOp m (f.mem_u α) (dOp m (g.mem_vbar β) Φ) + dOp m (g.mem_vbar β) (bOp m (f.mem_u α) Φ)) +
      (dDag m (f.mem_v α) (bDag m (g.mem_ubar β) Φ) + bDag m (g.mem_ubar β) (dDag m (f.mem_v α) Φ)) =
      freeDiracW2 hm α β (conjFn f.fn) g.fn • Φ + freeDiracW2Anti hm α β f.fn (conjFn g.fn) • Φ := by
    rw [hbb, hdd, hbd, hdb, add_zero, add_zero]
  rw [← hsum]; abel

/-- **Exact Dirac PDE on the Wightman 2-Point Function:** `(i γ^μ ∂_μ - m) S_+ = 0`. -/
def diracOpRow (m : ℝ) (γ β : Fin 4) (g : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => ∑ μ : Fin 4, I * (etaDiag μ : ℂ) * diracGamma μ γ β * coordDeriv μ g x - (m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) γ β * g x

private lemma integrable_phase_dirac (p : Momentum) {h : (Fin 4 → ℝ) → ℂ} (hh : Integrable h volume) :
    Integrable (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot p x : ℂ)) * h x) volume :=
  hh.norm.mono' (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (by unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub
      (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))).aestronglyMeasurable).mul
    hh.aestronglyMeasurable) (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])

theorem freeDiracW2_dirac_pde {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : (Fin 4 → ℝ) → ℂ)
    (hg : Integrable g volume) (hdiff : ∀ μ x, Differentiable ℝ (fun t : ℝ => g (Function.update x μ t)))
    (hd : ∀ μ, Integrable (coordDeriv μ g) volume)
    (hint : ∀ γ, Integrable (fun p => diracPosProj hm p α γ * star (fourierOnShell hm f p) * fourierOnShell hm (diracOpRow m γ β g) p) (onShellMeasure m)) :
    ∑ γ : Fin 4, freeDiracW2 hm α γ f (diracOpRow m γ β g) = 0 := by
  have hfourier : ∀ γ p, fourierOnShell hm (diracOpRow m γ β g) p = diracNegProj hm p γ β * fourierOnShell hm g p := fun γ p => by
    have hterm : ∀ μ : Fin 4, Integrable (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot (onShellFourMom hm p) x : ℂ)) *
        (I * (etaDiag μ : ℂ) * diracGamma μ γ β * coordDeriv μ g x)) volume := fun μ =>
      ((integrable_phase_dirac _ (hd μ)).const_mul (I * (etaDiag μ : ℂ) * diracGamma μ γ β)).congr (ae_of_all _ fun x => by ring)
    have hlin : (fun x => Complex.exp (I * (minkDot (onShellFourMom hm p) x : ℂ)) * diracOpRow m γ β g x) =
        fun x => (∑ μ : Fin 4, Complex.exp (I * (minkDot (onShellFourMom hm p) x : ℂ)) * (I * (etaDiag μ : ℂ) * diracGamma μ γ β * coordDeriv μ g x)) -
          ((m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) γ β) * (Complex.exp (I * (minkDot (onShellFourMom hm p) x : ℂ)) * g x) :=
      funext fun x => by unfold diracOpRow; rw [mul_sub, Finset.mul_sum]; ring_nf
    unfold fourierOnShell
    rw [show fourier4D (diracOpRow m γ β g) (onShellFourMom hm p) =
        ∫ x, Complex.exp (I * (minkDot (onShellFourMom hm p) x : ℂ)) * diracOpRow m γ β g x from rfl,
        hlin, integral_sub (integrable_finsetSum _ fun μ _ => hterm μ) ((integrable_phase_dirac _ hg).const_mul _),
        integral_finsetSum _ fun μ _ => hterm μ, integral_const_mul]
    change (∑ μ : Fin 4, ∫ x, Complex.exp (I * (minkDot (onShellFourMom hm p) x : ℂ)) *
        (I * (etaDiag μ : ℂ) * diracGamma μ γ β * coordDeriv μ g x)) -
        ((m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) γ β) * fourier4D g (onShellFourMom hm p) =
      diracNegProj hm p γ β * fourier4D g (onShellFourMom hm p)
    simp only [diracNegProj, diracSlash, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [show (∫ x, Complex.exp (I * (minkDot (onShellFourMom hm p) x : ℂ)) * (I * (etaDiag μ : ℂ) * diracGamma μ γ β * coordDeriv μ g x)) =
          (I * (etaDiag μ : ℂ) * diracGamma μ γ β) * fourier4D (coordDeriv μ g) (onShellFourMom hm p) by
        rw [fourier4D, ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by ring),
        fourier4D_coordDeriv μ g _ (hdiff μ) hg (hd μ)]
    have heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1 := by fin_cases μ <;> simp [etaDiag]
    push_cast; linear_combination -(etaDiag μ : ℂ) ^ 2 * diracGamma μ γ β * (onShellFourMom hm p μ : ℂ) * fourier4D g (onShellFourMom hm p) * Complex.I_sq
      + diracGamma μ γ β * (onShellFourMom hm p μ : ℂ) * fourier4D g (onShellFourMom hm p) * heta2
  unfold freeDiracW2; rw [← integral_finsetSum _ fun γ _ => hint γ]
  refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
  simp_rw [hfourier]
  have hmul : ∑ γ : Fin 4, diracPosProj hm p α γ * star (fourierOnShell hm f p) * (diracNegProj hm p γ β * fourierOnShell hm g p) =
      (diracPosProj hm p * diracNegProj hm p) α β * (star (fourierOnShell hm f p) * fourierOnShell hm g p) := by
    rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
  rw [hmul, diracPosProj_mul_diracNegProj, Matrix.zero_apply, zero_mul]; rfl

/-- **Exact Spacelike Dirac Anticommutator Vanishing:** reduces `{ψ_α(f), \bar{ψ}_β(g)}` via `fourier4D_coordDeriv`
to scalar Pauli–Jordan commutators, vanishing identically for spacelike-separated test functions! -/
theorem diracField_spacelike_anticomm_zero {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : DiracTestFn4D hm)
    (hf : Integrable f.fn volume)
    (hdiff : ∀ μ x, Differentiable ℝ (fun t : ℝ => f.fn (Function.update x μ t)))
    (hd : ∀ μ, Integrable (coordDeriv μ f.fn) volume)
    (hcomm0 : freeScalarW2 hm (conjFn f.fn) g.fn = freeScalarW2 hm (conjFn g.fn) f.fn)
    (hcommD : ∀ μ : Fin 4, freeScalarW2 hm (conjFn (coordDeriv μ f.fn)) g.fn = freeScalarW2 hm (conjFn g.fn) (coordDeriv μ f.fn))
    (hi_f : Integrable (fun p => star (fourierOnShell hm (conjFn f.fn) p) * fourierOnShell hm g.fn p) (onShellMeasure m))
    (hi_g : Integrable (fun p => star (fourierOnShell hm (conjFn g.fn) p) * fourierOnShell hm f.fn p) (onShellMeasure m))
    (hi_df : ∀ μ, Integrable (fun p => star (fourierOnShell hm (conjFn (coordDeriv μ f.fn)) p) * fourierOnShell hm g.fn p) (onShellMeasure m))
    (hi_dg : ∀ μ, Integrable (fun p => star (fourierOnShell hm (conjFn g.fn) p) * fourierOnShell hm (coordDeriv μ f.fn) p) (onShellMeasure m))
    (Φ : FermionicFockDom m) :
    diracField hm α f (diracBarField hm β g Φ) + diracBarField hm β g (diracField hm α f Φ) = 0 := by
  have hconj_deriv : ∀ μ : Fin 4, coordDeriv μ (conjFn f.fn) = conjFn (coordDeriv μ f.fn) := fun μ => funext fun x => by
    unfold coordDeriv conjFn
    have h1 := (Complex.conjCLE.hasFDerivAt (x := f.fn (Function.update x μ (x μ)))).comp_hasDerivAt (x μ) (hdiff μ x (x μ)).hasDerivAt
    have hfn : (fun t : ℝ => star (f.fn (Function.update x μ t))) = Complex.conjCLE ∘ (fun t : ℝ => f.fn (Function.update x μ t)) := rfl
    rw [hfn, h1.deriv]; rfl
  have hstar_df : ∀ μ p, ((onShellFourMom hm p μ : ℝ) : ℂ) * star (fourierOnShell hm (conjFn f.fn) p) =
      (-I * (etaDiag μ : ℂ)) * star (fourierOnShell hm (conjFn (coordDeriv μ f.fn)) p) := fun μ p => by
    have hdiff_c : ∀ x, Differentiable ℝ (fun t : ℝ => conjFn f.fn (Function.update x μ t)) := fun x =>
      Complex.conjCLE.differentiable.comp (hdiff μ x)
    have hfc : Integrable (conjFn f.fn) volume := Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
    have hdfc : Integrable (coordDeriv μ (conjFn f.fn)) volume := by
      rw [hconj_deriv]; exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hd μ)
    have h := fourier4D_coordDeriv μ (conjFn f.fn) (onShellFourMom hm p) hdiff_c hfc hdfc
    rw [hconj_deriv] at h
    have hs := congr_arg star h
    simp only [star_mul, Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal] at hs
    unfold fourierOnShell; simp only [Complex.star_def]; rw [hs]
    have heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1 := by fin_cases μ <;> simp [etaDiag]
    push_cast; linear_combination (etaDiag μ : ℂ) ^ 2 * (onShellFourMom hm p μ : ℂ) *
        (starRingEnd ℂ) (fourier4D (conjFn f.fn) (onShellFourMom hm p)) * Complex.I_sq
      - (onShellFourMom hm p μ : ℂ) * (starRingEnd ℂ) (fourier4D (conjFn f.fn) (onShellFourMom hm p)) * heta2
  have hdf : ∀ μ p, ((onShellFourMom hm p μ : ℝ) : ℂ) * fourierOnShell hm f.fn p =
      (I * (etaDiag μ : ℂ)) * fourierOnShell hm (coordDeriv μ f.fn) p := fun μ p => by
    unfold fourierOnShell; rw [fourier4D_coordDeriv μ f.fn _ (hdiff μ) hf (hd μ)]
    have heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1 := by fin_cases μ <;> simp [etaDiag]
    push_cast; linear_combination (etaDiag μ : ℂ) ^ 2 * (onShellFourMom hm p μ : ℂ) * fourier4D f.fn (onShellFourMom hm p) * Complex.I_sq
      - (onShellFourMom hm p μ : ℂ) * fourier4D f.fn (onShellFourMom hm p) * heta2
  have hS1 : freeDiracW2 hm α β (conjFn f.fn) g.fn =
      (∑ μ : Fin 4, (-I * (etaDiag μ : ℂ)) * diracGamma μ α β * freeScalarW2 hm (conjFn (coordDeriv μ f.fn)) g.fn) +
        (m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β * freeScalarW2 hm (conjFn f.fn) g.fn := by
    unfold freeDiracW2 freeScalarW2
    have hpt : (fun p : Fin 3 → ℝ => diracPosProj hm p α β * star (fourierOnShell hm (conjFn f.fn) p) * fourierOnShell hm g.fn p) =
        fun p => (∑ μ : Fin 4, (-I * (etaDiag μ : ℂ)) * diracGamma μ α β * (star (fourierOnShell hm (conjFn (coordDeriv μ f.fn)) p) * fourierOnShell hm g.fn p)) +
          ((m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β) * (star (fourierOnShell hm (conjFn f.fn) p) * fourierOnShell hm g.fn p) := funext fun p => by
      simp only [diracPosProj, diracSlash, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun μ _ => ?_
        calc (onShellFourMom hm p μ : ℂ) * diracGamma μ α β * star (fourierOnShell hm (conjFn f.fn) p) * fourierOnShell hm g.fn p
            = diracGamma μ α β * ((onShellFourMom hm p μ : ℂ) * star (fourierOnShell hm (conjFn f.fn) p)) * fourierOnShell hm g.fn p := by ring
          _ = _ := by rw [hstar_df μ p]; ring
      · ring
    rw [hpt, integral_add (integrable_finsetSum _ fun μ _ => (hi_df μ).const_mul _) (hi_f.const_mul _),
        integral_finsetSum _ fun μ _ => (hi_df μ).const_mul _, integral_const_mul]
    congr 1; exact Finset.sum_congr rfl fun μ _ => integral_const_mul _ _
  have hS2 : freeDiracW2Anti hm α β f.fn (conjFn g.fn) =
      (∑ μ : Fin 4, (I * (etaDiag μ : ℂ)) * diracGamma μ α β * freeScalarW2 hm (conjFn g.fn) (coordDeriv μ f.fn)) -
        (m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β * freeScalarW2 hm (conjFn g.fn) f.fn := by
    unfold freeDiracW2Anti freeScalarW2
    have hpt : (fun p : Fin 3 → ℝ => diracNegProj hm p α β * star (fourierOnShell hm (conjFn g.fn) p) * fourierOnShell hm f.fn p) =
        fun p => (∑ μ : Fin 4, (I * (etaDiag μ : ℂ)) * diracGamma μ α β * (star (fourierOnShell hm (conjFn g.fn) p) * fourierOnShell hm (coordDeriv μ f.fn) p)) -
          ((m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β) * (star (fourierOnShell hm (conjFn g.fn) p) * fourierOnShell hm f.fn p) := funext fun p => by
      simp only [diracNegProj, diracSlash, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun μ _ => ?_
        calc (onShellFourMom hm p μ : ℂ) * diracGamma μ α β * star (fourierOnShell hm (conjFn g.fn) p) * fourierOnShell hm f.fn p
            = diracGamma μ α β * star (fourierOnShell hm (conjFn g.fn) p) * ((onShellFourMom hm p μ : ℂ) * fourierOnShell hm f.fn p) := by ring
          _ = _ := by rw [hdf μ p]; ring
      · ring
    rw [hpt, integral_sub (integrable_finsetSum _ fun μ _ => (hi_dg μ).const_mul _) (hi_g.const_mul _),
        integral_finsetSum _ fun μ _ => (hi_dg μ).const_mul _, integral_const_mul]
    congr 1; exact Finset.sum_congr rfl fun μ _ => integral_const_mul _ _
  rw [diracField_anticomm, hS1, hS2]
  have hsum0 : (∑ μ : Fin 4, (-I * (etaDiag μ : ℂ)) * diracGamma μ α β * freeScalarW2 hm (conjFn (coordDeriv μ f.fn)) g.fn) +
      (∑ μ : Fin 4, (I * (etaDiag μ : ℂ)) * diracGamma μ α β * freeScalarW2 hm (conjFn g.fn) (coordDeriv μ f.fn)) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun μ _ => by rw [hcommD μ]; ring
  have htot : ((∑ μ : Fin 4, (-I * (etaDiag μ : ℂ)) * diracGamma μ α β * freeScalarW2 hm (conjFn (coordDeriv μ f.fn)) g.fn) +
      (m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β * freeScalarW2 hm (conjFn f.fn) g.fn) +
      ((∑ μ : Fin 4, (I * (etaDiag μ : ℂ)) * diracGamma μ α β * freeScalarW2 hm (conjFn g.fn) (coordDeriv μ f.fn)) -
      (m : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) α β * freeScalarW2 hm (conjFn g.fn) f.fn) = 0 := by
    rw [hcomm0]; linear_combination hsum0
  rw [htot, zero_smul ℂ Φ]

/-- **Spin-Statistics Commutator vs Anticommutator Contrast on `(0, 0)` Component:**
In the chiral basis `(diracGamma μ) 0 0 = 0`, so `⟪Ω, {ψ_0(f), \bar{ψ}_0(g)} Ω⟫ = m (W₂(f*, g) - W₂(g*, f))`
while `⟪Ω, [ψ_0(f), \bar{ψ}_0(g)] Ω⟫ = m (W₂(f*, g) + W₂(g*, f))`. -/
theorem diracField_spin_statistics_contrast {m : ℝ} (hm : 0 < m) (f g : DiracTestFn4D hm) :
    fockInner (diracModeMeasure m) (diracVac m)
        (diracField hm 0 f (diracBarField hm 0 g (diracVac m)) - diracBarField hm 0 g (diracField hm 0 f (diracVac m))) =
      (m : ℂ) * (freeScalarW2 hm (conjFn f.fn) g.fn + freeScalarW2 hm (conjFn g.fn) f.fn) ∧
    fockInner (diracModeMeasure m) (diracVac m)
        (diracField hm 0 f (diracBarField hm 0 g (diracVac m)) + diracBarField hm 0 g (diracField hm 0 f (diracVac m))) =
      (m : ℂ) * (freeScalarW2 hm (conjFn f.fn) g.fn - freeScalarW2 hm (conjFn g.fn) f.fn) := by
  have hg00 : ∀ μ : Fin 4, diracGamma μ 0 0 = 0 := fun μ => by fin_cases μ <;> simp [diracGamma, block4]
  have hp00 : ∀ p, diracPosProj hm p 0 0 = (m : ℂ) := fun p => by simp [diracPosProj, diracSlash, Matrix.sum_apply, hg00]
  have hn00 : ∀ p, diracNegProj hm p 0 0 = -(m : ℂ) := fun p => by simp [diracNegProj, diracSlash, Matrix.sum_apply, hg00]
  have h1 : freeDiracW2 hm 0 0 (conjFn f.fn) g.fn = (m : ℂ) * freeScalarW2 hm (conjFn f.fn) g.fn := by
    unfold freeDiracW2 freeScalarW2; simp_rw [hp00, mul_assoc, integral_const_mul]
  have h2 : freeDiracW2Anti hm 0 0 f.fn (conjFn g.fn) = -(m : ℂ) * freeScalarW2 hm (conjFn g.fn) f.fn := by
    unfold freeDiracW2Anti freeScalarW2; simp_rw [hn00, mul_assoc, integral_const_mul]
  have hsub : ∀ Φ Ψ₁ Ψ₂ : FermionicFockDom m,
      fockInner (diracModeMeasure m) Φ (Ψ₁ - Ψ₂) = fockInner (diracModeMeasure m) Φ Ψ₁ - fockInner (diracModeMeasure m) Φ Ψ₂ := fun Φ Ψ₁ Ψ₂ => by
    rw [sub_eq_add_neg, fockInner_add_right, ← neg_one_smul ℂ Ψ₂, fockInner_smul_right]; ring
  rw [hsub, fockInner_add_right, diracField_w2_vac, diracBarField_w2_vac, h1, h2]
  exact ⟨by ring, by ring⟩

end
end EverythingIsALie.Spacetime.WightmanTube