/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import EverythingIsALie.Parameters.CorePhysicsParameters
import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.QuarkWeakBasisNNI

/-!
# Hermitian Two-Zero Quark Mass Matrices and Block-Triangular Submersion Lemma

Provides the shared mathematical engine for the Hermitian quark-texture parameter counts:
1. **Exact real tridiagonal diagonalization:** `herm2ZeroMatrix`, `herm2ZeroOrth`,
   `herm2ZeroOrth_diag`, `herm2ZeroOrth_orth`, and `herm2ZeroOrth_contDiffAt`.
2. **Real-coordinate CKM observables from Hermitian phase textures:** `ckmRe`, `ckmIm`, `ckmModSq`,
   `ckmJCP`, and `ckmEntry_eq_re_im` proving that these real formulas match the complex matrix
   `V = O_uᵀ diag(e^{i σ₁}, e^{i σ₂}, 1) O_d` arising from Hermitian mass matrices
   `M_u = P_u M_u^{real} P_u†`, `M_d = P_d M_d^{real} P_d†`.
3. **Block-triangular local submersion lemma (`obs10_params_of_triangular_slice`):**
   Any `C¹` observable map `F : (Fin (6 + r) → ℝ) → Obs 10` (`r ≤ 4`) that preserves the 6 quark
   masses and whose `r × r` slice Jacobian at a witness is invertible has exact output-side
   parameter count `paramsOn F U = 6 + r` and `predictionsOn F U = 4 - r`, with zero Lebesgue
   volume whenever `r < 4` and positive volume when `r = 4`.
-/

open Set MeasureTheory
open scoped Topology Matrix

namespace EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam

open EverythingIsALie.Parameters

/-! ### 1. Exact Closed-Form Diagonalization of Real Symmetric Two-Zero Tridiagonal Matrices -/

/-- Real symmetric tridiagonal matrix with two texture zeros `(0, 0) = (0, 2) = (2, 0) = 0`. -/
def herm2ZeroMatrix (A B D C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, A, 0; A, D, B; 0, B, C]

/-- Open spectral validity domain for a 2-zero Hermitian quark matrix with positive mass hierarchy
`0 < m₁ < m₂ < m₃` and diagonal parameter `C ∈ (m₁, m₃)`. -/
def IsValidHerm2ZeroSpec (m₁ m₂ m₃ C : ℝ) : Prop :=
  0 < m₁ ∧ m₁ < m₂ ∧ m₂ < m₃ ∧ m₁ < C ∧ C < m₃

/-- Tridiagonal parameters `(A, B, D)` reconstructed from eigenvalues `(m₁, -m₂, m₃)` and `C`. -/
noncomputable def herm2ZeroA (m₁ m₂ m₃ C : ℝ) : ℝ := Real.sqrt (m₁ * m₂ * m₃ / C)
noncomputable def herm2ZeroB (m₁ m₂ m₃ C : ℝ) : ℝ := Real.sqrt ((m₃ - C) * (C + m₂) * (C - m₁) / C)
def herm2ZeroD (m₁ m₂ m₃ C : ℝ) : ℝ := m₃ - m₂ + m₁ - C

/-- Exact orthogonal matrix `O` diagonalizing `herm2ZeroMatrix A B D C` to
`diag(m₁, -m₂, m₃)`. -/
noncomputable def herm2ZeroOrth (m₁ m₂ m₃ C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d₀ := (m₃ - m₁) * (m₂ + m₁)
  let d₁ := (m₂ + m₁) * (m₃ + m₂)
  let d₂ := (m₃ - m₁) * (m₃ + m₂)
  !![ Real.sqrt (m₂ * m₃ * (C - m₁) / (C * d₀)),
     -Real.sqrt (m₁ * m₃ * (C + m₂) / (C * d₁)),
      Real.sqrt (m₁ * m₂ * (m₃ - C) / (C * d₂));
      Real.sqrt (m₁ * (C - m₁) / d₀),
      Real.sqrt (m₂ * (C + m₂) / d₁),
      Real.sqrt (m₃ * (m₃ - C) / d₂);
     -Real.sqrt (m₁ * (m₃ - C) * (C + m₂) / (C * d₀)),
     -Real.sqrt (m₂ * (m₃ - C) * (C - m₁) / (C * d₁)),
      Real.sqrt (m₃ * (C + m₂) * (C - m₁) / (C * d₂))]

private lemma sqrt_mul_eq_mul_sqrt {x y c z : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : x * y = c ^ 2 * z) :
    Real.sqrt x * Real.sqrt y = c * Real.sqrt z := by
  rw [← Real.sqrt_mul hx, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **Exact Eigenvector Identity:** `M * O = O * diag(m₁, -m₂, m₃)` on the valid spectral domain. -/
theorem herm2ZeroOrth_diag {m₁ m₂ m₃ C : ℝ} (h : IsValidHerm2ZeroSpec m₁ m₂ m₃ C) :
    herm2ZeroMatrix (herm2ZeroA m₁ m₂ m₃ C) (herm2ZeroB m₁ m₂ m₃ C) (herm2ZeroD m₁ m₂ m₃ C) C *
      herm2ZeroOrth m₁ m₂ m₃ C =
    herm2ZeroOrth m₁ m₂ m₃ C * Matrix.diagonal ![m₁, -m₂, m₃] := by
  rcases h with ⟨hm1, hm12, hm23, hCm1, hCm3⟩
  have hm2 : 0 < m₂ := by linarith
  have hm3 : 0 < m₃ := by linarith
  have hC : 0 < C := by linarith
  have hm31 : 0 < m₃ - m₁ := by linarith
  have hd0 : 0 < (m₃ - m₁) * (m₂ + m₁) := by nlinarith
  have hd1 : 0 < (m₂ + m₁) * (m₃ + m₂) := by nlinarith
  have hd2 : 0 < (m₃ - m₁) * (m₃ + m₂) := by nlinarith
  have hCm1' : 0 < C - m₁ := by linarith
  have hCm3' : 0 < m₃ - C := by linarith
  have hC2' : 0 < C + m₂ := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm2ZeroMatrix, herm2ZeroOrth, herm2ZeroA, herm2ZeroB, herm2ZeroD,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  · -- (0, 0)
    have h0 := sqrt_mul_eq_mul_sqrt (x := m₁ * m₂ * m₃ / C)
      (y := m₁ * (C - m₁) / ((m₃ - m₁) * (m₂ + m₁))) (c := m₁)
      (z := m₂ * m₃ * (C - m₁) / (C * ((m₃ - m₁) * (m₂ + m₁))))
      (by positivity) hm1.le (by field_simp)
    rw [h0]; ring
  · -- (0, 1)
    have h0 := sqrt_mul_eq_mul_sqrt (x := m₁ * m₂ * m₃ / C)
      (y := m₂ * (C + m₂) / ((m₂ + m₁) * (m₃ + m₂))) (c := m₂)
      (z := m₁ * m₃ * (C + m₂) / (C * ((m₂ + m₁) * (m₃ + m₂))))
      (by positivity) hm2.le (by field_simp)
    rw [h0]; ring
  · -- (0, 2)
    have h0 := sqrt_mul_eq_mul_sqrt (x := m₁ * m₂ * m₃ / C)
      (y := m₃ * (m₃ - C) / ((m₃ - m₁) * (m₃ + m₂))) (c := m₃)
      (z := m₁ * m₂ * (m₃ - C) / (C * ((m₃ - m₁) * (m₃ + m₂))))
      (by positivity) hm3.le (by field_simp)
    rw [h0]; ring
  · -- (1, 0)
    have hA := sqrt_mul_eq_mul_sqrt (x := m₁ * m₂ * m₃ / C)
      (y := m₂ * m₃ * (C - m₁) / (C * ((m₃ - m₁) * (m₂ + m₁)))) (c := m₂ * m₃ / C)
      (z := m₁ * (C - m₁) / ((m₃ - m₁) * (m₂ + m₁)))
      (by positivity) (by positivity) (by field_simp)
    have hB := sqrt_mul_eq_mul_sqrt (x := (m₃ - C) * (C + m₂) * (C - m₁) / C)
      (y := m₁ * (m₃ - C) * (C + m₂) / (C * ((m₃ - m₁) * (m₂ + m₁))))
      (c := (m₃ - C) * (C + m₂) / C)
      (z := m₁ * (C - m₁) / ((m₃ - m₁) * (m₂ + m₁)))
      (by positivity) (by positivity) (by field_simp)
    rw [hA, hB]; field_simp [hC.ne']; ring
  · -- (1, 1)
    have hA := sqrt_mul_eq_mul_sqrt (x := m₁ * m₂ * m₃ / C)
      (y := m₁ * m₃ * (C + m₂) / (C * ((m₂ + m₁) * (m₃ + m₂)))) (c := m₁ * m₃ / C)
      (z := m₂ * (C + m₂) / ((m₂ + m₁) * (m₃ + m₂)))
      (by positivity) (by positivity) (by field_simp)
    have hB := sqrt_mul_eq_mul_sqrt (x := (m₃ - C) * (C + m₂) * (C - m₁) / C)
      (y := m₂ * (m₃ - C) * (C - m₁) / (C * ((m₂ + m₁) * (m₃ + m₂))))
      (c := (m₃ - C) * (C - m₁) / C)
      (z := m₂ * (C + m₂) / ((m₂ + m₁) * (m₃ + m₂)))
      (by positivity) (by positivity) (by field_simp)
    rw [hA, hB]; field_simp [hC.ne']; ring
  · -- (1, 2)
    have hA := sqrt_mul_eq_mul_sqrt (x := m₁ * m₂ * m₃ / C)
      (y := m₁ * m₂ * (m₃ - C) / (C * ((m₃ - m₁) * (m₃ + m₂)))) (c := m₁ * m₂ / C)
      (z := m₃ * (m₃ - C) / ((m₃ - m₁) * (m₃ + m₂)))
      (by positivity) (by positivity) (by field_simp)
    have hB := sqrt_mul_eq_mul_sqrt (x := (m₃ - C) * (C + m₂) * (C - m₁) / C)
      (y := m₃ * (C + m₂) * (C - m₁) / (C * ((m₃ - m₁) * (m₃ + m₂))))
      (c := (C + m₂) * (C - m₁) / C)
      (z := m₃ * (m₃ - C) / ((m₃ - m₁) * (m₃ + m₂)))
      (by positivity) (by positivity) (by field_simp)
    rw [hA, hB]; field_simp [hC.ne']; ring
  · -- (2, 0)
    have hB := sqrt_mul_eq_mul_sqrt (x := (m₃ - C) * (C + m₂) * (C - m₁) / C)
      (y := m₁ * (C - m₁) / ((m₃ - m₁) * (m₂ + m₁))) (c := C - m₁)
      (z := m₁ * (m₃ - C) * (C + m₂) / (C * ((m₃ - m₁) * (m₂ + m₁))))
      (by positivity) hCm1'.le (by field_simp)
    rw [hB]; ring
  · -- (2, 1)
    have hB := sqrt_mul_eq_mul_sqrt (x := (m₃ - C) * (C + m₂) * (C - m₁) / C)
      (y := m₂ * (C + m₂) / ((m₂ + m₁) * (m₃ + m₂))) (c := C + m₂)
      (z := m₂ * (m₃ - C) * (C - m₁) / (C * ((m₂ + m₁) * (m₃ + m₂))))
      (by positivity) hC2'.le (by field_simp)
    rw [hB]; ring
  · -- (2, 2)
    have hB := sqrt_mul_eq_mul_sqrt (x := (m₃ - C) * (C + m₂) * (C - m₁) / C)
      (y := m₃ * (m₃ - C) / ((m₃ - m₁) * (m₃ + m₂))) (c := m₃ - C)
      (z := m₃ * (C + m₂) * (C - m₁) / (C * ((m₃ - m₁) * (m₃ + m₂))))
      (by positivity) hCm3'.le (by field_simp)
    rw [hB]; ring

/-- **Orthogonality (`Oᵀ * O = 1`):** Follows from column normalization and symmetry of `M` with
distinct eigenvalues `(m₁, -m₂, m₃)`. -/
theorem herm2ZeroOrth_orth {m₁ m₂ m₃ C : ℝ} (h : IsValidHerm2ZeroSpec m₁ m₂ m₃ C) :
    (herm2ZeroOrth m₁ m₂ m₃ C)ᵀ * herm2ZeroOrth m₁ m₂ m₃ C = 1 := by
  have hdiag := herm2ZeroOrth_diag h
  rcases h with ⟨hm1, hm12, hm23, hCm1, hCm3⟩
  have hm2 : 0 < m₂ := by linarith
  have hm3 : 0 < m₃ := by linarith
  have hC : 0 < C := by linarith
  have hm31 : 0 < m₃ - m₁ := by linarith
  have hd0 : 0 < (m₃ - m₁) * (m₂ + m₁) := by nlinarith
  have hd1 : 0 < (m₂ + m₁) * (m₃ + m₂) := by nlinarith
  have hd2 : 0 < (m₃ - m₁) * (m₃ + m₂) := by nlinarith
  have hCm1' : 0 < C - m₁ := by linarith
  have hCm3' : 0 < m₃ - C := by linarith
  have hC2' : 0 < C + m₂ := by linarith
  set O := herm2ZeroOrth m₁ m₂ m₃ C
  set M := herm2ZeroMatrix (herm2ZeroA m₁ m₂ m₃ C) (herm2ZeroB m₁ m₂ m₃ C) (herm2ZeroD m₁ m₂ m₃ C) C
  set D := Matrix.diagonal ![m₁, -m₂, m₃]
  have hMsym : Mᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, herm2ZeroMatrix]
  have hComm : (Oᵀ * O) * D = D * (Oᵀ * O) := by
    calc (Oᵀ * O) * D = Oᵀ * (O * D) := Matrix.mul_assoc _ _ _
      _ = Oᵀ * (M * O) := by rw [← hdiag]
      _ = (M * O)ᵀ * O := by rw [Matrix.transpose_mul, hMsym, Matrix.mul_assoc]
      _ = (O * D)ᵀ * O := by rw [hdiag]
      _ = D * (Oᵀ * O) := by rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hoff : ∀ i j : Fin 3, i ≠ j → (Oᵀ * O) i j = 0 := by
    intro i j hij
    have hE := congrArg (fun X => X i j) hComm
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, D] at hE
    have hne : (![m₁, -m₂, m₃] : Fin 3 → ℝ) i ≠ ![m₁, -m₂, m₃] j := by
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    have hmul : (Oᵀ * O) i j * (![m₁, -m₂, m₃] j - ![m₁, -m₂, m₃] i) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      simp [O, herm2ZeroOrth, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
      rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
          Real.mul_self_sqrt (by positivity)] <;>
      field_simp <;> ring
  · rw [hoff i j hij, Matrix.one_apply_ne hij]

/-- Smoothness (`ContDiffAt ℝ 1`) of every entry of `herm2ZeroOrth` on the valid spectral domain. -/
theorem herm2ZeroOrth_contDiffAt {q : Fin 4 → ℝ}
    (h : IsValidHerm2ZeroSpec (q 0) (q 1) (q 2) (q 3)) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun p : Fin 4 → ℝ => herm2ZeroOrth (p 0) (p 1) (p 2) (p 3) i j) q := by
  rcases h with ⟨hm1, hm12, hm23, hCm1, hCm3⟩
  have hm2 : 0 < q 1 := by linarith
  have hm3 : 0 < q 2 := by linarith
  have hC : 0 < q 3 := by linarith
  have hq20 : 0 < q 2 - q 0 := by linarith
  have hd0 : 0 < (q 2 - q 0) * (q 1 + q 0) := by nlinarith
  have hd1 : 0 < (q 1 + q 0) * (q 2 + q 1) := by nlinarith
  have hd2 : 0 < (q 2 - q 0) * (q 2 + q 1) := by nlinarith
  have hCm1' : 0 < q 3 - q 0 := by linarith
  have hCm3' : 0 < q 2 - q 3 := by linarith
  have hC2' : 0 < q 3 + q 1 := by linarith
  have c0 : ContDiffAt ℝ 1 (fun p : Fin 4 → ℝ => p 0) q := contDiffAt_apply ..
  have c1 : ContDiffAt ℝ 1 (fun p : Fin 4 → ℝ => p 1) q := contDiffAt_apply ..
  have c2 : ContDiffAt ℝ 1 (fun p : Fin 4 → ℝ => p 2) q := contDiffAt_apply ..
  have c3 : ContDiffAt ℝ 1 (fun p : Fin 4 → ℝ => p 3) q := contDiffAt_apply ..
  fin_cases i <;> fin_cases j <;> simp only [herm2ZeroOrth, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.isValue]
  · exact (((c1.mul c2).mul (c3.sub c0)).div (c3.mul ((c2.sub c0).mul (c1.add c0)))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))
  · exact ((((c0.mul c2).mul (c3.add c1)).div (c3.mul ((c1.add c0).mul (c2.add c1)))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))).neg
  · exact (((c0.mul c1).mul (c2.sub c3)).div (c3.mul ((c2.sub c0).mul (c2.add c1)))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))
  · exact ((c0.mul (c3.sub c0)).div ((c2.sub c0).mul (c1.add c0))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))
  · exact ((c1.mul (c3.add c1)).div ((c1.add c0).mul (c2.add c1))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))
  · exact ((c2.mul (c2.sub c3)).div ((c2.sub c0).mul (c2.add c1))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))
  · exact ((((c0.mul (c2.sub c3)).mul (c3.add c1)).div (c3.mul ((c2.sub c0).mul (c1.add c0)))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))).neg
  · exact ((((c1.mul (c2.sub c3)).mul (c3.sub c0)).div (c3.mul ((c1.add c0).mul (c2.add c1)))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))).neg
  · exact (((c2.mul (c3.add c1)).mul (c3.sub c0)).div (c3.mul ((c2.sub c0).mul (c2.add c1)))
      (ne_of_gt (by positivity))).sqrt (ne_of_gt (by simp only [Pi.div_apply]; positivity))

/-! ### 2. Real-Coordinate CKM Observables from Hermitian Phase Textures -/

/-- Real part of `V_{ij} = (O_uᵀ diag(e^{i σ₁}, e^{i σ₂}, 1) O_d)_{ij}`. -/
noncomputable def ckmRe (Ou Od : Matrix (Fin 3) (Fin 3) ℝ) (σ₁ σ₂ : ℝ) (i j : Fin 3) : ℝ :=
  Ou 0 i * Od 0 j * Real.cos σ₁ + Ou 1 i * Od 1 j * Real.cos σ₂ + Ou 2 i * Od 2 j

/-- Imaginary part of `V_{ij} = (O_uᵀ diag(e^{i σ₁}, e^{i σ₂}, 1) O_d)_{ij}`. -/
noncomputable def ckmIm (Ou Od : Matrix (Fin 3) (Fin 3) ℝ) (σ₁ σ₂ : ℝ) (i j : Fin 3) : ℝ :=
  Ou 0 i * Od 0 j * Real.sin σ₁ + Ou 1 i * Od 1 j * Real.sin σ₂

/-- Squared CKM modulus `|V_{ij}|²`. -/
noncomputable def ckmModSq (Ou Od : Matrix (Fin 3) (Fin 3) ℝ) (σ₁ σ₂ : ℝ) (i j : Fin 3) : ℝ :=
  ckmRe Ou Od σ₁ σ₂ i j ^ 2 + ckmIm Ou Od σ₁ σ₂ i j ^ 2

/-- Jarlskog CP invariant `J_CP = Im(V_{us} V_{cb} V_{ub}* V_{cs}*)`. -/
noncomputable def ckmJCP (Ou Od : Matrix (Fin 3) (Fin 3) ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  let r01 := ckmRe Ou Od σ₁ σ₂ 0 1; let i01 := ckmIm Ou Od σ₁ σ₂ 0 1
  let r12 := ckmRe Ou Od σ₁ σ₂ 1 2; let i12 := ckmIm Ou Od σ₁ σ₂ 1 2
  let r02 := ckmRe Ou Od σ₁ σ₂ 0 2; let i02 := ckmIm Ou Od σ₁ σ₂ 0 2
  let r11 := ckmRe Ou Od σ₁ σ₂ 1 1; let i11 := ckmIm Ou Od σ₁ σ₂ 1 1
  (r01 * r12 - i01 * i12) * (-r02 * i11 - i02 * r11) +
  (r01 * i12 + i01 * r12) * (r02 * r11 - i02 * i11)

/-- Complex CKM matrix `V = O_uᵀ diag(e^{i σ₁}, e^{i σ₂}, 1) O_d` from Hermitian textures. -/
noncomputable def hermCKMMatrix (Ou Od : Matrix (Fin 3) (Fin 3) ℝ) (σ₁ σ₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (Ou.map Complex.ofReal).transpose *
    Matrix.diagonal ![Complex.exp (Complex.I * σ₁), Complex.exp (Complex.I * σ₂), 1] *
    Od.map Complex.ofReal

/-- **Exact Bridge to Complex CKM Matrix:** `ckmRe`, `ckmIm`, `ckmModSq`, and `ckmJCP` equal the
real part, imaginary part, squared norm, and Jarlskog invariant of `hermCKMMatrix Ou Od σ₁ σ₂`. -/
theorem ckmEntry_eq_re_im (Ou Od : Matrix (Fin 3) (Fin 3) ℝ) (σ₁ σ₂ : ℝ) :
    (∀ i j, (hermCKMMatrix Ou Od σ₁ σ₂ i j).re = ckmRe Ou Od σ₁ σ₂ i j ∧
      (hermCKMMatrix Ou Od σ₁ σ₂ i j).im = ckmIm Ou Od σ₁ σ₂ i j ∧
      Complex.normSq (hermCKMMatrix Ou Od σ₁ σ₂ i j) = ckmModSq Ou Od σ₁ σ₂ i j) ∧
    (hermCKMMatrix Ou Od σ₁ σ₂ 0 1 * hermCKMMatrix Ou Od σ₁ σ₂ 1 2 *
      star (hermCKMMatrix Ou Od σ₁ σ₂ 0 2) * star (hermCKMMatrix Ou Od σ₁ σ₂ 1 1)).im =
      ckmJCP Ou Od σ₁ σ₂ := by
  have hEntry : ∀ i j,
      (hermCKMMatrix Ou Od σ₁ σ₂ i j).re = ckmRe Ou Od σ₁ σ₂ i j ∧
      (hermCKMMatrix Ou Od σ₁ σ₂ i j).im = ckmIm Ou Od σ₁ σ₂ i j := by
    intro i j
    have hV : hermCKMMatrix Ou Od σ₁ σ₂ i j =
        (Ou 0 i * Od 0 j : ℝ) * Complex.exp (Complex.I * σ₁) +
        (Ou 1 i * Od 1 j : ℝ) * Complex.exp (Complex.I * σ₂) +
        (Ou 2 i * Od 2 j : ℝ) := by
      simp [hermCKMMatrix, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [hV]
    have he1 : Complex.exp (Complex.I * (σ₁ : ℂ)) = (Real.cos σ₁ : ℂ) + (Real.sin σ₁ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : Complex.exp (Complex.I * (σ₂ : ℂ)) = (Real.cos σ₂ : ℂ) + (Real.sin σ₂ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [he1, he2]
    constructor <;> simp [ckmRe, ckmIm, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  refine ⟨fun i j => ⟨(hEntry i j).1, (hEntry i j).2, ?_⟩, ?_⟩
  · rw [Complex.normSq_apply, (hEntry i j).1, (hEntry i j).2]; simp [ckmModSq, sq]
  · simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      (hEntry 0 1).1, (hEntry 0 1).2, (hEntry 1 2).1, (hEntry 1 2).2,
      (hEntry 0 2).1, (hEntry 0 2).2, (hEntry 1 1).1, (hEntry 1 1).2, ckmJCP]
    ring

/-! ### 3. Block-Triangular Local Submersion Lemma on `Obs 10` -/

/-- Replace the trailing `r` coordinates of `p₀ : Fin (6 + r) → ℝ` with `x : Fin r → ℝ`. -/
def updateTail {r : ℕ} (p₀ : Fin (6 + r) → ℝ) (x : Fin r → ℝ) : Fin (6 + r) → ℝ :=
  fun i => if hi : i.1 < 6 then p₀ i else x ⟨i.1 - 6, by omega⟩

/-- Continuous linear map embedding `Fin r → ℝ` into the last `r` coordinates of `Fin (6 + r) → ℝ`. -/
def embedTailCLM (r : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin (6 + r) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if hi : i.1 < 6 then 0
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) ⟨i.1 - 6, by omega⟩

/-- **Block-Triangular Submersion Parameter-Count Theorem on `Obs 10`:**
If `F : (Fin (6 + r) → ℝ) → Obs 10` (`r ≤ 4`) is `C¹` on an open set `U`, preserves the 6 quark
masses on `U`, and at `p₀ ∈ U` the trailing `r × r` slice `x ↦ (F (updateTail p₀ x) (6 + j))_j`
has an invertible derivative matrix `M` (`M.det ≠ 0`), then:
- `paramsOn F U = 6 + r` and `predictionsOn F U = 4 - r`;
- `volume (F '' U) = 0` when `r < 4`, and `volume (F '' U) ≠ 0` when `r = 4`. -/
theorem obs10_params_of_triangular_slice {r : ℕ} (hr : r ≤ 4)
    (F : (Fin (6 + r) → ℝ) → Obs 10) (U : Set (Fin (6 + r) → ℝ)) (hU : IsOpen U)
    (p₀ : Fin (6 + r) → ℝ) (hp₀ : p₀ ∈ U)
    (hSmooth : ContDiffOn ℝ 1 F U)
    (hMass : ∀ p ∈ U, ∀ i : Fin 6, F p ⟨i.1, by omega⟩ = p ⟨i.1, by omega⟩)
    (M : Matrix (Fin r) (Fin r) ℝ) (hDet : M.det ≠ 0)
    (hSlice : HasFDerivAt
      (fun x : Fin r → ℝ => fun j : Fin r => F (updateTail p₀ x) ⟨6 + j.1, by omega⟩)
      (Matrix.mulVecLin M).toContinuousLinearMap
      (fun j : Fin r => p₀ ⟨6 + j.1, by omega⟩)) :
    paramsOn F U = 6 + r ∧
    predictionsOn F U = 10 - (6 + r) ∧
    (r < 4 → volume (F '' U) = 0) ∧
    (r = 4 → volume (F '' U) ≠ 0) := by
  have hLe : paramDim (F '' U) ≤ 6 + r :=
    paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => U, fun _ => F,
      fun _ => hSmooth.differentiableOn one_ne_zero, fun _ hy => Set.mem_iUnion.mpr ⟨(), hy⟩⟩
  let proj : Obs 10 →L[ℝ] Obs (6 + r) :=
    ContinuousLinearMap.pi fun i : Fin (6 + r) =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) ⟨i.1, by omega⟩
  let H : (Fin (6 + r) → ℝ) → (Fin (6 + r) → ℝ) := fun p => proj (F p)
  have hHsmooth : ContDiffAt ℝ 1 H p₀ :=
    proj.contDiff.contDiffAt.comp p₀ (hSmooth.contDiffAt (hU.mem_nhds hp₀))
  have hHstrict : HasStrictFDerivAt H (fderiv ℝ H p₀) p₀ :=
    hHsmooth.hasStrictFDerivAt one_ne_zero
  have hInj : Function.Injective (fderiv ℝ H p₀) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv6 : ∀ i : Fin 6, v ⟨i.1, by omega⟩ = 0 := by
      intro i
      let pri := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (6 + r) => ℝ) ⟨i.1, by omega⟩
      have hEq : (fun p => H p ⟨i.1, by omega⟩) =ᶠ[𝓝 p₀] (fun p => p ⟨i.1, by omega⟩) :=
        Filter.eventually_of_mem (hU.mem_nhds hp₀) fun p hp => by
          simpa [H, proj] using hMass p hp i
      have hD1 : HasFDerivAt (fun p => H p ⟨i.1, by omega⟩) (pri.comp (fderiv ℝ H p₀)) p₀ :=
        pri.hasFDerivAt.comp p₀ hHstrict.hasFDerivAt
      have hD2 : HasFDerivAt (fun p => H p ⟨i.1, by omega⟩) pri p₀ :=
        pri.hasFDerivAt.congr_of_eventuallyEq hEq
      have hEqD := hD1.unique hD2
      have := congrArg (fun L => L v) hEqD
      simpa [pri, hv] using this.symm
    let w : Fin r → ℝ := fun j => v ⟨6 + j.1, by omega⟩
    have hvEq : v = embedTailCLM r w := by
      ext i; simp only [embedTailCLM, ContinuousLinearMap.pi_apply]
      by_cases hi : i.1 < 6
      · simp only [hi, ↓reduceDIte]; exact hv6 ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte, ContinuousLinearMap.proj_apply, w]
        congr 1; ext; simp; omega
    let x₀ : Fin r → ℝ := fun j => p₀ ⟨6 + j.1, by omega⟩
    have hUpd : updateTail p₀ =
        fun x => (p₀ - embedTailCLM r x₀) + embedTailCLM r x := by
      funext x; ext i
      simp only [updateTail, Pi.add_apply, Pi.sub_apply, embedTailCLM,
        ContinuousLinearMap.pi_apply]
      by_cases hi : i.1 < 6
      · simp [hi]
      · simp only [hi, ↓reduceDIte, ContinuousLinearMap.proj_apply, x₀]
        have hidx : (⟨6 + (i.1 - 6), by omega⟩ : Fin (6 + r)) = i := by ext; simp; omega
        rw [hidx]; ring
    have hUpd0 : updateTail p₀ x₀ = p₀ := by
      ext i; simp only [updateTail, x₀]
      by_cases hi : i.1 < 6
      · simp [hi]
      · simp only [hi, ↓reduceDIte]; congr 1; ext; simp; omega
    have hUpdD : HasFDerivAt (updateTail p₀) (embedTailCLM r) x₀ := by
      rw [hUpd]
      simpa using (hasFDerivAt_const (p₀ - embedTailCLM r x₀) x₀).add (embedTailCLM r).hasFDerivAt
    let projTail : (Fin (6 + r) → ℝ) →L[ℝ] (Fin r → ℝ) :=
      ContinuousLinearMap.pi fun j : Fin r =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (6 + r) => ℝ) ⟨6 + j.1, by omega⟩
    have hComp : HasFDerivAt
        (fun x : Fin r → ℝ => fun j : Fin r => F (updateTail p₀ x) ⟨6 + j.1, by omega⟩)
        ((projTail.comp (fderiv ℝ H p₀)).comp (embedTailCLM r)) x₀ := by
      have h1 : HasFDerivAt H (fderiv ℝ H p₀) (updateTail p₀ x₀) := by
        rw [hUpd0]; exact hHstrict.hasFDerivAt
      have h2 := projTail.hasFDerivAt.comp x₀ (h1.comp x₀ hUpdD)
      simpa [projTail, H, proj, ContinuousLinearMap.comp_assoc] using h2
    have hEqM := hComp.unique hSlice
    have hMw : M.mulVec w = 0 := by
      have hApp := congrArg (fun L => L w) hEqM
      simpa [hvEq.symm, hv] using hApp.symm
    have hw0 : w = 0 := by
      have hinv := congrArg (M⁻¹ *ᵥ ·) hMw
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hDet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    rw [hvEq, hw0, map_zero]
  let eL : (Fin (6 + r) → ℝ) ≃L[ℝ] (Fin (6 + r) → ℝ) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ H p₀).toLinearMap hInj).toContinuousLinearEquiv
  have hHstrict' : HasStrictFDerivAt H (eL : (Fin (6 + r) → ℝ) →L[ℝ] (Fin (6 + r) → ℝ)) p₀ := by
    convert hHstrict using 1; ext v; rfl
  have hNhds : H '' U ∈ 𝓝 (H p₀) := by
    rw [← hHstrict'.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hU.mem_nhds hp₀)
  have hGe : 6 + r ≤ paramDim (F '' U) := by
    have hSub : paramDim (H '' U) ≤ paramDim (F '' U) := by
      have hEqImg : H '' U = proj '' (F '' U) := by ext y; simp [H, Set.image_image]
      rw [hEqImg]
      exact paramDim_image_le (F '' U) proj.differentiable
    have hFull : paramDim (H '' U) = 6 + r := paramDim_eq_of_mem_nhds hNhds
    omega
  have hDim : paramDim (F '' U) = 6 + r := le_antisymm hLe hGe
  refine ⟨hDim, by simp [predictionsOn, paramsOn, hDim], fun hlt => ?_, fun heq => ?_⟩
  · exact volume_eq_zero_of_paramDim_lt (by rw [hDim]; omega)
  · subst heq
    have hProjId : proj = ContinuousLinearMap.id ℝ (Obs 10) := by ext x i; simp [proj]
    have hFNhds : F '' U ∈ 𝓝 (F p₀) := by simpa [H, hProjId] using hNhds
    exact (Measure.measure_pos_of_mem_nhds (μ := volume) hFNhds).ne'

end EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam
