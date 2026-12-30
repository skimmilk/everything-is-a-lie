/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.TwistedTorusConnection

/-!
# Genuinely Non-Abelian, Non-Constant-Curvature Smooth Twisted Connections on `T⁴`

This module constructs explicit smooth (`C²`), spatially varying, genuinely non-abelian
perturbations `A = A_const + a` of the constant-curvature `'t Hooft` connections on `T⁴`:

1. **`nonAbelianPSU3Connection : SmoothTwistedSUNConnection 3 t4UnitFluxTensor`:**
   Uses a spatially varying `𝔰𝔲(2) ⊕ 0 ⊂ 𝔰𝔲(3)` perturbation commuting with `thooftTransition 3`,
   proving `[A_1, A_2] ≠ 0`, `[F_{01}, F_{23}] ≠ 0`, and `F_{01}(0) ≠ F_{01}(e₀/2)`.
2. **`nonAbelianPSO6Connection : SmoothTwistedPSO4kPlus2Connection 1 t4UnitFluxTensor`:**
   Uses a spatially varying `𝔰𝔲(2) ⊂ 𝔲(2) ⊂ 𝔰𝔬(6)` perturbation commuting with uniform block
   rotations `pso4kPlus2Transition 1`, proving `[A_1, A_2] ≠ 0` and `F_{01}(0) ≠ F_{01}(e₀/2)`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. Genuinely Non-Abelian, Non-Constant-Curvature `PSU(3)` Connection on `T⁴` -/

/-- Embedded `su(2)` generator `i σ₁ ⊕ 0 ∈ 𝔰𝔲(3)` commuting with `fundCocharacter 3`. -/
def su3Gen1 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, I, 0; I, 0, 0; 0, 0, 0]

/-- Embedded `su(2)` generator `i σ₂ ⊕ 0 ∈ 𝔰𝔲(3)` commuting with `fundCocharacter 3`. -/
def su3Gen2 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- Embedded `su(2)` generator `i σ₃ ⊕ 0 ∈ 𝔰𝔲(3)` commuting with `fundCocharacter 3`. -/
def su3Gen3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![I, 0, 0; 0, -I, 0; 0, 0, 0]

private lemma su3Gen_conj_thooft (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : ∀ i j : Fin 3, (i = 2 ∨ j = 2) → M i j = 0) :
    thooftTransition 3 n μ x * M * thooftTransitionInv 3 n μ x = M := by
  rw [thooftTransition_eq_diagonal, thooftTransitionInv_eq_diagonal]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have h0 : fundCocharacterDiag 3 ⟨0, by omega⟩ = 1 := rfl
  have h1 : fundCocharacterDiag 3 ⟨1, by omega⟩ = 1 := rfl
  fin_cases i <;> fin_cases j
  · simp only [h0, Int.cast_one, mul_one]
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp only [h0, h1, Int.cast_one, mul_one]
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp [hM 0 2 (Or.inr rfl)]
  · simp only [h0, h1, Int.cast_one, mul_one]
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp only [h1, Int.cast_one, mul_one]
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp [hM 1 2 (Or.inr rfl)]
  · simp [hM 2 0 (Or.inl rfl)]
  · simp [hM 2 1 (Or.inl rfl)]
  · simp [hM 2 2 (Or.inl rfl)]

/-- Spatially varying, periodic, non-abelian `𝔰𝔲(3)` perturbation `a_ν(x)` supported in the
top-left `2 × 2` block (commuting with `thooftTransition 3`). -/
def psu3Perturb (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  match ν with
  | 0 => 0
  | 1 => ((Real.sin (2 * π * x 0) : ℝ) : ℂ) • su3Gen1
  | 2 => ((Real.cos (2 * π * x 3) : ℝ) : ℂ) • su3Gen2
  | 3 => ((Real.sin (2 * π * x 2) : ℝ) : ℂ) • su3Gen3

private lemma contDiff_psu3Perturb (ν : Fin 4) : ContDiff ℝ 2 (psu3Perturb ν) := by
  have hsin : ∀ ρ : Fin 4, ContDiff ℝ 2 (fun x : Fin 4 → ℝ =>
      ((Real.sin (2 * π * x ρ) : ℝ) : ℂ)) := fun ρ =>
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ ρ)))
  have hcos : ∀ ρ : Fin 4, ContDiff ℝ 2 (fun x : Fin 4 → ℝ =>
      ((Real.cos (2 * π * x ρ) : ℝ) : ℂ)) := fun ρ =>
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ ρ)))
  fin_cases ν
  · exact contDiff_const
  · exact (hsin 0).smul contDiff_const
  · exact (hcos 3).smul contDiff_const
  · exact (hsin 2).smul contDiff_const

/-- Explicit genuinely non-abelian, non-constant-curvature smooth `PSU(3)` connection on `T⁴`
with unit `'t Hooft` flux `t4UnitFluxTensor`. -/
def nonAbelianPSU3Connection : SmoothTwistedSUNConnection 3 t4UnitFluxTensor where
  A ν x := (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A ν x + psu3Perturb ν x
  smooth ν := ((constTHooftConnection (by omega) t4UnitFluxTensor).smooth ν).add
    (contDiff_psu3Perturb ν)
  skewHerm ν x := by
    rw [Matrix.conjTranspose_add, (constTHooftConnection (by omega) t4UnitFluxTensor).skewHerm]
    have hp : (psu3Perturb ν x)ᴴ = -psu3Perturb ν x := by
      have h1 : su3Gen1ᴴ = -su3Gen1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [su3Gen1, Matrix.conjTranspose_apply]
      have h2 : su3Gen2ᴴ = -su3Gen2 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [su3Gen2, Matrix.conjTranspose_apply]
      have h3 : su3Gen3ᴴ = -su3Gen3 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [su3Gen3, Matrix.conjTranspose_apply]
      fin_cases ν <;>
        simp only [psu3Perturb, Matrix.conjTranspose_zero, neg_zero, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal, h1, h2, h3, smul_neg]
    rw [hp, neg_add]
  traceless ν x := by
    rw [Matrix.trace_add, (constTHooftConnection (by omega) t4UnitFluxTensor).traceless, zero_add]
    fin_cases ν <;>
      simp [psu3Perturb, su3Gen1, su3Gen2, su3Gen3, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  twisted_bc μ ν x := by
    rw [(constTHooftConnection (by omega) t4UnitFluxTensor).twisted_bc μ ν x,
      Matrix.mul_add, Matrix.add_mul]
    have hper : psu3Perturb ν (shiftCoord x μ) = psu3Perturb ν x := by
      have hsin_per : ∀ ρ : Fin 4, Real.sin (2 * π * shiftCoord x μ ρ) = Real.sin (2 * π * x ρ) := by
        intro ρ; by_cases h : ρ = μ
        · subst h; simp only [shiftCoord, Function.update_self, mul_add, mul_one, Real.sin_add_two_pi]
        · simp [shiftCoord, Function.update_of_ne h]
      have hcos_per : ∀ ρ : Fin 4, Real.cos (2 * π * shiftCoord x μ ρ) = Real.cos (2 * π * x ρ) := by
        intro ρ; by_cases h : ρ = μ
        · subst h; simp only [shiftCoord, Function.update_self, mul_add, mul_one, Real.cos_add_two_pi]
        · simp [shiftCoord, Function.update_of_ne h]
      fin_cases ν <;> simp [psu3Perturb, hsin_per, hcos_per]
    have hconj : thooftTransition 3 t4UnitFluxTensor μ x * psu3Perturb ν x *
        thooftTransitionInv 3 t4UnitFluxTensor μ x = psu3Perturb ν x := by
      refine su3Gen_conj_thooft t4UnitFluxTensor μ x _ fun i j hij => ?_
      fin_cases ν <;> rcases hij with rfl | rfl <;>
        (try fin_cases j) <;> (try fin_cases i) <;>
        simp [psu3Perturb, su3Gen1, su3Gen2, su3Gen3]
    rw [hper, hconj]; abel

/-- Witness that `nonAbelianPSU3Connection` is genuinely non-abelian (`[A_1, A_2] ≠ 0`), has
non-commuting curvature both at the same point and at distinct points (`x0 ≠ x1`), and has
genuinely non-constant curvature (`F_{01}(0) ≠ F_{01}(e₀/2)`). -/
theorem nonAbelianPSU3Connection_nontrivial :
    let A := nonAbelianPSU3Connection.A
    let x1 : Fin 4 → ℝ := ![1 / 4, 0, 0, 0]
    let x0 : Fin 4 → ℝ := 0
    let x2 : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]
    (A 1 x1 * A 2 x1 - A 2 x1 * A 1 x1 ≠ 0) ∧
    (ymCurvature A 0 1 x0 * ymCurvature A 2 3 x0 ≠
      ymCurvature A 2 3 x0 * ymCurvature A 0 1 x0) ∧
    (x0 ≠ x1 ∧ ymCurvature A 0 1 x0 * ymCurvature A 2 3 x1 ≠
      ymCurvature A 2 3 x1 * ymCurvature A 0 1 x0) ∧
    (ymCurvature A 0 1 x0 ≠ ymCurvature A 0 1 x2) := by
  intro A x1 x0 x2
  have hsin_pi2 : Real.sin (2 * π * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos_0 : Real.cos (2 * π * (0 : ℝ)) = 1 := by simp
  have hcos_pi : Real.cos (2 * π * (1 / 2 : ℝ)) = -1 := by
    rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi]
  have hpd_sin : ∀ (ρ : Fin 4) (M : Matrix (Fin 3) (Fin 3) ℂ) (α : Fin 4) (x : Fin 4 → ℝ),
      partialDeriv4 (fun y => ((Real.sin (2 * π * y ρ) : ℝ) : ℂ) • M) α x =
        if α = ρ then ((2 * π * Real.cos (2 * π * x ρ) : ℝ) : ℂ) • M else 0 := by
    intro ρ M α x
    have hcd : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => ((Real.sin (2 * π * y ρ) : ℝ) : ℂ) • M) :=
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_apply ℝ ℝ ρ)))).smul contDiff_const
    rw [partialDeriv4_eq_coordDeriv (hcd.differentiable (by norm_num) x) α]
    ext i j
    unfold coordDeriv
    by_cases h : α = ρ
    · subst h
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Function.update_self]
      have hlin : HasDerivAt (fun t : ℝ => 2 * π * (x α + t)) (2 * π) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x α)).const_mul (2 * π)
      have h1 : HasDerivAt (fun t : ℝ => Real.sin (2 * π * (x α + t)))
          (Real.cos (2 * π * (x α + 0)) * (2 * π)) 0 :=
        hlin.sin
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const (M i j)
      change deriv (fun y => (Complex.ofRealCLM ∘ fun t => Real.sin (2 * π * (x α + t))) y * M i j) 0 = _
      rw [h2.deriv]; simp [mul_comm, mul_left_comm]
    · simp only [h, ↓reduceIte, Matrix.zero_apply, Matrix.smul_apply,
        Function.update_of_ne (Ne.symm h), deriv_const]
  have hpd_cos : ∀ (ρ : Fin 4) (M : Matrix (Fin 3) (Fin 3) ℂ) (α : Fin 4) (x : Fin 4 → ℝ),
      partialDeriv4 (fun y => ((Real.cos (2 * π * y ρ) : ℝ) : ℂ) • M) α x =
        if α = ρ then ((-(2 * π * Real.sin (2 * π * x ρ)) : ℝ) : ℂ) • M else 0 := by
    intro ρ M α x
    have hcd : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => ((Real.cos (2 * π * y ρ) : ℝ) : ℂ) • M) :=
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
        (contDiff_const.mul (contDiff_apply ℝ ℝ ρ)))).smul contDiff_const
    rw [partialDeriv4_eq_coordDeriv (hcd.differentiable (by norm_num) x) α]
    ext i j
    unfold coordDeriv
    by_cases h : α = ρ
    · subst h
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Function.update_self]
      have hlin : HasDerivAt (fun t : ℝ => 2 * π * (x α + t)) (2 * π) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x α)).const_mul (2 * π)
      have h1 : HasDerivAt (fun t : ℝ => Real.cos (2 * π * (x α + t)))
          (-Real.sin (2 * π * (x α + 0)) * (2 * π)) 0 :=
        hlin.cos
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const (M i j)
      change deriv (fun y => (Complex.ofRealCLM ∘ fun t => Real.cos (2 * π * (x α + t))) y * M i j) 0 = _
      rw [h2.deriv]; simp [mul_comm, mul_left_comm]
    · simp only [h, ↓reduceIte, Matrix.zero_apply, Matrix.smul_apply,
        Function.update_of_ne (Ne.symm h), deriv_const]
  have hF01 : ∀ x : Fin 4 → ℝ, ymCurvature A 0 1 x =
      I • thooftCurvature 3 t4UnitFluxTensor 0 1 x +
        ((2 * π * Real.cos (2 * π * x 0) : ℝ) : ℂ) • su3Gen1 := by
    intro x
    have hc := ymCurvature_constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor 0 1 x
    have hA0 : A 0 = (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 0 := by
      funext y; simp [A, nonAbelianPSU3Connection, psu3Perturb]
    have hcomm0 : (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 0 x *
        psu3Perturb 1 x = psu3Perturb 1 x *
        (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 0 x := by
      ext i j
      simp only [constTHooftConnection, thooftPotential, fundCocharacter, psu3Perturb, su3Gen1]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, fundCocharacterDiag] <;> ring
    unfold ymCurvature at hc ⊢
    rw [hA0, show A 1 = fun y => (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 1 y +
        psu3Perturb 1 y from rfl,
      partialDeriv4_add ((constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).smooth 1 |>.differentiable
        (by norm_num) x) ((contDiff_psu3Perturb 1).differentiable (by norm_num) x) 0,
      Matrix.mul_add, Matrix.add_mul, hcomm0]
    have hpd1 : partialDeriv4 (psu3Perturb 1) 0 x =
        ((2 * π * Real.cos (2 * π * x 0) : ℝ) : ℂ) • su3Gen1 := by
      change partialDeriv4 (fun y => ((Real.sin (2 * π * y 0) : ℝ) : ℂ) • su3Gen1) 0 x = _
      simpa only [↓reduceIte] using hpd_sin 0 su3Gen1 0 x
    rw [hpd1, ← hc]; abel
  have hF23_at : ∀ x : Fin 4 → ℝ, x 2 = 0 → x 3 = 0 → ymCurvature A 2 3 x =
      I • thooftCurvature 3 t4UnitFluxTensor 2 3 x + ((2 * π : ℝ) : ℂ) • su3Gen3 := by
    intro x hx2 hx3
    have hc := ymCurvature_constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor 2 3 x
    have h2_const : (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 2 x = 0 := by
      simp [constTHooftConnection, thooftPotential, Fin.sum_univ_four, t4UnitFluxTensor, hx3]
    have h3_const : (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 3 x = 0 := by
      simp [constTHooftConnection, thooftPotential, Fin.sum_univ_four, t4UnitFluxTensor, hx2]
    have hp3_0 : psu3Perturb 3 x = 0 := by simp [psu3Perturb, hx2]
    unfold ymCurvature at hc ⊢
    change partialDeriv4 (fun y => (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 3 y +
        psu3Perturb 3 y) 2 x -
      partialDeriv4 (fun y => (constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 2 y +
        psu3Perturb 2 y) 3 x +
      (((constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 2 x + psu3Perturb 2 x) *
        ((constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 3 x + psu3Perturb 3 x) -
       ((constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 3 x + psu3Perturb 3 x) *
        ((constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).A 2 x + psu3Perturb 2 x)) = _
    rw [partialDeriv4_add ((constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).smooth 3 |>.differentiable
        (by norm_num) x) ((contDiff_psu3Perturb 3).differentiable (by norm_num) x) 2,
      partialDeriv4_add ((constTHooftConnection (by omega : 1 ≤ 3) t4UnitFluxTensor).smooth 2 |>.differentiable
        (by norm_num) x) ((contDiff_psu3Perturb 2).differentiable (by norm_num) x) 3,
      h2_const, h3_const, hp3_0]
    have hpd3 : partialDeriv4 (psu3Perturb 3) 2 x = ((2 * π : ℝ) : ℂ) • su3Gen3 := by
      change partialDeriv4 (fun y => ((Real.sin (2 * π * y 2) : ℝ) : ℂ) • su3Gen3) 2 x = _
      simpa only [↓reduceIte, hx2, mul_zero, Real.cos_zero, mul_one] using hpd_sin 2 su3Gen3 2 x
    have hpd2 : partialDeriv4 (psu3Perturb 2) 3 x = 0 := by
      change partialDeriv4 (fun y => ((Real.cos (2 * π * y 3) : ℝ) : ℂ) • su3Gen2) 3 x = _
      simpa only [↓reduceIte, hx3, mul_zero, Real.sin_zero, mul_zero, neg_zero,
        Complex.ofReal_zero, zero_smul] using hpd_cos 3 su3Gen2 3 x
    rw [hpd3, hpd2, ← hc, h2_const, h3_const]; simp only [add_zero, zero_add, mul_zero, zero_mul,
      sub_zero]; abel
  have hF23_eq : ymCurvature A 2 3 x1 = ymCurvature A 2 3 x0 := by
    rw [hF23_at x1 rfl rfl, hF23_at x0 rfl rfl, thooftCurvature_eq_const, thooftCurvature_eq_const]
  have hnc0 : ymCurvature A 0 1 x0 * ymCurvature A 2 3 x0 ≠
      ymCurvature A 2 3 x0 * ymCurvature A 0 1 x0 := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) (sub_eq_zero.mpr heq)
    rw [hF01 x0, hF23_at x0 rfl rfl] at h01
    simp only [thooftCurvature_eq_const, fundCocharacter, fundCocharacterDiag, t4UnitFluxTensor,
      su3Gen1, su3Gen3, x0, Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Fin.sum_univ_three, Pi.zero_apply, mul_zero,
      Real.cos_zero, mul_one, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h01
    norm_num at h01
    have hre := congrArg Complex.re h01
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre
    nlinarith [Real.pi_pos]
  refine ⟨?_, hnc0, ⟨?_, by rwa [hF23_eq]⟩, ?_⟩
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) heq
    simp only [A, nonAbelianPSU3Connection, constTHooftConnection, thooftPotential,
      fundCocharacter, psu3Perturb, su3Gen1, su3Gen2, x1, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, hsin_pi2, hcos_0, t4UnitFluxTensor, fundCocharacterDiag,
      Matrix.diagonal_apply] at h00
    norm_num at h00
    have him := congrArg Complex.im h00
    norm_num at him
  · intro h01; have h := congrFun h01 0; simp [x0, x1] at h
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) heq
    rw [hF01 x0, hF01 x2] at h01
    simp only [thooftCurvature_eq_const, fundCocharacter, su3Gen1, x0, x2, Pi.zero_apply,
      Matrix.cons_val_zero, mul_zero, Real.cos_zero, hcos_pi, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_one,
      Fin.isValue] at h01
    norm_num at h01
    have him := congrArg Complex.im h01
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at him
    linarith [Real.pi_pos]

/-! ### 2. Genuinely Non-Abelian, Non-Constant-Curvature `PSO(6)` Connection on `T⁴` -/

/-- Real `𝔰𝔬(6)` generator `[[0, I₂], [-I₂, 0]] ⊕ 0` commuting with uniform block rotations. -/
def so6Gen1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     -1, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

/-- Real `𝔰𝔬(6)` generator `[[0, J], [J, 0]] ⊕ 0` commuting with uniform block rotations. -/
def so6Gen2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, -1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

/-- Real `𝔰𝔬(6)` generator `[[J, 0], [0, -J]] ⊕ 0` commuting with uniform block rotations. -/
def so6Gen3 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

private lemma so6Gen_comm_uniform_rot (θ : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (hM : M = so6Gen1 ∨ M = so6Gen2 ∨ M = so6Gen3) :
    soBlockRot (le_refl 6) (fun _ : Fin 3 => θ) * M =
      M * soBlockRot (le_refl 6) (fun _ : Fin 3 => θ) := by
  rcases hM with rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [soBlockRot, mkBlockDiag, so2Rot, so6Gen1, so6Gen2, so6Gen3,
        Matrix.mul_apply, Fin.sum_univ_six])

/-- Spatially varying, periodic, non-abelian `𝔰𝔬(6)` perturbation commuting with `pso4kPlus2Transition 1`. -/
def pso6Perturb (ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  match ν with
  | 0 => 0
  | 1 => Real.sin (2 * π * x 0) • so6Gen1
  | 2 => Real.cos (2 * π * x 3) • so6Gen2
  | 3 => Real.sin (2 * π * x 2) • so6Gen3

private lemma contDiff_pso6Perturb (ν : Fin 4) : ContDiff ℝ 2 (pso6Perturb ν) := by
  have hsin : ∀ ρ : Fin 4, ContDiff ℝ 2 (fun x : Fin 4 → ℝ => Real.sin (2 * π * x ρ)) := fun ρ =>
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ ρ))
  have hcos : ∀ ρ : Fin 4, ContDiff ℝ 2 (fun x : Fin 4 → ℝ => Real.cos (2 * π * x ρ)) := fun ρ =>
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ ρ))
  fin_cases ν
  · exact contDiff_const
  · exact (hsin 0).smul contDiff_const
  · exact (hcos 3).smul contDiff_const
  · exact (hsin 2).smul contDiff_const

/-- Explicit genuinely non-abelian, non-constant-curvature smooth `PSO(6)` connection on `T⁴`
with unit `'t Hooft` flux `t4UnitFluxTensor`. -/
def nonAbelianPSO6Connection : SmoothTwistedPSO4kPlus2Connection 1 t4UnitFluxTensor where
  A ν x := (constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A ν x +
    pso6Perturb ν x
  smooth ν := ((constSOCartanConnection (le_refl 6)
    (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).smooth ν).add (contDiff_pso6Perturb ν)
  skewSymm ν x := by
    rw [Matrix.transpose_add,
      (constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).skewSymm]
    have hp : (pso6Perturb ν x)ᵀ = -pso6Perturb ν x := by
      fin_cases ν <;> ext i j <;>
        (fin_cases i <;> fin_cases j <;>
          simp [pso6Perturb, so6Gen1, so6Gen2, so6Gen3])
    rw [hp, neg_add]
  twisted_bc μ ν x := by
    rw [(constSOCartanConnection (le_refl 6)
      (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).twisted_bc μ ν x, Matrix.mul_add, Matrix.add_mul]
    have hper : pso6Perturb ν (shiftCoord x μ) = pso6Perturb ν x := by
      have hsin_per : ∀ ρ : Fin 4, Real.sin (2 * π * shiftCoord x μ ρ) = Real.sin (2 * π * x ρ) := by
        intro ρ; by_cases h : ρ = μ
        · subst h; simp only [shiftCoord, Function.update_self, mul_add, mul_one, Real.sin_add_two_pi]
        · simp [shiftCoord, Function.update_of_ne h]
      have hcos_per : ∀ ρ : Fin 4, Real.cos (2 * π * shiftCoord x μ ρ) = Real.cos (2 * π * x ρ) := by
        intro ρ; by_cases h : ρ = μ
        · subst h; simp only [shiftCoord, Function.update_self, mul_add, mul_one, Real.cos_add_two_pi]
        · simp [shiftCoord, Function.update_of_ne h]
      fin_cases ν <;> simp [pso6Perturb, hsin_per, hcos_per]
    have hconj : soCartanTransition (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) μ x *
        pso6Perturb ν x *
        soCartanTransitionInv (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) μ x =
        pso6Perturb ν x := by
      let θ : ℝ := (1 / 2 : ℝ) * ∑ ρ : Fin 4, π * (t4UnitFluxTensor.val μ ρ : ℝ) * x ρ
      have hrot : soCartanTransition (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) μ x =
          soBlockRot (le_refl 6) (fun _ : Fin 3 => θ) := soCartanTransition_eq_rot _ _ μ x
      have hcomm : soCartanTransition (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) μ x *
          pso6Perturb ν x =
          pso6Perturb ν x *
            soCartanTransition (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) μ x := by
        rw [hrot]
        fin_cases ν
        · simp [pso6Perturb]
        · simp only [pso6Perturb, Matrix.mul_smul, Matrix.smul_mul]
          rw [so6Gen_comm_uniform_rot θ so6Gen1 (Or.inl rfl)]
        · simp only [pso6Perturb, Matrix.mul_smul, Matrix.smul_mul]
          rw [so6Gen_comm_uniform_rot θ so6Gen2 (Or.inr (Or.inl rfl))]
        · simp only [pso6Perturb, Matrix.mul_smul, Matrix.smul_mul]
          rw [so6Gen_comm_uniform_rot θ so6Gen3 (Or.inr (Or.inr rfl))]
      rw [hcomm, Matrix.mul_assoc, soCartanTransition_mul_inv, Matrix.mul_one]
    rw [hper, hconj]; abel

/-- Witness that `nonAbelianPSO6Connection` is genuinely non-abelian (`[A_1, A_2] ≠ 0`), has
non-commuting curvature both at the same point and at distinct points (`x0 ≠ x1`), and has
non-constant curvature (`F_{01}(0) ≠ F_{01}(e₀/2)`). -/
theorem nonAbelianPSO6Connection_nontrivial :
    let A := nonAbelianPSO6Connection.A
    let x1 : Fin 4 → ℝ := ![1 / 4, 0, 0, 0]
    let x0 : Fin 4 → ℝ := 0
    let x2 : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]
    (A 1 x1 * A 2 x1 - A 2 x1 * A 1 x1 ≠ 0) ∧
    (ymCurvature A 0 1 x0 * ymCurvature A 2 3 x0 ≠
      ymCurvature A 2 3 x0 * ymCurvature A 0 1 x0) ∧
    (x0 ≠ x1 ∧ ymCurvature A 0 1 x0 * ymCurvature A 2 3 x1 ≠
      ymCurvature A 2 3 x1 * ymCurvature A 0 1 x0) ∧
    (ymCurvature A 0 1 x0 ≠ ymCurvature A 0 1 x2) := by
  intro A x1 x0 x2
  have hsin_pi2 : Real.sin (2 * π * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos_0 : Real.cos (2 * π * (0 : ℝ)) = 1 := by simp
  have hcos_pi : Real.cos (2 * π * (1 / 2 : ℝ)) = -1 := by
    rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi]
  have hskew : ∀ a μ ν, pso4kPlus2FluxPhi 1 t4UnitFluxTensor a ν μ =
      -pso4kPlus2FluxPhi 1 t4UnitFluxTensor a μ ν := fun _ μ ν => by
    unfold pso4kPlus2FluxPhi; rw [t4UnitFluxTensor.skew]; push_cast; ring
  have hcomm_so : ∀ c : ℝ,
      soCartanElem (le_refl 6) (fun _ : Fin 3 => c) * so6Gen1 =
        so6Gen1 * soCartanElem (le_refl 6) (fun _ : Fin 3 => c) := fun c => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [soCartanElem_eq_mkBlockDiag, mkBlockDiag, so2Gen, so6Gen1,
        Matrix.mul_apply, Fin.sum_univ_six]
  have hpd_sin : ∀ (ρ : Fin 4) (M : Matrix (Fin 6) (Fin 6) ℝ) (α : Fin 4) (x : Fin 4 → ℝ),
      partialDeriv4 (fun y => Real.sin (2 * π * y ρ) • M) α x =
        if α = ρ then (2 * π * Real.cos (2 * π * x ρ)) • M else 0 := by
    intro ρ M α x
    have hcd : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => Real.sin (2 * π * y ρ) • M) :=
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ ρ))).smul contDiff_const
    rw [partialDeriv4_eq_coordDerivReal (hcd.differentiable (by norm_num) x) α]
    ext i j; unfold coordDerivReal
    by_cases h : α = ρ
    · subst h; simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Function.update_self]
      have hlin : HasDerivAt (fun t : ℝ => 2 * π * (x α + t)) (2 * π) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x α)).const_mul (2 * π)
      have h1 : HasDerivAt (fun t : ℝ => Real.sin (2 * π * (x α + t)) * M i j)
          (Real.cos (2 * π * (x α + 0)) * (2 * π) * M i j) 0 :=
        hlin.sin.mul_const (M i j)
      rw [h1.deriv]; simp [mul_comm, mul_left_comm]
    · simp only [h, ↓reduceIte, Matrix.zero_apply, Matrix.smul_apply,
        Function.update_of_ne (Ne.symm h), deriv_const]
  have hpd_cos : ∀ (ρ : Fin 4) (M : Matrix (Fin 6) (Fin 6) ℝ) (α : Fin 4) (x : Fin 4 → ℝ),
      partialDeriv4 (fun y => Real.cos (2 * π * y ρ) • M) α x =
        if α = ρ then (-(2 * π * Real.sin (2 * π * x ρ))) • M else 0 := by
    intro ρ M α x
    have hcd : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => Real.cos (2 * π * y ρ) • M) :=
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ ρ))).smul contDiff_const
    rw [partialDeriv4_eq_coordDerivReal (hcd.differentiable (by norm_num) x) α]
    ext i j; unfold coordDerivReal
    by_cases h : α = ρ
    · subst h; simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Function.update_self]
      have hlin : HasDerivAt (fun t : ℝ => 2 * π * (x α + t)) (2 * π) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x α)).const_mul (2 * π)
      have h1 : HasDerivAt (fun t : ℝ => Real.cos (2 * π * (x α + t)) * M i j)
          (-Real.sin (2 * π * (x α + 0)) * (2 * π) * M i j) 0 :=
        hlin.cos.mul_const (M i j)
      rw [h1.deriv]; simp [mul_comm, mul_left_comm]
    · simp only [h, ↓reduceIte, Matrix.zero_apply, Matrix.smul_apply,
        Function.update_of_ne (Ne.symm h), deriv_const]
  have hF01 : ∀ x : Fin 4 → ℝ, ymCurvature A 0 1 x =
      soCartanCurvature (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) 0 1 x +
        (2 * π * Real.cos (2 * π * x 0)) • so6Gen1 := by
    intro x
    have hc := ymCurvature_constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) 0 1 x
    have hA0 : A 0 = (constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 0 := by
      funext y; simp [A, nonAbelianPSO6Connection, pso6Perturb]
    have hcomm0 : (constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 0 x *
        pso6Perturb 1 x = pso6Perturb 1 x *
        (constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 0 x := by
      simp only [constSOCartanConnection, soCartanPotential, pso6Perturb, pso4kPlus2FluxPhi,
        Matrix.smul_mul, Matrix.mul_smul]
      rw [hcomm_so, smul_comm]
    have hpd1 : partialDeriv4 (pso6Perturb 1) 0 x = (2 * π * Real.cos (2 * π * x 0)) • so6Gen1 := by
      change partialDeriv4 (fun y => Real.sin (2 * π * y 0) • so6Gen1) 0 x = _
      simpa only [↓reduceIte] using hpd_sin 0 so6Gen1 0 x
    unfold ymCurvature at hc ⊢
    rw [hA0, show A 1 = fun y => (constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 1 y + pso6Perturb 1 y from rfl,
      partialDeriv4_add ((constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).smooth 1 |>.differentiable (by norm_num) x)
        ((contDiff_pso6Perturb 1).differentiable (by norm_num) x) 0,
      Matrix.mul_add, Matrix.add_mul, hcomm0, hpd1, ← hc]
    abel
  have hF23_at : ∀ x : Fin 4 → ℝ, x 2 = 0 → x 3 = 0 → ymCurvature A 2 3 x =
      soCartanCurvature (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) 2 3 x +
        (2 * π) • so6Gen3 := by
    intro x hx2 hx3
    have hc := ymCurvature_constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) 2 3 x
    have h2_const : (constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 2 x = 0 := by
      simp [constSOCartanConnection, soCartanPotential, soCartanElem, pso4kPlus2FluxPhi,
        Fin.sum_univ_four, t4UnitFluxTensor, hx3]
    have h3_const : (constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 3 x = 0 := by
      simp [constSOCartanConnection, soCartanPotential, soCartanElem, pso4kPlus2FluxPhi,
        Fin.sum_univ_four, t4UnitFluxTensor, hx2]
    have hp3_0 : pso6Perturb 3 x = 0 := by simp [pso6Perturb, hx2]
    unfold ymCurvature at hc ⊢
    change partialDeriv4 (fun y => (constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 3 y + pso6Perturb 3 y) 2 x -
      partialDeriv4 (fun y => (constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 2 y + pso6Perturb 2 y) 3 x +
      (((constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 2 x +
          pso6Perturb 2 x) *
        ((constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 3 x +
          pso6Perturb 3 x) -
       ((constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 3 x +
          pso6Perturb 3 x) *
        ((constSOCartanConnection (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).A 2 x +
          pso6Perturb 2 x)) = _
    rw [partialDeriv4_add ((constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).smooth 3 |>.differentiable (by norm_num) x)
        ((contDiff_pso6Perturb 3).differentiable (by norm_num) x) 2,
      partialDeriv4_add ((constSOCartanConnection (le_refl 6)
        (pso4kPlus2FluxPhi 1 t4UnitFluxTensor)).smooth 2 |>.differentiable (by norm_num) x)
        ((contDiff_pso6Perturb 2).differentiable (by norm_num) x) 3,
      h2_const, h3_const, hp3_0]
    have hpd3 : partialDeriv4 (pso6Perturb 3) 2 x = (2 * π) • so6Gen3 := by
      change partialDeriv4 (fun y => Real.sin (2 * π * y 2) • so6Gen3) 2 x = _
      simpa only [↓reduceIte, hx2, mul_zero, Real.cos_zero, mul_one] using hpd_sin 2 so6Gen3 2 x
    have hpd2 : partialDeriv4 (pso6Perturb 2) 3 x = 0 := by
      change partialDeriv4 (fun y => Real.cos (2 * π * y 3) • so6Gen2) 3 x = _
      simpa only [↓reduceIte, hx3, mul_zero, Real.sin_zero, mul_zero, neg_zero,
        zero_smul] using hpd_cos 3 so6Gen2 3 x
    rw [hpd3, hpd2, ← hc, h2_const, h3_const]; simp only [add_zero, zero_add, mul_zero, zero_mul,
      sub_zero]; abel
  have hF23_eq : ymCurvature A 2 3 x1 = ymCurvature A 2 3 x0 := by
    rw [hF23_at x1 rfl rfl, hF23_at x0 rfl rfl, soCartanCurvature_eq_const _ _ hskew,
      soCartanCurvature_eq_const _ _ hskew]
  have hnc0 : ymCurvature A 0 1 x0 * ymCurvature A 2 3 x0 ≠
      ymCurvature A 2 3 x0 * ymCurvature A 0 1 x0 := by
    intro heq
    have h03 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 3) (sub_eq_zero.mpr heq)
    rw [hF01 x0, hF23_at x0 rfl rfl, soCartanCurvature_eq_const _ _ hskew,
      soCartanCurvature_eq_const _ _ hskew] at h03
    simp only [soCartanElem_eq_mkBlockDiag, mkBlockDiag, so2Gen, pso4kPlus2FluxPhi,
      t4UnitFluxTensor, so6Gen1, so6Gen3, x0, Pi.zero_apply, mul_zero, Real.cos_zero, mul_one,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue] at h03
    norm_num at h03
    nlinarith [Real.pi_pos]
  refine ⟨?_, hnc0, ⟨?_, by rwa [hF23_eq]⟩, ?_⟩
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 1) heq
    simp only [A, nonAbelianPSO6Connection, constSOCartanConnection, soCartanPotential,
      soCartanElem_eq_mkBlockDiag, mkBlockDiag, so2Gen, pso6Perturb, pso4kPlus2FluxPhi,
      so6Gen1, so6Gen2, x1, Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hsin_pi2, hcos_0,
      t4UnitFluxTensor] at h01
    norm_num at h01
  · intro h01; have h := congrFun h01 0; simp [x0, x1] at h
  · intro heq
    have h02 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 2) heq
    rw [hF01 x0, hF01 x2] at h02
    have hconst0 : soCartanCurvature (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) 0 1 x0 =
        soCartanCurvature (le_refl 6) (pso4kPlus2FluxPhi 1 t4UnitFluxTensor) 0 1 x2 := by
      rw [soCartanCurvature_eq_const _ _ hskew, soCartanCurvature_eq_const _ _ hskew]
    rw [hconst0] at h02
    simp only [x0, x2, so6Gen1, Pi.zero_apply, Matrix.cons_val_zero, mul_zero, Real.cos_zero,
      hcos_pi, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val, Fin.isValue] at h02
    linarith [Real.pi_pos]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
