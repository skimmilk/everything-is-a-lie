/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Exact `2 × 2` Matrix Derivation of Georgi–Jarlskog Texture Relations & Diagonalization Bounds

Explicitly defines the `2 × 2` complex `(1, 2)` Georgi–Jarlskog Yukawa blocks
`gjYdMat a a' b = !![0, a; a', b]` and `gjYeMat a a' b = !![0, a; a', -3 b]` and derives every
exact mass relation directly from `Matrix.trace` and `Matrix.det` of `Y† Y` via `(Y† Y).charpoly`
(bridged to unitary SVD in `charpoly_conjTranspose_mul_of_svd`):

1. `georgi_jarlskog_matrix_relations`: proves directly from the explicit `2 × 2` matrices that
   any nonnegative singular values `(y_d, y_s)` and `(y_e, y_μ)` satisfy
   `y_d² + y_s² = |a|² + |a'|² + |b|²`, `y_e² + y_μ² = |a|² + |a'|² + 9 |b|²`,
   `y_d² y_s² = |a|² |a'|² = y_e² y_μ²`, and `y_d y_s = y_e y_μ`.
2. `georgi_jarlskog_exact_texture_bounds`: derives the exact determinant invariants
   (`y_d y_s = y_e y_μ`, `det Y_d = det Y_e`), the AM–GM trace inequality
   `9 (y_d² + y_s²) ≥ y_e² + y_μ² + 16 y_e y_μ` (equality iff `|a| = |a'|`), the exact
   diagonalization upper bounds `y_μ / y_s < 2.893` (pole) / `< 2.895` (`MS̄(M_t)`) and double
   ratio `< 8.37` / `< 8.38`, and exhibits an explicit symmetric `2 × 2` matrix sharpness witness
   (`a' = a`) achieving `y_μ / y_s > 2.89` and double ratio `> 8.35`.
-/

open Matrix Polynomial
open scoped Matrix

namespace EverythingIsALie.Occam.FlavorGUTAndLEPOccam

/-- Exact `(1, 2)` Georgi–Jarlskog down-quark Yukawa block `Y_d^{(12)} = !![0, a; a', b]`. -/
def gjYdMat (a a' b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; a', b]

/-- Exact `(1, 2)` Georgi–Jarlskog charged-lepton Yukawa block `Y_e^{(12)} = !![0, a; a', -3 b]`. -/
def gjYeMat (a a' b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; a', -3 * b]

/-- Smaller exact singular value of `!![0, a; a', c]` from `A = |a|²`, `A' = |a'|²`, `C = |c|²`. -/
noncomputable def gjSingMinOfSq (A A' C : ℝ) : ℝ :=
  Real.sqrt (((A + A' + C) - Real.sqrt ((A + A' + C) ^ 2 - 4 * A * A')) / 2)

/-- Larger exact singular value of `!![0, a; a', c]` from `A = |a|²`, `A' = |a'|²`, `C = |c|²`. -/
noncomputable def gjSingMaxOfSq (A A' C : ℝ) : ℝ :=
  Real.sqrt (((A + A' + C) + Real.sqrt ((A + A' + C) ^ 2 - 4 * A * A')) / 2)

/-- Characteristic polynomial of any `2 × 2` complex matrix in terms of `trace` and `det`. -/
lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.charpoly = X ^ 2 - C M.trace * X + C M.det := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.trace_fin_two]; ring

/-- Any unitary singular-value decomposition `U * Y * V = diagonal ![y₁, y₂]` (`U† U = 1`,
`V V† = 1`) forces `(Y† Y).charpoly = (X - C (y₁²)) * (X - C (y₂²))`. -/
lemma charpoly_conjTranspose_mul_of_svd {Y U V : Matrix (Fin 2) (Fin 2) ℂ} {y₁ y₂ : ℝ}
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1)
    (hSVD : U * Y * V = Matrix.diagonal ![((y₁ : ℝ) : ℂ), ((y₂ : ℝ) : ℂ)]) :
    (Yᴴ * Y).charpoly =
      (X - C ((y₁ ^ 2 : ℝ) : ℂ)) * (X - C ((y₂ ^ 2 : ℝ) : ℂ)) := by
  have hSim : Vᴴ * (Yᴴ * Y) * V = (U * Y * V)ᴴ * (U * Y * V) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc Vᴴ * (Yᴴ * Y) * V = Vᴴ * Yᴴ * (1 * Y) * V := by simp [Matrix.mul_assoc]
      _ = Vᴴ * Yᴴ * (Uᴴ * U * Y) * V := by rw [hU]
      _ = Vᴴ * (Yᴴ * Uᴴ) * (U * Y * V) := by simp [Matrix.mul_assoc]
  have hEq : (Yᴴ * Y).charpoly = ((U * Y * V)ᴴ * (U * Y * V)).charpoly := by
    calc (Yᴴ * Y).charpoly = (V * Vᴴ * (Yᴴ * Y)).charpoly := by rw [hV, Matrix.one_mul]
      _ = (V * (Vᴴ * (Yᴴ * Y))).charpoly := by rw [Matrix.mul_assoc]
      _ = (Vᴴ * (Yᴴ * Y) * V).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((U * Y * V)ᴴ * (U * Y * V)).charpoly := by rw [hSim]
  rw [hEq, hSVD, charpoly_fin_two_eq]
  have hTr : ((Matrix.diagonal ![((y₁ : ℝ) : ℂ), ((y₂ : ℝ) : ℂ)])ᴴ *
      Matrix.diagonal ![((y₁ : ℝ) : ℂ), ((y₂ : ℝ) : ℂ)]).trace =
      ((y₁ ^ 2 : ℝ) : ℂ) + ((y₂ ^ 2 : ℝ) : ℂ) := by
    simp [Fin.sum_univ_two, sq]
  have hDet : ((Matrix.diagonal ![((y₁ : ℝ) : ℂ), ((y₂ : ℝ) : ℂ)])ᴴ *
      Matrix.diagonal ![((y₁ : ℝ) : ℂ), ((y₂ : ℝ) : ℂ)]).det =
      ((y₁ ^ 2 : ℝ) : ℂ) * ((y₂ ^ 2 : ℝ) : ℂ) := by
    simp [sq]
  rw [hTr, hDet, map_add, map_mul]; ring

private lemma trace_det_of_charpoly_eq {M : Matrix (Fin 2) (Fin 2) ℂ} {μ₁ μ₂ : ℂ}
    (h : M.charpoly = (X - C μ₁) * (X - C μ₂)) :
    M.trace = μ₁ + μ₂ ∧ M.det = μ₁ * μ₂ := by
  rw [charpoly_fin_two_eq] at h
  have h1 := congrArg (fun p => p.coeff 1) h
  have h0 := congrArg (fun p => p.coeff 0) h
  simp [Polynomial.coeff_X, Polynomial.coeff_C, sub_eq_add_neg, add_mul, mul_add] at h1 h0
  exact ⟨by linear_combination -h1, by linear_combination h0⟩

/-- Exact `trace` and `det` of `Y† Y` for any `2 × 2` block `Y = !![0, a; a', c]`. -/
lemma gjBlock_trace_det (a a' c : ℂ) :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; a', c]
    (Yᴴ * Y).trace = ((Complex.normSq a + Complex.normSq a' + Complex.normSq c : ℝ) : ℂ) ∧
    (Yᴴ * Y).det = ((Complex.normSq a * Complex.normSq a' : ℝ) : ℂ) := by
  intro Y
  have hnorm : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj]
  constructor
  · simp [Y, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hnorm]; ring
  · rw [Matrix.det_mul, Matrix.det_conjTranspose]
    have hdet : Y.det = -(a * a') := by simp [Y, Matrix.det_fin_two]
    rw [hdet, star_neg, neg_mul_neg, star_mul]
    show (starRingEnd ℂ) a' * (starRingEnd ℂ) a * (a * a') = _
    calc (starRingEnd ℂ) a' * (starRingEnd ℂ) a * (a * a') =
          ((starRingEnd ℂ) a * a) * ((starRingEnd ℂ) a' * a') := by ring
      _ = _ := by rw [hnorm a, hnorm a']; push_cast; rfl

/-- Algebraic sum-of-squares and product identities for `gjSingMinOfSq` and `gjSingMaxOfSq`. -/
lemma gjSing_props {A A' C : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hC : 0 ≤ C) :
    0 ≤ gjSingMinOfSq A A' C ∧
    gjSingMinOfSq A A' C ≤ gjSingMaxOfSq A A' C ∧
    gjSingMinOfSq A A' C ^ 2 + gjSingMaxOfSq A A' C ^ 2 = A + A' + C ∧
    gjSingMinOfSq A A' C * gjSingMaxOfSq A A' C = Real.sqrt (A * A') := by
  set T := A + A' + C
  set D := T ^ 2 - 4 * A * A'
  have hT : 0 ≤ T := by linarith
  have hD : 0 ≤ D := by
    have : D = (A - A') ^ 2 + 2 * (A + A') * C + C ^ 2 := by simp only [D, T]; ring
    rw [this]; nlinarith [sq_nonneg (A - A'), sq_nonneg C, mul_nonneg (by linarith : 0 ≤ A + A') hC]
  have hrt : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hrt_le : Real.sqrt D ≤ T := by
    rw [Real.sqrt_le_left hT]; simp only [D]; nlinarith [mul_nonneg hA hA']
  have hlo : 0 ≤ (T - Real.sqrt D) / 2 := by linarith
  have hhi : 0 ≤ (T + Real.sqrt D) / 2 := by linarith
  have hsq1 : gjSingMinOfSq A A' C ^ 2 = (T - Real.sqrt D) / 2 := Real.sq_sqrt hlo
  have hsq2 : gjSingMaxOfSq A A' C ^ 2 = (T + Real.sqrt D) / 2 := Real.sq_sqrt hhi
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by linarith), by rw [hsq1, hsq2]; ring, ?_⟩
  rw [gjSingMinOfSq, gjSingMaxOfSq, ← Real.sqrt_mul hlo]
  have hmul : (T - Real.sqrt D) / 2 * ((T + Real.sqrt D) / 2) = A * A' := by
    have : (T - Real.sqrt D) / 2 * ((T + Real.sqrt D) / 2) = (T ^ 2 - Real.sqrt D ^ 2) / 4 := by ring
    rw [this, Real.sq_sqrt hD]; simp only [D]; ring
  rw [hmul]

/-- Explicit `charpoly` factorization of `Y† Y` for `Y = !![0, a; a', c]` in terms of
`gjSingMinOfSq` and `gjSingMaxOfSq`. -/
lemma gjBlock_charpoly_eq (a a' c : ℂ) :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; a', c]
    (Yᴴ * Y).charpoly =
      (X - C ((gjSingMinOfSq (Complex.normSq a) (Complex.normSq a') (Complex.normSq c) ^ 2 : ℝ) : ℂ)) *
      (X - C ((gjSingMaxOfSq (Complex.normSq a) (Complex.normSq a') (Complex.normSq c) ^ 2 : ℝ) : ℂ)) := by
  intro Y
  have hp := gjSing_props (Complex.normSq_nonneg a) (Complex.normSq_nonneg a') (Complex.normSq_nonneg c)
  have htd := gjBlock_trace_det a a' c
  have hprod : gjSingMinOfSq (Complex.normSq a) (Complex.normSq a') (Complex.normSq c) ^ 2 *
      gjSingMaxOfSq (Complex.normSq a) (Complex.normSq a') (Complex.normSq c) ^ 2 =
      Complex.normSq a * Complex.normSq a' := by
    rw [← mul_pow, hp.2.2.2, Real.sq_sqrt (mul_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg a'))]
  rw [charpoly_fin_two_eq, htd.1, htd.2, ← hp.2.2.1, ← hprod]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring

/-- **Direct Matrix Derivation of Exact Georgi–Jarlskog Mass Relations:**
from the explicit `2 × 2` blocks `gjYdMat a a' b = !![0, a; a', b]` and
`gjYeMat a a' b = !![0, a; a', -3 b]`, any nonnegative singular values `(yd, ys)` and `(ye, ymu)`
(whose squares are the roots of `(Y† Y).charpoly`) automatically satisfy:
`yd² + ys² = |a|² + |a'|² + |b|²`, `ye² + ymu² = |a|² + |a'|² + 9 |b|²`,
`yd² * ys² = |a|² * |a'|² = ye² * ymu²`, and `yd * ys = ye * ymu`. -/
theorem georgi_jarlskog_matrix_relations (a a' b : ℂ) {yd ys ye ymu : ℝ}
    (hyd : 0 ≤ yd) (hys : 0 ≤ ys) (hye : 0 ≤ ye) (hymu : 0 ≤ ymu)
    (hCharD : ((gjYdMat a a' b)ᴴ * gjYdMat a a' b).charpoly =
      (X - C ((yd ^ 2 : ℝ) : ℂ)) * (X - C ((ys ^ 2 : ℝ) : ℂ)))
    (hCharE : ((gjYeMat a a' b)ᴴ * gjYeMat a a' b).charpoly =
      (X - C ((ye ^ 2 : ℝ) : ℂ)) * (X - C ((ymu ^ 2 : ℝ) : ℂ))) :
    yd ^ 2 + ys ^ 2 = Complex.normSq a + Complex.normSq a' + Complex.normSq b ∧
    ye ^ 2 + ymu ^ 2 = Complex.normSq a + Complex.normSq a' + 9 * Complex.normSq b ∧
    yd ^ 2 * ys ^ 2 = Complex.normSq a * Complex.normSq a' ∧
    ye ^ 2 * ymu ^ 2 = Complex.normSq a * Complex.normSq a' ∧
    yd * ys = ye * ymu := by
  have hD1 := trace_det_of_charpoly_eq hCharD
  have hE1 := trace_det_of_charpoly_eq hCharE
  have hD2 := gjBlock_trace_det a a' b
  have hE2 := gjBlock_trace_det a a' (-3 * b)
  have h9b : Complex.normSq (-3 * b) = 9 * Complex.normSq b := by
    simp [Complex.normSq_apply]; ring
  have hTrD : yd ^ 2 + ys ^ 2 = Complex.normSq a + Complex.normSq a' + Complex.normSq b := by
    have h := hD1.1.symm.trans hD2.1; rw [← Complex.ofReal_add] at h; exact Complex.ofReal_inj.mp h
  have hTrE : ye ^ 2 + ymu ^ 2 = Complex.normSq a + Complex.normSq a' + 9 * Complex.normSq b := by
    have h := hE1.1.symm.trans hE2.1; rw [h9b, ← Complex.ofReal_add] at h; exact Complex.ofReal_inj.mp h
  have hDetD : yd ^ 2 * ys ^ 2 = Complex.normSq a * Complex.normSq a' := by
    have h := hD1.2.symm.trans hD2.2; rw [← Complex.ofReal_mul] at h; exact Complex.ofReal_inj.mp h
  have hDetE : ye ^ 2 * ymu ^ 2 = Complex.normSq a * Complex.normSq a' := by
    have h := hE1.2.symm.trans hE2.2; rw [← Complex.ofReal_mul] at h; exact Complex.ofReal_inj.mp h
  have hProd : yd * ys = ye * ymu := by
    have hsq : (yd * ys) ^ 2 = (ye * ymu) ^ 2 := by
      rw [mul_pow, mul_pow, hDetD, hDetE]
    have hfac : (yd * ys - ye * ymu) * (yd * ys + ye * ymu) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · have h1 := mul_nonneg hyd hys; have h2 := mul_nonneg hye hymu; linarith
  exact ⟨hTrD, hTrE, hDetD, hDetE, hProd⟩

private lemma quadratic_neg_on_Icc {a b c x₁ x₂ x : ℝ} (ha : 0 ≤ a)
    (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂)
    (h1 : a * x₁ ^ 2 + b * x₁ + c < 0) (h2 : a * x₂ ^ 2 + b * x₂ + c < 0) :
    a * x ^ 2 + b * x + c < 0 := by
  by_cases h12 : x₁ = x₂
  · have hx : x = x₁ := le_antisymm (hx₂.trans h12.symm.le) hx₁; rwa [hx]
  · have hspan : 0 < x₂ - x₁ := lt_of_le_of_ne (sub_nonneg.mpr (hx₁.trans hx₂))
      (Ne.symm (sub_ne_zero.mpr (Ne.symm h12)))
    have hid : (x₂ - x) * (a * x₁ ^ 2 + b * x₁ + c) + (x - x₁) * (a * x₂ ^ 2 + b * x₂ + c) -
        (x₂ - x₁) * (a * x ^ 2 + b * x + c) = a * (x₂ - x₁) * ((x - x₁) * (x₂ - x)) := by ring
    have hrhs : 0 ≤ a * (x₂ - x₁) * ((x - x₁) * (x₂ - x)) :=
      mul_nonneg (mul_nonneg ha hspan.le) (mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂))
    have hneg : (x₂ - x) * (a * x₁ ^ 2 + b * x₁ + c) + (x - x₁) * (a * x₂ ^ 2 + b * x₂ + c) < 0 := by
      by_cases hx1 : x = x₁
      · subst hx1; nlinarith
      · have hgt : 0 < x - x₁ := lt_of_le_of_ne (sub_nonneg.mpr hx₁) (Ne.symm (sub_ne_zero.mpr hx1))
        nlinarith [sub_nonneg.mpr hx₂]
    nlinarith

private lemma gj_ratio_upper_bound {r q rMin qMax : ℝ}
    (hr0 : 0 < rMin) (hq28 : 28 / 10 < qMax) (hq3 : qMax < 3)
    (hr : rMin ≤ r) (hqPos : 0 < q) (hq2_le : q ^ 2 ≤ 1 / r)
    (hPoly : (1 + r ^ 2 + 16 * r) * q ^ 2 ≤ 9 + 9 * r ^ 2 * q ^ 4)
    (hgap : 9 + 9 * rMin ^ 2 * qMax ^ 4 < (1 + 16 * rMin) * qMax ^ 2) :
    q < qMax := by
  by_contra hge; push Not at hge
  have hr_pos : 0 < r := lt_of_lt_of_le hr0 hr
  have hqMax2_gt7 : 7 < qMax ^ 2 := by nlinarith
  have hq2_ge : qMax ^ 2 ≤ q ^ 2 := by nlinarith
  have hr_le_inv : r ≤ 1 / qMax ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hr_pos).mp (le_trans hq2_ge hq2_le); linarith
  have hr_lt_half : r < 1 / 2 := by
    have hinv : 1 / qMax ^ 2 < 1 / 7 := one_div_lt_one_div_of_lt (by norm_num) hqMax2_gt7; linarith
  have hf_hi : 9 * r ^ 2 * (1 / r) ^ 2 - (1 + r ^ 2 + 16 * r) * (1 / r) + 9 < 0 := by
    have h1 : 9 * r ^ 2 * (1 / r) ^ 2 - (1 + r ^ 2 + 16 * r) * (1 / r) + 9 = 2 - 1 / r - r := by
      field_simp [hr_pos.ne']; ring
    have h2 : 2 < 1 / r := by rw [lt_div_iff₀ hr_pos]; linarith
    linarith
  have hf_lo : 9 * r ^ 2 * (qMax ^ 2) ^ 2 - (1 + r ^ 2 + 16 * r) * (qMax ^ 2) + 9 < 0 := by
    have ha : 0 ≤ 9 * qMax ^ 4 - qMax ^ 2 := by
      have : qMax ^ 2 ≤ 9 * qMax ^ 4 := by nlinarith [sq_nonneg (qMax ^ 2)]
      linarith
    have hStart : (9 * qMax ^ 4 - qMax ^ 2) * rMin ^ 2 + (-(16 * qMax ^ 2)) * rMin + (9 - qMax ^ 2) < 0 := by
      have hr2q2 : 0 ≤ rMin ^ 2 * qMax ^ 2 := by positivity
      linarith
    have hEnd : (9 * qMax ^ 4 - qMax ^ 2) * (1 / qMax ^ 2) ^ 2 +
        (-(16 * qMax ^ 2)) * (1 / qMax ^ 2) + (9 - qMax ^ 2) < 0 := by
      have hid : (9 * qMax ^ 4 - qMax ^ 2) * (1 / qMax ^ 2) ^ 2 +
          (-(16 * qMax ^ 2)) * (1 / qMax ^ 2) + (9 - qMax ^ 2) = 2 - qMax ^ 2 - 1 / qMax ^ 2 := by
        field_simp [(by positivity : qMax ^ 2 ≠ 0)]; ring
      have hpos : 0 < 1 / qMax ^ 2 := by positivity
      linarith
    have hqR := quadratic_neg_on_Icc ha hr hr_le_inv hStart hEnd; linarith
  have hf_q := quadratic_neg_on_Icc (a := 9 * r ^ 2) (b := -(1 + r ^ 2 + 16 * r)) (c := 9)
    (by positivity) hq2_ge hq2_le (by linarith) (by linarith)
  linarith

/-- **Exact Georgi–Jarlskog Texture-Zero Diagonalization Theorem (Derived Directly from `2 × 2` Matrices):**
for any complex entries `(a, a', b : ℂ)` of `gjYdMat a a' b = !![0, a; a', b]` and
`gjYeMat a a' b = !![0, a; a', -3 b]` with positive singular values `0 < y_d ≤ y_s`,
`0 < y_e ≤ y_μ` (roots of `(Y† Y).charpoly`) and `y_b = y_τ > 0`:
1. **Exact Determinant Invariants:** `y_d y_s = y_e y_μ`, `y_d y_s y_b = y_e y_μ y_τ`, and
   `(y_μ / y_e) / (y_s / y_d) = (y_μ / y_s)²`.
2. **Exact AM–GM Trace Bound:** `9 (y_d² + y_s²) ≥ y_e² + y_μ² + 16 y_e y_μ`.
3. **Exact Diagonalization Upper Bounds:**
   - `y_e / y_μ ≥ 1 / 207` (pole) `⇒ y_μ / y_s < 2.893` and double ratio `< 8.37`;
   - `y_e / y_μ ≥ 1 / 211` (`MS̄(M_t)`) `⇒ y_μ / y_s < 2.895` and double ratio `< 8.38`.
4. **Explicit Symmetric Matrix Sharpness Witness (`a' = a`):** exhibits explicit entries
   `a, b : ℂ` of `gjYdMat a a b`, `gjYeMat a a b` achieving `y_e / y_μ = 1 / 207`,
   `y_μ / y_s > 2.89`, and double ratio `> 8.35`. -/
theorem georgi_jarlskog_exact_texture_bounds :
    (∀ (a a' b : ℂ) (yd ys yb ye ymu ytau : ℝ),
      0 < yd → yd ≤ ys → 0 < ye → ye ≤ ymu → 0 < yb → yb = ytau →
      ((gjYdMat a a' b)ᴴ * gjYdMat a a' b).charpoly =
        (X - C ((yd ^ 2 : ℝ) : ℂ)) * (X - C ((ys ^ 2 : ℝ) : ℂ)) →
      ((gjYeMat a a' b)ᴴ * gjYeMat a a' b).charpoly =
        (X - C ((ye ^ 2 : ℝ) : ℂ)) * (X - C ((ymu ^ 2 : ℝ) : ℂ)) →
      yd * ys = ye * ymu ∧
      yd * ys * yb = ye * ymu * ytau ∧
      (ymu / ye) / (ys / yd) = (ymu / ys) ^ 2 ∧
      ye ^ 2 + ymu ^ 2 + 16 * ye * ymu ≤ 9 * (yd ^ 2 + ys ^ 2) ∧
      (1 / 207 ≤ ye / ymu → ymu / ys < 2893 / 1000 ∧ (ymu / ye) / (ys / yd) < 837 / 100) ∧
      (1 / 211 ≤ ye / ymu → ymu / ys < 2895 / 1000 ∧ (ymu / ye) / (ys / yd) < 838 / 100)) ∧
    (∃ (a b : ℂ) (yd ys ye ymu : ℝ),
      0 < yd ∧ yd ≤ ys ∧ 0 < ye ∧ ye ≤ ymu ∧
      ye / ymu = 1 / 207 ∧
      ((gjYdMat a a b)ᴴ * gjYdMat a a b).charpoly =
        (X - C ((yd ^ 2 : ℝ) : ℂ)) * (X - C ((ys ^ 2 : ℝ) : ℂ)) ∧
      ((gjYeMat a a b)ᴴ * gjYeMat a a b).charpoly =
        (X - C ((ye ^ 2 : ℝ) : ℂ)) * (X - C ((ymu ^ 2 : ℝ) : ℂ)) ∧
      289 / 100 < ymu / ys ∧ 835 / 100 < (ymu / ye) / (ys / yd)) := by
  constructor
  · intro a a' b yd ys yb ye ymu ytau hyd hds hye hem hyb hbt hCharD hCharE
    have hys : 0 < ys := lt_of_lt_of_le hyd hds
    have hymu : 0 < ymu := lt_of_lt_of_le hye hem
    obtain ⟨htrD, htrE, hdetD, _, hdet⟩ :=
      georgi_jarlskog_matrix_relations a a' b hyd.le hys.le hye.le hymu.le hCharD hCharE
    have hAA' : (yd * ys) ^ 2 = Complex.normSq a * Complex.normSq a' := by rw [mul_pow, hdetD]
    have hDet3 : yd * ys * yb = ye * ymu * ytau := by rw [hdet, hbt]
    have hDbl : (ymu / ye) / (ys / yd) = (ymu / ys) ^ 2 := by
      have h1 : yd = ye * ymu / ys := by field_simp [hys.ne']; linarith
      rw [h1]; field_simp [hye.ne', hys.ne']
    have hAMGM : 2 * (ye * ymu) ≤ Complex.normSq a + Complex.normSq a' := by
      have hsq : (2 * (ye * ymu)) ^ 2 ≤ (Complex.normSq a + Complex.normSq a') ^ 2 := by
        have hsub : (Complex.normSq a + Complex.normSq a') ^ 2 -
            4 * (Complex.normSq a * Complex.normSq a') =
            (Complex.normSq a - Complex.normSq a') ^ 2 := by ring
        rw [← hdet]; nlinarith [sq_nonneg (Complex.normSq a - Complex.normSq a'), hAA']
      nlinarith [mul_pos hye hymu, Complex.normSq_nonneg a, Complex.normSq_nonneg a']
    have hTrIneq : ye ^ 2 + ymu ^ 2 + 16 * ye * ymu ≤ 9 * (yd ^ 2 + ys ^ 2) := by linarith
    set r := ye / ymu; set q := ymu / ys
    have hq_pos : 0 < q := div_pos hymu hys
    have hq2_le : q ^ 2 ≤ 1 / r := by
      have h2 : ye * ymu ≤ ys ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hds hys.le]
      have h3 : (ymu / ys) ^ 2 ≤ ymu / ye := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hys) hye]; nlinarith
      have h4 : 1 / r = ymu / ye := by simp only [r]; field_simp [hye.ne', hymu.ne']
      rwa [h4]
    have hPoly : (1 + r ^ 2 + 16 * r) * q ^ 2 ≤ 9 + 9 * r ^ 2 * q ^ 4 := by
      have hnorm : 1 + r ^ 2 + 16 * r ≤ 9 * ((yd / ymu) ^ 2 + (ys / ymu) ^ 2) := by
        have := div_le_div_of_nonneg_right hTrIneq (sq_nonneg ymu)
        have hL : (ye ^ 2 + ymu ^ 2 + 16 * ye * ymu) / ymu ^ 2 = 1 + r ^ 2 + 16 * r := by
          simp only [r]; field_simp [hymu.ne']; ring
        have hR : (9 * (yd ^ 2 + ys ^ 2)) / ymu ^ 2 = 9 * ((yd / ymu) ^ 2 + (ys / ymu) ^ 2) := by
          field_simp [hymu.ne']
        linarith
      have hyd_ymu : yd / ymu = r * q := by simp only [r, q]; field_simp [hymu.ne', hys.ne']; linarith
      have hys_ymu : ys / ymu = 1 / q := by simp only [q]; field_simp [hymu.ne', hys.ne']
      rw [hyd_ymu, hys_ymu] at hnorm
      have hmul := mul_le_mul_of_nonneg_right hnorm (sq_nonneg q)
      have hR2 : 9 * ((r * q) ^ 2 + (1 / q) ^ 2) * q ^ 2 = 9 + 9 * r ^ 2 * q ^ 4 := by
        field_simp [hq_pos.ne']; ring
      linarith
    refine ⟨hdet, hDet3, hDbl, hTrIneq, ?_, ?_⟩
    · intro hr
      have hq : q < 2893 / 1000 :=
        gj_ratio_upper_bound (by norm_num) (by norm_num) (by norm_num) hr hq_pos hq2_le hPoly (by norm_num)
      exact ⟨hq, by rw [hDbl]; nlinarith⟩
    · intro hr
      have hq : q < 28948 / 10000 :=
        gj_ratio_upper_bound (by norm_num) (by norm_num) (by norm_num) hr hq_pos hq2_le hPoly (by norm_num)
      exact ⟨by linarith, by rw [hDbl]; nlinarith⟩
  · set r : ℝ := 1 / 207
    set a : ℂ := ((Real.sqrt r : ℝ) : ℂ)
    set b : ℂ := (((1 - r) / 3 : ℝ) : ℂ)
    have haN : Complex.normSq a = r := by
      simp only [a, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num [r] : 0 ≤ r)]
    have hbN : Complex.normSq b = (1 - r) ^ 2 / 9 := by
      simp only [b, Complex.normSq_ofReal]; ring
    set yd := gjSingMinOfSq (Complex.normSq a) (Complex.normSq a) (Complex.normSq b)
    set ys := gjSingMaxOfSq (Complex.normSq a) (Complex.normSq a) (Complex.normSq b)
    have hp := gjSing_props (Complex.normSq_nonneg a) (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)
    have hprod : yd * ys = r := by
      have h : yd * ys = Real.sqrt (Complex.normSq a * Complex.normSq a) := hp.2.2.2
      rw [haN, ← sq, Real.sqrt_sq (by norm_num [r] : 0 ≤ r)] at h; exact h
    have hyspos : 0 < ys := by
      by_contra h; push Not at h
      have : yd * ys ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.1 h; linarith [show 0 < r by norm_num [r]]
    have hydpos : 0 < yd := by
      by_contra h; push Not at h
      have : yd * ys ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hyspos.le; linarith [show 0 < r by norm_num [r]]
    have hCharE : ((gjYeMat a a b)ᴴ * gjYeMat a a b).charpoly =
        (X - C ((r ^ 2 : ℝ) : ℂ)) * (X - C (((1 : ℝ) ^ 2 : ℝ) : ℂ)) := by
      have htd := gjBlock_trace_det a a (-3 * b)
      have h9b : Complex.normSq (-3 * b) = (1 - r) ^ 2 := by
        have : Complex.normSq (-3 * b) = 9 * Complex.normSq b := by simp [Complex.normSq_apply]; ring
        rw [this, hbN]; ring
      rw [gjYeMat, charpoly_fin_two_eq, htd.1, htd.2, haN, h9b]
      have htr : r + r + (1 - r) ^ 2 = r ^ 2 + (1 : ℝ) ^ 2 := by ring
      have hdet : r * r = r ^ 2 * (1 : ℝ) ^ 2 := by ring
      rw [htr, hdet]; simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring
    have hys_lt : ys < 100 / 289 := by
      show gjSingMaxOfSq (Complex.normSq a) (Complex.normSq a) (Complex.normSq b) < 100 / 289
      rw [gjSingMaxOfSq, haN, hbN, Real.sqrt_lt' (by norm_num)]
      have hrt_lt : Real.sqrt ((r + r + (1 - r) ^ 2 / 9) ^ 2 - 4 * r * r) <
          2 * (100 / 289 : ℝ) ^ 2 - (r + r + (1 - r) ^ 2 / 9) := by
        rw [Real.sqrt_lt' (by norm_num [r])]; norm_num [r]
      linarith
    have hq_gt : 289 / 100 < 1 / ys := by rw [lt_div_iff₀ hyspos]; linarith
    refine ⟨a, b, yd, ys, r, 1, hydpos, hp.2.1, by norm_num [r], by norm_num [r], by norm_num [r],
      gjBlock_charpoly_eq a a b, hCharE, hq_gt, ?_⟩
    have hdbl : (1 / r) / (ys / yd) = (1 / ys) ^ 2 := by
      have hyd_eq : yd = r / ys := by field_simp [hyspos.ne']; linarith
      rw [hyd_eq]; field_simp [show (r : ℝ) ≠ 0 by norm_num [r], hyspos.ne']
    rw [hdbl]; nlinarith

end EverythingIsALie.Occam.FlavorGUTAndLEPOccam
