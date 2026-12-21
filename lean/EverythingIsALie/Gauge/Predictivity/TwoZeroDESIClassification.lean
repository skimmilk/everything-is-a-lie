/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import EverythingIsALie.Gauge.Predictivity.ThreeZeroTextureNoGo
import EverythingIsALie.Data.NeutrinoOscillation

/-!
# Complete Normal-Ordering NuFIT 6.0 IC24 + DESI Classification of All `C(6, 2) = 15` Two-Zero Majorana Textures

Completes the exact Tier-2 normal-ordering verdict across all `C(6, 2) = 15` two-zero symmetric
`3 × 3` complex Majorana textures (`TwoZeroClass`: 7 FGM `A₁, A₂, B₁..B₄, C` + 8 non-FGM
`D₁, D₂, E₁..E₃, F₁..F₃`) against **NuFIT 6.0 (JHEP 12 (2024) 216, arXiv:2410.05380, Table 1, NO,
IC24 w/ SK-atm & IC19 w/o SK-atm)**, **NuFIT 5.3 w/ SK-atm**, **DESI DR1** (`Σm_ν < 0.072 eV`,
arXiv:2404.03002), and **Planck 2018** (`Σm_ν < 0.120 eV`, arXiv:1807.06209):

1. **Exact Takagi Uniqueness (`symmetric_takagi_factorization_of_distinct_spectrum`):**
   Derives `M = U · diag(λ₁, λ₂, λ₃) · Uᵀ` with `|λ_k|² = m_k²` directly from `Mᵀ = M`,
   `U * Uᴴ = 1`, and `Uᴴ (M Mᴴ) U = diag(m₁², m₂², m₃²)` with distinct `m₁² < m₂² < m₃²`.
2. **Three Single-Zero Mass-Sum Obstructions (Normal Ordering, oscillation box alone):**
   - `M_{μμ} = 0` (`B₁, B₃, C, D₁, F₁`) ⇒ `m₂ ≥ 0.722 m₃` ⇒ `Σm_ν > 0.170 eV > 0.120 eV` (Planck) `> 0.072 eV` (DESI).
   - `M_{ττ} = 0` (`B₂, B₄, C, D₂, F₂`) ⇒ `m₂ ≥ 0.650 m₃` ⇒ `Σm_ν > 0.145 eV > 0.120 eV` (Planck) `> 0.072 eV` (DESI).
   - `M_{μτ} = 0` (`D₁, D₂, E₂, E₃, F₃`) ⇒ `m₂ ≥ 0.950 m₃` ⇒ `Σm_ν > 0.448 eV > 0.120 eV` (Planck) `> 0.072 eV` (DESI).
   Together with generation decoupling (`E₁, E₂, E₃`), all `13` classes outside `{A₁, A₂}` are
   excluded under Normal Ordering by oscillation data + Planck `< 0.120 eV` (hence DESI `< 0.072 eV`).
3. **Exact Rational Special-Unitary `A₂` Witness (`massA2`, `pmnsA2`):**
   Obtained via the `(μ, τ)` `π/2`-rotation `rotMuTau = !![1, 0, 0; 0, 0, 1; 0, -1, 0]` on `massA1`
   (`sin²θ₂₃ = (21/29)² = 441/841 ≈ 0.5244`, dead-center in `[0.435, 0.585]`, `Σm_ν ≈ 0.0671 eV`).
4. **Exact `↔` Classification (`twoZeroClass_viable_nufit60_desi_iff`) & `m_{ββ} = 0` Corollary:**
   A class `c : TwoZeroClass` is viable under Normal Ordering + NuFIT 6.0 IC24 (or IC19, NuFIT 5.3,
   `MatchesThreeZeroTestBox`, or Planck `< 0.120 eV`) **iff** `c = .A1 ∨ c = .A2`, forcing `M 0 0 = 0`.
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix EverythingIsALie.Data

/-! ### 1. Exact Takagi Factorization Uniqueness for Distinct Singular Values -/

/-- **Takagi Factorization Uniqueness for Distinct Spectrum:**
Any complex symmetric `3 × 3` matrix `M` whose Hermitian square `M Mᴴ` is diagonalized by a unitary
matrix `U` (`U * Uᴴ = 1`) into distinct squared eigenvalues `m₁² < m₂² < m₃²` admits `lam : Fin 3 → ℂ`
with `|lam k|² = m_k²` and `M a b = ∑ k, U a k * lam k * U b k`. -/
theorem symmetric_takagi_factorization_of_distinct_spectrum
    {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hSym : M.transpose = M) (hUR : U * U.conjTranspose = 1)
    (hDiag : U.conjTranspose * (M * M.conjTranspose) * U =
      Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)])
    (h12 : m1sq < m2sq) (h23 : m2sq < m3sq) :
    ∃ lam : Fin 3 → ℂ,
      (∀ k : Fin 3, Complex.normSq (lam k) = ![(m1sq : ℝ), (m2sq : ℝ), (m3sq : ℝ)] k) ∧
      (∀ a b : Fin 3, M a b = ∑ k : Fin 3, U a k * lam k * U b k) := by
  let Ustar : Matrix (Fin 3) (Fin 3) ℂ := U.map (starRingEnd ℂ)
  let B : Matrix (Fin 3) (Fin 3) ℂ := U.conjTranspose * M * Ustar
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)]
  have hUstarT : Ustar.transpose = U.conjTranspose := by ext i j; simp [Ustar]
  have hUHT : U.conjTranspose.transpose = Ustar := by ext i j; simp [Ustar]
  have hUstarH : Ustar.conjTranspose = U.transpose := by ext i j; simp [Ustar]
  have hUstarUT : Ustar * U.transpose = 1 := by
    have h := congrArg Matrix.transpose hUR; rw [Matrix.transpose_mul, hUHT, Matrix.transpose_one] at h; exact h
  have hBSym : B.transpose = B := by
    calc B.transpose = Ustar.transpose * M.transpose * U.conjTranspose.transpose := by simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [hUstarT, hSym, hUHT]
  have hBHT : B.conjTranspose.transpose = B.conjTranspose := by
    ext i j; simp [Matrix.transpose_apply, Matrix.conjTranspose_apply,
      show B j i = B i j by simpa [Matrix.transpose_apply] using congrFun (congrFun hBSym i) j]
  have hBBH : B * B.conjTranspose = D := by
    calc B * B.conjTranspose = U.conjTranspose * M * (Ustar * U.transpose) * M.conjTranspose * U := by
          simp [B, Matrix.conjTranspose_mul, Matrix.mul_assoc, hUstarH]
      _ = U.conjTranspose * (M * M.conjTranspose) * U := by rw [hUstarUT]; simp [Matrix.mul_assoc]
      _ = D := hDiag
  have hBHB : B.conjTranspose * B = D := by
    have h := congrArg Matrix.transpose hBBH
    rw [Matrix.transpose_mul, hBHT, hBSym, show D.transpose = D by ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]] at h
    exact h
  have hComm : B * D = D * B := by
    calc B * D = B * (B.conjTranspose * B) := by rw [hBHB]
      _ = (B * B.conjTranspose) * B := (Matrix.mul_assoc _ _ _).symm
      _ = D * B := by rw [hBBH]
  have hBoff : ∀ i j : Fin 3, i ≠ j → B i j = 0 := fun i j hij => by
    have hE := congrFun (congrFun hComm i) j; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
    have hNe : ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] i ≠ ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] j := by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      | 0, 1 => exact Rat.cast_injective.ne (ne_of_lt h12) | 0, 2 => exact Rat.cast_injective.ne (ne_of_lt (lt_trans h12 h23))
      | 1, 0 => exact Rat.cast_injective.ne (ne_of_gt h12) | 1, 2 => exact Rat.cast_injective.ne (ne_of_lt h23)
      | 2, 0 => exact Rat.cast_injective.ne (ne_of_gt (lt_trans h12 h23)) | 2, 1 => exact Rat.cast_injective.ne (ne_of_gt h23)
    exact (mul_eq_zero.mp (by linear_combination -hE)).resolve_left (sub_ne_zero.mpr hNe)
  have hBeq : B = Matrix.diagonal (fun k => B k k) := by
    ext i j; by_cases hij : i = j; · subst hij; simp
    · simp [hBoff i j hij, hij]
  have hM : M = U * B * U.transpose := by
    calc M = (U * U.conjTranspose) * M * (Ustar * U.transpose) := by rw [hUR, hUstarUT]; simp
      _ = U * B * U.transpose := by simp [B, Matrix.mul_assoc]
  refine ⟨fun k => B k k, fun k => ?_, fun a b => ?_⟩
  · have hkk := congrArg Complex.re (congrFun (congrFun hBBH k) k); rw [hBeq] at hkk
    fin_cases k <;> (simp [D, Matrix.mul_apply, Fin.sum_univ_three, Complex.normSq_apply] at hkk ⊢; linarith)
  · conv_lhs => rw [hM, hBeq]
    rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal, Matrix.transpose_apply]

/-! ### 2. Single-Zero Modulus Inequalities & Oscillation-Only Mass-Sum Lower Bounds -/

private lemma tz_row_normSq_sum {U : Matrix (Fin 3) (Fin 3) ℂ} (hR : U * U.conjTranspose = 1) (i : Fin 3) :
    Complex.normSq (U i 0) + Complex.normSq (U i 1) + Complex.normSq (U i 2) = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun hR i) i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_three,
    Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
  simp only [Complex.normSq_apply]; linarith

private lemma tz_col_normSq_sum {U : Matrix (Fin 3) (Fin 3) ℂ} (hL : U.conjTranspose * U = 1) (j : Fin 3) :
    Complex.normSq (U 0 j) + Complex.normSq (U 1 j) + Complex.normSq (U 2 j) = 1 := by
  simpa [Matrix.conjTranspose_apply, Complex.normSq_conj] using
    tz_row_normSq_sum (U := U.conjTranspose) (by simpa using hL) j

private lemma norm_eq_sqrt_normSq (z : ℂ) : ‖z‖ = Real.sqrt (Complex.normSq z) := by
  rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg z)]

/-- **General Single-Zero Cauchy–Schwarz Ratio Inequality:**
If `M a b = 0`, then `|U_{a3}|² |U_{b3}|² · m₃² ≤ (1 - |U_{a3}|²)(1 - |U_{b3}|²) · m₂²`. -/
theorem single_zero_offdiag_ratio_bound {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq) (a b : Fin 3) (hMab : M a b = 0) :
    Complex.normSq (U a 2) * Complex.normSq (U b 2) * (m3sq : ℝ) ≤
      (1 - Complex.normSq (U a 2)) * (1 - Complex.normSq (U b 2)) * (m2sq : ℝ) := by
  rcases hOsc with ⟨hSym, ⟨_, hUR⟩, hDiag, ⟨h1, h12, h23⟩, _, _, _, _, _⟩
  obtain ⟨lam, hLam, hEntry⟩ := symmetric_takagi_factorization_of_distinct_spectrum hSym hUR hDiag h12 h23
  have hZero := hEntry a b; rw [hMab, Fin.sum_univ_three] at hZero
  have hTri : ‖U a 2 * lam 2 * U b 2‖ ≤ ‖U a 0 * lam 0 * U b 0‖ + ‖U a 1 * lam 1 * U b 1‖ := by
    rw [show U a 2 * lam 2 * U b 2 = -(U a 0 * lam 0 * U b 0 + U a 1 * lam 1 * U b 1) by linear_combination -hZero, norm_neg]
    exact norm_add_le _ _
  have hT : ∀ k : Fin 3, ‖U a k * lam k * U b k‖ = ‖U a k‖ * ‖U b k‖ * ‖lam k‖ := fun k => by rw [norm_mul, norm_mul]; ring
  rw [hT 0, hT 1, hT 2,
    show ‖lam 0‖ = Real.sqrt (m1sq : ℝ) by rw [norm_eq_sqrt_normSq, hLam 0]; rfl,
    show ‖lam 1‖ = Real.sqrt (m2sq : ℝ) by rw [norm_eq_sqrt_normSq, hLam 1]; rfl,
    show ‖lam 2‖ = Real.sqrt (m3sq : ℝ) by rw [norm_eq_sqrt_normSq, hLam 2]; rfl] at hTri
  have hm12 := Real.sqrt_le_sqrt (show (m1sq : ℝ) ≤ (m2sq : ℝ) by exact_mod_cast le_of_lt h12)
  have hStep := mul_le_mul_of_nonneg_left hm12 (mul_nonneg (norm_nonneg (U a 0)) (norm_nonneg (U b 0)))
  have hLin : ‖U a 2‖ * ‖U b 2‖ * Real.sqrt (m3sq : ℝ) ≤
      (‖U a 0‖ * ‖U b 0‖ + ‖U a 1‖ * ‖U b 1‖) * Real.sqrt (m2sq : ℝ) := by linarith
  have hSq := pow_le_pow_left₀ (by positivity) hLin 2
  have hCS : (‖U a 0‖ * ‖U b 0‖ + ‖U a 1‖ * ‖U b 1‖) ^ 2 ≤
      (‖U a 0‖ ^ 2 + ‖U a 1‖ ^ 2) * (‖U b 0‖ ^ 2 + ‖U b 1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖U a 0‖ * ‖U b 1‖ - ‖U a 1‖ * ‖U b 0‖)]
  have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt h12)
  have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt (lt_trans h12 h23))
  have hEqA : ‖U a 0‖ ^ 2 + ‖U a 1‖ ^ 2 = 1 - Complex.normSq (U a 2) := by rw [Complex.sq_norm, Complex.sq_norm]; linarith [tz_row_normSq_sum hUR a]
  have hEqB : ‖U b 0‖ ^ 2 + ‖U b 1‖ ^ 2 = 1 - Complex.normSq (U b 2) := by rw [Complex.sq_norm, Complex.sq_norm]; linarith [tz_row_normSq_sum hUR b]
  rw [show (‖U a 2‖ * ‖U b 2‖ * Real.sqrt (m3sq : ℝ)) ^ 2 = Complex.normSq (U a 2) * Complex.normSq (U b 2) * (m3sq : ℝ) by
        rw [mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm, Real.sq_sqrt h3r],
      show ((‖U a 0‖ * ‖U b 0‖ + ‖U a 1‖ * ‖U b 1‖) * Real.sqrt (m2sq : ℝ)) ^ 2 =
        (‖U a 0‖ * ‖U b 0‖ + ‖U a 1‖ * ‖U b 1‖) ^ 2 * (m2sq : ℝ) by rw [mul_pow, Real.sq_sqrt h2r]] at hSq
  rw [hEqA, hEqB] at hCS; nlinarith [h2r]

/-- **Diagonal Single-Zero Ratio Inequality:**
If `M a a = 0`, then `|U_{a3}|² · m₃ ≤ (1 - |U_{a3}|²) · m₂`. -/
theorem single_zero_diag_ratio_bound {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq) (a : Fin 3) (hMaa : M a a = 0) :
    Complex.normSq (U a 2) * Real.sqrt (m3sq : ℝ) ≤
      (1 - Complex.normSq (U a 2)) * Real.sqrt (m2sq : ℝ) := by
  have hOff := single_zero_offdiag_ratio_bound hOsc a a hMaa
  have hRow := tz_row_normSq_sum hOsc.2.1.2 a
  have h1 := hOsc.2.2.2.1.1; have h12 := hOsc.2.2.2.1.2.1; have h23 := hOsc.2.2.2.1.2.2
  have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt h12)
  have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt (lt_trans h12 h23))
  have h1u : 0 ≤ 1 - Complex.normSq (U a 2) := by linarith [Complex.normSq_nonneg (U a 0), Complex.normSq_nonneg (U a 1)]
  have hSq : (Complex.normSq (U a 2) * Real.sqrt (m3sq : ℝ)) ^ 2 ≤ ((1 - Complex.normSq (U a 2)) * Real.sqrt (m2sq : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h3r, Real.sq_sqrt h2r]; nlinarith
  nlinarith [mul_nonneg (Complex.normSq_nonneg (U a 2)) (Real.sqrt_nonneg (m3sq : ℝ)),
    mul_nonneg h1u (Real.sqrt_nonneg (m2sq : ℝ))]

private lemma mass_sum_lower_of_ratio {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq)
    {r a3 a2 a1 : ℝ} (hr : 0 < r) (hr1 : r < 1) (ha3 : 0 < a3) (ha2 : 0 < a2) (ha1 : 0 < a1)
    (hRat : r * Real.sqrt (m3sq : ℝ) ≤ Real.sqrt (m2sq : ℝ))
    (hA3 : (1 - r ^ 2) * a3 ^ 2 < 23475 / 10000000) (hA2 : a2 ≤ r * a3) (hA1 : a1 ^ 2 + 805 / 10000000 ≤ a2 ^ 2) :
    a1 + a2 + a3 < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) := by
  rcases hOsc with ⟨_, _, _, ⟨h1, h12, h23⟩, h21Hi, h31Lo, _, _, _⟩
  have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt h12)
  have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt (lt_trans h12 h23))
  have h21r : (m2sq : ℝ) - (m1sq : ℝ) ≤ 805 / 10000000 := by have := (Rat.cast_le (K := ℝ)).mpr h21Hi; push_cast at this; exact this
  have h31r : (2428 / 1000000 : ℝ) ≤ (m3sq : ℝ) - (m1sq : ℝ) := by have := (Rat.cast_le (K := ℝ)).mpr h31Lo; push_cast at this; exact this
  have hRsq : r ^ 2 * (m3sq : ℝ) ≤ (m2sq : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) hRat 2; rw [mul_pow, Real.sq_sqrt h3r, Real.sq_sqrt h2r] at h; exact h
  have hm3 : a3 < Real.sqrt (m3sq : ℝ) := by rw [Real.lt_sqrt (le_of_lt ha3)]; nlinarith
  have hm2 : a2 < Real.sqrt (m2sq : ℝ) := by nlinarith
  have hm2sq : a2 ^ 2 < (m2sq : ℝ) := by rw [← Real.sq_sqrt h2r]; exact pow_lt_pow_left₀ hm2 (le_of_lt ha2) (by norm_num)
  have hm1 : a1 < Real.sqrt (m1sq : ℝ) := by rw [Real.lt_sqrt (le_of_lt ha1)]; linarith
  linarith

/-- **Single-Zero `M_{μμ} = 0` Obstruction (Normal Ordering):** Forces `Σm_ν > 0.170 eV > 0.120 eV` (Planck) `> 0.072 eV` (DESI). -/
theorem m_mumu_zero_mass_sum_lower_bound {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq) (h11 : M 1 1 = 0) :
    (170 / 1000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) := by
  have hRatio := single_zero_diag_ratio_bound hOsc 1 h11
  have hs23Lo := hOsc.2.2.2.2.2.2.2.1.1; have hs13Hi := hOsc.2.2.2.2.2.2.2.2.2
  have h12Lo := (le_div_iff₀ (show 0 < 1 - Complex.normSq (U 0 2) by linarith)).mp hs23Lo
  have hu1 : (4196 / 10000 : ℝ) ≤ Complex.normSq (U 1 2) := by nlinarith
  have hRat : (722 / 1000 : ℝ) * Real.sqrt (m3sq : ℝ) ≤ Real.sqrt (m2sq : ℝ) := by
    nlinarith [Real.sqrt_nonneg (m3sq : ℝ), Real.sqrt_nonneg (m2sq : ℝ)]
  linarith [mass_sum_lower_of_ratio hOsc (r := 722 / 1000) (a3 := 700 / 10000)
    (a2 := 505 / 10000) (a1 := 496 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hRat (by norm_num) (by norm_num) (by norm_num)]

/-- **Single-Zero `M_{ττ} = 0` Obstruction (Normal Ordering):** Forces `Σm_ν > 0.145 eV > 0.120 eV` (Planck) `> 0.072 eV` (DESI). -/
theorem m_tautau_zero_mass_sum_lower_bound {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq) (h22 : M 2 2 = 0) :
    (145 / 1000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) := by
  have hRatio := single_zero_diag_ratio_bound hOsc 2 h22
  have hUL := hOsc.2.1.1; have hs23Hi := hOsc.2.2.2.2.2.2.2.1.2; have hs13Hi := hOsc.2.2.2.2.2.2.2.2.2
  have h12Hi := (div_le_iff₀ (show 0 < 1 - Complex.normSq (U 0 2) by linarith)).mp hs23Hi
  have hCol2 := tz_col_normSq_sum hUL 2
  have hu2 : (3942 / 10000 : ℝ) ≤ Complex.normSq (U 2 2) := by nlinarith
  have hRat : (650 / 1000 : ℝ) * Real.sqrt (m3sq : ℝ) ≤ Real.sqrt (m2sq : ℝ) := by
    nlinarith [Real.sqrt_nonneg (m3sq : ℝ), Real.sqrt_nonneg (m2sq : ℝ)]
  linarith [mass_sum_lower_of_ratio hOsc (r := 650 / 1000) (a3 := 637 / 10000)
    (a2 := 414 / 10000) (a1 := 404 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hRat (by norm_num) (by norm_num) (by norm_num)]

/-- **Single-Zero `M_{μτ} = 0` Obstruction (Normal Ordering):** Forces `Σm_ν > 0.448 eV` (nearly `4×` Planck and `6×` DESI). -/
theorem m_mutau_zero_mass_sum_lower_bound {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq) (h12z : M 1 2 = 0) :
    (448 / 1000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) := by
  have hOff := single_zero_offdiag_ratio_bound hOsc 1 2 h12z
  have hUL := hOsc.2.1.1; have ⟨h1, h12, h23⟩ := hOsc.2.2.2.1
  have ⟨hs23Lo, hs23Hi⟩ := hOsc.2.2.2.2.2.2.2.1; have hs13Hi := hOsc.2.2.2.2.2.2.2.2.2
  have hc13 : 0 < 1 - Complex.normSq (U 0 2) := by linarith
  set s := Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2))
  have hCol2 := tz_col_normSq_sum hUL 2
  have hu1Eq : Complex.normSq (U 1 2) = (1 - Complex.normSq (U 0 2)) * s := by
    have h := (div_eq_iff (ne_of_gt hc13)).mp (rfl : Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) = s); linarith
  have hu2Eq : Complex.normSq (U 2 2) = (1 - Complex.normSq (U 0 2)) * (1 - s) := by linarith
  have hsProd : (404 / 1000 : ℝ) * (596 / 1000) ≤ s * (1 - s) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s - 404 / 1000 by linarith) (show (0 : ℝ) ≤ 596 / 1000 - s by linarith)]
  have hc13Sq : (9759 / 10000 : ℝ) ^ 2 ≤ (1 - Complex.normSq (U 0 2)) ^ 2 := by nlinarith
  have hab : (229 / 1000 : ℝ) ≤ Complex.normSq (U 1 2) * Complex.normSq (U 2 2) := by
    rw [hu1Eq, hu2Eq, show (1 - Complex.normSq (U 0 2)) * s * ((1 - Complex.normSq (U 0 2)) * (1 - s)) =
      (1 - Complex.normSq (U 0 2)) ^ 2 * (s * (1 - s)) by ring]; nlinarith
  have hProdId : (1 - Complex.normSq (U 1 2)) * (1 - Complex.normSq (U 2 2)) =
      Complex.normSq (U 0 2) + Complex.normSq (U 1 2) * Complex.normSq (U 2 2) := by nlinarith
  have hRatSq : (95 / 100 : ℝ) ^ 2 * (m3sq : ℝ) ≤ (m2sq : ℝ) := by
    have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt h12)
    have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt (lt_trans h12 h23))
    rw [hProdId] at hOff
    have hCoef : (95 / 100 : ℝ) ^ 2 * (Complex.normSq (U 0 2) + Complex.normSq (U 1 2) * Complex.normSq (U 2 2)) ≤
        Complex.normSq (U 1 2) * Complex.normSq (U 2 2) := by nlinarith
    have hPos : 0 < Complex.normSq (U 0 2) + Complex.normSq (U 1 2) * Complex.normSq (U 2 2) := by
      nlinarith [Complex.normSq_nonneg (U 0 2)]
    nlinarith
  have hRat : (95 / 100 : ℝ) * Real.sqrt (m3sq : ℝ) ≤ Real.sqrt (m2sq : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 95 / 100), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hRatSq
  linarith [mass_sum_lower_of_ratio hOsc (r := 95 / 100) (a3 := 1550 / 10000)
    (a2 := 1472 / 10000) (a1 := 1469 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hRat (by norm_num) (by norm_num) (by norm_num)]

/-- Oscillation-only decoupling no-go (requires NO cosmological mass-sum bound). -/
theorem decouplesGeneration_not_matchesOscEnvelope {M U : Matrix (Fin 3) (Fin 3) ℂ}
    {m1sq m2sq m3sq : ℚ} (hDec : DecouplesGeneration M)
    (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq) : False := by
  rcases hDec with ⟨i, hi⟩
  rcases hOsc with ⟨_, ⟨hUL, hUR⟩, hDiag, ⟨_, h12, h23⟩, _, _, _, ⟨hs23Lo, hs23Hi⟩, ⟨hs13Lo, hs13Hi⟩⟩
  have hc13 : 0 < 1 - Complex.normSq (U 0 2) := by linarith
  have h12Lo := (le_div_iff₀ hc13).mp hs23Lo; have h12Hi := (div_le_iff₀ hc13).mp hs23Hi
  have hCol2 := tz_col_normSq_sum hUL 2
  have hColI : 0 < Complex.normSq (U i 2) ∧ Complex.normSq (U i 2) ≤ 596 / 1000 := by
    match i with | 0 => exact ⟨by linarith, by linarith⟩ | 1 => exact ⟨by nlinarith, by nlinarith⟩ | 2 => exact ⟨by nlinarith, by nlinarith⟩
  let H := M * M.conjTranspose
  have hH0 : ∀ j : Fin 3, j ≠ i → H i j = 0 := fun j hji => by
    have hT : ∀ k : Fin 3, M i k * star (M j k) = 0 := fun k => by
      by_cases hki : k = i; · subst hki; simp [(hi j hji).2]
      · simp [(hi k hki).1]
    simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, hT 0, hT 1, hT 2, add_zero]
  have hHU : H * U = U * Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] := by
    rw [show H * U = U * (U.conjTranspose * H * U) by simp [← Matrix.mul_assoc, hUR], hDiag]
  have hEig : ∀ k : Fin 3, H i i * U i k = U i k * ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] k := fun k => by
    have hL : (H * U) i k = H i i * U i k := by
      simp only [Matrix.mul_apply]; exact Finset.sum_eq_single i (fun j _ hji => by simp [hH0 j hji]) (fun h => absurd (Finset.mem_univ i) h)
    simpa [hL, Matrix.mul_diagonal] using congrFun (congrFun hHU i) k
  have hUi2Ne : U i 2 ≠ 0 := fun hz => by simp [hz] at hColI
  have hHiEq : H i i = (m3sq : ℂ) := mul_right_cancel₀ hUi2Ne (by simpa [mul_comm] using hEig 2)
  have hKill : ∀ k : Fin 3, (m3sq : ℂ) ≠ ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] k → U i k = 0 := fun k hne => by
    have hk := hEig k; rw [hHiEq] at hk; exact (mul_eq_zero.mp (by linear_combination hk)).resolve_left (sub_ne_zero.mpr hne)
  have hRow := tz_row_normSq_sum hUR i
  simp [hKill 0 (Rat.cast_injective.ne (ne_of_gt (lt_trans h12 h23))),
    hKill 1 (Rat.cast_injective.ne (ne_of_gt h23))] at hRow; linarith

private lemma falsified_of_planck_fail {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hPl : ¬ (MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧
        Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000)) :
    FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq := by
  have hBox : ¬ MatchesThreeZeroTestBox M U m1sq m2sq m3sq := fun h =>
    let ⟨hO, hS⟩ := matchesThreeZeroTestBox_imp_oscEnvelope h; hPl ⟨hO, by linarith⟩
  exact ⟨hBox, fun h => hBox (matchesNuFIT60IC24DESI_imp_testBox h),
    fun h => hBox (matchesNuFIT60IC19DESI_imp_testBox h),
    fun h => hBox (matchesPDG2024NuFIT53DESI_imp_testBox h), hPl⟩

/-- **Single-Zero Falsification Corollaries (`M_{μμ} = 0`, `M_{ττ} = 0`, `M_{μτ} = 0`)**
across NuFIT 6.0 (IC24 & IC19) + DESI, NuFIT 5.3 + DESI, `MatchesThreeZeroTestBox`, and Planck `< 0.120 eV`. -/
theorem m_mumu_zero_falsified_by_nufit60_desi {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h11 : M 1 1 = 0) : FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq :=
  falsified_of_planck_fail fun ⟨hO, hS⟩ => by linarith [m_mumu_zero_mass_sum_lower_bound hO h11]

theorem m_tautau_zero_falsified_by_nufit60_desi {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h22 : M 2 2 = 0) : FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq :=
  falsified_of_planck_fail fun ⟨hO, hS⟩ => by linarith [m_tautau_zero_mass_sum_lower_bound hO h22]

theorem m_mutau_zero_falsified_by_nufit60_desi {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h12z : M 1 2 = 0) : FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq :=
  falsified_of_planck_fail fun ⟨hO, hS⟩ => by linarith [m_mutau_zero_mass_sum_lower_bound hO h12z]

/-! ### 3. Exact Rational Special-Unitary Two-Zero `A₂` Interior Witness (`μ ↔ τ` Rotation) -/

/-- Special-orthogonal `(μ, τ)` `π/2`-rotation mapping `A₁` to `A₂` and `sin²θ₂₃ ↦ 1 - sin²θ₂₃`. -/
def rotMuTau : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, -1, 0]

/-- Exact rational Pythagorean special-unitary PMNS matrix for `A₂`. -/
noncomputable def pmnsA2 : Matrix (Fin 3) (Fin 3) ℂ := rotMuTau * pmnsA1

/-- Exact symmetric Majorana mass matrix for `A₂` (`M_{ee} = M_{eτ} = 0` identically). -/
noncomputable def massA2 : Matrix (Fin 3) (Fin 3) ℂ := rotMuTau * massA1 * rotMuTau.transpose

private lemma rotMuTau_props :
    rotMuTau.conjTranspose = rotMuTau.transpose ∧ rotMuTau.conjTranspose * rotMuTau = 1 ∧
    rotMuTau * rotMuTau.conjTranspose = 1 ∧ rotMuTau.det = 1 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [rotMuTau],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [rotMuTau, Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [rotMuTau, Matrix.mul_apply, Fin.sum_univ_three],
    by rw [Matrix.det_fin_three]; simp [rotMuTau]⟩

/-- **`pmnsA2` is Exact Special Unitary (`det = 1`).** -/
theorem pmnsA2_unitary :
    pmnsA2.conjTranspose * pmnsA2 = 1 ∧ pmnsA2 * pmnsA2.conjTranspose = 1 ∧ pmnsA2.det = 1 := by
  have ⟨_, hPL, hPR, hPD⟩ := rotMuTau_props; have ⟨hUL, hUR, hUD⟩ := pmnsA1_unitary
  refine ⟨?_, ?_, by simp [pmnsA2, Matrix.det_mul, hPD, hUD]⟩
  · calc pmnsA2.conjTranspose * pmnsA2 = pmnsA1.conjTranspose * (rotMuTau.conjTranspose * rotMuTau) * pmnsA1 := by
          simp [pmnsA2, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hPL, Matrix.mul_one, hUL]
  · calc pmnsA2 * pmnsA2.conjTranspose = rotMuTau * (pmnsA1 * pmnsA1.conjTranspose) * rotMuTau.conjTranspose := by
          simp [pmnsA2, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUR, Matrix.mul_one, hPR]

/-- **`massA2` is Symmetric and Realizes Two-Zero Texture `A₂` (`M_{ee} = M_{eτ} = 0`) Exactly.** -/
theorem massA2_symm_and_twoZeroA2 :
    massA2.transpose = massA2 ∧ massA2 0 0 = 0 ∧ massA2 0 2 = 0 ∧ SatisfiesTwoZero .A2 massA2 := by
  have ⟨hSym1, h00, h01, _⟩ := massA1_symm_and_twoZeroA1
  have hSym2 : massA2.transpose = massA2 := by simp [massA2, Matrix.transpose_mul, Matrix.mul_assoc, hSym1]
  have h200 : massA2 0 0 = 0 := by simp [massA2, rotMuTau, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h00]
  have h202 : massA2 0 2 = 0 := by simp [massA2, rotMuTau, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h01]
  exact ⟨hSym2, h200, h202, ⟨hSym2, h200, h202⟩⟩

/-- **Exact Hermitian Eigendecomposition of `massA2` by `pmnsA2`.** -/
theorem massA2_hermitian_eigendecomp :
    pmnsA2.conjTranspose * (massA2 * massA2.conjTranspose) * pmnsA2 =
      Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] := by
  have ⟨hPT, hPL, _, _⟩ := rotMuTau_props
  have hMMH : massA2 * massA2.conjTranspose = rotMuTau * (massA1 * massA1.conjTranspose) * rotMuTau.conjTranspose := by
    calc massA2 * massA2.conjTranspose = rotMuTau * massA1 * (rotMuTau.conjTranspose * rotMuTau) * massA1.conjTranspose *
            rotMuTau.conjTranspose := by simp [massA2, ← hPT, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = rotMuTau * (massA1 * massA1.conjTranspose) * rotMuTau.conjTranspose := by rw [hPL]; simp [Matrix.mul_assoc]
  calc pmnsA2.conjTranspose * (massA2 * massA2.conjTranspose) * pmnsA2
      = pmnsA1.conjTranspose * (rotMuTau.conjTranspose * rotMuTau) * (massA1 * massA1.conjTranspose) *
          (rotMuTau.conjTranspose * rotMuTau) * pmnsA1 := by rw [hMMH]; simp [pmnsA2, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = pmnsA1.conjTranspose * (massA1 * massA1.conjTranspose) * pmnsA1 := by rw [hPL]; simp [Matrix.mul_assoc]
    _ = Matrix.diagonal ![(m1sqA1 : ℂ), (m2sqA1 : ℂ), (m3sqA1 : ℂ)] := massA1_hermitian_eigendecomp.1

/-- **Exact Mixing Observables of `pmnsA2`:**
`sin²θ₁₃ = (13/85)² ≈ 0.02339`, `sin²θ₁₂ = (60/109)² ≈ 0.3030`, `sin²θ₂₃ = (21/29)² ≈ 0.5244`. -/
theorem pmnsA2_mixing_observables :
    Complex.normSq (pmnsA2 0 2) = (s13A1 : ℝ) ^ 2 ∧
    Complex.normSq (pmnsA2 0 1) / (1 - Complex.normSq (pmnsA2 0 2)) = (s12A1 : ℝ) ^ 2 ∧
    Complex.normSq (pmnsA2 1 2) / (1 - Complex.normSq (pmnsA2 0 2)) = (c23A1 : ℝ) ^ 2 := by
  have hU1 := stdPMNS_explicit (c12A1 : ℝ) (s12A1 : ℝ) (c23A1 : ℝ) (s23A1 : ℝ)
    (c13A1 : ℝ) (s13A1 : ℝ) (cosDeltaA1 : ℝ) (sinDeltaA1 : ℝ)
  have h01eq : pmnsA2 0 1 = pmnsA1 0 1 := by simp [pmnsA2, rotMuTau, Matrix.mul_apply, Fin.sum_univ_three]
  have h02eq : pmnsA2 0 2 = pmnsA1 0 2 := by simp [pmnsA2, rotMuTau, Matrix.mul_apply, Fin.sum_univ_three]
  have h12eq : pmnsA2 1 2 = pmnsA1 2 2 := by simp [pmnsA2, rotMuTau, Matrix.mul_apply, Fin.sum_univ_three]
  have hM1 := pmnsA1_mixing_observables
  have h22 : Complex.normSq (pmnsA1 2 2) = (c23A1 : ℝ) ^ 2 * (c13A1 : ℝ) ^ 2 := by
    unfold pmnsA1; rw [hU1]; simp [Complex.normSq_apply, c23A1, c13A1]; norm_num
  have hc13 : (1 : ℝ) - (s13A1 : ℝ) ^ 2 = (c13A1 : ℝ) ^ 2 := by unfold c13A1 s13A1; norm_num
  have hc13ne : (c13A1 : ℝ) ^ 2 ≠ 0 := by unfold c13A1; norm_num
  refine ⟨by rw [h02eq, hM1.1], by rw [h01eq, h02eq, hM1.2.1], ?_⟩
  rw [h12eq, h02eq, hM1.1, h22, hc13]; exact mul_div_cancel_right₀ _ hc13ne

/-- **Two-Zero Texture `A₂` Clears ALL THREE NuFIT Boxes (6.0 IC24, 6.0 IC19, 5.3) + DESI (`< 0.072 eV`):**
With `sin²θ₂₃ = (21/29)² = 441/841 ≈ 0.5244` dead-center in `[0.435, 0.585]`, `Σm_ν ≈ 0.0671 eV`,
`m_{ββ} = 0`, full rank `3`, non-decoupling, and `+4` EFT prediction margin (`9 - 5 = +4`). -/
theorem massA2_clears_nufit60_ic24_and_desi :
    SatisfiesTwoZero .A2 massA2 ∧ ¬ DecouplesGeneration massA2 ∧ massA2.rank = 3 ∧
    derivedMajoranaObsDim 3 massA2.rank = 9 ∧ fgmDerivedParams = 5 ∧
    (derivedMajoranaObsDim 3 massA2.rank : ℤ) - (fgmDerivedParams : ℤ) = 4 ∧
    massA2 0 0 = 0 ∧
    MatchesNuFIT60IC24DESI massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 ∧
    MatchesNuFIT60IC19DESI massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 ∧
    MatchesPDG2024NuFIT53DESI massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 ∧
    MatchesThreeZeroTestBox massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 := by
  have ⟨hPT, hPL, _, _⟩ := rotMuTau_props
  have hM1 : massA1 = rotMuTau.conjTranspose * massA2 * rotMuTau := by
    calc massA1 = (rotMuTau.conjTranspose * rotMuTau) * massA1 * (rotMuTau.conjTranspose * rotMuTau) := by rw [hPL]; simp
      _ = rotMuTau.conjTranspose * massA2 * rotMuTau := by simp [massA2, ← hPT, Matrix.mul_assoc]
  have hRk : massA2.rank = 3 := by
    have h1 : massA1.rank = 3 := massA1_rank_eq_three_and_nondecoupling.1
    have hle1 : massA1.rank ≤ massA2.rank := by rw [hM1]; exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    have hle2 : massA2.rank ≤ 3 := by simpa using Matrix.rank_le_card_height massA2
    omega
  have hMix := pmnsA2_mixing_observables
  have h60 := massA1_clears_nufit60_ic24_and_desi; have h53 := massA1_clears_pdg2024_nufit53_and_desi
  have hMk : ∀ {dm21Lo dm21Hi dm31Lo dm31Hi : ℚ} {s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi : ℝ},
      (dm21Lo ≤ m2sqA1 - m1sqA1 ∧ m2sqA1 - m1sqA1 ≤ dm21Hi) → (dm31Lo ≤ m3sqA1 - m1sqA1 ∧ m3sqA1 - m1sqA1 ≤ dm31Hi) →
      (s12Lo ≤ (s12A1 : ℝ) ^ 2 ∧ (s12A1 : ℝ) ^ 2 ≤ s12Hi) → (s23Lo ≤ (c23A1 : ℝ) ^ 2 ∧ (c23A1 : ℝ) ^ 2 ≤ s23Hi) →
      (s13Lo ≤ (s13A1 : ℝ) ^ 2 ∧ (s13A1 : ℝ) ^ 2 ≤ s13Hi) →
      MatchesOscillationBox massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1
        dm21Lo dm21Hi dm31Lo dm31Hi s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi (72 / 1000) :=
    fun h21 h31 h12 h23 h13 =>
      ⟨massA2_symm_and_twoZeroA2.1, ⟨pmnsA2_unitary.1, pmnsA2_unitary.2.1⟩, massA2_hermitian_eigendecomp,
        h60.1, h21, h31, by rwa [hMix.2.1], by rwa [hMix.2.2], by rwa [hMix.1], h60.2.2.2.2.2.2.2.1⟩
  have hM60 : MatchesNuFIT60IC24DESI massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 :=
    hMk h60.2.1 h60.2.2.1 (by unfold s12A1; norm_num) (by unfold c23A1; norm_num) (by unfold s13A1; norm_num)
  have hMIC19 : MatchesNuFIT60IC19DESI massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 :=
    hMk h60.2.1 (by unfold m1sqA1 m3sqA1 r1A1Re r1A1Im m3A1; norm_num)
      (by unfold s12A1; norm_num) (by unfold c23A1; norm_num) (by unfold s13A1; norm_num)
  have hM53 : MatchesPDG2024NuFIT53DESI massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1 :=
    hMk h53.2.1 h53.2.2.1 (by unfold s12A1; norm_num) (by unfold c23A1; norm_num) (by unfold s13A1; norm_num)
  have hBox := matchesNuFIT60IC24DESI_imp_testBox hM60
  have hObs : derivedMajoranaObsDim 3 massA2.rank = 9 := by rw [hRk]; exact derivedMajoranaObsDim_three_exact.2.2.2.2.1
  refine ⟨massA2_symm_and_twoZeroA2.2.2.2, fun hDec => decouplesGeneration_not_matchesTestBox hDec hBox,
    hRk, hObs, fgmDerivedParams_eq_five.1, by rw [hObs, fgmDerivedParams_eq_five.1]; norm_num,
    massA2_symm_and_twoZeroA2.2.1, hM60, hMIC19, hM53, hBox⟩

/-! ### 4. Complete Exact `↔` Classification of All `C(6, 2) = 15` Two-Zero Majorana Textures -/

/-- **Complete Falsification of All 13 Non-`{A₁, A₂}` Two-Zero Textures (Normal Ordering):**
Every class `c ∉ {.A1, .A2}` (`B₁..B₄, C, D₁, D₂, E₁..E₃, F₁..F₃`) is falsified against NuFIT 6.0
(IC24 & IC19) + DESI, NuFIT 5.3 + DESI, `MatchesThreeZeroTestBox`, and Planck 2018 (`< 0.120 eV`). -/
theorem non_A1_A2_twoZeroClass_falsified (c : TwoZeroClass) (hNeA1 : c ≠ .A1) (hNeA2 : c ≠ .A2)
    (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) (hSat : SatisfiesTwoZero c M) :
    FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq := by
  cases c with
  | A1 => exact absurd rfl hNeA1
  | A2 => exact absurd rfl hNeA2
  | E1 => exact falsified_of_planck_fail fun ⟨hO, _⟩ => decouplesGeneration_not_matchesOscEnvelope (eClass_textures_decouple_generation .E1 rfl M hSat).1 hO
  | E2 => exact falsified_of_planck_fail fun ⟨hO, _⟩ => decouplesGeneration_not_matchesOscEnvelope (eClass_textures_decouple_generation .E2 rfl M hSat).1 hO
  | E3 => exact falsified_of_planck_fail fun ⟨hO, _⟩ => decouplesGeneration_not_matchesOscEnvelope (eClass_textures_decouple_generation .E3 rfl M hSat).1 hO
  | B1 | B3 | F1 => exact m_mumu_zero_falsified_by_nufit60_desi hSat.2.2
  | C | D1 => exact m_mumu_zero_falsified_by_nufit60_desi hSat.2.1
  | B2 | B4 | D2 | F2 => exact m_tautau_zero_falsified_by_nufit60_desi hSat.2.2
  | F3 => exact m_mutau_zero_falsified_by_nufit60_desi hSat.2.2

private lemma viable_iff_of_witnesses {P : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ → ℚ → ℚ → ℚ → Prop}
    (c : TwoZeroClass) (hA1 : P massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1) (hA2 : P massA2 pmnsA2 m1sqA1 m2sqA1 m3sqA1)
    (hFail : ∀ M U m1 m2 m3, FalsifiedByAllNormalOrderingDatasets M U m1 m2 m3 → ¬ P M U m1 m2 m3) :
    (∃ M U m1 m2 m3, SatisfiesTwoZero c M ∧ P M U m1 m2 m3) ↔ (c = .A1 ∨ c = .A2) := by
  constructor
  · rintro ⟨M, U, m1, m2, m3, hSat, hP⟩
    by_cases h1 : c = .A1; · exact Or.inl h1
    by_cases h2 : c = .A2; · exact Or.inr h2
    exact False.elim (hFail M U m1 m2 m3 (non_A1_A2_twoZeroClass_falsified c h1 h2 M U m1 m2 m3 hSat) hP)
  · rintro (rfl | rfl)
    · exact ⟨massA1, pmnsA1, m1sqA1, m2sqA1, m3sqA1, massA1_symm_and_twoZeroA1.2.2.2, hA1⟩
    · exact ⟨massA2, pmnsA2, m1sqA1, m2sqA1, m3sqA1, massA2_symm_and_twoZeroA2.2.2.2, hA2⟩

/-- **Headline Exact `↔` Classification of All `C(6, 2) = 15` Two-Zero Majorana Textures
under Normal Ordering + NuFIT 6.0 IC24 + DESI DR1 (`< 0.072 eV`):**
Exactly `2` of the `15` classes survive: `A₁` (`M_{ee} = M_{eμ} = 0`) and `A₂` (`M_{ee} = M_{eτ} = 0`). -/
theorem twoZeroClass_viable_nufit60_desi_iff (c : TwoZeroClass) :
    (∃ M U m1sq m2sq m3sq, SatisfiesTwoZero c M ∧ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) ↔
      (c = .A1 ∨ c = .A2) := by
  have hA1 := data_compatible_A1_positive_predictivity_witness.1.2.2.2.2.2.2.2.2.1
  dsimp [ConstrainedNeutrinoMechanism.massMatrix] at hA1; rw [twoZeroA1DataWitness_toMatrix_eq] at hA1
  exact viable_iff_of_witnesses c hA1 massA2_clears_nufit60_ic24_and_desi.2.2.2.2.2.2.2.1
    fun _ _ _ _ _ hF => hF.2.1

/-- **Exact `↔` Classification Simultaneously Across All Four Normal-Ordering Datasets + Planck 2018:**
The exact surviving subset `{A₁, A₂}` is invariant across NuFIT 6.0 IC19 + DESI, NuFIT 5.3 + DESI,
the unified `0 ≤ m₁` DESI envelope, and Normal Ordering + Planck 2018 (`< 0.120 eV`). -/
theorem twoZeroClass_viable_all_datasets_iff (c : TwoZeroClass) :
    ((∃ M U m1sq m2sq m3sq, SatisfiesTwoZero c M ∧ MatchesNuFIT60IC19DESI M U m1sq m2sq m3sq) ↔ (c = .A1 ∨ c = .A2)) ∧
    ((∃ M U m1sq m2sq m3sq, SatisfiesTwoZero c M ∧ MatchesPDG2024NuFIT53DESI M U m1sq m2sq m3sq) ↔ (c = .A1 ∨ c = .A2)) ∧
    ((∃ M U m1sq m2sq m3sq, SatisfiesTwoZero c M ∧ MatchesThreeZeroTestBox M U m1sq m2sq m3sq) ↔ (c = .A1 ∨ c = .A2)) ∧
    ((∃ M U m1sq m2sq m3sq, SatisfiesTwoZero c M ∧ MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧
        Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000) ↔ (c = .A1 ∨ c = .A2)) := by
  have hA1 := data_compatible_A1_positive_predictivity_witness.1.2.2.2.2.2.2.2.2
  dsimp [ConstrainedNeutrinoMechanism.massMatrix] at hA1; rw [twoZeroA1DataWitness_toMatrix_eq] at hA1
  have hA2 := massA2_clears_nufit60_ic24_and_desi.2.2.2.2.2.2.2
  have hA1Box := matchesNuFIT60IC24DESI_imp_testBox hA1.1
  have ⟨hO1, hS1⟩ := matchesThreeZeroTestBox_imp_oscEnvelope hA1Box
  have ⟨hO2, hS2⟩ := matchesThreeZeroTestBox_imp_oscEnvelope hA2.2.2.2
  exact ⟨viable_iff_of_witnesses c hA1.2.1 hA2.2.1 fun _ _ _ _ _ hF => hF.2.2.1,
    viable_iff_of_witnesses c hA1.2.2 hA2.2.2.1 fun _ _ _ _ _ hF => hF.2.2.2.1,
    viable_iff_of_witnesses c hA1Box hA2.2.2.2 fun _ _ _ _ _ hF => hF.1,
    viable_iff_of_witnesses c ⟨hO1, by linarith⟩ ⟨hO2, by linarith⟩ fun _ _ _ _ _ hF => hF.2.2.2.2⟩

/-- **Falsifiable `0νββ` Corollary (`m_{ββ} = |M_{ee}| = 0` Forced Across ALL Surviving Two-Zero Textures):**
Every two-zero symmetric Majorana neutrino mass matrix compatible with Normal Ordering + oscillation
data + Planck (`< 0.120 eV`) or DESI (`< 0.072 eV`) has `M 0 0 = 0` identically. -/
theorem twoZero_nufit60_desi_predicts_zero_mbb (c : TwoZeroClass)
    {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hSat : SatisfiesTwoZero c M) (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq)
    (hPl : Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000) :
    (c = .A1 ∨ c = .A2) ∧ M 0 0 = 0 := by
  have hA : c = .A1 ∨ c = .A2 :=
    (twoZeroClass_viable_all_datasets_iff c).2.2.2.mp ⟨M, U, m1sq, m2sq, m3sq, hSat, hOsc, hPl⟩
  refine ⟨hA, ?_⟩
  rcases hA with rfl | rfl
  · exact (fgm_sharp_algebraic_predictions M).1 hSat
  · exact (fgm_sharp_algebraic_predictions M).2.1 hSat

/-- **Exact Cardinality Summary (`2` Viable + `13` Falsified = `15` Two-Zero Textures).** -/
theorem twoZeroClass_nufit60_desi_viability_counts :
    Fintype.card TwoZeroClass = 15 ∧
    Fintype.card { c : TwoZeroClass // c = .A1 ∨ c = .A2 } = 2 ∧
    Fintype.card { c : TwoZeroClass // c ≠ .A1 ∧ c ≠ .A2 } = 13 :=
  ⟨twoZeroClass_card_eq_fifteen.1, by decide, by decide⟩

end EverythingIsALie.Gauge.Predictivity