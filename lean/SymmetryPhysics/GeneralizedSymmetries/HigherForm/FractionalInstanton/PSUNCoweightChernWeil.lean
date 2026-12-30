/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# First-Principles `PSU(N)` Center Cocharacter and Coweight Chern–Weil Coefficient

This module derives the 4D `PSU(N) = SU(N)/ℤ_N` fractional-instanton coefficient
`-(N - 1) / (2N)` directly from the Lie algebra `𝔰𝔲(N)`, the matrix exponential map
`NormedSpace.exp : 𝔰𝔲(N) → SU(N)`, and the second Chern character trace on arbitrary `PSU(N)`
coweights:

1. **Fundamental Center Cocharacter `H_N ∈ i 𝔰𝔲(N)`:** For every `N ≥ 1`,
   `H_N = diag(1, …, 1, -(N - 1))` is Hermitian and traceless (`i H_N ∈ 𝔰𝔲(N)`), satisfies
   `Tr(H_N²) = N(N - 1)`, and generates the one-parameter subgroup
   `γ_N(t) = exp((2πi t / N) H_N) ∈ SU(N)` whose integer values `γ_N(k) = e^{2πi k / N} I_N`
   generate the exact order-`N` center `Z(SU(N)) ≅ ℤ_N` (so `t ↦ γ_N(t)` is a closed loop in
   `PSU(N)` generating `π₁(PSU(N)) ≅ ℤ_N`).
2. **Universal Coweight Mod-`ℤ` Theorem:** For every `N ≥ 1`, every integer coweight
   `lam : Fin N → ℤ` with traceless projection `H(lam) = diag(lam_i - (∑ lam_j)/N) ∈ i 𝔰𝔲(N)`,
   and every integer `k` with `∑ lam_i ≡ k [ZMOD N]`,
   `-(1 / 2) Tr(H(lam)²) = (∑_{i < j} lam_i lam_j) - ((N - 1) / (2N)) (∑ lam_i)²`
   and therefore `-(1 / 2) Tr(H(lam)²) ≡ -((N - 1) / (2N)) k² (mod ℤ)`.

Scope: This module establishes the Lie-algebraic cocharacter, center-loop, and coweight trace
identities for the maximal torus of `PSU(N)`. Bundle-level Chern–Weil integrals and non-abelian
`U(N)`-lift identities are developed in the companion modules `THooftTorusBundle4D` and
`MaximalTorusChernWeil4D`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Complex Real
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. Matrix Exponential of Diagonal Complex Matrices -/

/-- Exact evaluation of the Banach-algebra matrix exponential `NormedSpace.exp` on a diagonal
complex matrix `Matrix.diagonal v`. -/
theorem exp_diagonal_complex {N : ℕ} (v : Fin N → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i => Complex.exp (v i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- A diagonal matrix of unit-modulus complex exponentials `exp(i θ_j)` with `∑ θ_j = 0` lies in
`Matrix.specialUnitaryGroup (Fin N) ℂ`. -/
lemma exp_diagonal_pureImag_mem_SU {N : ℕ} (θ : Fin N → ℝ) (hsum : ∑ i : Fin N, θ i = 0) :
    NormedSpace.exp (Matrix.diagonal (fun i => (θ i : ℂ) * I)) ∈
      Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [exp_diagonal_complex, Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i => Complex.exp ((θ i : ℂ) * I) * star (Complex.exp ((θ i : ℂ) * I))) =
        fun _ => (1 : ℂ) := by
      ext i
      change Complex.exp ((θ i : ℂ) * I) * (starRingEnd ℂ) (Complex.exp ((θ i : ℂ) * I)) = 1
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have harg : (θ i : ℂ) * I + (starRingEnd ℂ) ((θ i : ℂ) * I) = 0 := by
        simp [Complex.conj_ofReal, Complex.conj_I]
      rw [harg, Complex.exp_zero]
    simp only [Pi.star_apply]
    rw [hdiag, Matrix.diagonal_one]
  · rw [Matrix.det_diagonal, ← Complex.exp_sum]
    have harg : (∑ i : Fin N, (θ i : ℂ) * I) = 0 := by
      rw [← Finset.sum_mul]
      have hs : (∑ i : Fin N, (θ i : ℂ)) = 0 := by exact_mod_cast hsum
      rw [hs, zero_mul]
    rw [harg, Complex.exp_zero]

/-! ### 2. Fundamental Center Cocharacter `H_N = diag(1, …, 1, -(N - 1))` -/

/-- Diagonal entries of the fundamental `PSU(N)` center cocharacter
`H_N = diag(1, …, 1, -(N - 1))` (`N ≥ 1`). -/
def fundCocharacterDiag (N : ℕ) (i : Fin N) : ℤ :=
  if i.1 + 1 = N then -((N : ℤ) - 1) else 1

/-- Rational fundamental center cocharacter `H_N : Matrix (Fin N) (Fin N) ℚ`. -/
def fundCocharacterRat (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.diagonal (fun i => (fundCocharacterDiag N i : ℚ))

/-- Complex fundamental center cocharacter `H_N ∈ i 𝔰𝔲(N)`. -/
def fundCocharacter (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i => (fundCocharacterDiag N i : ℂ))

private lemma sum_fundCocharacterDiag_int {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, fundCocharacterDiag N i = 0 := by
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have hlast : fundCocharacterDiag N last = -((N : ℤ) - 1) := by
    unfold fundCocharacterDiag last
    simp [Nat.sub_add_cancel hN]
  have hrest : ∑ i ∈ Finset.univ.erase last, fundCocharacterDiag N i = ((N : ℤ) - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase last, fundCocharacterDiag N i = 1 := by
      intro i hi
      have hne : i ≠ last := Finset.ne_of_mem_erase hi
      unfold fundCocharacterDiag
      have hne' : i.1 + 1 ≠ N := by
        intro heq
        apply hne
        exact Fin.ext (by dsimp [last]; omega)
      simp [hne']
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [hlast, hrest]; ring

private lemma sum_sq_fundCocharacterDiag_int {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, (fundCocharacterDiag N i) ^ 2 = (N : ℤ) * ((N : ℤ) - 1) := by
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have hlast : (fundCocharacterDiag N last) ^ 2 = ((N : ℤ) - 1) ^ 2 := by
    unfold fundCocharacterDiag last
    simp [Nat.sub_add_cancel hN]
    ring
  have hrest : ∑ i ∈ Finset.univ.erase last, (fundCocharacterDiag N i) ^ 2 = ((N : ℤ) - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase last, (fundCocharacterDiag N i) ^ 2 = 1 := by
      intro i hi
      have hne : i ≠ last := Finset.ne_of_mem_erase hi
      unfold fundCocharacterDiag
      have hne' : i.1 + 1 ≠ N := by
        intro heq
        apply hne
        exact Fin.ext (by dsimp [last]; omega)
      simp [hne']
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [hlast, hrest]; ring

/-- `H_N` is traceless (`Tr(H_N) = 0`) for every `N ≥ 1` (rational form). -/
theorem fundCocharacterRat_trace {N : ℕ} (hN : 1 ≤ N) :
    Matrix.trace (fundCocharacterRat N) = 0 := by
  unfold fundCocharacterRat
  rw [Matrix.trace_diagonal]
  exact_mod_cast sum_fundCocharacterDiag_int hN

/-- `H_N` is traceless (`Tr(H_N) = 0`) for every `N ≥ 1` (complex form). -/
theorem fundCocharacter_trace {N : ℕ} (hN : 1 ≤ N) :
    Matrix.trace (fundCocharacter N) = 0 := by
  unfold fundCocharacter
  rw [Matrix.trace_diagonal]
  exact_mod_cast sum_fundCocharacterDiag_int hN

/-- `H_N` is Hermitian, so `i H_N ∈ 𝔰𝔲(N)` is skew-Hermitian and traceless. -/
theorem fundCocharacter_mem_i_suN {N : ℕ} (hN : 1 ≤ N) :
    (fundCocharacter N).IsHermitian ∧
    (I • fundCocharacter N)ᴴ = -(I • fundCocharacter N) ∧
    Matrix.trace (I • fundCocharacter N) = 0 := by
  have hH : (fundCocharacter N).IsHermitian := by
    change (fundCocharacter N)ᴴ = fundCocharacter N
    unfold fundCocharacter
    rw [Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp
  refine ⟨hH, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, hH.eq, star_def, Complex.conj_I, neg_smul]
  · rw [Matrix.trace_smul, fundCocharacter_trace hN, smul_zero]

/-- **Exact Quadratic Trace of `H_N`:** `Tr(H_N²) = N(N - 1)` for every `N ≥ 1` (rational form). -/
theorem fundCocharacterRat_trace_sq {N : ℕ} (hN : 1 ≤ N) :
    Matrix.trace (fundCocharacterRat N * fundCocharacterRat N) = (N : ℚ) * ((N : ℚ) - 1) := by
  unfold fundCocharacterRat
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hsq : (∑ i : Fin N, (fundCocharacterDiag N i : ℚ) * (fundCocharacterDiag N i : ℚ)) =
      ((∑ i : Fin N, (fundCocharacterDiag N i) ^ 2 : ℤ) : ℚ) := by
    push_cast; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsq, sum_sq_fundCocharacterDiag_int hN]; push_cast; ring

/-- **Exact Quadratic Trace of `H_N`:** `Tr(H_N²) = N(N - 1)` for every `N ≥ 1` (complex form). -/
theorem fundCocharacter_trace_sq {N : ℕ} (hN : 1 ≤ N) :
    Matrix.trace (fundCocharacter N * fundCocharacter N) = (N : ℂ) * ((N : ℂ) - 1) := by
  unfold fundCocharacter
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hsq : (∑ i : Fin N, (fundCocharacterDiag N i : ℂ) * (fundCocharacterDiag N i : ℂ)) =
      ((∑ i : Fin N, (fundCocharacterDiag N i) ^ 2 : ℤ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsq, sum_sq_fundCocharacterDiag_int hN]; push_cast; ring

/-- Exact Chern–Weil coefficient of the normalized center cocharacter `H_N / N`:
`-(1 / (2 N²)) Tr(H_N²) = -(N - 1) / (2N)`. -/
theorem fundCocharacter_chernWeil_coeff {N : ℕ} (hN : 1 ≤ N) :
    -(1 / (2 * (N : ℚ) ^ 2)) * Matrix.trace (fundCocharacterRat N * fundCocharacterRat N) =
      -(((N : ℚ) - 1) / (2 * (N : ℚ))) := by
  rw [fundCocharacterRat_trace_sq hN]
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-! ### 3. Center-Generating `PSU(N)` Loop `γ_N(t) = exp((2πi t / N) H_N)` -/

/-- One-parameter subgroup `γ_N(t) = exp((2πi t / N) H_N)` in `SU(N)` generating the `ℤ_N` center
loop of `PSU(N) = SU(N) / ℤ_N`. -/
def psuNLoop (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (((2 * π * I * (t : ℂ)) / (N : ℂ)) • fundCocharacter N)

/-- Explicit diagonal form of `psuNLoop N t`. -/
theorem psuNLoop_eq_diagonal (N : ℕ) (t : ℝ) :
    psuNLoop N t = Matrix.diagonal (fun i =>
      Complex.exp (((2 * π * I * (t : ℂ)) / (N : ℂ)) * (fundCocharacterDiag N i : ℂ))) := by
  unfold psuNLoop fundCocharacter
  rw [← Matrix.diagonal_smul, exp_diagonal_complex]
  rfl

/-- For every `N ≥ 1` and `t : ℝ`, `γ_N(t) ∈ SU(N)` (unitary with determinant `1`). -/
theorem psuNLoop_mem_specialUnitaryGroup {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    psuNLoop N t ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  let θ : Fin N → ℝ := fun i => (2 * π * t / (N : ℝ)) * (fundCocharacterDiag N i : ℝ)
  have hsum : ∑ i : Fin N, θ i = 0 := by
    dsimp [θ]
    rw [← Finset.mul_sum]
    have hs : (∑ i : Fin N, (fundCocharacterDiag N i : ℝ)) = 0 := by
      exact_mod_cast sum_fundCocharacterDiag_int hN
    rw [hs, mul_zero]
  have harg : ((2 * π * I * (t : ℂ)) / (N : ℂ)) • fundCocharacter N =
      Matrix.diagonal (fun i => (θ i : ℂ) * I) := by
    unfold fundCocharacter
    rw [← Matrix.diagonal_smul]
    congr 1; ext i; dsimp [θ]; push_cast; ring
  unfold psuNLoop
  rw [harg]
  exact exp_diagonal_pureImag_mem_SU θ hsum

/-- At every integer `k : ℤ`, `γ_N(k) = e^{2πi k / N} I_N ∈ Z(SU(N))`. -/
theorem psuNLoop_at_int {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    psuNLoop N (k : ℝ) =
      Complex.exp (2 * π * I * (k : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [psuNLoop_eq_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1; ext i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  unfold fundCocharacterDiag
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hi
  · rw [Complex.ofReal_intCast]
    have hsplit : (2 * π * I * (k : ℂ)) / (N : ℂ) * ((-((N : ℤ) - 1) : ℤ) : ℂ) =
        2 * π * I * (k : ℂ) / (N : ℂ) + ((-k : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; field_simp [hN0]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [Complex.ofReal_intCast]; congr 1; push_cast; ring

/-- At `t = 1`, `γ_N(1) = e^{2πi / N} I_N` is the exact generator of `Z(SU(N)) ≅ ℤ_N`. -/
theorem psuNLoop_at_one {N : ℕ} (hN : 1 ≤ N) :
    psuNLoop N 1 = Complex.exp (2 * π * I / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simpa using psuNLoop_at_int hN 1

/-- For every `N ≥ 2`, `γ_N(t)` lies in the center `Z(SU(N))` (is a scalar multiple of `I_N`) if
and only if `t ∈ ℤ`. -/
theorem psuNLoop_scalar_iff_int {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    (∃ z : ℂ, psuNLoop N t = z • (1 : Matrix (Fin N) (Fin N) ℂ)) ↔ ∃ k : ℤ, t = (k : ℝ) := by
  constructor
  · rintro ⟨z, hz⟩
    rw [psuNLoop_eq_diagonal] at hz
    let i0 : Fin N := ⟨0, by omega⟩
    let last : Fin N := ⟨N - 1, by omega⟩
    have h0 := congrFun (congrFun hz i0) i0
    have hlast := congrFun (congrFun hz last) last
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h0 hlast
    have hd0 : fundCocharacterDiag N i0 = 1 := by
      unfold fundCocharacterDiag i0
      have : (0 : ℕ) + 1 ≠ N := by omega
      simp [this]
    have hdlast : fundCocharacterDiag N last = -((N : ℤ) - 1) := by
      unfold fundCocharacterDiag last
      simp [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rw [hd0] at h0
    rw [hdlast] at hlast
    have heq : Complex.exp (((2 * π * I * (t : ℂ)) / (N : ℂ)) * (1 : ℂ)) =
        Complex.exp (((2 * π * I * (t : ℂ)) / (N : ℂ)) * ((-((N : ℤ) - 1) : ℤ) : ℂ)) := by
      simpa using h0.trans hlast.symm
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2piI : (2 : ℂ) * π * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
    have hdiff : ((2 * π * I * (t : ℂ)) / (N : ℂ)) * (1 : ℂ) -
        ((2 * π * I * (t : ℂ)) / (N : ℂ)) * ((-((N : ℤ) - 1) : ℤ) : ℂ) =
        (2 * π * I) * (t : ℂ) := by
      push_cast; field_simp [hN0]; ring
    have htk : (2 * π * I) * (t : ℂ) = (2 * π * I) * (k : ℂ) := by
      rw [← hdiff, hk]; ring
    have htC : (t : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI htk
    exact ⟨k, Complex.ofReal_injective (by simpa using htC)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Complex.exp (2 * π * I * (k : ℂ) / (N : ℂ)), psuNLoop_at_int (by omega) k⟩

/-- Exact order-`N` center relation: for `k : ℤ`, `γ_N(k) = I_N` if and only if `N ∣ k`. -/
theorem psuNLoop_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    psuNLoop N (k : ℝ) = (1 : Matrix (Fin N) (Fin N) ℂ) ↔ (N : ℤ) ∣ k := by
  rw [psuNLoop_at_int hN k]
  constructor
  · intro h1
    let i0 : Fin N := ⟨0, by omega⟩
    have h0 := congrFun (congrFun h1 i0) i0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
    have harg : (2 * π * I * (k : ℂ) / (N : ℂ)) = (2 * π * I) * ((k : ℂ) / (N : ℂ)) := by ring
    rw [harg, Complex.exp_eq_one_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have h2piI : (2 : ℂ) * π * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
    have hdiv : ((k : ℂ) / (N : ℂ)) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc (2 : ℂ) * π * I * ((k : ℂ) / (N : ℂ)) = (m : ℂ) * (2 * π * I) := hm
        _ = (2 : ℂ) * π * I * (m : ℂ) := by ring
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (k : ℂ) = (N : ℂ) * (m : ℂ) := by
      have := congrArg (fun x : ℂ => x * (N : ℂ)) hdiv
      field_simp [hN0] at this; linear_combination this
    exact ⟨m, by exact_mod_cast hmul⟩
  · rintro ⟨m, rfl⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : 2 * π * I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) = (m : ℂ) * (2 * π * I) := by
      push_cast; field_simp [hN0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_smul]

/-! ### 4. Universal Coweight Mod-`ℤ` Second Chern Character Theorem -/

/-- Traceless `i 𝔰𝔲(N)` projection `H(lam) = diag(lam_i - (∑ lam_j)/N)` of an integer `U(N)`
coweight `lam : Fin N → ℤ`. -/
def tracelessCoweight (N : ℕ) (lam : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.diagonal (fun i => (lam i : ℚ) - (∑ j : Fin N, (lam j : ℚ)) / (N : ℚ))

/-- Complex traceless coweight `H(lam) ∈ i 𝔰𝔲(N)`. -/
def tracelessCoweightComplex (N : ℕ) (lam : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i => (lam i : ℂ) - (∑ j : Fin N, (lam j : ℂ)) / (N : ℂ))

/-- Integer-scaled traceless coweight `N · diag(lam) - (∑ lam_j) I_N`. -/
def scaledCoweight (N : ℕ) (lam : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.diagonal (fun i => (N : ℤ) * lam i - ∑ j : Fin N, lam j)

/-- `H(lam)` is traceless for every `N ≥ 1` and every coweight `lam : Fin N → ℤ`. -/
theorem tracelessCoweight_trace {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℤ) :
    Matrix.trace (tracelessCoweight N lam) = 0 := by
  unfold tracelessCoweight
  rw [Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]; ring

/-- Every integer coweight `lam : Fin N → ℤ` exponentiates to a center element of `SU(N)` with
exact center charge `∑ lam_j (mod N)`:
`exp(-2πi H(lam)) = e^{2πi (∑ lam_j) / N} I_N ∈ Z(SU(N))`. -/
theorem exp_neg_tracelessCoweight_center {N : ℕ} (lam : Fin N → ℤ) :
    NormedSpace.exp ((-(2 * π * I)) • tracelessCoweightComplex N lam) =
      Complex.exp (2 * π * I * ((∑ j : Fin N, lam j : ℤ) : ℂ) / (N : ℂ)) •
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
  unfold tracelessCoweightComplex
  rw [← Matrix.diagonal_smul, exp_diagonal_complex, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1; ext i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  have hsplit : -(2 * π * I) * ((lam i : ℂ) - (∑ j : Fin N, (lam j : ℂ)) / (N : ℂ)) =
      2 * π * I * ((∑ j : Fin N, lam j : ℤ) : ℂ) / (N : ℂ) +
        ((-lam i : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Elementary symmetric identity `(∑ a_i)² = ∑ a_i² + 2 ∑_{i < j} a_i a_j` on `Fin N`. -/
lemma sq_sum_eq_sum_sq_add_two_mul_pairs {R : Type*} [CommRing R] {N : ℕ} (a : Fin N → R) :
    (∑ i : Fin N, a i) ^ 2 =
      (∑ i : Fin N, a i ^ 2) +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), a i * a j := by
  have h1 : (∑ i : Fin N, a i) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, a i * a j := by
    rw [sq, Finset.sum_mul_sum]
  rw [h1]
  have hsplit : ∀ i : Fin N,
      ∑ j : Fin N, a i * a j =
        a i ^ 2 +
          (∑ j ∈ Finset.univ.filter (fun j => i < j), a i * a j) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i), a i * a j) := by
    intro i
    have htri : (Finset.univ : Finset (Fin N)) =
        {i} ∪ (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hd1 : Disjoint ({i} : Finset (Fin N))
        (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_singleton_left]
      simp
    have hd2 : Disjoint (Finset.univ.filter (fun j => i < j))
        (Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact lt_asymm h1 h2
    conv_lhs => rw [htri]
    rw [Finset.sum_union hd1, Finset.sum_singleton, Finset.sum_union hd2, sq, add_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j < i), a i * a j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), a i * a j := by
    calc (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j < i), a i * a j)
        = ∑ i : Fin N, ∑ j : Fin N, if j < i then a i * a j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then a i * a j else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (fun i => j < i), a j * a i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hswap]; ring

/-- Exact trace of `H(lam)²`: `Tr(H(lam)²) = ∑ lam_i² - (∑ lam_i)² / N`. -/
theorem tracelessCoweight_trace_sq {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℤ) :
    Matrix.trace (tracelessCoweight N lam * tracelessCoweight N lam) =
      (∑ i : Fin N, (lam i : ℚ) ^ 2) - (∑ i : Fin N, (lam i : ℚ)) ^ 2 / (N : ℚ) := by
  unfold tracelessCoweight
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  set s : ℚ := ∑ j : Fin N, (lam j : ℚ)
  have hexp : ∀ i : Fin N,
      ((lam i : ℚ) - s / (N : ℚ)) * ((lam i : ℚ) - s / (N : ℚ)) =
        (lam i : ℚ) ^ 2 - 2 * (s / (N : ℚ)) * (lam i : ℚ) + (s / (N : ℚ)) ^ 2 := fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (∑ i : Fin N, (lam i : ℚ) ^ 2) - 2 * (s / (N : ℚ)) * s + (N : ℚ) * (s / (N : ℚ)) ^ 2 =
    (∑ i : Fin N, (lam i : ℚ) ^ 2) - s ^ 2 / (N : ℚ)
  field_simp [hN0]; ring

/-- **Exact Coweight Chern–Weil Decomposition:**
`-(1 / 2) Tr(H(lam)²) = (∑_{i < j} lam_i lam_j) - ((N - 1) / (2N)) (∑ lam_i)²`. -/
theorem tracelessCoweight_chernWeil_exact {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℤ) :
    -(1 / 2 : ℚ) * Matrix.trace (tracelessCoweight N lam * tracelessCoweight N lam) =
      ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), lam i * lam j : ℤ) : ℚ) -
        (((N : ℚ) - 1) / (2 * (N : ℚ))) * ((∑ i : Fin N, lam i : ℤ) : ℚ) ^ 2 := by
  rw [tracelessCoweight_trace_sq hN lam]
  have hsq : ((∑ i : Fin N, lam i : ℤ) : ℚ) ^ 2 =
      (∑ i : Fin N, (lam i : ℚ) ^ 2) +
        2 * ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), lam i * lam j : ℤ) : ℚ) := by
    have hZ := sq_sum_eq_sum_sq_add_two_mul_pairs lam
    exact_mod_cast hZ
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : (∑ i : Fin N, (lam i : ℚ)) = ((∑ i : Fin N, lam i : ℤ) : ℚ) := by push_cast; rfl
  rw [hs]
  field_simp [hN0]
  linear_combination (N : ℚ) * hsq

/-- **Universal `PSU(N)` Coweight Mod-`ℤ` Theorem:** For every `N ≥ 1`, every integer coweight
`lam : Fin N → ℤ`, and every integer `k` representing its center charge
`(∑ lam_i) ≡ k [ZMOD N]`, the second Chern character coefficient `-(1 / 2) Tr(H(lam)²)` equals
`-((N - 1) / (2N)) k²` modulo `ℤ`. -/
theorem tracelessCoweight_chernWeil_mod_int {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℤ) {k : ℤ}
    (hk : (∑ i : Fin N, lam i) ≡ k [ZMOD (N : ℤ)]) :
    ∃ m : ℤ,
      -(1 / 2 : ℚ) * Matrix.trace (tracelessCoweight N lam * tracelessCoweight N lam) -
        (-(((N : ℚ) - 1) / (2 * (N : ℚ))) * (k : ℚ) ^ 2) = (m : ℚ) := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk.symm
  have hs : (∑ i : Fin N, lam i) = k + (N : ℤ) * q := by linarith
  have h2dvd : (2 : ℤ) ∣ ((N : ℤ) * ((N : ℤ) - 1)) := by
    rcases Int.even_or_odd (N : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * ((N : ℤ) - 1), by rw [ht]; ring⟩
    · exact ⟨(N : ℤ) * t, by rw [ht]; ring⟩
  obtain ⟨r, hr⟩ := h2dvd
  refine ⟨(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), lam i * lam j) -
      ((N : ℤ) - 1) * k * q - r * q ^ 2, ?_⟩
  rw [tracelessCoweight_chernWeil_exact hN lam, hs]
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrQ : (N : ℚ) * ((N : ℚ) - 1) = 2 * (r : ℚ) := by exact_mod_cast hr
  push_cast
  field_simp [hN0]
  linear_combination -((N : ℚ) * (q : ℚ) ^ 2) * hrQ

/-- Equivalent integer-scaled coweight form: for `scaledCoweight N lam = N diag(lam) - (∑ lam_i) I_N`
with `(∑ lam_i) ≡ k [ZMOD N]`,
`-(1 / (2 N²)) Tr(scaledCoweight(lam)²) ≡ -((N - 1) / (2N)) k² (mod ℤ)`. -/
theorem scaledCoweight_chernWeil_mod_int {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℤ) {k : ℤ}
    (hk : (∑ i : Fin N, lam i) ≡ k [ZMOD (N : ℤ)]) :
    ∃ m : ℤ,
      -(1 / (2 * (N : ℚ) ^ 2)) *
          ((Matrix.trace (scaledCoweight N lam * scaledCoweight N lam) : ℤ) : ℚ) -
        (-(((N : ℚ) - 1) / (2 * (N : ℚ))) * (k : ℚ) ^ 2) = (m : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : -(1 / (2 * (N : ℚ) ^ 2)) *
      ((Matrix.trace (scaledCoweight N lam * scaledCoweight N lam) : ℤ) : ℚ) =
      -(1 / 2 : ℚ) * Matrix.trace (tracelessCoweight N lam * tracelessCoweight N lam) := by
    unfold scaledCoweight tracelessCoweight
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Matrix.trace_diagonal]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hN0]
  rw [hrel]
  exact tracelessCoweight_chernWeil_mod_int hN lam hk

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
