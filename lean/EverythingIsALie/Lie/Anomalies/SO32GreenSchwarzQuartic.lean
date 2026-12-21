/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# First-Principles 10D Green–Schwarz `SO(32)` Quartic & Sextic Trace Factorization

Derives the 10D Green–Schwarz `SO(32)` anomaly-cancellation factorization directly from explicit
skew-symmetric `2m × 2m` Cartan matrices and the `D_m = 𝔰𝔬(2m)` root-system eigenvalue sums for
arbitrary rank `m : ℕ` and `x : Fin m → ℚ`:

- `soEvenCartanMatrix_traces`: connects the explicit skew-symmetric Cartan matrix
  `X = ⊕_{i=0}^{m-1} x_i J₂ ∈ 𝔰𝔬(2m)` directly to `fundTrace2`, `fundTrace4`, and `fundTrace6`.
- `so_even_adjTrace2_eq`: `adjTrace2 x = (2m - 2) * fundTrace2 x` (`h^∨(D_m) = 2m - 2`).
- `so_even_adjTrace4_factorization`:
  `adjTrace4 x = (2m - 8) * fundTrace4 x + 3 * (fundTrace2 x)²`.
- `so_even_adjTrace6_factorization`:
  `adjTrace6 x = (2m - 32) * fundTrace6 x + 15 * fundTrace2 x * fundTrace4 x`.
- `green_schwarz_quartic_cancellation_forces_so32`: proves that both the quartic anomaly
  coefficient `(2m - 8) - 24` and the sextic coefficient `2m - 32` vanish if and only if
  `2m = 32` (`m = 16`, i.e., `SO(32)`), yielding both the pure-square factorization
  `adjTrace4 x - 24 * fundTrace4 x = 3 * (fundTrace2 x)²` and the full Green–Schwarz cubic
  relation `adjTrace6 x = (1/48) adjTrace2 x * adjTrace4 x - (1/14400) (adjTrace2 x)³`,
  together with a strict non-vacuity converse for all `1 ≤ m`.
-/

namespace EverythingIsALie.Lie.Anomalies
open scoped Matrix BigOperators

/-- Explicit block-diagonal skew-symmetric Cartan matrix `X = ⊕_{i=0}^{m-1} x_i J₂ ∈ 𝔰𝔬(2m)`
acting on `Fin m × Fin 2` (with `J₂ = [[0, -1], [1, 0]]`). -/
def soEvenCartanMatrix {m : ℕ} (x : Fin m → ℚ) : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ :=
  fun p q =>
    if p.1 = q.1 then
      if p.2 = 0 ∧ q.2 = 1 then -x p.1
      else if p.2 = 1 ∧ q.2 = 0 then x p.1
      else 0
    else 0

/-- Unsigned fundamental quadratic trace `Tr_fund((-iX)²) = 2 ∑_i x_i²` of `X ∈ 𝔰𝔬(2m)`. -/
def fundTrace2 {m : ℕ} (x : Fin m → ℚ) : ℚ :=
  2 * ∑ i : Fin m, (x i) ^ 2

/-- Unsigned fundamental quartic trace `Tr_fund((-iX)⁴) = 2 ∑_i x_i⁴` of `X ∈ 𝔰𝔬(2m)`. -/
def fundTrace4 {m : ℕ} (x : Fin m → ℚ) : ℚ :=
  2 * ∑ i : Fin m, (x i) ^ 4

/-- Unsigned fundamental sextic trace `Tr_fund((-iX)⁶) = 2 ∑_i x_i⁶` of `X ∈ 𝔰𝔬(2m)`. -/
def fundTrace6 {m : ℕ} (x : Fin m → ℚ) : ℚ :=
  2 * ∑ i : Fin m, (x i) ^ 6

/-- Adjoint quadratic trace `Tr_adj((-iX)²) = ∑_{α ∈ Φ(D_m)} α(x)²` summed over all roots
`{±(x_i + x_j), ±(x_i - x_j) | i < j}` of `D_m = 𝔰𝔬(2m)`. -/
def adjTrace2 {m : ℕ} (x : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then 2 * ((x i + x j) ^ 2 + (x i - x j) ^ 2) else 0

/-- Adjoint quartic trace `Tr_adj((-iX)⁴) = ∑_{α ∈ Φ(D_m)} α(x)⁴` summed over all roots
`{±(x_i + x_j), ±(x_i - x_j) | i < j}` of `D_m = 𝔰𝔬(2m)`. -/
def adjTrace4 {m : ℕ} (x : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then 2 * ((x i + x j) ^ 4 + (x i - x j) ^ 4) else 0

/-- Adjoint sextic trace `Tr_adj((-iX)⁶) = ∑_{α ∈ Φ(D_m)} α(x)⁶` summed over all roots
`{±(x_i + x_j), ±(x_i - x_j) | i < j}` of `D_m = 𝔰𝔬(2m)`. -/
def adjTrace6 {m : ℕ} (x : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then 2 * ((x i + x j) ^ 6 + (x i - x j) ^ 6) else 0

/-- `soEvenCartanMatrix x` is skew-symmetric (`X ∈ 𝔰𝔬(2m)`), its square is the diagonal matrix
`diag(-(x_i)²)`, and its matrix traces match `fundTrace2`, `fundTrace4`, and `fundTrace6`
identically for every rank `m : ℕ` and every `x : Fin m → ℚ`. -/
theorem soEvenCartanMatrix_traces {m : ℕ} (x : Fin m → ℚ) :
    (soEvenCartanMatrix x)ᵀ = -soEvenCartanMatrix x ∧
    soEvenCartanMatrix x * soEvenCartanMatrix x =
      Matrix.diagonal (fun p : Fin m × Fin 2 => -(x p.1) ^ 2) ∧
    -Matrix.trace (soEvenCartanMatrix x * soEvenCartanMatrix x) = fundTrace2 x ∧
    Matrix.trace ((soEvenCartanMatrix x) ^ 4) = fundTrace4 x ∧
    -Matrix.trace ((soEvenCartanMatrix x) ^ 6) = fundTrace6 x := by
  have hSkew : (soEvenCartanMatrix x)ᵀ = -soEvenCartanMatrix x := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.transpose_apply, Matrix.neg_apply, soEvenCartanMatrix]
    by_cases hij : i = j
    · subst hij
      fin_cases a <;> fin_cases b <;> simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hSq : soEvenCartanMatrix x * soEvenCartanMatrix x =
      Matrix.diagonal (fun p : Fin m × Fin 2 => -(x p.1) ^ 2) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ k : Fin m,
        (∑ c : Fin 2, soEvenCartanMatrix x (i, a) (k, c) * soEvenCartanMatrix x (k, c) (j, b)) =
          if k = i then
            ∑ c : Fin 2, soEvenCartanMatrix x (i, a) (i, c) * soEvenCartanMatrix x (i, c) (j, b)
          else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp
      · have hik : i ≠ k := Ne.symm hki
        rw [if_neg hki]
        exact Finset.sum_eq_zero fun c _ => by simp [soEvenCartanMatrix, hik]
    rw [Finset.sum_congr rfl (fun k _ => hinner k)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two]
    by_cases hij : i = j
    · subst hij
      fin_cases a <;> fin_cases b <;>
        simp [soEvenCartanMatrix, Matrix.diagonal] <;> ring
    · fin_cases a <;> fin_cases b <;>
        simp [soEvenCartanMatrix, Matrix.diagonal, hij]
  have hPow2 : (soEvenCartanMatrix x) ^ 2 =
      Matrix.diagonal (fun p : Fin m × Fin 2 => -(x p.1) ^ 2) := by
    rw [sq, hSq]
  have hPow4 : (soEvenCartanMatrix x) ^ 4 =
      Matrix.diagonal (fun p : Fin m × Fin 2 => (x p.1) ^ 4) := by
    have h4 : (soEvenCartanMatrix x) ^ 4 =
        (soEvenCartanMatrix x) ^ 2 * (soEvenCartanMatrix x) ^ 2 := by
      rw [← pow_add]
    rw [h4, hPow2, Matrix.diagonal_mul_diagonal]
    congr 1; ext p; ring
  have hPow6 : (soEvenCartanMatrix x) ^ 6 =
      Matrix.diagonal (fun p : Fin m × Fin 2 => -(x p.1) ^ 6) := by
    have h6 : (soEvenCartanMatrix x) ^ 6 =
        (soEvenCartanMatrix x) ^ 4 * (soEvenCartanMatrix x) ^ 2 := by
      rw [← pow_add]
    rw [h6, hPow4, hPow2, Matrix.diagonal_mul_diagonal]
    congr 1; ext p; ring
  have hTr2 : -Matrix.trace (soEvenCartanMatrix x * soEvenCartanMatrix x) = fundTrace2 x := by
    rw [hSq, Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, fundTrace2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hTr4 : Matrix.trace ((soEvenCartanMatrix x) ^ 4) = fundTrace4 x := by
    rw [hPow4, Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, fundTrace4, Finset.sum_add_distrib]
    ring
  have hTr6 : -Matrix.trace ((soEvenCartanMatrix x) ^ 6) = fundTrace6 x := by
    rw [hPow6, Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, fundTrace6, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  exact ⟨hSkew, hSq, hTr2, hTr4, hTr6⟩

/-- Symmetry reduction for double sums over strict upper triangles `i < j`:
for any symmetric kernel `g i j = g j i`,
`2 ∑_{i < j} g i j = (∑_i ∑_j g i j) - ∑_i g i i`. -/
private theorem two_mul_sum_lt_eq_sum_sub_diag {m : ℕ} (g : Fin m → Fin m → ℚ)
    (hSym : ∀ i j, g i j = g j i) :
    2 * (∑ i : Fin m, ∑ j : Fin m, if i < j then g i j else 0) =
      (∑ i : Fin m, ∑ j : Fin m, g i j) - ∑ i : Fin m, g i i := by
  have hsplit : ∀ i j : Fin m,
      g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) +
        (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      have h2 : i ≠ j := ne_of_lt hlt
      simp [hlt, h1, h2]
    · simp
    · have h1 : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      have h2 : i ≠ j := ne_of_gt hgt
      simp [hgt, h1, h2]
  have htotal : (∑ i : Fin m, ∑ j : Fin m, g i j) =
      (∑ i : Fin m, ∑ j : Fin m, if i < j then g i j else 0) +
      (∑ i : Fin m, ∑ j : Fin m, if j < i then g i j else 0) +
      (∑ i : Fin m, ∑ j : Fin m, if i = j then g i j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact hsplit i j
  have hflip : (∑ i : Fin m, ∑ j : Fin m, if j < i then g i j else 0) =
      (∑ i : Fin m, ∑ j : Fin m, if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hSym j i]
  have hdiag : (∑ i : Fin m, ∑ j : Fin m, if i = j then g i j else 0) =
      ∑ i : Fin m, g i i := by
    apply Finset.sum_congr rfl; intro i _
    simp
  rw [hflip, hdiag] at htotal
  linarith

private theorem sum_const_fin {m : ℕ} (f : Fin m → ℚ) :
    (∑ i : Fin m, ∑ _j : Fin m, f i) = (m : ℚ) * ∑ i : Fin m, f i := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

private theorem sum_const_fin_right {m : ℕ} (f : Fin m → ℚ) :
    (∑ _i : Fin m, ∑ j : Fin m, f j) = (m : ℚ) * ∑ j : Fin m, f j := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact quadratic Casimir / dual Coxeter identity for `D_m = 𝔰𝔬(2m)`:
for every rank `m : ℕ` and every Cartan vector `x : Fin m → ℚ`,
`Tr_adj((-iX)²) = (2m - 2) * Tr_fund((-iX)²)`, deriving `h^∨(D_m) = 2m - 2` directly from the
`D_m` root system. -/
theorem so_even_adjTrace2_eq {m : ℕ} (x : Fin m → ℚ) :
    adjTrace2 x = (2 * (m : ℚ) - 2) * fundTrace2 x := by
  let g : Fin m → Fin m → ℚ := fun i j => 2 * ((x i + x j) ^ 2 + (x i - x j) ^ 2)
  have hSym : ∀ i j, g i j = g j i := fun i j => by dsimp only [g]; ring
  have h2 := two_mul_sum_lt_eq_sum_sub_diag g hSym
  have hExpand : ∀ i j, g i j = 4 * (x i) ^ 2 + 4 * (x j) ^ 2 := fun i j => by
    dsimp only [g]; ring
  have hDiag : ∀ i, g i i = 8 * (x i) ^ 2 := fun i => by dsimp only [g]; ring
  have hSum : (∑ i : Fin m, ∑ j : Fin m, g i j) =
      8 * (m : ℚ) * ∑ i : Fin m, (x i) ^ 2 := by
    simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_const_fin, sum_const_fin_right]
    ring
  have hDiagSum : (∑ i : Fin m, g i i) = 8 * ∑ i : Fin m, (x i) ^ 2 := by
    simp_rw [hDiag, ← Finset.mul_sum]
  change 2 * adjTrace2 x = _ at h2
  rw [hSum, hDiagSum] at h2
  unfold fundTrace2
  linarith

/-- Exact quartic trace factorization for `D_m = 𝔰𝔬(2m)`:
for every rank `m : ℕ` and every Cartan vector `x : Fin m → ℚ`,
`Tr_adj((-iX)⁴) = (2m - 8) * Tr_fund((-iX)⁴) + 3 * (Tr_fund((-iX)²))²`. -/
theorem so_even_adjTrace4_factorization {m : ℕ} (x : Fin m → ℚ) :
    adjTrace4 x = (2 * (m : ℚ) - 8) * fundTrace4 x + 3 * (fundTrace2 x) ^ 2 := by
  let g : Fin m → Fin m → ℚ := fun i j => 2 * ((x i + x j) ^ 4 + (x i - x j) ^ 4)
  have hSym : ∀ i j, g i j = g j i := fun i j => by dsimp only [g]; ring
  have h2 := two_mul_sum_lt_eq_sum_sub_diag g hSym
  have hExpand : ∀ i j, g i j =
      4 * (x i) ^ 4 + 24 * ((x i) ^ 2 * (x j) ^ 2) + 4 * (x j) ^ 4 := fun i j => by
    dsimp only [g]; ring
  have hDiag : ∀ i, g i i = 32 * (x i) ^ 4 := fun i => by dsimp only [g]; ring
  have hSum : (∑ i : Fin m, ∑ j : Fin m, g i j) =
      8 * (m : ℚ) * (∑ i : Fin m, (x i) ^ 4) + 24 * (∑ i : Fin m, (x i) ^ 2) ^ 2 := by
    simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_const_fin, sum_const_fin_right]
    ring
  have hDiagSum : (∑ i : Fin m, g i i) = 32 * ∑ i : Fin m, (x i) ^ 4 := by
    simp_rw [hDiag, ← Finset.mul_sum]
  change 2 * adjTrace4 x = _ at h2
  rw [hSum, hDiagSum] at h2
  unfold fundTrace4 fundTrace2
  linarith

/-- Exact sextic trace factorization for `D_m = 𝔰𝔬(2m)`:
for every rank `m : ℕ` and every Cartan vector `x : Fin m → ℚ`,
`Tr_adj((-iX)⁶) = (2m - 32) * Tr_fund((-iX)⁶) + 15 * Tr_fund((-iX)²) * Tr_fund((-iX)⁴)`.
The irreducible `Tr_fund((-iX)⁶)` coefficient is identically `2m - 32`, vanishing uniquely at
`2m = 32` (`SO(32)`). -/
theorem so_even_adjTrace6_factorization {m : ℕ} (x : Fin m → ℚ) :
    adjTrace6 x =
      (2 * (m : ℚ) - 32) * fundTrace6 x + 15 * fundTrace2 x * fundTrace4 x := by
  let g : Fin m → Fin m → ℚ := fun i j => 2 * ((x i + x j) ^ 6 + (x i - x j) ^ 6)
  have hSym : ∀ i j, g i j = g j i := fun i j => by dsimp only [g]; ring
  have h2 := two_mul_sum_lt_eq_sum_sub_diag g hSym
  have hExpand : ∀ i j, g i j =
      4 * (x i) ^ 6 + 60 * ((x i) ^ 4 * (x j) ^ 2) +
      60 * ((x i) ^ 2 * (x j) ^ 4) + 4 * (x j) ^ 6 := fun i j => by
    dsimp only [g]; ring
  have hDiag : ∀ i, g i i = 128 * (x i) ^ 6 := fun i => by dsimp only [g]; ring
  have hSum : (∑ i : Fin m, ∑ j : Fin m, g i j) =
      8 * (m : ℚ) * (∑ i : Fin m, (x i) ^ 6) +
        120 * (∑ i : Fin m, (x i) ^ 2) * (∑ i : Fin m, (x i) ^ 4) := by
    simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_const_fin, sum_const_fin_right]
    ring
  have hDiagSum : (∑ i : Fin m, g i i) = 128 * ∑ i : Fin m, (x i) ^ 6 := by
    simp_rw [hDiag, ← Finset.mul_sum]
  change 2 * adjTrace6 x = _ at h2
  rw [hSum, hDiagSum] at h2
  unfold fundTrace6 fundTrace4 fundTrace2
  linarith

/-- First-principles 10D Green–Schwarz `SO(32)` uniqueness directly from the `D_m = 𝔰𝔬(2m)`
root-system eigenvalue sums:
1. The quartic anomaly-cancellation coefficient `(2m - 8) - 24` vanishes if and only if
   `2m = 32` (`m = 16`);
2. For every rank `1 ≤ m`, pure-square quartic factorization
   `∀ x : Fin m → ℚ, adjTrace4 x - 24 * fundTrace4 x = 3 * (fundTrace2 x)²` holds if and only if
   `2m = 32` (non-vacuous bidirectional equivalence);
3. For every rank `1 ≤ m`, irreducible sextic vanishing
   `∀ x : Fin m → ℚ, adjTrace6 x = 15 * fundTrace2 x * fundTrace4 x` holds if and only if
   `2m = 32`;
4. At `m = 16` (`SO(32)`), for every Cartan vector `x : Fin 16 → ℚ`:
   - `adjTrace2 x = 30 * fundTrace2 x` (`h^∨(D₁₆) = 30`),
   - `adjTrace4 x - 24 * fundTrace4 x = 3 * (fundTrace2 x)²`,
   - `adjTrace6 x = 15 * fundTrace2 x * fundTrace4 x`, and
   - `adjTrace6 x = (1 / 48) * adjTrace2 x * adjTrace4 x - (1 / 14400) * (adjTrace2 x)³`
     (exact 10D Green–Schwarz 12-form cubic trace relation). -/
theorem green_schwarz_quartic_cancellation_forces_so32 :
    (∀ m : ℕ, ((2 * (m : ℚ) - 8) - 24 = 0 ↔ 2 * m = 32)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((∀ x : Fin m → ℚ, adjTrace4 x - 24 * fundTrace4 x = 3 * (fundTrace2 x) ^ 2) ↔
        2 * m = 32)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((∀ x : Fin m → ℚ, adjTrace6 x = 15 * fundTrace2 x * fundTrace4 x) ↔
        2 * m = 32)) ∧
    (∀ x : Fin 16 → ℚ,
      adjTrace2 x = 30 * fundTrace2 x ∧
      adjTrace4 x - 24 * fundTrace4 x = 3 * (fundTrace2 x) ^ 2 ∧
      adjTrace6 x = 15 * fundTrace2 x * fundTrace4 x ∧
      adjTrace6 x =
        (1 / 48 : ℚ) * adjTrace2 x * adjTrace4 x - (1 / 14400 : ℚ) * (adjTrace2 x) ^ 3) := by
  have hCoeff : ∀ m : ℕ, ((2 * (m : ℚ) - 8) - 24 = 0 ↔ 2 * m = 32) := by
    intro m
    constructor
    · intro h
      have hm : (m : ℚ) = 16 := by linarith
      have hmNat : m = 16 := by exact_mod_cast hm
      omega
    · intro h
      have hmNat : m = 16 := by omega
      subst hmNat
      norm_num
  have hUnit4 : ∀ (m : ℕ) (hm : 1 ≤ m),
      let e0 : Fin m → ℚ := fun i => if i.val = 0 then 1 else 0
      fundTrace4 e0 = 2 ∧ fundTrace6 e0 = 2 := by
    intro m hm e0
    have h4 : (∑ i : Fin m, (e0 i) ^ 4) = 1 := by
      have hterm : ∀ i : Fin m, (e0 i) ^ 4 = if i = ⟨0, hm⟩ then 1 else 0 := by
        intro i
        by_cases h0 : i = ⟨0, hm⟩
        · subst h0; simp [e0]
        · have hv : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          simp [e0, h0, hv]
      simp_rw [hterm]
      simp
    have h6 : (∑ i : Fin m, (e0 i) ^ 6) = 1 := by
      have hterm : ∀ i : Fin m, (e0 i) ^ 6 = if i = ⟨0, hm⟩ then 1 else 0 := by
        intro i
        by_cases h0 : i = ⟨0, hm⟩
        · subst h0; simp [e0]
        · have hv : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          simp [e0, h0, hv]
      simp_rw [hterm]
      simp
    exact ⟨by unfold fundTrace4; rw [h4]; norm_num, by unfold fundTrace6; rw [h6]; norm_num⟩
  refine ⟨hCoeff, ?_, ?_, ?_⟩
  · intro m hm
    constructor
    · intro hall
      let e0 : Fin m → ℚ := fun i => if i.val = 0 then 1 else 0
      have he0 := hall e0
      have hfac := so_even_adjTrace4_factorization e0
      have hf4 : fundTrace4 e0 = 2 := (hUnit4 m hm).1
      have hc : (2 * (m : ℚ) - 8) - 24 = 0 := by
        rw [hfac, hf4] at he0
        linarith
      exact (hCoeff m).mp hc
    · intro h32 x
      have hc : (2 * (m : ℚ) - 8) - 24 = 0 := (hCoeff m).mpr h32
      have hm16 : (m : ℚ) = 16 := by linarith
      have hfac := so_even_adjTrace4_factorization x
      rw [hm16] at hfac
      linarith
  · intro m hm
    constructor
    · intro hall
      let e0 : Fin m → ℚ := fun i => if i.val = 0 then 1 else 0
      have he0 := hall e0
      have hfac := so_even_adjTrace6_factorization e0
      have hf6 : fundTrace6 e0 = 2 := (hUnit4 m hm).2
      have hc : (2 * (m : ℚ) - 8) - 24 = 0 := by
        rw [hfac, hf6] at he0
        linarith
      exact (hCoeff m).mp hc
    · intro h32 x
      have hc : (2 * (m : ℚ) - 8) - 24 = 0 := (hCoeff m).mpr h32
      have hm16 : (m : ℚ) = 16 := by linarith
      have hfac := so_even_adjTrace6_factorization x
      rw [hm16] at hfac
      linarith
  · intro x
    have h2 : adjTrace2 x = 30 * fundTrace2 x := by
      have := so_even_adjTrace2_eq x
      norm_num at this
      exact this
    have h4 : adjTrace4 x = 24 * fundTrace4 x + 3 * (fundTrace2 x) ^ 2 := by
      have := so_even_adjTrace4_factorization x
      norm_num at this
      exact this
    have h6 : adjTrace6 x = 15 * fundTrace2 x * fundTrace4 x := by
      have := so_even_adjTrace6_factorization x
      norm_num at this
      exact this
    refine ⟨h2, by linarith, h6, ?_⟩
    rw [h2, h4, h6]
    ring

end EverythingIsALie.Lie.Anomalies