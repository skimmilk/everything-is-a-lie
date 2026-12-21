/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.Invariants.WRTSurgeryInvariantsBase

/-!
# Lens Space WRT Invariants & Homotopy-Equivalent Separation `L(7; 1)` vs. `L(7; 2)`

Establishes exact lens-space Witten–Reshetikhin–Turaev invariants for `SU(2)_k` Chern–Simons
theory and proves framing-independent separation of the homotopy-equivalent non-homeomorphic
lens spaces `L(7; 1)` and `L(7; 2)`:

1. **Single-Framing `L(p; 1)`, Universal Odd-Level `ℝℙ³` Selection Rule, & Low-Level Benchmarks:**
   Proves `wrtSU2 k [p] = ∑_j S_{0,j}² θ_j^p`, `‖wrtSU2 k [p]‖ ≤ 1`, the universal odd-level
   selection rule `wrtSU2 k [2] = 0` (`Z_{SU(2)_k}(ℝℙ³) = 0` for all odd `k`), and exact
   closed-form evaluations at `k = 1, 2, 3` including `wrtSU2 1 [p] = (1 + i^p) / 2`.
2. **Exact Brody–Reidemeister Separation of Homotopy-Equivalent Lens Spaces `L(7; 1)` vs. `L(7; 2)`:**
   Exhibits the continued-fraction `SL(2, ℤ)` matrices `[7]` (`7/1`) and `[4, 2]` (`7/2 = 4 - 1/2`),
   proves `wrtSU2 5 [7] = (1 - i)/2` (`‖·‖ = 1/√2`) and `wrtSU2 5 [4, 2] = 0` (`‖·‖ = 0`),
   establishing framing-independent modulus separation `‖wrtSU2 5 [7]‖ ≠ ‖wrtSU2 5 [4, 2]‖`
   and `‖wrtSU2 5 [-7]‖ ≠ ‖wrtSU2 5 [-4, -2]‖`.
-/

namespace EverythingIsALie.TQFT.WRTSurgery
open EverythingIsALie.GeneralizedSymmetries

open scoped Matrix BigOperators
open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT
open EverythingIsALie.TQFT.EvenAbelianTQFT EverythingIsALie.TQFT.NonGroupMTC
open EverythingIsALie.TQFT.SU2LevelK

/-! ### 1. Single-Framing `L(p; 1)`, Odd-Level `ℝℙ³` Selection Rule, & Low-Level Evaluations -/

/-- **Exact Single-Framing `L(p; 1)` Formula:** `wrtSU2 k [p] = ∑_j S_{0,j}² θ_j^p`. -/
theorem wrtSU2_lens_single (k : ℕ) (p : ℤ) :
    wrtSU2 k [p] = ∑ j : Fin (k + 1), (su2kS k 0 j) ^ 2 * (su2kTwist k j) ^ p := by
  unfold wrtSU2
  rw [su2kSurgeryMatrix_singleton, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow : (su2kS k * su2kTPow k p) 0 j = su2kS k 0 j * (su2kTwist k j) ^ p := by
    simp [su2kTPow, Matrix.mul_diagonal]
  have hsym : su2kS k j 0 = su2kS k 0 j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (su2kS_symm k) 0) j
  rw [hrow, hsym]; ring

theorem wrtSU2_lens_single_neg (k : ℕ) (p : ℤ) : wrtSU2 k [-p] = star (wrtSU2 k [p]) := by
  simpa using wrtSU2_orientation_reversal k [p]

theorem wrtSU2_lens_single_norm_le_one {k : ℕ} (hk : 1 ≤ k) (p : ℤ) : ‖wrtSU2 k [p]‖ ≤ 1 := by
  rw [wrtSU2_lens_single]
  have hθnorm : ∀ j : Fin (k + 1), ‖(su2kTwist k j) ^ p‖ = 1 := fun j => by
    rw [norm_zpow]
    have h1 : ‖su2kTwist k j‖ = 1 := by
      unfold su2kTwist
      rw [show 2 * Real.pi * Complex.I * (((j.1 * (j.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2))) =
          (((2 * Real.pi * (((j.1 * (j.1 + 2) : ℕ) : ℝ) / (4 * ((k : ℝ) + 2))) : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_zpow]
  have hSsq : ∀ j : Fin (k + 1), ‖(su2kS k 0 j) ^ 2‖ = ((su2kS k 0 j) ^ 2).re := fun j => by
    have hreal : su2kS k 0 j = ((Real.sqrt (2 / ((k : ℝ) + 2)) *
        Real.sin (Real.pi * ((j.1 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
      simp [su2kS, Matrix.of_apply]
    rw [hreal, ← Complex.ofReal_pow, Complex.norm_of_nonneg (sq_nonneg _), Complex.ofReal_re]
  calc ‖∑ j : Fin (k + 1), (su2kS k 0 j) ^ 2 * (su2kTwist k j) ^ p‖
      ≤ ∑ j : Fin (k + 1), ‖(su2kS k 0 j) ^ 2 * (su2kTwist k j) ^ p‖ := norm_sum_le _ _
    _ = ∑ j : Fin (k + 1), ((su2kS k 0 j) ^ 2).re :=
        Finset.sum_congr rfl fun j _ => by rw [norm_mul, hθnorm j, mul_one, hSsq j]
    _ = (∑ j : Fin (k + 1), (su2kS k 0 j) ^ 2).re := by rw [Complex.re_sum]
    _ = (verlindeDimSU2 k 0).re := by congr 1
    _ = 1 := by rw [verlindeDimSU2_zero hk, Complex.one_re]

/-- **Universal Odd-Level `ℝℙ³` Selection Rule:** For every odd level `k`, `Z_{SU(2)_k}(ℝℙ³) = 0`,
reflecting the anomalous `ℤ_2` 1-form symmetry of `SU(2)_k` at odd `k`. -/
theorem wrtSU2_RP3_eq_zero_of_odd {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) : wrtSU2 k [2] = 0 := by
  rcases hodd with ⟨m, rfl⟩
  rw [wrtSU2_lens_single]
  let σ : Equiv.Perm (Fin (2 * m + 1 + 1)) :=
    { toFun := fun j => ⟨2 * m + 1 - j.1, by omega⟩
      invFun := fun j => ⟨2 * m + 1 - j.1, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  have hS : ∀ j : Fin (2 * m + 1 + 1), su2kS (2 * m + 1) 0 (σ j) = su2kS (2 * m + 1) 0 j := fun j => by
    simp only [su2kS, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_add, one_mul, σ, Equiv.coe_fn_mk]
    congr 2
    have hsub : ((2 * m + 1 - j.1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 - (j.1 : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hK0 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    rw [hsub, show Real.pi * (2 * (m : ℝ) + 1 - (j.1 : ℝ) + 1) / ((2 * m + 1 : ℕ) + 2) =
        Real.pi - Real.pi * ((j.1 : ℝ) + 1) / ((2 * m + 1 : ℕ) + 2) by
      push_cast; field_simp [hK0]; ring, Real.sin_pi_sub]
  have hT2 : ∀ j : Fin (2 * m + 1 + 1),
      (su2kTwist (2 * m + 1) (σ j)) ^ (2 : ℤ) = -((su2kTwist (2 * m + 1) j) ^ (2 : ℤ)) := fun j => by
    simp only [su2kTwist, ← Complex.exp_int_mul, σ, Equiv.coe_fn_mk]
    have hsub : ((2 * m + 1 - j.1 : ℕ) : ℂ) = 2 * (m : ℂ) + 1 - (j.1 : ℂ) := by
      have hr : ((2 * m + 1 - j.1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 - (j.1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      exact_mod_cast hr
    have hK0 : (2 * (m : ℂ) + 3) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 3).ne'
    have harg : (2 : ℤ) * (2 * Real.pi * Complex.I *
        ((((2 * m + 1 - j.1) * (2 * m + 1 - j.1 + 2) : ℕ) : ℝ) / (4 * (((2 * m + 1 : ℕ) : ℝ) + 2)))) =
      (2 : ℤ) * (2 * Real.pi * Complex.I *
        (((j.1 * (j.1 + 2) : ℕ) : ℝ) / (4 * (((2 * m + 1 : ℕ) : ℝ) + 2)))) +
      (((m : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast; rw [hsub, show (2 * (m : ℂ) + 1 + 2) = 2 * (m : ℂ) + 3 by ring]
      field_simp [hK0]; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one]
  have hneg : ∑ j : Fin (2 * m + 1 + 1), (su2kS (2 * m + 1) 0 j) ^ 2 * (su2kTwist (2 * m + 1) j) ^ (2 : ℤ) =
      -(∑ j : Fin (2 * m + 1 + 1), (su2kS (2 * m + 1) 0 j) ^ 2 * (su2kTwist (2 * m + 1) j) ^ (2 : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv σ
      (fun j => (su2kS (2 * m + 1) 0 j) ^ 2 * (su2kTwist (2 * m + 1) j) ^ (2 : ℤ))
      (fun j => -((su2kS (2 * m + 1) 0 j) ^ 2 * (su2kTwist (2 * m + 1) j) ^ (2 : ℤ)))
      (fun j => by rw [hS j, hT2 j, mul_neg, neg_neg])
  have h2 : (2 : ℂ) * ∑ j : Fin (2 * m + 1 + 1),
      (su2kS (2 * m + 1) 0 j) ^ 2 * (su2kTwist (2 * m + 1) j) ^ (2 : ℤ) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Exact `k = 1` (`Semion`) Formula for All `L(p; 1)`:** `wrtSU2 1 [p] = (1 + i^p) / 2`. -/
theorem wrtSU2_k1_lens (p : ℤ) : wrtSU2 1 [p] = (1 + Complex.I ^ p) / 2 := by
  have hm := su2_level1_semion_match
  have hS0 : su2kS 1 0 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hm.2.1 0 0]; simp [su2Level1EquivSemion, sMatrix, tqftBraiding, zmodPhase]
  have hS1 : su2kS 1 0 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hm.2.1 0 1]; simp [su2Level1EquivSemion, sMatrix, tqftBraiding, zmodPhase]
  have hT1 : su2kTwist 1 1 = Complex.I := by
    rw [hm.2.2 1]; simp only [su2Level1EquivSemion, Equiv.coe_fn_mk, evenTheta, ZMod.val_one,
      Nat.cast_one, Int.cast_one, Nat.cast_ofNat, one_pow, mul_one]
    rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [wrtSU2_lens_single, Fin.sum_univ_two, hS0, hS1, su2kTwist_zero, hT1, one_zpow, hsq2]; ring

/-- **Exact `k = 1` Low-Level Benchmarks:** `S³`, `L(1; 1)`, `ℝℙ³ = L(2; 1)` (`= 0`), `L(3; 1)`,
and `L(4; 1)` (`= 1`). -/
theorem wrtSU2_k1_benchmarks :
    wrtSU2_S3 1 = (Real.sqrt 2 : ℂ)⁻¹ ∧
    wrtSU2 1 [1] = (1 + Complex.I) / 2 ∧ ‖wrtSU2 1 [1]‖ = (Real.sqrt 2)⁻¹ ∧
    wrtSU2 1 [2] = 0 ∧ ‖wrtSU2 1 [2]‖ = 0 ∧
    wrtSU2 1 [3] = (1 - Complex.I) / 2 ∧ ‖wrtSU2 1 [3]‖ = (Real.sqrt 2)⁻¹ ∧
    wrtSU2 1 [4] = 1 ∧ ‖wrtSU2 1 [4]‖ = 1 := by
  have hS3 : wrtSU2_S3 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [wrtSU2_S3_eq, su2_level1_semion_match.2.1 0 0]
    simp [su2Level1EquivSemion, sMatrix, tqftBraiding, zmodPhase]
  have h1 : wrtSU2 1 [1] = (1 + Complex.I) / 2 := by rw [wrtSU2_k1_lens]; simp
  have h2 : wrtSU2 1 [2] = 0 := wrtSU2_RP3_eq_zero_of_odd (by omega) ⟨0, by omega⟩
  have h3 : wrtSU2 1 [3] = (1 - Complex.I) / 2 := by
    rw [wrtSU2_k1_lens, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; ring
  have h4 : wrtSU2 1 [4] = 1 := by
    rw [wrtSU2_k1_lens, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast,
      show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring]; ring
  have hnorm_pm : ∀ s : ℝ, s = 1 ∨ s = -1 → ‖((1 : ℂ) + (s : ℂ) * Complex.I) / 2‖ = (Real.sqrt 2)⁻¹ := by
    intro s hs
    have hnsq : Complex.normSq (((1 : ℂ) + (s : ℂ) * Complex.I) / 2) = 1 / 2 := by
      rw [map_div₀, Complex.normSq_ofNat]
      have hnum : Complex.normSq ((1 : ℂ) + (s : ℂ) * Complex.I) = 2 := by
        rw [Complex.normSq_apply]; simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im,
          Complex.one_im, Complex.mul_im]
        rcases hs with rfl | rfl <;> norm_num
      rw [hnum]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnsq, Real.sqrt_div (by norm_num),
      Real.sqrt_one, one_div]
  refine ⟨hS3, h1, ?_, h2, by simp [h2], h3, ?_, h4, by simp [h4]⟩
  · rw [h1]; simpa using hnorm_pm 1 (Or.inl rfl)
  · rw [h3]; simpa [sub_eq_add_neg] using hnorm_pm (-1) (Or.inr rfl)

/-- **Exact `k = 2` (`Ising`) Lens Formula & Low-Level Benchmarks.** -/
theorem wrtSU2_k2_lens (p : ℤ) :
    wrtSU2 2 [p] =
      (1 + (-1 : ℂ) ^ p) / 4 + Complex.exp (3 * Real.pi * Complex.I / 8) ^ p / 2 := by
  have hm := su2_level2_ising_match
  have hS0 : su2kS 2 0 0 = 1 / 2 := by rw [hm.2.2.2.2.2.2.2.2 0 0, isingS_eval]; simp [su2Level2EquivIsing]
  have hS1 : su2kS 2 0 1 = (Real.sqrt 2 : ℂ) / 2 := by
    rw [hm.2.2.2.2.2.2.2.2 0 1, isingS_eval]; simp [su2Level2EquivIsing]; ring
  have hS2 : su2kS 2 0 2 = 1 / 2 := by rw [hm.2.2.2.2.2.2.2.2 0 2, isingS_eval]; simp [su2Level2EquivIsing]
  have hsq2 : ((Real.sqrt 2 : ℂ) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, show ((Real.sqrt 2 : ℂ)) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [wrtSU2_lens_single, Fin.sum_univ_three, hS0, hS1, hS2, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, one_zpow, hsq2]; ring

theorem wrtSU2_k2_benchmarks :
    wrtSU2_S3 2 = 1 / 2 ∧
    wrtSU2 2 [1] = Complex.exp (3 * Real.pi * Complex.I / 8) / 2 ∧
    wrtSU2 2 [2] = (1 + Complex.exp (3 * Real.pi * Complex.I / 4)) / 2 ∧ wrtSU2 2 [2] ≠ 0 ∧
    wrtSU2 2 [3] = Complex.exp (9 * Real.pi * Complex.I / 8) / 2 ∧
    wrtSU2 2 [4] = (1 - Complex.I) / 2 := by
  have hS3 : wrtSU2_S3 2 = 1 / 2 := by
    rw [wrtSU2_S3_eq, su2_level2_ising_match.2.2.2.2.2.2.2.2 0 0, isingS_eval]; simp [su2Level2EquivIsing]
  have h1 : wrtSU2 2 [1] = Complex.exp (3 * Real.pi * Complex.I / 8) / 2 := by
    rw [wrtSU2_k2_lens]; norm_num
  have h2 : wrtSU2 2 [2] = (1 + Complex.exp (3 * Real.pi * Complex.I / 4)) / 2 := by
    rw [wrtSU2_k2_lens, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, ← Complex.exp_int_mul]
    rw [show (2 : ℤ) * (3 * Real.pi * Complex.I / 8) = 3 * Real.pi * Complex.I / 4 by push_cast; ring]; ring
  have h2ne : wrtSU2 2 [2] ≠ 0 := by
    rw [h2]; intro hz
    have heq : Complex.exp (3 * Real.pi * Complex.I / 4) = -1 := by linear_combination 2 * hz
    rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨n, hn⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hR : (-1 / 8 : ℝ) = (n : ℝ) := by
      exact_mod_cast (mul_left_cancel₀ h2piI (by push_cast; linear_combination hn :
        (2 * Real.pi * Complex.I : ℂ) * ((-1 / 8 : ℝ) : ℂ) = (2 * Real.pi * Complex.I : ℂ) * ((n : ℝ) : ℂ)))
    have h1' : (-1 : ℝ) < (n : ℝ) := by linarith
    have h2' : (n : ℝ) < 0 := by linarith
    have hn1 : (-1 : ℤ) < n := by exact_mod_cast h1'
    have hn2 : n < (0 : ℤ) := by exact_mod_cast h2'
    omega
  have h3 : wrtSU2 2 [3] = Complex.exp (9 * Real.pi * Complex.I / 8) / 2 := by
    rw [wrtSU2_k2_lens, show ((-1 : ℂ) ^ (3 : ℤ)) = -1 by norm_num, ← Complex.exp_int_mul]
    rw [show (3 : ℤ) * (3 * Real.pi * Complex.I / 8) = 9 * Real.pi * Complex.I / 8 by push_cast; ring]; ring
  have h4 : wrtSU2 2 [4] = (1 - Complex.I) / 2 := by
    rw [wrtSU2_k2_lens, show ((-1 : ℂ) ^ (4 : ℤ)) = 1 by norm_num, ← Complex.exp_int_mul]
    have hexp : Complex.exp ((4 : ℤ) * (3 * Real.pi * Complex.I / 8)) = -Complex.I := by
      rw [show (4 : ℤ) * (3 * Real.pi * Complex.I / 8) = Real.pi * Complex.I + Real.pi / 2 * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
    rw [hexp]; ring
  exact ⟨hS3, h1, h2, h2ne, h3, h4⟩

/-- **Exact `k = 3` (`Fib ⊠ Semion̄`) Low-Level Benchmarks:** `S³`, `L(1; 1)`, `ℝℙ³ = L(2; 1)`
(`= 0`), and `L(4; 1)`. -/
theorem wrtSU2_k3_benchmarks :
    wrtSU2_S3 3 = ((fibTotalDim : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ ∧
    wrtSU2 3 [1] = su2kChiralPhase 3 * wrtSU2_S3 3 ∧
    wrtSU2 3 [2] = 0 ∧
    wrtSU2 3 [4] = (1 + (phi : ℂ) ^ 2 * Complex.exp (6 * Real.pi * Complex.I / 5)) / (2 + (phi : ℂ)) := by
  have hm := su2_level3_fib_semionBar_equiv
  have hS : ∀ j : Fin 4, su2kS 3 0 j =
      ((if j = 0 ∨ j = 3 then (1 : ℂ) else (phi : ℂ)) / (fibTotalDim : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹ := fun j => by
    rw [hm.2.2.1 0 j, fibS_eval]
    fin_cases j <;> simp [su2Level3EquivFibSemionBar, sMatrix, tqftBraiding, zmodPhase, div_eq_mul_inv, mul_comm]
  have hS3 : wrtSU2_S3 3 = ((fibTotalDim : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ := by
    rw [wrtSU2_S3_eq, hS 0]; simp only [true_or, ↓reduceIte, one_div]; rw [mul_inv, mul_comm]
  have h4 : wrtSU2 3 [4] =
      (1 + (phi : ℂ) ^ 2 * Complex.exp (6 * Real.pi * Complex.I / 5)) / (2 + (phi : ℂ)) := by
    rw [wrtSU2_lens_single, Fin.sum_univ_four]
    simp only [hS, Fin.isValue, true_or, or_true, ↓reduceIte,
      show ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) by decide,
      show ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) by decide]
    have hT0 : (su2kTwist 3 0) ^ (4 : ℤ) = 1 := by simp [su2kTwist_zero]
    have hT1 : (su2kTwist 3 1) ^ (4 : ℤ) = Complex.exp (6 * Real.pi * Complex.I / 5) := by
      unfold su2kTwist; rw [← Complex.exp_int_mul]; congr 1; simp; ring
    have hT2 : (su2kTwist 3 2) ^ (4 : ℤ) = Complex.exp (6 * Real.pi * Complex.I / 5) := by
      unfold su2kTwist; rw [← Complex.exp_int_mul]
      have harg : (4 : ℤ) * (2 * Real.pi * Complex.I *
          (((((2 : Fin 4).1 * ((2 : Fin 4).1 + 2) : ℕ) : ℝ) / (4 * (((3 : ℕ) : ℝ) + 2))) : ℂ)) =
          6 * Real.pi * Complex.I / 5 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [Fin.val_two]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hT3 : (su2kTwist 3 3) ^ (4 : ℤ) = 1 := by
      unfold su2kTwist; rw [← Complex.exp_int_mul]
      have harg : (4 : ℤ) * (2 * Real.pi * Complex.I *
          (((((3 : Fin 4).1 * ((3 : Fin 4).1 + 2) : ℕ) : ℝ) / (4 * (((3 : ℕ) : ℝ) + 2))) : ℂ)) =
          ((3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [show (3 : Fin 4).1 = 3 by rfl]; push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hD2 : ((fibTotalDim : ℂ)) ^ 2 = 2 + (phi : ℂ) := by
      have hr : fibTotalDim ^ 2 = 2 + phi := by rw [fibTotalDim_sq, fibTotalDimSq_eq]
      exact_mod_cast hr
    have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2p0 : (2 + (phi : ℂ)) ≠ 0 := by exact_mod_cast (by linarith [phi_pos] : (2 : ℝ) + phi ≠ 0)
    rw [hT0, hT1, hT2, hT3]
    simp only [mul_pow, div_pow, inv_pow, one_pow, hD2, hsq2, mul_one]
    field_simp [h2p0]; ring
  exact ⟨hS3, wrtSU2_lens_one_pos (by omega), wrtSU2_RP3_eq_zero_of_odd (by omega) ⟨1, by omega⟩, h4⟩

/-! ### 2. Homotopy-Equivalent Separation of `L(7; 1)` vs. `L(7; 2)` at `SU(2)_5` -/

/-- Standard `SL(2, ℤ)` generators `S = !![0, -1; 1, 0]` and `T^n = !![1, n; 0, 1]`. -/
def sl2S : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
def sl2TPow (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, n; 0, 1]

def sl2SurgeryTail : List ℤ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | n :: ns => sl2TPow n * sl2S * sl2SurgeryTail ns

/-- `SL(2, ℤ)` gluing matrix `S T^{a₁} S … T^{a_r} S` of a continued-fraction lens space. -/
def sl2SurgeryMatrix (a : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ := sl2S * sl2SurgeryTail a

/-- **Exact `SL(2, ℤ)` Lens-Space Identification & Homotopy-Equivalence Arithmetic:**
`[7]` represents `-L(7; 1)`, `[4, 2]` (`7/2 = 4 - 1/2`) represents `-L(7; 2)`, `[-4, -2]`
represents `L(7; 2)`, `1 · 2 ≡ 3² (mod 7)` (homotopy equivalence), and `2 ≢ ±1 (mod 7)`
(Reidemeister/Brody non-homeomorphism). -/
theorem sl2_lens7_identities :
    sl2SurgeryMatrix [7] = !![-1, 0; 7, -1] ∧
    sl2SurgeryMatrix [4, 2] = !![-2, 1; 7, -4] ∧
    sl2SurgeryMatrix [-4, -2] = !![2, 1; 7, 4] ∧
    (3 : ZMod 7) ^ 2 = (1 : ZMod 7) * 2 ∧
    (∀ s : ZMod 7, s = 1 ∨ s = -1 → (2 : ZMod 7) ≠ s) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Exact `SU(2)_5` Invariant of `L(7; 1)`:** `wrtSU2 5 [7] = (1 - i)/2`, `‖·‖ = 1/√2`. -/
theorem wrtSU2_k5_L7_1 :
    wrtSU2 5 [7] = (1 - Complex.I) / 2 ∧ ‖wrtSU2 5 [7]‖ = (Real.sqrt 2)⁻¹ := by
  have hT7 : ∀ j : Fin 6, (su2kTwist 5 j) ^ (7 : ℤ) = if Even j.1 then 1 else -Complex.I := by
    intro j
    rcases Nat.even_or_odd j.1 with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [if_pos ⟨t, ht⟩]; unfold su2kTwist; rw [← Complex.exp_int_mul]
      have harg : (7 : ℤ) * (2 * Real.pi * Complex.I *
          (((j.1 * (j.1 + 2) : ℕ) : ℝ) / (4 * (((5 : ℕ) : ℝ) + 2)))) =
          ((((t * (t + 1) : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
        rw [ht]; push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    · rw [if_neg (by rw [ht]; exact Nat.not_even_iff_odd.mpr ⟨t, rfl⟩)]
      unfold su2kTwist; rw [← Complex.exp_int_mul]
      have harg : (7 : ℤ) * (2 * Real.pi * Complex.I *
          (((j.1 * (j.1 + 2) : ℕ) : ℝ) / (4 * (((5 : ℕ) : ℝ) + 2)))) =
          ((((t * (t + 2) : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) +
          (Real.pi * Complex.I + Real.pi / 2 * Complex.I) := by
        rw [ht]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have hSsym : ∀ j : Fin 6, su2kS 5 0 ⟨5 - j.1, by omega⟩ = su2kS 5 0 j := fun j => by
    simp only [su2kS, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]; congr 2
    have hsub : ((5 - j.1 : ℕ) : ℝ) = 5 - (j.1 : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub, show Real.pi * (5 - (j.1 : ℝ) + 1) / (((5 : ℕ) : ℝ) + 2) =
        Real.pi - Real.pi * ((j.1 : ℝ) + 1) / (((5 : ℕ) : ℝ) + 2) by push_cast; ring, Real.sin_pi_sub]
  have hS05 : su2kS 5 0 5 = su2kS 5 0 0 := hSsym 0
  have hS14 : su2kS 5 0 4 = su2kS 5 0 1 := hSsym 1
  have hS23 : su2kS 5 0 3 = su2kS 5 0 2 := hSsym 2
  have htot : ∑ j : Fin 6, (su2kS 5 0 j) ^ 2 = 1 := by
    simpa [verlindeDimSU2] using verlindeDimSU2_zero (k := 5) (by omega)
  rw [Fin.sum_univ_six, hS05, hS14, hS23] at htot
  have hval : wrtSU2 5 [7] = (1 - Complex.I) / 2 := by
    rw [wrtSU2_lens_single, Fin.sum_univ_six]
    simp only [hT7, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl,
      show Even 0 by decide, show ¬ Even 1 by decide, show Even 2 by decide,
      show ¬ Even 3 by decide, show Even 4 by decide, show ¬ Even 5 by decide, ↓reduceIte]
    rw [hS05, hS14, hS23]
    linear_combination ((1 - Complex.I) / 2) * htot
  have hnorm : ‖wrtSU2 5 [7]‖ = (Real.sqrt 2)⁻¹ := by
    rw [hval, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_ofNat]
    have hnsq : Complex.normSq ((1 : ℂ) - Complex.I) = 2 := by
      rw [Complex.normSq_apply]; norm_num
    rw [hnsq, show (2 : ℝ) / (2 * 2) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  exact ⟨hval, hnorm⟩

private lemma exp_pi_I_div_seven_pow (n : ℕ) :
    let ω : ℂ := Complex.exp (Real.pi * Complex.I / 7)
    ω ^ n = if (n / 7) % 2 = 0 then ω ^ (n % 7) else -(ω ^ (n % 7)) := by
  intro ω
  have h7 : ω ^ 7 = -1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul, show (7 : ℕ) * (Real.pi * Complex.I / 7) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hsplit : n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
  conv_lhs => rw [hsplit, pow_add, pow_mul, h7]
  rcases Nat.even_or_odd (n / 7) with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [if_pos (by omega), ht, show t + t = 2 * t by omega, pow_mul]; norm_num
  · rw [if_neg (by omega), ht, pow_succ, pow_mul]; norm_num

/-- **Exact `SU(2)_5` Vanishing on `L(7; 2)`:** `wrtSU2 5 [4, 2] = 0`. -/
theorem wrtSU2_k5_L7_2 : wrtSU2 5 [4, 2] = 0 ∧ ‖wrtSU2 5 [4, 2]‖ = 0 := by
  set ω : ℂ := Complex.exp (Real.pi * Complex.I / 7)
  have hω_pow : ∀ n : ℕ, ω ^ n = if (n / 7) % 2 = 0 then ω ^ (n % 7) else -(ω ^ (n % 7)) :=
    exp_pi_I_div_seven_pow
  have hω14 : ω ^ 14 = 1 := by simpa using hω_pow 14
  have hsin : ∀ r : ℕ, ((Real.sin (Real.pi * (r : ℝ) / 7) : ℝ) : ℂ) =
      (ω ^ r - ω ^ (14 - r % 14)) / (2 * Complex.I) := fun r => by
    rw [Complex.ofReal_sin, Complex.sin]
    have hpos : Complex.exp ((Real.pi * (r : ℝ) / 7 : ℝ) * Complex.I) = ω ^ r := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hneg : Complex.exp (-((Real.pi * (r : ℝ) / 7 : ℝ) * Complex.I)) = ω ^ (14 - r % 14) := by
      have hmul : Complex.exp (-((Real.pi * (r : ℝ) / 7 : ℝ) * Complex.I)) * ω ^ r = 1 := by
        rw [← hpos, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hmul2 : ω ^ (14 - r % 14) * ω ^ r = 1 := by
        rw [← pow_add, show 14 - r % 14 + r = 14 * (r / 14 + 1) by omega, pow_mul, hω14, one_pow]
      exact mul_right_cancel₀ (pow_ne_zero r (Complex.exp_ne_zero _)) (hmul.trans hmul2.symm)
    rw [show -((Real.pi * (r : ℝ) / 7 : ℝ) : ℂ) * Complex.I = -((Real.pi * (r : ℝ) / 7 : ℝ) * Complex.I) by ring,
      hpos, hneg]
    field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  have hS : ∀ a b : Fin 6, su2kS 5 a b =
      ((Real.sqrt (2 / 7) : ℂ) / (2 * Complex.I)) *
        (ω ^ ((a.1 + 1) * (b.1 + 1)) - ω ^ (14 - ((a.1 + 1) * (b.1 + 1)) % 14)) := fun a b => by
    simp only [su2kS, Matrix.of_apply]
    rw [show (((5 : ℕ) : ℝ) + 2) = 7 by norm_num,
      show Real.pi * (((a.1 : ℝ) + 1) * ((b.1 : ℝ) + 1)) / 7 =
        Real.pi * (((a.1 + 1) * (b.1 + 1) : ℕ) : ℝ) / 7 by push_cast; ring, hsin]; ring
  have hT2 : ∀ a : Fin 6, (su2kTwist 5 a) ^ (2 : ℤ) = ω ^ (a.1 * (a.1 + 2)) := fun a => by
    simp only [su2kTwist, ← Complex.exp_int_mul, ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hT4 : ∀ a : Fin 6, (su2kTwist 5 a) ^ (4 : ℤ) = ω ^ (2 * (a.1 * (a.1 + 2))) := fun a => by
    simp only [su2kTwist, ← Complex.exp_int_mul, ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let P : Fin 6 → Fin 6 → ℂ := fun a b =>
    (ω ^ (a.1 + 1) - ω ^ (14 - (a.1 + 1) % 14)) * ω ^ (2 * (a.1 * (a.1 + 2))) *
      (ω ^ ((a.1 + 1) * (b.1 + 1)) - ω ^ (14 - ((a.1 + 1) * (b.1 + 1)) % 14))
  let Q : Fin 6 → ℂ := fun b =>
    ω ^ (b.1 * (b.1 + 2)) * (ω ^ (b.1 + 1) - ω ^ (14 - (b.1 + 1) % 14))
  have hdecomp : wrtSU2 5 [4, 2] =
      ((Real.sqrt (2 / 7) : ℂ) / (2 * Complex.I)) ^ 3 *
        ∑ b : Fin 6, (∑ a : Fin 6, P a b) * Q b := by
    unfold wrtSU2 su2kSurgeryMatrix
    simp only [su2kSurgeryTail, Matrix.mul_one]
    rw [show su2kS 5 * (su2kTPow 5 4 * su2kS 5 * (su2kTPow 5 2 * su2kS 5)) =
        (su2kS 5 * (su2kTPow 5 4 * su2kS 5)) * (su2kTPow 5 2 * su2kS 5) by simp [Matrix.mul_assoc],
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : (su2kS 5 * (su2kTPow 5 4 * su2kS 5)) 0 b =
        ((Real.sqrt (2 / 7) : ℂ) / (2 * Complex.I)) ^ 2 * ∑ a : Fin 6, P a b := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show (su2kTPow 5 4 * su2kS 5) a b = (su2kTwist 5 a) ^ (4 : ℤ) * su2kS 5 a b by
        simp [su2kTPow, Matrix.diagonal_mul], hS 0 a, hS a b, hT4 a]
      simp only [P, Fin.val_zero, zero_add, one_mul]; ring
    rw [hinner, show (su2kTPow 5 2 * su2kS 5) b 0 = (su2kTwist 5 b) ^ (2 : ℤ) * su2kS 5 b 0 by
      simp [su2kTPow, Matrix.diagonal_mul], hT2 b, hS b 0]
    simp only [Q, Fin.val_zero, zero_add, mul_one]; ring
  have hsum_P : ∀ b : Fin 6, ∑ a : Fin 6, P a b =
      match b.1 with
      | 0 => -4 - 2 * ω - 4 * ω ^ 3 - 2 * ω ^ 5 - 4 * ω ^ 6
      | 2 => 4 + 2 * ω - 4 * ω ^ 2 + 2 * ω ^ 3 + 4 * ω ^ 4
      | 4 => -4 - 4 * ω + 2 * ω ^ 3 - 2 * ω ^ 4 + 4 * ω ^ 6
      | _ => 0 := by
    intro b
    fin_cases b <;>
      (rw [Fin.sum_univ_six]; simp only [P, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl]
       norm_num only
       simp only [sub_mul, mul_sub, ← pow_add]
       norm_num only
       simp +singlePass only [hω_pow]
       norm_num only
       simp only [↓reduceIte]
       ring)
  have htotal : ∑ b : Fin 6, (∑ a : Fin 6, P a b) * Q b = 0 := by
    have hω7 : ω ^ 7 = -1 := by simpa using hω_pow 7
    rw [Fin.sum_univ_six]
    simp only [hsum_P, Q, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).1 = 3 by rfl, show (4 : Fin 6).1 = 4 by rfl, show (5 : Fin 6).1 = 5 by rfl]
    norm_num only
    simp only [zero_mul, zero_add, sub_mul, mul_sub, add_mul, neg_mul, ← pow_add, mul_assoc]
    norm_num only
    simp +singlePass only [hω_pow]
    norm_num only
    simp only [↓reduceIte]
    linear_combination (-2) * hω7
  have hz : wrtSU2 5 [4, 2] = 0 := by rw [hdecomp, htotal, mul_zero]
  exact ⟨hz, by simp [hz]⟩

/-- **Framing-Independent Separation of Homotopy-Equivalent Lens Spaces `L(7; 1)` vs. `L(7; 2)`:**
Both orientations have strictly different `SU(2)_5` WRT moduli (`1/√2 ≠ 0`). -/
theorem wrtSU2_k5_separates_L7_1_L7_2 :
    ‖wrtSU2 5 [7]‖ ≠ ‖wrtSU2 5 [4, 2]‖ ∧ ‖wrtSU2 5 [-7]‖ ≠ ‖wrtSU2 5 [-4, -2]‖ := by
  have h1 : ‖wrtSU2 5 [7]‖ = (Real.sqrt 2)⁻¹ := wrtSU2_k5_L7_1.2
  have h2 : ‖wrtSU2 5 [4, 2]‖ = 0 := wrtSU2_k5_L7_2.2
  have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hneg1 : ‖wrtSU2 5 [-7]‖ = ‖wrtSU2 5 [7]‖ := by
    simpa using wrtSU2_orientation_reversal_norm 5 [7]
  have hneg2 : ‖wrtSU2 5 [-4, -2]‖ = ‖wrtSU2 5 [4, 2]‖ := by
    simpa using wrtSU2_orientation_reversal_norm 5 [4, 2]
  exact ⟨by rw [h1, h2]; exact hne, by rw [hneg1, hneg2, h1, h2]; exact hne⟩

end EverythingIsALie.TQFT.WRTSurgery
