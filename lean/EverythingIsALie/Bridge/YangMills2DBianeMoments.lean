/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Biane's Free Unitary Brownian Motion Spectral Moments and All-`k` Loop Equation

Formalizes Biane's (1997) spectral moments of free unitary Brownian motion and their exact
differential hierarchy:

1. **Exact Free Unitary Brownian Motion Moments (`bianePoly`, `bianeMoment`, `bianeMomentInt`):**
   closed-form polynomial-exponential spectral moments, exact evaluations for `k = 0, 1, 2, 3`,
   the `t = 0` normalization `bianeMoment k 0 = 1`, and the Kazakov–Kostov sign change at `k = 2`.
2. **Formal Power-Series Lagrange Inversion (`bianePoly_lagrange_inversion`):**
   exact formal compositional inversion of `G_t(u) = u (1 + u)⁻¹ exp(t u)` via
   `Φ_t(u) = (1 + u) exp(-t u)`, yielding `[u^{k-1}] Φ_t(u)^k = k * bianePoly k t`.
3. **Exact All-`k` Biane Differential Equation / Large-`N` Makeenko–Migdal Loop Equation:**
   proves `hasDerivAt_bianePoly` and `hasDerivAt_bianeMoment` for every `k ≥ 1` and `t : ℝ`:
   `d/dt ν_k(t) = -(k / 2) ν_k(t) - (k / 2) ∑_{m=1}^{k-1} ν_m(t) ν_{k-m}(t)`.
-/

namespace EverythingIsALie.Bridge.YangMills2DBianeMasterField

open scoped BigOperators
open PowerSeries

noncomputable section

/-! ### 1. Biane's Free Unitary Brownian Motion Spectral Moments -/

/-- Biane polynomial factor `P_k(t)` for free unitary Brownian motion moments:
`P_0(t) = 1` and for `k ≥ 1`, `P_k(t) = ∑_{j=0}^{k-1} ((-t)^j / j!) k^{j-1} C(k, j + 1)`. -/
def bianePoly (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 1
  else ∑ j ∈ Finset.range k,
    ((-t) ^ j / (j.factorial : ℝ)) * ((k : ℝ) ^ j / (k : ℝ)) * (Nat.choose k (j + 1) : ℝ)

/-- Biane's `k`-th spectral moment `ν_k(t) = exp(-k t / 2) P_k(t)` of free unitary Brownian motion. -/
def bianeMoment (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(k : ℝ) * t / 2) * bianePoly k t

/-- Signed integer-winding spectral moment `ν_k(t) = ν_{|k|}(t)`. -/
def bianeMomentInt (k : ℤ) (t : ℝ) : ℝ :=
  bianeMoment k.natAbs t

theorem bianeMoment_zero (t : ℝ) : bianeMoment 0 t = 1 := by
  simp [bianeMoment, bianePoly]

theorem bianeMoment_one (t : ℝ) : bianeMoment 1 t = Real.exp (-t / 2) := by
  simp [bianeMoment, bianePoly]

theorem bianeMoment_two (t : ℝ) : bianeMoment 2 t = Real.exp (-t) * (1 - t) := by
  unfold bianeMoment bianePoly
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.factorial, Nat.choose]
  norm_num
  rw [show -(2 * t) / 2 = -t by ring]; ring

/-- Kazakov–Kostov sign change of the winding-2 Biane moment at `t = 1`. -/
theorem bianeMoment_two_sign (t : ℝ) :
    (t < 1 → 0 < bianeMoment 2 t) ∧ bianeMoment 2 1 = 0 ∧ (1 < t → bianeMoment 2 t < 0) := by
  refine ⟨fun ht => ?_, by rw [bianeMoment_two]; ring, fun ht => ?_⟩
  · rw [bianeMoment_two]; exact mul_pos (Real.exp_pos _) (by linarith)
  · rw [bianeMoment_two]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

theorem bianeMoment_three (t : ℝ) :
    bianeMoment 3 t = Real.exp (-(3 / 2 : ℝ) * t) * (1 - 3 * t + (3 / 2 : ℝ) * t ^ 2) := by
  unfold bianeMoment bianePoly
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.factorial, Nat.choose]
  norm_num
  rw [show -(3 * t) / 2 = -(3 / 2 * t) by ring]; ring

theorem bianePoly_at_zero (k : ℕ) : bianePoly k 0 = 1 := by
  cases k with
  | zero => simp [bianePoly]
  | succ n =>
    unfold bianePoly
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · have hk : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
        Nat.choose_one_right]
      field_simp [hk]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

theorem bianeMoment_at_zero (k : ℕ) : bianeMoment k 0 = 1 := by
  simp [bianeMoment, bianePoly_at_zero]

theorem bianeMomentInt_neg (k : ℤ) (t : ℝ) : bianeMomentInt (-k) t = bianeMomentInt k t := by
  simp [bianeMomentInt]

theorem bianeMomentInt_at_zero (k : ℤ) : bianeMomentInt k 0 = 1 := by
  simp [bianeMomentInt, bianeMoment_at_zero]

/-! ### 2. Formal Power-Series Lagrange Inversion and Exact All-`k` Biane ODE -/

private def bianePolyDeriv (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 0
  else ∑ j ∈ Finset.range k,
    if j = 0 then 0
    else -((-t) ^ (j - 1) / ((j - 1).factorial : ℝ)) * ((k : ℝ) ^ j / (k : ℝ)) * (Nat.choose k (j + 1) : ℝ)

private lemma hasDerivAt_bianePoly_raw (k : ℕ) (t : ℝ) :
    HasDerivAt (bianePoly k) (bianePolyDeriv k t) t := by
  unfold bianePoly bianePolyDeriv
  by_cases hk : k = 0
  · subst hk; simp [hasDerivAt_const]
  · simp only [hk, ↓reduceIte]
    refine HasDerivAt.fun_sum fun j _ => ?_
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte]
      exact hasDerivAt_const t _
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (r + 1)) ((((r + 1 : ℕ) : ℝ) * (-t) ^ r) * (-1)) t := by
        simpa using (hasDerivAt_neg t).fun_pow (r + 1)
      have h2 := ((h1.div_const (((r + 1).factorial : ℝ))).mul_const ((k : ℝ) ^ (r + 1) / (k : ℝ))).mul_const
        (Nat.choose k (r + 2) : ℝ)
      refine h2.congr_deriv ?_
      have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (((r + 1).factorial : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac]; field_simp [hr]

private def bianePhi (t : ℝ) : PowerSeries ℝ :=
  (1 + PowerSeries.X) * PowerSeries.rescale (-t) (PowerSeries.exp ℝ)

private def bianeG (t : ℝ) : PowerSeries ℝ :=
  PowerSeries.X * (1 + PowerSeries.X)⁻¹ * PowerSeries.rescale t (PowerSeries.exp ℝ)

private lemma coeff_exp_real (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale a (PowerSeries.exp ℝ)) = a ^ n / (n.factorial : ℝ) := by
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

private lemma bianePhi_mul_inv_part (t : ℝ) :
    bianePhi t * ((1 + PowerSeries.X)⁻¹ * PowerSeries.rescale t (PowerSeries.exp ℝ)) = 1 := by
  have h1 : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h2 : PowerSeries.rescale (-t) (PowerSeries.exp ℝ) * PowerSeries.rescale t (PowerSeries.exp ℝ) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero]; simp
  calc bianePhi t * ((1 + PowerSeries.X)⁻¹ * PowerSeries.rescale t (PowerSeries.exp ℝ))
      = ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) *
        (PowerSeries.rescale (-t) (PowerSeries.exp ℝ) * PowerSeries.rescale t (PowerSeries.exp ℝ)) := by
          unfold bianePhi; ring
    _ = 1 := by rw [h1, h2, mul_one]

private lemma bianeG_mul_bianePhi (t : ℝ) : bianeG t * bianePhi t = PowerSeries.X := by
  calc bianeG t * bianePhi t
      = PowerSeries.X * (bianePhi t * ((1 + PowerSeries.X)⁻¹ * PowerSeries.rescale t (PowerSeries.exp ℝ))) := by
          unfold bianeG; ring
    _ = PowerSeries.X := by rw [bianePhi_mul_inv_part, mul_one]

private lemma coeff_bianePhi_pow {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    PowerSeries.coeff (k - 1) (bianePhi t ^ k) = (k : ℝ) * bianePoly k t := by
  have hk0 : k ≠ 0 := by omega
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hpow : bianePhi t ^ k =
      (1 + PowerSeries.X : PowerSeries ℝ) ^ k * PowerSeries.rescale (-(k : ℝ) * t) (PowerSeries.exp ℝ) := by
    unfold bianePhi; rw [mul_pow]; congr 1
    have hres : ∀ n : ℕ, (PowerSeries.rescale (-t) (PowerSeries.exp ℝ)) ^ n =
        PowerSeries.rescale (-(n : ℝ) * t) (PowerSeries.exp ℝ) := fun n => by
      induction n with
      | zero => simp [PowerSeries.rescale_zero]
      | succ n ih =>
        rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add,
          show -(n : ℝ) * t + (-t) = -((n + 1 : ℕ) : ℝ) * t by push_cast; ring]
    exact hres k
  rw [hpow, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (k - 1).succ = k by omega]
  have hpoly (i : ℕ) : PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries ℝ) ^ k) = (Nat.choose k i : ℝ) := by
    rw [add_comm, add_pow, map_sum]
    have hterm (b : ℕ) :
        PowerSeries.coeff i (PowerSeries.X ^ b * 1 ^ (k - b) * (Nat.choose k b : PowerSeries ℝ)) =
          if i = b then (Nat.choose k b : ℝ) else 0 := by
      rw [one_pow, mul_one, mul_comm, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hik : i ≤ k
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; rw [if_neg hbi.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      exact Finset.sum_eq_zero fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega)
  simp_rw [hpoly, coeff_exp_real]
  unfold bianePoly; simp only [hk0, ↓reduceIte, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hch : Nat.choose k (k - 1 - j) = Nat.choose k (j + 1) := by
    rw [← Nat.choose_symm (by omega : j + 1 ≤ k)]; congr 1; omega
  rw [show k - 1 - (k - 1 - j) = j by omega, hch,
    show (-(k : ℝ) * t) ^ j = (k : ℝ) ^ j * (-t) ^ j by rw [← mul_pow]; congr 1; ring]
  field_simp [hkr]

private lemma coeff_sub_X_mul_deriv (m : ℕ) (f : PowerSeries ℝ) :
    PowerSeries.coeff m ((m : ℝ) • f - PowerSeries.X * d⁄dX ℝ f) = 0 := by
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ r =>
    rw [map_sub, map_smul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [smul_eq_mul, Nat.cast_succ]; ring

private lemma coeff_pred_sub_X_mul_deriv {m : ℕ} (hm : 1 ≤ m) (f : PowerSeries ℝ) :
    PowerSeries.coeff (m - 1) ((m : ℝ) • f - PowerSeries.X * d⁄dX ℝ f) = PowerSeries.coeff (m - 1) f := by
  cases m with
  | zero => omega
  | succ r =>
    cases r with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ s =>
      rw [map_sub, map_smul, show s + 1 + 1 - 1 = s + 1 by omega,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [smul_eq_mul, Nat.cast_succ]; ring

private lemma deriv_bianeG_mul_bianePhi_pow {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (m : ℝ) • (d⁄dX ℝ (bianeG t) * bianePhi t ^ (m + 1)) =
      (m : ℝ) • (bianePhi t ^ m) - PowerSeries.X * d⁄dX ℝ (bianePhi t ^ m) := by
  have hrel := congrArg (d⁄dX ℝ) (bianeG_mul_bianePhi t)
  rw [Derivation.leibniz, PowerSeries.derivative_X] at hrel; simp only [smul_eq_mul] at hrel
  have hmul : d⁄dX ℝ (bianeG t) * bianePhi t ^ (m + 1) =
      bianePhi t ^ m - bianeG t * d⁄dX ℝ (bianePhi t) * bianePhi t ^ m := by
    have h1 := congrArg (· * bianePhi t ^ m) hrel; rw [add_mul, one_mul] at h1
    rw [show d⁄dX ℝ (bianeG t) * bianePhi t ^ (m + 1) = (d⁄dX ℝ (bianeG t) * bianePhi t) * bianePhi t ^ m by
      rw [pow_succ']; ring]
    linear_combination h1
  have hpow_d : PowerSeries.X * d⁄dX ℝ (bianePhi t ^ m) =
      (m : ℝ) • (bianeG t * d⁄dX ℝ (bianePhi t) * bianePhi t ^ m) := by
    rw [PowerSeries.derivative_pow]
    have hGphi : PowerSeries.X * bianePhi t ^ (m - 1) = bianeG t * bianePhi t ^ m := by
      have hsplit : bianePhi t ^ m = bianePhi t * bianePhi t ^ (m - 1) := by
        conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
      rw [hsplit, ← mul_assoc, bianeG_mul_bianePhi]
    calc PowerSeries.X * ((m : PowerSeries ℝ) * bianePhi t ^ (m - 1) * d⁄dX ℝ (bianePhi t))
        = (m : PowerSeries ℝ) * ((PowerSeries.X * bianePhi t ^ (m - 1)) * d⁄dX ℝ (bianePhi t)) := by ring
      _ = (m : PowerSeries ℝ) * ((bianeG t * bianePhi t ^ m) * d⁄dX ℝ (bianePhi t)) := by rw [hGphi]
      _ = (m : ℝ) • (bianeG t * d⁄dX ℝ (bianePhi t) * bianePhi t ^ m) := by
            rw [Algebra.smul_def, map_natCast]; ring
  rw [hmul, smul_sub, hpow_d]

private lemma coeff_bianeG_pow_lt {n j : ℕ} (hjn : j < n) (t : ℝ) :
    PowerSeries.coeff j (bianeG t ^ n) = 0 := by
  rw [show bianeG t ^ n = PowerSeries.X ^ n * ((1 + PowerSeries.X)⁻¹ * PowerSeries.rescale t (PowerSeries.exp ℝ)) ^ n by
    unfold bianeG; rw [mul_assoc, mul_pow], PowerSeries.coeff_X_pow_mul']
  simp [show ¬(n ≤ j) by omega]

private lemma coeff_bianeG_pow_self (n : ℕ) (t : ℝ) :
    PowerSeries.coeff n (bianeG t ^ n) = 1 := by
  rw [show bianeG t ^ n = PowerSeries.X ^ n * ((1 + PowerSeries.X)⁻¹ * PowerSeries.rescale t (PowerSeries.exp ℝ)) ^ n by
    unfold bianeG; rw [mul_assoc, mul_pow], PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff]
  have hce : PowerSeries.constantCoeff (PowerSeries.rescale t (PowerSeries.exp ℝ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_exp_real]; simp
  simp [PowerSeries.constantCoeff_inv, hce]

private lemma lower_tri_unique {N : ℕ} (c : ℕ → ℝ) (t : ℝ)
    (h0 : ∀ j ≤ N, PowerSeries.coeff j (∑ n ∈ Finset.Icc 1 N, PowerSeries.C (c n) * bianeG t ^ n) = 0) :
    ∀ k ∈ Finset.Icc 1 N, c k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff := h0 k (Finset.mem_Icc.mp hk).2
    rw [map_sum, Finset.sum_eq_single k] at hcoeff
    · simpa [PowerSeries.coeff_C_mul, coeff_bianeG_pow_self] using hcoeff
    · intro n hn hnk
      rw [PowerSeries.coeff_C_mul]
      by_cases hlt : n < k
      · rw [ih n hlt (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩), zero_mul]
      · rw [coeff_bianeG_pow_lt (by omega) t, mul_zero]
    · intro hnot; exact absurd hk hnot

private lemma exists_formal_inverse_coeffs (N : ℕ) (t : ℝ) :
    ∃ a : ℕ → ℝ, ∀ j ≤ N,
      PowerSeries.coeff j (∑ n ∈ Finset.Icc 1 N, PowerSeries.C (a n) * bianeG t ^ n) =
        PowerSeries.coeff j (PowerSeries.X : PowerSeries ℝ) := by
  induction N with
  | zero =>
    refine ⟨fun _ => 0, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    let S := ∑ n ∈ Finset.Icc 1 N, PowerSeries.C (a n) * bianeG t ^ n
    let val : ℝ := PowerSeries.coeff (N + 1) (PowerSeries.X : PowerSeries ℝ) - PowerSeries.coeff (N + 1) S
    refine ⟨Function.update a (N + 1) val, fun j hj => ?_⟩
    have hsum : (∑ n ∈ Finset.Icc 1 (N + 1), PowerSeries.C (Function.update a (N + 1) val n) * bianeG t ^ n) =
        S + PowerSeries.C val * bianeG t ^ (N + 1) := by
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm, Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun n hn => by
        rw [Function.update_of_ne (by have := (Finset.mem_Icc.mp hn).2; omega)]
    rw [hsum, map_add, PowerSeries.coeff_C_mul]
    by_cases hjN : j ≤ N
    · rw [coeff_bianeG_pow_lt (by omega) t, mul_zero, add_zero]; exact ha j hjN
    · obtain rfl : j = N + 1 := by omega
      rw [coeff_bianeG_pow_self, mul_one]; simp [val]

/-- **Formal Lagrange Inversion for Biane Polynomials:**
for every `N : ℕ`, `t : ℝ`, and `j ≤ N`, the truncated series
`∑_{n=1}^N bianePoly n t * (G_t(X))^n` agrees with `X` through degree `N`. -/
theorem bianePoly_lagrange_inversion (N : ℕ) (t : ℝ) (j : ℕ) (hj : j ≤ N) :
    PowerSeries.coeff j (∑ n ∈ Finset.Icc 1 N, PowerSeries.C (bianePoly n t) * bianeG t ^ n) =
      PowerSeries.coeff j (PowerSeries.X : PowerSeries ℝ) := by
  obtain ⟨a, ha⟩ := exists_formal_inverse_coeffs N t
  suffices hmatch : ∀ k ∈ Finset.Icc 1 N, a k = bianePoly k t by
    rw [← ha j hj]; congr 1; exact Finset.sum_congr rfl fun k hk => by rw [hmatch k hk]
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  let P := ∑ n ∈ Finset.Icc 1 N, PowerSeries.C (a n) * bianeG t ^ n
  let Q := d⁄dX ℝ (bianeG t) * bianePhi t ^ (k + 1)
  have hLHS : PowerSeries.coeff k (P * Q) = PowerSeries.coeff k (PowerSeries.X * Q) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p hp => by
      have hp' : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      rw [ha p.1 (by omega)]
  have hRHS_X : PowerSeries.coeff k (PowerSeries.X * Q) = bianePoly k t := by
    have hstep := congrArg (PowerSeries.coeff (k - 1)) (deriv_bianeG_mul_bianePhi_pow hk1 t)
    rw [map_smul, coeff_pred_sub_X_mul_deriv hk1, coeff_bianePhi_pow hk1 t] at hstep
    rw [show PowerSeries.coeff k (PowerSeries.X * Q) = PowerSeries.coeff (k - 1) Q by
      cases k with | zero => omega | succ r => simp [PowerSeries.coeff_succ_X_mul]]
    exact mul_left_cancel₀ (show (k : ℝ) ≠ 0 by positivity) (by simpa [smul_eq_mul] using hstep)
  have hRHS_P : PowerSeries.coeff k (P * Q) = a k := by
    dsimp only [P]; rw [Finset.sum_mul, map_sum, Finset.sum_eq_single k]
    · rw [mul_assoc, PowerSeries.coeff_C_mul]
      have hGpow : bianeG t ^ k * Q = PowerSeries.X ^ k * (d⁄dX ℝ (bianeG t) * bianePhi t) := by
        dsimp only [Q]
        have h1 : bianeG t ^ k * bianePhi t ^ (k + 1) = PowerSeries.X ^ k * bianePhi t := by
          rw [pow_succ, ← mul_assoc, ← mul_pow, bianeG_mul_bianePhi]
        calc bianeG t ^ k * (d⁄dX ℝ (bianeG t) * bianePhi t ^ (k + 1))
            = d⁄dX ℝ (bianeG t) * (bianeG t ^ k * bianePhi t ^ (k + 1)) := by ring
          _ = PowerSeries.X ^ k * (d⁄dX ℝ (bianeG t) * bianePhi t) := by rw [h1]; ring
      rw [hGpow, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
      have hconst : PowerSeries.constantCoeff (d⁄dX ℝ (bianeG t) * bianePhi t) = 1 := by
        have hd := congrArg PowerSeries.constantCoeff (congrArg (d⁄dX ℝ) (bianeG_mul_bianePhi t))
        rw [Derivation.leibniz, PowerSeries.derivative_X, map_add, map_one] at hd
        simp only [smul_eq_mul, map_mul] at hd
        rw [show PowerSeries.constantCoeff (bianeG t) = 0 by simp [bianeG], zero_mul, zero_add] at hd
        rw [map_mul, mul_comm]; exact hd
      rw [hconst, mul_one]
    · intro n _ hnk
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      by_cases hlt : n < k
      · let m := k - n
        have hsplit : bianeG t ^ n * Q = PowerSeries.X ^ n * (d⁄dX ℝ (bianeG t) * bianePhi t ^ (m + 1)) := by
          dsimp only [Q]; rw [show k + 1 = n + (m + 1) by omega, pow_add]
          calc bianeG t ^ n * (d⁄dX ℝ (bianeG t) * (bianePhi t ^ n * bianePhi t ^ (m + 1)))
              = (bianeG t ^ n * bianePhi t ^ n) * (d⁄dX ℝ (bianeG t) * bianePhi t ^ (m + 1)) := by ring
            _ = PowerSeries.X ^ n * (d⁄dX ℝ (bianeG t) * bianePhi t ^ (m + 1)) := by rw [← mul_pow, bianeG_mul_bianePhi]
        rw [hsplit, PowerSeries.coeff_X_pow_mul', if_pos hlt.le]
        have hzero := congrArg (PowerSeries.coeff m) (deriv_bianeG_mul_bianePhi_pow (by omega : 1 ≤ m) t)
        rw [map_smul, coeff_sub_X_mul_deriv] at hzero
        have hcz : PowerSeries.coeff m (d⁄dX ℝ (bianeG t) * bianePhi t ^ (m + 1)) = 0 :=
          (mul_eq_zero.mp (by simpa [smul_eq_mul] using hzero)).resolve_left (Nat.cast_ne_zero.mpr (by omega))
        rw [show k - n = m from rfl, hcz, mul_zero]
      · have hfac : PowerSeries.coeff k (bianeG t ^ n * Q) = 0 := by
          rw [PowerSeries.coeff_mul]
          exact Finset.sum_eq_zero fun p hp => by
            rw [coeff_bianeG_pow_lt (by have := Finset.mem_antidiagonal.mp hp; omega) t, zero_mul]
        rw [hfac, mul_zero]
    · intro hnot; exact absurd hk hnot
  exact hRHS_P.symm.trans (hLHS.trans hRHS_X)

private lemma hasDerivAt_coeff_mul {A B A' B' : ℝ → PowerSeries ℝ} {t : ℝ}
    (hA : ∀ j, HasDerivAt (fun x => PowerSeries.coeff j (A x)) (PowerSeries.coeff j (A' t)) t)
    (hB : ∀ j, HasDerivAt (fun x => PowerSeries.coeff j (B x)) (PowerSeries.coeff j (B' t)) t)
    (j : ℕ) :
    HasDerivAt (fun x => PowerSeries.coeff j (A x * B x))
      (PowerSeries.coeff j (A' t * B t + A t * B' t)) t := by
  simp_rw [PowerSeries.coeff_mul]
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun p _ => (hA p.1).mul (hB p.2)

private lemma hasDerivAt_coeff_bianeG (j : ℕ) (t : ℝ) :
    HasDerivAt (fun x => PowerSeries.coeff j (bianeG x))
      (PowerSeries.coeff j (PowerSeries.X * bianeG t)) t := by
  have hexp (i : ℕ) : HasDerivAt (fun x => PowerSeries.coeff i (PowerSeries.rescale x (PowerSeries.exp ℝ)))
      (PowerSeries.coeff i (PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp ℝ))) t := by
    simp_rw [coeff_exp_real]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      exact hasDerivAt_const t (1 : ℝ)
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_exp_real]
      refine ((hasDerivAt_pow (r + 1) t).div_const (((r + 1).factorial : ℝ))).congr_deriv ?_
      have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]; field_simp [hr]
  have hmul := hasDerivAt_coeff_mul (A := fun _ => PowerSeries.X * (1 + PowerSeries.X)⁻¹)
    (A' := fun _ => 0) (B := fun x => PowerSeries.rescale x (PowerSeries.exp ℝ))
    (B' := fun x => PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℝ))
    (fun i => by simpa using hasDerivAt_const t (PowerSeries.coeff i (PowerSeries.X * (1 + PowerSeries.X)⁻¹)))
    hexp j
  exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    (by congr 1; unfold bianeG; ring)

private lemma hasDerivAt_coeff_bianeG_pow (n j : ℕ) (t : ℝ) :
    HasDerivAt (fun x => PowerSeries.coeff j (bianeG x ^ n))
      (PowerSeries.coeff j ((n : ℝ) • (PowerSeries.X * bianeG t ^ n))) t := by
  induction n generalizing j with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_smul, map_zero]; exact hasDerivAt_const t _
  | succ n ih =>
    have hmul := hasDerivAt_coeff_mul (A := fun x => bianeG x ^ n)
      (A' := fun x => (n : ℝ) • (PowerSeries.X * bianeG x ^ n))
      (B := bianeG) (B' := fun x => PowerSeries.X * bianeG x)
      (fun i => ih i) (fun i => hasDerivAt_coeff_bianeG i t) j
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by rw [pow_succ])).congr_deriv ?_
    congr 1; rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    simp only [Algebra.smul_def, map_natCast]; ring

/-- **Exact All-`k` Polynomial ODE for Biane Polynomials:**
for every `k ≥ 1` and `t : ℝ`,
`d/dt bianePoly k t = -(k / 2) ∑_{m=1}^{k-1} bianePoly m t * bianePoly (k - m) t`. -/
theorem hasDerivAt_bianePoly {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (bianePoly k)
      (-(k : ℝ) / 2 * ∑ m ∈ Finset.Ico 1 k, bianePoly m t * bianePoly (k - m) t) t := by
  let P : ℝ → PowerSeries ℝ := fun x => ∑ n ∈ Finset.Icc 1 k, PowerSeries.C (bianePoly n x) * bianeG x ^ n
  let P' : PowerSeries ℝ := ∑ n ∈ Finset.Icc 1 k,
    (PowerSeries.C (bianePolyDeriv n t) * bianeG t ^ n + PowerSeries.C (bianePoly n t * (n : ℝ)) * (PowerSeries.X * bianeG t ^ n))
  have hP_deriv (j : ℕ) (hj : j ≤ k) : PowerSeries.coeff j P' = 0 := by
    have h1 : HasDerivAt (fun x => PowerSeries.coeff j (P x)) (PowerSeries.coeff j P') t := by
      dsimp only [P, P']; simp_rw [map_sum]
      refine HasDerivAt.fun_sum fun n _ => ?_
      have hd := hasDerivAt_coeff_mul
        (A := fun x => PowerSeries.C (bianePoly n x)) (A' := fun x => PowerSeries.C (bianePolyDeriv n x))
        (B := fun x => bianeG x ^ n) (B' := fun x => (n : ℝ) • (PowerSeries.X * bianeG x ^ n))
        (fun i => by cases i with
          | zero => simpa using hasDerivAt_bianePoly_raw n t
          | succ _ => simpa [PowerSeries.coeff_C] using hasDerivAt_const t (0 : ℝ))
        (fun i => hasDerivAt_coeff_bianeG_pow n i t) j
      exact hd.congr_deriv (by congr 1; simp only [Algebra.smul_def, map_mul, map_natCast]; ring)
    exact h1.unique ((hasDerivAt_const t (PowerSeries.coeff j (PowerSeries.X : PowerSeries ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => bianePoly_lagrange_inversion k x j hj))
  let Q : PowerSeries ℝ := ∑ n ∈ Finset.Icc 1 k, PowerSeries.C (bianePoly n t * (n : ℝ)) * bianeG t ^ n
  let c : ℕ → ℝ := fun r =>
    bianePolyDeriv r t + ∑ m ∈ Finset.Ico 1 r, ((r : ℝ) - (m : ℝ)) * bianePoly m t * bianePoly (r - m) t
  have hcomb (j : ℕ) (hj : j ≤ k) :
      PowerSeries.coeff j (∑ r ∈ Finset.Icc 1 k, PowerSeries.C (c r) * bianeG t ^ r) = 0 := by
    have hP'_eq : P' = (∑ n ∈ Finset.Icc 1 k, PowerSeries.C (bianePolyDeriv n t) * bianeG t ^ n) + PowerSeries.X * Q := by
      dsimp only [P', Q]; rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hXQ : PowerSeries.coeff j (PowerSeries.X * Q) = PowerSeries.coeff j (P t * Q) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun p hp => by rw [bianePoly_lagrange_inversion k t p.1 (by have := Finset.mem_antidiagonal.mp hp; omega)]
    have hPQ : PowerSeries.coeff j (P t * Q) =
        PowerSeries.coeff j (∑ r ∈ Finset.Icc 1 k,
          PowerSeries.C (∑ m ∈ Finset.Ico 1 r, ((r : ℝ) - (m : ℝ)) * bianePoly m t * bianePoly (r - m) t) * bianeG t ^ r) := by
      dsimp only [P, Q]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, map_sum]
      have hterm (m n : ℕ) :
          PowerSeries.C (bianePoly m t) * bianeG t ^ m * (PowerSeries.C (bianePoly n t * (n : ℝ)) * bianeG t ^ n) =
            PowerSeries.C ((n : ℝ) * bianePoly m t * bianePoly n t) * bianeG t ^ (m + n) := by
        simp only [pow_add, map_mul]; ring
      simp_rw [hterm]; rw [← Finset.sum_product']
      let S := (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ k)
      rw [show ∑ p ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k,
            PowerSeries.coeff j (PowerSeries.C ((p.2 : ℝ) * bianePoly p.1 t * bianePoly p.2 t) * bianeG t ^ (p.1 + p.2)) =
          ∑ p ∈ S, PowerSeries.coeff j (PowerSeries.C ((p.2 : ℝ) * bianePoly p.1 t * bianePoly p.2 t) * bianeG t ^ (p.1 + p.2)) from
        (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => by
          have hgt : k < p.1 + p.2 := by simp only [Finset.mem_filter, hp, true_and, not_le] at hnot; exact hnot
          rw [PowerSeries.coeff_C_mul, coeff_bianeG_pow_lt (by omega) t, mul_zero]).symm]
      rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 k) (g := fun p : ℕ × ℕ => p.1 + p.2)
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2).1
          exact Finset.mem_Icc.mpr ⟨by omega, hp'.2⟩)]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_bij (fun p _ => p.1)
        (fun p hp => by
          have hpf := Finset.mem_filter.mp hp; have hpS := Finset.mem_filter.mp hpf.1
          have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp hpS.1).1
          have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp hpS.1).2
          exact Finset.mem_Ico.mpr ⟨h1.1, by omega⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext heq (by have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2; omega))
        (fun m hm => ⟨(m, r - m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, by have := (Finset.mem_Icc.mp hr).2; have := (Finset.mem_Ico.mp hm).2; omega⟩,
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hm).2; omega, by have := (Finset.mem_Icc.mp hr).2; omega⟩⟩,
            by have := (Finset.mem_Ico.mp hm).2; have := (Finset.mem_Icc.mp hr).2; omega⟩,
          by have := (Finset.mem_Ico.mp hm).2; omega⟩, rfl⟩)
        (fun p hp => by
          have hsum_r : p.1 + p.2 = r := (Finset.mem_filter.mp hp).2
          have hp2 : p.2 = r - p.1 := by omega
          rw [hsum_r, hp2, Nat.cast_sub (by omega : p.1 ≤ r)])
    have h0 := hP_deriv j hj; rw [hP'_eq, map_add, hXQ, hPQ] at h0
    rw [← h0, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [c, map_add, add_mul]
  have hck : c k = 0 := lower_tri_unique c t hcomb k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hsym : ∑ m ∈ Finset.Ico 1 k, ((k : ℝ) - (m : ℝ)) * bianePoly m t * bianePoly (k - m) t =
      ((k : ℝ) / 2) * ∑ m ∈ Finset.Ico 1 k, bianePoly m t * bianePoly (k - m) t := by
    have hrev : ∑ m ∈ Finset.Ico 1 k, ((k : ℝ) - (m : ℝ)) * bianePoly m t * bianePoly (k - m) t =
        ∑ m ∈ Finset.Ico 1 k, (m : ℝ) * bianePoly m t * bianePoly (k - m) t := by
      refine Finset.sum_bij (fun m _ => k - m)
        (fun m hm => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).2; omega, by have := (Finset.mem_Ico.mp hm).1; omega⟩)
        (fun m₁ hm₁ m₂ hm₂ heq => by have := (Finset.mem_Ico.mp hm₁).2; have := (Finset.mem_Ico.mp hm₂).2; omega)
        (fun m hm => ⟨k - m, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).2; omega, by have := (Finset.mem_Ico.mp hm).1; omega⟩,
          by have := (Finset.mem_Ico.mp hm).2; omega⟩)
        (fun m hm => by
          have hmle : m ≤ k := (Finset.mem_Ico.mp hm).2.le
          rw [show k - (k - m) = m by omega, Nat.cast_sub hmle]; ring)
    have h2 : 2 * ∑ m ∈ Finset.Ico 1 k, ((k : ℝ) - (m : ℝ)) * bianePoly m t * bianePoly (k - m) t =
        (k : ℝ) * ∑ m ∈ Finset.Ico 1 k, bianePoly m t * bianePoly (k - m) t := by
      calc 2 * ∑ m ∈ Finset.Ico 1 k, ((k : ℝ) - (m : ℝ)) * bianePoly m t * bianePoly (k - m) t
          = (∑ m ∈ Finset.Ico 1 k, ((k : ℝ) - (m : ℝ)) * bianePoly m t * bianePoly (k - m) t) +
            (∑ m ∈ Finset.Ico 1 k, (m : ℝ) * bianePoly m t * bianePoly (k - m) t) := by rw [← hrev]; ring
        _ = (k : ℝ) * ∑ m ∈ Finset.Ico 1 k, bianePoly m t * bianePoly (k - m) t := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  exact (hasDerivAt_bianePoly_raw k t).congr_deriv (by dsimp only [c] at hck; linarith)

/-- **Exact All-`k` Biane Differential Equation / Large-`N` Makeenko–Migdal Loop Equation:**
for every `k ≥ 1` and `t : ℝ`,
`d/dt ν_k(t) = -(k / 2) ν_k(t) - (k / 2) ∑_{m=1}^{k-1} ν_m(t) ν_{k-m}(t)`. -/
theorem hasDerivAt_bianeMoment {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (bianeMoment k)
      (-(k : ℝ) / 2 * bianeMoment k t -
        (k : ℝ) / 2 * ∑ m ∈ Finset.Ico 1 k, bianeMoment m t * bianeMoment (k - m) t) t := by
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(k : ℝ) * x / 2))
      (Real.exp (-(k : ℝ) * t / 2) * (-(k : ℝ) / 2)) t :=
    (Real.hasDerivAt_exp _).comp t (by simpa using ((hasDerivAt_id t).const_mul (-(k : ℝ))).div_const 2)
  refine (hexp.mul (hasDerivAt_bianePoly hk t)).congr_deriv ?_
  have hsum_exp : Real.exp (-(k : ℝ) * t / 2) * ∑ m ∈ Finset.Ico 1 k, bianePoly m t * bianePoly (k - m) t =
      ∑ m ∈ Finset.Ico 1 k, bianeMoment m t * bianeMoment (k - m) t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hexp_add : Real.exp (-(m : ℝ) * t / 2) * Real.exp (-((k - m : ℕ) : ℝ) * t / 2) =
        Real.exp (-(k : ℝ) * t / 2) := by
      rw [← Real.exp_add, Nat.cast_sub (Finset.mem_Ico.mp hm).2.le]; congr 1; ring
    unfold bianeMoment
    calc Real.exp (-(k : ℝ) * t / 2) * (bianePoly m t * bianePoly (k - m) t)
        = (Real.exp (-(m : ℝ) * t / 2) * Real.exp (-((k - m : ℕ) : ℝ) * t / 2)) *
            (bianePoly m t * bianePoly (k - m) t) := by rw [hexp_add]
      _ = _ := by ring
  unfold bianeMoment at *
  linear_combination -(k : ℝ) / 2 * hsum_exp

end
end EverythingIsALie.Bridge.YangMills2DBianeMasterField
