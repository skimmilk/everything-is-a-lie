/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Hirzebruch Multiplicative Sequences (`L`, `Â`, `Td`) from Formal Power Series

First-principles formalization of Hirzebruch's multiplicative sequences over `ℚ` and over
arbitrary commutative `ℚ`-algebras via formal power series and the splitting principle:

1. **Characteristic Formal Power Series in `PowerSeries ℚ`:**
   - Exact inverse identities `Q_L * sinhc(x) = cosh(x)`, `Q_Ahat * sinhc(x/2) = 1`, and
     `Q_Td * ((1 - exp(-x)) / x) = 1`.
   - Exact `Spinᶜ` / Todd–`Â` power-series identity `Q_Td = exp(x / 2) * Q_Ahat`.
   - Exact rational Taylor coefficients through degree `6` (`x⁶`).
2. **Splitting-Principle Derivation of Universal Hirzebruch Polynomials:**
   - Exact Whitney-sum multiplicativity `mulSeq Q (xs ++ ys) = mulSeq Q xs * mulSeq Q ys`
     over any commutative `ℚ`-algebra `R`.
   - First-principles induction deriving `L₁, L₂, L₃`, `Â₁, Â₂, Â₃`, and `Td₁, Td₂, Td₃, Td₄`
     directly from `∏_i Q(x_i)` in terms of elementary symmetric Pontryagin and Chern classes.
3. **Newton-Identity Curvature Bridge & 4D `Spinᶜ` Index Polynomial:**
   - Exact Pontryagin-to-curvature-trace formulas `(p₁, p₂, p₃)` in terms of
     `tr R^{2k} = (-1)^k * 2 * ∑ x_j^{2k}`.
   - Exact 4D `Spinᶜ` index density `[e^{c/2} Â(p)]₄ = (1/8) c² - (1/24) p₁ = (c² - L₁(p₁)) / 8`.
-/

namespace EverythingIsALie.Topology.Hirzebruch

open PowerSeries
open scoped BigOperators

noncomputable section

/-! ### 1. Characteristic Formal Power Series over `ℚ` -/

/-- Formal exponential series `exp(a x) = ∑_{n ≥ 0} (a^n / n!) x^n` in `PowerSeries ℚ`. -/
def expSeries (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => a ^ n / (Nat.factorial n : ℚ)

/-- Formal hyperbolic cosine series `cosh(a x) = ∑_{k ≥ 0} (a^{2k} / (2k)!) x^{2k}`. -/
def coshSeries (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then a ^ n / (Nat.factorial n : ℚ) else 0

/-- Formal series `sinh(a x) / (a x) = ∑_{k ≥ 0} (a^{2k} / (2k + 1)!) x^{2k}` (constant term `1`). -/
def sinhcSeries (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then a ^ n / (Nat.factorial (n + 1) : ℚ) else 0

/-- Formal Todd denominator series `(1 - exp(-x)) / x = ∑_{n ≥ 0} ((-1)^n / (n + 1)!) x^n`. -/
def tdDenomSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n / (Nat.factorial (n + 1) : ℚ)

@[simp] theorem coeff_expSeries (a : ℚ) (n : ℕ) :
    coeff n (expSeries a) = a ^ n / (Nat.factorial n : ℚ) := by simp [expSeries]
@[simp] theorem coeff_coshSeries (a : ℚ) (n : ℕ) :
    coeff n (coshSeries a) = if Even n then a ^ n / (Nat.factorial n : ℚ) else 0 := by
  simp [coshSeries]
@[simp] theorem coeff_sinhcSeries (a : ℚ) (n : ℕ) :
    coeff n (sinhcSeries a) = if Even n then a ^ n / (Nat.factorial (n + 1) : ℚ) else 0 := by
  simp [sinhcSeries]
@[simp] theorem coeff_tdDenomSeries (n : ℕ) :
    coeff n tdDenomSeries = (-1 : ℚ) ^ n / (Nat.factorial (n + 1) : ℚ) := by simp [tdDenomSeries]
@[simp] theorem constantCoeff_expSeries (a : ℚ) : constantCoeff (expSeries a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_expSeries]; simp
@[simp] theorem constantCoeff_sinhcSeries (a : ℚ) : constantCoeff (sinhcSeries a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_sinhcSeries]; simp
@[simp] theorem constantCoeff_tdDenomSeries : constantCoeff tdDenomSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_tdDenomSeries]; simp

/-- Formal exponential addition law `exp(a x) * exp(b x) = exp((a + b) x)` in `PowerSeries ℚ`. -/
theorem expSeries_mul (a b : ℚ) : expSeries a * expSeries b = expSeries (a + b) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_expSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hfac_ne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac_ne, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
      (Nat.factorial n : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hk_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : (Nat.factorial (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  simp only [coeff_expSeries]; field_simp [hk_ne, hnk_ne]; rw [← hchoose]; ring

/-- `2 * cosh(a x) = exp(a x) + exp(-a x)` in `PowerSeries ℚ`. -/
theorem two_mul_coshSeries (a : ℚ) :
    PowerSeries.C (2 : ℚ) * coshSeries a = expSeries a + expSeries (-a) := by
  ext n; simp only [PowerSeries.coeff_C_mul, map_add, coeff_coshSeries, coeff_expSeries]
  by_cases hn : Even n
  · rw [if_pos hn, hn.neg_pow]; ring
  · rw [if_neg hn, (Nat.not_even_iff_odd.mp hn).neg_pow]; ring

/-- `(2 a) * x * sinhc(a x) = exp(a x) - exp(-a x)` in `PowerSeries ℚ`. -/
theorem X_mul_sinhcSeries (a : ℚ) :
    PowerSeries.C (2 * a) * PowerSeries.X * sinhcSeries a = expSeries a - expSeries (-a) := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_sinhcSeries,
      map_sub, coeff_expSeries, coeff_expSeries]
    by_cases hm : Even m
    · rw [if_pos hm, hm.add_one.neg_pow, pow_succ]; ring
    · rw [if_neg hm, (Nat.not_even_iff_odd.mp hm).add_one.neg_pow]; ring

/-- `x * ((1 - exp(-x)) / x) = 1 - exp(-x)` in `PowerSeries ℚ`. -/
theorem X_mul_tdDenomSeries : PowerSeries.X * tdDenomSeries = 1 - expSeries (-1) := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_tdDenomSeries, map_sub, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero m), coeff_expSeries, pow_succ]; ring

/-- Exact denominator identity `((1 - exp(-x)) / x) * exp(x / 2) = sinh(x / 2) / (x / 2)`. -/
theorem tdDenomSeries_mul_expHalf : tdDenomSeries * expSeries (1 / 2) = sinhcSeries (1 / 2) := by
  have hX : PowerSeries.X * (tdDenomSeries * expSeries (1 / 2)) =
      PowerSeries.X * sinhcSeries (1 / 2) := by
    have h1 : PowerSeries.X * (tdDenomSeries * expSeries (1 / 2)) =
        expSeries (1 / 2) - expSeries (-(1 / 2)) := by
      calc PowerSeries.X * (tdDenomSeries * expSeries (1 / 2))
          = (PowerSeries.X * tdDenomSeries) * expSeries (1 / 2) := by ring
        _ = (1 - expSeries (-1)) * expSeries (1 / 2) := by rw [X_mul_tdDenomSeries]
        _ = expSeries (1 / 2) - expSeries (-1) * expSeries (1 / 2) := by ring
        _ = expSeries (1 / 2) - expSeries (-1 + 1 / 2) := by rw [expSeries_mul]
        _ = expSeries (1 / 2) - expSeries (-(1 / 2)) := by norm_num
    have h2 : PowerSeries.X * sinhcSeries (1 / 2) = expSeries (1 / 2) - expSeries (-(1 / 2)) := by
      have h := X_mul_sinhcSeries (1 / 2); norm_num at h; simpa using h
    rw [h1, h2]
  ext n; simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX

/-- Hirzebruch `L`-genus characteristic series `Q_L(x) = x / tanh(x) = cosh(x) / sinhc(x)`. -/
def Q_L : PowerSeries ℚ := coshSeries 1 * (sinhcSeries 1)⁻¹
/-- Hirzebruch `Â`-genus characteristic series `Q_Ahat(x) = (x / 2) / sinh(x / 2)`. -/
def Q_Ahat : PowerSeries ℚ := (sinhcSeries (1 / 2))⁻¹
/-- Hirzebruch Todd-genus characteristic series `Q_Td(x) = x / (1 - exp(-x))`. -/
def Q_Td : PowerSeries ℚ := tdDenomSeries⁻¹

/-- Exact inverse identity `Q_L(x) * (sinh(x) / x) = cosh(x)` in `PowerSeries ℚ`. -/
theorem Q_L_mul_sinhc : Q_L * sinhcSeries 1 = coshSeries 1 := by
  unfold Q_L; rw [mul_assoc, PowerSeries.inv_mul_cancel (sinhcSeries 1) (by simp), mul_one]

/-- Exact inverse identity `Q_Ahat(x) * (sinh(x / 2) / (x / 2)) = 1` in `PowerSeries ℚ`. -/
theorem Q_Ahat_mul_sinhcHalf : Q_Ahat * sinhcSeries (1 / 2) = 1 :=
  PowerSeries.inv_mul_cancel (sinhcSeries (1 / 2)) (by simp)

/-- Exact inverse identity `Q_Td(x) * ((1 - exp(-x)) / x) = 1` in `PowerSeries ℚ`. -/
theorem Q_Td_mul_tdDenom : Q_Td * tdDenomSeries = 1 :=
  PowerSeries.inv_mul_cancel tdDenomSeries (by simp)

/-- **Exact `Spinᶜ` / Todd–`Â` Power-Series Identity:** `Q_Td(x) = exp(x / 2) * Q_Ahat(x)`. -/
theorem Q_Td_eq_expHalf_mul_Q_Ahat : Q_Td = expSeries (1 / 2) * Q_Ahat := by
  calc Q_Td = Q_Td * 1 := (mul_one Q_Td).symm
    _ = Q_Td * (sinhcSeries (1 / 2) * Q_Ahat) := by
          rw [mul_comm (sinhcSeries (1 / 2)) Q_Ahat, Q_Ahat_mul_sinhcHalf]
    _ = Q_Td * ((tdDenomSeries * expSeries (1 / 2)) * Q_Ahat) := by rw [tdDenomSeries_mul_expHalf]
    _ = (Q_Td * tdDenomSeries) * (expSeries (1 / 2) * Q_Ahat) := by ring
    _ = expSeries (1 / 2) * Q_Ahat := by rw [Q_Td_mul_tdDenom, one_mul]

/-! ### 2. Exact Taylor Coefficients Through Degree `6` -/

/-- Exact product coefficients `coeff k (f * g)` for `k ≤ 6`. -/
theorem coeff_mul_le6 {R : Type*} [CommRing R] (f g : PowerSeries R) :
    (coeff 0 (f * g) = coeff 0 f * coeff 0 g) ∧
    (coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g) ∧
    (coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g) ∧
    (coeff 3 (f * g) = coeff 0 f * coeff 3 g + coeff 1 f * coeff 2 g +
      coeff 2 f * coeff 1 g + coeff 3 f * coeff 0 g) ∧
    (coeff 4 (f * g) = coeff 0 f * coeff 4 g + coeff 1 f * coeff 3 g +
      coeff 2 f * coeff 2 g + coeff 3 f * coeff 1 g + coeff 4 f * coeff 0 g) ∧
    (coeff 5 (f * g) = coeff 0 f * coeff 5 g + coeff 1 f * coeff 4 g + coeff 2 f * coeff 3 g +
      coeff 3 f * coeff 2 g + coeff 4 f * coeff 1 g + coeff 5 f * coeff 0 g) ∧
    (coeff 6 (f * g) = coeff 0 f * coeff 6 g + coeff 1 f * coeff 5 g + coeff 2 f * coeff 4 g +
      coeff 3 f * coeff 3 g + coeff 4 f * coeff 2 g + coeff 5 f * coeff 1 g +
      coeff 6 f * coeff 0 g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]

private lemma coeffs_le6_of_mul {f g h : PowerSeries ℚ} (heq : f * g = h)
    {c0 c1 c2 c3 c4 c5 c6 : ℚ} (hg0 : coeff 0 g = 1)
    (h0 : c0 * coeff 0 g = coeff 0 h)
    (h1 : c0 * coeff 1 g + c1 * coeff 0 g = coeff 1 h)
    (h2 : c0 * coeff 2 g + c1 * coeff 1 g + c2 * coeff 0 g = coeff 2 h)
    (h3 : c0 * coeff 3 g + c1 * coeff 2 g + c2 * coeff 1 g + c3 * coeff 0 g = coeff 3 h)
    (h4 : c0 * coeff 4 g + c1 * coeff 3 g + c2 * coeff 2 g + c3 * coeff 1 g +
      c4 * coeff 0 g = coeff 4 h)
    (h5 : c0 * coeff 5 g + c1 * coeff 4 g + c2 * coeff 3 g + c3 * coeff 2 g +
      c4 * coeff 1 g + c5 * coeff 0 g = coeff 5 h)
    (h6 : c0 * coeff 6 g + c1 * coeff 5 g + c2 * coeff 4 g + c3 * coeff 3 g +
      c4 * coeff 2 g + c5 * coeff 1 g + c6 * coeff 0 g = coeff 6 h) :
    coeff 0 f = c0 ∧ coeff 1 f = c1 ∧ coeff 2 f = c2 ∧ coeff 3 f = c3 ∧
    coeff 4 f = c4 ∧ coeff 5 f = c5 ∧ coeff 6 f = c6 := by
  have hm := coeff_mul_le6 f g
  have e0 := (hm.1.symm.trans (congrArg (coeff 0) heq)).trans h0.symm
  have e1 := (hm.2.1.symm.trans (congrArg (coeff 1) heq)).trans h1.symm
  have e2 := (hm.2.2.1.symm.trans (congrArg (coeff 2) heq)).trans h2.symm
  have e3 := (hm.2.2.2.1.symm.trans (congrArg (coeff 3) heq)).trans h3.symm
  have e4 := (hm.2.2.2.2.1.symm.trans (congrArg (coeff 4) heq)).trans h4.symm
  have e5 := (hm.2.2.2.2.2.1.symm.trans (congrArg (coeff 5) heq)).trans h5.symm
  have e6 := (hm.2.2.2.2.2.2.symm.trans (congrArg (coeff 6) heq)).trans h6.symm
  rw [hg0] at e0 e1 e2 e3 e4 e5 e6
  have f0 : coeff 0 f = c0 := by linarith
  rw [f0] at e1 e2 e3 e4 e5 e6; have f1 : coeff 1 f = c1 := by linarith
  rw [f1] at e2 e3 e4 e5 e6; have f2 : coeff 2 f = c2 := by linarith
  rw [f2] at e3 e4 e5 e6; have f3 : coeff 3 f = c3 := by linarith
  rw [f3] at e4 e5 e6; have f4 : coeff 4 f = c4 := by linarith
  rw [f4] at e5 e6; have f5 : coeff 5 f = c5 := by linarith
  rw [f5] at e6; exact ⟨f0, f1, f2, f3, f4, f5, by linarith⟩

/-- Exact Taylor coefficients of `Q_L(x) = 1 + (1/3) x² - (1/45) x⁴ + (2/945) x⁶ + O(x⁸)`. -/
theorem Q_L_coeffs :
    coeff 0 Q_L = 1 ∧ coeff 1 Q_L = 0 ∧ coeff 2 Q_L = 1 / 3 ∧ coeff 3 Q_L = 0 ∧
    coeff 4 Q_L = -1 / 45 ∧ coeff 5 Q_L = 0 ∧ coeff 6 Q_L = 2 / 945 :=
  coeffs_le6_of_mul Q_L_mul_sinhc (by simp [Nat.factorial])
    (by simp [Nat.factorial]) (by simp [Nat.factorial])
    (by simp [Nat.factorial]; norm_num) (by simp [Nat.factorial]; norm_num)
    (by simp [Nat.factorial]; norm_num) (by simp [Nat.factorial]; norm_num)
    (by simp [Nat.factorial]; norm_num)

/-- Exact Taylor coefficients of `Q_Ahat(x) = 1 - (1/24) x² + (7/5760) x⁴ - (31/967680) x⁶ + O(x⁸)`. -/
theorem Q_Ahat_coeffs :
    coeff 0 Q_Ahat = 1 ∧ coeff 1 Q_Ahat = 0 ∧ coeff 2 Q_Ahat = -1 / 24 ∧ coeff 3 Q_Ahat = 0 ∧
    coeff 4 Q_Ahat = 7 / 5760 ∧ coeff 5 Q_Ahat = 0 ∧ coeff 6 Q_Ahat = -31 / 967680 :=
  coeffs_le6_of_mul Q_Ahat_mul_sinhcHalf (by simp [Nat.factorial])
    (by simp [Nat.factorial]) (by simp [Nat.factorial])
    (by simp [Nat.factorial]; norm_num) (by simp [Nat.factorial]; norm_num)
    (by simp [Nat.factorial]; norm_num) (by simp [Nat.factorial]; norm_num)
    (by simp [Nat.factorial]; norm_num)

/-- Exact Taylor coefficients of `Q_Td(x) = 1 + (1/2) x + (1/12) x² - (1/720) x⁴ + (1/30240) x⁶ + O(x⁸)`. -/
theorem Q_Td_coeffs :
    coeff 0 Q_Td = 1 ∧ coeff 1 Q_Td = 1 / 2 ∧ coeff 2 Q_Td = 1 / 12 ∧ coeff 3 Q_Td = 0 ∧
    coeff 4 Q_Td = -1 / 720 ∧ coeff 5 Q_Td = 0 ∧ coeff 6 Q_Td = 1 / 30240 :=
  coeffs_le6_of_mul Q_Td_mul_tdDenom (by simp [Nat.factorial])
    (by simp [Nat.factorial]) (by simp [Nat.factorial]; norm_num)
    (by simp [Nat.factorial]; norm_num) (by simp [Nat.factorial]; norm_num)
    (by simp [Nat.factorial]; norm_num) (by simp [Nat.factorial]; norm_num)
    (by simp [Nat.factorial]; norm_num)

/-! ### 3. Splitting-Principle Multiplicative Sequences & Universal Polynomials -/

/-- Linear characteristic series `1 + T` whose multiplicative sequence yields Chern classes. -/
def linearFactor : PowerSeries ℚ := 1 + PowerSeries.X

private lemma coeff_linearFactor (n : ℕ) :
    coeff n linearFactor = if n = 0 then 1 else if n = 1 then 1 else 0 := by
  unfold linearFactor; rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases n with _ | _ | n <;> simp

section SplittingPrinciple

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Substitution `Q(r * T) = ∑_{n ≥ 0} (Q_n • r^n) T^n` in `PowerSeries R`. -/
def scaleSeries (Q : PowerSeries ℚ) (r : R) : PowerSeries R :=
  PowerSeries.mk fun n => (coeff n Q) • r ^ n

@[simp] theorem coeff_scaleSeries (Q : PowerSeries ℚ) (r : R) (n : ℕ) :
    coeff n (scaleSeries Q r) = (coeff n Q) • r ^ n := by simp [scaleSeries]

theorem scaleSeries_mul (P Q : PowerSeries ℚ) (r : R) :
    scaleSeries (P * Q) r = scaleSeries P r * scaleSeries Q r := by
  ext n; simp only [coeff_scaleSeries, PowerSeries.coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add, Algebra.smul_def, Algebra.smul_def,
    Algebra.smul_def, map_mul]; ring

theorem scaleSeries_exp_add (a : ℚ) (r₁ r₂ : R) :
    scaleSeries (expSeries a) (r₁ + r₂) =
      scaleSeries (expSeries a) r₁ * scaleSeries (expSeries a) r₂ := by
  ext n
  rw [coeff_scaleSeries, coeff_expSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
      (Nat.factorial n : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hk_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : (Nat.factorial (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hfn_ne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (a ^ n / (Nat.factorial n : ℚ)) * (Nat.choose n k : ℚ) =
      (a ^ k / (Nat.factorial k : ℚ)) * (a ^ (n - k) / (Nat.factorial (n - k) : ℚ)) := by
    have hpow : a ^ k * a ^ (n - k) = a ^ n := by rw [← pow_add, Nat.add_sub_cancel' hle]
    field_simp [hk_ne, hnk_ne, hfn_ne]; rw [← hchoose, ← hpow]; ring
  simp only [coeff_scaleSeries, coeff_expSeries, Algebra.smul_def]
  have hnat : (Nat.choose n k : R) = algebraMap ℚ R (Nat.choose n k : ℚ) := by simp
  rw [hnat]
  calc algebraMap ℚ R (a ^ n / (Nat.factorial n : ℚ)) *
        (r₁ ^ k * r₂ ^ (n - k) * algebraMap ℚ R (Nat.choose n k : ℚ))
      = algebraMap ℚ R ((a ^ n / (Nat.factorial n : ℚ)) * (Nat.choose n k : ℚ)) *
          (r₁ ^ k * r₂ ^ (n - k)) := by rw [map_mul]; ring
    _ = algebraMap ℚ R (a ^ k / (Nat.factorial k : ℚ)) * r₁ ^ k *
          (algebraMap ℚ R (a ^ (n - k) / (Nat.factorial (n - k) : ℚ)) * r₂ ^ (n - k)) := by
            rw [hq, map_mul]; ring

/-- Splitting-principle multiplicative sequence `∏_{x ∈ xs} Q(x T)` for a finite list of roots `xs`. -/
def mulSeq (Q : PowerSeries ℚ) (xs : List R) : PowerSeries R := (xs.map (scaleSeries Q)).prod

@[simp] theorem mulSeq_nil (Q : PowerSeries ℚ) : mulSeq Q ([] : List R) = 1 := rfl
@[simp] theorem mulSeq_cons (Q : PowerSeries ℚ) (a : R) (tl : List R) :
    mulSeq Q (a :: tl) = scaleSeries Q a * mulSeq Q tl := rfl

/-- **Whitney-Sum Multiplicativity:** `∏_{x ∈ xs ++ ys} Q(x T) = (∏_{x ∈ xs} Q(x T)) * (∏_{y ∈ ys} Q(y T))`. -/
theorem mulSeq_append (Q : PowerSeries ℚ) (xs ys : List R) :
    mulSeq Q (xs ++ ys) = mulSeq Q xs * mulSeq Q ys := by simp [mulSeq]

theorem mulSeq_mul (P Q : PowerSeries ℚ) (xs : List R) :
    mulSeq (P * Q) xs = mulSeq P xs * mulSeq Q xs := by
  induction xs with
  | nil => simp
  | cons a tl ih => rw [mulSeq_cons, mulSeq_cons, mulSeq_cons, scaleSeries_mul, ih]; ring

/-- Total Chern polynomial `∏_{x ∈ xs} (1 + x T)` in `PowerSeries R`. -/
def totalChern (xs : List R) : PowerSeries R := mulSeq linearFactor xs
/-- `k`-th elementary symmetric Chern class `c_k(xs) = e_k(x₁, ..., x_n)`. -/
def chernClass (k : ℕ) (xs : List R) : R := coeff k (totalChern xs)
/-- Total Pontryagin polynomial `∏_{x ∈ xs} (1 + x² T)` in `PowerSeries R`. -/
def totalPontryagin (xs : List R) : PowerSeries R := totalChern (xs.map (· ^ 2))
/-- `k`-th elementary symmetric Pontryagin class `p_k(xs) = e_k(x₁², ..., x_n²)`. -/
def pontryaginClass (k : ℕ) (xs : List R) : R := coeff k (totalPontryagin xs)

theorem totalChern_append (xs ys : List R) :
    totalChern (xs ++ ys) = totalChern xs * totalChern ys := mulSeq_append linearFactor xs ys

theorem totalPontryagin_append (xs ys : List R) :
    totalPontryagin (xs ++ ys) = totalPontryagin xs * totalPontryagin ys := by
  simp [totalPontryagin, totalChern_append]

@[simp] theorem chernClass_zero (xs : List R) : chernClass 0 xs = 1 := by
  induction xs with
  | nil => simp [chernClass, totalChern]
  | cons a tl ih =>
    rw [chernClass, totalChern, mulSeq_cons, (coeff_mul_le6 _ _).1, coeff_scaleSeries,
      coeff_linearFactor]
    simpa [chernClass, totalChern] using ih

theorem chernClass_cons_succ (k : ℕ) (a : R) (tl : List R) :
    chernClass (k + 1) (a :: tl) = a * chernClass k tl + chernClass (k + 1) tl := by
  simp only [chernClass, totalChern, mulSeq_cons, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ i ∈ Finset.range k,
      coeff (i + 2) (scaleSeries linearFactor a) *
        coeff (k + 1 - (i + 2)) (mulSeq linearFactor tl) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [coeff_linearFactor]
  rw [hrest, zero_add]; simp [coeff_linearFactor, add_comm]

theorem chernClass_one_eq_sum (xs : List R) : chernClass 1 xs = xs.sum := by
  induction xs with
  | nil => simp [chernClass, totalChern]
  | cons a tl ih => rw [chernClass_cons_succ 0 a tl, chernClass_zero, mul_one, ih, List.sum_cons]

@[simp] theorem pontryaginClass_zero (xs : List R) : pontryaginClass 0 xs = 1 :=
  chernClass_zero (xs.map (· ^ 2))

theorem pontryaginClass_cons_succ (k : ℕ) (a : R) (tl : List R) :
    pontryaginClass (k + 1) (a :: tl) = a ^ 2 * pontryaginClass k tl + pontryaginClass (k + 1) tl :=
  chernClass_cons_succ k (a ^ 2) (tl.map (· ^ 2))

theorem mulSeq_expSeries (a : ℚ) (xs : List R) :
    mulSeq (expSeries a) xs = scaleSeries (expSeries a) (chernClass 1 xs) := by
  induction xs with
  | nil =>
    ext n; simp only [mulSeq_nil, chernClass, totalChern, coeff_scaleSeries, coeff_expSeries]
    cases n <;> simp
  | cons x tl ih =>
    rw [mulSeq_cons, ih, chernClass_cons_succ 0, chernClass_zero, mul_one, scaleSeries_exp_add]

/-- **Splitting-Principle Todd–`Â` Bundle Identity:**
`∏_i Q_Td(x_i T) = exp(c₁(x) T / 2) * ∏_i Q_Ahat(x_i T)` for arbitrary finite roots `xs`. -/
theorem mulSeq_Q_Td_eq_expHalf_mul_Q_Ahat (xs : List R) :
    mulSeq Q_Td xs = scaleSeries (expSeries (1 / 2)) (chernClass 1 xs) * mulSeq Q_Ahat xs := by
  rw [Q_Td_eq_expHalf_mul_Q_Ahat, mulSeq_mul, mulSeq_expSeries]

/-! ### 4. Universal Hirzebruch Polynomials `L_k`, `Â_k`, `Td_k` -/

/-- Hirzebruch `L₁(p₁) = (1/3) p₁`. -/
def LPoly1 (p1 : R) : R := (1 / 3 : ℚ) • p1
/-- Hirzebruch `L₂(p₁, p₂) = (1/45) (7 p₂ - p₁²)`. -/
def LPoly2 (p1 p2 : R) : R := (1 / 45 : ℚ) • (7 * p2 - p1 ^ 2)
/-- Hirzebruch `L₃(p₁, p₂, p₃) = (1/945) (62 p₃ - 13 p₂ p₁ + 2 p₁³)`. -/
def LPoly3 (p1 p2 p3 : R) : R := (1 / 945 : ℚ) • (62 * p3 - 13 * p2 * p1 + 2 * p1 ^ 3)
/-- Hirzebruch `Â₁(p₁) = -(1/24) p₁`. -/
def AHatPoly1 (p1 : R) : R := (-1 / 24 : ℚ) • p1
/-- Hirzebruch `Â₂(p₁, p₂) = (1/5760) (7 p₁² - 4 p₂)`. -/
def AHatPoly2 (p1 p2 : R) : R := (1 / 5760 : ℚ) • (7 * p1 ^ 2 - 4 * p2)
/-- Hirzebruch `Â₃(p₁, p₂, p₃) = (1/967680) (-31 p₁³ + 44 p₁ p₂ - 16 p₃)`. -/
def AHatPoly3 (p1 p2 p3 : R) : R :=
  (1 / 967680 : ℚ) • (-31 * p1 ^ 3 + 44 * p1 * p2 - 16 * p3)
/-- Hirzebruch `Td₁(c₁) = (1/2) c₁`. -/
def TdPoly1 (c1 : R) : R := (1 / 2 : ℚ) • c1
/-- Hirzebruch `Td₂(c₁, c₂) = (1/12) (c₁² + c₂)`. -/
def TdPoly2 (c1 c2 : R) : R := (1 / 12 : ℚ) • (c1 ^ 2 + c2)
/-- Hirzebruch `Td₃(c₁, c₂) = (1/24) c₁ c₂`. -/
def TdPoly3 (c1 c2 : R) : R := (1 / 24 : ℚ) • (c1 * c2)
/-- Hirzebruch `Td₄(c₁, c₂, c₃, c₄) = (1/720) (-c₄ + c₃ c₁ + 3 c₂² + 4 c₂ c₁² - c₁⁴)`. -/
def TdPoly4 (c1 c2 c3 c4 : R) : R :=
  (1 / 720 : ℚ) • (-c4 + c3 * c1 + 3 * c2 ^ 2 + 4 * c2 * c1 ^ 2 - c1 ^ 4)

private lemma eq_of_qMul_eq {n : ℕ} (hn : n ≠ 0) {x y : R}
    (h : (n : ℚ) • x = (n : ℚ) • y) : x = y := by
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc x = ((n : ℚ)⁻¹ * (n : ℚ)) • x := by rw [inv_mul_cancel₀ hq, one_smul]
    _ = (n : ℚ)⁻¹ • ((n : ℚ) • y) := by rw [mul_smul, h]
    _ = y := by rw [← mul_smul, inv_mul_cancel₀ hq, one_smul]

/-- **Splitting-Principle Derivation of `L₁, L₂, L₃`:**
For arbitrary finite Pontryagin roots `xs : List R`, the coefficients of `∏_i Q_L(x_i T)` through
degree `6` equal `(1, 0, L₁(p₁), 0, L₂(p₁, p₂), 0, L₃(p₁, p₂, p₃))`. -/
theorem mulSeq_Q_L_coeffs (xs : List R) :
    coeff 0 (mulSeq Q_L xs) = 1 ∧ coeff 1 (mulSeq Q_L xs) = 0 ∧
    coeff 2 (mulSeq Q_L xs) = LPoly1 (pontryaginClass 1 xs) ∧ coeff 3 (mulSeq Q_L xs) = 0 ∧
    coeff 4 (mulSeq Q_L xs) = LPoly2 (pontryaginClass 1 xs) (pontryaginClass 2 xs) ∧
    coeff 5 (mulSeq Q_L xs) = 0 ∧
    coeff 6 (mulSeq Q_L xs) =
      LPoly3 (pontryaginClass 1 xs) (pontryaginClass 2 xs) (pontryaginClass 3 xs) := by
  induction xs with
  | nil => simp [LPoly1, LPoly2, LPoly3, pontryaginClass, totalPontryagin, totalChern, coeff_one]
  | cons a tl ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5, h6⟩; rcases Q_L_coeffs with ⟨q0, q1, q2, q3, q4, q5, q6⟩
    have hm := coeff_mul_le6 (scaleSeries Q_L a) (mulSeq Q_L tl)
    have hp1 : pontryaginClass 1 (a :: tl) = a ^ 2 + pontryaginClass 1 tl := by
      rw [pontryaginClass_cons_succ 0, pontryaginClass_zero, mul_one]
    have hp2 := pontryaginClass_cons_succ 1 a tl; have hp3 := pontryaginClass_cons_succ 2 a tl
    simp only [mulSeq_cons, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2, coeff_scaleSeries, q0, q1, q2, q3, q4, q5, q6, h0, h1, h2, h3, h4, h5, h6,
      hp1, hp2, hp3, one_smul, zero_smul, mul_zero, zero_mul, add_zero, pow_zero, one_mul, mul_one]
    refine ⟨trivial, trivial, ?_, trivial, ?_, trivial, ?_⟩
    · apply eq_of_qMul_eq (n := 3) (by decide)
      simp only [LPoly1, smul_add, ← mul_smul]; norm_num; ring
    · apply eq_of_qMul_eq (n := 45) (by decide)
      simp only [LPoly1, LPoly2, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul]
      norm_num; simp only [Algebra.smul_def, map_ofNat]; ring
    · apply eq_of_qMul_eq (n := 945) (by decide)
      simp only [LPoly1, LPoly2, LPoly3, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul]
      norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- **Splitting-Principle Derivation of `Â₁, Â₂, Â₃`:**
For arbitrary finite Pontryagin roots `xs : List R`, the coefficients of `∏_i Q_Ahat(x_i T)` through
degree `6` equal `(1, 0, Â₁(p₁), 0, Â₂(p₁, p₂), 0, Â₃(p₁, p₂, p₃))`. -/
theorem mulSeq_Q_Ahat_coeffs (xs : List R) :
    coeff 0 (mulSeq Q_Ahat xs) = 1 ∧ coeff 1 (mulSeq Q_Ahat xs) = 0 ∧
    coeff 2 (mulSeq Q_Ahat xs) = AHatPoly1 (pontryaginClass 1 xs) ∧ coeff 3 (mulSeq Q_Ahat xs) = 0 ∧
    coeff 4 (mulSeq Q_Ahat xs) = AHatPoly2 (pontryaginClass 1 xs) (pontryaginClass 2 xs) ∧
    coeff 5 (mulSeq Q_Ahat xs) = 0 ∧
    coeff 6 (mulSeq Q_Ahat xs) =
      AHatPoly3 (pontryaginClass 1 xs) (pontryaginClass 2 xs) (pontryaginClass 3 xs) := by
  induction xs with
  | nil =>
    simp [AHatPoly1, AHatPoly2, AHatPoly3, pontryaginClass, totalPontryagin, totalChern, coeff_one]
  | cons a tl ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    rcases Q_Ahat_coeffs with ⟨q0, q1, q2, q3, q4, q5, q6⟩
    have hm := coeff_mul_le6 (scaleSeries Q_Ahat a) (mulSeq Q_Ahat tl)
    have hp1 : pontryaginClass 1 (a :: tl) = a ^ 2 + pontryaginClass 1 tl := by
      rw [pontryaginClass_cons_succ 0, pontryaginClass_zero, mul_one]
    have hp2 := pontryaginClass_cons_succ 1 a tl; have hp3 := pontryaginClass_cons_succ 2 a tl
    simp only [mulSeq_cons, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2, coeff_scaleSeries, q0, q1, q2, q3, q4, q5, q6, h0, h1, h2, h3, h4, h5, h6,
      hp1, hp2, hp3, one_smul, zero_smul, mul_zero, zero_mul, add_zero, pow_zero, one_mul, mul_one]
    refine ⟨trivial, trivial, ?_, trivial, ?_, trivial, ?_⟩
    · apply eq_of_qMul_eq (n := 24) (by decide)
      simp only [AHatPoly1, smul_add, ← mul_smul]; norm_num; ring
    · apply eq_of_qMul_eq (n := 5760) (by decide)
      simp only [AHatPoly1, AHatPoly2, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul]
      norm_num; simp only [Algebra.smul_def, map_ofNat]; ring
    · apply eq_of_qMul_eq (n := 967680) (by decide)
      simp only [AHatPoly1, AHatPoly2, AHatPoly3, smul_add, smul_mul_assoc, mul_smul_comm,
        ← mul_smul]
      norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- **Splitting-Principle Derivation of `Td₁, Td₂, Td₃, Td₄`:**
For arbitrary finite Chern roots `xs : List R`, the coefficients of `∏_i Q_Td(x_i T)` through
degree `4` equal `(1, Td₁(c₁), Td₂(c₁, c₂), Td₃(c₁, c₂), Td₄(c₁, c₂, c₃, c₄))`. -/
theorem mulSeq_Q_Td_coeffs (xs : List R) :
    coeff 0 (mulSeq Q_Td xs) = 1 ∧ coeff 1 (mulSeq Q_Td xs) = TdPoly1 (chernClass 1 xs) ∧
    coeff 2 (mulSeq Q_Td xs) = TdPoly2 (chernClass 1 xs) (chernClass 2 xs) ∧
    coeff 3 (mulSeq Q_Td xs) = TdPoly3 (chernClass 1 xs) (chernClass 2 xs) ∧
    coeff 4 (mulSeq Q_Td xs) =
      TdPoly4 (chernClass 1 xs) (chernClass 2 xs) (chernClass 3 xs) (chernClass 4 xs) := by
  induction xs with
  | nil => simp [TdPoly1, TdPoly2, TdPoly3, TdPoly4, chernClass, totalChern, coeff_one]
  | cons a tl ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4⟩; rcases Q_Td_coeffs with ⟨q0, q1, q2, q3, q4, _, _⟩
    have hm := coeff_mul_le6 (scaleSeries Q_Td a) (mulSeq Q_Td tl)
    have hc1 : chernClass 1 (a :: tl) = a + chernClass 1 tl := by
      rw [chernClass_cons_succ 0, chernClass_zero, mul_one]
    have hc2 := chernClass_cons_succ 1 a tl; have hc3 := chernClass_cons_succ 2 a tl
    have hc4 := chernClass_cons_succ 3 a tl
    simp only [mulSeq_cons, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
      coeff_scaleSeries, q0, q1, q2, q3, q4, h0, h1, h2, h3, h4, hc1, hc2, hc3, hc4,
      one_smul, zero_smul, zero_mul, add_zero, pow_zero, pow_one, one_mul, mul_one]
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩
    · apply eq_of_qMul_eq (n := 2) (by decide)
      simp only [TdPoly1, smul_add, ← mul_smul]; norm_num; ring
    · apply eq_of_qMul_eq (n := 12) (by decide)
      simp only [TdPoly1, TdPoly2, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul]
      norm_num; simp only [Algebra.smul_def, map_ofNat]; ring
    · apply eq_of_qMul_eq (n := 24) (by decide)
      simp only [TdPoly1, TdPoly2, TdPoly3, smul_mul_assoc, mul_smul_comm]
      simp only [smul_add, ← mul_smul]; norm_num; ring
    · apply eq_of_qMul_eq (n := 720) (by decide)
      simp only [TdPoly2, TdPoly3, TdPoly4, smul_mul_assoc, mul_smul_comm]
      simp only [smul_add, ← mul_smul]; norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-! ### 5. Newton-Identity Curvature Trace Bridge & 4D `Spinᶜ` Index Polynomial -/

/-- Even power sum `s_k(xs) = ∑_{x ∈ xs} x^{2k}` of the Pontryagin roots. -/
def evenPowerSum (k : ℕ) (xs : List R) : R := (xs.map (· ^ (2 * k))).sum

/-- Skew-symmetric curvature trace invariant `tr(R^{2k}) = (-1)^k * 2 * ∑ x_j^{2k}`
corresponding to `2 × 2` skew-diagonal blocks `diag(±i x_j)`. -/
def curvTrace (k : ℕ) (xs : List R) : R := (-1 : R) ^ k * 2 * evenPowerSum k xs

omit [Algebra ℚ R] in
@[simp] theorem evenPowerSum_nil (k : ℕ) : evenPowerSum k ([] : List R) = 0 := rfl
omit [Algebra ℚ R] in
@[simp] theorem evenPowerSum_cons (k : ℕ) (a : R) (tl : List R) :
    evenPowerSum k (a :: tl) = a ^ (2 * k) + evenPowerSum k tl := rfl

/-- Exact Newton identities linking elementary Pontryagin classes `(p₁, p₂, p₃)` to the
skew-symmetric curvature traces `(tr R², tr R⁴, tr R⁶)`. -/
theorem pontryaginClass_eq_curvTrace (xs : List R) :
    pontryaginClass 1 xs = (-1 / 2 : ℚ) • curvTrace 1 xs ∧
    pontryaginClass 2 xs =
      (1 / 8 : ℚ) • (curvTrace 1 xs) ^ 2 - (1 / 4 : ℚ) • curvTrace 2 xs ∧
    pontryaginClass 3 xs =
      (-1 / 48 : ℚ) • (curvTrace 1 xs) ^ 3 +
      (1 / 8 : ℚ) • (curvTrace 1 xs * curvTrace 2 xs) -
      (1 / 6 : ℚ) • curvTrace 3 xs := by
  induction xs with
  | nil => simp [pontryaginClass, totalPontryagin, totalChern, curvTrace, coeff_one]
  | cons a tl ih =>
    rcases ih with ⟨h1, h2, h3⟩
    have hp1 : pontryaginClass 1 (a :: tl) = a ^ 2 + pontryaginClass 1 tl := by
      rw [pontryaginClass_cons_succ 0, pontryaginClass_zero, mul_one]
    have hp2 := pontryaginClass_cons_succ 1 a tl; have hp3 := pontryaginClass_cons_succ 2 a tl
    have ht1 : curvTrace 1 (a :: tl) = -2 * a ^ 2 + curvTrace 1 tl := by simp [curvTrace]; ring
    have ht2 : curvTrace 2 (a :: tl) = 2 * a ^ 4 + curvTrace 2 tl := by simp [curvTrace]; ring
    have ht3 : curvTrace 3 (a :: tl) = -2 * a ^ 6 + curvTrace 3 tl := by simp [curvTrace]; ring
    refine ⟨?_, ?_, ?_⟩
    · apply eq_of_qMul_eq (n := 2) (by decide)
      rw [hp1, h1, ht1]; simp only [smul_add, ← mul_smul]; norm_num
      simp only [Algebra.smul_def, map_ofNat]
    · apply eq_of_qMul_eq (n := 8) (by decide)
      rw [hp2, h1, h2, ht1, ht2]
      simp only [smul_add, smul_sub, mul_smul_comm, ← mul_smul]; norm_num
      simp only [Algebra.smul_def, map_ofNat]; ring
    · apply eq_of_qMul_eq (n := 48) (by decide)
      rw [hp3, h2, h3, ht1, ht2, ht3]
      simp only [mul_sub, mul_add, smul_add, smul_sub, mul_smul_comm, ← mul_smul]; norm_num
      simp only [Algebra.smul_def, map_ofNat]; ring

/-- Exact first Pontryagin class of a complex vector bundle: `p₁(xs) = c₁(xs)² - 2 c₂(xs)`. -/
theorem pontryaginClass_one_eq_chern (xs : List R) :
    pontryaginClass 1 xs = (chernClass 1 xs) ^ 2 - 2 * chernClass 2 xs := by
  induction xs with
  | nil => simp [pontryaginClass, totalPontryagin, chernClass, totalChern, coeff_one]
  | cons a tl ih =>
    have hp1 : pontryaginClass 1 (a :: tl) = a ^ 2 + pontryaginClass 1 tl := by
      rw [pontryaginClass_cons_succ 0, pontryaginClass_zero, mul_one]
    have hc1 : chernClass 1 (a :: tl) = a + chernClass 1 tl := by
      rw [chernClass_cons_succ 0, chernClass_zero, mul_one]
    rw [hp1, ih, hc1, chernClass_cons_succ 1]; ring

/-- The `Spinᶜ` Dirac index generating series `exp(c T / 2) * Â(xs)(T)`. -/
def spinCSeries (c : R) (xs : List R) : PowerSeries R :=
  scaleSeries (expSeries (1 / 2)) c * mulSeq Q_Ahat xs

/-- **Exact 4D `Spinᶜ` Index Polynomial:**
`[e^{c/2} Â(p)]₄ = (1/8) c² - (1/24) p₁ = (c² - L₁(p₁)) / 8`, specializing for a complex
bundle (`c = c₁`) to `Td₂(c₁, c₂) = (c₁² + c₂) / 12`. -/
theorem spinC_index_poly_4d (c : R) (xs : List R) :
    coeff 2 (spinCSeries c xs) = (1 / 8 : ℚ) • c ^ 2 - (1 / 24 : ℚ) • pontryaginClass 1 xs ∧
    coeff 2 (spinCSeries c xs) = (1 / 8 : ℚ) • (c ^ 2 - LPoly1 (pontryaginClass 1 xs)) ∧
    coeff 2 (spinCSeries (chernClass 1 xs) xs) = TdPoly2 (chernClass 1 xs) (chernClass 2 xs) := by
  have hm := coeff_mul_le6 (scaleSeries (expSeries (1 / 2)) c) (mulSeq Q_Ahat xs)
  have hA := mulSeq_Q_Ahat_coeffs xs
  have hval : coeff 2 (spinCSeries c xs) =
      (1 / 8 : ℚ) • c ^ 2 - (1 / 24 : ℚ) • pontryaginClass 1 xs := by
    rw [spinCSeries, hm.2.2.1, hA.1, hA.2.1, hA.2.2.1]
    simp only [coeff_scaleSeries, coeff_expSeries, AHatPoly1, Nat.factorial]
    apply eq_of_qMul_eq (n := 24) (by decide)
    simp only [mul_one, mul_zero, add_zero, pow_zero, smul_mul_assoc, mul_smul_comm]
    simp only [smul_add, smul_sub, ← mul_smul]
    norm_num; simp only [Algebra.smul_def, map_ofNat]; ring
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    apply eq_of_qMul_eq (n := 24) (by decide)
    simp only [LPoly1, smul_sub, ← mul_smul]; norm_num
  · rw [spinCSeries, ← mulSeq_Q_Td_eq_expHalf_mul_Q_Ahat, (mulSeq_Q_Td_coeffs xs).2.2.1]

end SplittingPrinciple

end

end EverythingIsALie.Topology.Hirzebruch
