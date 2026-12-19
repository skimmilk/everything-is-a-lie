/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DAtiyahBottSymplectic

/-!
# Witten Non-Abelian Localization on Smooth Odd-Degree Moduli Spaces `ℳ_g^{odd}` (`SO(3)`, `w₂ = 1`)

Builds on `YangMills2DAtiyahBottSymplectic` to prove Witten's (1991/1992) exact non-Abelian
localization theorem on the smooth odd-degree moduli spaces `ℳ_g^{odd}` (`SO(3)` with `w₂ = 1`)
for every genus `g ≥ 2`:

1. **Exact derivative recurrence (`g ≥ 2`, `A > 0`):**
   `d/dA (e^{-A/4} Z_g^{odd}(A)) = -(1/4) e^{-A/4} Z_{g-1}^{odd}(A)`.
2. **Exact `g = 1` shifted-instanton Poisson identity (`A > 0`):**
   `e^{-A/4} Z_1^{odd}(A) = 1/2 - (1/2) √(4π / A) ∑_{k ∈ ℤ} exp(-4π² (k + 1/2)² / A)`.
3. **Uniform exponential localization remainder bound (`g ≥ 2`, `A ∈ (0, 1]`):**
   `|e^{-A/4} Z_g^{odd}(A) - P_g(A)| ≤ wittenLocalizationConst * exp(-π² / A)`,
   where `P_g(A)` is the exact degree-`(g - 1)` Witten intersection polynomial.
4. **Exact all-order zero-area asymptotic expansion (`g ≥ 2`, all `M : ℕ`):**
   `(e^{-A/4} Z_g^{odd}(A) - P_g(A)) / A^M → 0` as `A → 0⁺`, with explicit genus-2 and genus-3
   intersection-number benchmarks (`π²/12 - A/8` and `7π⁴/720 - (π²/48) A + A²/64`).
5. **Master summary (`yang_mills_2d_witten_localization_master`)** packaging the Atiyah–Bott
   symplectic form, exact `ℂℙⁿ` / `ℂℙ³` Fubini–Study volume, exact `T²` / `S²` instanton
   expansions, and exact `ℳ_g^{odd}` non-Abelian localization for all `g ≥ 2`.
-/

namespace EverythingIsALie.Bridge.YangMills2DWittenLocalization

open scoped Matrix Real ENNReal BigOperators
open Filter Topology MeasureTheory
open EverythingIsALie.Bridge.YangMills2DSU2
open EverythingIsALie.Bridge.YangMills2DSUN
open EverythingIsALie.Bridge.YangMills2DWittenSymplecticVolume
open EverythingIsALie.Lie.VanDerBlij

noncomputable section

/-! ### 1. Twisted `SO(3)` Partition Function, Intersection Polynomial, and Derivative Recurrence -/

/-- Real-valued twisted `SO(3)` (`w₂ = 1`) 2D Yang–Mills partition function on `Σ_g`:
`Z_g^{odd}(A) = ∑_{n=0}^∞ (-1)^n (n + 1)^{2 - 2g} exp(-A C₂(n/2))`. -/
def so3TwistedZ (g : ℕ) (A : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n)

/-- Identification of `so3TwistedZ g A` with `(psuNMigdalWittenZ 2 g A 1).re`. -/
theorem so3TwistedZ_eq_psuN (g : ℕ) (A : ℝ) :
    so3TwistedZ g A = (psuNMigdalWittenZ 2 g A 1).re := by
  rw [psuNMigdalWittenZ_two_one g A]
  have hcast :
      (∑' n : ℕ, (-1 : ℂ) ^ n *
        ((((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n) : ℝ) : ℂ)) =
      ((so3TwistedZ g A : ℝ) : ℂ) := by
    rw [so3TwistedZ, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Exact Witten localization intersection polynomial of degree `g - 1` in `A` for `ℳ_g^{odd}`
(`g ≥ 2`): `P_g(A) = ∑_{j=0}^{g-2} ((-A/4)^j / j!) η(2(g - j) - 2) + ((-A/4)^{g-1} / (g-1)!) (1/2)`. -/
def wittenLocalizationPoly (g : ℕ) (A : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (g - 1),
      ((-A / 4) ^ j / (j.factorial : ℝ)) * wittenSO3TwistedModuliZeta (g - j)) +
    ((-A / 4) ^ (g - 1) / ((g - 1).factorial : ℝ)) * (1 / 2 : ℝ)

theorem wittenLocalizationPoly_zero {g : ℕ} (hg : 2 ≤ g) :
    wittenLocalizationPoly g 0 = wittenSO3TwistedModuliZeta g := by
  unfold wittenLocalizationPoly
  have hlast : (-(0 : ℝ) / 4) ^ (g - 1) = 0 := by rw [neg_zero, zero_div, zero_pow (by omega)]
  rw [hlast, zero_div, zero_mul, add_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [neg_zero, zero_div, zero_pow hj0, zero_div, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

theorem hasDerivAt_wittenLocalizationPoly_two (A : ℝ) :
    HasDerivAt (wittenLocalizationPoly 2) (-(1 / 4 : ℝ) * (1 / 2 : ℝ)) A := by
  have heq : wittenLocalizationPoly 2 = fun t => wittenSO3TwistedModuliZeta 2 + (-t / 4) * (1 / 2) := by
    funext t; unfold wittenLocalizationPoly; simp
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => (-t / 4) * (1 / 2)) (-(1 / 4 : ℝ) * (1 / 2 : ℝ)) A :=
    (((hasDerivAt_id A).neg.div_const 4).mul_const (1 / 2 : ℝ)).congr_deriv (by ring)
  exact hd.const_add (wittenSO3TwistedModuliZeta 2)

theorem hasDerivAt_wittenLocalizationPoly {g : ℕ} (hg : 3 ≤ g) (A : ℝ) :
    HasDerivAt (wittenLocalizationPoly g) (-(1 / 4 : ℝ) * wittenLocalizationPoly (g - 1) A) A := by
  have hterm : ∀ k : ℕ, HasDerivAt (fun t : ℝ => (-t / 4) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-(1 / 4 : ℝ) * ((-A / 4) ^ k / (k.factorial : ℝ))) A := fun k => by
    have hlin : HasDerivAt (fun t : ℝ => -t / 4) (-(1 / 4 : ℝ)) A :=
      ((hasDerivAt_id A).neg.div_const 4).congr_deriv (by ring)
    refine ((hlin.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk, hfac]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ j ∈ Finset.range (g - 1),
        ((-t / 4) ^ j / (j.factorial : ℝ)) * wittenSO3TwistedModuliZeta (g - j))
      (∑ k ∈ Finset.range (g - 2),
        (-(1 / 4 : ℝ) * ((-A / 4) ^ k / (k.factorial : ℝ))) *
          wittenSO3TwistedModuliZeta (g - (k + 1))) A := by
    have hsplit : (fun t : ℝ => ∑ j ∈ Finset.range (g - 1),
        ((-t / 4) ^ j / (j.factorial : ℝ)) * wittenSO3TwistedModuliZeta (g - j)) =
      fun t : ℝ => wittenSO3TwistedModuliZeta g +
        ∑ k ∈ Finset.range (g - 2),
          ((-t / 4) ^ (k + 1) / ((k + 1).factorial : ℝ)) * wittenSO3TwistedModuliZeta (g - (k + 1)) := by
      funext t
      rw [show g - 1 = (g - 2) + 1 by omega, Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit]
    have hfs := HasDerivAt.fun_sum (u := Finset.range (g - 2)) fun k _ =>
      (hterm k).mul_const (wittenSO3TwistedModuliZeta (g - (k + 1)))
    exact hfs.const_add (wittenSO3TwistedModuliZeta g)
  have hlast : HasDerivAt
      (fun t : ℝ => ((-t / 4) ^ (g - 1) / ((g - 1).factorial : ℝ)) * (1 / 2 : ℝ))
      ((-(1 / 4 : ℝ) * ((-A / 4) ^ (g - 2) / ((g - 2).factorial : ℝ))) * (1 / 2 : ℝ)) A := by
    rw [show g - 1 = (g - 2) + 1 by omega]
    exact (hterm (g - 2)).mul_const (1 / 2 : ℝ)
  refine (hsum.fun_add hlast).congr_deriv ?_
  unfold wittenLocalizationPoly
  rw [show g - 1 - 1 = g - 2 by omega, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [show g - 1 - k = g - (k + 1) by omega]; ring
  · ring

private lemma exp_mul_so3TwistedZ_eq (g : ℕ) (A : ℝ) :
    Real.exp (-A / 4) * so3TwistedZ g A =
      ∑' n : ℕ, (-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) *
        Real.exp (-A * ((n : ℝ) + 1) ^ 2 / 4) := by
  unfold so3TwistedZ
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hexp : Real.exp (-A / 4) * Real.exp (-A * su2Casimir n) =
      Real.exp (-A * ((n : ℝ) + 1) ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; unfold su2Casimir; ring
  calc Real.exp (-A / 4) *
        ((-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n))
      = (-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) *
          (Real.exp (-A / 4) * Real.exp (-A * su2Casimir n)) := by ring
    _ = _ := by rw [hexp]

private lemma summable_exp_neg_A_nat_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by
  refine ((summable_exp_neg_mul_int_sq hc).comp_injective
    (fun a b h => by dsimp only at h; omega : Function.Injective fun n : ℕ => ((n + 1 : ℕ) : ℤ))).congr fun n => ?_
  simp [Nat.cast_add, Nat.cast_one]

/-- **Exact Derivative Recurrence for the Twisted `SO(3)` Partition Function (`g ≥ 2`, `A > 0`):**
`d/dA (e^{-A/4} Z_g^{odd}(A)) = -(1/4) e^{-A/4} Z_{g-1}^{odd}(A)`. -/
theorem hasDerivAt_exp_mul_so3TwistedZ {g : ℕ} (hg : 2 ≤ g) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun t : ℝ => Real.exp (-t / 4) * so3TwistedZ g t)
      (-(1 / 4 : ℝ) * (Real.exp (-A / 4) * so3TwistedZ (g - 1) A)) A := by
  simp_rw [exp_mul_so3TwistedZ_eq]
  let I : Set ℝ := Set.Ioo (A / 2) (2 * A)
  have hA_mem : A ∈ I := ⟨by linarith, by linarith⟩
  have hu : Summable (fun n : ℕ => (1 / 4 : ℝ) * Real.exp (-(A / 8) * ((n : ℝ) + 1) ^ 2)) :=
    (summable_exp_neg_A_nat_sq (by positivity : 0 < A / 8)).mul_left (1 / 4)
  have hsum0 : Summable (fun n : ℕ => (-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) *
      Real.exp (-A * ((n : ℝ) + 1) ^ 2 / 4)) := by
    refine Summable.of_norm_bounded (summable_exp_neg_A_nat_sq (by positivity : 0 < A / 4)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (zpow_pos (by positivity) _), abs_of_pos (Real.exp_pos _)]
    have hle1 : ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
    rw [show Real.exp (-A * ((n : ℝ) + 1) ^ 2 / 4) =
        Real.exp (-(A / 4) * ((n : ℝ) + 1) ^ 2) by congr 1; ring]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hle1
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (t : ℝ) => (-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) *
      Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4))
    (g' := fun (n : ℕ) (t : ℝ) => -(1 / 4 : ℝ) *
      ((-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * ((g - 1 : ℕ) : ℤ)) *
        Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4)))
    hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n t _ => by
      have hlin : HasDerivAt (fun s : ℝ => -s * ((n : ℝ) + 1) ^ 2 / 4)
          (-(((n : ℝ) + 1) ^ 2 / 4)) t :=
        (((hasDerivAt_id t).neg.mul_const (((n : ℝ) + 1) ^ 2)).div_const 4).congr_deriv (by ring)
      refine (hlin.exp.const_mul ((-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)))).congr_deriv ?_
      have hzpow : ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * ((n : ℝ) + 1) ^ 2 =
          ((n : ℝ) + 1) ^ (2 - 2 * ((g - 1 : ℕ) : ℤ)) := by
        rw [← zpow_natCast ((n : ℝ) + 1) 2, ← zpow_add₀ (by positivity)]
        congr 1; omega
      calc (-1 : ℝ) ^ n * ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) *
              (Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4) * -(((n : ℝ) + 1) ^ 2 / 4))
          = -(1 / 4 : ℝ) * ((-1 : ℝ) ^ n *
              (((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * ((n : ℝ) + 1) ^ 2) *
              Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4)) := by ring
        _ = _ := by rw [hzpow])
    (fun n t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (zpow_pos (by positivity) _), abs_of_pos (Real.exp_pos _)]
      have hle1 : ((n : ℝ) + 1) ^ (2 - 2 * ((g - 1 : ℕ) : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
      have hexp : Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4) ≤
          Real.exp (-(A / 8) * ((n : ℝ) + 1) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1, sq_nonneg ((n : ℝ) + 1)])
      calc (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ (2 - 2 * ((g - 1 : ℕ) : ℤ)) *
              Real.exp (-t * ((n : ℝ) + 1) ^ 2 / 4))
          ≤ (1 / 4 : ℝ) * (1 * Real.exp (-(A / 8) * ((n : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hle1 hexp (Real.exp_pos _).le zero_le_one) (by norm_num)
        _ = (1 / 4 : ℝ) * Real.exp (-(A / 8) * ((n : ℝ) + 1) ^ 2) := by ring)
    hA_mem hsum0 hA_mem
  exact hd.congr_deriv (tsum_mul_left)

/-! ### 2. Exact `g = 1` Shifted-Instanton Identity and Uniform Exponential Bound for `g ≥ 2` -/

/-- Exact `g = 1` alternating-theta Poisson identity for `so3TwistedZ 1 A` (`A > 0`):
`e^{-A/4} Z_1^{odd}(A) = 1/2 - (1/2) √(4π / A) ∑_{k ∈ ℤ} exp(-4π² (k + 1/2)² / A)`. -/
theorem witten_localization_so3_twisted_genus_one {A : ℝ} (hA : 0 < A) :
    Real.exp (-A / 4) * so3TwistedZ 1 A =
      (1 / 2 : ℝ) -
        (1 / 2 : ℝ) * Real.sqrt (4 * Real.pi / A) *
          ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A) := by
  have ha_pos : 0 < A / (4 * Real.pi) := by positivity
  have ha : 0 < ((A / (4 * Real.pi) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact ha_pos
  have hq := Complex.tsum_exp_neg_quadratic ha (Complex.I / 2)
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hpow : 1 / ((A / (4 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * Real.pi / A) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ha_pos.le, ← Real.sqrt_eq_rpow,
      ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [Real.sqrt_div hA.le, Real.sqrt_div (by positivity), one_div_div]
  have hLHS : (∑' m : ℤ, Complex.exp (-Real.pi * ((A / (4 * Real.pi) : ℝ) : ℂ) * (m : ℂ) ^ 2 +
      2 * Real.pi * (Complex.I / 2) * (m : ℂ))) =
      ((∑' m : ℤ, (-1 : ℝ) ^ m * Real.exp (-A * (m : ℝ) ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    rw [Complex.exp_add,
      show 2 * (Real.pi : ℂ) * (Complex.I / 2) * (m : ℂ) = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.ofReal_mul, Complex.ofReal_zpow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_exp, mul_comm]
    congr 2; push_cast; field_simp [hpiC]
  have hRHS : (∑' k : ℤ, Complex.exp (-Real.pi / ((A / (4 * Real.pi) : ℝ) : ℂ) *
      ((k : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)) =
      ((∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A) : ℝ) : ℂ) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp]; congr 1
    have hI : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
      rw [mul_div_assoc', Complex.I_mul_I]; ring
    rw [hI]
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    push_cast; field_simp [hpiC, hAC]; ring
  rw [hLHS, hRHS, hpow, ← Complex.ofReal_mul] at hq
  have hreal := Complex.ofReal_injective hq
  have hs_alt : Summable (fun m : ℤ => (-1 : ℝ) ^ m * Real.exp (-A * (m : ℝ) ^ 2 / 4)) := by
    refine Summable.of_norm_bounded (summable_exp_neg_A_int_sq hA) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _)]
  have hsplit := tsum_int_even_split hs_alt fun n => by
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq, zpow_neg, zpow_natCast]
    congr 1
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, inv_one]
    · rw [hk, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, inv_neg, inv_one]
  have hF1 : Real.exp (-A / 4) * so3TwistedZ 1 A =
      -(∑' n : ℕ, (-1 : ℝ) ^ ((n + 1 : ℕ) : ℤ) * Real.exp (-A * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 / 4)) := by
    rw [exp_mul_so3TwistedZ_eq, ← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [show (2 - 2 * ((1 : ℕ) : ℤ)) = 0 by norm_num, zpow_zero, mul_one, zpow_natCast,
      pow_succ (-1 : ℝ) n]
    push_cast; ring
  simp only [zpow_zero, one_mul, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div,
    Real.exp_zero] at hsplit
  linarith

/-- Explicit positive localization remainder constant for all genera `g ≥ 2` on `A ∈ (0, 1]`. -/
def wittenLocalizationConst : ℝ :=
  Real.sqrt (4 * Real.pi) / (4 * Real.pi ^ 2 * (1 - Real.exp (-4 * Real.pi ^ 2)))

theorem wittenLocalizationConst_pos : 0 < wittenLocalizationConst := by
  unfold wittenLocalizationConst
  have h1 : Real.exp (-4 * Real.pi ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos])
  have h2 : 0 < 1 - Real.exp (-4 * Real.pi ^ 2) := sub_pos.mpr h1
  positivity

private lemma tendsto_exp_neg_pi_sq_div :
    Tendsto (fun t : ℝ => Real.exp (-Real.pi ^ 2 / t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdiv : Tendsto (fun t : ℝ => -Real.pi ^ 2 / t) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    simp_rw [neg_div]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_inv_nhdsGT_zero).const_mul_atTop (sq_pos_of_pos Real.pi_pos) |>.congr fun t => by
        rw [div_eq_mul_inv])
  exact Real.tendsto_exp_atBot.comp hdiv

private lemma abs_le_exp_neg_pi_sq_div_of_hasDerivAt {R : ℝ → ℝ} {C : ℝ}
    (hlim : Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hderiv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt R d t ∧
      |d| ≤ C * (Real.pi ^ 2 / t ^ 2) * Real.exp (-Real.pi ^ 2 / t)) :
    ∀ A ∈ Set.Ioc (0 : ℝ) 1, |R A| ≤ C * Real.exp (-Real.pi ^ 2 / A) := by
  have hB : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => C * Real.exp (-Real.pi ^ 2 / s))
        (C * (Real.pi ^ 2 / t ^ 2) * Real.exp (-Real.pi ^ 2 / t)) t := fun t ht => by
    have hdiv : HasDerivAt (fun s : ℝ => -Real.pi ^ 2 / s) (Real.pi ^ 2 / t ^ 2) t :=
      (((hasDerivAt_inv ht.1.ne').const_mul (-Real.pi ^ 2)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by dsimp only; rw [div_eq_mul_inv])
    exact (hdiv.exp.const_mul C).congr_deriv (by ring)
  have hmono_nonneg : ∀ (s : ℝ → ℝ),
      Tendsto s (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt s d t ∧ 0 ≤ d) →
      ∀ A ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ s A := by
    intro s hs_lim hs_d A hA
    have hcont : ContinuousOn s (Set.Ioc 0 1) := fun t ht =>
      let ⟨_, hd, _⟩ := hs_d t ht; hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ s (interior (Set.Ioc 0 1)) := fun t ht =>
      let ⟨_, hd, _⟩ := hs_d t (interior_subset ht); hd.differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn s (Set.Ioc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) hcont hdiff fun t ht => by
        obtain ⟨d, hd, hd0⟩ := hs_d t (interior_subset ht)
        rwa [hd.deriv]
    refine le_of_tendsto hs_lim ?_
    have hmem : Set.Ioo (0 : ℝ) A ∈ nhdsWithin 0 (Set.Ioi 0) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hA.1)
    filter_upwards [hmem] with t ht
    exact hmono ⟨ht.1, ht.2.le.trans hA.2⟩ hA ht.2.le
  intro A hA
  have h1 : 0 ≤ C * Real.exp (-Real.pi ^ 2 / A) - R A :=
    hmono_nonneg (fun t => C * Real.exp (-Real.pi ^ 2 / t) - R t)
      (by simpa using (tendsto_exp_neg_pi_sq_div.const_mul C).sub hlim)
      (fun t ht => let ⟨d, hd, hle⟩ := hderiv t ht
        ⟨_, (hB t ht).fun_sub hd, sub_nonneg.mpr ((le_abs_self d).trans hle)⟩) A hA
  have h2 : 0 ≤ C * Real.exp (-Real.pi ^ 2 / A) + R A :=
    hmono_nonneg (fun t => C * Real.exp (-Real.pi ^ 2 / t) + R t)
      (by simpa using (tendsto_exp_neg_pi_sq_div.const_mul C).add hlim)
      (fun t ht => let ⟨d, hd, hle⟩ := hderiv t ht
        ⟨_, (hB t ht).fun_add hd, by linarith [neg_le_abs d]⟩) A hA
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma genus_one_tail_bound {A : ℝ} (hA : A ∈ Set.Ioc (0 : ℝ) 1) :
    |-(1 / 4 : ℝ) * (Real.exp (-A / 4) * so3TwistedZ 1 A - 1 / 2)| ≤
      wittenLocalizationConst * (Real.pi ^ 2 / A ^ 2) * Real.exp (-Real.pi ^ 2 / A) := by
  have hA0 : 0 < A := hA.1
  have hA1 : A ≤ 1 := hA.2
  rw [witten_localization_so3_twisted_genus_one hA0]
  have hsum_shifted :
      (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A)) ≤
        (2 / (1 - Real.exp (-4 * Real.pi ^ 2))) * Real.exp (-Real.pi ^ 2 / A) := by
    let eHalf : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := fun o => match o with | Sum.inl n => (n : ℤ) | Sum.inr n => -((n + 1 : ℕ) : ℤ)
        invFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
        left_inv := fun o => by rcases o with n | n <;> rfl
        right_inv := fun k => by rcases k with n | n <;> rfl }
    have hs : Summable (fun k : ℤ => Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A)) := by
      refine (summable_shifted_exp_neg_sq (by positivity : 0 < 4 * Real.pi / A) (1 / 2)).congr fun k => ?_
      congr 1; ring
    have hs1 := eHalf.summable_iff.mpr hs
    have hsL := hs1.comp_injective Sum.inl_injective
    have hsR := hs1.comp_injective Sum.inr_injective
    have hsplit : (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A)) =
        2 * ∑' n : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 / A) := by
      rw [← eHalf.tsum_eq]
      change (∑' x : ℕ ⊕ ℕ, ((fun k : ℤ => Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A)) ∘ eHalf) x) = _
      rw [hsL.tsum_sum hsR]
      simp only [Function.comp_apply, eHalf, Equiv.coe_fn_mk]
      push_cast
      have hsym : ∀ n : ℕ, Real.exp (-4 * Real.pi ^ 2 * (-((n : ℝ) + 1) + 1 / 2) ^ 2 / A) =
          Real.exp (-4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 / A) := fun n => by congr 2; ring
      rw [tsum_congr hsym]; ring
    rw [hsplit]
    let q : ℝ := Real.exp (-4 * Real.pi ^ 2)
    have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos])
    have hgeom : Summable (fun n : ℕ => Real.exp (-Real.pi ^ 2 / A) * q ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left _
    have hterm : ∀ n : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 / A) ≤
        Real.exp (-Real.pi ^ 2 / A) * q ^ n := fun n => by
      dsimp only [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hdiv : (n : ℝ) ≤ ((n : ℝ) ^ 2 + (n : ℝ)) / A := by
        rw [le_div_iff₀ hA0]; nlinarith [sq_nonneg (n : ℝ)]
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 4 * Real.pi ^ 2)
      linarith [show -4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 / A =
          -Real.pi ^ 2 / A - 4 * Real.pi ^ 2 * (((n : ℝ) ^ 2 + (n : ℝ)) / A) by ring]
    have hsum_nat : Summable (fun n : ℕ => Real.exp (-4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 / A)) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm hgeom
    calc 2 * ∑' n : ℕ, Real.exp (-4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 / A)
        ≤ 2 * ∑' n : ℕ, Real.exp (-Real.pi ^ 2 / A) * q ^ n :=
          mul_le_mul_of_nonneg_left (hsum_nat.tsum_le_tsum hterm hgeom) zero_le_two
      _ = 2 * (Real.exp (-Real.pi ^ 2 / A) * (1 - q)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt]
      _ = (2 / (1 - q)) * Real.exp (-Real.pi ^ 2 / A) := by ring
  have hsqrt_le : Real.sqrt (4 * Real.pi / A) ≤ Real.sqrt (4 * Real.pi) / A ^ 2 := by
    rw [Real.sqrt_div (by positivity), div_le_div_iff₀ (Real.sqrt_pos.mpr hA0) (sq_pos_of_pos hA0)]
    have hA2_le_sqrt : A ^ 2 ≤ Real.sqrt A := by
      have hsq_le : Real.sqrt A ≤ 1 := Real.sqrt_le_one.mpr hA1
      have hA_le : A ≤ Real.sqrt A := by nlinarith [Real.sq_sqrt hA0.le, Real.sqrt_nonneg A]
      nlinarith [hA0, hA1]
    exact mul_le_mul_of_nonneg_left hA2_le_sqrt (Real.sqrt_nonneg _)
  have hsum_nn : 0 ≤ ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hsimp : -(1 / 4 : ℝ) * ((1 / 2 : ℝ) -
      (1 / 2 : ℝ) * Real.sqrt (4 * Real.pi / A) *
        (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A)) - 1 / 2) =
      (1 / 8 : ℝ) * Real.sqrt (4 * Real.pi / A) *
        (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A)) := by ring
  rw [hsimp, abs_of_nonneg (by positivity)]
  calc (1 / 8 : ℝ) * Real.sqrt (4 * Real.pi / A) *
        (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 / A))
      ≤ (1 / 8 : ℝ) * (Real.sqrt (4 * Real.pi) / A ^ 2) *
          ((2 / (1 - Real.exp (-4 * Real.pi ^ 2))) * Real.exp (-Real.pi ^ 2 / A)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hsum_shifted hsum_nn (by positivity)
    _ = wittenLocalizationConst * (Real.pi ^ 2 / A ^ 2) * Real.exp (-Real.pi ^ 2 / A) := by
        unfold wittenLocalizationConst
        have h1 : 1 - Real.exp (-4 * Real.pi ^ 2) ≠ 0 :=
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos]))).ne'
        field_simp [hA0.ne', Real.pi_ne_zero, h1]; ring

/-- **Exact Exponential Localization Remainder Bound on `ℳ_g^{odd}` (All Genera `g ≥ 2`):**
for every genus `g ≥ 2` and every `A ∈ (0, 1]`,
`|e^{-A/4} Z_g^{odd}(A) - P_g(A)| ≤ wittenLocalizationConst * exp(-π² / A)`. -/
theorem witten_localization_so3_twisted_exp_bound :
    ∀ {g : ℕ}, 2 ≤ g → ∀ A ∈ Set.Ioc (0 : ℝ) 1,
      |Real.exp (-A / 4) * so3TwistedZ g A - wittenLocalizationPoly g A| ≤
        wittenLocalizationConst * Real.exp (-Real.pi ^ 2 / A) := by
  have hexp_lim : Tendsto (fun t : ℝ => Real.exp (-t / 4))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous fun t : ℝ => Real.exp (-t / 4) := by fun_prop
    have h0 : Real.exp (-(0 : ℝ) / 4) = 1 := by simp
    rw [← h0]
    exact hcont.continuousWithinAt
  intro g hg
  induction g, hg using Nat.le_induction with
  | base =>
    refine abs_le_exp_neg_pi_sq_div_of_hasDerivAt ?_ fun t ht => ?_
    · have hZ_lim : Tendsto (fun t : ℝ => so3TwistedZ 2 t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenSO3TwistedModuliZeta 2)) := by
        rw [wittenSO3TwistedModuliZeta_eq (le_refl 2)]
        exact (tendsto_so3_twisted_zero_area (le_refl 2)).congr fun t => (so3TwistedZ_eq_psuN 2 t).symm
      have hP_lim : Tendsto (wittenLocalizationPoly 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenSO3TwistedModuliZeta 2)) := by
        rw [← wittenLocalizationPoly_zero (le_refl 2)]
        exact (show Continuous (wittenLocalizationPoly 2) by
          unfold wittenLocalizationPoly; fun_prop).continuousWithinAt
      simpa using (hexp_lim.mul hZ_lim).sub hP_lim
    · refine ⟨-(1 / 4 : ℝ) * (Real.exp (-t / 4) * so3TwistedZ 1 t - 1 / 2),
        ((hasDerivAt_exp_mul_so3TwistedZ (le_refl 2) ht.1).fun_sub
          (hasDerivAt_wittenLocalizationPoly_two t)).congr_deriv (by ring),
        genus_one_tail_bound ht⟩
  | succ k hk ih =>
    refine abs_le_exp_neg_pi_sq_div_of_hasDerivAt ?_ fun t ht => ?_
    · have hZ_lim : Tendsto (fun t : ℝ => so3TwistedZ (k + 1) t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenSO3TwistedModuliZeta (k + 1))) := by
        rw [wittenSO3TwistedModuliZeta_eq (by omega)]
        exact (tendsto_so3_twisted_zero_area (by omega)).congr fun t =>
          (so3TwistedZ_eq_psuN (k + 1) t).symm
      have hP_lim : Tendsto (wittenLocalizationPoly (k + 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenSO3TwistedModuliZeta (k + 1))) := by
        rw [← wittenLocalizationPoly_zero (by omega)]
        exact (show Continuous (wittenLocalizationPoly (k + 1)) by
          unfold wittenLocalizationPoly; fun_prop).continuousWithinAt
      simpa using (hexp_lim.mul hZ_lim).sub hP_lim
    · refine ⟨-(1 / 4 : ℝ) * (Real.exp (-t / 4) * so3TwistedZ k t - wittenLocalizationPoly k t),
        ((hasDerivAt_exp_mul_so3TwistedZ (by omega : 2 ≤ k + 1) ht.1).fun_sub
          (hasDerivAt_wittenLocalizationPoly (by omega : 3 ≤ k + 1) t)).congr_deriv (by
            rw [Nat.add_sub_cancel]; ring), ?_⟩
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hpi_ge : (1 / 4 : ℝ) ≤ Real.pi ^ 2 / t ^ 2 := by
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        rw [le_div_iff₀ (sq_pos_of_pos ht.1)]; nlinarith
      calc (1 / 4 : ℝ) * |Real.exp (-t / 4) * so3TwistedZ k t - wittenLocalizationPoly k t|
          ≤ (1 / 4 : ℝ) * (wittenLocalizationConst * Real.exp (-Real.pi ^ 2 / t)) :=
            mul_le_mul_of_nonneg_left (ih t ht) (by norm_num)
        _ ≤ (Real.pi ^ 2 / t ^ 2) * (wittenLocalizationConst * Real.exp (-Real.pi ^ 2 / t)) :=
            mul_le_mul_of_nonneg_right hpi_ge
              (mul_nonneg wittenLocalizationConst_pos.le (Real.exp_pos _).le)
        _ = wittenLocalizationConst * (Real.pi ^ 2 / t ^ 2) * Real.exp (-Real.pi ^ 2 / t) := by ring

/-! ### 3. All-Order Zero-Area Asymptotic Expansion and Genus-`2, 3` Benchmarks -/

/-- **Exact All-Order Zero-Area Asymptotic Expansion on `ℳ_g^{odd}` (All Genera `g ≥ 2`):**
for every `g ≥ 2` and every order `M : ℕ`,
`(e^{-A/4} Z_g^{odd}(A) - P_g(A)) / A^M → 0` as `A → 0⁺`. -/
theorem witten_localization_so3_twisted_asymptotic {g : ℕ} (hg : 2 ≤ g) (M : ℕ) :
    Tendsto (fun A : ℝ => (Real.exp (-A / 4) * so3TwistedZ g A - wittenLocalizationPoly g A) / A ^ M)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hpi_atTop : Tendsto (fun A : ℝ => Real.pi ^ 2 / A) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_inv_nhdsGT_zero).const_mul_atTop (sq_pos_of_pos Real.pi_pos) |>.congr fun A => by
      rw [div_eq_mul_inv]
  have hbound_lim : Tendsto
      (fun A : ℝ => (wittenLocalizationConst / Real.pi ^ (2 * M)) *
        ((Real.pi ^ 2 / A) ^ M * Real.exp (-(Real.pi ^ 2 / A))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp hpi_atTop).const_mul
        (wittenLocalizationConst / Real.pi ^ (2 * M))
  refine squeeze_zero_norm' ?_ hbound_lim
  have hmem : Set.Ioc (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one))
      fun _ hx => ⟨hx.1, hx.2.le⟩
  filter_upwards [hmem] with A hA
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hA.1 M)]
  calc |Real.exp (-A / 4) * so3TwistedZ g A - wittenLocalizationPoly g A| / A ^ M
      ≤ (wittenLocalizationConst * Real.exp (-Real.pi ^ 2 / A)) / A ^ M :=
        div_le_div_of_nonneg_right (witten_localization_so3_twisted_exp_bound hg A hA)
          (pow_nonneg hA.1.le M)
    _ = (wittenLocalizationConst / Real.pi ^ (2 * M)) *
          ((Real.pi ^ 2 / A) ^ M * Real.exp (-(Real.pi ^ 2 / A))) := by
        rw [div_pow, ← pow_mul, neg_div]
        have hpi_ne : Real.pi ^ (2 * M) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
        field_simp [hpi_ne, (pow_pos hA.1 M).ne']

/-- Explicit genus-2 intersection polynomial on `ℳ₂^{odd}`: `P₂(A) = π² / 12 - A / 8`. -/
theorem wittenLocalizationPoly_two (A : ℝ) :
    wittenLocalizationPoly 2 A = Real.pi ^ 2 / 12 - A / 8 := by
  unfold wittenLocalizationPoly
  simp [wittenSO3TwistedModuliZeta_two]; ring

/-- Explicit genus-3 intersection polynomial on `ℳ₃^{odd}`:
`P₃(A) = 7π⁴ / 720 - (π² / 48) A + A² / 64`. -/
theorem wittenLocalizationPoly_three (A : ℝ) :
    wittenLocalizationPoly 3 A = 7 * Real.pi ^ 4 / 720 - (Real.pi ^ 2 / 48) * A + A ^ 2 / 64 := by
  unfold wittenLocalizationPoly
  simp [Finset.sum_range_succ, wittenSO3TwistedModuliZeta_two, wittenSO3TwistedModuliZeta_three,
    Nat.factorial]
  ring

/-! ### 4. Master Summary Theorem -/

/-- Master summary of Witten's geometric symplectic structure and non-Abelian localization for
2D `SU(2)` and `SO(3)` Yang–Mills theory:
- skew-symmetry, non-degeneracy, and `O(3) ⊇ SO(3)` adjoint invariance of the Atiyah–Bott / Goldman
  symplectic form on `H¹(Σ_g; 𝔰𝔲(2))`;
- exact `2n`-dimensional `ℂℙⁿ` Fubini–Study symplectic volume `1 / n!` for all `n ≥ 1`, matching
  `Vol(ℳ₂(SU(2))) = 1 / 6` at `n = 3`;
- exact non-Abelian localization instanton expansions on `T²` (`g = 1`) and `S²` (`g = 0`);
- exact derivative recurrence, uniform exponential localization remainder bound
  `O(exp(-π² / A))`, all-order zero-area asymptotic expansion, and explicit genus-2 and genus-3
  intersection polynomials on `ℳ_g^{odd}` for every `g ≥ 2`. -/
theorem yang_mills_2d_witten_localization_master :
    (∀ g : ℕ,
      (∀ X Y, atiyahBottSU2Form g Y X = -atiyahBottSU2Form g X Y) ∧
      (∀ X, (∀ Y, atiyahBottSU2Form g X Y = 0) → X = 0) ∧
      (∀ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ X Y,
        atiyahBottSU2Form g (fun i => (R *ᵥ (X i).1, R *ᵥ (X i).2))
          (fun i => (R *ᵥ (Y i).1, R *ᵥ (Y i).2)) = atiyahBottSU2Form g X Y)) ∧
    ((∀ n : ℕ, 1 ≤ n → cpNFubiniStudyVolume n = 1 / (n.factorial : ℝ)) ∧
      cp3FubiniStudyVolume = 1 / 6 ∧
      cp3FubiniStudyVolume = wittenSymplecticVolume 2) ∧
    (∀ A : ℝ, 0 < A →
      heatKernelPartition 1 A =
        (1 / 2 : ℝ) * Real.exp (A / 4) *
          (Real.sqrt (4 * Real.pi / A) *
            (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) - 1) ∧
      heatKernelPartition 0 A =
        Real.exp (A / 4) * Real.sqrt (4 * Real.pi / A ^ 3) *
          ∑' k : ℤ, (1 - 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) ∧
    (∀ g : ℕ, 2 ≤ g →
      (∀ A : ℝ, 0 < A →
        HasDerivAt (fun t : ℝ => Real.exp (-t / 4) * so3TwistedZ g t)
          (-(1 / 4 : ℝ) * (Real.exp (-A / 4) * so3TwistedZ (g - 1) A)) A) ∧
      (∀ A ∈ Set.Ioc (0 : ℝ) 1,
        |Real.exp (-A / 4) * so3TwistedZ g A - wittenLocalizationPoly g A| ≤
          wittenLocalizationConst * Real.exp (-Real.pi ^ 2 / A)) ∧
      (∀ M : ℕ, Tendsto
        (fun A : ℝ => (Real.exp (-A / 4) * so3TwistedZ g A - wittenLocalizationPoly g A) / A ^ M)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧
    (∀ A : ℝ,
      wittenLocalizationPoly 2 A = Real.pi ^ 2 / 12 - A / 8 ∧
      wittenLocalizationPoly 3 A = 7 * Real.pi ^ 4 / 720 - (Real.pi ^ 2 / 48) * A + A ^ 2 / 64) :=
  ⟨fun g => ⟨atiyahBottSU2Form_skew g, atiyahBottSU2Form_nondegenerate g,
      fun R hR X Y => atiyahBottSU2Form_adjoint_inv g R hR X Y⟩,
    ⟨fun _ hn => integral_cpN_fubiniStudy_volume hn,
      cp3FubiniStudyVolume_eq_wittenSymplecticVolume_two.1,
      cp3FubiniStudyVolume_eq_wittenSymplecticVolume_two.2⟩,
    fun _ hA => ⟨witten_localization_T2 hA, witten_localization_S2 hA⟩,
    fun _ hg => ⟨fun _ hA => hasDerivAt_exp_mul_so3TwistedZ hg hA,
      witten_localization_so3_twisted_exp_bound hg,
      fun M => witten_localization_so3_twisted_asymptotic hg M⟩,
    fun A => ⟨wittenLocalizationPoly_two A, wittenLocalizationPoly_three A⟩⟩

end

end EverythingIsALie.Bridge.YangMills2DWittenLocalization
