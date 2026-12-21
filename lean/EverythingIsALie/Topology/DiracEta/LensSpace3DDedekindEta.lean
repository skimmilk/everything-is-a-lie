/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.LensSpace3DGeneralTwistEta

/-!
# General 3D Lens Spaces `L(m; q)`: Root-of-Unity Rational `η`-Invariants, Dedekind Reciprocity, and Topological Separation

1. Exact finite rational closed form for the Donnelly / Atiyah–Patodi–Singer Dirac `η`-invariant
   `η(L(m; w₁, w₂), s)` via discrete Fourier inversion on `m`-th roots of unity.
2. Exact Donnelly–Dedekind bridge linking `η(L(m; 1, q), 1 ± q)` to the trigonometric cotangent
   Dedekind sum `s(q, m)`, exact equality with the rational sawtooth Dedekind sum, elementary
   closed forms (`∑ cot²`, `s(1, m)`, oddness, periodicity), and **Dedekind reciprocity** for all
   coprime `p, q ≥ 1`.
3. Concrete Dedekind sum evaluations (`m = 3, 4, 5, 7, 8`) and classical 3D topology separation
   benchmarks: `L(5; 1)` (`η = -4/5`) vs. `L(5; 2)` (`η = 0`) and the homotopy-equivalent
   Brody–Reidemeister pair `L(7; 1)` (`η = -8/7`) vs. `L(7; 2)` (`η = +4/7`), strictly separated
   even modulo `ℤ` and under orientation reversal.
-/

noncomputable section
namespace EverythingIsALie.Topology.LensSpace3DGeneralTwist
open Complex Real Filter _root_.Topology BigOperators
open EverythingIsALie.Topology.LensSpace3DDiracEta

/-! ## Part 1: Root-of-Unity Fourier Rational Evaluation of `lensDonnellyEta` -/

private lemma two_mul_sum_range (n : ℕ) : 2 * ∑ j ∈ Finset.range n, j = n * (n - 1) := by
  induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; cases k with | zero => simp | succ k => simp; ring

private lemma six_mul_sum_range_sq (n : ℕ) : 6 * ∑ j ∈ Finset.range n, j ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with | zero => simp | succ k =>
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring

private lemma geom_weighted_sum (n : ℕ) (z : ℂ) :
    (z - 1) * ∑ j ∈ Finset.range n, (j : ℂ) * z ^ j = (n : ℂ) * z ^ n - z * ∑ j ∈ Finset.range n, z ^ j := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring

private lemma root_of_unity_orthog (m : ℕ) (hm : 1 ≤ m) (a : ℤ) :
    ∑ r ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I / m) ^ ((r : ℤ) * a) =
      if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζm : ζ ^ m = 1 := by
    rw [← Complex.exp_nat_mul, show (m : ℂ) * (2 * Real.pi * Complex.I / m) = 2 * Real.pi * Complex.I by
      field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)], Complex.exp_two_pi_mul_I]
  set w : ℂ := ζ ^ a
  have hwm : w ^ m = 1 := by
    rw [show w ^ m = (ζ ^ m) ^ a by rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm], hζm, one_zpow]
  simp_rw [show ∀ r : ℕ, ζ ^ ((r : ℤ) * a) = w ^ r from fun r => by rw [mul_comm, zpow_mul, zpow_natCast]]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩; simp [show w = 1 by simp [w, zpow_mul, zpow_natCast, hζm]]
  · have hwne : w ≠ 1 := fun hw1 => by
      rcases Complex.exp_eq_one_iff.mp (by simpa [w, ζ, Complex.exp_int_mul] using hw1 :
        Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I / m)) = 1) with ⟨k, hk⟩
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have ha : (a : ℂ) = (m : ℂ) * (k : ℂ) := by
        have h2 := mul_right_cancel₀ hne (by linear_combination hk : ((a : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I))
        exact ((div_eq_iff (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))).mp h2).trans (by ring)
      exact hdvd ⟨k, by exact_mod_cast ha⟩
    have hmul : (w - 1) * ∑ r ∈ Finset.range m, w ^ r = 0 := by rw [mul_comm, geom_sum_mul, hwm, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hwne)

private lemma inv_sub_one_fourier (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hzm : z ^ m = 1) (hz1 : z ≠ 1) :
    ((m : ℂ))⁻¹ * ∑ j ∈ Finset.range m, ((j : ℂ) - ((m : ℂ) - 1) / 2) * z ^ j = (z - 1)⁻¹ := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum0 : ∑ j ∈ Finset.range m, z ^ j = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul, hzm, sub_self])).resolve_right (sub_ne_zero.mpr hz1)
  have hlin : ∑ j ∈ Finset.range m, ((j : ℂ) - ((m : ℂ) - 1) / 2) * z ^ j = ∑ j ∈ Finset.range m, (j : ℂ) * z ^ j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, mul_zero, sub_zero]
  rw [hlin]; apply mul_left_cancel₀ (mul_ne_zero hmC (sub_ne_zero.mpr hz1))
  have hgw := geom_weighted_sum m z; rw [hzm, hsum0, mul_one, mul_zero, sub_zero] at hgw
  calc ((m : ℂ) * (z - 1)) * (((m : ℂ))⁻¹ * ∑ j ∈ Finset.range m, (j : ℂ) * z ^ j)
      = (z - 1) * ∑ j ∈ Finset.range m, (j : ℂ) * z ^ j := by rw [mul_comm (m : ℂ), mul_assoc, ← mul_assoc (m : ℂ), mul_inv_cancel₀ hmC, one_mul]
    _ = (m : ℂ) := hgw
    _ = ((m : ℂ) * (z - 1)) * (z - 1)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1), mul_one]

/-- Exact finite rational closed form for `lensDonnellyEta m w₁ w₂ s` (`w₁ + w₂ + s = 2 c`). -/
theorem lensDonnellyEta_eq_rational_sum (m : ℕ) (hm : 2 ≤ m) (w₁ w₂ s c : ℤ)
    (h1 : Int.gcd w₁ m = 1) (h2 : Int.gcd w₂ m = 1) (hc : w₁ + w₂ + s = 2 * c) :
    lensDonnellyEta m w₁ w₂ s =
      (2 / ((m : ℝ) ^ 2)) * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        if (m : ℤ) ∣ (w₁ * (j : ℤ) + w₂ * (k : ℤ) + c)
        then ((j : ℝ) - ((m : ℝ) - 1) / 2) * ((k : ℝ) - ((m : ℝ) - 1) / 2) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζm : ζ ^ m = 1 := by
    rw [← Complex.exp_nat_mul, show (m : ℂ) * (2 * Real.pi * Complex.I / m) = 2 * Real.pi * Complex.I by
      field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)], Complex.exp_two_pi_mul_I]
  set f : ℂ → ℂ := fun z => ((m : ℂ))⁻¹ * ∑ j ∈ Finset.range m, ((j : ℂ) - ((m : ℂ) - 1) / 2) * z ^ j
  have hf1 : f 1 = 0 := by
    simp only [f, one_pow, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hC : (2 : ℂ) * ∑ j ∈ Finset.range m, (j : ℂ) = (m : ℂ) * ((m : ℂ) - 1) := by
      rw [← show ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]]
      have hN := congrArg (Nat.cast (R := ℂ)) (two_mul_sum_range m); simpa using hN
    linear_combination (((m : ℂ))⁻¹ / 2) * hC
  have hterm : ∀ r ∈ Finset.Ico 1 m,
      -Complex.exp (Complex.I * ((Real.pi * r * s / m : ℝ) : ℂ)) /
        (2 * (Real.sin (Real.pi * r * w₁ / m) : ℂ) * (Real.sin (Real.pi * r * w₂ / m) : ℂ)) =
      2 * (f (ζ ^ ((r : ℤ) * w₁)) * f (ζ ^ ((r : ℤ) * w₂)) * ζ ^ ((r : ℤ) * c)) := fun r hr => by
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
    have hsin : ∀ w : ℤ, (Real.sin (Real.pi * r * w / m) : ℂ) =
        (ζ ^ ((r : ℤ) * w) - 1) / (2 * Complex.I * Complex.exp (Complex.I * ((Real.pi * r * w / m : ℝ) : ℂ))) := fun w => by
      set α : ℝ := Real.pi * r * w / m
      have hζw : ζ ^ ((r : ℤ) * w) = Complex.exp (2 * Complex.I * (α : ℂ)) := by
        rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / m) from rfl, ← Complex.exp_int_mul]; congr 1; simp [α]; ring
      rw [hζw, Complex.ofReal_sin, Complex.sin, show 2 * Complex.I * (α : ℂ) = Complex.I * (α : ℂ) + Complex.I * (α : ℂ) by ring, Complex.exp_add]
      have hinv : Complex.exp (-(Complex.I * (α : ℂ))) * Complex.exp (Complex.I * (α : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      field_simp [two_ne_zero, I_ne_zero, Complex.exp_ne_zero _]
      rw [show (α : ℂ) * Complex.I = Complex.I * (α : ℂ) by ring, I_sq]; linear_combination -hinv
    have hne : ∀ w : ℤ, Int.gcd w m = 1 → ζ ^ ((r : ℤ) * w) ≠ 1 := fun w hgw h => by
      have h0 := hsin w; rw [h, sub_self, zero_div] at h0
      exact sin_pi_mul_coprime_ne_zero hr1 hrm hgw (Complex.ofReal_eq_zero.mp h0)
    have hpowm : ∀ a : ℤ, (ζ ^ a) ^ m = 1 := fun a => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζm, one_zpow]
    simp only [f]
    rw [inv_sub_one_fourier m (by omega) (hpowm _) (hne w₁ h1),
        inv_sub_one_fourier m (by omega) (hpowm _) (hne w₂ h2), hsin w₁, hsin w₂]
    have hprod_exp : Complex.exp (Complex.I * ((Real.pi * r * s / m : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * r * w₁ / m : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * r * w₂ / m : ℝ) : ℂ)) = ζ ^ ((r : ℤ) * c) := by
      rw [← Complex.exp_add, ← Complex.exp_add, show ζ = Complex.exp (2 * Real.pi * Complex.I / m) from rfl, ← Complex.exp_int_mul]
      congr 1; have hcC : (w₁ : ℂ) + (w₂ : ℂ) + (s : ℂ) = 2 * (c : ℂ) := by exact_mod_cast hc
      push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]; linear_combination (r : ℂ) * hcC
    field_simp [sub_ne_zero.mpr (hne w₁ h1), sub_ne_zero.mpr (hne w₂ h2), Complex.exp_ne_zero _, I_ne_zero]
    rw [I_sq]; linear_combination hprod_exp
  have hsum_all : ((m : ℂ))⁻¹ * ∑ r ∈ Finset.Ico 1 m,
      (-Complex.exp (Complex.I * ((Real.pi * r * s / m : ℝ) : ℂ)) /
        (2 * (Real.sin (Real.pi * r * w₁ / m) : ℂ) * (Real.sin (Real.pi * r * w₂ / m) : ℂ))) =
      ((lensDonnellyEta m w₁ w₂ s : ℝ) : ℂ) := by
    have hne : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Iio (1 : ℝ) ▸ Set.mem_Iic.mpr le_rfl)
    exact tendsto_nhds_unique (tendsto_lensGeneralAbelSeries_complex m hm w₁ w₂ s h1 h2)
      (lensGeneral_dirac_eta_donnelly m hm w₁ w₂ s h1 h2 ⟨c, by omega⟩)
  apply Complex.ofReal_injective; rw [← hsum_all, Finset.sum_congr rfl hterm]
  have hadd0 : ∑ r ∈ Finset.Ico 1 m, 2 * (f (ζ ^ ((r : ℤ) * w₁)) * f (ζ ^ ((r : ℤ) * w₂)) * ζ ^ ((r : ℤ) * c)) =
      2 * ∑ r ∈ Finset.range m, f (ζ ^ ((r : ℤ) * w₁)) * f (ζ ^ ((r : ℤ) * w₂)) * ζ ^ ((r : ℤ) * c) := by
    rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zpow_zero, hf1, zero_mul, zero_mul, zero_add, Finset.mul_sum]
  rw [hadd0]
  have hexpand : ∑ r ∈ Finset.range m, f (ζ ^ ((r : ℤ) * w₁)) * f (ζ ^ ((r : ℤ) * w₂)) * ζ ^ ((r : ℤ) * c) =
      ((m : ℂ))⁻¹ * ((m : ℂ))⁻¹ * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        (((j : ℂ) - ((m : ℂ) - 1) / 2) * ((k : ℂ) - ((m : ℂ) - 1) / 2)) *
          ∑ r ∈ Finset.range m, ζ ^ ((r : ℤ) * (w₁ * (j : ℤ) + w₂ * (k : ℤ) + c)) := by
    simp only [f]
    have hinner : ∀ r ∈ Finset.range m,
        (((m : ℂ))⁻¹ * ∑ j ∈ Finset.range m, ((j : ℂ) - ((m : ℂ) - 1) / 2) * (ζ ^ ((r : ℤ) * w₁)) ^ j) *
        (((m : ℂ))⁻¹ * ∑ k ∈ Finset.range m, ((k : ℂ) - ((m : ℂ) - 1) / 2) * (ζ ^ ((r : ℤ) * w₂)) ^ k) * ζ ^ ((r : ℤ) * c) =
        ((m : ℂ))⁻¹ * ((m : ℂ))⁻¹ * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
          (((j : ℂ) - ((m : ℂ) - 1) / 2) * ((k : ℂ) - ((m : ℂ) - 1) / 2)) *
            ζ ^ ((r : ℤ) * (w₁ * (j : ℤ) + w₂ * (k : ℤ) + c)) := fun r _ => by
      rw [show (((m : ℂ))⁻¹ * ∑ j ∈ Finset.range m, ((j : ℂ) - ((m : ℂ) - 1) / 2) * (ζ ^ ((r : ℤ) * w₁)) ^ j) *
            (((m : ℂ))⁻¹ * ∑ k ∈ Finset.range m, ((k : ℂ) - ((m : ℂ) - 1) / 2) * (ζ ^ ((r : ℤ) * w₂)) ^ k) * ζ ^ ((r : ℤ) * c) =
          ((m : ℂ))⁻¹ * ((m : ℂ))⁻¹ * ((∑ j ∈ Finset.range m, ((j : ℂ) - ((m : ℂ) - 1) / 2) * (ζ ^ ((r : ℤ) * w₁)) ^ j) *
            (∑ k ∈ Finset.range m, ((k : ℂ) - ((m : ℂ) - 1) / 2) * (ζ ^ ((r : ℤ) * w₂)) ^ k) * ζ ^ ((r : ℤ) * c)) by ring]
      congr 1; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      have hp : (ζ ^ ((r : ℤ) * w₁)) ^ j * (ζ ^ ((r : ℤ) * w₂)) ^ k * ζ ^ ((r : ℤ) * c) =
          ζ ^ ((r : ℤ) * (w₁ * (j : ℤ) + w₂ * (k : ℤ) + c)) := by
        rw [← zpow_natCast _ j, ← zpow_natCast _ k, ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ (Complex.exp_ne_zero _), ← zpow_add₀ (Complex.exp_ne_zero _)]; congr 1; ring
      linear_combination (((j : ℂ) - ((m : ℂ) - 1) / 2) * ((k : ℂ) - ((m : ℂ) - 1) / 2)) * hp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [hexpand]; simp only [ζ]; simp_rw [root_of_unity_orthog m (by omega)]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((2 / ((m : ℝ) ^ 2)) * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
      if (m : ℤ) ∣ (w₁ * (j : ℤ) + w₂ * (k : ℤ) + c)
      then ((j : ℝ) - ((m : ℝ) - 1) / 2) * ((k : ℝ) - ((m : ℝ) - 1) / 2) else 0 : ℝ) : ℂ) =
      (2 / ((m : ℂ) ^ 2)) * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        if (m : ℤ) ∣ (w₁ * (j : ℤ) + w₂ * (k : ℤ) + c)
        then ((j : ℂ) - ((m : ℂ) - 1) / 2) * ((k : ℂ) - ((m : ℂ) - 1) / 2) else 0 := by
    push_cast; congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> push_cast <;> rfl
  rw [hcast, show (2 : ℂ) / (m : ℂ) ^ 2 *
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        (if (m : ℤ) ∣ w₁ * (j : ℤ) + w₂ * (k : ℤ) + c
         then ((j : ℂ) - ((m : ℂ) - 1) / 2) * ((k : ℂ) - ((m : ℂ) - 1) / 2) else 0) =
      ((m : ℂ))⁻¹ * (2 * (((m : ℂ))⁻¹ * ((m : ℂ))⁻¹ *
        ((∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
          if (m : ℤ) ∣ w₁ * (j : ℤ) + w₂ * (k : ℤ) + c
          then ((j : ℂ) - ((m : ℂ) - 1) / 2) * ((k : ℂ) - ((m : ℂ) - 1) / 2) else 0) * (m : ℂ)))) by field_simp [hmC]]
  congr 3; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

/-- Single-sum rational evaluation of `η(L(m; 1, q), s)` for `1 + q + s = 2 c`. -/
theorem lensDonnellyEta_w1_eq_sum (m : ℕ) (hm : 2 ≤ m) (q s c : ℤ)
    (hq : Int.gcd q m = 1) (hc : 1 + q + s = 2 * c) :
    lensDonnellyEta m 1 q s =
      (2 / ((m : ℝ) ^ 2)) * ∑ k ∈ Finset.range m,
        ((((-(q * (k : ℤ) + c)) % (m : ℤ) : ℤ) : ℝ) - ((m : ℝ) - 1) / 2) * ((k : ℝ) - ((m : ℝ) - 1) / 2) := by
  rw [lensDonnellyEta_eq_rational_sum m hm 1 q s c (by simp) hq hc, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  set a : ℤ := (-(q * (k : ℤ) + c)) % (m : ℤ)
  have ha0 : 0 ≤ a := Int.emod_nonneg _ (by omega); have ham : a < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have ha_cast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  rw [Finset.sum_eq_single a.toNat]
  · have hdvd : (m : ℤ) ∣ (1 : ℤ) * (a.toNat : ℤ) + q * (k : ℤ) + c := by
      rw [one_mul, ha_cast]; have hmod := Int.emod_add_mul_ediv (-(q * (k : ℤ) + c)) (m : ℤ)
      exact ⟨-(-(q * (k : ℤ) + c) / (m : ℤ)), by linarith⟩
    rw [if_pos hdvd, show ((a.toNat : ℕ) : ℝ) = (a : ℝ) by exact_mod_cast ha_cast]
  · intro j hj hne; rw [if_neg]; intro hdvd
    have hj_lt : (j : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
    rcases hdvd with ⟨t, ht⟩
    have hmod := Int.emod_add_mul_ediv (-(q * (k : ℤ) + c)) (m : ℤ)
    have hd : (m : ℤ) * (t + (-(q * (k : ℤ) + c) / (m : ℤ))) = (j : ℤ) - a := by linarith
    have ht0 : t + (-(q * (k : ℤ) + c) / (m : ℤ)) = 0 := by nlinarith
    rw [ht0, mul_zero] at hd; exact hne (by omega)
  · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

/-! ## Part 2: Cotangent / Sawtooth Dedekind-Sum Bridge and Reciprocity -/

/-- Classical cotangent and sawtooth Dedekind sums `s(q, m)`. -/
def dedekindSumCot (q : ℤ) (m : ℕ) : ℝ :=
  (1 / (4 * (m : ℝ))) * ∑ r ∈ Finset.Ico 1 m, Real.cot (Real.pi * r / m) * Real.cot (Real.pi * q * r / m)
def dedekindSumSawtooth (q : ℤ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 m, ((k : ℝ) / (m : ℝ) - 1 / 2) * ((((q * (k : ℤ)) % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) - 1 / 2)

/-- Exact bridge linking the Donnelly / APS Dirac `η`-invariant to the cotangent Dedekind sum. -/
theorem lensDonnellyEta_dedekind_bridge (m : ℕ) (hm : 2 ≤ m) (q : ℤ) (hq : Int.gcd q m = 1) :
    lensDonnellyEta m 1 q (1 + q) = -2 * dedekindSumCot q m + ((m : ℝ) - 1) / (2 * (m : ℝ)) ∧
    lensDonnellyEta m 1 q (1 - q) = -2 * dedekindSumCot q m - ((m : ℝ) - 1) / (2 * (m : ℝ)) ∧
    (lensDonnellyEta m 1 q (1 + q) + lensDonnellyEta m 1 q (1 - q)) / 2 = -2 * dedekindSumCot q m := by
  have htr : ∀ r ∈ Finset.Ico 1 m,
      (Real.cos (Real.pi * r * ((1 + q : ℤ) : ℝ) / m) / (Real.sin (Real.pi * r * (1 : ℤ) / m) * Real.sin (Real.pi * r * q / m)) =
        Real.cot (Real.pi * r / m) * Real.cot (Real.pi * q * r / m) - 1) ∧
      (Real.cos (Real.pi * r * ((1 - q : ℤ) : ℝ) / m) / (Real.sin (Real.pi * r * (1 : ℤ) / m) * Real.sin (Real.pi * r * q / m)) =
        Real.cot (Real.pi * r / m) * Real.cot (Real.pi * q * r / m) + 1) := fun r hr => by
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
    have hs1 : Real.sin (Real.pi * r / m) ≠ 0 := by simpa using sin_pi_mul_coprime_ne_zero hr1 hrm (w := 1) (by simp)
    have hs2 : Real.sin (Real.pi * r * q / m) ≠ 0 := sin_pi_mul_coprime_ne_zero hr1 hrm hq
    constructor
    · rw [show Real.pi * r * ((1 + q : ℤ) : ℝ) / m = Real.pi * r / m + Real.pi * r * q / m by push_cast; ring,
        Real.cos_add, show Real.pi * r * ((1 : ℤ) : ℝ) / m = Real.pi * r / m by simp,
        show Real.pi * (q : ℝ) * r / m = Real.pi * r * q / m by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
      field_simp [hs1, hs2]
    · rw [show Real.pi * r * ((1 - q : ℤ) : ℝ) / m = Real.pi * r / m - Real.pi * r * q / m by push_cast; ring,
        Real.cos_sub, show Real.pi * r * ((1 : ℤ) : ℝ) / m = Real.pi * r / m by simp,
        show Real.pi * (q : ℝ) * r / m = Real.pi * r * q / m by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
      field_simp [hs1, hs2]
  have hcard : ((Finset.Ico 1 m).card : ℝ) = (m : ℝ) - 1 := by rw [Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hA : lensDonnellyEta m 1 q (1 + q) = -2 * dedekindSumCot q m + ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
    unfold lensDonnellyEta dedekindSumCot
    rw [Finset.sum_congr rfl (fun r hr => (htr r hr).1), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; ring
  have hB : lensDonnellyEta m 1 q (1 - q) = -2 * dedekindSumCot q m - ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
    unfold lensDonnellyEta dedekindSumCot
    rw [Finset.sum_congr rfl (fun r hr => (htr r hr).2), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; ring
  exact ⟨hA, hB, by linarith⟩

private lemma sum_Ico_linear (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ Finset.Ico 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hIco : 2 * ∑ k ∈ Finset.Ico 1 n, k = n * (n - 1) := by
    rw [show ∑ k ∈ Finset.Ico 1 n, k = ∑ k ∈ Finset.range n, k by
      rw [show Finset.range n = insert 0 (Finset.Ico 1 n) by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), zero_add]]; exact two_mul_sum_range n
  have hR : (2 : ℝ) * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one]]
    have hN := congrArg (Nat.cast (R := ℝ)) hIco; simpa using hN
  linarith

private lemma sum_Ico_sq (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  have hIco : 6 * ∑ k ∈ Finset.Ico 1 n, k ^ 2 = n * (n - 1) * (2 * n - 1) := by
    rw [show ∑ k ∈ Finset.Ico 1 n, k ^ 2 = ∑ k ∈ Finset.range n, k ^ 2 by
      rw [show Finset.range n = insert 0 (Finset.Ico 1 n) by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), zero_pow (by norm_num), zero_add]]; exact six_mul_sum_range_sq n
  have hR : (6 : ℝ) * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
    rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub hn, Nat.cast_one],
        ← show ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num]
    have hN := congrArg (Nat.cast (R := ℝ)) hIco; simpa using hN
  linarith

private lemma sum_mod_perm {p q : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime p q) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 p, f ((q * k) % p) = ∑ r ∈ Finset.Ico 1 p, f r := by
  refine Finset.sum_bij (fun k _ => (q * k) % p)
    (fun k hk => by
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
      refine Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (by omega)⟩
      exact absurd (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))) (by omega))
    (fun k₁ h1 k₂ h2 heq => by
      rcases Finset.mem_Ico.mp h1 with ⟨_, h1p⟩; rcases Finset.mem_Ico.mp h2 with ⟨_, h2p⟩
      have hmod' : k₁ ≡ k₂ [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop heq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt h1p, Nat.mod_eq_of_lt h2p] at hmod')
    (fun r hr => by
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hrp⟩
      let qinv := (Nat.gcdA q p % (p : ℤ)).toNat
      have hqinv_mod : (q * qinv) % p = 1 % p := by
        have hbez := Nat.gcd_eq_gcd_ab q p; rw [hcop.symm.gcd_eq_one] at hbez; push_cast at hbez
        have hZ : ((q * qinv : ℕ) : ℤ) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.mul_emod, Int.emod_emod,
            ← Int.mul_emod, show (q : ℤ) * Nat.gcdA q p = 1 - (p : ℤ) * Nat.gcdB q p by linarith]; simp [Int.sub_emod]
        exact_mod_cast hZ
      set k := (qinv * r) % p
      have hk_mod : (q * k) % p = r := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod (q * qinv), hqinv_mod,
          ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt hrp]
      refine ⟨k, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hk0 => by rw [hk0, mul_zero, Nat.zero_mod] at hk_mod; omega,
        Nat.mod_lt _ (by omega)⟩, hk_mod⟩) (fun _ _ => rfl)

/-- Exact equality of the trigonometric cotangent and rational sawtooth Dedekind sums. -/
theorem dedekindSumCot_eq_sawtooth (q : ℤ) (m : ℕ) (hm : 1 ≤ m) (hq : Int.gcd q m = 1) :
    dedekindSumCot q m = dedekindSumSawtooth q m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [dedekindSumCot, dedekindSumSawtooth]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbr := (lensDonnellyEta_dedekind_bridge m hm2 q hq).2.1
  have hsum := lensDonnellyEta_w1_eq_sum m hm2 q (1 - q) 1 hq (by ring)
  rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega, Finset.sum_insert (by simp)] at hsum
  have hk0 : (((-(q * ((0 : ℕ) : ℤ) + 1)) % (m : ℤ) : ℤ) : ℝ) = (m : ℝ) - 1 := by
    have h1 : (-1 : ℤ) % (m : ℤ) = (m : ℤ) - 1 := by
      have hmod := Int.emod_add_mul_ediv (-1 : ℤ) (m : ℤ)
      have h0 := Int.emod_nonneg (-1 : ℤ) (by omega : (m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (-1 : ℤ) (by omega : (0 : ℤ) < m)
      rw [show (-1 : ℤ) / (m : ℤ) = -1 by nlinarith] at hmod; linarith
    simp only [Nat.cast_zero, mul_zero, zero_add, h1]; push_cast; ring
  have hshift : ∀ k ∈ Finset.Ico 1 m,
      ((-(q * (k : ℤ) + 1)) % (m : ℤ)) = (m : ℤ) - 1 - ((q * (k : ℤ)) % (m : ℤ)) := fun k hk => by
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩; set a := (q * (k : ℤ)) % (m : ℤ)
    have ha0 : 0 ≤ a := Int.emod_nonneg _ (by omega); have ham : a < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have ha_pos : 1 ≤ a := by
      by_contra h; have hcop : IsCoprime (m : ℤ) q := by rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hq
      rcases hcop.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero (by omega : a = 0)) with ⟨c, hc⟩
      have : (0 : ℤ) < c := by nlinarith
      nlinarith
    have hmod1 := Int.emod_add_mul_ediv (-(q * (k : ℤ) + 1)) (m : ℤ)
    have hmod2 := Int.emod_add_mul_ediv (q * (k : ℤ)) (m : ℤ)
    have h0 := Int.emod_nonneg (-(q * (k : ℤ) + 1)) (by omega : (m : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (-(q * (k : ℤ) + 1)) (by omega : (0 : ℤ) < m)
    linear_combination hmod1 + hmod2 - (m : ℤ) * (by nlinarith : (-(q * (k : ℤ) + 1)) / (m : ℤ) + (q * (k : ℤ)) / (m : ℤ) = -1)
  have hsum_k : ∑ k ∈ Finset.Ico 1 m, ((k : ℝ) - (m : ℝ) / 2) = 0 := by
    rw [Finset.sum_sub_distrib, sum_Ico_linear m (by omega), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  have hsum_a : ∑ k ∈ Finset.Ico 1 m, ((((q * (k : ℤ)) % (m : ℤ) : ℤ) : ℝ) - (m : ℝ) / 2) = 0 := by
    set q' : ℕ := (q % (m : ℤ)).toNat
    have hq'_Z : (q' : ℤ) = q % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hcop : Nat.Coprime m q' :=
      Nat.coprime_comm.mp (by rw [Nat.Coprime, ← Int.gcd_natCast_natCast, hq'_Z, Int.gcd_emod]; exact hq)
    have hZ : ∀ k ∈ Finset.Ico 1 m, (((q * (k : ℤ)) % (m : ℤ) : ℤ) : ℝ) = (((q' * k) % m : ℕ) : ℝ) := fun k _ => by
      have : (q * (k : ℤ)) % (m : ℤ) = (((q' * k) % m : ℕ) : ℤ) := by
        rw [Int.natCast_emod, Nat.cast_mul, hq'_Z, Int.mul_emod q (k : ℤ), Int.mul_emod (q % (m : ℤ)) (k : ℤ), Int.emod_emod]
      rw [this]; norm_cast
    rw [Finset.sum_congr rfl fun k hk => by rw [hZ k hk],
      sum_mod_perm (by omega) hcop (fun r => (r : ℝ) - (m : ℝ) / 2), hsum_k]
  have hterm : ∑ k ∈ Finset.Ico 1 m,
      ((((-(q * (k : ℤ) + 1)) % (m : ℤ) : ℤ) : ℝ) - ((m : ℝ) - 1) / 2) * ((k : ℝ) - ((m : ℝ) - 1) / 2) =
      -((m : ℝ) ^ 2) * dedekindSumSawtooth q m - ((m : ℝ) - 1) / 4 := by
    have h1 : ∀ k ∈ Finset.Ico 1 m,
        ((((-(q * (k : ℤ) + 1)) % (m : ℤ) : ℤ) : ℝ) - ((m : ℝ) - 1) / 2) * ((k : ℝ) - ((m : ℝ) - 1) / 2) =
        -((m : ℝ) ^ 2 * (((k : ℝ) / (m : ℝ) - 1 / 2) * ((((q * (k : ℤ)) % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) - 1 / 2))) -
        (1 / 2) * ((k : ℝ) - (m : ℝ) / 2) - (1 / 2) * ((((q * (k : ℤ)) % (m : ℤ) : ℤ) : ℝ) - (m : ℝ) / 2) - 1 / 4 := fun k hk => by
      have hs : (((-(q * (k : ℤ) + 1)) % (m : ℤ) : ℤ) : ℝ) = (m : ℝ) - 1 - (((q * (k : ℤ)) % (m : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hshift k hk
      rw [hs]; field_simp [hmR]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_k, hsum_a,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    unfold dedekindSumSawtooth; ring
  rw [hk0, hterm] at hsum; rw [hbr] at hsum; simp only [Nat.cast_zero] at hsum
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-16 : ℝ) ≠ 0) (pow_ne_zero 2 hmR))
  field_simp [hmR] at hsum; linarith

/-- Elementary cotangent-squared sum, closed form `s(1, m)`, oddness, and periodicity. -/
theorem sum_cot_sq_eq (m : ℕ) (hm : 2 ≤ m) :
    ∑ r ∈ Finset.Ico 1 m, Real.cot (Real.pi * r / m) ^ 2 = ((m : ℝ) - 1) * ((m : ℝ) - 2) / 3 := by
  have hterm : ∀ r ∈ Finset.Ico 1 m, Real.cot (Real.pi * r / m) ^ 2 = 1 / Real.sin (Real.pi * r / m) ^ 2 - 1 := fun r hr => by
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
    have hs : Real.sin (Real.pi * r / m) ≠ 0 := by simpa using sin_pi_mul_coprime_ne_zero hr1 hrm (w := 1) (by simp)
    rw [Real.cot_eq_cos_div_sin, div_pow]; field_simp [hs]; linarith [Real.sin_sq_add_cos_sq (Real.pi * r / m)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_inv_sin_sq_eq m hm, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring

theorem dedekindSumCot_one (m : ℕ) (hm : 2 ≤ m) :
    dedekindSumCot 1 m = ((m : ℝ) - 1) * ((m : ℝ) - 2) / (12 * (m : ℝ)) := by
  unfold dedekindSumCot
  rw [Finset.sum_congr rfl (fun r _ => by simp [sq] : ∀ r ∈ Finset.Ico 1 m,
      Real.cot (Real.pi * r / m) * Real.cot (Real.pi * (1 : ℤ) * r / m) = Real.cot (Real.pi * r / m) ^ 2),
    sum_cot_sq_eq m hm]; ring

theorem dedekindSumCot_neg (q : ℤ) (m : ℕ) : dedekindSumCot (-q) m = -dedekindSumCot q m := by
  unfold dedekindSumCot
  have hterm : ∀ r ∈ Finset.Ico 1 m,
      Real.cot (Real.pi * r / m) * Real.cot (Real.pi * (-q : ℤ) * r / m) =
      -(Real.cot (Real.pi * r / m) * Real.cot (Real.pi * q * r / m)) := fun r _ => by
    rw [show Real.pi * ((-q : ℤ) : ℝ) * r / m = -(Real.pi * q * r / m) by push_cast; ring]
    simp only [Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]; ring

theorem dedekindSumCot_add_period (q : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    dedekindSumCot (q + m) m = dedekindSumCot q m := by
  unfold dedekindSumCot; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Real.pi * ((q + m : ℤ) : ℝ) * r / m = Real.pi * q * r / m + (r : ℕ) * Real.pi by push_cast; field_simp [hmR],
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  field_simp [pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0)]

/-- **Dedekind Reciprocity Law:** For all coprime positive integers `p, q ≥ 1`,
`s(q, p) + s(p, q) = -1/4 + (1/12)(p/q + q/p + 1/(pq))`. -/
theorem dedekindSum_reciprocity (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    dedekindSumCot q p + dedekindSumCot p q =
      -(1 / 4 : ℝ) + (1 / 12 : ℝ) * ((p : ℝ) / q + (q : ℝ) / p + 1 / ((p : ℝ) * q)) := by
  rw [dedekindSumCot_eq_sawtooth q p hp (by simpa using hcop.symm.gcd_eq_one),
      dedekindSumCot_eq_sawtooth p q hq (by simpa using hcop.gcd_eq_one)]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfloor_id : ∀ (a b : ℕ), 1 ≤ a → Nat.Coprime a b →
      dedekindSumSawtooth b a = (b : ℝ) * ((a : ℝ) - 1) * (2 * (a : ℝ) - 1) / (6 * (a : ℝ)) -
        ((a : ℝ) - 1) / 4 - (1 / (a : ℝ)) * ∑ x ∈ Finset.Ico 1 a, (x : ℝ) * ((b * x / a : ℕ) : ℝ) := fun a b ha hcab => by
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzero : ∑ x ∈ Finset.Ico 1 a, ((((b * x) % a : ℕ) : ℝ) / (a : ℝ) - 1 / 2) = 0 := by
      rw [sum_mod_perm ha hcab (fun r => (r : ℝ) / (a : ℝ) - 1 / 2), Finset.sum_sub_distrib]
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, sum_Ico_linear a ha, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ha, Nat.cast_one]; field_simp [haR]; ring
    have h1 : dedekindSumSawtooth b a =
        ∑ x ∈ Finset.Ico 1 a, ((x : ℝ) / (a : ℝ)) * ((((b * x) % a : ℕ) : ℝ) / (a : ℝ) - 1 / 2) := by
      unfold dedekindSumSawtooth
      have hsp : ∑ x ∈ Finset.Ico 1 a, ((x : ℝ) / (a : ℝ) - 1 / 2) * ((((b * x) % a : ℕ) : ℝ) / (a : ℝ) - 1 / 2) =
          ∑ x ∈ Finset.Ico 1 a, ((x : ℝ) / (a : ℝ)) * ((((b * x) % a : ℕ) : ℝ) / (a : ℝ) - 1 / 2) -
          (1 / 2) * ∑ x ∈ Finset.Ico 1 a, ((((b * x) % a : ℕ) : ℝ) / (a : ℝ) - 1 / 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hzero, mul_zero, sub_zero] at hsp; rw [← hsp]
      refine Finset.sum_congr rfl fun x _ => by
        have hZ : ((((b : ℤ) * (x : ℤ)) % (a : ℤ) : ℤ) : ℝ) = (((b * x) % a : ℕ) : ℝ) := by norm_cast
        rw [hZ]
    rw [h1]
    have h2 : ∀ x ∈ Finset.Ico 1 a, ((x : ℝ) / (a : ℝ)) * ((((b * x) % a : ℕ) : ℝ) / (a : ℝ) - 1 / 2) =
        ((b : ℝ) / ((a : ℝ) ^ 2)) * (x : ℝ) ^ 2 - (1 / (2 * (a : ℝ))) * (x : ℝ) -
          (1 / (a : ℝ)) * ((x : ℝ) * ((b * x / a : ℕ) : ℝ)) := fun x _ => by
      have hdiv : (a : ℝ) * ((b * x / a : ℕ) : ℝ) + (((b * x) % a : ℕ) : ℝ) = (b : ℝ) * (x : ℝ) := by exact_mod_cast Nat.div_add_mod (b * x) a
      rw [show (((b * x) % a : ℕ) : ℝ) = (b : ℝ) * (x : ℝ) - (a : ℝ) * ((b * x / a : ℕ) : ℝ) by linarith]; field_simp [haR]; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_Ico_sq a ha, sum_Ico_linear a ha]; field_simp [haR]; ring
  rw [hfloor_id p q hp hcop, hfloor_id q p hq hcop.symm]
  have hlat : ∑ x ∈ Finset.Ico 1 p, (((q * x / p : ℕ) : ℝ) ^ 2) =
      ∑ y ∈ Finset.Ico 1 q, (2 * (y : ℝ) - 1) * (((p : ℝ) - 1) - ((p * y / q : ℕ) : ℝ)) := by
    have h1 : ∀ x ∈ Finset.Ico 1 p, (((q * x / p : ℕ) : ℝ) ^ 2) =
        ∑ y ∈ Finset.Ico 1 q, if p * y < q * x then (2 * (y : ℝ) - 1) else 0 := fun x hx => by
      rcases Finset.mem_Ico.mp hx with ⟨_, hxp⟩; set m := q * x / p
      have hm_lt : m < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
      have hfilt : (Finset.Ico 1 q).filter (fun y => p * y < q * x) = Finset.Ico 1 (m + 1) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_Ico]; constructor
        · rintro ⟨⟨hy1, _⟩, hlt⟩; exact ⟨hy1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by linarith))⟩
        · rintro ⟨hy1, hym⟩; refine ⟨⟨hy1, by omega⟩, lt_of_le_of_ne (le_trans (Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hym))
            (Nat.mul_div_le (q * x) p)) fun heq => absurd (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left ⟨y, heq.symm⟩)) (by omega)⟩
      rw [← Finset.sum_filter, hfilt]
      have hodd : ∀ n : ℕ, ∑ y ∈ Finset.Ico 1 (n + 1), (2 * (y : ℝ) - 1) = (n : ℝ) ^ 2 := fun n => by
        induction n with | zero => simp | succ n ih => rw [Finset.sum_Ico_succ_top (by omega), ih]; push_cast; ring
      exact (hodd m).symm
    have h2 : ∀ y ∈ Finset.Ico 1 q,
        ∑ x ∈ Finset.Ico 1 p, (if p * y < q * x then (2 * (y : ℝ) - 1) else 0) =
        (2 * (y : ℝ) - 1) * (((p : ℝ) - 1) - ((p * y / q : ℕ) : ℝ)) := fun y hy => by
      rcases Finset.mem_Ico.mp hy with ⟨_, hyq⟩; set n := p * y / q
      have hn_lt : n < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
      have hfilt : (Finset.Ico 1 p).filter (fun x => p * y < q * x) = Finset.Ico (n + 1) p := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; constructor
        · rintro ⟨⟨_, hxp⟩, hlt⟩; exact ⟨Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)), hxp⟩
        · rintro ⟨hnx, hxp⟩
          have hge : p * y < q * (n + 1) := by
            have := Nat.lt_div_mul_add (a := p * y) (b := q) (by omega); rw [mul_add, mul_one, mul_comm q n]; exact this
          exact ⟨⟨le_trans (Nat.succ_le_succ (Nat.zero_le n)) hnx, hxp⟩, lt_of_lt_of_le hge (Nat.mul_le_mul_left q hnx)⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm,
        Nat.cast_sub (by omega : n + 1 ≤ p), Nat.cast_add, Nat.cast_one]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  have hFq : ∑ y ∈ Finset.Ico 1 q, ((p * y / q : ℕ) : ℝ) = ((p : ℝ) - 1) * ((q : ℝ) - 1) / 2 := by
    rw [Finset.sum_congr rfl (fun y _ => by
        have hdiv : (q : ℝ) * ((p * y / q : ℕ) : ℝ) + (((p * y) % q : ℕ) : ℝ) = (p : ℝ) * (y : ℝ) := by
          exact_mod_cast Nat.div_add_mod (p * y) q
        field_simp [hqR]; linarith : ∀ y ∈ Finset.Ico 1 q, ((p * y / q : ℕ) : ℝ) = ((p : ℝ) / q) * (y : ℝ) - (((p * y) % q : ℕ) : ℝ) / q),
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mod_perm hq hcop.symm (fun r => (r : ℝ) / q)]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, sum_Ico_linear q hq]; field_simp [hqR]
  have hsq_mod : ∑ x ∈ Finset.Ico 1 p, ((((q * x) % p : ℕ) : ℝ) / (p : ℝ)) ^ 2 =
      ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) / (6 * (p : ℝ)) := by
    rw [sum_mod_perm hp hcop (fun r => ((r : ℝ) / (p : ℝ)) ^ 2)]
    simp_rw [div_pow, div_eq_mul_inv]; rw [← Finset.sum_mul, sum_Ico_sq p hp]; field_simp [hpR]
  have hexp_sq : ∑ x ∈ Finset.Ico 1 p, ((((q * x) % p : ℕ) : ℝ) / (p : ℝ)) ^ 2 =
      ((q : ℝ) ^ 2 / (p : ℝ) ^ 2) * ∑ x ∈ Finset.Ico 1 p, (x : ℝ) ^ 2 -
      (2 * (q : ℝ) / (p : ℝ)) * ∑ x ∈ Finset.Ico 1 p, (x : ℝ) * ((q * x / p : ℕ) : ℝ) +
      ∑ x ∈ Finset.Ico 1 p, (((q * x / p : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl (fun x _ => by
        have hdiv : (p : ℝ) * ((q * x / p : ℕ) : ℝ) + (((q * x) % p : ℕ) : ℝ) = (q : ℝ) * (x : ℝ) := by
          exact_mod_cast Nat.div_add_mod (q * x) p
        have hr : (((q * x) % p : ℕ) : ℝ) / (p : ℝ) = (q : ℝ) * (x : ℝ) / (p : ℝ) - ((q * x / p : ℕ) : ℝ) := by
          field_simp [hpR]; linarith
        rw [hr]; ring : ∀ x ∈ Finset.Ico 1 p, ((((q * x) % p : ℕ) : ℝ) / (p : ℝ)) ^ 2 =
          ((q : ℝ) ^ 2 / (p : ℝ) ^ 2) * (x : ℝ) ^ 2 - (2 * (q : ℝ) / (p : ℝ)) * ((x : ℝ) * ((q * x / p : ℕ) : ℝ)) +
          (((q * x / p : ℕ) : ℝ) ^ 2)),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hlat_exp : ∑ x ∈ Finset.Ico 1 p, (((q * x / p : ℕ) : ℝ) ^ 2) =
      ((p : ℝ) - 1) * ((q : ℝ) - 1) ^ 2 - 2 * ∑ y ∈ Finset.Ico 1 q, (y : ℝ) * ((p * y / q : ℕ) : ℝ) +
      ((p : ℝ) - 1) * ((q : ℝ) - 1) / 2 := by
    rw [hlat, show ∑ y ∈ Finset.Ico 1 q, (2 * (y : ℝ) - 1) * (((p : ℝ) - 1) - ((p * y / q : ℕ) : ℝ)) =
        ((p : ℝ) - 1) * ∑ y ∈ Finset.Ico 1 q, (2 * (y : ℝ) - 1) -
        2 * ∑ y ∈ Finset.Ico 1 q, (y : ℝ) * ((p * y / q : ℕ) : ℝ) + ∑ y ∈ Finset.Ico 1 q, ((p * y / q : ℕ) : ℝ) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring, hFq,
      show ∑ y ∈ Finset.Ico 1 q, (2 * (y : ℝ) - 1) = ((q : ℝ) - 1) ^ 2 by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ico_linear q hq, Finset.sum_const,
          Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hq, Nat.cast_one]; ring]
  rw [hsq_mod, sum_Ico_sq p hp, hlat_exp] at hexp_sq
  set S1 := ∑ x ∈ Finset.Ico 1 p, (x : ℝ) * ((q * x / p : ℕ) : ℝ)
  set S2 := ∑ y ∈ Finset.Ico 1 q, (y : ℝ) * ((p * y / q : ℕ) : ℝ)
  have hcomb : -(1 / (p : ℝ)) * S1 - (1 / (q : ℝ)) * S2 =
      ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) / (12 * (p : ℝ) * (q : ℝ)) -
      (q : ℝ) * ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) / (12 * (p : ℝ)) -
      ((p : ℝ) - 1) * ((q : ℝ) - 1) ^ 2 / (2 * (q : ℝ)) - ((p : ℝ) - 1) * ((q : ℝ) - 1) / (4 * (q : ℝ)) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hqR); field_simp [hpR, hqR] at hexp_sq ⊢; linarith
  field_simp [hpR, hqR] at hcomb ⊢; linarith

/-- Exact small-`m` Dedekind sum evaluations (`m = 3, 4, 5, 7, 8`). -/
theorem dedekindSum_small_values :
    dedekindSumCot 1 3 = (1 / 18 : ℝ) ∧ dedekindSumCot 1 4 = (1 / 8 : ℝ) ∧ dedekindSumCot 1 5 = (1 / 5 : ℝ) ∧
    dedekindSumCot 2 5 = 0 ∧ dedekindSumCot 1 7 = (5 / 14 : ℝ) ∧ dedekindSumCot 2 7 = (1 / 14 : ℝ) ∧
    dedekindSumCot 3 8 = (1 / 16 : ℝ) :=
  ⟨by rw [dedekindSumCot_one 3 (by omega)]; norm_num, by rw [dedekindSumCot_one 4 (by omega)]; norm_num,
   by rw [dedekindSumCot_one 5 (by omega)]; norm_num,
   by rw [dedekindSumCot_eq_sawtooth 2 5 (by omega) (by decide)]; simp [dedekindSumSawtooth, Finset.sum_Ico_succ_top]; norm_num,
   by rw [dedekindSumCot_one 7 (by omega)]; norm_num,
   by rw [dedekindSumCot_eq_sawtooth 2 7 (by omega) (by decide)]; simp [dedekindSumSawtooth, Finset.sum_Ico_succ_top]; norm_num,
   by rw [dedekindSumCot_eq_sawtooth 3 8 (by omega) (by decide)]; simp [dedekindSumSawtooth, Finset.sum_Ico_succ_top]; norm_num⟩

/-! ## Part 3: Classical 3D Topology Separation Benchmarks (`L(5; 1)` vs `L(5; 2)`, `L(7; 1)` vs `L(7; 2)`) -/

/-- Pure-spin canonical Dirac `η`-invariant of the lens space `L(m; q)`. -/
def lensEtaCanonical (m : ℕ) (q : ℤ) : ℝ := lensDonnellyEta m 1 q (canonicalSpinShift m 1 q)

theorem lensEtaCanonical_neg (m : ℕ) (q : ℤ) : lensEtaCanonical m (-q) = -lensEtaCanonical m q := by
  unfold lensEtaCanonical canonicalSpinShift
  have hev : Even (1 + (-q : ℤ)) ↔ Even (1 + q) :=
    ⟨fun ⟨k, hk⟩ => ⟨k + q, by linarith⟩, fun ⟨k, hk⟩ => ⟨k - q, by linarith⟩⟩
  simp only [hev]; exact lensDonnellyEta_neg_weight m 1 q _

theorem lensEta_L5_1 : lensEtaCanonical 5 1 = -(4 / 5 : ℝ) := by
  rw [lensEtaCanonical, show canonicalSpinShift 5 1 1 = 0 by decide, lensDonnellyEta_homogeneous 5 (by omega), lensSpace3DEta]; norm_num
theorem lensEta_L5_2 : lensEtaCanonical 5 2 = 0 := by
  rw [lensEtaCanonical, show canonicalSpinShift 5 1 2 = 5 by decide,
    lensDonnellyEta_w1_eq_sum 5 (by omega) 2 5 4 (by decide) (by norm_num)]; simp [Finset.sum_range_succ]; norm_num
theorem lensEta_L7_1 : lensEtaCanonical 7 1 = -(8 / 7 : ℝ) := by
  rw [lensEtaCanonical, show canonicalSpinShift 7 1 1 = 0 by decide, lensDonnellyEta_homogeneous 7 (by omega), lensSpace3DEta]; norm_num
theorem lensEta_L7_2 : lensEtaCanonical 7 2 = (4 / 7 : ℝ) := by
  rw [lensEtaCanonical, show canonicalSpinShift 7 1 2 = 7 by decide,
    lensDonnellyEta_w1_eq_sum 7 (by omega) 2 7 5 (by decide) (by norm_num)]; simp [Finset.sum_range_succ]; norm_num
theorem lensEta_L7_neg2 : lensEtaCanonical 7 (-2) = -(4 / 7 : ℝ) := by rw [lensEtaCanonical_neg, lensEta_L7_2]

/-- `L(5; 1)` and `L(5; 2)` are separated by their Dirac `η`-invariants (even mod `ℤ` and sign). -/
theorem lens5_eta_separated :
    lensEtaCanonical 5 1 ≠ lensEtaCanonical 5 2 ∧
    ∀ n : ℤ, lensEtaCanonical 5 1 - lensEtaCanonical 5 2 ≠ (n : ℝ) ∧
      lensEtaCanonical 5 1 + lensEtaCanonical 5 2 ≠ (n : ℝ) := by
  rw [lensEta_L5_1, lensEta_L5_2]; refine ⟨by norm_num, fun n => ⟨?_, ?_⟩⟩ <;> intro h <;>
    exact absurd (by exact_mod_cast (by linarith : (-4 : ℝ) = 5 * (n : ℝ)) : (-4 : ℤ) = 5 * n) (by omega)

/-- **Brody–Reidemeister Separation Benchmark:** `2 ≡ 3² (mod 7)` (so `L(7; 1)` and `L(7; 2)` are
homotopy equivalent), yet their Dirac `η`-invariants `-8/7` and `+4/7` are distinct even modulo `ℤ`
and under orientation reversal. -/
theorem lens7_homotopy_equiv_yet_eta_separated :
    (3 ^ 2 : ℤ) % 7 = 2 ∧ lensEtaCanonical 7 1 = -(8 / 7 : ℝ) ∧ lensEtaCanonical 7 2 = (4 / 7 : ℝ) ∧
    lensEtaCanonical 7 1 ≠ lensEtaCanonical 7 2 ∧
    ∀ n : ℤ, lensEtaCanonical 7 1 - lensEtaCanonical 7 2 ≠ (n : ℝ) ∧
      lensEtaCanonical 7 1 + lensEtaCanonical 7 2 ≠ (n : ℝ) := by
  rw [lensEta_L7_1, lensEta_L7_2]; refine ⟨by decide, rfl, rfl, by norm_num, fun n => ⟨?_, ?_⟩⟩ <;> intro h
  · exact absurd (by exact_mod_cast (by linarith : (-12 : ℝ) = 7 * (n : ℝ)) : (-12 : ℤ) = 7 * n) (by omega)
  · exact absurd (by exact_mod_cast (by linarith : (-4 : ℝ) = 7 * (n : ℝ)) : (-4 : ℤ) = 7 * n) (by omega)

/-- Master theorem bundling weighted 3D Dirac equivariance, real Donnelly / APS Abel limit,
homogeneous `L(m; 1)` recovery, orientation reversal, Dedekind reciprocity, and exact rational
separation of `L(5; 1)` vs. `L(5; 2)` and `L(7; 1)` vs. `L(7; 2)`. -/
theorem lens_space_3d_general_twist_eta_master :
    (∀ φp φm γ : ℝ, ∀ k : ℕ,
      (diracPlus k).comp (gSpinPlusGen φp φm γ k) = (gSpinMinusGen φp φm γ (k - 1)).comp (diracPlus k) ∧
      (diracMinus k).comp (gSpinMinusGen φp φm γ k) = (gSpinPlusGen φp φm γ (k - 1)).comp (diracMinus k)) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ w₁ w₂ s : ℤ, Int.gcd w₁ m = 1 → Int.gcd w₂ m = 1 → Even (w₁ + w₂ + s) →
      Tendsto (lensGeneralAbelSeries m w₁ w₂ s) (nhdsWithin 1 (Set.Iio 1))
        (nhds ((lensDonnellyEta m w₁ w₂ s : ℝ) : ℂ))) ∧
    (∀ m : ℕ, 2 ≤ m → lensDonnellyEta m 1 1 0 = lensSpace3DEta m) ∧
    (∀ m : ℕ, ∀ q : ℤ, lensEtaCanonical m (-q) = -lensEtaCanonical m q) ∧
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → Nat.Coprime p q →
      dedekindSumCot q p + dedekindSumCot p q =
        -(1 / 4 : ℝ) + (1 / 12 : ℝ) * ((p : ℝ) / q + (q : ℝ) / p + 1 / ((p : ℝ) * q))) ∧
    (lensEtaCanonical 5 1 = -(4 / 5 : ℝ) ∧ lensEtaCanonical 5 2 = 0 ∧
      lensEtaCanonical 7 1 = -(8 / 7 : ℝ) ∧ lensEtaCanonical 7 2 = (4 / 7 : ℝ) ∧
      lensEtaCanonical 5 1 ≠ lensEtaCanonical 5 2 ∧ lensEtaCanonical 7 1 ≠ lensEtaCanonical 7 2) :=
  ⟨fun φp φm γ k => ⟨diracPlus_equivariant_gen φp φm γ k, diracMinus_equivariant_gen φp φm γ k⟩,
   lensGeneral_dirac_eta_donnelly, lensDonnellyEta_homogeneous, lensEtaCanonical_neg,
   dedekindSum_reciprocity,
   ⟨lensEta_L5_1, lensEta_L5_2, lensEta_L7_1, lensEta_L7_2,
    lens5_eta_separated.1, lens7_homotopy_equiv_yet_eta_separated.2.2.2.1⟩⟩

example :
    lensDonnellyEta 2 1 1 0 = -(1 / 4 : ℝ) ∧
    lensEtaCanonical 5 1 = -(4 / 5 : ℝ) ∧ lensEtaCanonical 5 2 = 0 ∧
    lensEtaCanonical 7 1 = -(8 / 7 : ℝ) ∧ lensEtaCanonical 7 2 = (4 / 7 : ℝ) ∧
    dedekindSumCot 1 5 = (1 / 5 : ℝ) ∧ dedekindSumCot 2 7 = (1 / 14 : ℝ) :=
  ⟨by rw [lensDonnellyEta_homogeneous 2 (le_refl 2), lensSpace3D_eta_rp3],
   lensEta_L5_1, lensEta_L5_2, lensEta_L7_1, lensEta_L7_2,
   dedekindSum_small_values.2.2.1, dedekindSum_small_values.2.2.2.2.2.1⟩

end EverythingIsALie.Topology.LensSpace3DGeneralTwist
