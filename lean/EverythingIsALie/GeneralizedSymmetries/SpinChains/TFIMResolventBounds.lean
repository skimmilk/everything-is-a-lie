/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import EverythingIsALie.GeneralizedSymmetries.SpinChains.TFIMFockEigenbasis

/-!
# Exact Critical Energies and Resolvent Spectral Bounds for the 1+1D TFIM

Establishes the exact closed-form sector ground-state energies at criticality and the resolvent
comparison bounds across couplings `g > 0`:

1. **Sector Ground-State Energies `E0_NS L g` and `E0_R L g`:** Identified explicitly with the
   lowest Fock occupations `occNS0` (`P = +1`, even) and `occR0` (`P = -1`, odd).
2. **Exact Critical Closed Forms (`g = 1`):**
   - `E0_NS L 1 = -2 / sin(π / (2L))`;
   - `E0_R L 1 = -2 cos(π / (2L)) / sin(π / (2L))`;
   - `E0_R L 1 - E0_NS L 1 = 2 tan(π / (4L))`.
3. **Exact Resolvent-Integral Comparison:**
   - `sum_dispersion_NS_gt_R`: `∑_{R} ε(k, g) < ∑_{NS} ε(k, g)` for all `L ≥ 1, g > 0`;
   - `ordered_splitting_le_critical`: `0 < E0_R L g - E0_NS L g ≤ 2 √g tan(π / (4L))` for all
     `L ≥ 1` and `0 < g ≤ 1`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.JordanWigner

open EverythingIsALie.GeneralizedSymmetries.KramersWannier

/-! ### 1. Ground-State Energies `E0_NS`, `E0_R` and Exact Critical Closed Forms -/

/-- Neveu–Schwarz (`P = +1`) ground-state energy `E_0^{NS}(L, g) = -(1/2) ∑_{NS} ε(k_m, g)`. -/
noncomputable def E0_NS (L : ℕ) (g : ℝ) : ℝ :=
  -(1 / 2) * ∑ m : Fin L, dispersion (momentum L .NS m) g

/-- Ramond (`P = -1`) lowest energy `E_0^{R}(L, g) = (g - 1) - (1/2) ∑_{m ≠ 0} ε(k_m, g)`. -/
noncomputable def E0_R (L : ℕ) [NeZero L] (g : ℝ) : ℝ :=
  (g - 1) - (1 / 2) * ∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
    dispersion (momentum L .R m) g

/-- All-empty occupation (`occCount = 0`, even parity `P = +1`, ground state in `NS`). -/
def occNS0 (L : ℕ) : Fin L → Bool := fun _ => false

/-- Single `k = 0` occupation (`occCount = 1`, odd parity `P = -1`, lowest state in `R`). -/
def occR0 (L : ℕ) [NeZero L] : Fin L → Bool := fun m => decide (m.val = 0)

lemma occCount_occNS0 (L : ℕ) : occCount (occNS0 L) = 0 := by simp [occCount, occNS0]

lemma occCount_occR0 (L : ℕ) [NeZero L] : occCount (occR0 L) = 1 := by
  unfold occCount occR0
  have h : (Finset.univ.filter fun m : Fin L => decide (m.val = 0) = true) =
      ({⟨0, NeZero.pos L⟩} : Finset (Fin L)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_singleton, Fin.ext_iff]
  rw [h, Finset.card_singleton]

lemma physFockEnergy_occNS0 {L : ℕ} [NeZero L] {g : ℝ} (hg : 0 ≤ g) :
    physFockEnergy L g (occNS0 L) = E0_NS L g := by
  unfold physFockEnergy physSector fockEnergy E0_NS
  rw [occCount_occNS0, if_pos Even.zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [signedModeEnergy_eq_dispersion_of_nonneg .NS hg m (Or.inl rfl)]
  simp only [occNS0, Bool.false_eq_true, ite_false]; ring

lemma physFockEnergy_occR0 {L : ℕ} [NeZero L] {g : ℝ} (hg : 0 ≤ g) :
    physFockEnergy L g (occR0 L) = E0_R L g := by
  unfold physFockEnergy physSector fockEnergy E0_R
  rw [occCount_occR0, if_neg Nat.not_even_one,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, NeZero.pos L⟩ : Fin L)), Finset.mul_sum]
  have h0 : signedModeEnergy L .R g ⟨0, NeZero.pos L⟩ *
      ((if occR0 L ⟨0, NeZero.pos L⟩ then (1 : ℝ) else 0) - 1 / 2) = g - 1 := by
    rw [signedModeEnergy_R_zero]; simp only [occR0, decide_true, ite_true]; ring
  have hrest : (∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
        signedModeEnergy L .R g m * ((if occR0 L m then (1 : ℝ) else 0) - 1 / 2)) =
      -(∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
        (1 / 2 : ℝ) * dispersion (momentum L .R m) g) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hm) (Fin.ext h)
    rw [signedModeEnergy_eq_dispersion_of_nonneg .R hg m (Or.inr hm0)]
    simp only [occR0, decide_eq_true_eq, hm0, ite_false]; ring
  rw [h0, hrest, ← sub_eq_add_neg]

lemma E0_R_eq_ordered {L : ℕ} [NeZero L] {g : ℝ} (hg : g ≤ 1) :
    E0_R L g = -(1 / 2) * ∑ m : Fin L, dispersion (momentum L .R m) g := by
  unfold E0_R
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, NeZero.pos L⟩ : Fin L)), mul_add]
  have h0 : dispersion (momentum L .R ⟨0, NeZero.pos L⟩) g = 2 * (1 - g) := by
    simp [momentum, dispersion_at_zero_k, abs_of_nonneg (by linarith : 0 ≤ 1 - g)]
  rw [h0]; ring

lemma E0_R_eq_disordered {L : ℕ} [NeZero L] {g : ℝ} (hg : 1 ≤ g) :
    E0_R L g = 2 * (g - 1) - (1 / 2) * ∑ m : Fin L, dispersion (momentum L .R m) g := by
  unfold E0_R
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, NeZero.pos L⟩ : Fin L)), mul_add]
  have h0 : dispersion (momentum L .R ⟨0, NeZero.pos L⟩) g = 2 * (g - 1) := by
    simp [momentum, dispersion_at_zero_k, abs_of_nonpos (by linarith : 1 - g ≤ 0)]
  rw [h0]; ring

/-- Telescoping exact sum `∑_{NS} sin(k_m / 2) = 1 / sin(π / (2L))`. -/
lemma sum_sin_NS_half {L : ℕ} [NeZero L] :
    (∑ m : Fin L, Real.sin (momentum L .NS m / 2)) = 1 / Real.sin (Real.pi / (2 * L)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hθpos : 0 < Real.pi / (2 * L) := by positivity
  have hθlt : Real.pi / (2 * L) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ L by exact_mod_cast NeZero.pos L]
  have hsne : Real.sin (Real.pi / (2 * L)) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθpos hθlt)
  rw [eq_div_iff hsne]
  have htel : (∑ m : Fin L, Real.sin (momentum L .NS m / 2)) * (2 * Real.sin (Real.pi / (2 * L))) = 2 := by
    unfold momentum
    rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      Real.sin ((2 * (m : ℝ) + 1) * Real.pi / L / 2) * (2 * Real.sin (Real.pi / (2 * L))))]
    have hterm : ∀ m : ℕ,
        Real.sin ((2 * (m : ℝ) + 1) * Real.pi / L / 2) * (2 * Real.sin (Real.pi / (2 * L))) =
        Real.cos ((m : ℝ) * Real.pi / L) - Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi / L) := fun m => by
      have hsub := Real.cos_sub ((2 * (m : ℝ) + 1) * Real.pi / (2 * L)) (Real.pi / (2 * L))
      have hadd := Real.cos_add ((2 * (m : ℝ) + 1) * Real.pi / (2 * L)) (Real.pi / (2 * L))
      have ha : (2 * (m : ℝ) + 1) * Real.pi / (2 * L) - Real.pi / (2 * L) = (m : ℝ) * Real.pi / L := by
        field_simp [ne_of_gt hL]; ring
      have hb : (2 * (m : ℝ) + 1) * Real.pi / (2 * L) + Real.pi / (2 * L) = ((m + 1 : ℕ) : ℝ) * Real.pi / L := by
        push_cast; field_simp [ne_of_gt hL]; ring
      rw [ha] at hsub; rw [hb] at hadd
      rw [show (2 * (m : ℝ) + 1) * Real.pi / L / 2 = (2 * (m : ℝ) + 1) * Real.pi / (2 * L) by ring]
      linarith
    simp_rw [hterm, Finset.sum_range_sub']
    rw [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_div_cancel_left₀ _ (ne_of_gt hL),
      Real.cos_pi]; ring
  linarith

/-- Telescoping exact sum `∑_{R} sin(k_m / 2) = cos(π / (2L)) / sin(π / (2L))`. -/
lemma sum_sin_R_half {L : ℕ} [NeZero L] :
    (∑ m : Fin L, Real.sin (momentum L .R m / 2)) =
      Real.cos (Real.pi / (2 * L)) / Real.sin (Real.pi / (2 * L)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hθpos : 0 < Real.pi / (2 * L) := by positivity
  have hθlt : Real.pi / (2 * L) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ L by exact_mod_cast NeZero.pos L]
  have hsne : Real.sin (Real.pi / (2 * L)) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθpos hθlt)
  rw [eq_div_iff hsne]
  have htel : (∑ m : Fin L, Real.sin (momentum L .R m / 2)) * (2 * Real.sin (Real.pi / (2 * L))) =
      2 * Real.cos (Real.pi / (2 * L)) := by
    unfold momentum
    rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      Real.sin (2 * (m : ℝ) * Real.pi / L / 2) * (2 * Real.sin (Real.pi / (2 * L))))]
    have hterm : ∀ m : ℕ,
        Real.sin (2 * (m : ℝ) * Real.pi / L / 2) * (2 * Real.sin (Real.pi / (2 * L))) =
        Real.cos ((2 * (m : ℝ) - 1) * Real.pi / (2 * L)) -
        Real.cos ((2 * ((m + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * L)) := fun m => by
      have hsub := Real.cos_sub ((m : ℝ) * Real.pi / L) (Real.pi / (2 * L))
      have hadd := Real.cos_add ((m : ℝ) * Real.pi / L) (Real.pi / (2 * L))
      have ha : (m : ℝ) * Real.pi / L - Real.pi / (2 * L) = (2 * (m : ℝ) - 1) * Real.pi / (2 * L) := by
        field_simp [ne_of_gt hL]
      have hb : (m : ℝ) * Real.pi / L + Real.pi / (2 * L) = (2 * ((m + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * L) := by
        push_cast; field_simp [ne_of_gt hL]; ring
      rw [ha] at hsub; rw [hb] at hadd
      rw [show 2 * (m : ℝ) * Real.pi / L / 2 = (m : ℝ) * Real.pi / L by ring]
      linarith
    simp_rw [hterm, Finset.sum_range_sub']
    rw [show (2 * ((0 : ℕ) : ℝ) - 1) * Real.pi / (2 * L) = -(Real.pi / (2 * L)) by simp; ring,
      Real.cos_neg,
      show (2 * (L : ℝ) - 1) * Real.pi / (2 * L) = Real.pi - Real.pi / (2 * L) by
        field_simp [ne_of_gt hL],
      Real.cos_pi_sub]; ring
  linarith

theorem E0_NS_at_one {L : ℕ} [NeZero L] :
    E0_NS L 1 = -2 / Real.sin (Real.pi / (2 * L)) := by
  unfold E0_NS
  have hterm : ∀ m : Fin L, dispersion (momentum L .NS m) 1 = 4 * Real.sin (momentum L .NS m / 2) := fun m => by
    rw [dispersion_at_one, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [momentum_nonneg .NS m]) (by linarith [momentum_lt_two_pi .NS m]))]
  simp_rw [hterm, ← Finset.mul_sum, sum_sin_NS_half]; ring

theorem E0_R_at_one {L : ℕ} [NeZero L] :
    E0_R L 1 = -2 * Real.cos (Real.pi / (2 * L)) / Real.sin (Real.pi / (2 * L)) := by
  rw [E0_R_eq_ordered (le_refl 1)]
  have hterm : ∀ m : Fin L, dispersion (momentum L .R m) 1 = 4 * Real.sin (momentum L .R m / 2) := fun m => by
    rw [dispersion_at_one, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [momentum_nonneg .R m]) (by linarith [momentum_lt_two_pi .R m]))]
  simp_rw [hterm, ← Finset.mul_sum, sum_sin_R_half]; ring

/-- Exact finite-size critical gap `Δ_L(1) = E_0^R(L, 1) - E_0^{NS}(L, 1) = 2 tan(π / (4L))`. -/
theorem critical_gap_exact {L : ℕ} [NeZero L] :
    E0_R L 1 - E0_NS L 1 = 2 * Real.tan (Real.pi / (4 * L)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hα : 0 < Real.pi / (4 * L) := by positivity
  have hα2 : Real.pi / (4 * L) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ L by exact_mod_cast NeZero.pos L]
  have hs : Real.sin (Real.pi / (4 * L)) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα (by linarith))
  have hc : Real.cos (Real.pi / (4 * L)) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩)
  rw [E0_R_at_one, E0_NS_at_one, Real.tan_eq_sin_div_cos,
    show Real.pi / (2 * L) = 2 * (Real.pi / (4 * L)) by ring, Real.sin_two_mul, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / (4 * L))
  field_simp [hs, hc]; linarith

/-! ### 2. Exact Finite-Sum Resolvent Identity and Interval-Integral Comparison -/

private lemma sum_poisson_kernel {L : ℕ} [NeZero L] (sec : Sector) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∑ m : Fin L, (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (momentum L sec m))) =
      (L : ℝ) * (1 + (if sec = .R then (1 : ℝ) else -1) * r ^ L) /
        (1 - (if sec = .R then (1 : ℝ) else -1) * r ^ L) := by
  set σ : ℝ := if sec = .R then 1 else -1
  have hσC : (σ : ℂ) = sectorSign sec := by cases sec <;> simp [σ, sectorSign]
  have hrL_lt : r ^ L < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (NeZero.ne L)
  have hdenR : 1 - σ * r ^ L ≠ 0 := by
    have : |σ * r ^ L| < 1 := by
      rw [abs_mul, abs_of_pos (pow_pos hr0 L),
        show |σ| = 1 by cases sec <;> simp [σ], one_mul]; exact hrL_lt
    linarith [abs_lt.mp this]
  have hdenC : (1 : ℂ) - (σ : ℂ) * (r : ℂ) ^ L ≠ 0 := by exact_mod_cast hdenR
  have hgeom_sum : (∑ m : Fin L, (1 - (r : ℂ) * Complex.exp (Complex.I * (momentum L sec m : ℂ)))⁻¹) =
      (L : ℂ) / (1 - (σ : ℂ) * (r : ℂ) ^ L) := by
    have hterm : ∀ m : Fin L,
        (1 - (r : ℂ) * Complex.exp (Complex.I * (momentum L sec m : ℂ)))⁻¹ =
        (1 - (σ : ℂ) * (r : ℂ) ^ L)⁻¹ *
          ∑ j : Fin L, (r : ℂ) ^ j.val * Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ)) := by
      intro m
      set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (momentum L sec m : ℂ))
      have hz1 : 1 - z ≠ 0 := fun h0 => by
        have hz : z = 1 := (sub_eq_zero.mp h0).symm
        have hnorm : ‖z‖ = r := by
          simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
            show Complex.I * (momentum L sec m : ℂ) = (momentum L sec m : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hz, norm_one] at hnorm; linarith
      have hzL : z ^ L = (σ : ℂ) * (r : ℂ) ^ L := by
        simp only [z, mul_pow, ← Complex.exp_nat_mul]
        rw [show (L : ℂ) * (Complex.I * (momentum L sec m : ℂ)) =
            Complex.I * (momentum L sec m : ℂ) * (L : ℂ) by ring,
          exp_I_momentum_L, ← hσC, mul_comm]
      have hgs : (1 - z) * (∑ j : Fin L, z ^ j.val) = 1 - (σ : ℂ) * (r : ℂ) ^ L := by
        rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
        have hg := geom_sum_mul z L
        have h1 : (1 - z) * ∑ i ∈ Finset.range L, z ^ i = -((∑ i ∈ Finset.range L, z ^ i) * (z - 1)) := by ring
        rw [h1, hg, hzL]; ring
      have hpow : ∀ j : Fin L, z ^ j.val =
          (r : ℂ) ^ j.val * Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ)) := fun j => by
        simp only [z, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
      simp_rw [← hpow]
      apply mul_left_cancel₀ hz1
      rw [mul_inv_cancel₀ hz1, mul_left_comm, hgs, inv_mul_cancel₀ hdenC]
    simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ j : Fin L,
        (∑ m : Fin L, (r : ℂ) ^ j.val * Complex.exp (Complex.I * (momentum L sec m : ℂ) * (j.val : ℂ))) =
        if j = ⟨0, NeZero.pos L⟩ then (L : ℂ) else 0 := fun j => by
      rw [← Finset.mul_sum]
      have ho := fourier_ortho_mode sec j ⟨0, NeZero.pos L⟩
      simp only [Nat.cast_zero, sub_zero] at ho
      rw [ho]; split_ifs with hj
      · subst hj; simp
      · simp
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, div_eq_inv_mul]
  have hre := congrArg (fun z : ℂ => 2 * z.re - (L : ℝ)) hgeom_sum
  have hlhs : 2 * (∑ m : Fin L, (1 - (r : ℂ) * Complex.exp (Complex.I * (momentum L sec m : ℂ)))⁻¹).re - (L : ℝ) =
      ∑ m : Fin L, (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (momentum L sec m)) := by
    rw [Complex.re_sum, Finset.mul_sum, show (L : ℝ) = ∑ _m : Fin L, (1 : ℝ) by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    set k := momentum L sec m
    have hre1 : (1 - (r : ℂ) * Complex.exp (Complex.I * (k : ℂ))).re = 1 - r * Real.cos k := by
      rw [show Complex.I * (k : ℂ) = (k : ℂ) * Complex.I by ring]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have him1 : (1 - (r : ℂ) * Complex.exp (Complex.I * (k : ℂ))).im = -r * Real.sin k := by
      rw [show Complex.I * (k : ℂ) = (k : ℂ) * Complex.I by ring]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hnsq : Complex.normSq (1 - (r : ℂ) * Complex.exp (Complex.I * (k : ℂ))) =
        1 + r ^ 2 - 2 * r * Real.cos k := by
      rw [Complex.normSq_apply, hre1, him1]
      have hsc := Real.sin_sq_add_cos_sq k; nlinarith
    have hpos : 0 < 1 + r ^ 2 - 2 * r * Real.cos k := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hr1), Real.cos_le_one k]
    rw [Complex.inv_re, hre1, hnsq]; field_simp [ne_of_gt hpos]; ring
  have hrhs : 2 * ((L : ℂ) / (1 - (σ : ℂ) * (r : ℂ) ^ L)).re - (L : ℝ) =
      (L : ℝ) * (1 + σ * r ^ L) / (1 - σ * r ^ L) := by
    have hcast : ((L : ℂ) / (1 - (σ : ℂ) * (r : ℂ) ^ L)) = (((L : ℝ) / (1 - σ * r ^ L) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]; field_simp [hdenR]; ring
  rw [hlhs, hrhs] at hre; exact hre

private noncomputable def resolventR (u g : ℝ) : ℝ :=
  let c := (u ^ 2 + 1 + g ^ 2) / (2 * g)
  c - Real.sqrt (c ^ 2 - 1)

private lemma resolventR_props {u g : ℝ} (hu : 0 < u) (hg : 0 < g) :
    0 < resolventR u g ∧ resolventR u g < 1 ∧
    ∀ k : ℝ, u ^ 2 + (1 + g ^ 2 - 2 * g * Real.cos k) =
      (g / resolventR u g) * (1 + (resolventR u g) ^ 2 - 2 * resolventR u g * Real.cos k) := by
  set c := (u ^ 2 + 1 + g ^ 2) / (2 * g)
  have hc1 : 1 < c := by
    rw [one_lt_div (by positivity)]; nlinarith [sq_pos_of_pos hu, sq_nonneg (1 - g)]
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (le_of_lt hc2)
  have hr_pos : 0 < resolventR u g := by
    change 0 < c - Real.sqrt (c ^ 2 - 1)
    have hlt : Real.sqrt (c ^ 2 - 1) < c := by rw [Real.sqrt_lt' (by linarith)]; linarith
    linarith
  have hr_lt : resolventR u g < 1 := by
    change c - Real.sqrt (c ^ 2 - 1) < 1
    have hgt : c - 1 < Real.sqrt (c ^ 2 - 1) := by rw [Real.lt_sqrt (by linarith)]; nlinarith
    linarith
  have hr_sum : resolventR u g + (resolventR u g)⁻¹ = 2 * c := by
    have hprod : (c - Real.sqrt (c ^ 2 - 1)) * (c + Real.sqrt (c ^ 2 - 1)) = 1 := by nlinarith
    have hinv : (c - Real.sqrt (c ^ 2 - 1))⁻¹ = c + Real.sqrt (c ^ 2 - 1) := by
      have hne : c - Real.sqrt (c ^ 2 - 1) ≠ 0 := ne_of_gt hr_pos
      apply mul_left_cancel₀ hne; rw [mul_inv_cancel₀ hne, hprod]
    change (c - Real.sqrt (c ^ 2 - 1)) + (c - Real.sqrt (c ^ 2 - 1))⁻¹ = 2 * c
    rw [hinv]; ring
  refine ⟨hr_pos, hr_lt, fun k => ?_⟩
  have h2cg : 2 * g * c = u ^ 2 + 1 + g ^ 2 := by dsimp only [c]; field_simp [ne_of_gt hg]
  have h1 : (g / resolventR u g) * (1 + (resolventR u g) ^ 2) = g * (resolventR u g + (resolventR u g)⁻¹) := by
    field_simp [ne_of_gt hr_pos]; ring
  have h2 : (g / resolventR u g) * (2 * resolventR u g * Real.cos k) = 2 * g * Real.cos k := by
    field_simp [ne_of_gt hr_pos]
  rw [mul_sub, h1, h2, hr_sum]; linarith

private noncomputable def resolventTerm (L : ℕ) (g : ℝ) (sec : Sector) (m : Fin L) (u : ℝ) : ℝ :=
  (1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m)) /
    (u ^ 2 + (1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m)))

private noncomputable def resolventDiff (L : ℕ) (g u : ℝ) : ℝ :=
  (∑ m : Fin L, resolventTerm L g .NS m u) - ∑ m : Fin L, resolventTerm L g .R m u

private lemma resolventDiff_eq {L : ℕ} [NeZero L] {u g : ℝ} (hu : 0 < u) (hg : 0 < g) :
    resolventDiff L g u =
      u ^ 2 * ((4 * (L : ℝ) * resolventR u g / (g * (1 - (resolventR u g) ^ 2))) *
        ((resolventR u g) ^ L / (1 - (resolventR u g) ^ (2 * L)))) := by
  obtain ⟨hr0, hr1, hfac⟩ := resolventR_props hu hg
  set r := resolventR u g
  have hstep : ∀ sec : Sector, (∑ m : Fin L, resolventTerm L g sec m u) =
      (L : ℝ) - u ^ 2 * (r / (g * (1 - r ^ 2))) *
        ((L : ℝ) * (1 + (if sec = .R then (1 : ℝ) else -1) * r ^ L) /
          (1 - (if sec = .R then (1 : ℝ) else -1) * r ^ L)) := fun sec => by
    rw [← sum_poisson_kernel sec hr0 hr1, Finset.mul_sum, show (L : ℝ) = ∑ _m : Fin L, (1 : ℝ) by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold resolventTerm
    have hpos2 : 0 < 1 + r ^ 2 - 2 * r * Real.cos (momentum L sec m) := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hr1), Real.cos_le_one (momentum L sec m)]
    have h1r2 : 1 - r ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    have hfacm := hfac (momentum L sec m)
    have hA : 1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m) =
        (g / r) * (1 + r ^ 2 - 2 * r * Real.cos (momentum L sec m)) - u ^ 2 := by linarith
    rw [hfacm, hA]
    have hpos2' : 1 + r ^ 2 - r * 2 * Real.cos (momentum L sec m) ≠ 0 := by linarith
    field_simp [ne_of_gt hr0, ne_of_gt hg, h1r2, ne_of_gt hpos2, hpos2']
  unfold resolventDiff; rw [hstep .NS, hstep .R]; simp only [reduceCtorEq, ite_false, ite_true]
  have h1rL : 1 - r ^ L ≠ 0 := ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (NeZero.ne L)))
  have h1rLp : 1 + r ^ L ≠ 0 := ne_of_gt (by positivity)
  have h1r2L : 1 - r ^ (2 * L) = (1 - r ^ L) * (1 + r ^ L) := by
    rw [show r ^ (2 * L) = (r ^ L) ^ 2 by rw [mul_comm, pow_mul]]; ring
  have h1r2 : 1 - r ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  rw [h1r2L]; field_simp [ne_of_gt hg, h1r2, h1rL, h1rLp]; ring

private lemma continuous_resolventTerm {L : ℕ} (g : ℝ) (sec : Sector) (m : Fin L) :
    Continuous (resolventTerm L g sec m) := by
  set A := 1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m)
  by_cases hA : A = 0
  · have : resolventTerm L g sec m = fun _ => 0 := funext fun u => by simp [resolventTerm, A, hA]
    rw [this]; exact continuous_const
  · have hApos : 0 < A := lt_of_le_of_ne (dispersion_radicand_nonneg _ g) (Ne.symm hA)
    exact continuous_const.div ((continuous_pow 2).add continuous_const) fun u => ne_of_gt (by positivity)

private lemma continuous_resolventDiff {L : ℕ} (g : ℝ) : Continuous (resolventDiff L g) :=
  (continuous_finsetSum _ fun m _ => continuous_resolventTerm g .NS m).sub
    (continuous_finsetSum _ fun m _ => continuous_resolventTerm g .R m)

private lemma intervalIntegral_div_sq_add {A R : ℝ} (hA : 0 ≤ A) :
    ∫ u in (0 : ℝ)..R, A / (u ^ 2 + A) =
      if A = 0 then 0 else Real.sqrt A * Real.arctan (R / Real.sqrt A) := by
  split_ifs with hA0
  · subst hA0; simp
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hspos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun x => Real.sqrt A * Real.arctan (x / Real.sqrt A)) (A / (u ^ 2 + A)) u := fun u _ => by
      have h3 := ((Real.hasDerivAt_arctan (u / Real.sqrt A)).comp u
        ((hasDerivAt_id u).div_const (Real.sqrt A))).const_mul (Real.sqrt A)
      have hderiv_eq : Real.sqrt A * (1 / (1 + (u / Real.sqrt A) ^ 2) * (1 / Real.sqrt A)) =
          A / (u ^ 2 + A) := by
        have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
        have hden1 : u ^ 2 + A ≠ 0 := ne_of_gt (by positivity)
        have hden2 : 1 + (u / Real.sqrt A) ^ 2 ≠ 0 := ne_of_gt (by positivity)
        rw [div_pow, hsq]; field_simp [ne_of_gt hspos, hden1, hden2]; nlinarith [hsq]
      rw [hderiv_eq] at h3; exact h3
    have hcont : Continuous (fun u : ℝ => A / (u ^ 2 + A)) :=
      continuous_const.div ((continuous_pow 2).add continuous_const) fun u => ne_of_gt (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]; simp

private lemma tendsto_integral_resolventDiff {L : ℕ} (g : ℝ) :
    Filter.Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, resolventDiff L g u) Filter.atTop
      (nhds ((Real.pi / 2) *
        ((∑ m : Fin L, Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L .NS m))) -
          ∑ m : Fin L, Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L .R m))))) := by
  have heq : ∀ R : ℝ, ∫ u in (0 : ℝ)..R, resolventDiff L g u =
      (∑ m : Fin L, if 1 + g ^ 2 - 2 * g * Real.cos (momentum L .NS m) = 0 then 0 else
        Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L .NS m)) *
          Real.arctan (R / Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L .NS m)))) -
      (∑ m : Fin L, if 1 + g ^ 2 - 2 * g * Real.cos (momentum L .R m) = 0 then 0 else
        Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L .R m)) *
          Real.arctan (R / Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L .R m)))) := fun R => by
    have hint : ∀ sec m, IntervalIntegrable (resolventTerm L g sec m) MeasureTheory.volume 0 R :=
      fun sec m => (continuous_resolventTerm g sec m).intervalIntegrable 0 R
    have hsum_int : ∀ sec, IntervalIntegrable (fun u => ∑ m : Fin L, resolventTerm L g sec m u) MeasureTheory.volume 0 R :=
      fun sec => (continuous_finsetSum _ fun m _ => continuous_resolventTerm g sec m).intervalIntegrable 0 R
    unfold resolventDiff
    rw [intervalIntegral.integral_sub (hsum_int .NS) (hsum_int .R),
      intervalIntegral.integral_finsetSum fun m _ => hint .NS m,
      intervalIntegral.integral_finsetSum fun m _ => hint .R m]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ =>
      intervalIntegral_div_sq_add (dispersion_radicand_nonneg _ g)
  have hlim : ∀ sec : Sector, Filter.Tendsto (fun R : ℝ =>
      ∑ m : Fin L, if 1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m) = 0 then 0 else
        Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m)) *
          Real.arctan (R / Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m))))
      Filter.atTop (nhds ((Real.pi / 2) * ∑ m : Fin L, Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m)))) :=
    fun sec => by
      rw [Finset.mul_sum]; refine tendsto_finsetSum _ fun m _ => ?_
      set A := 1 + g ^ 2 - 2 * g * Real.cos (momentum L sec m)
      by_cases hA : A = 0
      · simp [hA]
      · simp only [hA, ite_false]
        have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr (lt_of_le_of_ne (dispersion_radicand_nonneg _ g) (Ne.symm hA))
        have hat := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (Filter.Tendsto.atTop_div_const hs Filter.tendsto_id)
        simpa [mul_comm] using hat.const_mul (Real.sqrt A)
  simp_rw [heq]; rw [mul_sub]; exact (hlim .NS).sub (hlim .R)

/-- Exact strict sector-sum inequality: `∑_{R} ε(k, g) < ∑_{NS} ε(k, g)` for all `L ≥ 1, g > 0`. -/
theorem sum_dispersion_NS_gt_R {L : ℕ} [NeZero L] {g : ℝ} (hg : 0 < g) :
    (∑ m : Fin L, dispersion (momentum L .R m) g) < ∑ m : Fin L, dispersion (momentum L .NS m) g := by
  have hpos : ∀ u : ℝ, 0 < u → 0 < resolventDiff L g u := fun u hu => by
    rw [resolventDiff_eq hu hg]
    obtain ⟨hr0, hr1, _⟩ := resolventR_props hu hg
    have h1 : 0 < 1 - (resolventR u g) ^ 2 := by nlinarith
    have h2 : 0 < 1 - (resolventR u g) ^ (2 * L) :=
      sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by have := NeZero.ne L; omega))
    have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    positivity
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ resolventDiff L g u := fun u hu => by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
      exact ge_of_tendsto ((continuous_resolventDiff g).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) => le_of_lt (hpos x hx))
    · exact le_of_lt (hpos u hlt)
  have hI1_pos : 0 < ∫ u in (0 : ℝ)..1, resolventDiff L g u :=
    intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) (continuous_resolventDiff g).continuousOn
      (fun u hu => hnn u (le_of_lt hu.1)) ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, hpos _ (by norm_num)⟩
  have hge : ∀ R : ℝ, 1 ≤ R → ∫ u in (0 : ℝ)..1, resolventDiff L g u ≤ ∫ u in (0 : ℝ)..R, resolventDiff L g u :=
    fun R hR => by
      have hadj : (∫ u in (0 : ℝ)..1, resolventDiff L g u) +
          (∫ u in (1 : ℝ)..R, resolventDiff L g u) = ∫ u in (0 : ℝ)..R, resolventDiff L g u :=
        intervalIntegral.integral_add_adjacent_intervals
          ((continuous_resolventDiff g).intervalIntegrable 0 1)
          ((continuous_resolventDiff g).intervalIntegrable 1 R)
      have htail : 0 ≤ ∫ u in (1 : ℝ)..R, resolventDiff L g u :=
        intervalIntegral.integral_nonneg hR fun u hu => hnn u (by linarith [hu.1])
      rw [← hadj]; linarith
  have hlim_pos := lt_of_lt_of_le hI1_pos
    (ge_of_tendsto (tendsto_integral_resolventDiff g) (Filter.eventually_ge_atTop (1 : ℝ) |>.mono hge))
  have hdiff_pos := pos_of_mul_pos_right hlim_pos (by positivity)
  unfold dispersion; rw [← Finset.mul_sum, ← Finset.mul_sum]; linarith

/-- Exact ordered-phase splitting bound: for `0 < g ≤ 1`,
`0 < E_0^R(L, g) - E_0^{NS}(L, g) ≤ 2 √g tan(π / (4L))`. -/
theorem ordered_splitting_le_critical {L : ℕ} [NeZero L] {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    0 < E0_R L g - E0_NS L g ∧ E0_R L g - E0_NS L g ≤ 2 * Real.sqrt g * Real.tan (Real.pi / (4 * L)) := by
  have hpos : 0 < E0_R L g - E0_NS L g := by
    rw [E0_R_eq_ordered hg1, E0_NS]; linarith [sum_dispersion_NS_gt_R (L := L) hg0]
  refine ⟨hpos, ?_⟩
  rw [show 2 * Real.sqrt g * Real.tan (Real.pi / (4 * L)) = Real.sqrt g * (2 * Real.tan (Real.pi / (4 * L))) by ring,
    ← critical_gap_exact]
  have hmono : ∀ w : ℝ, 0 < w → resolventDiff L g (Real.sqrt g * w) ≤ resolventDiff L 1 w := fun w hw => by
    have hsw : 0 < Real.sqrt g * w := mul_pos (Real.sqrt_pos.mpr hg0) hw
    rw [resolventDiff_eq hsw hg0, resolventDiff_eq hw one_pos]
    set rg := resolventR (Real.sqrt g * w) g; set r1 := resolventR w 1
    obtain ⟨hrg0, hrg1, _⟩ := resolventR_props hsw hg0
    obtain ⟨hr10, hr11, _⟩ := resolventR_props hw one_pos
    have hrg_le : rg ≤ r1 := by
      have hc_le : (w ^ 2 + 1 + 1 ^ 2) / (2 * 1) ≤ ((Real.sqrt g * w) ^ 2 + 1 + g ^ 2) / (2 * g) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hg0), div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg (1 - g)]
      set c1 := (w ^ 2 + 1 + 1 ^ 2) / (2 * 1); set cg := ((Real.sqrt g * w) ^ 2 + 1 + g ^ 2) / (2 * g)
      have hc1 : 1 < c1 := by dsimp only [c1]; nlinarith [sq_pos_of_pos hw]
      have hcg : 1 < cg := lt_of_lt_of_le hc1 hc_le
      have hprod1 : (c1 - Real.sqrt (c1 ^ 2 - 1)) * (c1 + Real.sqrt (c1 ^ 2 - 1)) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ c1 ^ 2 - 1 by nlinarith)]
      have hprodg : (cg - Real.sqrt (cg ^ 2 - 1)) * (cg + Real.sqrt (cg ^ 2 - 1)) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ cg ^ 2 - 1 by nlinarith)]
      have hsum_le : c1 + Real.sqrt (c1 ^ 2 - 1) ≤ cg + Real.sqrt (cg ^ 2 - 1) :=
        add_le_add hc_le (Real.sqrt_le_sqrt (by nlinarith))
      have hpos1 : 0 < c1 + Real.sqrt (c1 ^ 2 - 1) := by positivity
      have hmul : (cg - Real.sqrt (cg ^ 2 - 1)) * (c1 + Real.sqrt (c1 ^ 2 - 1)) ≤
          (cg - Real.sqrt (cg ^ 2 - 1)) * (cg + Real.sqrt (cg ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (le_of_lt hrg0)
      change cg - Real.sqrt (cg ^ 2 - 1) ≤ c1 - Real.sqrt (c1 ^ 2 - 1)
      nlinarith
    have hnum : rg ^ (L + 1) ≤ r1 ^ (L + 1) := pow_le_pow_left₀ (le_of_lt hrg0) hrg_le (L + 1)
    have hden1 : 0 < 1 - r1 ^ 2 := by nlinarith
    have hden2 : 0 < 1 - r1 ^ (2 * L) :=
      sub_pos.mpr (pow_lt_one₀ (le_of_lt hr10) hr11 (by have := NeZero.ne L; omega))
    have hfrac : rg ^ (L + 1) / ((1 - rg ^ 2) * (1 - rg ^ (2 * L))) ≤
        r1 ^ (L + 1) / ((1 - r1 ^ 2) * (1 - r1 ^ (2 * L))) :=
      div_le_div₀ (by positivity) hnum (mul_pos hden1 hden2)
        (mul_le_mul (by nlinarith) (sub_le_sub_left (pow_le_pow_left₀ (le_of_lt hrg0) hrg_le (2 * L)) 1)
          (le_of_lt hden2) (by nlinarith))
    have hrew_g : (Real.sqrt g * w) ^ 2 * ((4 * (L : ℝ) * rg / (g * (1 - rg ^ 2))) * (rg ^ L / (1 - rg ^ (2 * L)))) =
        4 * (L : ℝ) * w ^ 2 * (rg ^ (L + 1) / ((1 - rg ^ 2) * (1 - rg ^ (2 * L)))) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hg0), pow_succ']
      field_simp [ne_of_gt hg0]; ring
    have hrew_1 : w ^ 2 * ((4 * (L : ℝ) * r1 / (1 * (1 - r1 ^ 2))) * (r1 ^ L / (1 - r1 ^ (2 * L)))) =
        4 * (L : ℝ) * w ^ 2 * (r1 ^ (L + 1) / ((1 - r1 ^ 2) * (1 - r1 ^ (2 * L)))) := by
      rw [pow_succ', one_mul]; field_simp; ring
    rw [hrew_g, hrew_1]; exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hmono_nn : ∀ w : ℝ, 0 ≤ w → resolventDiff L g (Real.sqrt g * w) ≤ resolventDiff L 1 w := fun w hw => by
    rcases eq_or_lt_of_le hw with rfl | hlt
    · have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
      have hc1 : Filter.Tendsto (fun w : ℝ => resolventDiff L g (Real.sqrt g * w))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (resolventDiff L g (Real.sqrt g * 0))) :=
        ((continuous_resolventDiff (L := L) g).comp
          (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hc2 : Filter.Tendsto (resolventDiff L 1)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (resolventDiff L 1 0)) :=
        (continuous_resolventDiff (L := L) 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hc1 hc2
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) => hmono x hx)
    · exact hmono w hlt
  have hboundR : ∀ R : ℝ, 0 ≤ R → ∫ u in (0 : ℝ)..(Real.sqrt g * R), resolventDiff L g u ≤
      Real.sqrt g * ∫ w in (0 : ℝ)..R, resolventDiff L 1 w := fun R hR => by
    have hcomp : ∫ w in (0 : ℝ)..R, resolventDiff L g (Real.sqrt g * w) =
        (Real.sqrt g)⁻¹ * ∫ u in (0 : ℝ)..(Real.sqrt g * R), resolventDiff L g u := by
      simpa [mul_zero] using intervalIntegral.integral_comp_mul_left (f := resolventDiff L g)
        (a := 0) (b := R) (ne_of_gt (Real.sqrt_pos.mpr hg0))
    have hle : ∫ w in (0 : ℝ)..R, resolventDiff L g (Real.sqrt g * w) ≤ ∫ w in (0 : ℝ)..R, resolventDiff L 1 w :=
      intervalIntegral.integral_mono_on hR
        (((continuous_resolventDiff g).comp (continuous_const.mul continuous_id)).intervalIntegrable 0 R)
        ((continuous_resolventDiff 1).intervalIntegrable 0 R)
        fun w hw => hmono_nn w hw.1
    rw [hcomp] at hle
    have hsg : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg0
    calc ∫ u in (0 : ℝ)..(Real.sqrt g * R), resolventDiff L g u
        = Real.sqrt g * ((Real.sqrt g)⁻¹ * ∫ u in (0 : ℝ)..(Real.sqrt g * R), resolventDiff L g u) := by
            rw [mul_inv_cancel_left₀ (ne_of_gt hsg)]
      _ ≤ Real.sqrt g * ∫ w in (0 : ℝ)..R, resolventDiff L 1 w := mul_le_mul_of_nonneg_left hle (le_of_lt hsg)
  have hdiff_eq : ∀ g' : ℝ, g' ≤ 1 →
      (∑ m : Fin L, Real.sqrt (1 + g' ^ 2 - 2 * g' * Real.cos (momentum L .NS m))) -
        ∑ m : Fin L, Real.sqrt (1 + g' ^ 2 - 2 * g' * Real.cos (momentum L .R m)) =
      E0_R L g' - E0_NS L g' := fun g' hg'1 => by
    rw [E0_R_eq_ordered hg'1, E0_NS]; unfold dispersion; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  have htendL : Filter.Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..(Real.sqrt g * R), resolventDiff L g u)
      Filter.atTop (nhds ((Real.pi / 2) * (E0_R L g - E0_NS L g))) := by
    rw [← hdiff_eq g hg1]
    exact (tendsto_integral_resolventDiff g).comp
      (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hg0) Filter.tendsto_id)
  have htendR : Filter.Tendsto (fun R : ℝ => Real.sqrt g * ∫ w in (0 : ℝ)..R, resolventDiff L 1 w)
      Filter.atTop (nhds (Real.sqrt g * ((Real.pi / 2) * (E0_R L 1 - E0_NS L 1)))) := by
    rw [← hdiff_eq 1 (le_refl 1)]
    exact (tendsto_integral_resolventDiff 1).const_mul (Real.sqrt g)
  have hpi := le_of_tendsto_of_tendsto htendL htendR
    (Filter.eventually_ge_atTop (0 : ℝ) |>.mono hboundR)
  have hpi2 : 0 < Real.pi / 2 := by positivity
  nlinarith

end EverythingIsALie.GeneralizedSymmetries.JordanWigner
