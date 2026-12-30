/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterGreenBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 2D Distinct-Neighbor Distance Growth and Factorial Degree Suppression

Proves the elementary 2D lattice geometry estimates needed to absorb factorial degree factors
`(C * d_Δ)^(4 * d_Δ)` into the tree-edge exponential decay `exp (-(m / 32) * ∑ gridDist)`:

1. **Box-counting lower bound (`sum_gridDist_ge_mul_sqrt`):**
   for any `Δ ∈ ℤ × ℤ` and finite set `S : Finset (ℤ × ℤ)` with `18 ≤ S.card`,
   `((S.card : ℝ) * Real.sqrt (S.card : ℝ)) / 18 ≤ ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ)`.
2. **Degree-factorial crushing (`deg_pow_mul_exp_sum_gridDist_le`):**
   for any `C ≥ 1` and `c > 0`, there is an explicit `(d, S, Δ)`-independent constant
   `degCrushConst C c` such that
   `(C * (S.card : ℝ)) ^ (4 * S.card) * Real.exp (-c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ)) ≤ degCrushConst C c`.
3. **Approximate triangle inequality (`gridDist_triangle_add_two`):**
   `gridDist Δ₁ Δ₃ ≤ gridDist Δ₁ Δ₂ + gridDist Δ₂ Δ₃ + 2`, so `gridDist Δ₁ Δ₂ + 2` is
   subadditive along arbitrary paths in `ℤ²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators

noncomputable section

theorem gridDist_le_l1 (Δ₁ Δ₂ : ℤ × ℤ) :
    gridDist Δ₁ Δ₂ ≤ (Δ₁.1 - Δ₂.1).natAbs + (Δ₁.2 - Δ₂.2).natAbs := by
  unfold gridDist; omega

theorem l1_le_gridDist_add_two (Δ₁ Δ₂ : ℤ × ℤ) :
    (Δ₁.1 - Δ₂.1).natAbs + (Δ₁.2 - Δ₂.2).natAbs ≤ gridDist Δ₁ Δ₂ + 2 := by
  unfold gridDist; omega

theorem gridDist_triangle_add_two (Δ₁ Δ₂ Δ₃ : ℤ × ℤ) :
    gridDist Δ₁ Δ₃ ≤ gridDist Δ₁ Δ₂ + gridDist Δ₂ Δ₃ + 2 := by
  have h1 : (Δ₁.1 - Δ₃.1).natAbs ≤ (Δ₁.1 - Δ₂.1).natAbs + (Δ₂.1 - Δ₃.1).natAbs := by
    have heq : Δ₁.1 - Δ₃.1 = (Δ₁.1 - Δ₂.1) + (Δ₂.1 - Δ₃.1) := by ring
    rw [heq]; exact Int.natAbs_add_le _ _
  have h2 : (Δ₁.2 - Δ₃.2).natAbs ≤ (Δ₁.2 - Δ₂.2).natAbs + (Δ₂.2 - Δ₃.2).natAbs := by
    have heq : Δ₁.2 - Δ₃.2 = (Δ₁.2 - Δ₂.2) + (Δ₂.2 - Δ₃.2) := by ring
    rw [heq]; exact Int.natAbs_add_le _ _
  unfold gridDist; omega

/-- Number of unit squares `Δ' ∈ ℤ × ℤ` within `gridDist Δ Δ' < R` is at most `(2 * R + 1)^2`. -/
theorem card_filter_gridDist_lt_le (Δ : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (R : ℕ) :
    (S.filter fun Δ' => gridDist Δ Δ' < R).card ≤ (2 * R + 1) ^ 2 := by
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (Δ.1 - (R : ℤ)) (Δ.1 + (R : ℤ)) ×ˢ Finset.Icc (Δ.2 - (R : ℤ)) (Δ.2 + (R : ℤ))
  have hsub : S.filter (fun Δ' => gridDist Δ Δ' < R) ⊆ box := fun Δ' hΔ' => by
    have hlt : gridDist Δ Δ' < R := (Finset.mem_filter.mp hΔ').2
    unfold gridDist at hlt
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    constructor <;> omega
  have hbox_card : box.card = (2 * R + 1) ^ 2 := by
    simp only [box, Finset.card_product, Int.card_Icc, sq]
    have h1 : ∀ a : ℤ, (a + (R : ℤ) + 1 - (a - (R : ℤ))).toNat = 2 * R + 1 := fun a => by omega
    rw [h1 Δ.1, h1 Δ.2]
  exact (Finset.card_le_card hsub).trans hbox_card.le

/-- Box-counting lower bound: for any `R : ℕ`, `R * (S.card - (2 * R + 1)^2) ≤ ∑ Δ' ∈ S, gridDist Δ Δ'`. -/
theorem sum_gridDist_ge_radius (Δ : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (R : ℕ) :
    R * (S.card - (2 * R + 1) ^ 2) ≤ ∑ Δ' ∈ S, gridDist Δ Δ' := by
  let S_far := S.filter fun Δ' => R ≤ gridDist Δ Δ'
  let S_near := S.filter fun Δ' => gridDist Δ Δ' < R
  have hpart : S.card = S_near.card + S_far.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun Δ' => gridDist Δ Δ' < R)
    simpa [S_near, S_far, not_lt] using h.symm
  have hfar_card : S.card - (2 * R + 1) ^ 2 ≤ S_far.card := by
    have hnear : S_near.card ≤ (2 * R + 1) ^ 2 := card_filter_gridDist_lt_le Δ S R
    omega
  calc R * (S.card - (2 * R + 1) ^ 2)
      ≤ R * S_far.card := Nat.mul_le_mul_left R hfar_card
    _ = ∑ _Δ' ∈ S_far, R := by simp [Nat.mul_comm]
    _ ≤ ∑ Δ' ∈ S_far, gridDist Δ Δ' := Finset.sum_le_sum fun Δ' hΔ' => (Finset.mem_filter.mp hΔ').2
    _ ≤ ∑ Δ' ∈ S, gridDist Δ Δ' :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **2D Distinct-Neighbor Distance Growth (`sum_gridDist_ge_mul_sqrt`):**
for any `Δ ∈ ℤ × ℤ` and finite set `S` with `18 ≤ S.card`,
`((S.card : ℝ) * Real.sqrt (S.card : ℝ)) / 18 ≤ ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ)`. -/
theorem sum_gridDist_ge_mul_sqrt (Δ : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (hS : 18 ≤ S.card) :
    ((S.card : ℝ) * Real.sqrt (S.card : ℝ)) / 18 ≤ ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ) := by
  set d : ℕ := S.card
  set R : ℕ := Nat.sqrt (d / 18)
  have hR1 : 1 ≤ R := Nat.le_sqrt.mpr (by omega)
  have hRsq : R * R ≤ d / 18 := Nat.sqrt_le (d / 18)
  have h2R : (2 * R + 1) ^ 2 ≤ d / 2 := by
    have h3 : 2 * R + 1 ≤ 3 * R := by omega
    calc (2 * R + 1) ^ 2 ≤ (3 * R) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = 9 * (R * R) := by ring
      _ ≤ 9 * (d / 18) := Nat.mul_le_mul_left 9 hRsq
      _ ≤ d / 2 := by omega
  have hsub : d / 2 ≤ d - (2 * R + 1) ^ 2 := by omega
  have hR_lb : d < 18 * (R + 1) ^ 2 := by
    have hlt : d / 18 < (R + 1) * (R + 1) := Nat.lt_succ_sqrt (d / 18)
    have : (R + 1) ^ 2 = (R + 1) * (R + 1) := sq (R + 1)
    omega
  have hR_real : Real.sqrt (d : ℝ) / 9 ≤ (R : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9)]
    have hle : (d : ℝ) ≤ (9 * (R : ℝ)) ^ 2 := by
      have h2 : R + 1 ≤ 2 * R := by omega
      have hnat : d ≤ 81 * R ^ 2 := by
        calc d ≤ 18 * (R + 1) ^ 2 := Nat.le_of_lt hR_lb
          _ ≤ 18 * (2 * R) ^ 2 := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left h2 2)
          _ = 72 * R ^ 2 := by ring
          _ ≤ 81 * R ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hcast : (d : ℝ) ≤ (81 : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((9 * (R : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 9 * (R : ℝ) := Real.sqrt_sq (by positivity)
      _ = (R : ℝ) * 9 := by ring
  have hnat_bd : R * (d / 2) ≤ ∑ Δ' ∈ S, gridDist Δ Δ' :=
    (Nat.mul_le_mul_left R hsub).trans (sum_gridDist_ge_radius Δ S R)
  have hcast_bd : (R : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hnat_bd
    simpa [Nat.cast_mul, Nat.cast_sum] using this
  have hd_half : (d : ℝ) / 2 - 1 / 2 ≤ ((d / 2 : ℕ) : ℝ) := by
    have hmod : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
    have hrem : d % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt d (by omega))
    have hcast : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hmod
    have hrem_r : ((d % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hrem
    linarith
  -- Even cleaner: `d - (2R + 1)^2 ≥ d - d/2 = (d + 1)/2 ≥ d/2` in `ℝ`!
  have hsub_real : (d : ℝ) / 2 ≤ ((d - (2 * R + 1) ^ 2 : ℕ) : ℝ) := by
    have h1 : (2 * R + 1) ^ 2 ≤ d := by omega
    rw [Nat.cast_sub h1]
    have h2 : (((2 * R + 1) ^ 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
      have hnat : 2 * (2 * R + 1) ^ 2 ≤ d := by omega
      have hcast : (2 : ℝ) * (((2 * R + 1) ^ 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hrad_real : (R : ℝ) * ((d - (2 * R + 1) ^ 2 : ℕ) : ℝ) ≤ ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (sum_gridDist_ge_radius Δ S R)
    simpa [Nat.cast_mul, Nat.cast_sum] using this
  calc ((d : ℝ) * Real.sqrt (d : ℝ)) / 18
      = (Real.sqrt (d : ℝ) / 9) * ((d : ℝ) / 2) := by ring
    _ ≤ (R : ℝ) * ((d - (2 * R + 1) ^ 2 : ℕ) : ℝ) :=
        mul_le_mul hR_real hsub_real (by positivity) (Nat.cast_nonneg R)
    _ ≤ ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ) := hrad_real

/-- Elementary cubic lower bound `u ^ 3 / 6 ≤ exp u` for `0 ≤ u`. -/
theorem pow_three_div_six_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add] at h
  norm_num at h
  have h1 : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
  linarith

/-- Explicit constant bounding `(C * d)^(4 * d) * exp (-c * ∑ gridDist)` uniformly over all `d, S, Δ`. -/
def degCrushConst (C c : ℝ) : ℝ :=
  let D₀ : ℕ := max 18 (Nat.ceil ((6 * C * (72 / c) ^ 3) ^ 2))
  (C * (D₀ : ℝ)) ^ (4 * D₀)

theorem one_le_degCrushConst {C c : ℝ} (hC : 1 ≤ C) : 1 ≤ degCrushConst C c := by
  unfold degCrushConst
  set D₀ : ℕ := max 18 (Nat.ceil ((6 * C * (72 / c) ^ 3) ^ 2))
  have hD : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 18) (le_max_left 18 _)
  have h1 : (1 : ℝ) ≤ C * (D₀ : ℝ) := by nlinarith
  exact one_le_pow₀ h1

/-- **Factorial Degree-Crushing Inequality (`deg_pow_mul_exp_sum_gridDist_le`):**
for any `C ≥ 1`, `c > 0`, `Δ ∈ ℤ × ℤ`, and finite set `S : Finset (ℤ × ℤ)`,
`(C * S.card) ^ (4 * S.card) * exp (-c * ∑ Δ' ∈ S, gridDist Δ Δ') ≤ degCrushConst C c`. -/
theorem deg_pow_mul_exp_sum_gridDist_le {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (Δ : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    (C * (S.card : ℝ)) ^ (4 * S.card) *
        Real.exp (-c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ)) ≤ degCrushConst C c := by
  set d : ℕ := S.card
  set D₀ : ℕ := max 18 (Nat.ceil ((6 * C * (72 / c) ^ 3) ^ 2))
  by_cases hd : d ≤ D₀
  · have hexp_le : Real.exp (-c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hpow_le : (C * (d : ℝ)) ^ (4 * d) ≤ (C * (D₀ : ℝ)) ^ (4 * D₀) := by
      have hD1 : (1 : ℝ) ≤ C * (D₀ : ℝ) := by
        have : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 18) (le_max_left 18 _)
        nlinarith
      calc (C * (d : ℝ)) ^ (4 * d)
          ≤ (C * (D₀ : ℝ)) ^ (4 * d) :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by linarith)) _
        _ ≤ (C * (D₀ : ℝ)) ^ (4 * D₀) := pow_le_pow_right₀ hD1 (by omega)
    calc (C * (d : ℝ)) ^ (4 * d) * Real.exp (-c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ))
        ≤ (C * (d : ℝ)) ^ (4 * d) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (C * (d : ℝ)) ^ (4 * d) := mul_one _
      _ ≤ degCrushConst C c := hpow_le
  · push Not at hd
    have hd18 : 18 ≤ d := le_trans (le_max_left _ _) hd.le
    have hsqrt_ge : 6 * C * (72 / c) ^ 3 ≤ Real.sqrt (d : ℝ) := by
      have hceil : (6 * C * (72 / c) ^ 3) ^ 2 ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 18 _).trans hd.le)
      calc 6 * C * (72 / c) ^ 3
          = Real.sqrt ((6 * C * (72 / c) ^ 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hceil
    set u : ℝ := (c / 72) * Real.sqrt (d : ℝ)
    have hu : 0 ≤ u := by positivity
    have hCd_le_exp : C * (d : ℝ) ≤ Real.exp u := by
      have hcub := pow_three_div_six_le_exp hu
      have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      have h1 : C * (d : ℝ) ≤ u ^ 3 / 6 := by
        have hpos : (0 : ℝ) < (c / 72) ^ 3 := by positivity
        have hmul : 6 * C ≤ (c / 72) ^ 3 * Real.sqrt (d : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsqrt_ge hpos.le
          have hcancel : (c / 72) ^ 3 * (6 * C * (72 / c) ^ 3) = 6 * C := by
            field_simp [hc.ne']
          linarith
        have hmul_d : 6 * C * (d : ℝ) ≤ (c / 72) ^ 3 * (Real.sqrt (d : ℝ) * (d : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (α := ℝ) d)
          linarith
        have hu3 : u ^ 3 = (c / 72) ^ 3 * (Real.sqrt (d : ℝ) * (d : ℝ)) := by
          dsimp only [u]; rw [mul_pow, show Real.sqrt (d : ℝ) ^ 3 = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) ^ 2 by ring, hsq]
        linarith
      exact h1.trans hcub
    have hpow_exp : (C * (d : ℝ)) ^ (4 * d) ≤ Real.exp ((4 * (d : ℝ)) * u) := by
      calc (C * (d : ℝ)) ^ (4 * d)
          ≤ (Real.exp u) ^ (4 * d) := pow_le_pow_left₀ (by positivity) hCd_le_exp _
        _ = Real.exp (((4 * d : ℕ) : ℝ) * u) := (Real.exp_nat_mul u (4 * d)).symm
        _ = Real.exp ((4 * (d : ℝ)) * u) := by push_cast; rfl
    have hgeom := sum_gridDist_ge_mul_sqrt Δ S hd18
    have h4du : (4 * (d : ℝ)) * u ≤ c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ) := by
      have hEq : (4 * (d : ℝ)) * u = c * (((d : ℝ) * Real.sqrt (d : ℝ)) / 18) := by
        dsimp only [u]; ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hgeom hc.le
    calc (C * (d : ℝ)) ^ (4 * d) * Real.exp (-c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ))
        ≤ Real.exp ((4 * (d : ℝ)) * u) * Real.exp (-c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_exp (Real.exp_pos _).le
      _ = Real.exp ((4 * (d : ℝ)) * u - c * ∑ Δ' ∈ S, (gridDist Δ Δ' : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
      _ ≤ degCrushConst C c := one_le_degCrushConst hC

end

end SymmetryPhysics.QFT2D.Phi42D
