/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DHeatKernelBounds

/-!
# Off-Cell Sum, `L³` Integrability, and Same-Cell Scaled-Bump Bounds on `T²_L`

Builds on `Phi42DHeatKernelBounds` to establish the volume-uniform (`L`-independent) integral and
cell-sum estimates for `unitGreenHeat (L * m) 0`:

1. **Inner half-cell off-diagonal sum (`innerCell`, `unitGreenHeat_innerCell_le`,
   `unitGreenHeat_cell_sum_le`):** proves the sum over all `j ≠ (0, 0)` of the cell suprema of
   `unitGreenHeat (L * m) 0` on `innerCell L (0, 0) × innerCell L j` is bounded by `farCellSumConst m`.
2. **`L³` integrability (`integrableOn_unitGreenHeat_cube`):** proves `(unitGreenHeat mL 0)^3` is
   integrable on `unitSquare ×ˢ unitSquare` for every `mL > 0`.
3. **Same-cell `L^p` (`p = 1, 2, 3`) scaled-bump bounds (`unitGreenHeat_sameCell_L3_bump_le`,
   `unitGreenHeat_sameCell_L2_bump_le`, `unitGreenHeat_sameCell_L1_bump_le`):** proves
   `L`-independent `O(ε^{-1/6})` bounds for nonnegative normalized bumps supported in
   `[1/(4L), 3/(4L)]²` with supremum `≤ B / ε²`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. Inner Half-Cell Off-Diagonal Sum Bound -/

/-- Inner half-cell `[(a + 1/4)/L, (a + 3/4)/L] × [(b + 1/4)/L, (b + 3/4)/L]` on `[0, 1]²`. -/
def innerCell (L : ℕ) (j : Fin L × Fin L) : Set (ℝ × ℝ) :=
  Set.Icc (((j.1 : ℝ) + 1 / 4) / (L : ℝ)) (((j.1 : ℝ) + 3 / 4) / (L : ℝ)) ×ˢ
  Set.Icc (((j.2 : ℝ) + 1 / 4) / (L : ℝ)) (((j.2 : ℝ) + 3 / 4) / (L : ℝ))

/-- Explicit `L`-independent off-cell sum constant at mass `m > 0`. -/
def farCellSumConst (m : ℝ) : ℝ := farExpConst m * (2 / (1 - Real.exp (-m / 16))) ^ 2

theorem farCellSumConst_pos {m : ℝ} (hm : 0 < m) : 0 < farCellSumConst m := by
  unfold farCellSumConst
  have hlt : Real.exp (-m / 16) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (farExpConst_pos hm) (sq_pos_of_pos (div_pos two_pos (by linarith)))

theorem innerCell_subset_unitSquare {L : ℕ} (hL : 1 ≤ L) (j : Fin L × Fin L) :
    innerCell L j ⊆ unitSquare := fun x hx => by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hj1 : (j.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.1.isLt
  have hj2 : (j.2 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.2.isLt
  refine ⟨⟨le_trans (by positivity) hx.1.1, hx.1.2.trans ((div_le_one hLpos).mpr (by linarith))⟩,
    ⟨le_trans (by positivity) hx.2.1, hx.2.2.trans ((div_le_one hLpos).mpr (by linarith))⟩⟩

private lemma innerCell_axis_dist {L : ℕ} (hL : 1 ≤ L) (a : Fin L) {u v : ℝ}
    (hu : u ∈ Set.Icc ((1 / 4 : ℝ) / (L : ℝ)) ((3 / 4 : ℝ) / (L : ℝ)))
    (hv : v ∈ Set.Icc (((a : ℝ) + 1 / 4) / (L : ℝ)) (((a : ℝ) + 3 / 4) / (L : ℝ))) :
    ((min (a : ℕ) (L - (a : ℕ)) : ℕ) : ℝ) / 2 ≤ (L : ℝ) * torusDist1D (u - v) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  by_cases ha : (a : ℕ) = 0
  · simp [ha, mul_nonneg hLpos.le (torusDist1D_nonneg _)]
  · set δ : ℕ := min (a : ℕ) (L - (a : ℕ))
    have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (show 1 ≤ δ by omega)
    have hdiff : |(L : ℝ) * (v - u) - (a : ℝ)| ≤ 1 / 2 := by
      have hu1 := (div_le_iff₀ hLpos).mp hu.1; have hu2 := (le_div_iff₀ hLpos).mp hu.2
      have hv1 := (div_le_iff₀ hLpos).mp hv.1; have hv2 := (le_div_iff₀ hLpos).mp hv.2
      rw [abs_le]; constructor <;> linarith
    have hn : ∀ n : ℤ, (δ : ℝ) ≤ |(a : ℝ) - (n : ℝ) * (L : ℝ)| := fun n => by
      have hi : (δ : ℤ) ≤ |(a : ℤ) - n * (L : ℤ)| := by
        have hδa : δ ≤ (a : ℕ) := min_le_left _ _; have hδL : δ ≤ L - (a : ℕ) := min_le_right _ _; have haL := a.isLt
        rcases lt_trichotomy n 0 with hn0 | rfl | hn0
        · rw [abs_of_nonneg (by nlinarith)]; nlinarith
        · simp; omega
        · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ n by omega) with rfl | hn2
          · rw [one_mul, abs_of_nonpos (by omega)]; omega
          · rw [abs_of_nonpos (by nlinarith)]; nlinarith
      exact_mod_cast hi
    unfold torusDist1D
    rw [abs_sub_comm (u - v), ← abs_of_pos hLpos, ← abs_mul]
    have htri := abs_add_le ((L : ℝ) * ((round (u - v) : ℝ) - (u - v))) (-((L : ℝ) * (v - u) - (a : ℝ)))
    rw [abs_neg, show (L : ℝ) * ((round (u - v) : ℝ) - (u - v)) + -((L : ℝ) * (v - u) - (a : ℝ)) =
        (a : ℝ) - ((-(round (u - v)) : ℤ) : ℝ) * (L : ℝ) by push_cast; ring] at htri
    linarith [hn (-(round (u - v)))]

/-- Pointwise off-cell bound for `x ∈ innerCell L (0, 0)` and `y ∈ innerCell L j` (`j ≠ (0, 0)`). -/
theorem unitGreenHeat_innerCell_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    {j : Fin L × Fin L} (hj : j ≠ (⟨0, hL⟩, ⟨0, hL⟩))
    {x y : ℝ × ℝ} (hx : x ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩)) (hy : y ∈ innerCell L j) :
    unitGreenHeat ((L : ℝ) * m) 0 x y ≤
      farExpConst m *
        Real.exp (-m * ((min (j.1 : ℕ) (L - (j.1 : ℕ)) : ℕ) : ℝ) / 16) *
        Real.exp (-m * ((min (j.2 : ℕ) (L - (j.2 : ℕ)) : ℕ) : ℝ) / 16) := by
  set δ₁ : ℕ := min (j.1 : ℕ) (L - (j.1 : ℕ))
  set δ₂ : ℕ := min (j.2 : ℕ) (L - (j.2 : ℕ))
  have h1 : (δ₁ : ℝ) / 2 ≤ (L : ℝ) * torusDist1D (x.1 - y.1) := innerCell_axis_dist hL j.1 (by simpa [innerCell] using hx.1) hy.1
  have h2 : (δ₂ : ℝ) / 2 ≤ (L : ℝ) * torusDist1D (x.2 - y.2) := innerCell_axis_dist hL j.2 (by simpa [innerCell] using hx.2) hy.2
  have hδ_ne : 1 ≤ δ₁ ∨ 1 ≤ δ₂ := by
    by_contra h; push Not at h
    exact hj (Prod.ext (Fin.ext (by change (j.1 : ℕ) = 0; have := j.1.isLt; dsimp only [δ₁] at h; omega))
      (Fin.ext (by change (j.2 : ℕ) = 0; have := j.2.isLt; dsimp only [δ₂] at h; omega)))
  have hd_half : 1 / 2 ≤ physTorusDist L x y := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (physTorusDist L x y) ^ 2 := by
      rw [physTorusDist_sq]
      rcases hδ_ne with h | h
      · have : (1 : ℝ) ≤ (δ₁ : ℝ) := by exact_mod_cast h
        nlinarith [sq_nonneg ((L : ℝ) * torusDist1D (x.2 - y.2))]
      · have : (1 : ℝ) ≤ (δ₂ : ℝ) := by exact_mod_cast h
        nlinarith [sq_nonneg ((L : ℝ) * torusDist1D (x.1 - y.1))]
    nlinarith [physTorusDist_nonneg L x y]
  have hd_l1 : ((δ₁ : ℝ) + (δ₂ : ℝ)) / 4 ≤ physTorusDist L x y := by
    have hsq : (((δ₁ : ℝ) + (δ₂ : ℝ)) / 4) ^ 2 ≤ (physTorusDist L x y) ^ 2 := by
      rw [physTorusDist_sq]
      have h1sq := sq_le_sq' (by linarith [show (0 : ℝ) ≤ (δ₁ : ℝ) by positivity]) h1
      have h2sq := sq_le_sq' (by linarith [show (0 : ℝ) ≤ (δ₂ : ℝ) by positivity]) h2
      nlinarith [sq_nonneg ((δ₁ : ℝ) - (δ₂ : ℝ))]
    nlinarith [physTorusDist_nonneg L x y]
  calc unitGreenHeat ((L : ℝ) * m) 0 x y ≤ farExpConst m * Real.exp (-m * physTorusDist L x y / 4) := unitGreenHeat_off_cell_exp_le hL hm x y hd_half
    _ ≤ farExpConst m * Real.exp (-m * (((δ₁ : ℝ) + (δ₂ : ℝ)) / 4) / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (farExpConst_pos hm).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Volume-uniform off-cell sum bound:** the sum over all `j ≠ (0, 0)` of the cell suprema of
`unitGreenHeat (L * m) 0` on `innerCell L (0, 0) × innerCell L j` is bounded by `farCellSumConst m`. -/
theorem unitGreenHeat_cell_sum_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m) :
    ∑ j ∈ (Finset.univ : Finset (Fin L × Fin L)).erase (⟨0, hL⟩, ⟨0, hL⟩),
      sSup ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat ((L : ℝ) * m) 0 p.1 p.2) ''
        (innerCell L (⟨0, hL⟩, ⟨0, hL⟩) ×ˢ innerCell L j)) ≤ farCellSumConst m := by
  let w : Fin L → ℝ := fun a => Real.exp (-m * ((min (a : ℕ) (L - (a : ℕ)) : ℕ) : ℝ) / 16)
  have hcell_le : ∀ j ∈ (Finset.univ : Finset (Fin L × Fin L)).erase (⟨0, hL⟩, ⟨0, hL⟩),
      sSup ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat ((L : ℝ) * m) 0 p.1 p.2) ''
        (innerCell L (⟨0, hL⟩, ⟨0, hL⟩) ×ˢ innerCell L j)) ≤ farExpConst m * w j.1 * w j.2 := fun j hj => by
    have hne : j ≠ (⟨0, hL⟩, ⟨0, hL⟩) := (Finset.mem_erase.mp hj).1
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hnonemp : ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat ((L : ℝ) * m) 0 p.1 p.2) ''
        (innerCell L (⟨0, hL⟩, ⟨0, hL⟩) ×ˢ innerCell L j)).Nonempty := by
      refine ⟨_, ⟨(((1 / 2 : ℝ) / L, (1 / 2 : ℝ) / L), (((j.1 : ℝ) + 1 / 2) / L, ((j.2 : ℝ) + 1 / 2) / L)), ?_, rfl⟩⟩
      simp only [Set.mem_prod, innerCell, Nat.cast_zero, zero_add, Set.mem_Icc]
      exact ⟨⟨⟨div_le_div_of_nonneg_right (by norm_num) hLpos.le, div_le_div_of_nonneg_right (by norm_num) hLpos.le⟩,
              ⟨div_le_div_of_nonneg_right (by norm_num) hLpos.le, div_le_div_of_nonneg_right (by norm_num) hLpos.le⟩⟩,
             ⟨⟨div_le_div_of_nonneg_right (by linarith) hLpos.le, div_le_div_of_nonneg_right (by linarith) hLpos.le⟩,
              ⟨div_le_div_of_nonneg_right (by linarith) hLpos.le, div_le_div_of_nonneg_right (by linarith) hLpos.le⟩⟩⟩
    exact csSup_le hnonemp fun _ ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ => h ▸ unitGreenHeat_innerCell_le hL hm hne hx hy
  have h1d : ∑ a : Fin L, w a ≤ 2 / (1 - Real.exp (-m / 16)) := by
    let r : ℝ := Real.exp (-m / 16); have hr0 : 0 ≤ r := (Real.exp_pos _).le; have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsplit : ∑ a : Fin L, w a ≤ ∑ a : Fin L, (r ^ (a : ℕ) + r ^ (L - (a : ℕ))) := Finset.sum_le_sum fun a _ => by
      have hw : w a = r ^ (min (a : ℕ) (L - (a : ℕ))) := by dsimp [w, r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hw]; rcases le_total (a : ℕ) (L - (a : ℕ)) with h | h
      · rw [min_eq_left h]; linarith [pow_nonneg hr0 (L - (a : ℕ))]
      · rw [min_eq_right h]; linarith [pow_nonneg hr0 (a : ℕ)]
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := fun n => by
      rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
        field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']; ring, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith [pow_nonneg hr0 n])
    have hs1 : ∑ a : Fin L, r ^ (a : ℕ) ≤ (1 - r)⁻¹ := by rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k)]; exact hgeom L
    have hs2 : ∑ a : Fin L, r ^ (L - (a : ℕ)) ≤ (1 - r)⁻¹ :=
      calc ∑ a : Fin L, r ^ (L - (a : ℕ)) = ∑ k ∈ Finset.univ.image (fun a : Fin L => L - (a : ℕ)), r ^ k :=
            (Finset.sum_image (fun a _ b _ h => Fin.ext (by have := a.isLt; have := b.isLt; omega))).symm
        _ ≤ ∑ k ∈ Finset.range (L + 1), r ^ k := Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (by omega)) (fun _ _ _ => pow_nonneg hr0 _)
        _ ≤ (1 - r)⁻¹ := hgeom (L + 1)
    rw [Finset.sum_add_distrib] at hsplit; rw [div_eq_mul_inv]; linarith
  have hwnn : (0 : ℝ) ≤ ∑ a : Fin L, w a := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  calc ∑ j ∈ (Finset.univ : Finset (Fin L × Fin L)).erase (⟨0, hL⟩, ⟨0, hL⟩),
          sSup ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat ((L : ℝ) * m) 0 p.1 p.2) ''
            (innerCell L (⟨0, hL⟩, ⟨0, hL⟩) ×ˢ innerCell L j))
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin L × Fin L)).erase (⟨0, hL⟩, ⟨0, hL⟩), farExpConst m * w j.1 * w j.2 :=
        Finset.sum_le_sum hcell_le
    _ ≤ ∑ j : Fin L × Fin L, farExpConst m * w j.1 * w j.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun j _ _ => mul_nonneg (mul_nonneg (farExpConst_pos hm).le (Real.exp_pos _).le) (Real.exp_pos _).le)
    _ = farExpConst m * (∑ a : Fin L, w a) ^ 2 := by
        rw [sq, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ farCellSumConst m := by
        unfold farCellSumConst
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) h1d) (farExpConst_pos hm).le

/-! ### 2. `L³` Integrability on `unitSquare × unitSquare` -/

private lemma integral_Icc_abs_sub_rpow_neg_half (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => |t - c| ^ (-(1 : ℝ) / 2)) (Set.Icc (c - r) (c + r)) volume ∧
      ∫ t in Set.Icc (c - r) (c + r), |t - c| ^ (-(1 : ℝ) / 2) = 4 * Real.sqrt r := by
  have h0r : IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 : ℝ) / 2)) volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2)).congr_ae
      ((ae_restrict_mem measurableSet_uIoc).mono fun u hu => by
        rw [Set.uIoc_of_le hr.le] at hu; dsimp only; rw [abs_of_pos hu.1])
  have hr0 : IntervalIntegrable (fun u : ℝ => |u| ^ (-(1 : ℝ) / 2)) volume (-r) 0 := by
    have h := h0r.comp_sub_left 0
    simpa [sub_zero, zero_sub, abs_neg] using h.symm
  have hcr : IntervalIntegrable (fun t : ℝ => |t - c| ^ (-(1 : ℝ) / 2)) volume (c - r) (c + r) := by
    have h := (hr0.trans h0r).comp_sub_right c
    rwa [show -r + c = c - r by ring, show r + c = c + r by ring] at h
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hcr, ?_⟩
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c - r ≤ c + r),
    intervalIntegral.integral_comp_sub_right (fun u : ℝ => |u| ^ (-(1 : ℝ) / 2)) c,
    show c - r - c = -r by ring, show c + r - c = r by ring,
    ← intervalIntegral.integral_add_adjacent_intervals hr0 h0r]
  have hv1 : ∫ u in (0 : ℝ)..r, |u| ^ (-(1 : ℝ) / 2) = 2 * Real.sqrt r := by
    have hcongr : ∫ u in (0 : ℝ)..r, |u| ^ (-(1 : ℝ) / 2) = ∫ u in (0 : ℝ)..r, u ^ (-(1 : ℝ) / 2) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => by
        rw [Set.uIoc_of_le hr.le] at hu; rw [abs_of_pos hu.1])
    rw [hcongr, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
      show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
  have hv2 : ∫ u in (-r)..(0 : ℝ), |u| ^ (-(1 : ℝ) / 2) = 2 * Real.sqrt r := by
    have hneg := intervalIntegral.integral_comp_neg (a := -r) (b := 0) (f := fun u : ℝ => |u| ^ (-(1 : ℝ) / 2))
    simp only [abs_neg, neg_neg, neg_zero] at hneg; rw [hneg, hv1]
  linarith

/-- `L³` integrability of `unitGreenHeat mL 0` on `unitSquare × unitSquare` for every `mL > 0`. -/
theorem integrableOn_unitGreenHeat_cube {mL : ℝ} (hmL : 0 < mL) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (unitGreenHeat mL 0 p.1 p.2) ^ 3)
      (unitSquare ×ˢ unitSquare) volume := by
  have hshift_int : ∀ c : ℝ, IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |p.1.1 - p.2.1 - c| ^ (-(1 : ℝ) / 2))
      (unitSquare ×ˢ unitSquare) volume := fun c => by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |p.1.1 - p.2.1 - c| ^ (-(1 : ℝ) / 2))
        ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) :=
      ((((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).sub measurable_const).abs.pow_const _).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have h1d := (integral_Icc_abs_sub_rpow_neg_half (x.1 - c) (r := |x.1 - c| + 2) (by positivity)).1.mono_set
        (fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => by constructor <;> linarith [abs_nonneg (x.1 - c), le_abs_self (x.1 - c), neg_abs_le (x.1 - c), ht.1, ht.2])
      have h1d' : Integrable (fun y₁ : ℝ => |x.1 - y₁ - c| ^ (-(1 : ℝ) / 2)) (volume.restrict (Set.Icc 0 1)) :=
        h1d.congr (Eventually.of_forall fun y₁ => by dsimp only; rw [show x.1 - y₁ - c = -(y₁ - (x.1 - c)) by ring, abs_neg])
      simpa using h1d'.mul_prod (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    · refine (integrableOn_const (C := 4 * Real.sqrt (|c| + 2)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hmeas.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnorm : (fun y : ℝ × ℝ => ‖|x.1 - y.1 - c| ^ (-(1 : ℝ) / 2)‖) = fun y => |y.1 - (x.1 - c)| ^ (-(1 : ℝ) / 2) :=
        funext fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          show x.1 - y.1 - c = -(y.1 - (x.1 - c)) by ring, abs_neg]
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc ((x.1 - c) - (|c| + 2)) ((x.1 - c) + (|c| + 2)) :=
        fun t ht => ⟨by linarith [le_abs_self c, neg_abs_le c, hx.1.1, hx.1.2, ht.1],
          by linarith [le_abs_self c, neg_abs_le c, hx.1.1, hx.1.2, ht.2]⟩
      have hI := integral_Icc_abs_sub_rpow_neg_half (x.1 - c) (r := |c| + 2) (by positivity)
      rw [hnorm, integral_unitSquare_eq (by
        rw [IntegrableOn, unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
        simpa using (hI.1.mono_set hsub).mul_prod (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))]
      simp_rw [intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact (setIntegral_mono_set hI.1 (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hsub)).trans_eq hI.2
  have hdom : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      4 * (shortDistConst mL) ^ 3 * (|p.1.1 - p.2.1 - 0| ^ (-(1 : ℝ) / 2) + |p.1.1 - p.2.1 - 1| ^ (-(1 : ℝ) / 2) +
        |p.1.1 - p.2.1 - (-1)| ^ (-(1 : ℝ) / 2)) + 4 * (wrapConst mL) ^ 3) (unitSquare ×ˢ unitSquare) volume :=
    ((((hshift_int 0).add (hshift_int 1)).add (hshift_int (-1))).const_mul (4 * (shortDistConst mL) ^ 3)).add
      (integrableOn_const (C := 4 * (wrapConst mL) ^ 3) (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp))
  refine hdom.mono' ((measurable_unitGreenHeat_zero mL).pow_const 3).aestronglyMeasurable ?_
  have hdiag_ae : ∀ c : ℝ, ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ), p.1.1 - p.2.1 ≠ c := fun c => by
    rw [ae_iff]; simp only [not_not]; rw [Measure.volume_eq_prod]
    have hmeas_s : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.2.1 = c} :=
      measurableSet_eq_fun ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)) measurable_const
    rw [Measure.prod_apply hmeas_s]
    have hz : ∀ x : ℝ × ℝ, volume {a : ℝ × ℝ | x.1 - a.1 = c} = 0 := fun x => by
      rw [show {a : ℝ × ℝ | x.1 - a.1 = c} = {x.1 - c} ×ˢ Set.univ by
        ext ⟨y₁, y₂⟩; simp only [Set.mem_ofPred, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]; constructor <;> intro h <;> linarith,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    simp_rw [show ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.2.1 = c} = {a : ℝ × ℝ | x.1 - a.1 = c} from fun _ => rfl, hz]; simp
  filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare),
    ae_restrict_of_ae (hdiag_ae 0), ae_restrict_of_ae (hdiag_ae 1), ae_restrict_of_ae (hdiag_ae (-1))] with p hp h0 h1 hm1
  have hu_bd : |p.1.1 - p.2.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1.1, hp.2.1.2], by linarith [hp.1.1.2, hp.2.1.1]⟩
  have hround : round (p.1.1 - p.2.1) = 0 ∨ round (p.1.1 - p.2.1) = 1 ∨ round (p.1.1 - p.2.1) = -1 := by
    have habs : |(round (p.1.1 - p.2.1) : ℝ)| ≤ 3 / 2 := by
      have h2' := abs_add_le (p.1.1 - p.2.1) (-((p.1.1 - p.2.1) - (round (p.1.1 - p.2.1) : ℝ)))
      rw [abs_neg, show p.1.1 - p.2.1 + -((p.1.1 - p.2.1) - (round (p.1.1 - p.2.1) : ℝ)) = (round (p.1.1 - p.2.1) : ℝ) by ring] at h2'
      linarith [abs_sub_round (p.1.1 - p.2.1)]
    have hi : |round (p.1.1 - p.2.1)| < 2 := by by_contra hc; push Not at hc; linarith [show (2 : ℝ) ≤ |(round (p.1.1 - p.2.1) : ℝ)| by exact_mod_cast hc]
    rcases abs_lt.mp hi with ⟨ha, hb⟩; omega
  have htd_pos : 0 < torusDist1D (p.1.1 - p.2.1) := by
    unfold torusDist1D; rcases hround with hr | hr | hr <;> rw [hr]
    · simpa using abs_pos.mpr h0
    · simp only [Int.cast_one]; exact abs_pos.mpr (sub_ne_zero.mpr h1)
    · simp only [Int.cast_neg, Int.cast_one]; exact abs_pos.mpr (sub_ne_zero.mpr hm1)
  have hd_ge : torusDist1D (p.1.1 - p.2.1) ≤ physTorusDist 1 p.1 p.2 := by
    unfold physTorusDist; rw [Nat.cast_one, one_mul]
    conv_lhs => rw [← Real.sqrt_sq (torusDist1D_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (torusDist1D (p.1.2 - p.2.2))])
  have hG := unitGreenHeat_short_dist_le (L := 1) le_rfl hmL p.1 p.2 (lt_of_lt_of_le htd_pos hd_ge)
  rw [Nat.cast_one, one_mul] at hG
  have hcube : (unitGreenHeat mL 0 p.1 p.2) ^ 3 ≤
      4 * (shortDistConst mL) ^ 3 * (torusDist1D (p.1.1 - p.2.1)) ^ (-(1 : ℝ) / 2) + 4 * (wrapConst mL) ^ 3 := by
    have hpow_le := Real.rpow_le_rpow_of_nonpos htd_pos hd_ge (by norm_num : -(1 : ℝ) / 6 ≤ 0)
    have hG' : unitGreenHeat mL 0 p.1 p.2 ≤ shortDistConst mL * (torusDist1D (p.1.1 - p.2.1)) ^ (-(1 : ℝ) / 6) + wrapConst mL :=
      hG.trans (by gcongr; exact (shortDistConst_pos hmL).le)
    have hab : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := fun a b ha hb => by nlinarith [sq_nonneg (a - b)]
    have hpow3 : ((torusDist1D (p.1.1 - p.2.1)) ^ (-(1 : ℝ) / 6)) ^ 3 = (torusDist1D (p.1.1 - p.2.1)) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul htd_pos.le]; norm_num
    exact (pow_le_pow_left₀ (unitGreenHeat_nonneg _ _ _ _) hG' 3).trans
      ((hab _ _ (mul_nonneg (shortDistConst_pos hmL).le (Real.rpow_nonneg htd_pos.le _)) (wrapConst_pos hmL).le).trans_eq (by rw [mul_pow, hpow3]; ring))
  have htd_sum : (torusDist1D (p.1.1 - p.2.1)) ^ (-(1 : ℝ) / 2) ≤
      |p.1.1 - p.2.1 - 0| ^ (-(1 : ℝ) / 2) + |p.1.1 - p.2.1 - 1| ^ (-(1 : ℝ) / 2) + |p.1.1 - p.2.1 - (-1)| ^ (-(1 : ℝ) / 2) := by
    have hnn : ∀ c : ℝ, 0 ≤ |p.1.1 - p.2.1 - c| ^ (-(1 : ℝ) / 2) := fun _ => Real.rpow_nonneg (abs_nonneg _) _
    unfold torusDist1D; rcases hround with hr | hr | hr <;> rw [hr] <;> simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] <;> linarith [hnn 0, hnn 1, hnn (-1)]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3)]
  have hmul := mul_le_mul_of_nonneg_left htd_sum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg (shortDistConst_pos hmL).le 3)); linarith

/-! ### 3. Volume-Uniform Same-Cell `L^p` (`p = 1, 2, 3`) Bounds for Scaled Bumps -/

/-- Explicit `L`-independent same-cell bump constant at mass `m > 0` and bump supremum `B ≥ 0`. -/
def diagBumpConst (m B : ℝ) : ℝ :=
  (4 * (shortDistConst m) ^ 3 * (1 + 8 * B) + 4 * (wrapConst m) ^ 3) ^ ((1 : ℝ) / 3)

theorem diagBumpConst_pos {m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) : 0 < diagBumpConst m B := by
  unfold diagBumpConst
  exact Real.rpow_pos_of_pos (by have := shortDistConst_pos hm; have := wrapConst_pos hm; positivity) _

private lemma bump_integrable_prod {L : ℕ} (hL : 1 ≤ L) {m B ε : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε0 : 0 < ε)
    {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x) (hu_bd : ∀ x ∈ unitSquare, u x ≤ B / ε ^ 2) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((L : ℝ) ^ 2 * u p.1) * ((L : ℝ) ^ 2 * u p.2)) (unitSquare ×ˢ unitSquare) volume ∧
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((L : ℝ) ^ 2 * u p.1) * ((L : ℝ) ^ 2 * u p.2) * (unitGreenHeat ((L : ℝ) * m) 0 p.1 p.2) ^ 3) (unitSquare ×ˢ unitSquare) volume := by
  have hmL : 0 < (L : ℝ) * m := mul_pos (Nat.cast_pos.mpr hL) hm
  set K : ℝ := (L : ℝ) ^ 2 * (B / ε ^ 2)
  have hK : 0 ≤ K := by positivity
  have hmeas_u : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((L : ℝ) ^ 2 * u p.1) * ((L : ℝ) ^ 2 * u p.2)) :=
    (measurable_const.mul (hu_meas.comp measurable_fst)).mul (measurable_const.mul (hu_meas.comp measurable_snd))
  have hpt : ∀ p ∈ unitSquare ×ˢ unitSquare, ((L : ℝ) ^ 2 * u p.1) * ((L : ℝ) ^ 2 * u p.2) ≤ K ^ 2 := fun p hp => by
    conv_rhs => rw [sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd p.1 hp.1) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hu_bd p.2 hp.2) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (hu_nn _)) hK
  refine ⟨(integrableOn_const (C := K ^ 2) (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp)).mono'
      hmeas_u.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn _)) (mul_nonneg (sq_nonneg _) (hu_nn _)))]
        exact hpt p hp),
    ((integrableOn_unitGreenHeat_cube hmL).const_mul (K ^ 2)).mono'
      (hmeas_u.mul ((measurable_unitGreenHeat_zero ((L : ℝ) * m)).pow_const 3)).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn _))
          (mul_nonneg (sq_nonneg _) (hu_nn _))) (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3))]
        exact mul_le_mul_of_nonneg_right (hpt p hp) (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3))⟩

/-- **Volume-uniform same-cell `L³` bound for scaled bumps:** for `L ≥ 1`, `m > 0`, `B ≥ 0`,
`ε ∈ (0, 1]`, and any nonneg measurable `u` supported in `[1/(4L), 3/(4L)]²` with
`∫_{unitSquare} L² u = 1` and `u ≤ B / ε²`,
`(∫∫ (L² u x)(L² u y) G_{L m, 0}(x, y)³)^{1/3} ≤ diagBumpConst m B * ε^{-1/6}`. -/
theorem unitGreenHeat_sameCell_L3_bump_le {L : ℕ} (hL : 1 ≤ L) {m B ε : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_supp : ∀ x, x ∉ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) → u x = 0)
    (hu_int : ∫ x in unitSquare, (L : ℝ) ^ 2 * u x = 1)
    (hu_bd : ∀ x ∈ unitSquare, u x ≤ B / ε ^ 2) :
    (∫ x in unitSquare, ∫ y in unitSquare,
      ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3) ^ ((1 : ℝ) / 3) ≤
      diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hu_int_on : IntegrableOn (fun y => (L : ℝ) ^ 2 * u y) unitSquare volume :=
    (integrableOn_const (C := (L : ℝ) ^ 2 * (B / ε ^ 2)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (measurable_const.mul hu_meas).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_unitSquare] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hu_nn y))]
          exact mul_le_mul_of_nonneg_left (hu_bd y hy) (sq_nonneg _))
  set M3 : ℝ := (4 * (shortDistConst m) ^ 3 * (1 + 8 * B) + 4 * (wrapConst m) ^ 3) * ε ^ (-(1 : ℝ) / 2)
  have hinner : ∀ x ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩),
      ∫ y in unitSquare, ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3 ≤ M3 := fun x hx => by
    let r : ℝ := ε / (L : ℝ)
    have hr : 0 < r := div_pos hε0 hLpos
    let box : Set (ℝ × ℝ) := Set.Icc (x.1 - r) (x.1 + r) ×ˢ Set.Icc (x.2 - r) (x.2 + r)
    let f_box : ℝ × ℝ → ℝ := box.indicator (fun y => ((L : ℝ) ^ 2 * (B / ε ^ 2)) * ((L : ℝ) * |x.1 - y.1|) ^ (-(1 : ℝ) / 2))
    have hf_rew : f_box = fun y : ℝ × ℝ =>
        ((Set.Icc (x.1 - r) (x.1 + r)).indicator
          (fun t => ((L : ℝ) ^ 2 * (B / ε ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 2)) * |t - x.1| ^ (-(1 : ℝ) / 2)) y.1) *
        ((Set.Icc (x.2 - r) (x.2 + r)).indicator (fun _ => (1 : ℝ)) y.2) := funext fun y => by
      dsimp only [f_box, box]
      by_cases hy1 : y.1 ∈ Set.Icc (x.1 - r) (x.1 + r) <;> by_cases hy2 : y.2 ∈ Set.Icc (x.2 - r) (x.2 + r)
      · simp only [Set.mem_prod, hy1, hy2, and_self, Set.indicator_of_mem, mul_one]
        rw [Real.mul_rpow hLpos.le (abs_nonneg _), abs_sub_comm]; ring
      · simp only [Set.mem_prod, hy1, hy2, and_false, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
      · simp only [Set.mem_prod, hy1, hy2, false_and, not_false_eq_true, Set.indicator_of_notMem, zero_mul]
      · simp only [Set.mem_prod, hy1, hy2, and_self, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
    have hf_box_int : Integrable f_box volume := by
      have h1d' : Integrable (fun y₁ : ℝ => (Set.Icc (x.1 - r) (x.1 + r)).indicator
          (fun t => ((L : ℝ) ^ 2 * (B / ε ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 2)) * |t - x.1| ^ (-(1 : ℝ) / 2)) y₁) volume := by
        rw [integrable_indicator_iff measurableSet_Icc]; exact (integral_Icc_abs_sub_rpow_neg_half x.1 hr).1.const_mul _
      have h2d : Integrable (fun y₂ : ℝ => (Set.Icc (x.2 - r) (x.2 + r)).indicator (fun _ => (1 : ℝ)) y₂) volume := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      rw [hf_rew, Measure.volume_eq_prod]; exact h1d'.mul_prod h2d
    have hf_box_val : ∫ y, f_box y = 8 * B * ε ^ (-(1 : ℝ) / 2) := by
      have h1d := integral_Icc_abs_sub_rpow_neg_half x.1 hr
      rw [hf_rew, Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Icc,
        integral_indicator measurableSet_Icc, integral_const_mul, h1d.2, setIntegral_const, Measure.real_def,
        Real.volume_Icc, show x.2 + r - (x.2 - r) = 2 * r by ring, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, mul_one, Real.sqrt_eq_rpow, show r = ε / (L : ℝ) from rfl, Real.div_rpow hε0.le hLpos.le]
      have hLcomb : (L : ℝ) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 2) * ((L : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (L : ℝ)⁻¹ = 1 := by
        rw [← Real.rpow_neg hLpos.le, ← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_neg_one (L : ℝ),
          ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
      have hεcomb : (ε ^ 2)⁻¹ * ε ^ ((1 : ℝ) / 2) * ε = ε ^ (-(1 : ℝ) / 2) := by
        have h1 : (ε ^ 2)⁻¹ * ε = ε⁻¹ := by field_simp [hε0.ne']
        rw [mul_right_comm, h1, ← Real.rpow_neg_one ε, ← Real.rpow_add hε0]; norm_num
      calc (L : ℝ) ^ 2 * (B / ε ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 2) * (4 * (ε ^ ((1 : ℝ) / 2) / (L : ℝ) ^ ((1 : ℝ) / 2))) * (2 * (ε / (L : ℝ)))
          = 8 * B * ((L : ℝ) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 2) * ((L : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (L : ℝ)⁻¹) *
              ((ε ^ 2)⁻¹ * ε ^ ((1 : ℝ) / 2) * ε) := by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = 8 * B * ε ^ (-(1 : ℝ) / 2) := by rw [hLcomb, hεcomb, mul_one]
    have hdom_a : IntegrableOn (fun y => ((L : ℝ) ^ 2 * u y) * ε ^ (-(1 : ℝ) / 2) + f_box y) unitSquare volume :=
      (hu_int_on.mul_const _).add hf_box_int.integrableOn
    have hdom_int : IntegrableOn (fun y => (4 * (shortDistConst m) ^ 3) * (((L : ℝ) ^ 2 * u y) * ε ^ (-(1 : ℝ) / 2) + f_box y) +
        (4 * (wrapConst m) ^ 3) * ((L : ℝ) ^ 2 * u y)) unitSquare volume := (hdom_a.const_mul _).add (hu_int_on.const_mul _)
    have hz1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ x.1 := by
      rw [ae_iff]; simp only [not_not]
      rw [show {y : ℝ × ℝ | y.1 = x.1} = {x.1} ×ˢ Set.univ by ext ⟨a, b⟩; simp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hae_le : ∀ᵐ y ∂(volume.restrict unitSquare),
        ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3 ≤
          (4 * (shortDistConst m) ^ 3) * (((L : ℝ) ^ 2 * u y) * ε ^ (-(1 : ℝ) / 2) + f_box y) +
          (4 * (wrapConst m) ^ 3) * ((L : ℝ) ^ 2 * u y) := by
      filter_upwards [ae_restrict_mem measurableSet_unitSquare, ae_restrict_of_ae hz1] with y hy hyx
      by_cases hyc : y ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩)
      · have hhalf : ∀ (a b : ℝ), a ∈ Set.Icc ((1 / 4 : ℝ) / (L : ℝ)) ((3 / 4 : ℝ) / (L : ℝ)) →
            b ∈ Set.Icc ((1 / 4 : ℝ) / (L : ℝ)) ((3 / 4 : ℝ) / (L : ℝ)) → |a - b| ≤ 1 / 2 := fun a b ha hb => by
          have ha1 := (div_le_iff₀ hLpos).mp ha.1; have ha2 := (le_div_iff₀ hLpos).mp ha.2
          have hb1 := (div_le_iff₀ hLpos).mp hb.1; have hb2 := (le_div_iff₀ hLpos).mp hb.2
          rw [abs_le]; constructor <;> nlinarith
        have htd1 : torusDist1D (x.1 - y.1) = |x.1 - y.1| := torusDist1D_eq_abs (hhalf _ _ (by simpa [innerCell] using hx.1) (by simpa [innerCell] using hyc.1))
        have htd2 : torusDist1D (x.2 - y.2) = |x.2 - y.2| := torusDist1D_eq_abs (hhalf _ _ (by simpa [innerCell] using hx.2) (by simpa [innerCell] using hyc.2))
        have hd_ge : ∀ (t : ℝ), t = |x.1 - y.1| ∨ t = |x.2 - y.2| → (L : ℝ) * t ≤ physTorusDist L x y := fun t ht => by
          unfold physTorusDist; refine mul_le_mul_of_nonneg_left ?_ hLpos.le
          rcases ht with rfl | rfl
          · rw [htd1]; conv_lhs => rw [← Real.sqrt_sq (abs_nonneg _)]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (torusDist1D (x.2 - y.2))])
          · rw [htd2]; conv_lhs => rw [← Real.sqrt_sq (abs_nonneg _)]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (torusDist1D (x.1 - y.1))])
        have hd_ge1 := hd_ge _ (Or.inl rfl); have hd_ge2 := hd_ge _ (Or.inr rfl)
        have hd_pos : 0 < physTorusDist L x y := lt_of_lt_of_le (mul_pos hLpos (abs_pos.mpr (sub_ne_zero.mpr hyx.symm))) hd_ge1
        have hG3 : (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3 ≤
            4 * (shortDistConst m) ^ 3 * (physTorusDist L x y) ^ (-(1 : ℝ) / 2) + 4 * (wrapConst m) ^ 3 := by
          have hab : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := fun a b ha hb => by nlinarith [sq_nonneg (a - b)]
          have hpow3 : ((physTorusDist L x y) ^ (-(1 : ℝ) / 6)) ^ 3 = (physTorusDist L x y) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hd_pos.le]; norm_num
          exact (pow_le_pow_left₀ (unitGreenHeat_nonneg _ _ _ _) (unitGreenHeat_short_dist_le hL hm x y hd_pos) 3).trans
            ((hab _ _ (mul_nonneg (shortDistConst_pos hm).le (Real.rpow_nonneg hd_pos.le _)) (wrapConst_pos hm).le).trans_eq (by rw [mul_pow, hpow3]; ring))
        have hsing : ((L : ℝ) ^ 2 * u y) * (physTorusDist L x y) ^ (-(1 : ℝ) / 2) ≤ ((L : ℝ) ^ 2 * u y) * ε ^ (-(1 : ℝ) / 2) + f_box y := by
          by_cases hyb : y ∈ box
          · have hfb_ge : ((L : ℝ) ^ 2 * u y) * (physTorusDist L x y) ^ (-(1 : ℝ) / 2) ≤ f_box y := by
              dsimp only [f_box]; rw [Set.indicator_of_mem hyb]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd y hy) (sq_nonneg _))
                (Real.rpow_le_rpow_of_nonpos (mul_pos hLpos (abs_pos.mpr (sub_ne_zero.mpr hyx.symm))) hd_ge1 (by norm_num))
                (Real.rpow_nonneg hd_pos.le _) (by positivity)
            linarith [mul_nonneg (mul_nonneg (sq_nonneg (L : ℝ)) (hu_nn y)) (Real.rpow_nonneg hε0.le (-(1 : ℝ) / 2))]
          · have hd_ge_ε : ε ≤ physTorusDist L x y := by
              have hnot : ¬ (|x.1 - y.1| ≤ r ∧ |x.2 - y.2| ≤ r) := fun ⟨h1, h2⟩ =>
                hyb ⟨⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h1).1]⟩,
                     ⟨by linarith [(abs_le.mp h2).2], by linarith [(abs_le.mp h2).1]⟩⟩
              rw [not_and_or, not_le, not_le] at hnot
              rcases hnot with h1 | h2 <;> [have := (div_lt_iff₀ hLpos).mp h1; have := (div_lt_iff₀ hLpos).mp h2] <;> linarith
            have hf_nn : 0 ≤ f_box y := Set.indicator_nonneg (fun _ _ => by positivity) y
            linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε0 hd_ge_ε (by norm_num : -(1 : ℝ) / 2 ≤ 0))
              (mul_nonneg (sq_nonneg (L : ℝ)) (hu_nn y))]
        have hmul := mul_le_mul_of_nonneg_left hG3 (mul_nonneg (sq_nonneg (L : ℝ)) (hu_nn y)); nlinarith [pow_nonneg (shortDistConst_pos hm).le 3]
      · rw [hu_supp y hyc]; simp only [mul_zero, zero_mul, zero_add, add_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (shortDistConst_pos hm).le 3))
          (Set.indicator_nonneg (fun _ _ => by positivity) y)
    have hlhs_int : IntegrableOn (fun y => ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3) unitSquare volume :=
      hdom_int.mono' ((measurable_const.mul hu_meas).mul (((measurable_unitGreenHeat_zero ((L : ℝ) * m)).comp
        (measurable_const.prodMk measurable_id)).pow_const 3)).aestronglyMeasurable
        (hae_le.mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn y)) (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3))]
          exact hy)
    calc ∫ y in unitSquare, ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3
        ≤ ∫ y in unitSquare, (4 * (shortDistConst m) ^ 3) * (((L : ℝ) ^ 2 * u y) * ε ^ (-(1 : ℝ) / 2) + f_box y) +
            (4 * (wrapConst m) ^ 3) * ((L : ℝ) ^ 2 * u y) := integral_mono_ae hlhs_int hdom_int hae_le
      _ = (4 * (shortDistConst m) ^ 3) * ((∫ y in unitSquare, (L : ℝ) ^ 2 * u y) * ε ^ (-(1 : ℝ) / 2) + ∫ y in unitSquare, f_box y) +
          (4 * (wrapConst m) ^ 3) * (∫ y in unitSquare, (L : ℝ) ^ 2 * u y) := by
            rw [integral_add (hdom_a.const_mul _) (hu_int_on.const_mul _), integral_const_mul, integral_const_mul,
              integral_add (hu_int_on.mul_const _) hf_box_int.integrableOn, integral_mul_const]
      _ ≤ (4 * (shortDistConst m) ^ 3) * (1 * ε ^ (-(1 : ℝ) / 2) + 8 * B * ε ^ (-(1 : ℝ) / 2)) + (4 * (wrapConst m) ^ 3) * 1 := by
            rw [hu_int]
            have hbox_le : ∫ y in unitSquare, f_box y ≤ 8 * B * ε ^ (-(1 : ℝ) / 2) := by
              rw [← hf_box_val]
              exact setIntegral_le_integral hf_box_int (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
            nlinarith [pow_nonneg (shortDistConst_pos hm).le 3]
      _ ≤ M3 := by
            have h1ε : (1 : ℝ) ≤ ε ^ (-(1 : ℝ) / 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by norm_num)
            dsimp only [M3]; nlinarith [pow_nonneg (wrapConst_pos hm).le 3]
  have hprod_int := (bump_integrable_prod hL hm hB hε0 hu_meas hu_nn hu_bd).2
  have houter_int : IntegrableOn (fun x => ∫ y in unitSquare,
      ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3) unitSquare volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_int
    exact hprod_int.integral_prod_left
  have houter : ∫ x in unitSquare, ∫ y in unitSquare,
      ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3 ≤ M3 :=
    calc ∫ x in unitSquare, ∫ y in unitSquare, ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3
        ≤ ∫ x in unitSquare, ((L : ℝ) ^ 2 * u x) * M3 := by
          refine setIntegral_mono_on houter_int (hu_int_on.mul_const M3) measurableSet_unitSquare fun x _ => ?_
          have hpull : (∫ y in unitSquare, ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3) =
              ((L : ℝ) ^ 2 * u x) * ∫ y in unitSquare, ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3 := by
            rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y => by ring)
          rw [hpull]
          by_cases hx : x ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩)
          · exact mul_le_mul_of_nonneg_left (hinner x hx) (mul_nonneg (sq_nonneg _) (hu_nn x))
          · rw [hu_supp x hx]; simp
      _ = M3 := by rw [integral_mul_const, hu_int, one_mul]
  have hrpow := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_unitSquare fun _ _ =>
    setIntegral_nonneg measurableSet_unitSquare fun _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn _)) (mul_nonneg (sq_nonneg _) (hu_nn _)))
        (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3)) houter (by norm_num : (0 : ℝ) ≤ 1 / 3)
  refine hrpow.trans_eq ?_
  dsimp only [M3]; unfold diagBumpConst
  rw [Real.mul_rpow (by have := shortDistConst_pos hm; have := wrapConst_pos hm; positivity) (Real.rpow_nonneg hε0.le _),
    ← Real.rpow_mul hε0.le]; norm_num

private lemma bump_pow_le_of_L3 {L : ℕ} (hL : 1 ≤ L) {m B ε : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_supp : ∀ x, x ∉ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) → u x = 0)
    (hu_int : ∫ x in unitSquare, (L : ℝ) ^ 2 * u x = 1)
    (hu_bd : ∀ x ∈ unitSquare, u x ≤ B / ε ^ 2)
    (p : ℕ) (c₀ c₃ : ℝ) (hc₃ : 0 ≤ c₃)
    (hyoung : ∀ a : ℝ, 0 ≤ a → a ^ p ≤ c₀ + c₃ * a ^ 3) :
    ∫ x in unitSquare, ∫ y in unitSquare,
      ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ p ≤
      c₀ + c₃ * (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ 3 := by
  set M := diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)
  have hI3_le : ∫ x in unitSquare, ∫ y in unitSquare,
      ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3 ≤ M ^ 3 := by
    have hnn : 0 ≤ ∫ x in unitSquare, ∫ y in unitSquare,
        ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 3 :=
      setIntegral_nonneg measurableSet_unitSquare fun _ _ => setIntegral_nonneg measurableSet_unitSquare fun _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn _)) (mul_nonneg (sq_nonneg _) (hu_nn _)))
          (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _)
      (unitGreenHeat_sameCell_L3_bump_le hL hm hB hε0 hε1 hu_meas hu_nn hu_supp hu_int hu_bd) 3
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
    exact hpow
  obtain ⟨hprod_int1, hprod_int3⟩ := bump_integrable_prod hL hm hB hε0 hu_meas hu_nn hu_bd
  have hdom_13 : IntegrableOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      c₀ * (((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2)) +
      c₃ * (((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ 3))
      (unitSquare ×ˢ unitSquare) volume := (hprod_int1.const_mul c₀).add (hprod_int3.const_mul c₃)
  have hpt_le : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), ((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ p ≤
      c₀ * (((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2)) +
      c₃ * (((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ 3) := fun q =>
    (mul_le_mul_of_nonneg_left (hyoung _ (unitGreenHeat_nonneg _ _ _ _))
      (mul_nonneg (mul_nonneg (sq_nonneg (L : ℝ)) (hu_nn q.1)) (mul_nonneg (sq_nonneg (L : ℝ)) (hu_nn q.2)))).trans_eq (by ring)
  have hprod_intp : IntegrableOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ p) (unitSquare ×ˢ unitSquare) volume :=
    hdom_13.mono' (((measurable_const.mul (hu_meas.comp measurable_fst)).mul (measurable_const.mul (hu_meas.comp measurable_snd))).mul
      ((measurable_unitGreenHeat_zero ((L : ℝ) * m)).pow_const p)).aestronglyMeasurable (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn _))
          (mul_nonneg (sq_nonneg _) (hu_nn _))) (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) p))]; exact hpt_le q)
  have hrp := (MeasureTheory.setIntegral_prod (μ := volume) (ν := volume) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ p) (by rwa [← Measure.volume_eq_prod])).symm
  have hr3 := (MeasureTheory.setIntegral_prod (μ := volume) (ν := volume) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ 3) (by rwa [← Measure.volume_eq_prod])).symm
  have hr0 : ∫ q in unitSquare ×ˢ unitSquare, ((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) = 1 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul (f := fun x : ℝ × ℝ => (L : ℝ) ^ 2 * u x) (g := fun y : ℝ × ℝ => (L : ℝ) ^ 2 * u y), hu_int, mul_one]
  rw [← Measure.volume_eq_prod] at hrp hr3; rw [hrp]; rw [hr3] at hI3_le
  calc ∫ q in unitSquare ×ˢ unitSquare, ((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ p
      ≤ ∫ q in unitSquare ×ˢ unitSquare, c₀ * (((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2)) +
          c₃ * (((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ 3) :=
        setIntegral_mono_on hprod_intp hdom_13 (measurableSet_unitSquare.prod measurableSet_unitSquare) fun q _ => hpt_le q
    _ = c₀ * 1 + c₃ * ∫ q in unitSquare ×ˢ unitSquare, ((L : ℝ) ^ 2 * u q.1) * ((L : ℝ) ^ 2 * u q.2) * (unitGreenHeat ((L : ℝ) * m) 0 q.1 q.2) ^ 3 := by
        rw [integral_add (hprod_int1.const_mul c₀) (hprod_int3.const_mul c₃), integral_const_mul, integral_const_mul, hr0]
    _ ≤ c₀ + c₃ * M ^ 3 := by rw [mul_one]; gcongr

/-- **Volume-uniform same-cell `L²` bound for scaled bumps** (via Young's inequality from `L³`). -/
theorem unitGreenHeat_sameCell_L2_bump_le {L : ℕ} (hL : 1 ≤ L) {m B ε : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_supp : ∀ x, x ∉ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) → u x = 0)
    (hu_int : ∫ x in unitSquare, (L : ℝ) ^ 2 * u x = 1) (hu_bd : ∀ x ∈ unitSquare, u x ≤ B / ε ^ 2) :
    (∫ x in unitSquare, ∫ y in unitSquare, ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 2) ^ ((1 : ℝ) / 2) ≤
      diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) := by
  set M := diagBumpConst m B * ε ^ (-(1 : ℝ) / 6); have hM : 0 < M := mul_pos (diagBumpConst_pos hm hB) (Real.rpow_pos_of_pos hε0 _)
  have hI2 := bump_pow_le_of_L3 hL hm hB hε0 hε1 hu_meas hu_nn hu_supp hu_int hu_bd 2 ((1 / 3 : ℝ) * M ^ 2) ((2 / 3 : ℝ) * M⁻¹) (by positivity) fun a ha => by
    have hdiv := div_le_div_of_nonneg_right (show 3 * M * a ^ 2 ≤ M ^ 3 + 2 * a ^ 3 by nlinarith [mul_nonneg (sq_nonneg (a - M)) (show 0 ≤ 2 * a + M by linarith)]) (by positivity : (0 : ℝ) ≤ 3 * M)
    rwa [show 3 * M * a ^ 2 / (3 * M) = a ^ 2 by field_simp [hM.ne'], show (M ^ 3 + 2 * a ^ 3) / (3 * M) = (1 / 3) * M ^ 2 + (2 / 3) * M⁻¹ * a ^ 3 by field_simp [hM.ne']] at hdiv
  rw [show (1 / 3 : ℝ) * M ^ 2 + (2 / 3 : ℝ) * M⁻¹ * M ^ 3 = M ^ 2 by field_simp [hM.ne']; ring] at hI2
  have hnn2 : 0 ≤ ∫ x in unitSquare, ∫ y in unitSquare, ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ 2 :=
    setIntegral_nonneg measurableSet_unitSquare fun _ _ => setIntegral_nonneg measurableSet_unitSquare fun _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn _)) (mul_nonneg (sq_nonneg _) (hu_nn _))) (sq_nonneg _)
  exact (Real.rpow_le_rpow hnn2 hI2 (by norm_num)).trans_eq (by rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]; norm_num)

/-- **Volume-uniform same-cell `L¹` bound for scaled bumps** (via Young's inequality from `L³`). -/
theorem unitGreenHeat_sameCell_L1_bump_le {L : ℕ} (hL : 1 ≤ L) {m B ε : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_supp : ∀ x, x ∉ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) → u x = 0)
    (hu_int : ∫ x in unitSquare, (L : ℝ) ^ 2 * u x = 1) (hu_bd : ∀ x ∈ unitSquare, u x ≤ B / ε ^ 2) :
    ∫ x in unitSquare, ∫ y in unitSquare, ((L : ℝ) ^ 2 * u x) * ((L : ℝ) ^ 2 * u y) * unitGreenHeat ((L : ℝ) * m) 0 x y ≤
      diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) := by
  set M := diagBumpConst m B * ε ^ (-(1 : ℝ) / 6); have hM : 0 < M := mul_pos (diagBumpConst_pos hm hB) (Real.rpow_pos_of_pos hε0 _)
  have hI1 := bump_pow_le_of_L3 hL hm hB hε0 hε1 hu_meas hu_nn hu_supp hu_int hu_bd 1 ((2 / 3 : ℝ) * M) ((1 / 3 : ℝ) * (M ^ 2)⁻¹) (by positivity) fun a ha => by
    have hdiv := div_le_div_of_nonneg_right (show 3 * M ^ 2 * a ≤ 2 * M ^ 3 + a ^ 3 by nlinarith [mul_nonneg (sq_nonneg (a - M)) (show 0 ≤ a + 2 * M by linarith)]) (by positivity : (0 : ℝ) ≤ 3 * M ^ 2)
    rw [show 3 * M ^ 2 * a / (3 * M ^ 2) = a by field_simp [hM.ne'], show (2 * M ^ 3 + a ^ 3) / (3 * M ^ 2) = (2 / 3) * M + (1 / 3) * (M ^ 2)⁻¹ * a ^ 3 by field_simp [hM.ne']] at hdiv
    simpa [pow_one] using hdiv
  rw [show (2 / 3 : ℝ) * M + (1 / 3 : ℝ) * (M ^ 2)⁻¹ * M ^ 3 = M by field_simp [hM.ne']; ring] at hI1
  simpa [pow_one] using hI1

end

end EverythingIsALie.Bridge.Phi42D
