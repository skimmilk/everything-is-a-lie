/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonConditioning
import Mathlib.Analysis.PSeries

/-!
# Quarter-Torus `Q_N` Exact Image Green Function and Uniform-in-`N` `L²` Boundary Deficit Bound

Establishes the exact 4-image reflection Green function formula and the `N`-independent `L²`
boundary-deficit bound on the interior quarter-torus lattice square `Q_N = {1, ..., N/2 - 1}²`
(representing `(0, L/2)² ⊂ T²_L`) for every even `N ≥ 4`:

1. **Exact 4-image reflection formula (`latQuarterTorus_cov_eq`):**
   `C_{Q_N}(i, j) = C_T(i, j) - C_T(i, R₁ j) - C_T(i, R₂ j) + C_T(i, R₁ R₂ j)`.
2. **Uniform-in-`N` `L²` boundary-deficit bound (`latQuarterTorus_deficit_L2_le`):**
   `δ² ∑_{i ∈ Q_N} (C_T(i, i) - C_{Q_N}(i, i))² ≤ latQuarterDeficitBound L m`
   for every `L > 0`, `m > 0`, and every even `N ≥ 4`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-- Interior quarter-torus lattice square `Q_N = {1, ..., N/2 - 1}²` representing `(0, L/2)² ⊂ T²_L`. -/
def latQuarterTorus (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun x => 1 ≤ x.1.1 ∧ x.1.1 < N / 2 ∧ 1 ≤ x.2.1 ∧ x.2.1 < N / 2

/-- Reflection `i ↦ (-i) mod N` on `Fin N`. -/
def negFin (N : ℕ) (i : Fin N) : Fin N :=
  if h : i.1 = 0 then i else ⟨N - i.1, by omega⟩

theorem negFin_val_dvd (N : ℕ) (i : Fin N) : (N : ℤ) ∣ ((negFin N i).1 : ℤ) + (i.1 : ℤ) := by
  unfold negFin; split_ifs with h
  · simp [h]
  · refine ⟨1, ?_⟩; dsimp only; omega

/-- Exact 4-image reflection formula for the quarter-torus Dirichlet Green function (`Even N`, `4 ≤ N`). -/
theorem latQuarterTorus_cov_eq {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0) (i j : ↥(latQuarterTorus N)) :
    let hN : 1 ≤ N := by omega
    let reflX : Fin N × Fin N → Fin N × Fin N := fun x => (negFin N x.1, x.2)
    let reflY : Fin N × Fin N → Fin N × Fin N := fun x => (x.1, negFin N x.2)
    latDirCovMat L m N hN (latQuarterTorus N) i j =
      latCov L m N N i.1 j.1 - latCov L m N N i.1 (reflX j.1) -
        latCov L m N N i.1 (reflY j.1) + latCov L m N N i.1 (reflX (reflY j.1)) := by
  intro hN reflX reflY
  let G : (Fin N × Fin N) → (Fin N × Fin N) → ℝ := fun x y =>
    latCov L m N N x y - latCov L m N N x (reflX y) - latCov L m N N x (reflY y) + latCov L m N N x (reflX (reflY y))
  have hbdry : ∀ y : Fin N × Fin N, ∀ z ∈ latQuarterTorus N,
      (y.1.1 = 0 ∨ y.1.1 = N / 2 ∨ y.2.1 = 0 ∨ y.2.1 = N / 2) → G y z = 0 := fun y z _ hbd => by
    have hreflX_cov : ∀ a b : Fin N × Fin N, latCov L m N N (reflX a) (reflX b) = latCov L m N N a b := fun a b => by
      have hneg1 : ∀ k ∈ latFreq2D N, (negMod1D N k.1, k.2) ∈ latFreq2D N := fun k hk =>
        Finset.mem_product.mpr ⟨negMod1D_mem_latFreq1D (Finset.mem_product.mp hk).1, (Finset.mem_product.mp hk).2⟩
      unfold latCov; rw [latCutoffModes_eq_full]
      refine Finset.sum_nbij (fun k => (negMod1D N k.1, k.2)) (fun _ hk => hneg1 _ hk)
        (fun k₁ hk₁ k₂ hk₂ h => Prod.ext (by
          have := congrArg (negMod1D N) (Prod.mk.inj h).1
          rwa [negMod1D_negMod1D (Finset.mem_product.mp hk₁).1, negMod1D_negMod1D (Finset.mem_product.mp hk₂).1] at this)
          (Prod.mk.inj h).2)
        (fun k hk => ⟨(negMod1D N k.1, k.2), hneg1 _ hk, Prod.ext (negMod1D_negMod1D (Finset.mem_product.mp hk).1) rfl⟩)
        fun k _ => ?_
      have heig : latTorusEig L m N (negMod1D N k.1, k.2) = latTorusEig L m N k := by
        rw [latTorusEig_eq hL.ne', latTorusEig_eq hL.ne']; unfold negMod1D; split_ifs
        · rfl
        · rw [Int.cast_neg, mul_neg, neg_div, Real.sin_neg, neg_sq]
      rw [heig]; congr 1
      obtain ⟨q₁, hq₁⟩ := negMod1D_add_dvd N k.1
      obtain ⟨r₁, hr₁⟩ := negFin_val_dvd N a.1; obtain ⟨s₁, hs₁⟩ := negFin_val_dvd N b.1
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hdiff : latPhase N k (reflX a) - latPhase N k (reflX b) =
          (latPhase N (negMod1D N k.1, k.2) a - latPhase N (negMod1D N k.1, k.2) b) +
            ((k.1 * (r₁ - s₁) - q₁ * ((a.1.1 : ℤ) - (b.1.1 : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hq₁R : (negMod1D N k.1 : ℝ) + (k.1 : ℝ) = (N : ℝ) * (q₁ : ℝ) := by exact_mod_cast hq₁
        have hr₁R : ((negFin N a.1).1 : ℝ) + (a.1.1 : ℝ) = (N : ℝ) * (r₁ : ℝ) := by exact_mod_cast hr₁
        have hs₁R : ((negFin N b.1).1 : ℝ) + (b.1.1 : ℝ) = (N : ℝ) * (s₁ : ℝ) := by exact_mod_cast hs₁
        unfold latPhase; dsimp only [reflX]; push_cast; field_simp [hNne]
        linear_combination (k.1 : ℝ) * hr₁R - (k.1 : ℝ) * hs₁R - ((a.1.1 : ℝ) - (b.1.1 : ℝ)) * hq₁R
      rw [hdiff, Real.cos_add_int_mul_two_pi]
    have hreflY_cov : ∀ a b : Fin N × Fin N, latCov L m N N (reflY a) (reflY b) = latCov L m N N a b := fun a b => by
      have hneg2 : ∀ k ∈ latFreq2D N, (k.1, negMod1D N k.2) ∈ latFreq2D N := fun k hk =>
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp hk).1, negMod1D_mem_latFreq1D (Finset.mem_product.mp hk).2⟩
      unfold latCov; rw [latCutoffModes_eq_full]
      refine Finset.sum_nbij (fun k => (k.1, negMod1D N k.2)) (fun _ hk => hneg2 _ hk)
        (fun k₁ hk₁ k₂ hk₂ h => Prod.ext (Prod.mk.inj h).1 (by
          have := congrArg (negMod1D N) (Prod.mk.inj h).2
          rwa [negMod1D_negMod1D (Finset.mem_product.mp hk₁).2, negMod1D_negMod1D (Finset.mem_product.mp hk₂).2] at this))
        (fun k hk => ⟨(k.1, negMod1D N k.2), hneg2 _ hk, Prod.ext rfl (negMod1D_negMod1D (Finset.mem_product.mp hk).2)⟩)
        fun k _ => ?_
      have heig : latTorusEig L m N (k.1, negMod1D N k.2) = latTorusEig L m N k := by
        rw [latTorusEig_eq hL.ne', latTorusEig_eq hL.ne']; unfold negMod1D; split_ifs
        · rfl
        · rw [Int.cast_neg, mul_neg, neg_div, Real.sin_neg, neg_sq]
      rw [heig]; congr 1
      obtain ⟨q₂, hq₂⟩ := negMod1D_add_dvd N k.2
      obtain ⟨r₂, hr₂⟩ := negFin_val_dvd N a.2; obtain ⟨s₂, hs₂⟩ := negFin_val_dvd N b.2
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hdiff : latPhase N k (reflY a) - latPhase N k (reflY b) =
          (latPhase N (k.1, negMod1D N k.2) a - latPhase N (k.1, negMod1D N k.2) b) +
            ((k.2 * (r₂ - s₂) - q₂ * ((a.2.1 : ℤ) - (b.2.1 : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hq₂R : (negMod1D N k.2 : ℝ) + (k.2 : ℝ) = (N : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq₂
        have hr₂R : ((negFin N a.2).1 : ℝ) + (a.2.1 : ℝ) = (N : ℝ) * (r₂ : ℝ) := by exact_mod_cast hr₂
        have hs₂R : ((negFin N b.2).1 : ℝ) + (b.2.1 : ℝ) = (N : ℝ) * (s₂ : ℝ) := by exact_mod_cast hs₂
        unfold latPhase; dsimp only [reflY]; push_cast; field_simp [hNne]
        linear_combination (k.2 : ℝ) * hr₂R - (k.2 : ℝ) * hs₂R - ((a.2.1 : ℝ) - (b.2.1 : ℝ)) * hq₂R
      rw [hdiff, Real.cos_add_int_mul_two_pi]
    have hreflX_fix : ∀ a : Fin N × Fin N, (a.1.1 = 0 ∨ a.1.1 = N / 2) → reflX a = a := fun a ha =>
      Prod.ext (Fin.ext (by by_cases h0 : a.1.1 = 0 <;> simp [reflX, negFin, h0]; omega)) rfl
    have hreflY_fix : ∀ a : Fin N × Fin N, (a.2.1 = 0 ∨ a.2.1 = N / 2) → reflY a = a := fun a ha =>
      Prod.ext rfl (Fin.ext (by by_cases h0 : a.2.1 = 0 <;> simp [reflY, negFin, h0]; omega))
    dsimp only [G]
    rcases hbd with h0 | h1 | h2 | h3
    · have hy : reflX y = y := hreflX_fix y (Or.inl h0)
      have h1 := hreflX_cov y z; rw [hy] at h1
      have h2 := hreflX_cov y (reflY z); rw [hy] at h2; linarith
    · have hy : reflX y = y := hreflX_fix y (Or.inr h1)
      have h1 := hreflX_cov y z; rw [hy] at h1
      have h2 := hreflX_cov y (reflY z); rw [hy] at h2; linarith
    · have hy : reflY y = y := hreflY_fix y (Or.inl h2)
      have h1 := hreflY_cov y z; rw [hy] at h1
      have h2 := hreflY_cov y (reflX z); rw [hy] at h2
      have hcomm : reflY (reflX z) = reflX (reflY z) := rfl
      rw [hcomm] at h2; linarith
    · have hy : reflY y = y := hreflY_fix y (Or.inr h3)
      have h1 := hreflY_cov y z; rw [hy] at h1
      have h2 := hreflY_cov y (reflX z); rw [hy] at h2
      have hcomm : reflY (reflX z) = reflX (reflY z) := rfl
      rw [hcomm] at h2; linarith
  let GM : Matrix (↥(latQuarterTorus N)) (↥(latQuarterTorus N)) ℝ := Matrix.of fun a b => G a.1 b.1
  have hmul : latDirPrecision L m N hN (latQuarterTorus N) * GM = 1 := by
    ext a b
    simp only [Matrix.mul_apply, latDirPrecision, Matrix.submatrix_apply, GM, Matrix.of_apply, Matrix.one_apply]
    have hsum_eq : ∑ y : ↥(latQuarterTorus N), latTorusPrecision L m N hN a.1 y.1 * G y.1 b.1 =
        ∑ y : Fin N × Fin N, latTorusPrecision L m N hN a.1 y * G y b.1 := by
      rw [Finset.sum_coe_sort (latQuarterTorus N) (fun y => latTorusPrecision L m N hN a.1 y * G y b.1)]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have haQ := (Finset.mem_filter.mp a.2).2
      by_cases hnbr : y = a.1 ∨ y = (finInc hN a.1.1, a.1.2) ∨ y = (finDec hN a.1.1, a.1.2) ∨
          y = (a.1.1, finInc hN a.1.2) ∨ y = (a.1.1, finDec hN a.1.2)
      · have hbd : y.1.1 = 0 ∨ y.1.1 = N / 2 ∨ y.2.1 = 0 ∨ y.2.1 = N / 2 := by
          simp only [latQuarterTorus, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rcases hnbr with rfl | rfl | rfl | rfl | rfl
          · exact absurd haQ hy
          · have hlt : a.1.1.1 + 1 < N := by omega
            simp only [finInc, Nat.mod_eq_of_lt hlt] at hy ⊢; omega
          · have hlt : a.1.1.1 - 1 < N := by omega
            simp only [finDec, show a.1.1.1 + N - 1 = (a.1.1.1 - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hy ⊢; omega
          · have hlt : a.1.2.1 + 1 < N := by omega
            simp only [finInc, Nat.mod_eq_of_lt hlt] at hy ⊢; omega
          · have hlt : a.1.2.1 - 1 < N := by omega
            simp only [finDec, show a.1.2.1 + N - 1 = (a.1.2.1 - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hy ⊢; omega
        rw [hbdry y b.1 b.2 hbd, mul_zero]
      · push Not at hnbr
        have hzero : latTorusPrecision L m N hN a.1 y = 0 := by
          unfold latTorusPrecision latTorusAdj; simp [Matrix.of_apply, hnbr.1.symm, hnbr.2.1, hnbr.2.2.1, hnbr.2.2.2.1, hnbr.2.2.2.2]
        rw [hzero, zero_mul]
    rw [hsum_eq]
    have hAC := fun w : Fin N × Fin N =>
      congrFun (congrFun (latTorusPrecision_mul_cov hL hm hN) a.1) w
    simp only [Matrix.mul_apply, latTorusCovMat, Matrix.of_apply, Matrix.one_apply] at hAC
    have hsplit : ∑ y : Fin N × Fin N, latTorusPrecision L m N hN a.1 y * G y b.1 =
        (∑ y, latTorusPrecision L m N hN a.1 y * latCov L m N N y b.1) -
        (∑ y, latTorusPrecision L m N hN a.1 y * latCov L m N N y (reflX b.1)) -
        (∑ y, latTorusPrecision L m N hN a.1 y * latCov L m N N y (reflY b.1)) +
        (∑ y, latTorusPrecision L m N hN a.1 y * latCov L m N N y (reflX (reflY b.1))) := by
      dsimp only [G]; simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit, hAC b.1, hAC (reflX b.1), hAC (reflY b.1), hAC (reflX (reflY b.1))]
    have haQ := (Finset.mem_filter.mp a.2).2; have hbQ := (Finset.mem_filter.mp b.2).2
    have hne1 : a.1 ≠ reflX b.1 := fun h => by
      have hv := congrArg (fun p : Fin N × Fin N => p.1.1) h; dsimp only [reflX, negFin] at hv
      rw [dif_neg (by omega)] at hv; simp only at hv; omega
    have hne2 : a.1 ≠ reflY b.1 := fun h => by
      have hv := congrArg (fun p : Fin N × Fin N => p.2.1) h; dsimp only [reflY, negFin] at hv
      rw [dif_neg (by omega)] at hv; simp only at hv; omega
    have hne12 : a.1 ≠ reflX (reflY b.1) := fun h => by
      have hv := congrArg (fun p : Fin N × Fin N => p.1.1) h; dsimp only [reflX, reflY, negFin] at hv
      rw [dif_neg (by omega)] at hv; simp only at hv; omega
    rw [if_neg hne1, if_neg hne2, if_neg hne12]; simp only [sub_zero, add_zero, Subtype.val_inj]
  have heq : latDirCovMat L m N hN (latQuarterTorus N) = GM := by
    have h1 := congrArg (latDirCovMat L m N hN (latQuarterTorus N) * ·) hmul
    rw [← Matrix.mul_assoc, latDirCov_mul_precision hL hm hN, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  exact congrFun (congrFun heq i) j

/-- Explicit `N`-independent `L²` boundary-deficit bound on the quarter-torus `Q_N`. -/
def latQuarterDeficitBound (L m : ℝ) : ℝ :=
  3 * L ^ 2 * (min ((L * m) ^ 2) 16)⁻¹ ^ 2 *
    (4 * (∑' j : ℤ, (1 + (j : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) ^ 3 +
      4 * ∑' k : ℤ × ℤ, (modeWeight k) ^ (-2 : ℝ))

private lemma summable_int_rpow_neg_two_thirds :
    Summable (fun j : ℤ => (1 + (j : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)).comp_injective (add_left_injective 1))
    dsimp only [Function.comp_apply]
    have h1 : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    refine hle.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num,
      Real.rpow_neg (by positivity)]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun n => by simp⟩

theorem latQuarterDeficitBound_nonneg {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) :
    0 ≤ latQuarterDeficitBound L m := by
  unfold latQuarterDeficitBound
  have hc : 0 < min ((L * m) ^ 2) 16 := lt_min (by positivity) (by norm_num)
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (tsum_nonneg fun _ => by positivity) 3))
    (mul_nonneg (by norm_num) (tsum_nonneg fun k => modeWeight_rpow_nonneg k _)))

/-- **Uniform-in-`N` Quarter-Torus `L²` Boundary Deficit Bound:**
for every `L > 0`, `m > 0`, and every even `N ≥ 4`,
`δ² ∑_{x ∈ Q_N} (C_T(x,x) - C_{Q_N}(x,x))² ≤ latQuarterDeficitBound L m`. -/
theorem latQuarterTorus_deficit_L2_le {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0) :
    let hN : 1 ≤ N := by omega
    (latSpacing L N) ^ 2 * ∑ i : ↥(latQuarterTorus N),
      (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2 ≤
        latQuarterDeficitBound L m := by
  intro hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set M : ℕ := N / 2
  have hN2M : N = 2 * M := by omega
  have hM1 : 1 ≤ M := by omega
  set c₀ : ℝ := (min ((L * m) ^ 2) 16)⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (lt_min (by positivity) (by norm_num))
  set S₁ : ℝ := ∑' j : ℤ, (1 + (j : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))
  have hS1_sum := summable_int_rpow_neg_two_thirds
  have hS1_nn : 0 ≤ S₁ := tsum_nonneg fun _ => by positivity
  have hS2_sum : Summable (fun k : ℤ × ℤ => (modeWeight k) ^ (-2 : ℝ)) := summable_modeWeight_rpow (by norm_num)
  let reflX : Fin N × Fin N → Fin N × Fin N := fun x => (negFin N x.1, x.2)
  let reflY : Fin N × Fin N → Fin N × Fin N := fun x => (x.1, negFin N x.2)
  have h1d_parseval : ∀ (a : ℤ → ℝ), (∀ k, 0 ≤ a k) →
      ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖∑ k ∈ latFreq1D N, (a k : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * (2 * (j.1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        2 * ∑ k ∈ latFreq1D N, (a k) ^ 2 := fun a ha => by
    have hC : ((((N : ℝ)⁻¹ * ∑ j : Fin N, ‖∑ k ∈ latFreq1D N, (a k : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * (2 * (j.1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ k ∈ latFreq1D N, ∑ l ∈ latFreq1D N, ((a k * a l : ℝ) : ℂ) * (if (N : ℤ) ∣ 2 * (k - l) then 1 else 0) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
      have hnorm : ∀ j : Fin N, (‖∑ k ∈ latFreq1D N, (a k : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * (2 * (j.1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ : ℂ) ^ 2 =
          ∑ k ∈ latFreq1D N, ∑ l ∈ latFreq1D N, ((a k * a l : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (((2 * (k - l) : ℤ) : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun j => by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        rw [show ∀ x y z w : ℂ, x * y * (z * w) = (x * z) * (y * w) from fun _ _ _ _ => by ring, ← Complex.exp_add]
        congr 1; · push_cast; rfl
        · congr 1; push_cast; ring
      simp_rw [Complex.ofReal_pow, hnorm]
      have hsw : ∑ j : Fin N, ∑ k ∈ latFreq1D N, ∑ l ∈ latFreq1D N, ((a k * a l : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (((2 * (k - l) : ℤ) : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          ∑ k ∈ latFreq1D N, ∑ l ∈ latFreq1D N, ∑ j : Fin N, ((a k * a l : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (((2 * (k - l) : ℤ) : ℝ) * (j.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
      rw [hsw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum, mul_left_comm, sum_latExp_1d hN (2 * (k - l))]
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      by_cases hdiv : (N : ℤ) ∣ 2 * (k - l)
      · rw [if_pos hdiv, if_pos hdiv, Complex.ofReal_natCast, inv_mul_cancel₀ hNC]
      · rw [if_neg hdiv, if_neg hdiv, mul_zero, mul_zero]
    have hR : (N : ℝ)⁻¹ * ∑ j : Fin N, ‖∑ k ∈ latFreq1D N, (a k : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * (2 * (j.1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        ∑ k ∈ latFreq1D N, ∑ l ∈ latFreq1D N, (if (N : ℤ) ∣ 2 * (k - l) then a k * a l else 0) :=
      Complex.ofReal_injective (by simpa [apply_ite Complex.ofReal] using hC)
    rw [hR]
    let flip : ℤ → ℤ := fun k => if k < 0 then k + (M : ℤ) else k - (M : ℤ)
    have hflip_mem : ∀ k ∈ latFreq1D N, flip k ∈ latFreq1D N := fun k hk => by
      simp only [latFreq1D, Finset.mem_Ico] at hk ⊢; dsimp only [flip]; split_ifs <;> omega
    have hflip_inv : ∀ k ∈ latFreq1D N, flip (flip k) = k := fun k hk => by
      simp only [latFreq1D, Finset.mem_Ico] at hk; dsimp only [flip]; split_ifs <;> omega
    have hdiv_cases : ∀ k ∈ latFreq1D N, ∀ l ∈ latFreq1D N, (N : ℤ) ∣ 2 * (k - l) → l = k ∨ l = flip k := fun k hk l hl hd => by
      simp only [latFreq1D, Finset.mem_Ico] at hk hl; obtain ⟨q, hq⟩ := hd
      have hN2MZ : (N : ℤ) = 2 * (M : ℤ) := by exact_mod_cast hN2M
      rw [hN2MZ] at hq
      have hM : k - l = (M : ℤ) * q := by linarith
      have hbd : -2 * (M : ℤ) < k - l ∧ k - l < 2 * (M : ℤ) := by omega
      have hq3 : q = -1 ∨ q = 0 ∨ q = 1 := by
        have hMpos : (0 : ℤ) < (M : ℤ) := by omega
        have hlo : -2 < q := by nlinarith
        have hhi : q < 2 := by nlinarith
        omega
      dsimp only [flip]; rcases hq3 with rfl | rfl | rfl <;> split_ifs <;> omega
    have hsum_le : ∀ k ∈ latFreq1D N,
        ∑ l ∈ latFreq1D N, (if (N : ℤ) ∣ 2 * (k - l) then a k * a l else 0) ≤
          (a k) ^ 2 + (a k ^ 2 + a (flip k) ^ 2) / 2 := fun k hk => by
      have hsub : ∑ l ∈ latFreq1D N, (if (N : ℤ) ∣ 2 * (k - l) then a k * a l else 0) ≤
          ∑ l ∈ ({k, flip k} : Finset ℤ), a k * a l := by
        calc ∑ l ∈ latFreq1D N, (if (N : ℤ) ∣ 2 * (k - l) then a k * a l else 0)
            ≤ ∑ l ∈ latFreq1D N, if l ∈ ({k, flip k} : Finset ℤ) then a k * a l else 0 :=
              Finset.sum_le_sum fun l hl => by
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; exact h2 (by rcases hdiv_cases k hk l hl h1 with rfl | rfl <;> simp)
                · exact mul_nonneg (ha k) (ha l)
                · exact le_rfl
          _ = ∑ l ∈ ({k, flip k} : Finset ℤ), a k * a l := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
                (Finset.insert_subset hk (Finset.singleton_subset_iff.mpr (hflip_mem k hk)))]
      have hne : k ≠ flip k := by dsimp only [flip]; split_ifs <;> omega
      rw [Finset.sum_pair hne] at hsub
      nlinarith [sq_nonneg (a k - a (flip k))]
    have hflip_sum : ∑ k ∈ latFreq1D N, (a (flip k)) ^ 2 = ∑ k ∈ latFreq1D N, (a k) ^ 2 :=
      Finset.sum_nbij flip (fun _ hk => hflip_mem _ hk)
        (fun x hx y hy h => by have := congrArg flip h; rwa [hflip_inv _ hx, hflip_inv _ hy] at this)
        (fun k hk => ⟨flip k, hflip_mem _ hk, hflip_inv _ hk⟩) fun _ _ => rfl
    calc ∑ k ∈ latFreq1D N, ∑ l ∈ latFreq1D N, (if (N : ℤ) ∣ 2 * (k - l) then a k * a l else 0)
        ≤ ∑ k ∈ latFreq1D N, ((a k) ^ 2 + ((a k) ^ 2 + (a (flip k)) ^ 2) / 2) := Finset.sum_le_sum hsum_le
      _ = 2 * ∑ k ∈ latFreq1D N, (a k) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hflip_sum]; ring
  have hpoly_ineq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (1 + a + b)⁻¹ ≤ (1 + a) ^ (-(1 / 3 : ℝ)) * (1 + b) ^ (-(2 / 3 : ℝ)) := fun a b ha hb => by
    have hdiff : (1 + a + b) ^ 3 - (1 + a) * (1 + b) ^ 2 =
        b * (1 + b) ^ 2 + 2 * a * (1 + b) ^ 2 + 3 * a ^ 2 * (1 + b) + a ^ 3 := by ring
    have hcub : (1 + a) * (1 + b) ^ 2 ≤ (1 + a + b) ^ 3 := by nlinarith [sq_nonneg (1 + b), sq_nonneg a, pow_nonneg ha 3]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hcub (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 + b) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (1 + a + b) 3, ← Real.rpow_mul (by positivity)] at h1
    rw [show ((3 : ℕ) : ℝ) * -(1 / 3 : ℝ) = -1 by norm_num,
      show ((2 : ℕ) : ℝ) * -(1 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg_one] at h1
    exact h1
  let a₁ : ℤ → ℝ := fun k₁ => ∑ k₂ ∈ latFreq1D N, (latTorusEig L m N (k₁, k₂))⁻¹
  have ha₁_sq : ∑ k₁ ∈ latFreq1D N, (a₁ k₁) ^ 2 ≤ c₀ ^ 2 * S₁ ^ 3 := by
    have hpt : ∀ k₁ ∈ latFreq1D N, a₁ k₁ ≤ c₀ * (1 + (k₁ : ℝ) ^ 2) ^ (-(1 / 3 : ℝ)) * S₁ := fun k₁ hk₁ => by
      calc a₁ k₁ ≤ ∑ k₂ ∈ latFreq1D N, c₀ * (modeWeight (k₁, k₂))⁻¹ :=
            Finset.sum_le_sum fun k₂ hk₂ => latTorusEig_inv_le_modeWeight hL hm hN (Finset.mem_product.mpr ⟨hk₁, hk₂⟩)
        _ ≤ ∑ k₂ ∈ latFreq1D N, c₀ * ((1 + (k₁ : ℝ) ^ 2) ^ (-(1 / 3 : ℝ)) * (1 + (k₂ : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) :=
            Finset.sum_le_sum fun k₂ _ => mul_le_mul_of_nonneg_left
              (by simpa [modeWeight, add_assoc] using hpoly_ineq ((k₁ : ℝ) ^ 2) ((k₂ : ℝ) ^ 2) (sq_nonneg _) (sq_nonneg _)) hc₀.le
        _ = c₀ * (1 + (k₁ : ℝ) ^ 2) ^ (-(1 / 3 : ℝ)) * ∑ k₂ ∈ latFreq1D N, (1 + (k₂ : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ c₀ * (1 + (k₁ : ℝ) ^ 2) ^ (-(1 / 3 : ℝ)) * S₁ :=
            mul_le_mul_of_nonneg_left (hS1_sum.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
    calc ∑ k₁ ∈ latFreq1D N, (a₁ k₁) ^ 2
        ≤ ∑ k₁ ∈ latFreq1D N, (c₀ * (1 + (k₁ : ℝ) ^ 2) ^ (-(1 / 3 : ℝ)) * S₁) ^ 2 :=
          Finset.sum_le_sum fun k₁ hk₁ => pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (latTorusEig_pos hL hm N _).le) (hpt k₁ hk₁) 2
      _ = c₀ ^ 2 * S₁ ^ 2 * ∑ k₁ ∈ latFreq1D N, (1 + (k₁ : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + (k₁ : ℝ) ^ 2) ^ (-(1 / 3 : ℝ))) 2,
            ← Real.rpow_mul (by positivity), show -(1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = -(2 / 3 : ℝ) by norm_num]; ring
      _ ≤ c₀ ^ 2 * S₁ ^ 2 * S₁ := mul_le_mul_of_nonneg_left (hS1_sum.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
      _ = c₀ ^ 2 * S₁ ^ 3 := by ring
  have hterm1 : ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflX x)) ^ 2 ≤ 2 * c₀ ^ 2 * S₁ ^ 3 := by
    have hval : ∀ x : Fin N × Fin N, (latCov L m N N x (reflX x) : ℂ) =
        ∑ k₁ ∈ latFreq1D N, (a₁ k₁ : ℂ) *
          Complex.exp (((2 * Real.pi * ((k₁ : ℝ) * (2 * (x.1.1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun x => by
      rw [latCov_ofReal_eq_sum_latExp hL m hN N, latCutoffModes_eq_full, latFreq2D, Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      dsimp only [a₁]; rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ => ?_; rw [Complex.ofReal_inv]; congr 1
      rw [latExp_mul_conj]; obtain ⟨r₁, hr₁⟩ := negFin_val_dvd N x.1
      have hR : latPhase N (k₁, k₂) x - latPhase N (k₁, k₂) (reflX x) =
          2 * Real.pi * ((k₁ : ℝ) * (2 * (x.1.1 : ℝ))) / (N : ℝ) + ((-(k₁ * r₁) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hr₁R : ((negFin N x.1).1 : ℝ) + (x.1.1 : ℝ) = (N : ℝ) * (r₁ : ℝ) := by exact_mod_cast hr₁
        unfold latPhase; dsimp only [reflX]; push_cast; field_simp [hNpos.ne']
        linear_combination -(k₁ : ℝ) * hr₁R
      rw [hR, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : ((((-(k₁ * r₁) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          ((-(k₁ * r₁) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsq_eq : ∀ x : Fin N × Fin N, (latCov L m N N x (reflX x)) ^ 2 =
        ‖∑ k₁ ∈ latFreq1D N, (a₁ k₁ : ℂ) *
          Complex.exp (((2 * Real.pi * ((k₁ : ℝ) * (2 * (x.1.1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := fun x => by
      rw [← hval x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hsq_eq]; rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← mul_assoc, show ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) = (N : ℝ)⁻¹ by field_simp [hNpos.ne']]
    exact (h1d_parseval a₁ (fun _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (latTorusEig_pos hL hm N _).le)).trans
      (by linarith [mul_le_mul_of_nonneg_left ha₁_sq (by norm_num : (0 : ℝ) ≤ 2)])
  have hterm2 : ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflY x)) ^ 2 ≤ 2 * c₀ ^ 2 * S₁ ^ 3 := by
    let swap : (Fin N × Fin N) ≃ (Fin N × Fin N) := Equiv.prodComm _ _
    have hsw : ∀ x : Fin N × Fin N, latCov L m N N (swap x) (reflY (swap x)) = latCov L m N N x (reflX x) := fun x => by
      unfold latCov; rw [latCutoffModes_eq_full]
      refine Finset.sum_nbij (fun k => (k.2, k.1))
        (fun k hk => Finset.mem_product.mpr ⟨(Finset.mem_product.mp hk).2, (Finset.mem_product.mp hk).1⟩)
        (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun k hk => ⟨(k.2, k.1), Finset.mem_product.mpr ⟨(Finset.mem_product.mp hk).2, (Finset.mem_product.mp hk).1⟩, rfl⟩)
        fun k _ => by
          rw [latTorusEig_eq hL.ne', latTorusEig_eq hL.ne', add_comm (Real.sin _ ^ 2)]
          congr 2; unfold latPhase; simp only [swap, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, reflX, reflY]; ring
    rw [← Fintype.sum_equiv swap (fun x => (latCov L m N N (swap x) (reflY (swap x))) ^ 2) _ fun _ => rfl]
    simp_rw [hsw]; exact hterm1
  have hterm3 : ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x))) ^ 2 ≤
      4 * c₀ ^ 2 * ∑' k : ℤ × ℤ, (modeWeight k) ^ (-2 : ℝ) := by
    have hcov_r12 : ∀ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x)) : ℂ) =
        ∑ k ∈ latFreq2D N, ((latTorusEig L m N k)⁻¹ : ℂ) *
          Complex.exp (((2 * Real.pi * ((k.1 : ℝ) * (2 * (x.1.1 : ℝ)) + (k.2 : ℝ) * (2 * (x.2.1 : ℝ))) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun x => by
      rw [latCov_ofReal_eq_sum_latExp hL m hN N, latCutoffModes_eq_full]
      refine Finset.sum_congr rfl fun k _ => ?_; congr 1
      rw [latExp_mul_conj]; obtain ⟨r₁, hr₁⟩ := negFin_val_dvd N x.1; obtain ⟨r₂, hr₂⟩ := negFin_val_dvd N x.2
      have hR : latPhase N k x - latPhase N k (reflX (reflY x)) =
          2 * Real.pi * ((k.1 : ℝ) * (2 * (x.1.1 : ℝ)) + (k.2 : ℝ) * (2 * (x.2.1 : ℝ))) / (N : ℝ) +
            ((-(k.1 * r₁ + k.2 * r₂) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hr₁R : ((negFin N x.1).1 : ℝ) + (x.1.1 : ℝ) = (N : ℝ) * (r₁ : ℝ) := by exact_mod_cast hr₁
        have hr₂R : ((negFin N x.2).1 : ℝ) + (x.2.1 : ℝ) = (N : ℝ) * (r₂ : ℝ) := by exact_mod_cast hr₂
        unfold latPhase; dsimp only [reflX, reflY]; push_cast; field_simp [hNpos.ne']
        linear_combination -(k.1 : ℝ) * hr₁R - (k.2 : ℝ) * hr₂R
      rw [hR, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : ((((-(k.1 * r₁ + k.2 * r₂) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          ((-(k.1 * r₁ + k.2 * r₂) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hparseval2 : ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x))) ^ 2 ≤
        4 * ∑ k ∈ latFreq2D N, (latTorusEig L m N k)⁻¹ ^ 2 := by
      have hC : ((((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x))) ^ 2 : ℝ) : ℂ) =
          ∑ k ∈ latFreq2D N, ∑ l ∈ latFreq2D N, (((latTorusEig L m N k)⁻¹ * (latTorusEig L m N l)⁻¹ : ℝ) : ℂ) *
            (if (N : ℤ) ∣ 2 * (k.1 - l.1) ∧ (N : ℤ) ∣ 2 * (k.2 - l.2) then 1 else 0) := by
        push_cast
        have hsq : ∀ x : Fin N × Fin N, ((latCov L m N N x (reflX (reflY x)) : ℂ)) ^ 2 =
            ∑ k ∈ latFreq2D N, ∑ l ∈ latFreq2D N, (((latTorusEig L m N k)⁻¹ * (latTorusEig L m N l)⁻¹ : ℝ) : ℂ) *
              latExp N (2 * (k.1 - l.1), 2 * (k.2 - l.2)) x := fun x => by
          have hmul : ((latCov L m N N x (reflX (reflY x)) : ℂ)) ^ 2 =
              (latCov L m N N x (reflX (reflY x)) : ℂ) * starRingEnd ℂ (latCov L m N N x (reflX (reflY x)) : ℂ) := by
            rw [Complex.conj_ofReal, sq]
          rw [hmul, hcov_r12 x, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
          rw [show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ => by ring, ← Complex.exp_add]
          congr 1; · push_cast; rfl
          · unfold latExp latPhase; congr 1; push_cast; ring
        simp_rw [hsq]
        have hsw : ∑ x : Fin N × Fin N, ∑ k ∈ latFreq2D N, ∑ l ∈ latFreq2D N,
              (((latTorusEig L m N k)⁻¹ * (latTorusEig L m N l)⁻¹ : ℝ) : ℂ) * latExp N (2 * (k.1 - l.1), 2 * (k.2 - l.2)) x =
            ∑ k ∈ latFreq2D N, ∑ l ∈ latFreq2D N, ∑ x : Fin N × Fin N,
              (((latTorusEig L m N k)⁻¹ * (latTorusEig L m N l)⁻¹ : ℝ) : ℂ) * latExp N (2 * (k.1 - l.1), 2 * (k.2 - l.2)) x :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
        rw [hsw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, mul_left_comm, sum_latExp_2d hN]
        have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
        by_cases hdiv : (N : ℤ) ∣ 2 * (k.1 - l.1) ∧ (N : ℤ) ∣ 2 * (k.2 - l.2) <;>
          simp [hdiv, inv_mul_cancel₀ (pow_ne_zero 2 hNC)]
      have hR : ((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x))) ^ 2 =
          ∑ k ∈ latFreq2D N, ∑ l ∈ latFreq2D N,
            (if (N : ℤ) ∣ 2 * (k.1 - l.1) ∧ (N : ℤ) ∣ 2 * (k.2 - l.2) then (latTorusEig L m N k)⁻¹ * (latTorusEig L m N l)⁻¹ else 0) :=
        Complex.ofReal_injective (by simpa [apply_ite Complex.ofReal] using hC)
      rw [hR]
      let f1 : ℤ → ℤ := fun a => if a < 0 then a + (M : ℤ) else a - (M : ℤ)
      have hf1_m : ∀ a ∈ latFreq1D N, f1 a ∈ latFreq1D N := fun a ha => by
        simp only [latFreq1D, Finset.mem_Ico] at ha ⊢; dsimp only [f1]; split_ifs <;> omega
      have hf1_i : ∀ a ∈ latFreq1D N, f1 (f1 a) = a := fun a ha => by
        simp only [latFreq1D, Finset.mem_Ico] at ha; dsimp only [f1]; split_ifs <;> omega
      have hdiv1 : ∀ a ∈ latFreq1D N, ∀ b ∈ latFreq1D N, (N : ℤ) ∣ 2 * (a - b) → b = a ∨ b = f1 a := fun a ha b hb hd => by
        simp only [latFreq1D, Finset.mem_Ico] at ha hb; obtain ⟨q, hq⟩ := hd
        have hN2MZ : (N : ℤ) = 2 * (M : ℤ) := by exact_mod_cast hN2M
        rw [hN2MZ] at hq
        have hM : a - b = (M : ℤ) * q := by linarith
        have hbd : -2 * (M : ℤ) < a - b ∧ a - b < 2 * (M : ℤ) := by omega
        have hq3 : q = -1 ∨ q = 0 ∨ q = 1 := by
          have hMpos : (0 : ℤ) < (M : ℤ) := by omega
          have hlo : -2 < q := by nlinarith
          have hhi : q < 2 := by nlinarith
          omega
        dsimp only [f1]; rcases hq3 with rfl | rfl | rfl <;> split_ifs <;> omega
      let w : ℤ × ℤ → ℝ := fun k => (latTorusEig L m N k)⁻¹
      have hw : ∀ k, 0 ≤ w k := fun k => inv_nonneg.mpr (latTorusEig_pos hL hm N k).le
      have hrow : ∀ k ∈ latFreq2D N,
          ∑ l ∈ latFreq2D N, (if (N : ℤ) ∣ 2 * (k.1 - l.1) ∧ (N : ℤ) ∣ 2 * (k.2 - l.2) then w k * w l else 0) ≤
            (w k) ^ 2 + ((w k) ^ 2 + (w (f1 k.1, k.2)) ^ 2) / 2 +
            ((w k) ^ 2 + (w (k.1, f1 k.2)) ^ 2) / 2 + ((w k) ^ 2 + (w (f1 k.1, f1 k.2)) ^ 2) / 2 := fun k hk => by
        have hk1 := (Finset.mem_product.mp hk).1; have hk2 := (Finset.mem_product.mp hk).2
        let S4 : Finset (ℤ × ℤ) := {k, (f1 k.1, k.2), (k.1, f1 k.2), (f1 k.1, f1 k.2)}
        have hsub : ∑ l ∈ latFreq2D N, (if (N : ℤ) ∣ 2 * (k.1 - l.1) ∧ (N : ℤ) ∣ 2 * (k.2 - l.2) then w k * w l else 0) ≤
            ∑ l ∈ S4, w k * w l := by
          calc _ ≤ ∑ l ∈ latFreq2D N, if l ∈ S4 then w k * w l else 0 :=
                Finset.sum_le_sum fun l hl => by
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exfalso; exact h2 (by
                      rcases hdiv1 k.1 hk1 l.1 (Finset.mem_product.mp hl).1 h1.1 with hl1 | hl1 <;>
                      rcases hdiv1 k.2 hk2 l.2 (Finset.mem_product.mp hl).2 h1.2 with hl2 | hl2 <;>
                      simp [S4, Prod.ext_iff, hl1, hl2])
                  · exact mul_nonneg (hw k) (hw l)
                  · exact le_rfl
            _ = ∑ l ∈ S4, w k * w l := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr fun l hl => by
                  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hl
                  rcases hl with rfl | rfl | rfl | rfl <;> exact Finset.mem_product.mpr ⟨by first | exact hk1 | exact hf1_m _ hk1, by first | exact hk2 | exact hf1_m _ hk2⟩]
        have hsum4 : ∑ l ∈ S4, w k * w l ≤ w k * w k + w k * w (f1 k.1, k.2) + w k * w (k.1, f1 k.2) + w k * w (f1 k.1, f1 k.2) := by
          have h1 : ∀ (a : ℤ × ℤ) (s : Finset (ℤ × ℤ)), ∑ l ∈ insert a s, w k * w l ≤ w k * w a + ∑ l ∈ s, w k * w l := fun a s => by
            by_cases ha : a ∈ s
            · rw [Finset.insert_eq_of_mem ha]; linarith [mul_nonneg (hw k) (hw a)]
            · rw [Finset.sum_insert ha]
          have hs1 := h1 k {(f1 k.1, k.2), (k.1, f1 k.2), (f1 k.1, f1 k.2)}
          have hs2 := h1 (f1 k.1, k.2) {(k.1, f1 k.2), (f1 k.1, f1 k.2)}
          have hs3 := h1 (k.1, f1 k.2) {(f1 k.1, f1 k.2)}
          simp only [Finset.sum_singleton] at hs3; linarith
        nlinarith [sq_nonneg (w k - w (f1 k.1, k.2)), sq_nonneg (w k - w (k.1, f1 k.2)), sq_nonneg (w k - w (f1 k.1, f1 k.2))]
      have hbi1 : ∑ k ∈ latFreq2D N, (w (f1 k.1, k.2)) ^ 2 = ∑ k ∈ latFreq2D N, (w k) ^ 2 :=
        Finset.sum_nbij (fun k => (f1 k.1, k.2))
          (fun _ hk => Finset.mem_product.mpr ⟨hf1_m _ (Finset.mem_product.mp hk).1, (Finset.mem_product.mp hk).2⟩)
          (fun a ha b hb h => Prod.ext (by have := congrArg f1 (Prod.mk.inj h).1; rwa [hf1_i _ (Finset.mem_product.mp ha).1, hf1_i _ (Finset.mem_product.mp hb).1] at this) (Prod.mk.inj h).2)
          (fun k hk => ⟨(f1 k.1, k.2), Finset.mem_product.mpr ⟨hf1_m _ (Finset.mem_product.mp hk).1, (Finset.mem_product.mp hk).2⟩, Prod.ext (hf1_i _ (Finset.mem_product.mp hk).1) rfl⟩) fun _ _ => rfl
      have hbi2 : ∑ k ∈ latFreq2D N, (w (k.1, f1 k.2)) ^ 2 = ∑ k ∈ latFreq2D N, (w k) ^ 2 :=
        Finset.sum_nbij (fun k => (k.1, f1 k.2))
          (fun _ hk => Finset.mem_product.mpr ⟨(Finset.mem_product.mp hk).1, hf1_m _ (Finset.mem_product.mp hk).2⟩)
          (fun a ha b hb h => Prod.ext (Prod.mk.inj h).1 (by have := congrArg f1 (Prod.mk.inj h).2; rwa [hf1_i _ (Finset.mem_product.mp ha).2, hf1_i _ (Finset.mem_product.mp hb).2] at this))
          (fun k hk => ⟨(k.1, f1 k.2), Finset.mem_product.mpr ⟨(Finset.mem_product.mp hk).1, hf1_m _ (Finset.mem_product.mp hk).2⟩, Prod.ext rfl (hf1_i _ (Finset.mem_product.mp hk).2)⟩) fun _ _ => rfl
      have hbi12 : ∑ k ∈ latFreq2D N, (w (f1 k.1, f1 k.2)) ^ 2 = ∑ k ∈ latFreq2D N, (w k) ^ 2 :=
        Finset.sum_nbij (fun k => (f1 k.1, f1 k.2))
          (fun _ hk => Finset.mem_product.mpr ⟨hf1_m _ (Finset.mem_product.mp hk).1, hf1_m _ (Finset.mem_product.mp hk).2⟩)
          (fun a ha b hb h => Prod.ext (by have := congrArg f1 (Prod.mk.inj h).1; rwa [hf1_i _ (Finset.mem_product.mp ha).1, hf1_i _ (Finset.mem_product.mp hb).1] at this)
            (by have := congrArg f1 (Prod.mk.inj h).2; rwa [hf1_i _ (Finset.mem_product.mp ha).2, hf1_i _ (Finset.mem_product.mp hb).2] at this))
          (fun k hk => ⟨(f1 k.1, f1 k.2), Finset.mem_product.mpr ⟨hf1_m _ (Finset.mem_product.mp hk).1, hf1_m _ (Finset.mem_product.mp hk).2⟩,
            Prod.ext (hf1_i _ (Finset.mem_product.mp hk).1) (hf1_i _ (Finset.mem_product.mp hk).2)⟩) fun _ _ => rfl
      calc ∑ k ∈ latFreq2D N, ∑ l ∈ latFreq2D N, (if (N : ℤ) ∣ 2 * (k.1 - l.1) ∧ (N : ℤ) ∣ 2 * (k.2 - l.2) then w k * w l else 0)
          ≤ ∑ k ∈ latFreq2D N, ((w k) ^ 2 + ((w k) ^ 2 + (w (f1 k.1, k.2)) ^ 2) / 2 +
              ((w k) ^ 2 + (w (k.1, f1 k.2)) ^ 2) / 2 + ((w k) ^ 2 + (w (f1 k.1, f1 k.2)) ^ 2) / 2) := Finset.sum_le_sum hrow
        _ = 4 * ∑ k ∈ latFreq2D N, (w k) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hbi1, hbi2, hbi12]; ring
    have hsum_w : ∑ k ∈ latFreq2D N, (latTorusEig L m N k)⁻¹ ^ 2 ≤ c₀ ^ 2 * ∑' k : ℤ × ℤ, (modeWeight k) ^ (-2 : ℝ) := by
      calc ∑ k ∈ latFreq2D N, (latTorusEig L m N k)⁻¹ ^ 2
          ≤ ∑ k ∈ latFreq2D N, (c₀ * (modeWeight k)⁻¹) ^ 2 :=
            Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (inv_nonneg.mpr (latTorusEig_pos hL hm N k).le)
              (latTorusEig_inv_le_modeWeight hL hm hN hk) 2
        _ = c₀ ^ 2 * ∑ k ∈ latFreq2D N, (modeWeight k) ^ (-2 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow, ← Real.rpow_neg_one, ← Real.rpow_natCast ((modeWeight k) ^ (-1 : ℝ)) 2,
              ← Real.rpow_mul (modeWeight_pos k).le]
            norm_num
        _ ≤ c₀ ^ 2 * ∑' k : ℤ × ℤ, (modeWeight k) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hS2_sum.sum_le_tsum _ fun k _ => modeWeight_rpow_nonneg k _) (by positivity)
    exact hparseval2.trans (by linarith [mul_le_mul_of_nonneg_left hsum_w (by norm_num : (0 : ℝ) ≤ 4)])
  have hpt : ∀ i : ↥(latQuarterTorus N),
      (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2 ≤
        3 * ((latCov L m N N i.1 (reflX i.1)) ^ 2 + (latCov L m N N i.1 (reflY i.1)) ^ 2 +
          (latCov L m N N i.1 (reflX (reflY i.1))) ^ 2) := fun i => by
    rw [latQuarterTorus_cov_eq hL hm hN4 hNeven i i, latCov_self, ← latFullVar]
    nlinarith [sq_nonneg (latCov L m N N i.1 (reflX i.1) - latCov L m N N i.1 (reflY i.1)),
      sq_nonneg (latCov L m N N i.1 (reflX i.1) + latCov L m N N i.1 (reflX (reflY i.1))),
      sq_nonneg (latCov L m N N i.1 (reflY i.1) + latCov L m N N i.1 (reflX (reflY i.1)))]
  have hsub_sum : ∑ i : ↥(latQuarterTorus N), (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2 ≤
      3 * (∑ x : Fin N × Fin N, (latCov L m N N x (reflX x)) ^ 2 +
        ∑ x : Fin N × Fin N, (latCov L m N N x (reflY x)) ^ 2 +
        ∑ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x))) ^ 2) := by
    calc ∑ i : ↥(latQuarterTorus N), (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2
        ≤ ∑ i : ↥(latQuarterTorus N), 3 * ((latCov L m N N i.1 (reflX i.1)) ^ 2 + (latCov L m N N i.1 (reflY i.1)) ^ 2 +
            (latCov L m N N i.1 (reflX (reflY i.1))) ^ 2) := Finset.sum_le_sum fun i _ => hpt i
      _ = 3 * ∑ x ∈ latQuarterTorus N, ((latCov L m N N x (reflX x)) ^ 2 + (latCov L m N N x (reflY x)) ^ 2 +
            (latCov L m N N x (reflX (reflY x))) ^ 2) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_coe_sort (latQuarterTorus N) fun x =>
            (latCov L m N N x (reflX x)) ^ 2 + (latCov L m N N x (reflY x)) ^ 2 + (latCov L m N N x (reflX (reflY x))) ^ 2
      _ ≤ 3 * ∑ x : Fin N × Fin N, ((latCov L m N N x (reflX x)) ^ 2 + (latCov L m N N x (reflY x)) ^ 2 +
            (latCov L m N N x (reflX (reflY x))) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity) (by norm_num)
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hsc : (latSpacing L N) ^ 2 = L ^ 2 * ((N : ℝ) ^ 2)⁻¹ := by unfold latSpacing; rw [div_pow, div_eq_mul_inv]
  rw [hsc]
  calc L ^ 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : ↥(latQuarterTorus N), (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2
      ≤ L ^ 2 * ((N : ℝ) ^ 2)⁻¹ * (3 * (∑ x : Fin N × Fin N, (latCov L m N N x (reflX x)) ^ 2 +
          ∑ x : Fin N × Fin N, (latCov L m N N x (reflY x)) ^ 2 +
          ∑ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x))) ^ 2)) := mul_le_mul_of_nonneg_left hsub_sum (by positivity)
    _ = 3 * L ^ 2 * ((((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflX x)) ^ 2) +
          (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflY x)) ^ 2) +
          (((N : ℝ) ^ 2)⁻¹ * ∑ x : Fin N × Fin N, (latCov L m N N x (reflX (reflY x))) ^ 2)) := by ring
    _ ≤ 3 * L ^ 2 * (2 * c₀ ^ 2 * S₁ ^ 3 + 2 * c₀ ^ 2 * S₁ ^ 3 + 4 * c₀ ^ 2 * ∑' k : ℤ × ℤ, (modeWeight k) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = latQuarterDeficitBound L m := by unfold latQuarterDeficitBound; dsimp only [c₀, S₁]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
