/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellMeasure
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# UV-Finite GFF Variance Difference and Volume-Uniform Bound

Establishes the convergence and volume-uniform upper bound for the UV-finite 2D periodic GFF
variance difference `gffVarDiff m₁ m₂ = ∑' k : ℤ × ℤ, ((gffEig m₁ k)⁻¹ - (gffEig m₂ k)⁻¹)`:

1. **Absolute Summability & Monotone Convergence (`summable_gffVarDiff`, `gffVarDiff_nonneg`,
   `gffVar_sub_le_gffVarDiff`, `tendsto_gffVar_sub`):** proves that for all `0 < m₁ ≤ m₂`,
   `gffVar m₁ N - gffVar m₂ N` increases to `gffVarDiff m₁ m₂`.
2. **Volume-Uniform Torus Bound (`gffVarDiff_torus_le`):** proves that for all `1 ≤ L` and
   `0 < m ≤ M`, `gffVarDiff (torusMass L m) (torusMass L M) ≤ m⁻¹ ^ 2 + 12 + 2 * log (M / m + 1)`,
   strictly independent of the torus size `L`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open Filter Topology

noncomputable section

/-- UV-finite GFF variance difference `δ(m₁, m₂) = ∑' k : ℤ × ℤ, ((gffEig m₁ k)⁻¹ - (gffEig m₂ k)⁻¹)`. -/
def gffVarDiff (m₁ m₂ : ℝ) : ℝ :=
  ∑' k : ℤ × ℤ, ((gffEig m₁ k)⁻¹ - (gffEig m₂ k)⁻¹)

private lemma gffVarDiff_term_eq {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (k : ℤ × ℤ) :
    (gffEig m₁ k)⁻¹ - (gffEig m₂ k)⁻¹ = (m₂ ^ 2 - m₁ ^ 2) / (gffEig m₁ k * gffEig m₂ k) := by
  have h1 := (gffEig_pos hm₁ k).ne'
  have h2 := (gffEig_pos hm₂ k).ne'
  field_simp [h1, h2]; unfold gffEig; ring

theorem summable_gffVarDiff {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hle : m₁ ≤ m₂) :
    Summable fun k : ℤ × ℤ => (gffEig m₁ k)⁻¹ - (gffEig m₂ k)⁻¹ := by
  have h1d : Summable fun n : ℤ => (m₁ ^ 2 / 2 + (2 * Real.pi * (n : ℝ)) ^ 2)⁻¹ := by
    have hnat : Summable fun n : ℕ => (m₁ ^ 2 / 2 + (2 * Real.pi * (n : ℝ)) ^ 2)⁻¹ := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
          (add_left_injective 1)).mul_left ((2 * Real.pi) ^ 2)⁻¹)
      have hpos : (0 : ℝ) < (2 * Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hle' : (2 * Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ m₁ ^ 2 / 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg m₁]
      calc (m₁ ^ 2 / 2 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹
          ≤ ((2 * Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_anti₀ hpos hle'
        _ = ((2 * Real.pi) ^ 2)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by rw [one_div, mul_inv]
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
    exact hnat.congr fun n => by simp only [Int.cast_neg, Int.cast_natCast]; congr 1; ring
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)).mul_left ((m₂ ^ 2 - m₁ ^ 2) / 4))
  · rw [gffVarDiff_term_eq hm₁ hm₂ k]
    exact div_nonneg (by nlinarith) (mul_pos (gffEig_pos hm₁ k) (gffEig_pos hm₂ k)).le
  · rw [gffVarDiff_term_eq hm₁ hm₂ k]
    have h12 : gffEig m₁ k ≤ gffEig m₂ k := by unfold gffEig; nlinarith
    have ha : 0 < m₁ ^ 2 / 2 + (2 * Real.pi * (k.1 : ℝ)) ^ 2 := by positivity
    have hb : 0 < m₁ ^ 2 / 2 + (2 * Real.pi * (k.2 : ℝ)) ^ 2 := by positivity
    have ham : 4 * ((m₁ ^ 2 / 2 + (2 * Real.pi * (k.1 : ℝ)) ^ 2) * (m₁ ^ 2 / 2 + (2 * Real.pi * (k.2 : ℝ)) ^ 2)) ≤ (gffEig m₁ k) ^ 2 := by
      unfold gffEig; nlinarith [sq_nonneg ((2 * Real.pi * (k.1 : ℝ)) ^ 2 - (2 * Real.pi * (k.2 : ℝ)) ^ 2)]
    have hprod : 4 * ((m₁ ^ 2 / 2 + (2 * Real.pi * (k.1 : ℝ)) ^ 2) * (m₁ ^ 2 / 2 + (2 * Real.pi * (k.2 : ℝ)) ^ 2)) ≤ gffEig m₁ k * gffEig m₂ k :=
      ham.trans (by nlinarith [gffEig_pos hm₁ k])
    calc (m₂ ^ 2 - m₁ ^ 2) / (gffEig m₁ k * gffEig m₂ k)
        ≤ (m₂ ^ 2 - m₁ ^ 2) / (4 * ((m₁ ^ 2 / 2 + (2 * Real.pi * (k.1 : ℝ)) ^ 2) * (m₁ ^ 2 / 2 + (2 * Real.pi * (k.2 : ℝ)) ^ 2))) :=
          div_le_div_of_nonneg_left (by nlinarith) (by positivity) hprod
      _ = (m₂ ^ 2 - m₁ ^ 2) / 4 * ((m₁ ^ 2 / 2 + (2 * Real.pi * (k.1 : ℝ)) ^ 2)⁻¹ * (m₁ ^ 2 / 2 + (2 * Real.pi * (k.2 : ℝ)) ^ 2)⁻¹) := by
          field_simp [ha.ne', hb.ne']

theorem gffVarDiff_nonneg {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hle : m₁ ≤ m₂) :
    0 ≤ gffVarDiff m₁ m₂ :=
  tsum_nonneg fun k => by
    rw [gffVarDiff_term_eq hm₁ hm₂ k]
    exact div_nonneg (by nlinarith) (mul_pos (gffEig_pos hm₁ k) (gffEig_pos hm₂ k)).le

theorem gffVar_sub_nonneg {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hle : m₁ ≤ m₂) (N : ℕ) :
    0 ≤ gffVar m₁ N - gffVar m₂ N := by
  unfold gffVar; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun k _ => by
    rw [gffVarDiff_term_eq hm₁ hm₂ k]
    exact div_nonneg (by nlinarith) (mul_pos (gffEig_pos hm₁ k) (gffEig_pos hm₂ k)).le

theorem gffVar_sub_le_gffVarDiff {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hle : m₁ ≤ m₂) (N : ℕ) :
    gffVar m₁ N - gffVar m₂ N ≤ gffVarDiff m₁ m₂ := by
  unfold gffVar gffVarDiff; rw [← Finset.sum_sub_distrib]
  exact (summable_gffVarDiff hm₁ hm₂ hle).sum_le_tsum (box2D N) fun k _ => by
    rw [gffVarDiff_term_eq hm₁ hm₂ k]
    exact div_nonneg (by nlinarith) (mul_pos (gffEig_pos hm₁ k) (gffEig_pos hm₂ k)).le

theorem tendsto_gffVar_sub {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hle : m₁ ≤ m₂) :
    Tendsto (fun N : ℕ => gffVar m₁ N - gffVar m₂ N) atTop (nhds (gffVarDiff m₁ m₂)) := by
  have hs := summable_gffVarDiff hm₁ hm₂ hle
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hs.hasSum ε hε
  let N₀ : ℕ := F.sup fun k => max k.1.natAbs k.2.natAbs
  refine ⟨N₀, fun N hN => ?_⟩
  have hsub : F ⊆ box2D N := fun k hk => by
    have hle' : max k.1.natAbs k.2.natAbs ≤ N :=
      (Finset.le_sup (f := fun j : ℤ × ℤ => max j.1.natAbs j.2.natAbs) hk).trans hN
    simp only [box2D, Finset.mem_product, Finset.mem_Icc]
    have h1 : k.1.natAbs ≤ N := le_trans (le_max_left _ _) hle'
    have h2 : k.2.natAbs ≤ N := le_trans (le_max_right _ _) hle'
    omega
  simpa only [gffVar, gffVarDiff, Finset.sum_sub_distrib] using hF (box2D N) hsub

private lemma sum_Ioc_log_sub (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ioc a b, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) =
      Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hsp : Finset.Ioc a (a + (d + 1)) = insert (a + d + 1) (Finset.Ioc a (a + d)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih]
    have hcast : ((a + (d + 1) + 1 : ℕ) : ℝ) = ((a + d + 1 + 1 : ℕ) : ℝ) := by norm_cast
    rw [hcast]; ring

private lemma sum_Icc_inv_mul_succ {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, (1 : ℝ) / ((i : ℝ) * ((i + 1 : ℕ) : ℝ)) =
      1 / (a : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha1' : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at ha1' ⊢; field_simp [ha0, ha1']; ring
  | succ d ih =>
    have hsp : Finset.Icc a (a + (d + 1)) = insert (a + d + 1) (Finset.Icc a (a + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih]
    have h1 : ((a + d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((a + d + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((a + (d + 1) + 1 : ℕ) : ℝ) = ((a + d + 1 + 1 : ℕ) : ℝ) := by norm_cast
    rw [hcast]; push_cast at h1 h2 ⊢; field_simp [h1, h2]; ring

private lemma sum_mid_shells_le (N : ℕ) {A B r : ℝ} (hA : 0 < A) (hBA : B / A = r) (hr : 0 ≤ r) :
    ∑ i ∈ (Finset.range N).filter (fun i => A < ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ B),
      (2 / 9 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ 2 + 2 * Real.log (r + 1) := by
  let S₂ := (Finset.range N).filter fun i => A < ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ B
  change ∑ i ∈ S₂, (2 / 9 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ _
  have hlog_nn : 0 ≤ Real.log (r + 1) := Real.log_nonneg (by linarith)
  by_cases hne : S₂.Nonempty
  · let i_min := S₂.min' hne; let i_max := S₂.max' hne
    have himin_mem := Finset.min'_mem S₂ hne; have himax_mem := Finset.max'_mem S₂ hne
    have himin_le : i_min ≤ i_max := Finset.min'_le S₂ i_max himax_mem
    have hsub : S₂ ⊆ Finset.Icc i_min i_max := fun i hi => Finset.mem_Icc.mpr ⟨Finset.min'_le S₂ i hi, Finset.le_max' S₂ i hi⟩
    have hle_icc : ∑ i ∈ S₂, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.Icc i_min i_max, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsplit : Finset.Icc i_min i_max = insert i_min (Finset.Ioc i_min i_max) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have htele : ∑ i ∈ Finset.Icc i_min i_max, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤
        1 + Real.log (((i_max + 1 : ℕ) : ℝ) / ((i_min + 1 : ℕ) : ℝ)) := by
      rw [hsplit, Finset.sum_insert (by simp)]
      have hfirst : (1 : ℝ) / ((i_min + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ i_min + 1)
      have hlog_step : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := fun n hn => by
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hn1.ne' hn0.ne']
        have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn0)
        have hrew : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hn0.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        linarith
      have h1 : ∑ i ∈ Finset.Ioc i_min i_max, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.Ioc i_min i_max, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) :=
        Finset.sum_le_sum fun i hi => hlog_step i (by simp only [Finset.mem_Ioc] at hi; omega)
      have h2 := sum_Ioc_log_sub i_min i_max himin_le
      rw [h2, ← Real.log_div (by positivity) (by positivity)] at h1; linarith
    have hrat : ((i_max + 1 : ℕ) : ℝ) / ((i_min + 1 : ℕ) : ℝ) ≤ r + 1 := by
      have hB_nn : 0 ≤ B := by
        have := (Finset.mem_filter.mp himax_mem).2
        linarith
      have := div_le_div₀ hB_nn (Finset.mem_filter.mp himax_mem).2.2 hA (Finset.mem_filter.mp himin_mem).2.1.le
      linarith
    calc ∑ i ∈ S₂, (2 / 9 : ℝ) / ((i + 1 : ℕ) : ℝ)
        = (2 / 9 : ℝ) * ∑ i ∈ S₂, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 / 9 : ℝ) * (1 + Real.log (r + 1)) :=
          mul_le_mul_of_nonneg_left (hle_icc.trans (htele.trans (by linarith [Real.log_le_log (by positivity) hrat]))) (by norm_num)
      _ ≤ 2 + 2 * Real.log (r + 1) := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith

private lemma sum_tail_shells_le (N : ℕ) {B : ℝ} (hB : 0 < B) :
    ∑ i ∈ (Finset.range N).filter (fun i => B < ((i + 1 : ℕ) : ℝ)),
      (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 ≤ 6 := by
  let S₃ := (Finset.range N).filter fun i => B < ((i + 1 : ℕ) : ℝ)
  change ∑ i ∈ S₃, (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 ≤ 6
  have hsplit3 : ∑ i ∈ S₃, (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 =
      (∑ i ∈ S₃.filter (· = 0), (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3) +
      (∑ i ∈ S₃.filter (· ≥ 1), (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3) := by
    rw [← Finset.sum_filter_add_sum_filter_not S₃ (fun i => i = 0)]
    congr 1; exact Finset.sum_congr (by ext i; simp; omega) fun _ _ => rfl
  rw [hsplit3]
  have hpart0 : ∑ i ∈ S₃.filter (· = 0), (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 ≤ 1 := by
    by_cases h0 : 0 ∈ S₃
    · have heq : S₃.filter (· = 0) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      have hB1 : B < 1 := by simpa [S₃] using (Finset.mem_filter.mp h0).2
      rw [heq, Finset.sum_singleton]; simp only [Nat.zero_add, Nat.cast_one, one_pow, div_one]; nlinarith
    · have heq : S₃.filter (· = 0) = ∅ := by ext i; simp; rintro hi rfl; exact h0 hi
      rw [heq, Finset.sum_empty]; norm_num
  have hpart1 : ∑ i ∈ S₃.filter (· ≥ 1), (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 ≤ 5 := by
    by_cases hne : (S₃.filter (· ≥ 1)).Nonempty
    · let a := (S₃.filter (· ≥ 1)).min' hne; let b := (S₃.filter (· ≥ 1)).max' hne
      have ha_mem := Finset.min'_mem _ hne
      have ha1 : 1 ≤ a := (Finset.mem_filter.mp ha_mem).2
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
      have hab : a ≤ b := Finset.min'_le _ b (Finset.max'_mem _ hne)
      have hB_le_2a : B ≤ 2 * (a : ℝ) := by
        have ha_B : B < ((a + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).2
        have : ((a + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ 2 * a)
        linarith
      have hpt1 : ∀ i ∈ S₃.filter (· ≥ 1), (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 ≤
          (2 * B) * ((1 : ℝ) / ((i : ℝ) * ((i + 1 : ℕ) : ℝ))) := fun i hi => by
        have hBr : B < ((i + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
        set r : ℝ := ((i + 1 : ℕ) : ℝ)
        have hprod : (2 / 9 : ℝ) * B ^ 2 * ((i : ℝ) * r) ≤ 2 * B * r ^ 3 := by
          have h1 : B ^ 2 ≤ B * r := by nlinarith
          have h2 : (i : ℝ) * r ≤ r ^ 2 := by nlinarith [show (i : ℝ) ≤ r by dsimp [r]; push_cast; linarith]
          nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; exact hprod
      have htele : ∑ i ∈ S₃.filter (· ≥ 1), (1 : ℝ) / ((i : ℝ) * ((i + 1 : ℕ) : ℝ)) ≤ 1 / (a : ℝ) := by
        have hsub : S₃.filter (· ≥ 1) ⊆ Finset.Icc a b := fun i hi => Finset.mem_Icc.mpr ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        have hsum_eq := sum_Icc_inv_mul_succ ha1 hab
        rw [hsum_eq]; linarith [show (0 : ℝ) ≤ 1 / ((b + 1 : ℕ) : ℝ) by positivity]
      calc ∑ i ∈ S₃.filter (· ≥ 1), (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3
          ≤ (2 * B) * ∑ i ∈ S₃.filter (· ≥ 1), (1 : ℝ) / ((i : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt1
        _ ≤ (2 * B) * (1 / (a : ℝ)) := mul_le_mul_of_nonneg_left htele (by positivity)
        _ ≤ (2 * (2 * (a : ℝ))) * (1 / (a : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 := by field_simp [ha_pos.ne']; ring
        _ ≤ 5 := by norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
  linarith

/-- **Volume-Uniform Bound on `gffVarDiff (L * m) (L * M)`:**
for every `1 ≤ L` and `0 < m ≤ M`, `gffVarDiff (L * m) (L * M) ≤ m⁻² + 12 + 2 * log (M / m + 1)`,
strictly independent of the torus size `L`. -/
theorem gffVarDiff_torus_le {L : ℕ} (hL : 1 ≤ L) {m M : ℝ} (hm : 0 < m) (hle : m ≤ M) :
    gffVarDiff (torusMass L m) (torusMass L M) ≤ m⁻¹ ^ 2 + 12 + 2 * Real.log (M / m + 1) := by
  have hM : 0 < M := lt_of_lt_of_le hm hle
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hm₁ : 0 < torusMass L m := torusMass_pos hL hm
  have hm₂ : 0 < torusMass L M := torusMass_pos hL hM
  have h12 : torusMass L m ≤ torusMass L M := mul_le_mul_of_nonneg_left hle hLpos.le
  refine le_of_tendsto (tendsto_gffVar_sub hm₁ hm₂ h12) (Eventually.of_forall fun N => ?_)
  let f : ℤ × ℤ → ℝ := fun k => (gffEig (torusMass L m) k)⁻¹ - (gffEig (torusMass L M) k)⁻¹
  rw [gffVar, gffVar, ← Finset.sum_sub_distrib]
  change ∑ k ∈ box2D N, f k ≤ _
  let shell : ℕ → Finset (ℤ × ℤ) := fun r => (box2D N).filter fun k => max k.1.natAbs k.2.natAbs = r
  have hpart : ∑ k ∈ box2D N, f k = ∑ r ∈ Finset.range (N + 1), ∑ k ∈ shell r, f k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : ℤ × ℤ => max k.1.natAbs k.2.natAbs)
      (t := Finset.range (N + 1)) (fun k hk => by
        simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)]
  rw [hpart, Finset.sum_range_succ']
  have hshell0 : ∑ k ∈ shell 0, f k ≤ m⁻¹ ^ 2 := by
    have hs0 : shell 0 = {(0, 0)} := by
      ext ⟨a, b⟩; simp only [shell, box2D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro ⟨_, h⟩; exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
      · rintro ⟨rfl, rfl⟩; simp
    rw [hs0, Finset.sum_singleton]; dsimp [f]; unfold gffEig torusMass
    simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
    have hnn : 0 ≤ (((L : ℝ) * M) ^ 2)⁻¹ := by positivity
    have hLm_ge : m ≤ (L : ℝ) * m := le_mul_of_one_le_left hm.le hL1
    have hle0 : (((L : ℝ) * m) ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hm) (by nlinarith)
    rw [inv_pow]; linarith
  have hcard_shell : ∀ r : ℕ, 1 ≤ r → (shell r).card ≤ 8 * r := fun r _ => by
    let t1 : Finset (ℤ × ℤ) := ({(r : ℤ)} : Finset ℤ) ×ˢ Finset.Ico (-(r : ℤ)) (r : ℤ)
    let t2 : Finset (ℤ × ℤ) := ({-(r : ℤ)} : Finset ℤ) ×ˢ Finset.Ioc (-(r : ℤ)) (r : ℤ)
    let t3 : Finset (ℤ × ℤ) := Finset.Ioc (-(r : ℤ)) (r : ℤ) ×ˢ ({(r : ℤ)} : Finset ℤ)
    let t4 : Finset (ℤ × ℤ) := Finset.Ico (-(r : ℤ)) (r : ℤ) ×ˢ ({-(r : ℤ)} : Finset ℤ)
    have hsub4 : shell r ⊆ (t1 ∪ t2) ∪ (t3 ∪ t4) := fun ⟨a, b⟩ hab => by
      simp only [shell, Finset.mem_filter] at hab
      simp only [Finset.mem_union, t1, t2, t3, t4, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have ht1 : t1.card = 2 * r := by rw [Finset.card_product, Finset.card_singleton, Int.card_Ico]; omega
    have ht2 : t2.card = 2 * r := by rw [Finset.card_product, Finset.card_singleton, Int.card_Ioc]; omega
    have ht3 : t3.card = 2 * r := by rw [Finset.card_product, Finset.card_singleton, Int.card_Ioc]; omega
    have ht4 : t4.card = 2 * r := by rw [Finset.card_product, Finset.card_singleton, Int.card_Ico]; omega
    calc (shell r).card ≤ ((t1 ∪ t2) ∪ (t3 ∪ t4)).card := Finset.card_le_card hsub4
      _ ≤ (t1 ∪ t2).card + (t3 ∪ t4).card := Finset.card_union_le _ _
      _ ≤ (t1.card + t2.card) + (t3.card + t4.card) := add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = 8 * r := by omega
  have hterm_shell : ∀ r : ℕ, 1 ≤ r →
      ∑ k ∈ shell r, f k ≤ 8 * (r : ℝ) * (((L : ℝ) * M) ^ 2 / ((((L : ℝ) * m) ^ 2 + 36 * (r : ℝ) ^ 2) * (((L : ℝ) * M) ^ 2 + 36 * (r : ℝ) ^ 2))) := fun r hr => by
    have hpi : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have hpt : ∀ k ∈ shell r, f k ≤ ((L : ℝ) * M) ^ 2 / ((((L : ℝ) * m) ^ 2 + 36 * (r : ℝ) ^ 2) * (((L : ℝ) * M) ^ 2 + 36 * (r : ℝ) ^ 2)) := fun k hk => by
      simp only [shell, Finset.mem_filter] at hk
      have hsq_ge : (r : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        have h1 : (r : ℤ) ^ 2 ≤ k.1 ^ 2 + k.2 ^ 2 := by
          rcases max_choice k.1.natAbs k.2.natAbs with h | h
          · have hr1 : k.1.natAbs = r := by omega
            have : k.1 ^ 2 = (r : ℤ) ^ 2 := by rw [← Int.natAbs_sq k.1, hr1]
            nlinarith [sq_nonneg k.2]
          · have hr2 : k.2.natAbs = r := by omega
            have : k.2 ^ 2 = (r : ℤ) ^ 2 := by rw [← Int.natAbs_sq k.2, hr2]
            nlinarith [sq_nonneg k.1]
        exact_mod_cast h1
      have he1 : ((L : ℝ) * m) ^ 2 + 36 * (r : ℝ) ^ 2 ≤ gffEig (torusMass L m) k := by
        unfold gffEig torusMass; nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      have he2 : ((L : ℝ) * M) ^ 2 + 36 * (r : ℝ) ^ 2 ≤ gffEig (torusMass L M) k := by
        unfold gffEig torusMass; nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      dsimp [f]; rw [gffVarDiff_term_eq hm₁ hm₂ k]
      have hnum : (torusMass L M) ^ 2 - (torusMass L m) ^ 2 ≤ ((L : ℝ) * M) ^ 2 := by unfold torusMass; nlinarith
      exact (div_le_div_of_nonneg_right hnum (mul_pos (gffEig_pos hm₁ k) (gffEig_pos hm₂ k)).le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul he1 he2 (by positivity) (gffEig_pos hm₁ k).le))
    calc ∑ k ∈ shell r, f k
        ≤ ∑ _k ∈ shell r, ((L : ℝ) * M) ^ 2 / ((((L : ℝ) * m) ^ 2 + 36 * (r : ℝ) ^ 2) * (((L : ℝ) * M) ^ 2 + 36 * (r : ℝ) ^ 2)) := Finset.sum_le_sum hpt
      _ = ((shell r).card : ℝ) * _ := by simp
      _ ≤ (8 * (r : ℝ)) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_shell r hr) (by positivity)
  set A : ℝ := (L : ℝ) * m / 6
  set B : ℝ := (L : ℝ) * M / 6
  have hA : 0 < A := by positivity
  have hB : A ≤ B := by dsimp [A, B]; gcongr
  have hBpos : 0 < B := lt_of_lt_of_le hA hB
  let S₁ := (Finset.range N).filter fun i => ((i + 1 : ℕ) : ℝ) ≤ A
  let S₂ := (Finset.range N).filter fun i => A < ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ B
  let S₃ := (Finset.range N).filter fun i => B < ((i + 1 : ℕ) : ℝ)
  have hstep : ∀ i ∈ Finset.range N, ∑ k ∈ shell (i + 1), f k ≤
      (if ((i + 1 : ℕ) : ℝ) ≤ A then 8 * ((i + 1 : ℕ) : ℝ) / ((L : ℝ) * m) ^ 2 else 0) +
      (if A < ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ B then (2 / 9 : ℝ) / ((i + 1 : ℕ) : ℝ) else 0) +
      (if B < ((i + 1 : ℕ) : ℝ) then (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 else 0) := fun i _ => by
    have hbase := hterm_shell (i + 1) (by omega)
    set r : ℝ := ((i + 1 : ℕ) : ℝ)
    have hr : 0 < r := by positivity
    by_cases c1 : r ≤ A
    · have c2 : ¬ (A < r ∧ r ≤ B) := fun h => by linarith
      have c3 : ¬ B < r := by linarith
      rw [if_pos c1, if_neg c2, if_neg c3, add_zero, add_zero]
      have hmul : ((L : ℝ) * m) ^ 2 * ((L : ℝ) * M) ^ 2 ≤ (((L : ℝ) * m) ^ 2 + 36 * r ^ 2) * (((L : ℝ) * M) ^ 2 + 36 * r ^ 2) :=
        mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
      exact hbase.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmul) (by positivity)).trans_eq
        (by field_simp [hm₁.ne', hm₂.ne']))
    · push Not at c1
      by_cases c2 : r ≤ B
      · have c3 : ¬ B < r := by linarith
        rw [if_neg (not_le.mpr c1), if_pos ⟨c1, c2⟩, if_neg c3, zero_add, add_zero]
        have hmul : (36 * r ^ 2) * ((L : ℝ) * M) ^ 2 ≤ (((L : ℝ) * m) ^ 2 + 36 * r ^ 2) * (((L : ℝ) * M) ^ 2 + 36 * r ^ 2) :=
          mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
        exact hbase.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmul) (by positivity)).trans_eq
          (by field_simp [hr.ne', hm₂.ne']; ring))
      · push Not at c2
        rw [if_neg (not_le.mpr c1), if_neg (fun h => not_le.mpr c2 h.2), if_pos c2, zero_add, zero_add]
        have hmul : (36 * r ^ 2) * (36 * r ^ 2) ≤ (((L : ℝ) * m) ^ 2 + 36 * r ^ 2) * (((L : ℝ) * M) ^ 2 + 36 * r ^ 2) :=
          mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
        exact hbase.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmul) (by positivity)).trans_eq
          (by dsimp [B]; field_simp [hr.ne']; ring))
  have hS1 : ∑ i ∈ S₁, 8 * ((i + 1 : ℕ) : ℝ) / ((L : ℝ) * m) ^ 2 ≤ 4 := by
    have hsub : S₁ ⊆ Finset.range ⌊A⌋₊ := fun i hi => by
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hi ⊢
      have : i + 1 ≤ ⌊A⌋₊ := Nat.le_floor hi.2; omega
    have hcard : S₁.card ≤ ⌊A⌋₊ := (Finset.card_le_card hsub).trans (by simp)
    calc ∑ i ∈ S₁, 8 * ((i + 1 : ℕ) : ℝ) / ((L : ℝ) * m) ^ 2
        ≤ ∑ _i ∈ S₁, 8 * A / ((L : ℝ) * m) ^ 2 := Finset.sum_le_sum fun i hi =>
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (by norm_num)) (sq_nonneg _)
      _ = (S₁.card : ℝ) * (8 * A / ((L : ℝ) * m) ^ 2) := by simp
      _ ≤ A * (8 * A / ((L : ℝ) * m) ^ 2) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans (Nat.floor_le hA.le)) (by positivity)
      _ = 2 / 9 := by dsimp [A]; field_simp [hm₁.ne']; ring
      _ ≤ 4 := by norm_num
  have hS2 : ∑ i ∈ S₂, (2 / 9 : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ 2 + 2 * Real.log (M / m + 1) :=
    sum_mid_shells_le N hA (by dsimp [A, B]; field_simp [hLpos.ne', hm.ne']) (div_nonneg hM.le hm.le)
  have hS3 : ∑ i ∈ S₃, (2 / 9 : ℝ) * B ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 3 ≤ 6 :=
    sum_tail_shells_le N hBpos
  have h1d : ∑ i ∈ Finset.range N, ∑ k ∈ shell (i + 1), f k ≤ 12 + 2 * Real.log (M / m + 1) := by
    refine (Finset.sum_le_sum hstep).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    linarith
  linarith

end

end SymmetryPhysics.QFT2D.Phi42D
