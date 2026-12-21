/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2AllMoments
import EverythingIsALie.YangMills2D.Geometry.SU2ContinuousPaths

/-!
# Sharp Local `γ`-Hölder Regularity (`0 < γ < 1/2`) of Driver's `SU(2)` Brownian Motion

Upgrades the sample-path regularity of Driver's continuum Brownian motion on `SU(2) ≅ S³` from the
fourth-moment bound (`γ < 1/4`) to the sharp Brownian Hölder threshold `γ < 1/2`:

1. **All-order Borel–Cantelli dyadic chaining (`su2SharpGoodPathSet_ae`):**
   combines the all-order `O(t^m)` moment bounds (`su2PathMeasure_markov_chordal_order`) at moment
   order `M = 2(m + 3)` with Borel–Cantelli along `sharpHolderExpSeq m = 1/2 - 1/(2(m + 3)) ↑ 1/2`,
   yielding a full-measure set `su2SharpGoodPathSet ⊆ su2GoodPathSet` of paths with dyadic
   `γ_m`-Hölder bounds on every `[0, N]`.
2. **Sharp universally locally `γ`-Hölder modification (`su2SharpBrownianPath`):**
   constructs `su2SharpBrownianPath` by dyadic Cauchy limits, proves indistinguishability from
   `su2BrownianPath` (`su2SharpBrownianPath_indistinguishable`), deterministic start at `1`,
   universal global continuity (`continuous_su2SharpBrownianPath`), universal local `γ`-Hölder
   continuity for EVERY `ω`, EVERY `N : ℕ`, and EVERY `0 < γ < 1/2`
   (`su2SharpBrownianPath_holder_on`), exact finite-dimensional distributions
   (`su2SharpBrownianPath_map_restrict`), and the master theorem
   `yang_mills_2d_su2_sharp_holder_master`.
-/

namespace EverythingIsALie.YangMills2D.DriverBrownian
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal NNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory Filter _root_.Topology Set
noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : E4) 1
private instance : Nonempty S3 := ⟨su2EquivS3 1⟩

/-! ### 1. Sharp Hölder Exponent Sequence and Deterministic Dyadic Chaining -/

/-- Countable sequence of sharp Brownian Hölder exponents `γ_m = 1/2 - 1/(2(m + 3)) ↑ 1/2`. -/
def sharpHolderExpSeq (m : ℕ) : ℝ :=
  1 / 2 - 1 / (2 * ((m : ℝ) + 3))

lemma sharpHolderExpSeq_pos (m : ℕ) : 0 < sharpHolderExpSeq m := by
  unfold sharpHolderExpSeq
  have h1 : 1 / (2 * ((m : ℝ) + 3)) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith

lemma sharpHolderExpSeq_lt (m : ℕ) : sharpHolderExpSeq m < 1 / 2 := by
  unfold sharpHolderExpSeq; linarith [show (0 : ℝ) < 1 / (2 * ((m : ℝ) + 3)) by positivity]

lemma holderExpSeq_lt_sharpHolderExpSeq_zero (m : ℕ) :
    holderExpSeq m < sharpHolderExpSeq 0 := by
  have h1 := holderExpSeq_lt m
  have h2 : sharpHolderExpSeq 0 = 1 / 3 := by unfold sharpHolderExpSeq; norm_num
  linarith

private lemma sharp_dyadic_subtree_bound {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
    (hγ : 0 < γ) (hK : 0 ≤ K)
    (hstep : ∀ r k : ℕ, k < N * 2 ^ r →
      dist (f (dyadicIci r k)) (f (dyadicIci r (k + 1))) ≤ K * ((2 : ℝ) ^ (-γ)) ^ r) :
    ∀ (d r j l : ℕ), j < N * 2 ^ r → j * 2 ^ d ≤ l → l < (j + 1) * 2 ^ d →
      dist (f (dyadicIci r j)) (f (dyadicIci (r + d) l)) ≤
        K * ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-γ)) ^ (r + 1 + i)
  | 0, r, j, l, _, hlo, hhi => by
      have hlj : l = j := by omega
      subst hlj; simp [dist_self]
  | d + 1, r, j, l, hj, hlo, hhi => by
      have hq_nn : 0 ≤ (2 : ℝ) ^ (-γ) := Real.rpow_nonneg (by norm_num) _
      rw [show r + (d + 1) = (r + 1) + d by omega, ← dyadicIci_double r j]
      by_cases hmid : l < (2 * j + 1) * 2 ^ d
      · have h2j_lt : 2 * j < N * 2 ^ (r + 1) := by rw [pow_succ]; nlinarith
        have hlo' : 2 * j * 2 ^ d ≤ l := by rw [pow_succ'] at hlo; linarith
        have ih := sharp_dyadic_subtree_bound hγ hK hstep d (r + 1) (2 * j) l h2j_lt hlo' hmid
        refine ih.trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [Finset.sum_range_succ', show (∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-γ)) ^ (r + 1 + (i + 1))) =
            ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-γ)) ^ (r + 1 + 1 + i) from
          Finset.sum_congr rfl fun i _ => by congr 1; omega]
        exact le_add_of_nonneg_right (pow_nonneg hq_nn _)
      · have h2j1_lt : 2 * j + 1 < N * 2 ^ (r + 1) := by rw [pow_succ]; nlinarith
        have hhi' : l < (2 * j + 1 + 1) * 2 ^ d := by rw [pow_succ'] at hhi; linarith
        have hhop := hstep (r + 1) (2 * j) (by omega)
        have ih := sharp_dyadic_subtree_bound hγ hK hstep d (r + 1) (2 * j + 1) l h2j1_lt (by omega) hhi'
        calc dist (f (dyadicIci (r + 1) (2 * j))) (f (dyadicIci (r + 1 + d) l))
            ≤ dist (f (dyadicIci (r + 1) (2 * j))) (f (dyadicIci (r + 1) (2 * j + 1))) +
              dist (f (dyadicIci (r + 1) (2 * j + 1))) (f (dyadicIci (r + 1 + d) l)) := dist_triangle _ _ _
          _ ≤ K * ((2 : ℝ) ^ (-γ)) ^ (r + 1) + K * ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-γ)) ^ (r + 1 + 1 + i) :=
              add_le_add hhop ih
          _ = K * ∑ i ∈ Finset.range (d + 1), ((2 : ℝ) ^ (-γ)) ^ (r + 1 + i) := by
              rw [Finset.sum_range_succ', mul_add, add_comm]
              congr 2; exact Finset.sum_congr rfl fun i _ => by congr 1; omega

private lemma sharp_dyadic_subtree_bound_geom {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
    (hγ : 0 < γ) (hK : 0 ≤ K)
    (hstep : ∀ r k : ℕ, k < N * 2 ^ r →
      dist (f (dyadicIci r k)) (f (dyadicIci r (k + 1))) ≤ K * ((2 : ℝ) ^ (-γ)) ^ r)
    {d r j l : ℕ} (hj : j < N * 2 ^ r) (hlo : j * 2 ^ d ≤ l) (hhi : l < (j + 1) * 2 ^ d) :
    dist (f (dyadicIci r j)) (f (dyadicIci (r + d) l)) ≤
      (K / (1 - (2 : ℝ) ^ (-γ))) * ((2 : ℝ) ^ (-γ)) ^ r := by
  set q : ℝ := (2 : ℝ) ^ (-γ)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hγ)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : (∑ i ∈ Finset.range d, q ^ (r + 1 + i)) ≤ q ^ r / (1 - q) := by
    have hfac : (∑ i ∈ Finset.range d, q ^ (r + 1 + i)) = q ^ (r + 1) * ∑ i ∈ Finset.range d, q ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_add]
    rw [hfac, geom_sum_eq hq1.ne]
    have hle1 : (q ^ d - 1) / (q - 1) ≤ 1 / (1 - q) := by
      rw [show (q ^ d - 1) / (q - 1) = (1 - q ^ d) / (1 - q) by rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 d]) h1q.le
    calc q ^ (r + 1) * ((q ^ d - 1) / (q - 1))
        ≤ q ^ (r + 1) * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hle1 (pow_nonneg hq0 _)
      _ ≤ q ^ r * (1 / (1 - q)) := mul_le_mul_of_nonneg_right
          (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 r) hq1.le) (by positivity)
      _ = q ^ r / (1 - q) := by ring
  calc dist (f (dyadicIci r j)) (f (dyadicIci (r + d) l))
      ≤ K * ∑ i ∈ Finset.range d, q ^ (r + 1 + i) := sharp_dyadic_subtree_bound hγ hK hstep d r j l hj hlo hhi
    _ ≤ K * (q ^ r / (1 - q)) := mul_le_mul_of_nonneg_left hsum hK
    _ = (K / (1 - q)) * q ^ r := by ring

private lemma sharp_dyadic_chaining_holder_ordered {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
    (hγ : 0 < γ) (hK : 0 ≤ K)
    (hstep : ∀ r k : ℕ, k < N * 2 ^ r →
      dist (f (dyadicIci r k)) (f (dyadicIci r (k + 1))) ≤ K * ((2 : ℝ) ^ (-γ)) ^ r)
    {n₁ k₁ n₂ k₂ : ℕ} (hs : (dyadicIci n₁ k₁).1 < (dyadicIci n₂ k₂).1)
    (htN : (dyadicIci n₂ k₂).1 ≤ (N : ℝ)) :
    dist (f (dyadicIci n₁ k₁)) (f (dyadicIci n₂ k₂)) ≤
      max 2 (K * (1 + 2 / (1 - (2 : ℝ) ^ (-γ))) * (2 : ℝ) ^ γ) *
        ((dyadicIci n₂ k₂).1 - (dyadicIci n₁ k₁).1) ^ γ := by
  set s := dyadicIci n₁ k₁; set t := dyadicIci n₂ k₂; set δ : ℝ := t.1 - s.1
  have hδ : 0 < δ := sub_pos.mpr hs
  set q : ℝ := (2 : ℝ) ^ (-γ)
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hγ)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  by_cases hδ1 : 1 ≤ δ
  · calc dist (f s) (f t) ≤ 2 := dist_s3_le_two _ _
      _ ≤ 2 * δ ^ γ := le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hδ1 hγ.le)
      _ ≤ max 2 (K * (1 + 2 / (1 - q)) * (2 : ℝ) ^ γ) * δ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)
  · push Not at hδ1
    have hex_r : ∃ r : ℕ, (1 / (2 : ℝ) ^ (r + 1)) ≤ δ ∧ δ < 1 / (2 : ℝ) ^ r := by
      have hex_m : ∃ m : ℕ, (1 / (2 : ℝ) ^ m) ≤ δ := by
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
        refine ⟨m, ?_⟩
        have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
        have hinv : 1 / δ < (2 : ℝ) ^ m := lt_of_lt_of_le hm h2m
        rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ] at hinv; linarith
      classical
      let m₀ := Nat.find hex_m
      have hm₀ : (1 / (2 : ℝ) ^ m₀) ≤ δ := Nat.find_spec hex_m
      have hm₀_pos : 0 < m₀ := by
        by_contra h0; push Not at h0
        have : m₀ = 0 := Nat.eq_zero_of_le_zero h0
        rw [this] at hm₀; norm_num at hm₀; linarith
      exact ⟨m₀ - 1, by rwa [Nat.sub_add_cancel hm₀_pos],
        not_le.mp (Nat.find_min hex_m (Nat.sub_lt hm₀_pos Nat.one_pos))⟩
    obtain ⟨r, hr_lo, hr_hi⟩ := hex_r
    let M : ℕ := max (max n₁ n₂) r; let d : ℕ := M - r
    have hM1 : n₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2 : n₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hM_eq : r + d = M := Nat.add_sub_cancel' (le_max_right _ _)
    let a : ℕ := k₁ * 2 ^ (M - n₁); let b : ℕ := k₂ * 2 ^ (M - n₂)
    have hs_eq : s = dyadicIci (r + d) a := by rw [hM_eq]; dsimp only [s, a]; rw [← dyadicIci_refine n₁ k₁ (M - n₁), Nat.add_sub_cancel' hM1]
    have ht_eq : t = dyadicIci (r + d) b := by rw [hM_eq]; dsimp only [t, b]; rw [← dyadicIci_refine n₂ k₂ (M - n₂), Nat.add_sub_cancel' hM2]
    have hs_val : s.1 = (a : ℝ) / (2 : ℝ) ^ (r + d) := by rw [hs_eq]; rfl
    have ht_val : t.1 = (b : ℝ) / (2 : ℝ) ^ (r + d) := by rw [ht_eq]; rfl
    let j : ℕ := a / 2 ^ d
    have hj_lo : j * 2 ^ d ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a (2 ^ d)
    have hj_hi : a < (j + 1) * 2 ^ d := by dsimp only [j]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
    have hj_lt : j < N * 2 ^ r := by
      have ha_lt : (a : ℝ) / (2 : ℝ) ^ (r + d) < (N : ℝ) := by rw [← hs_val]; exact lt_of_lt_of_le hs htN
      have hj_le_a : (j : ℝ) * (2 : ℝ) ^ d ≤ (a : ℝ) := by exact_mod_cast hj_lo
      rw [div_lt_iff₀ (by positivity), pow_add] at ha_lt
      exact_mod_cast (show (j : ℝ) < (N : ℝ) * (2 : ℝ) ^ r by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity])
    have h_fs : dist (f (dyadicIci r j)) (f s) ≤ (K / (1 - q)) * q ^ r := by
      rw [hs_eq]; exact sharp_dyadic_subtree_bound_geom hγ hK hstep hj_lt hj_lo hj_hi
    have hb_lt : b < (j + 2) * 2 ^ d := by
      have hba : (b : ℝ) / (2 : ℝ) ^ (r + d) - (a : ℝ) / (2 : ℝ) ^ (r + d) < 1 / (2 : ℝ) ^ r := by rw [← hs_val, ← ht_val]; exact hr_hi
      have hba' : (b : ℝ) - (a : ℝ) < (2 : ℝ) ^ d := by
        rw [← sub_div, div_lt_div_iff₀ (by positivity) (by positivity), pow_add] at hba
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ r by positivity]
      have ha' : (a : ℝ) < ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hj_hi
      exact_mod_cast (show (b : ℝ) < ((j + 2 : ℕ) : ℝ) * (2 : ℝ) ^ d by push_cast at ha' ⊢; linarith)
    have hba_lt : a < b := by
      have h1 : (a : ℝ) / (2 : ℝ) ^ (r + d) < (b : ℝ) / (2 : ℝ) ^ (r + d) := by rw [← hs_val, ← ht_val]; exact hs
      rw [div_lt_div_iff_of_pos_right (by positivity)] at h1; exact_mod_cast h1
    have h_ft : dist (f (dyadicIci r j)) (f t) ≤ K * (1 + 1 / (1 - q)) * q ^ r := by
      by_cases hb1 : b < (j + 1) * 2 ^ d
      · have h1 : dist (f (dyadicIci r j)) (f t) ≤ (K / (1 - q)) * q ^ r := by
          rw [ht_eq]; exact sharp_dyadic_subtree_bound_geom hγ hK hstep hj_lt (le_trans hj_lo hba_lt.le) hb1
        have hnn : 0 ≤ K * q ^ r := mul_nonneg hK (pow_nonneg (Real.rpow_nonneg (by norm_num) _) r)
        linarith [show K * (1 + 1 / (1 - q)) * q ^ r = K * q ^ r + (K / (1 - q)) * q ^ r by ring]
      · push Not at hb1
        rcases hb1.eq_or_lt with hbeq | hblt
        · have hteq : t = dyadicIci r (j + 1) := by rw [ht_eq, ← hbeq, dyadicIci_refine]
          rw [hteq]
          have h1 := hstep r j hj_lt
          have : 0 ≤ K * q ^ r := mul_nonneg hK (pow_nonneg (Real.rpow_nonneg (by norm_num) _) r)
          have : 0 ≤ 1 / (1 - q) := by positivity
          nlinarith
        · have hj1_lt : j + 1 < N * 2 ^ r := by
            have hbN : (b : ℝ) / (2 : ℝ) ^ (r + d) ≤ (N : ℝ) := by rw [← ht_val]; exact htN
            have hj1b : ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d < (b : ℝ) := by exact_mod_cast hblt
            rw [div_le_iff₀ (by positivity), pow_add] at hbN
            exact_mod_cast (show ((j + 1 : ℕ) : ℝ) < (N : ℝ) * (2 : ℝ) ^ r by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity])
          have hsub : dist (f (dyadicIci r (j + 1))) (f t) ≤ (K / (1 - q)) * q ^ r := by
            rw [ht_eq]; exact sharp_dyadic_subtree_bound_geom hγ hK hstep hj1_lt hblt.le hb_lt
          calc dist (f (dyadicIci r j)) (f t)
              ≤ dist (f (dyadicIci r j)) (f (dyadicIci r (j + 1))) + dist (f (dyadicIci r (j + 1))) (f t) := dist_triangle _ _ _
            _ ≤ K * q ^ r + (K / (1 - q)) * q ^ r := add_le_add (hstep r j hj_lt) hsub
            _ = K * (1 + 1 / (1 - q)) * q ^ r := by ring
    have hqr_le : q ^ r ≤ (2 : ℝ) ^ γ * δ ^ γ := by
      have h1 : q ^ r = (2 : ℝ) ^ γ * (1 / (2 : ℝ) ^ (r + 1)) ^ γ := by
        dsimp only [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) r, ← Real.rpow_mul (by norm_num),
          one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (r + 1),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr_lo hγ.le)
        (Real.rpow_nonneg (by norm_num) _)
    calc dist (f s) (f t)
        ≤ dist (f s) (f (dyadicIci r j)) + dist (f (dyadicIci r j)) (f t) := dist_triangle _ _ _
      _ = dist (f (dyadicIci r j)) (f s) + dist (f (dyadicIci r j)) (f t) := by rw [dist_comm]
      _ ≤ (K / (1 - q)) * q ^ r + K * (1 + 1 / (1 - q)) * q ^ r := add_le_add h_fs h_ft
      _ = K * (1 + 2 / (1 - q)) * q ^ r := by ring
      _ ≤ K * (1 + 2 / (1 - q)) * ((2 : ℝ) ^ γ * δ ^ γ) := mul_le_mul_of_nonneg_left hqr_le (by positivity)
      _ = (K * (1 + 2 / (1 - q)) * (2 : ℝ) ^ γ) * δ ^ γ := by ring
      _ ≤ max 2 (K * (1 + 2 / (1 - q)) * (2 : ℝ) ^ γ) * δ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)

private lemma sharp_dyadic_chaining_holder {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
    (hγ : 0 < γ) (hK : 0 ≤ K)
    (hstep : ∀ r k : ℕ, k < N * 2 ^ r →
      dist (f (dyadicIci r k)) (f (dyadicIci r (k + 1))) ≤ K * ((2 : ℝ) ^ (-γ)) ^ r)
    {n₁ k₁ n₂ k₂ : ℕ} (h1 : (dyadicIci n₁ k₁).1 ≤ (N : ℝ)) (h2 : (dyadicIci n₂ k₂).1 ≤ (N : ℝ)) :
    dist (f (dyadicIci n₁ k₁)) (f (dyadicIci n₂ k₂)) ≤
      max 2 (K * (1 + 2 / (1 - (2 : ℝ) ^ (-γ))) * (2 : ℝ) ^ γ) *
        |(dyadicIci n₁ k₁).1 - (dyadicIci n₂ k₂).1| ^ γ := by
  rcases lt_trichotomy (dyadicIci n₁ k₁).1 (dyadicIci n₂ k₂).1 with hlt | heq | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact sharp_dyadic_chaining_holder_ordered hγ hK hstep hlt h2
  · rw [Subtype.ext heq, dist_self, sub_self, abs_zero]
    exact mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) (Real.rpow_nonneg le_rfl _)
  · rw [dist_comm, abs_of_pos (sub_pos.mpr hgt)]; exact sharp_dyadic_chaining_holder_ordered hγ hK hstep hgt h1

/-! ### 2. All-Order Borel–Cantelli Dyadic Regularity along `γ_m ↑ 1/2` -/

/-- Event of paths starting at `1` and satisfying sharp dyadic `γ_m`-Hölder bounds
(`γ_m = 1/2 - 1/(2(m + 3)) ↑ 1/2`) on every `[0, N]`. -/
def su2SharpGoodPathSet : Set (Set.Ici (0 : ℝ) → CompactSU 2) :=
  { ω | ω ⟨0, Set.mem_Ici.mpr le_rfl⟩ = 1 ∧
    ∀ N m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r k : ℕ, k < N * 2 ^ r →
      dist (su2EquivS3 (ω (dyadicIci r k))) (su2EquivS3 (ω (dyadicIci r (k + 1)))) ≤
        K * ((2 : ℝ) ^ (-sharpHolderExpSeq m)) ^ r }

/-- Every sharp good path belongs to the fourth-moment good path set `su2GoodPathSet`. -/
theorem su2SharpGoodPathSet_subset : su2SharpGoodPathSet ⊆ su2GoodPathSet := by
  intro ω hω
  refine ⟨hω.1, fun N m => ?_⟩
  obtain ⟨K, hK, hstep⟩ := hω.2 N 0
  refine ⟨K, hK, fun r k hk => (hstep r k hk).trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  refine pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) ?_ r
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (holderExpSeq_lt_sharpHolderExpSeq_zero m).le)

private lemma ae_not_limsup_of_half_pow {bad : ℕ → Set (Set.Ici (0 : ℝ) → CompactSU 2)}
    {c : ℝ}
    (hle : ∀ n : ℕ, su2PathMeasure (bad n) ≤ ENNReal.ofReal c * (ENNReal.ofReal (1 / 2 : ℝ)) ^ n) :
    ∀ᵐ ω ∂su2PathMeasure, ∃ n₀ : ℕ, ∀ n ≥ n₀, ω ∉ bad n := by
  have hlt1 : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hgeo : (∑' n : ℕ, ENNReal.ofReal c * (ENNReal.ofReal (1 / 2 : ℝ)) ^ n) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt1).ne')
  have hae : ∀ᵐ ω ∂su2PathMeasure, ω ∉ limsup bad atTop := by
    rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hgeo (ENNReal.tsum_le_tsum hle))
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simpa only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists] using hω

private lemma ae_sharp_dyadic_holder_bound (N m : ℕ) :
    ∀ᵐ ω ∂su2PathMeasure, ∃ K : ℝ, 0 ≤ K ∧ ∀ r k : ℕ, k < N * 2 ^ r →
      dist (su2EquivS3 (ω (dyadicIci r k))) (su2EquivS3 (ω (dyadicIci r (k + 1)))) ≤
        K * ((2 : ℝ) ^ (-sharpHolderExpSeq m)) ^ r := by
  set γ := sharpHolderExpSeq m
  have hγ0 : 0 < γ := sharpHolderExpSeq_pos m
  let M : ℕ := 2 * (m + 3)
  let bad : ℕ → Set (Set.Ici (0 : ℝ) → CompactSU 2) := fun r =>
    ⋃ k ∈ Finset.range (N * 2 ^ r),
      { ω | ((2 : ℝ) ^ (-γ)) ^ r ≤ su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) }
  have h2Mγ : (2 * M : ℝ) * γ = ((2 * m + 4 : ℕ) : ℝ) := by
    dsimp only [M, γ, sharpHolderExpSeq]
    have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
    push_cast; field_simp [hm3]; ring
  have hbad_le : ∀ r : ℕ, su2PathMeasure (bad r) ≤
      ENNReal.ofReal (su2MomentConst M * (N : ℝ)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ r := fun r => by
    have hε : 0 < ((2 : ℝ) ^ (-γ)) ^ r := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) r
    have hterm : ∀ k ∈ Finset.range (N * 2 ^ r),
        su2PathMeasure { ω | ((2 : ℝ) ^ (-γ)) ^ r ≤ su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) } ≤
          ENNReal.ofReal ((su2MomentConst M * (1 / (2 : ℝ) ^ r) ^ M) / (((2 : ℝ) ^ (-γ)) ^ r) ^ (2 * M)) := fun k _ => by
      have hdiff : |(dyadicIci r k).1 - (dyadicIci r (k + 1)).1| = 1 / (2 : ℝ) ^ r := by
        simp only [dyadicIci, Nat.cast_add, Nat.cast_one]
        rw [show (k : ℝ) / (2 : ℝ) ^ r - ((k : ℝ) + 1) / (2 : ℝ) ^ r = -(1 / (2 : ℝ) ^ r) by ring,
          abs_neg, abs_of_pos (by positivity)]
      rw [← hdiff]; exact su2PathMeasure_markov_chordal_order M hε
    calc su2PathMeasure (bad r)
        ≤ ∑ k ∈ Finset.range (N * 2 ^ r),
            su2PathMeasure { ω | ((2 : ℝ) ^ (-γ)) ^ r ≤ su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) } :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (N * 2 ^ r),
            ENNReal.ofReal ((su2MomentConst M * (1 / (2 : ℝ) ^ r) ^ M) / (((2 : ℝ) ^ (-γ)) ^ r) ^ (2 * M)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((N * 2 ^ r : ℕ) : ℝ) *
            ((su2MomentConst M * (1 / (2 : ℝ) ^ r) ^ M) / (((2 : ℝ) ^ (-γ)) ^ r) ^ (2 * M))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (su2MomentConst M * (N : ℝ)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ r := by
          rw [← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_mul (mul_nonneg (su2MomentConst_pos M).le (Nat.cast_nonneg _))]
          congr 1
          have hdenom : (((2 : ℝ) ^ (-γ)) ^ r) ^ (2 * M) = 1 / ((2 : ℝ) ^ r) ^ (2 * m + 4) := by
            have hexp : -γ * ((r * (2 * M) : ℕ) : ℝ) = -((r * (2 * m + 4) : ℕ) : ℝ) := by
              calc -γ * ((r * (2 * M) : ℕ) : ℝ)
                  = -(r : ℝ) * ((2 * (M : ℝ)) * γ) := by push_cast; ring
                _ = -(r : ℝ) * ((2 * m + 4 : ℕ) : ℝ) := by rw [h2Mγ]
                _ = -((r * (2 * m + 4) : ℕ) : ℝ) := by push_cast; ring
            rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)), ← Real.rpow_mul (by norm_num),
              hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div, pow_mul]
          have hM_eq : M = (2 * m + 4) + 2 := by dsimp only [M]; omega
          rw [hdenom, hM_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow,
            div_pow, one_pow, pow_add ((2 : ℝ) ^ r) (2 * m + 4) 2]
          have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
          have h2rm : ((2 : ℝ) ^ r) ^ (2 * m + 4) ≠ 0 := by positivity
          field_simp [h2r, h2rm]
  have hae := ae_not_limsup_of_half_pow (bad := bad) hbad_le
  filter_upwards [hae] with ω ⟨r₀, hr₀⟩
  refine ⟨max 1 (2 * (2 : ℝ) ^ (γ * (r₀ : ℝ))), le_trans zero_le_one (le_max_left _ _), fun r k hk => ?_⟩
  rw [← su2ChordalDist_eq_s3_dist]
  by_cases hr : r₀ ≤ r
  · have hnot : ω ∉ bad r := hr₀ r hr
    simp only [bad, Set.mem_iUnion, Finset.mem_range, not_exists] at hnot
    exact (not_le.mp (hnot k hk)).le.trans (le_mul_of_one_le_left
      (pow_nonneg (Real.rpow_nonneg (by norm_num) _) r) (le_max_left _ _))
  · push Not at hr
    have hdist2 : su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) ≤ 2 := by
      rw [su2ChordalDist_eq_s3_dist]; exact dist_s3_le_two _ _
    have hprod : 1 ≤ (2 : ℝ) ^ (γ * (r₀ : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ r := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by
        have hrR : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr.le
        nlinarith)
    calc su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) ≤ 2 := hdist2
      _ ≤ 2 * ((2 : ℝ) ^ (γ * (r₀ : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ r) := le_mul_of_one_le_right (by norm_num) hprod
      _ = (2 * (2 : ℝ) ^ (γ * (r₀ : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ r := by ring
      _ ≤ max 1 (2 * (2 : ℝ) ^ (γ * (r₀ : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ r :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) r)

/-- Full-measure regularity: `su2PathMeasure`-almost every sample path belongs to `su2SharpGoodPathSet`. -/
theorem su2SharpGoodPathSet_ae : ∀ᵐ ω ∂su2PathMeasure, ω ∈ su2SharpGoodPathSet := by
  have hall : ∀ᵐ ω ∂su2PathMeasure, ∀ N m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r k : ℕ, k < N * 2 ^ r →
      dist (su2EquivS3 (ω (dyadicIci r k))) (su2EquivS3 (ω (dyadicIci r (k + 1)))) ≤
        K * ((2 : ℝ) ^ (-sharpHolderExpSeq m)) ^ r :=
    ae_all_iff.mpr fun N => ae_all_iff.mpr fun m => ae_sharp_dyadic_holder_bound N m
  filter_upwards [su2PathMeasure_eval_zero_ae, hall] with ω h0 hH
  exact ⟨h0, hH⟩

/-! ### 3. Sharp Locally `γ`-Hölder (`0 < γ < 1/2`) Modification `su2SharpBrownianPath` -/

open Classical in
/-- `S³`-valued sharp locally `γ`-Hölder (`0 < γ < 1/2`) modification via dyadic limits. -/
def su2SharpBrownianPathS3 (t : Set.Ici (0 : ℝ)) (ω : Set.Ici (0 : ℝ) → CompactSU 2) : S3 :=
  if ω ∈ su2SharpGoodPathSet then limUnder atTop (fun n : ℕ => su2EquivS3 (ω (dyadicApprox n t)))
  else su2EquivS3 1

/-- **Driver's Sharp Locally `γ`-Hölder (`0 < γ < 1/2`) `SU(2)` Brownian Motion (`su2SharpBrownianPath`):**
a modification of the coordinate process on `(Set.Ici (0 : ℝ) → CompactSU 2, su2PathMeasure)` that is
indistinguishable from `su2BrownianPath`, starts deterministically at `1`, is globally continuous,
is universally locally `γ`-Hölder on `[0, N]` for EVERY `0 < γ < 1/2`, and preserves the exact
finite-dimensional distributions `su2BrownianProjFamily`. -/
def su2SharpBrownianPath (t : Set.Ici (0 : ℝ)) (ω : Set.Ici (0 : ℝ) → CompactSU 2) : CompactSU 2 :=
  su2EquivS3.symm (su2SharpBrownianPathS3 t ω)

theorem su2SharpBrownianPath_eq_su2BrownianPath_of_mem {ω : Set.Ici (0 : ℝ) → CompactSU 2}
    (hω : ω ∈ su2SharpGoodPathSet) (t : Set.Ici (0 : ℝ)) :
    su2SharpBrownianPath t ω = su2BrownianPath t ω := by
  have hω' : ω ∈ su2GoodPathSet := su2SharpGoodPathSet_subset hω
  simp [su2SharpBrownianPath, su2BrownianPath, su2SharpBrownianPathS3, su2BrownianPathS3, hω, hω']

/-- Indistinguishability: `su2SharpBrownianPath` and `su2BrownianPath` agree at ALL times `t ≥ 0`
simultaneously on a full-measure event. -/
theorem su2SharpBrownianPath_indistinguishable :
    ∀ᵐ ω ∂su2PathMeasure, ∀ t : Set.Ici (0 : ℝ), su2SharpBrownianPath t ω = su2BrownianPath t ω := by
  filter_upwards [su2SharpGoodPathSet_ae] with ω hω t
  exact su2SharpBrownianPath_eq_su2BrownianPath_of_mem hω t

/-- Pointwise modification equivalence with `su2BrownianPath`. -/
theorem su2SharpBrownianPath_ae_eq_su2BrownianPath (t : Set.Ici (0 : ℝ)) :
    su2SharpBrownianPath t =ᵐ[su2PathMeasure] su2BrownianPath t := by
  filter_upwards [su2SharpBrownianPath_indistinguishable] with ω hω
  exact hω t

/-- Modification theorem: `su2SharpBrownianPath t` agrees with the canonical coordinate `ω ↦ ω t`
almost surely under `su2PathMeasure` for EVERY `t ∈ [0, ∞)`. -/
theorem su2SharpBrownianPath_ae_eq (t : Set.Ici (0 : ℝ)) :
    su2SharpBrownianPath t =ᵐ[su2PathMeasure] (fun ω => ω t) :=
  (su2SharpBrownianPath_ae_eq_su2BrownianPath t).trans (su2BrownianPath_ae_eq t)

/-- Every sample path of `su2SharpBrownianPath` starts deterministically at `1 ∈ SU(2)`. -/
theorem su2SharpBrownianPath_zero (ω : Set.Ici (0 : ℝ) → CompactSU 2) :
    su2SharpBrownianPath ⟨0, Set.mem_Ici.mpr le_rfl⟩ ω = 1 := by
  by_cases hω : ω ∈ su2SharpGoodPathSet
  · rw [su2SharpBrownianPath_eq_su2BrownianPath_of_mem hω, su2BrownianPath_zero]
  · simp [su2SharpBrownianPath, su2SharpBrownianPathS3, hω]

/-- Global sample-path continuity: EVERY sample path of `su2SharpBrownianPath` is continuous on `[0, ∞)`. -/
theorem continuous_su2SharpBrownianPath (ω : Set.Ici (0 : ℝ) → CompactSU 2) :
    Continuous (fun t : Set.Ici (0 : ℝ) => su2SharpBrownianPath t ω) := by
  by_cases hω : ω ∈ su2SharpGoodPathSet
  · have hrew : (fun t : Set.Ici (0 : ℝ) => su2SharpBrownianPath t ω) =
        fun t => su2BrownianPath t ω := funext (su2SharpBrownianPath_eq_su2BrownianPath_of_mem hω)
    rw [hrew]; exact continuous_su2BrownianPath ω
  · have hrew : (fun t : Set.Ici (0 : ℝ) => su2SharpBrownianPath t ω) = fun _ => 1 :=
      funext fun t => by simp [su2SharpBrownianPath, su2SharpBrownianPathS3, hω]
    rw [hrew]; exact continuous_const

private lemma tendsto_su2SharpBrownianPathS3 {ω : Set.Ici (0 : ℝ) → CompactSU 2}
    (hω : ω ∈ su2SharpGoodPathSet) (t : Set.Ici (0 : ℝ)) :
    Tendsto (fun n : ℕ => su2EquivS3 (ω (dyadicApprox n t))) atTop (nhds (su2SharpBrownianPathS3 t ω)) := by
  set N : ℕ := ⌈t.1⌉₊ + 1
  obtain ⟨K, hK, hstep⟩ := hω.2 N 0
  have hγ : 0 < sharpHolderExpSeq 0 := sharpHolderExpSeq_pos 0
  set C := max 2 (K * (1 + 2 / (1 - (2 : ℝ) ^ (-sharpHolderExpSeq 0))) * (2 : ℝ) ^ (sharpHolderExpSeq 0))
  have hcauchy : CauchySeq (fun n : ℕ => su2EquivS3 (ω (dyadicApprox n t))) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hbase : Tendsto (fun n : ℕ => (2 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul 2
    have hlim0 : Tendsto (fun n : ℕ => C * (2 / (2 : ℝ) ^ n) ^ (sharpHolderExpSeq 0)) atTop (nhds 0) := by
      simpa [Real.zero_rpow hγ.ne'] using (((Real.continuous_rpow_const hγ.le).tendsto 0).comp hbase).const_mul C
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim0).2 ε hε)
    refine ⟨M, fun m hm n hn => ?_⟩
    have hmN : (dyadicApprox m t).1 ≤ (N : ℝ) := (dyadicApprox_le m t).trans (le_trans (Nat.le_ceil t.1) (by push_cast [N]; linarith))
    have hnN : (dyadicApprox n t).1 ≤ (N : ℝ) := (dyadicApprox_le n t).trans (le_trans (Nat.le_ceil t.1) (by push_cast [N]; linarith))
    have hdiff : |(dyadicApprox m t).1 - (dyadicApprox n t).1| ≤ 2 / (2 : ℝ) ^ M := by
      have h1' : 1 / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ M := div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
      have h2' : 1 / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ M := div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      rw [abs_le, show (2 : ℝ) / (2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M by ring]
      constructor <;> linarith [sub_dyadicApprox_le m t, sub_dyadicApprox_le n t, dyadicApprox_le m t, dyadicApprox_le n t]
    calc dist (su2EquivS3 (ω (dyadicApprox m t))) (su2EquivS3 (ω (dyadicApprox n t)))
        ≤ C * |(dyadicApprox m t).1 - (dyadicApprox n t).1| ^ (sharpHolderExpSeq 0) :=
          sharp_dyadic_chaining_holder (f := fun u => su2EquivS3 (ω u)) hγ hK hstep hmN hnN
      _ ≤ C * (2 / (2 : ℝ) ^ M) ^ (sharpHolderExpSeq 0) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff hγ.le) (le_trans (by norm_num) (le_max_left _ _))
      _ < ε := hM M le_rfl
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_eq : su2SharpBrownianPathS3 t ω = y := by unfold su2SharpBrownianPathS3; rw [if_pos hω]; exact hy.limUnder_eq
  rw [hlim_eq]; exact hy

/-- **Sharp Universal Local `γ`-Hölder Continuity (`0 < γ < 1/2`):**
for EVERY sample path `ω`, EVERY horizon `N : ℕ`, and EVERY `γ ∈ (0, 1/2)`, there exists `C ≥ 0`
such that `su2ChordalDist (su2SharpBrownianPath s ω) (su2SharpBrownianPath t ω) ≤ C |s - t|^γ`
for all `s, t ∈ [0, N]`. -/
theorem su2SharpBrownianPath_holder_on (ω : Set.Ici (0 : ℝ) → CompactSU 2) (N : ℕ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ2 : γ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : Set.Ici (0 : ℝ), s.1 ≤ (N : ℝ) → t.1 ≤ (N : ℝ) →
      su2ChordalDist (su2SharpBrownianPath s ω) (su2SharpBrownianPath t ω) ≤ C * |s.1 - t.1| ^ γ := by
  by_cases hω : ω ∈ su2SharpGoodPathSet
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * (1 / 2 - γ)))
    have hγle : γ ≤ sharpHolderExpSeq m := by
      unfold sharpHolderExpSeq
      have hgap : 0 < 1 / 2 - γ := sub_pos.mpr hγ2
      have h1 : 1 / (2 * (1 / 2 - γ)) < (m : ℝ) + 3 := lt_trans hm (by linarith)
      rw [div_lt_iff₀ (by positivity)] at h1
      have h2 : 1 / (2 * ((m : ℝ) + 3)) < 1 / 2 - γ := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    obtain ⟨K, hK, hstep⟩ := hω.2 N m
    set γm := sharpHolderExpSeq m; have hγm0 : 0 < γm := sharpHolderExpSeq_pos m
    set C₀ := max 2 (K * (1 + 2 / (1 - (2 : ℝ) ^ (-γm))) * (2 : ℝ) ^ γm)
    have hC₀_nn : 0 ≤ C₀ := le_trans (by norm_num) (le_max_left _ _)
    refine ⟨C₀, hC₀_nn, fun s t hsN htN => ?_⟩
    rw [su2ChordalDist_eq_s3_dist]
    have hlimL : Tendsto (fun n => dist (su2EquivS3 (ω (dyadicApprox n s)))
        (su2EquivS3 (ω (dyadicApprox n t)))) atTop
        (nhds (dist (su2EquivS3 (su2SharpBrownianPath s ω)) (su2EquivS3 (su2SharpBrownianPath t ω)))) := by
      simp only [su2SharpBrownianPath, su2EquivS3.apply_symm_apply]
      exact (tendsto_su2SharpBrownianPathS3 hω s).dist (tendsto_su2SharpBrownianPathS3 hω t)
    have hlimR : Tendsto (fun n => C₀ * |(dyadicApprox n s).1 - (dyadicApprox n t).1| ^ γm) atTop
        (nhds (C₀ * |s.1 - t.1| ^ γm)) :=
      (((Real.continuous_rpow_const hγm0.le).tendsto _).comp
        (((tendsto_dyadicApprox s).sub (tendsto_dyadicApprox t)).abs)).const_mul C₀
    have hbound_γm : dist (su2EquivS3 (su2SharpBrownianPath s ω)) (su2EquivS3 (su2SharpBrownianPath t ω)) ≤
        C₀ * |s.1 - t.1| ^ γm :=
      le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall fun n =>
        sharp_dyadic_chaining_holder (f := fun u => su2EquivS3 (ω u)) hγm0 hK hstep
          ((dyadicApprox_le n s).trans hsN) ((dyadicApprox_le n t).trans htN))
    by_cases hst1 : |s.1 - t.1| ≤ 1
    · rcases (abs_nonneg (s.1 - t.1)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hγm0.ne'] at hbound_γm
        rw [← h0, Real.zero_rpow hγ0.ne']; exact hbound_γm
      · exact hbound_γm.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hpos hst1 hγle) hC₀_nn)
    · push Not at hst1
      calc dist (su2EquivS3 (su2SharpBrownianPath s ω)) (su2EquivS3 (su2SharpBrownianPath t ω))
          ≤ 2 := dist_s3_le_two _ _
        _ ≤ C₀ := le_max_left _ _
        _ ≤ C₀ * |s.1 - t.1| ^ γ := le_mul_of_one_le_right hC₀_nn (Real.one_le_rpow hst1.le hγ0.le)
  · refine ⟨0, le_rfl, fun s t _ _ => ?_⟩
    have h1 : su2SharpBrownianPath s ω = 1 := by simp [su2SharpBrownianPath, su2SharpBrownianPathS3, hω]
    have h2 : su2SharpBrownianPath t ω = 1 := by simp [su2SharpBrownianPath, su2SharpBrownianPathS3, hω]
    rw [h1, h2, su2ChordalDist_self]; simp

/-- Almost-sure sharp local `γ`-Hölder regularity (`0 < γ < 1/2`) directly for `su2BrownianPath`. -/
theorem su2BrownianPath_ae_sharp_holder :
    ∀ᵐ ω ∂su2PathMeasure, ∀ (N : ℕ) (γ : ℝ), 0 < γ → γ < 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : Set.Ici (0 : ℝ), s.1 ≤ (N : ℝ) → t.1 ≤ (N : ℝ) →
        su2ChordalDist (su2BrownianPath s ω) (su2BrownianPath t ω) ≤ C * |s.1 - t.1| ^ γ := by
  filter_upwards [su2SharpGoodPathSet_ae] with ω hω N γ hγ0 hγ2
  obtain ⟨C, hC, hH⟩ := su2SharpBrownianPath_holder_on ω N hγ0 hγ2
  refine ⟨C, hC, fun s t hsN htN => ?_⟩
  rw [← su2SharpBrownianPath_eq_su2BrownianPath_of_mem hω s,
    ← su2SharpBrownianPath_eq_su2BrownianPath_of_mem hω t]
  exact hH s t hsN htN

/-- Exact finite-dimensional distributions of `su2SharpBrownianPath`:
`su2PathMeasure.map (fun ω => I.restrict (fun t => su2SharpBrownianPath t ω)) = su2BrownianProjFamily I`. -/
theorem su2SharpBrownianPath_map_restrict (I : Finset (Set.Ici (0 : ℝ))) :
    su2PathMeasure.map (fun ω => I.restrict (fun t => su2SharpBrownianPath t ω)) =
      su2BrownianProjFamily I := by
  have hmod := ProbabilityTheory.map_restrict_eq_of_forall_ae_eq
    (mα := fun _ => inferInstance) (P := su2PathMeasure) (X := su2SharpBrownianPath)
    (Y := fun t ω => ω t) su2SharpBrownianPath_ae_eq I
  rw [hmod]
  exact isProjectiveLimit_su2PathMeasure I

/-! ### 4. Master Summary Theorem -/

/-- **Master Theorem for Sharp `γ < 1/2` Hölder Regularity of Driver's `SU(2)` Brownian Motion:**
packages the all-order `O(t^m)` heat-kernel and path-space moment bounds, all-order
`ProbabilityTheory.IsKolmogorovProcess` verification, indistinguishability of `su2SharpBrownianPath`
and `su2BrownianPath`, deterministic start at `1`, global continuity, universal sharp local
`γ`-Hölder continuity for EVERY `0 < γ < 1/2`, and exact finite-dimensional distributions. -/
theorem yang_mills_2d_su2_sharp_holder_master :
    (∀ (m : ℕ) (t : ℝ), 0 < t →
      ∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure ≤ su2MomentConst m * t ^ m) ∧
    (∀ (m : ℕ) (s t : Set.Ici (0 : ℝ)),
      ∫ ω, su2ChordalDist (ω s) (ω t) ^ (2 * m) ∂su2PathMeasure ≤ su2MomentConst m * |s.1 - t.1| ^ m) ∧
    (∀ (m : ℕ), 1 ≤ m →
      ProbabilityTheory.IsKolmogorovProcess
        (fun (t : Set.Ici (0 : ℝ)) (ω : Set.Ici (0 : ℝ) → CompactSU 2) => su2EquivS3 (ω t))
        su2PathMeasure (2 * (m : ℝ)) (m : ℝ) ⟨su2MomentConst m, (su2MomentConst_pos m).le⟩) ∧
    (∀ ω, su2SharpBrownianPath ⟨0, Set.mem_Ici.mpr le_rfl⟩ ω = 1) ∧
    (∀ ω, Continuous (fun t : Set.Ici (0 : ℝ) => su2SharpBrownianPath t ω)) ∧
    (∀ (ω : Set.Ici (0 : ℝ) → CompactSU 2) (N : ℕ) (γ : ℝ), 0 < γ → γ < 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : Set.Ici (0 : ℝ), s.1 ≤ (N : ℝ) → t.1 ≤ (N : ℝ) →
        su2ChordalDist (su2SharpBrownianPath s ω) (su2SharpBrownianPath t ω) ≤ C * |s.1 - t.1| ^ γ) ∧
    (∀ t : Set.Ici (0 : ℝ), su2SharpBrownianPath t =ᵐ[su2PathMeasure] su2BrownianPath t) ∧
    (∀ I : Finset (Set.Ici (0 : ℝ)),
      su2PathMeasure.map (fun ω => I.restrict (fun t => su2SharpBrownianPath t ω)) =
        su2BrownianProjFamily I) :=
  ⟨fun m _ ht => su2_brownian_all_moments_le m ht,
    integral_su2PathMeasure_chordalDist_pow_two_mul,
    fun _ hm => isKolmogorovProcess_su2PathMeasure_all_orders hm,
    su2SharpBrownianPath_zero,
    continuous_su2SharpBrownianPath,
    fun ω N _ hγ0 hγ2 => su2SharpBrownianPath_holder_on ω N hγ0 hγ2,
    su2SharpBrownianPath_ae_eq_su2BrownianPath,
    su2SharpBrownianPath_map_restrict⟩

end
end EverythingIsALie.YangMills2D.DriverBrownian
