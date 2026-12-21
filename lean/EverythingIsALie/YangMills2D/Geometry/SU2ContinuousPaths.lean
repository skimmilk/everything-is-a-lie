/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2FourthMoment
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Kolmogorov–Chentsov Continuous and Locally `γ`-Hölder Sample Paths for `SU(2)` Brownian Motion

Builds on `YangMills2DSU2FourthMoment` to prove the existence of a globally continuous, universally
locally `γ`-Hölder (`0 < γ < 1/4`) modification of Driver's continuum Brownian motion on `SU(2)`:

1. **Deterministic dyadic chaining (`dyadic_chaining_holder`):**
   proves that dyadic step bounds `dist(f(k/2^r), f((k+1)/2^r)) ≤ K 2^{-rγ}` on `[0, N]` imply a
   global `γ`-Hölder modulus on all dyadic rationals in `[0, N]`.
2. **Borel–Cantelli dyadic regularity (`su2GoodPathSet_ae`):**
   combines the sharp `O(t²)` fourth-moment bound (`integral_su2PathMeasure_chordalDist_pow_four`)
   with Markov's inequality and Borel–Cantelli along a countable sequence `γ_m ↑ 1/4` to show that
   `su2PathMeasure`-a.e. path starts at `1` and satisfies dyadic `γ_m`-Hölder bounds on every `[0, N]`.
3. **Continuous and locally `γ`-Hölder modification (`su2BrownianPath`):**
   defines `su2BrownianPath` by dyadic Cauchy limits in complete `S³ ≅ SU(2)`, proving deterministic
   start `su2BrownianPath 0 ω = 1`, universal local `γ`-Hölder continuity (`su2BrownianPath_holder_on`)
   for EVERY `ω`, EVERY `N : ℕ`, and EVERY `0 < γ < 1/4`, global continuity
   (`continuous_su2BrownianPath`), modification equivalence (`su2BrownianPath_ae_eq`), and exact
   preservation of all finite-dimensional distributions (`su2BrownianPath_map_restrict`).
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

/-! ### 1. Deterministic Dyadic Chaining Lemma -/

private lemma dyadic_subtree_bound {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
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
      · have h2j_lt : 2 * j < N * 2 ^ (r + 1) := by
          rw [pow_succ, ← mul_assoc, mul_comm (N * 2 ^ r) 2]
          exact Nat.mul_lt_mul_of_pos_left hj (by positivity)
        have hlo' : 2 * j * 2 ^ d ≤ l := by
          have : 2 * j * 2 ^ d = j * 2 ^ (d + 1) := by rw [pow_succ']; ring
          omega
        have ih := dyadic_subtree_bound hγ hK hstep d (r + 1) (2 * j) l h2j_lt hlo' hmid
        refine ih.trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [Finset.sum_range_succ']
        have hshift : (∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-γ)) ^ (r + 1 + (i + 1))) =
            ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-γ)) ^ (r + 1 + 1 + i) :=
          Finset.sum_congr rfl fun i _ => by congr 1; omega
        rw [hshift]; exact le_add_of_nonneg_right (pow_nonneg hq_nn _)
      · have h2j1_lt : 2 * j + 1 < N * 2 ^ (r + 1) := by
          have hmul : 2 * (j + 1) ≤ 2 * (N * 2 ^ r) := Nat.mul_le_mul_left 2 hj
          have hrw : 2 * (N * 2 ^ r) = N * 2 ^ (r + 1) := by rw [pow_succ]; ring
          omega
        have h2j_lt : 2 * j < N * 2 ^ (r + 1) := by omega
        have hhi' : l < (2 * j + 1 + 1) * 2 ^ d := by
          have : (2 * j + 1 + 1) * 2 ^ d = (j + 1) * 2 ^ (d + 1) := by rw [pow_succ']; ring
          omega
        have hhop := hstep (r + 1) (2 * j) h2j_lt
        have ih := dyadic_subtree_bound hγ hK hstep d (r + 1) (2 * j + 1) l
          h2j1_lt (by omega) hhi'
        calc dist (f (dyadicIci (r + 1) (2 * j))) (f (dyadicIci (r + 1 + d) l))
            ≤ dist (f (dyadicIci (r + 1) (2 * j))) (f (dyadicIci (r + 1) (2 * j + 1))) +
              dist (f (dyadicIci (r + 1) (2 * j + 1))) (f (dyadicIci (r + 1 + d) l)) :=
              dist_triangle _ _ _
          _ ≤ K * ((2 : ℝ) ^ (-γ)) ^ (r + 1) +
              K * ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-γ)) ^ (r + 1 + 1 + i) := add_le_add hhop ih
          _ = K * ∑ i ∈ Finset.range (d + 1), ((2 : ℝ) ^ (-γ)) ^ (r + 1 + i) := by
              rw [Finset.sum_range_succ', mul_add, add_comm]
              congr 1; congr 1
              exact Finset.sum_congr rfl fun i _ => by congr 1; omega

private lemma dyadic_subtree_bound_geom {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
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
      ≤ K * ∑ i ∈ Finset.range d, q ^ (r + 1 + i) := dyadic_subtree_bound hγ hK hstep d r j l hj hlo hhi
    _ ≤ K * (q ^ r / (1 - q)) := mul_le_mul_of_nonneg_left hsum hK
    _ = (K / (1 - q)) * q ^ r := by ring

private lemma dyadic_chaining_holder_ordered {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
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
    let M : ℕ := max (max n₁ n₂) r
    have hM1 : n₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2 : n₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hMr : r ≤ M := le_max_right _ _
    let d : ℕ := M - r
    have hM_eq : r + d = M := Nat.add_sub_cancel' hMr
    let a : ℕ := k₁ * 2 ^ (M - n₁); let b : ℕ := k₂ * 2 ^ (M - n₂)
    have hs_eq : s = dyadicIci (r + d) a := by
      rw [hM_eq]; dsimp only [s, a]; rw [← dyadicIci_refine n₁ k₁ (M - n₁), Nat.add_sub_cancel' hM1]
    have ht_eq : t = dyadicIci (r + d) b := by
      rw [hM_eq]; dsimp only [t, b]; rw [← dyadicIci_refine n₂ k₂ (M - n₂), Nat.add_sub_cancel' hM2]
    have hs_val : s.1 = (a : ℝ) / (2 : ℝ) ^ (r + d) := by rw [hs_eq]; rfl
    have ht_val : t.1 = (b : ℝ) / (2 : ℝ) ^ (r + d) := by rw [ht_eq]; rfl
    let j : ℕ := a / 2 ^ d
    have hj_lo : j * 2 ^ d ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a (2 ^ d)
    have hj_hi : a < (j + 1) * 2 ^ d := by
      dsimp only [j]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
    have hj_lt : j < N * 2 ^ r := by
      have ha_lt : (a : ℝ) / (2 : ℝ) ^ (r + d) < (N : ℝ) := by rw [← hs_val]; exact lt_of_lt_of_le hs htN
      have hj_le_a : (j : ℝ) * (2 : ℝ) ^ d ≤ (a : ℝ) := by exact_mod_cast hj_lo
      have hpow : (2 : ℝ) ^ (r + d) = (2 : ℝ) ^ r * (2 : ℝ) ^ d := pow_add 2 r d
      rw [div_lt_iff₀ (by positivity), hpow] at ha_lt
      exact_mod_cast (show (j : ℝ) < (N : ℝ) * (2 : ℝ) ^ r by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity])
    have h_fs : dist (f (dyadicIci r j)) (f s) ≤ (K / (1 - q)) * q ^ r := by
      rw [hs_eq]; exact dyadic_subtree_bound_geom hγ hK hstep hj_lt hj_lo hj_hi
    have hb_lt : b < (j + 2) * 2 ^ d := by
      have hba : (b : ℝ) / (2 : ℝ) ^ (r + d) - (a : ℝ) / (2 : ℝ) ^ (r + d) < 1 / (2 : ℝ) ^ r := by
        rw [← hs_val, ← ht_val]; exact hr_hi
      have hpow : (2 : ℝ) ^ (r + d) = (2 : ℝ) ^ r * (2 : ℝ) ^ d := pow_add 2 r d
      have hba' : (b : ℝ) - (a : ℝ) < (2 : ℝ) ^ d := by
        rw [← sub_div, div_lt_div_iff₀ (by positivity) (by positivity), hpow] at hba
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ r by positivity]
      have ha' : (a : ℝ) < ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hj_hi
      exact_mod_cast (show (b : ℝ) < ((j + 2 : ℕ) : ℝ) * (2 : ℝ) ^ d by push_cast at ha' ⊢; linarith)
    have hba_lt : a < b := by
      have h1 : (a : ℝ) / (2 : ℝ) ^ (r + d) < (b : ℝ) / (2 : ℝ) ^ (r + d) := by rw [← hs_val, ← ht_val]; exact hs
      rw [div_lt_div_iff_of_pos_right (by positivity)] at h1; exact_mod_cast h1
    have h_ft : dist (f (dyadicIci r j)) (f t) ≤ K * (1 + 1 / (1 - q)) * q ^ r := by
      by_cases hb1 : b < (j + 1) * 2 ^ d
      · have h1 : dist (f (dyadicIci r j)) (f t) ≤ (K / (1 - q)) * q ^ r := by
          rw [ht_eq]; exact dyadic_subtree_bound_geom hγ hK hstep hj_lt (le_trans hj_lo hba_lt.le) hb1
        have hnn : 0 ≤ K * q ^ r := mul_nonneg hK (pow_nonneg (Real.rpow_nonneg (by norm_num) _) r)
        have heq : K * (1 + 1 / (1 - q)) * q ^ r = K * q ^ r + (K / (1 - q)) * q ^ r := by ring
        linarith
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
            have hpow : (2 : ℝ) ^ (r + d) = (2 : ℝ) ^ r * (2 : ℝ) ^ d := pow_add 2 r d
            rw [div_le_iff₀ (by positivity), hpow] at hbN
            exact_mod_cast (show ((j + 1 : ℕ) : ℝ) < (N : ℝ) * (2 : ℝ) ^ r by
              nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity])
          have hhop := hstep r j hj_lt
          have hsub : dist (f (dyadicIci r (j + 1))) (f t) ≤ (K / (1 - q)) * q ^ r := by
            rw [ht_eq]; exact dyadic_subtree_bound_geom hγ hK hstep hj1_lt hblt.le hb_lt
          calc dist (f (dyadicIci r j)) (f t)
              ≤ dist (f (dyadicIci r j)) (f (dyadicIci r (j + 1))) +
                dist (f (dyadicIci r (j + 1))) (f t) := dist_triangle _ _ _
            _ ≤ K * q ^ r + (K / (1 - q)) * q ^ r := add_le_add hhop hsub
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

private lemma dyadic_chaining_holder {f : Set.Ici (0 : ℝ) → S3} {N : ℕ} {γ K : ℝ}
    (hγ : 0 < γ) (hK : 0 ≤ K)
    (hstep : ∀ r k : ℕ, k < N * 2 ^ r →
      dist (f (dyadicIci r k)) (f (dyadicIci r (k + 1))) ≤ K * ((2 : ℝ) ^ (-γ)) ^ r)
    {n₁ k₁ n₂ k₂ : ℕ} (h1 : (dyadicIci n₁ k₁).1 ≤ (N : ℝ)) (h2 : (dyadicIci n₂ k₂).1 ≤ (N : ℝ)) :
    dist (f (dyadicIci n₁ k₁)) (f (dyadicIci n₂ k₂)) ≤
      max 2 (K * (1 + 2 / (1 - (2 : ℝ) ^ (-γ))) * (2 : ℝ) ^ γ) *
        |(dyadicIci n₁ k₁).1 - (dyadicIci n₂ k₂).1| ^ γ := by
  rcases lt_trichotomy (dyadicIci n₁ k₁).1 (dyadicIci n₂ k₂).1 with hlt | heq | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]; exact dyadic_chaining_holder_ordered hγ hK hstep hlt h2
  · rw [Subtype.ext heq, dist_self, sub_self, abs_zero]
    exact mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) (Real.rpow_nonneg le_rfl _)
  · rw [dist_comm, abs_of_pos (sub_pos.mpr hgt)]; exact dyadic_chaining_holder_ordered hγ hK hstep hgt h1

/-! ### 2. Borel–Cantelli Dyadic Regularity under `su2PathMeasure` -/

/-- Event of paths starting at `1` and satisfying dyadic `γ_m`-Hölder bounds on every `[0, N]`. -/
def su2GoodPathSet : Set (Set.Ici (0 : ℝ) → CompactSU 2) :=
  { ω | ω ⟨0, Set.mem_Ici.mpr le_rfl⟩ = 1 ∧
    ∀ N m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r k : ℕ, k < N * 2 ^ r →
      dist (su2EquivS3 (ω (dyadicIci r k))) (su2EquivS3 (ω (dyadicIci r (k + 1)))) ≤
        K * ((2 : ℝ) ^ (-holderExpSeq m)) ^ r }

private lemma ae_not_limsup_of_geom_le {bad : ℕ → Set (Set.Ici (0 : ℝ) → CompactSU 2)}
    {c r : ℝ} (hr1 : r < 1)
    (hle : ∀ n : ℕ, su2PathMeasure (bad n) ≤ ENNReal.ofReal c * (ENNReal.ofReal r) ^ n) :
    ∀ᵐ ω ∂su2PathMeasure, ∃ n₀ : ℕ, ∀ n ≥ n₀, ω ∉ bad n := by
  have hlt1 : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1
  have hgeo : (∑' n : ℕ, ENNReal.ofReal c * (ENNReal.ofReal r) ^ n) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt1).ne')
  have hae : ∀ᵐ ω ∂su2PathMeasure, ω ∉ limsup bad atTop := by
    rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hgeo (ENNReal.tsum_le_tsum hle))
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simpa only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists] using hω

private lemma ae_dyadic_holder_bound (N m : ℕ) :
    ∀ᵐ ω ∂su2PathMeasure, ∃ K : ℝ, 0 ≤ K ∧ ∀ r k : ℕ, k < N * 2 ^ r →
      dist (su2EquivS3 (ω (dyadicIci r k))) (su2EquivS3 (ω (dyadicIci r (k + 1)))) ≤
        K * ((2 : ℝ) ^ (-holderExpSeq m)) ^ r := by
  set γ := holderExpSeq m
  have hγ0 : 0 < γ := holderExpSeq_pos m
  have hγ4 : γ < 1 / 4 := holderExpSeq_lt m
  let bad : ℕ → Set (Set.Ici (0 : ℝ) → CompactSU 2) := fun r =>
    ⋃ k ∈ Finset.range (N * 2 ^ r),
      { ω | ((2 : ℝ) ^ (-γ)) ^ r ≤ su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) }
  have hbad_le : ∀ r : ℕ, su2PathMeasure (bad r) ≤
      ENNReal.ofReal ((15 / 4 : ℝ) * (N : ℝ)) * (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - 4 * γ)))) ^ r := fun r => by
    have hε : 0 < ((2 : ℝ) ^ (-γ)) ^ r := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) r
    have hterm : ∀ k ∈ Finset.range (N * 2 ^ r),
        su2PathMeasure { ω | ((2 : ℝ) ^ (-γ)) ^ r ≤ su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) } ≤
          ENNReal.ofReal (((15 / 4 : ℝ) * (1 / (2 : ℝ) ^ r) ^ 2) / (((2 : ℝ) ^ (-γ)) ^ r) ^ 4) := fun k _ => by
      have hdiff : |(dyadicIci r k).1 - (dyadicIci r (k + 1)).1| = 1 / (2 : ℝ) ^ r := by
        simp only [dyadicIci, Nat.cast_add, Nat.cast_one]
        rw [show (k : ℝ) / (2 : ℝ) ^ r - ((k : ℝ) + 1) / (2 : ℝ) ^ r = -(1 / (2 : ℝ) ^ r) by ring,
          abs_neg, abs_of_pos (by positivity)]
      rw [← hdiff]; exact su2PathMeasure_markov_chordal hε
    calc su2PathMeasure (bad r)
        ≤ ∑ k ∈ Finset.range (N * 2 ^ r),
            su2PathMeasure { ω | ((2 : ℝ) ^ (-γ)) ^ r ≤ su2ChordalDist (ω (dyadicIci r k)) (ω (dyadicIci r (k + 1))) } :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (N * 2 ^ r),
            ENNReal.ofReal (((15 / 4 : ℝ) * (1 / (2 : ℝ) ^ r) ^ 2) / (((2 : ℝ) ^ (-γ)) ^ r) ^ 4) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((N * 2 ^ r : ℕ) : ℝ) *
            (((15 / 4 : ℝ) * (1 / (2 : ℝ) ^ r) ^ 2) / (((2 : ℝ) ^ (-γ)) ^ r) ^ 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal ((15 / 4 : ℝ) * (N : ℝ)) * (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - 4 * γ)))) ^ r := by
          rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow1 : (((2 : ℝ) ^ (-γ)) ^ r) ^ 4 = (2 : ℝ) ^ (-(4 * γ) * (r : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)), ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
          have hpow2 : (2 : ℝ) ^ r = (2 : ℝ) ^ (r : ℝ) := (Real.rpow_natCast 2 r).symm
          have hpow3 : ((2 : ℝ) ^ (-(1 - 4 * γ))) ^ r = (2 : ℝ) ^ (-(1 - 4 * γ) * (r : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow1, hpow2, hpow3]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
          have h2mpos : (0 : ℝ) < (2 : ℝ) ^ (-(4 * γ) * (r : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          field_simp
          rw [mul_assoc (N : ℝ), ← Real.rpow_add (by norm_num),
            mul_assoc (N : ℝ), ← Real.rpow_add (by norm_num)]
          have hexp : (r : ℝ) + -(4 * γ * (r : ℝ)) + -((r : ℝ) * (1 - 4 * γ)) = 0 := by ring
          rw [hexp, Real.rpow_zero, mul_one]
  have hae := ae_not_limsup_of_geom_le (bad := bad)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) hbad_le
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

theorem su2GoodPathSet_ae : ∀ᵐ ω ∂su2PathMeasure, ω ∈ su2GoodPathSet := by
  have hall : ∀ᵐ ω ∂su2PathMeasure, ∀ N m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r k : ℕ, k < N * 2 ^ r →
      dist (su2EquivS3 (ω (dyadicIci r k))) (su2EquivS3 (ω (dyadicIci r (k + 1)))) ≤
        K * ((2 : ℝ) ^ (-holderExpSeq m)) ^ r :=
    ae_all_iff.mpr fun N => ae_all_iff.mpr fun m => ae_dyadic_holder_bound N m
  filter_upwards [su2PathMeasure_eval_zero_ae, hall] with ω h0 hH
  exact ⟨h0, hH⟩

/-! ### 3. Continuous and Universally Locally `γ`-Hölder Modification `su2BrownianPath` -/

open Classical in
/-- `S³`-valued continuous modification of Driver's `SU(2)` Brownian motion via dyadic limits. -/
def su2BrownianPathS3 (t : Set.Ici (0 : ℝ)) (ω : Set.Ici (0 : ℝ) → CompactSU 2) : S3 :=
  if ω ∈ su2GoodPathSet then limUnder atTop (fun n : ℕ => su2EquivS3 (ω (dyadicApprox n t)))
  else su2EquivS3 1

/-- **Driver's Continuous-Path `SU(2)` Brownian Motion (`su2BrownianPath`):**
a modification of the coordinate process on `(Set.Ici (0 : ℝ) → CompactSU 2, su2PathMeasure)` whose
EVERY sample path starts at `1`, is globally continuous, is locally `γ`-Hölder on `[0, N]` for
every `0 < γ < 1/4`, and has exact finite-dimensional distributions `su2BrownianProjFamily`. -/
def su2BrownianPath (t : Set.Ici (0 : ℝ)) (ω : Set.Ici (0 : ℝ) → CompactSU 2) : CompactSU 2 :=
  su2EquivS3.symm (su2BrownianPathS3 t ω)

private lemma tendsto_su2BrownianPathS3 {ω : Set.Ici (0 : ℝ) → CompactSU 2}
    (hω : ω ∈ su2GoodPathSet) (t : Set.Ici (0 : ℝ)) :
    Tendsto (fun n : ℕ => su2EquivS3 (ω (dyadicApprox n t))) atTop (nhds (su2BrownianPathS3 t ω)) := by
  set N : ℕ := ⌈t.1⌉₊ + 1
  obtain ⟨K, hK, hstep⟩ := hω.2 N 0
  have hγ : 0 < holderExpSeq 0 := holderExpSeq_pos 0
  set C := max 2 (K * (1 + 2 / (1 - (2 : ℝ) ^ (-holderExpSeq 0))) * (2 : ℝ) ^ (holderExpSeq 0))
  have hcauchy : CauchySeq (fun n : ℕ => su2EquivS3 (ω (dyadicApprox n t))) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hlim0 : Tendsto (fun n : ℕ => C * (2 / (2 : ℝ) ^ n) ^ (holderExpSeq 0)) atTop (nhds 0) := by
      have hbase : Tendsto (fun n : ℕ => (2 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, inv_pow] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul 2
      simpa [Real.zero_rpow hγ.ne'] using (((Real.continuous_rpow_const hγ.le).tendsto 0).comp hbase).const_mul C
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim0).2 ε hε)
    refine ⟨M, fun m hm n hn => ?_⟩
    have hmN : (dyadicApprox m t).1 ≤ (N : ℝ) :=
      (dyadicApprox_le m t).trans (le_trans (Nat.le_ceil t.1) (by push_cast [N]; linarith))
    have hnN : (dyadicApprox n t).1 ≤ (N : ℝ) :=
      (dyadicApprox_le n t).trans (le_trans (Nat.le_ceil t.1) (by push_cast [N]; linarith))
    have hch := dyadic_chaining_holder (f := fun u => su2EquivS3 (ω u)) hγ hK hstep hmN hnN
    have hdiff : |(dyadicApprox m t).1 - (dyadicApprox n t).1| ≤ 2 / (2 : ℝ) ^ M := by
      have h1' : 1 / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
      have h2' : 1 / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have h2eq : (2 : ℝ) / (2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by ring
      rw [abs_le, h2eq]; constructor <;>
        linarith [sub_dyadicApprox_le m t, sub_dyadicApprox_le n t, dyadicApprox_le m t, dyadicApprox_le n t]
    calc dist (su2EquivS3 (ω (dyadicApprox m t))) (su2EquivS3 (ω (dyadicApprox n t)))
        ≤ C * |(dyadicApprox m t).1 - (dyadicApprox n t).1| ^ (holderExpSeq 0) := hch
      _ ≤ C * (2 / (2 : ℝ) ^ M) ^ (holderExpSeq 0) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdiff hγ.le)
            (le_trans (by norm_num) (le_max_left _ _))
      _ < ε := hM M le_rfl
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_eq : su2BrownianPathS3 t ω = y := by
    unfold su2BrownianPathS3; rw [if_pos hω]; exact hy.limUnder_eq
  rw [hlim_eq]; exact hy

/-- Every sample path of `su2BrownianPath` starts deterministically at `1 ∈ SU(2)`. -/
theorem su2BrownianPath_zero (ω : Set.Ici (0 : ℝ) → CompactSU 2) :
    su2BrownianPath ⟨0, Set.mem_Ici.mpr le_rfl⟩ ω = 1 := by
  unfold su2BrownianPath su2BrownianPathS3
  by_cases hω : ω ∈ su2GoodPathSet
  · rw [if_pos hω]
    have hconst : (fun n : ℕ => su2EquivS3 (ω (dyadicApprox n ⟨0, Set.mem_Ici.mpr le_rfl⟩))) =
        fun _ => su2EquivS3 1 := funext fun n => by
      have h0 : dyadicApprox n ⟨0, Set.mem_Ici.mpr le_rfl⟩ = ⟨0, Set.mem_Ici.mpr le_rfl⟩ := by
        apply Subtype.ext; change ((⌊(2 : ℝ) ^ n * 0⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n = 0; simp
      rw [h0, hω.1]
    rw [hconst, tendsto_const_nhds.limUnder_eq, su2EquivS3.symm_apply_apply]
  · rw [if_neg hω, su2EquivS3.symm_apply_apply]

/-- **Universal Local `γ`-Hölder Continuity of `su2BrownianPath` (`0 < γ < 1/4`):**
for EVERY sample path `ω`, EVERY horizon `N : ℕ`, and EVERY `γ ∈ (0, 1/4)`, there is `C ≥ 0`
such that `su2ChordalDist (su2BrownianPath s ω) (su2BrownianPath t ω) ≤ C |s - t|^γ` for all
`s, t ∈ [0, N]`. -/
theorem su2BrownianPath_holder_on (ω : Set.Ici (0 : ℝ) → CompactSU 2) (N : ℕ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ4 : γ < 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : Set.Ici (0 : ℝ), s.1 ≤ (N : ℝ) → t.1 ≤ (N : ℝ) →
      su2ChordalDist (su2BrownianPath s ω) (su2BrownianPath t ω) ≤ C * |s.1 - t.1| ^ γ := by
  by_cases hω : ω ∈ su2GoodPathSet
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (4 * (1 / 4 - γ)))
    have hγle : γ ≤ holderExpSeq m := by
      unfold holderExpSeq
      have hgap : 0 < 1 / 4 - γ := sub_pos.mpr hγ4
      have h1 : 1 / (4 * (1 / 4 - γ)) < (m : ℝ) + 2 := lt_trans hm (by linarith)
      rw [div_lt_iff₀ (by positivity)] at h1
      have h2 : 1 / (4 * ((m : ℝ) + 2)) < 1 / 4 - γ := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    obtain ⟨K, hK, hstep⟩ := hω.2 N m
    set γm := holderExpSeq m; have hγm0 : 0 < γm := holderExpSeq_pos m
    set C₀ := max 2 (K * (1 + 2 / (1 - (2 : ℝ) ^ (-γm))) * (2 : ℝ) ^ γm)
    have hC₀_nn : 0 ≤ C₀ := le_trans (by norm_num) (le_max_left _ _)
    refine ⟨C₀, hC₀_nn, fun s t hsN htN => ?_⟩
    rw [su2ChordalDist_eq_s3_dist]
    have hlimL : Tendsto (fun n => dist (su2EquivS3 (ω (dyadicApprox n s)))
        (su2EquivS3 (ω (dyadicApprox n t)))) atTop
        (nhds (dist (su2EquivS3 (su2BrownianPath s ω)) (su2EquivS3 (su2BrownianPath t ω)))) := by
      simp only [su2BrownianPath, su2EquivS3.apply_symm_apply]
      exact (tendsto_su2BrownianPathS3 hω s).dist (tendsto_su2BrownianPathS3 hω t)
    have hlimR : Tendsto (fun n => C₀ * |(dyadicApprox n s).1 - (dyadicApprox n t).1| ^ γm) atTop
        (nhds (C₀ * |s.1 - t.1| ^ γm)) :=
      (((Real.continuous_rpow_const hγm0.le).tendsto _).comp
        (((tendsto_dyadicApprox s).sub (tendsto_dyadicApprox t)).abs)).const_mul C₀
    have hbound_γm : dist (su2EquivS3 (su2BrownianPath s ω)) (su2EquivS3 (su2BrownianPath t ω)) ≤
        C₀ * |s.1 - t.1| ^ γm :=
      le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall fun n =>
        dyadic_chaining_holder (f := fun u => su2EquivS3 (ω u)) hγm0 hK hstep
          ((dyadicApprox_le n s).trans hsN) ((dyadicApprox_le n t).trans htN))
    by_cases hst1 : |s.1 - t.1| ≤ 1
    · rcases (abs_nonneg (s.1 - t.1)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hγm0.ne'] at hbound_γm
        rw [← h0, Real.zero_rpow hγ0.ne']; exact hbound_γm
      · exact hbound_γm.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hpos hst1 hγle) hC₀_nn)
    · push Not at hst1
      calc dist (su2EquivS3 (su2BrownianPath s ω)) (su2EquivS3 (su2BrownianPath t ω))
          ≤ 2 := dist_s3_le_two _ _
        _ ≤ C₀ := le_max_left _ _
        _ ≤ C₀ * |s.1 - t.1| ^ γ := le_mul_of_one_le_right hC₀_nn (Real.one_le_rpow hst1.le hγ0.le)
  · refine ⟨0, le_rfl, fun s t _ _ => ?_⟩
    have h1 : su2BrownianPath s ω = 1 := by simp [su2BrownianPath, su2BrownianPathS3, hω]
    have h2 : su2BrownianPath t ω = 1 := by simp [su2BrownianPath, su2BrownianPathS3, hω]
    rw [h1, h2, su2ChordalDist_self]; simp

/-- **Global Sample-Path Continuity (`∀ ω, Continuous (fun t => su2BrownianPath t ω)`):**
EVERY sample path of `su2BrownianPath` is continuous on `[0, ∞)`. -/
theorem continuous_su2BrownianPath (ω : Set.Ici (0 : ℝ) → CompactSU 2) :
    Continuous (fun t : Set.Ici (0 : ℝ) => su2BrownianPath t ω) := by
  have hS3 : Continuous (fun t : Set.Ici (0 : ℝ) => su2EquivS3 (su2BrownianPath t ω)) := by
    rw [continuous_iff_continuousAt]; intro t₀
    set N : ℕ := ⌈t₀.1⌉₊ + 2
    obtain ⟨C, hC, hH⟩ := su2BrownianPath_holder_on ω N (γ := 1 / 8) (by norm_num) (by norm_num)
    rw [Metric.continuousAt_iff]; intro ε hε
    set δ : ℝ := min 1 ((ε / (C + 1)) ^ 8)
    have hδ : 0 < δ := lt_min zero_lt_one (pow_pos (div_pos hε (by linarith)) 8)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have ht_dist : |t.1 - t₀.1| < δ := by rwa [Subtype.dist_eq, Real.dist_eq] at ht
    have ht₀N : t₀.1 ≤ (N : ℝ) := le_trans (Nat.le_ceil t₀.1) (by push_cast [N]; linarith)
    have htN : t.1 ≤ (N : ℝ) := by
      have : t.1 - t₀.1 < 1 := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le ht_dist (min_le_left _ _))
      have : t₀.1 ≤ (⌈t₀.1⌉₊ : ℝ) := Nat.le_ceil t₀.1
      push_cast [N]; linarith
    have hbound := hH t t₀ htN ht₀N
    rw [su2ChordalDist_eq_s3_dist] at hbound
    have hrpow : |t.1 - t₀.1| ^ (1 / 8 : ℝ) < ε / (C + 1) := by
      have hlt2 : |t.1 - t₀.1| < (ε / (C + 1)) ^ 8 := lt_of_lt_of_le ht_dist (min_le_right _ _)
      calc |t.1 - t₀.1| ^ (1 / 8 : ℝ)
          < ((ε / (C + 1)) ^ 8) ^ (1 / 8 : ℝ) := Real.rpow_lt_rpow (abs_nonneg _) hlt2 (by norm_num)
        _ = ε / (C + 1) := by
            rw [← Real.rpow_natCast (ε / (C + 1)) 8, ← Real.rpow_mul (div_pos hε (by linarith)).le]
            norm_num
    calc dist (su2EquivS3 (su2BrownianPath t ω)) (su2EquivS3 (su2BrownianPath t₀ ω))
        ≤ C * |t.1 - t₀.1| ^ (1 / 8 : ℝ) := hbound
      _ ≤ (C + 1) * |t.1 - t₀.1| ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hrpow (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcomp : (fun t : Set.Ici (0 : ℝ) => su2BrownianPath t ω) =
      fun t => su2EquivS3.symm (su2EquivS3 (su2BrownianPath t ω)) :=
    funext fun t => (su2EquivS3.symm_apply_apply _).symm
  rw [hcomp]; exact su2EquivS3.symm.continuous.comp hS3

/-- **Modification Theorem:** `su2BrownianPath t` agrees with the canonical coordinate `ω ↦ ω t`
almost surely under `su2PathMeasure` for EVERY `t ∈ [0, ∞)`. -/
theorem su2BrownianPath_ae_eq (t : Set.Ici (0 : ℝ)) :
    su2BrownianPath t =ᵐ[su2PathMeasure] (fun ω => ω t) := by
  let bad : ℕ → Set (Set.Ici (0 : ℝ) → CompactSU 2) := fun n =>
    { ω | ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ n ≤ su2ChordalDist (ω (dyadicApprox n t)) (ω t) }
  have hbad_le : ∀ n : ℕ, su2PathMeasure (bad n) ≤
      ENNReal.ofReal (15 / 4 : ℝ) * (ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 2 : ℝ)))) ^ n := fun n => by
    have hε : 0 < ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ n :=
      pow_pos (Real.rpow_pos_of_pos (by norm_num) _) n
    refine (su2PathMeasure_markov_chordal (s := dyadicApprox n t) (t := t) hε).trans ?_
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : |(dyadicApprox n t).1 - t.1| ≤ 1 / (2 : ℝ) ^ n := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (dyadicApprox_le n t))]; exact sub_dyadicApprox_le n t
    have hstep1 : ((15 / 4 : ℝ) * |(dyadicApprox n t).1 - t.1| ^ 2) / (((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ n) ^ 4 ≤
        ((15 / 4 : ℝ) * (1 / (2 : ℝ) ^ n) ^ 2) / (((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ n) ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdiff 2)
        (by norm_num)) (by positivity)
    refine hstep1.trans_eq ?_
    have h1 : (((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ n) ^ 4 = (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have h2 : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast 2]; congr 1; push_cast; ring
    have h3 : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ n = (2 : ℝ) ^ (-(3 / 2 : ℝ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    rw [h1, one_div, inv_pow, h2, h3]
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    field_simp
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    have hexp : (2 : ℝ) * (n : ℝ) + -((n : ℝ) / 2) + -((n : ℝ) * 3 / 2) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hae_conv := ae_not_limsup_of_geom_le (bad := bad)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) hbad_le
  filter_upwards [su2GoodPathSet_ae, hae_conv] with ω hgood ⟨n₀, hn₀⟩
  have htend1 : Tendsto (fun n => su2EquivS3 (ω (dyadicApprox n t))) atTop (nhds (su2EquivS3 (ω t))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h0).2 ε hε)
    refine ⟨max n₀ n₁, fun n hn => ?_⟩
    rw [← su2ChordalDist_eq_s3_dist]
    exact lt_trans (not_le.mp (hn₀ n (le_trans (le_max_left _ _) hn)))
      (hn₁ n (le_trans (le_max_right _ _) hn))
  have heqS3 : su2BrownianPathS3 t ω = su2EquivS3 (ω t) :=
    tendsto_nhds_unique (tendsto_su2BrownianPathS3 hgood t) htend1
  unfold su2BrownianPath; rw [heqS3, su2EquivS3.symm_apply_apply]

/-- **Exact Finite-Dimensional Distributions of `su2BrownianPath`:**
the continuous-path modification `su2BrownianPath` has the exact same finite-dimensional
distributions `su2BrownianProjFamily` (hence `su2BrownianFDD`) as `su2PathMeasure`. -/
theorem su2BrownianPath_map_restrict (I : Finset (Set.Ici (0 : ℝ))) :
    su2PathMeasure.map (fun ω => I.restrict (fun t => su2BrownianPath t ω)) =
      su2BrownianProjFamily I := by
  have hmod := ProbabilityTheory.map_restrict_eq_of_forall_ae_eq
    (mα := fun _ => inferInstance) (P := su2PathMeasure) (X := su2BrownianPath)
    (Y := fun t ω => ω t) su2BrownianPath_ae_eq I
  rw [hmod]
  exact isProjectiveLimit_su2PathMeasure I

end
end EverythingIsALie.YangMills2D.DriverBrownian
