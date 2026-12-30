/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterHeatExp

/-!
# Uniform-in-`δ` `L⁴_δ` Free Green Norms and Unit-Square Decay

Builds the uniform-in-`δ` (`m * δ ≤ 1`) discrete `L^4_δ` estimates used by the fine-lattice BKAR
cluster expansion:

1. **Shell Decomposition & Free Green `L⁴_δ` Sum Bound (`freeLatticeGreen_l4_sum_le`):**
   for every `0 < δ`, `0 < m` with `m * δ ≤ 1`, and every `S : Finset (ℤ × ℤ)`,
   `δ² * ∑ z ∈ S, (freeLatticeGreen δ m z)⁴ ≤ freeGreenL4Const / m²`.
2. **Unit-Square Partition & Pair `L⁴_δ` Exponential Decay (`unitSquareSites`, `gridDist`,
   `freeLatticeGreen_unitSquare_l4_le`, `sum_exp_neg_gridDist_le`):**
   bounds the pairwise `L⁴_δ` norm of `freeLatticeGreen δ m (x - y)` between unit squares `Δ₁, Δ₂`
   by `(freeGreenSqL4Const / √m) * exp (-(m / 8) * gridDist Δ₁ Δ₂)`, with row sum `≤ 25 / √m`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Shell Decomposition on `ℤ × ℤ` and Elementary Exponential Helpers -/

/-- `L^∞` lattice norm `max |z₁| |z₂|` on `ℤ × ℤ`. -/
def linfNorm (z : ℤ × ℤ) : ℕ := max z.1.natAbs z.2.natAbs

/-- `L^∞` shell `{z ∈ ℤ² | max |z₁| |z₂| = k}` of radius `k`. -/
def shellSet (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter fun z => linfNorm z = k

theorem mem_shellSet_iff {k : ℕ} {z : ℤ × ℤ} : z ∈ shellSet k ↔ linfNorm z = k := by
  unfold shellSet linfNorm
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨⟨?_, ?_⟩, h⟩ <;> omega

theorem card_shellSet_le {k : ℕ} (hk : 1 ≤ k) : (shellSet k).card ≤ 8 * k := by
  let B : ℕ → Finset (ℤ × ℤ) := fun r => Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hcardB : ∀ r : ℕ, (B r).card = (2 * r + 1) ^ 2 := fun r => by
    simp only [B, Finset.card_product, Int.card_Icc, sq]
    have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
    rw [h]
  have hsub : shellSet k ⊆ B k \ B (k - 1) := fun z hz => by
    have hnorm := mem_shellSet_iff.mp hz
    simp only [Finset.mem_sdiff, B, Finset.mem_product, Finset.mem_Icc, linfNorm] at hnorm ⊢
    constructor
    · exact ⟨by omega, by omega⟩
    · intro ⟨h1, h2⟩; omega
  have hmono : B (k - 1) ⊆ B k := fun z hz => by
    simp only [B, Finset.mem_product, Finset.mem_Icc] at hz ⊢; omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hmono, hcardB k, hcardB (k - 1)] at hle
  have hdiff : (2 * k + 1) ^ 2 - (2 * (k - 1) + 1) ^ 2 = 8 * k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left]; ring_nf; omega
  omega

/-- Elementary bound `u * exp (-u) ≤ 1` for all `u ≥ 0`. -/
theorem mul_exp_neg_le_one {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u), one_mul]; exact h1

/-- Elementary bound `exp (-u) ≤ 1 - u / 2` for `0 ≤ u ≤ 1`. -/
theorem exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have h1 := Real.add_one_le_exp u
  have h2 : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
  rw [h2, inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
  have h3 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  nlinarith [sq_nonneg u]

/-- Geometric tail bound `∑_{k ∈ s} exp (-c * k) ≤ 2 / c` for `0 < c ≤ 1` and `s : Finset ℕ`. -/
theorem sum_exp_neg_mul_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (s : Finset ℕ) :
    ∑ k ∈ s, Real.exp (-c * (k : ℝ)) ≤ 2 / c := by
  set N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hr_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_le : Real.exp (-c) ≤ 1 - c / 2 := exp_neg_le_one_sub_half hc0.le hc1
  calc ∑ k ∈ s, Real.exp (-c * (k : ℝ))
      ≤ ∑ k ∈ Finset.range N, Real.exp (-c * (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ = ∑ k ∈ Finset.range N, (Real.exp (-c)) ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [← Real.exp_nat_mul]; congr 1; ring
    _ = (1 - (Real.exp (-c)) ^ N) / (1 - Real.exp (-c)) := by
        rw [geom_sum_eq hr_lt.ne N]
        have h1 : Real.exp (-c) - 1 ≠ 0 := by linarith
        have h2 : 1 - Real.exp (-c) ≠ 0 := by linarith
        field_simp; ring
    _ ≤ 1 / (1 - Real.exp (-c)) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-c)).le N]) (by linarith)
    _ ≤ 1 / (c / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    _ = 2 / c := by ring

/-! ### 2. Uniform-in-`δ` Free Lattice Green `L⁴_δ` Sum Bound -/

/-- Explicit universal constant for the `L⁴_δ` norm of `freeLatticeGreen δ m`. -/
def freeGreenL4Const : ℝ :=
  9 * (9 * freeGreenLogConst 1) ^ 4 + 256 * freeGreenExpConst ^ 4

theorem freeGreenL4Const_pos : 0 < freeGreenL4Const := by
  unfold freeGreenL4Const; have := freeGreenLogConst_pos 1; have := freeGreenExpConst_pos; positivity

private lemma freeLatticeGreen_l4_sum_m1 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (S : Finset (ℤ × ℤ)) :
    δ ^ 2 * ∑ z ∈ S, (freeLatticeGreen δ 1 z) ^ 4 ≤ freeGreenL4Const := by
  set R : ℕ := S.sup linfNorm
  have hS_sub : S ⊆ Finset.biUnion (Finset.range (R + 1)) shellSet := fun z hz =>
    Finset.mem_biUnion.mpr ⟨linfNorm z, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hz)),
      mem_shellSet_iff.mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (R + 1) : Set ℕ) shellSet := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun z hzi hzj => hij ((mem_shellSet_iff.mp hzi).symm.trans (mem_shellSet_iff.mp hzj))
  have hsplit : ∑ z ∈ S, (freeLatticeGreen δ 1 z) ^ 4 ≤
      ∑ k ∈ Finset.range (R + 1), ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => pow_nonneg (freeLatticeGreen_nonneg hδ zero_lt_one _) 4).trans_eq
      (Finset.sum_biUnion hdisj)
  have hC1_pos : 0 < freeGreenLogConst 1 := freeGreenLogConst_pos 1
  -- Term k = 0 (z = 0)
  have h0_le : δ ^ 2 * ∑ z ∈ shellSet 0, (freeLatticeGreen δ 1 z) ^ 4 ≤ (9 * freeGreenLogConst 1) ^ 4 := by
    have hsh0 : shellSet 0 = {(0, 0)} := by
      ext z; simp only [mem_shellSet_iff, linfNorm, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · intro h; exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]; rfl
    rw [hsh0, Finset.sum_singleton]
    have h1r : (1 : ℝ) ≤ δ ^ (-(1 : ℝ) / 8) := by
      rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hδ.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ _)]
      exact Real.rpow_le_one hδ.le hδ1 (by norm_num)
    have hG0 : freeLatticeGreen δ 1 0 ≤ 9 * freeGreenLogConst 1 * δ ^ (-(1 : ℝ) / 8) :=
      (freeLatticeGreen_zero_le_log hδ zero_lt_one).trans (by
        have hm := max_zero_neg_log_le_rpow hδ
        nlinarith [hC1_pos])
    have hpow4 : (freeLatticeGreen δ 1 0) ^ 4 ≤ (9 * freeGreenLogConst 1) ^ 4 * δ ^ (-(1 : ℝ) / 2) := by
      have h := pow_le_pow_left₀ (freeLatticeGreen_nonneg hδ zero_lt_one 0) hG0 4
      rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ.le] at h
      simpa only [show -(1 : ℝ) / 8 * (4 : ℕ) = -(1 : ℝ) / 2 by norm_num] using h
    have hδ32 : δ ^ 2 * δ ^ (-(1 : ℝ) / 2) ≤ 1 := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ, show ((2 : ℕ) : ℝ) + -(1 : ℝ) / 2 = 3 / 2 by norm_num]
      exact Real.rpow_le_one hδ.le hδ1 (by norm_num)
    calc δ ^ 2 * (freeLatticeGreen δ 1 (0, 0)) ^ 4
        ≤ δ ^ 2 * ((9 * freeGreenLogConst 1) ^ 4 * δ ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow4 (sq_nonneg δ)
      _ = (9 * freeGreenLogConst 1) ^ 4 * (δ ^ 2 * δ ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ (9 * freeGreenLogConst 1) ^ 4 * 1 := mul_le_mul_of_nonneg_left hδ32 (by positivity)
      _ = (9 * freeGreenLogConst 1) ^ 4 := mul_one _
  -- Split k ∈ [1, R] into near (δ * k ≤ 1) and far (1 < δ * k)
  let sPos := (Finset.range (R + 1)).filter (fun k : ℕ => 1 ≤ k)
  let sNear := sPos.filter (fun k : ℕ => δ * (k : ℝ) ≤ 1)
  let sFar := sPos.filter (fun k : ℕ => ¬ δ * (k : ℝ) ≤ 1)
  have hsum_pos : ∑ k ∈ Finset.range (R + 1), ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 =
      (∑ z ∈ shellSet 0, (freeLatticeGreen δ 1 z) ^ 4) +
      (∑ k ∈ sNear, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4) +
      (∑ k ∈ sFar, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4) := by
    rw [Finset.sum_range_succ', add_comm]
    have hsPos : ∑ k ∈ Finset.range R, ∑ z ∈ shellSet (k + 1), (freeLatticeGreen δ 1 z) ^ 4 =
        ∑ k ∈ sPos, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 := by
      refine Finset.sum_nbij (fun k => k + 1)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), by omega⟩)
        (fun _ _ _ _ h => by dsimp only at h; omega)
        (fun k hk => by
          rcases Finset.mem_filter.mp hk with ⟨hkr, hk1⟩
          exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := Finset.mem_range.mp hkr; omega)), by dsimp; omega⟩)
        (fun _ _ => rfl)
    rw [hsPos, ← Finset.sum_filter_add_sum_filter_not sPos (fun k => δ * (k : ℝ) ≤ 1)]; ring
  -- Near shells: δ * k ≤ 1
  have hNear_le : δ ^ 2 * ∑ k ∈ sNear, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 ≤
      8 * (9 * freeGreenLogConst 1) ^ 4 := by
    let K : ℕ := ⌊δ⁻¹⌋₊
    have hK_le : δ * (K : ℝ) ≤ 1 := by
      have h1 := Nat.floor_le (inv_nonneg.mpr hδ.le)
      have := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [mul_inv_cancel₀ hδ.ne'] at this
    have hsNear_sub : sNear ⊆ Finset.Icc 1 K := fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨hkP, hdk⟩
      have hk1 : 1 ≤ k := (Finset.mem_filter.mp hkP).2
      have hkK : k ≤ K := Nat.le_floor (by rw [← one_div, le_div_iff₀ hδ]; linarith)
      exact Finset.mem_Icc.mpr ⟨hk1, hkK⟩
    have hterm_near : ∀ k ∈ sNear,
        ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 ≤
          (9 * freeGreenLogConst 1) ^ 4 * (8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) := fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨hkP, hdk⟩
      have hk1 : 1 ≤ k := (Finset.mem_filter.mp hkP).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hdk_pos : 0 < δ * (k : ℝ) := mul_pos hδ hk_pos
      have hpt : ∀ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 ≤
          (9 * freeGreenLogConst 1) ^ 4 * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2) := fun z hz => by
        have hlinf := mem_shellSet_iff.mp hz
        have hzne : z ≠ 0 := fun h0 => by rw [h0] at hlinf; simp [linfNorm] at hlinf; omega
        have hnorm_ge : δ * (k : ℝ) ≤ euclidNorm2D (latticeScale δ z) := by
          unfold euclidNorm2D latticeScale; refine Real.le_sqrt_of_sq_le ?_
          have hmax : (k : ℝ) = max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
            have h1 : |(z.1 : ℝ)| = (z.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h2 : |(z.2 : ℝ)| = (z.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [h1, h2, ← Nat.cast_max]; exact_mod_cast hlinf.symm
          rcases le_total |(z.2 : ℝ)| |(z.1 : ℝ)| with h | h
          · rw [max_eq_left h] at hmax
            rw [hmax, mul_pow, sq_abs]; linarith [sq_nonneg (δ * (z.2 : ℝ))]
          · rw [max_eq_right h] at hmax
            rw [hmax, mul_pow, sq_abs]; linarith [sq_nonneg (δ * (z.1 : ℝ))]
        have h1r : (1 : ℝ) ≤ (δ * (k : ℝ)) ^ (-(1 : ℝ) / 8) := by
          rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hdk_pos.le,
            one_le_inv₀ (Real.rpow_pos_of_pos hdk_pos _)]
          exact Real.rpow_le_one hdk_pos.le hdk (by norm_num)
        have hG : freeLatticeGreen δ 1 z ≤ 9 * freeGreenLogConst 1 * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 8) := by
          have hlog := freeLatticeGreen_le_log hδ zero_lt_one hzne
          have hm1 : max 0 (-Real.log (euclidNorm2D (latticeScale δ z))) ≤ max 0 (-Real.log (δ * (k : ℝ))) :=
            max_le_max_left 0 (neg_le_neg (Real.log_le_log hdk_pos hnorm_ge))
          have hm2 := max_zero_neg_log_le_rpow hdk_pos
          nlinarith [hC1_pos]
        have h4 := pow_le_pow_left₀ (freeLatticeGreen_nonneg hδ zero_lt_one z) hG 4
        rw [mul_pow, ← Real.rpow_natCast ((δ * (k : ℝ)) ^ _), ← Real.rpow_mul hdk_pos.le] at h4
        simpa only [show -(1 : ℝ) / 8 * (4 : ℕ) = -(1 : ℝ) / 2 by norm_num] using h4
      calc ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4
          ≤ ∑ _z ∈ shellSet k, (9 * freeGreenLogConst 1) ^ 4 * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2) :=
            Finset.sum_le_sum hpt
        _ = ((shellSet k).card : ℝ) * ((9 * freeGreenLogConst 1) ^ 4 * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (k : ℝ)) * ((9 * freeGreenLogConst 1) ^ 4 * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_shellSet_le hk1) (by positivity)
        _ = (9 * freeGreenLogConst 1) ^ 4 * (8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) := by ring
    have hsum_k : δ ^ 2 * ∑ k ∈ sNear, 8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2) ≤ 8 := by
      have hterm_k : ∀ k ∈ sNear, δ ^ 2 * (8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) ≤ 8 * δ := fun k hk => by
        rcases Finset.mem_filter.mp hk with ⟨hkP, hdk⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hkP).2
        have hdk_pos : 0 < δ * (k : ℝ) := mul_pos hδ hk_pos
        have hpow : (δ * (k : ℝ)) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2) ≤ 1 := by
          have heq : (δ * (k : ℝ)) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2) = (δ * (k : ℝ)) ^ ((1 : ℝ) / 2) := by
            calc (δ * (k : ℝ)) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)
                = (δ * (k : ℝ)) ^ (1 : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
              _ = (δ * (k : ℝ)) ^ ((1 : ℝ) + -(1 : ℝ) / 2) := (Real.rpow_add hdk_pos _ _).symm
              _ = (δ * (k : ℝ)) ^ ((1 : ℝ) / 2) := by norm_num
          rw [heq]; exact Real.rpow_le_one hdk_pos.le hdk (by norm_num)
        calc δ ^ 2 * (8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2))
            = (8 * δ) * ((δ * (k : ℝ)) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) := by ring
          _ ≤ (8 * δ) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 8 * δ := mul_one _
      rw [Finset.mul_sum]
      calc ∑ k ∈ sNear, δ ^ 2 * (8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2))
          ≤ ∑ _k ∈ sNear, (8 * δ) := Finset.sum_le_sum hterm_k
        _ = (sNear.card : ℝ) * (8 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (8 * δ) := mul_le_mul_of_nonneg_right (by
            have hc := Finset.card_le_card hsNear_sub
            rw [Nat.card_Icc] at hc
            exact_mod_cast (by omega : sNear.card ≤ K)) (by positivity)
        _ = 8 * (δ * (K : ℝ)) := by ring
        _ ≤ 8 := by linarith
    calc δ ^ 2 * ∑ k ∈ sNear, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4
        ≤ δ ^ 2 * ∑ k ∈ sNear, (9 * freeGreenLogConst 1) ^ 4 * (8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_near) (sq_nonneg δ)
      _ = (9 * freeGreenLogConst 1) ^ 4 * (δ ^ 2 * ∑ k ∈ sNear, 8 * (k : ℝ) * (δ * (k : ℝ)) ^ (-(1 : ℝ) / 2)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (9 * freeGreenLogConst 1) ^ 4 * 8 := mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = 8 * (9 * freeGreenLogConst 1) ^ 4 := by ring
  -- Far shells: 1 < δ * k
  have hFar_le : δ ^ 2 * ∑ k ∈ sFar, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 ≤
      256 * freeGreenExpConst ^ 4 := by
    have hterm_far : ∀ k ∈ sFar,
        δ ^ 2 * ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 ≤
          32 * freeGreenExpConst ^ 4 * δ * Real.exp (-(δ / 4) * (k : ℝ)) := fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨hkP, hdk⟩
      push Not at hdk
      have hk1 : 1 ≤ k := (Finset.mem_filter.mp hkP).2
      have hpt : ∀ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 ≤
          freeGreenExpConst ^ 4 * Real.exp (-(1 / 2 : ℝ) * (δ * (k : ℝ))) := fun z hz => by
        have hlinf := mem_shellSet_iff.mp hz
        have hzne : z ≠ 0 := fun h0 => by rw [h0] at hlinf; simp [linfNorm] at hlinf; omega
        have hd_eq : max |δ * (z.1 : ℝ)| |δ * (z.2 : ℝ)| = δ * (k : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos hδ, ← mul_max_of_nonneg _ _ hδ.le]
          congr 1
          have h1 : |(z.1 : ℝ)| = (z.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h2 : |(z.2 : ℝ)| = (z.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1, h2, ← Nat.cast_max]; exact_mod_cast hlinf
        have hl1_ge : (k : ℝ) ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
          have h1 : |(z.1 : ℝ)| = (z.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h2 : |(z.2 : ℝ)| = (z.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1, h2, ← Nat.cast_add]; exact_mod_cast (by unfold linfNorm at hlinf; omega : k ≤ z.1.natAbs + z.2.natAbs)
        have hG := freeLatticeGreen_exp_le hδ zero_lt_one (by linarith) hzne
        rw [one_mul, hd_eq] at hG
        have hG' : freeLatticeGreen δ 1 z ≤ freeGreenExpConst * Real.exp (-(1 / 8 : ℝ) * (δ * (k : ℝ))) :=
          hG.trans (mul_le_mul (div_le_self freeGreenExpConst_pos.le hdk.le)
            (Real.exp_le_exp.mpr (by nlinarith [hδ])) (Real.exp_pos _).le freeGreenExpConst_pos.le)
        have h4 := pow_le_pow_left₀ (freeLatticeGreen_nonneg hδ zero_lt_one z) hG' 4
        rw [mul_pow, ← Real.exp_nat_mul] at h4
        exact h4.trans_eq (by congr 2; push_cast; ring)
      have hu := mul_exp_neg_le_one (u := (1 / 4 : ℝ) * (δ * (k : ℝ))) (by positivity)
      have hdecay : δ * (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * (δ * (k : ℝ))) ≤
          4 * Real.exp (-(δ / 4) * (k : ℝ)) := by
        have hsp : Real.exp (-(1 / 2 : ℝ) * (δ * (k : ℝ))) =
            Real.exp (-((1 / 4 : ℝ) * (δ * (k : ℝ)))) * Real.exp (-(δ / 4) * (k : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsp]; nlinarith [Real.exp_pos (-(δ / 4) * (k : ℝ))]
      calc δ ^ 2 * ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4
          ≤ δ ^ 2 * ∑ _z ∈ shellSet k, freeGreenExpConst ^ 4 * Real.exp (-(1 / 2 : ℝ) * (δ * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (sq_nonneg δ)
        _ = δ ^ 2 * (((shellSet k).card : ℝ) * (freeGreenExpConst ^ 4 * Real.exp (-(1 / 2 : ℝ) * (δ * (k : ℝ))))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ δ ^ 2 * ((8 * (k : ℝ)) * (freeGreenExpConst ^ 4 * Real.exp (-(1 / 2 : ℝ) * (δ * (k : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast card_shellSet_le hk1) (by positivity)) (sq_nonneg δ)
        _ = 8 * freeGreenExpConst ^ 4 * δ * (δ * (k : ℝ) * Real.exp (-(1 / 2 : ℝ) * (δ * (k : ℝ)))) := by ring
        _ ≤ 8 * freeGreenExpConst ^ 4 * δ * (4 * Real.exp (-(δ / 4) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ = 32 * freeGreenExpConst ^ 4 * δ * Real.exp (-(δ / 4) * (k : ℝ)) := by ring
    rw [Finset.mul_sum]
    calc ∑ k ∈ sFar, δ ^ 2 * ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4
        ≤ ∑ k ∈ sFar, 32 * freeGreenExpConst ^ 4 * δ * Real.exp (-(δ / 4) * (k : ℝ)) := Finset.sum_le_sum hterm_far
      _ = 32 * freeGreenExpConst ^ 4 * δ * ∑ k ∈ sFar, Real.exp (-(δ / 4) * (k : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 32 * freeGreenExpConst ^ 4 * δ * (2 / (δ / 4)) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_mul_le (by positivity) (by linarith) sFar) (by positivity)
      _ = 256 * freeGreenExpConst ^ 4 := by field_simp [hδ.ne']; ring
  unfold freeGreenL4Const
  have hcomb : δ ^ 2 * ∑ z ∈ S, (freeLatticeGreen δ 1 z) ^ 4 ≤
      δ ^ 2 * ∑ z ∈ shellSet 0, (freeLatticeGreen δ 1 z) ^ 4 +
      δ ^ 2 * ∑ k ∈ sNear, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 +
      δ ^ 2 * ∑ k ∈ sFar, ∑ z ∈ shellSet k, (freeLatticeGreen δ 1 z) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hsplit (sq_nonneg δ)
    rw [hsum_pos] at h1; linarith
  linarith

/-- **Uniform-in-`δ` `L⁴_δ` Free Green Sum Bound:**
for all `0 < δ`, `0 < m` with `m * δ ≤ 1`, and ANY finite set `S : Finset (ℤ × ℤ)`:
`δ² * ∑ z ∈ S, (freeLatticeGreen δ m z)⁴ ≤ freeGreenL4Const / m²`. -/
theorem freeLatticeGreen_l4_sum_le {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hmδ : m * δ ≤ 1)
    (S : Finset (ℤ × ℤ)) :
    δ ^ 2 * ∑ z ∈ S, (freeLatticeGreen δ m z) ^ 4 ≤ freeGreenL4Const / m ^ 2 := by
  have h1 := freeLatticeGreen_l4_sum_m1 (mul_pos hm hδ) hmδ S
  simp_rw [← freeLatticeGreen_scale hδ hm] at h1
  rw [mul_pow, mul_assoc] at h1
  rw [le_div_iff₀' (sq_pos_of_pos hm)]; exact h1

/-! ### 3. Unit-Square Partition and Pairwise `L⁴_δ` Exponential Decay -/

/-- Lattice sites belonging to the unit square `Δ = (a, b) ∈ ℤ²` at resolution `M` (`δ = 1/M`). -/
def unitSquareSites (M : ℕ) (Δ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico (Δ.1 * (M : ℤ)) ((Δ.1 + 1) * (M : ℤ)) ×ˢ
    Finset.Ico (Δ.2 * (M : ℤ)) ((Δ.2 + 1) * (M : ℤ))

theorem card_unitSquareSites (M : ℕ) (Δ : ℤ × ℤ) : (unitSquareSites M Δ).card = M ^ 2 := by
  simp only [unitSquareSites, Finset.card_product, Int.card_Ico, sq]
  have h1 : ((Δ.1 + 1) * (M : ℤ) - Δ.1 * (M : ℤ)).toNat = M := by
    rw [show (Δ.1 + 1) * (M : ℤ) - Δ.1 * (M : ℤ) = (M : ℤ) by ring]; simp
  have h2 : ((Δ.2 + 1) * (M : ℤ) - Δ.2 * (M : ℤ)).toNat = M := by
    rw [show (Δ.2 + 1) * (M : ℤ) - Δ.2 * (M : ℤ) = (M : ℤ) by ring]; simp
  rw [h1, h2]

/-- Grid separation between unit squares `Δ₁, Δ₂ ∈ ℤ²` (zero iff adjacent or equal, `≥ 1` otherwise). -/
def gridDist (Δ₁ Δ₂ : ℤ × ℤ) : ℕ :=
  ((Δ₁.1 - Δ₂.1).natAbs - 1) + ((Δ₁.2 - Δ₂.2).natAbs - 1)

theorem gridDist_symm (Δ₁ Δ₂ : ℤ × ℤ) : gridDist Δ₁ Δ₂ = gridDist Δ₂ Δ₁ := by
  unfold gridDist
  rw [show Δ₁.1 - Δ₂.1 = -(Δ₂.1 - Δ₁.1) by omega, show Δ₁.2 - Δ₂.2 = -(Δ₂.2 - Δ₁.2) by omega,
    Int.natAbs_neg, Int.natAbs_neg]

theorem gridDist_self (Δ : ℤ × ℤ) : gridDist Δ Δ = 0 := by simp [gridDist]

theorem unitSquareSites_coord_sep {M : ℕ} (_hM : 1 ≤ M) {Δ₁ Δ₂ x y : ℤ × ℤ}
    (hx : x ∈ unitSquareSites M Δ₁) (hy : y ∈ unitSquareSites M Δ₂) :
    (((Δ₁.1 - Δ₂.1).natAbs - 1 : ℕ) : ℝ) * (M : ℝ) ≤ |((x.1 - y.1 : ℤ) : ℝ)| ∧
    (((Δ₁.2 - Δ₂.2).natAbs - 1 : ℕ) : ℝ) * (M : ℝ) ≤ |((x.2 - y.2 : ℤ) : ℝ)| := by
  simp only [unitSquareSites, Finset.mem_product, Finset.mem_Ico] at hx hy
  have h1d : ∀ (a b u v : ℤ), a * (M : ℤ) ≤ u → u < (a + 1) * (M : ℤ) →
      b * (M : ℤ) ≤ v → v < (b + 1) * (M : ℤ) →
      (((a - b).natAbs - 1 : ℕ) : ℝ) * (M : ℝ) ≤ |((u - v : ℤ) : ℝ)| := fun a b u v hu1 hu2 hv1 hv2 => by
    have hnat : ((a - b).natAbs - 1) * M ≤ (u - v).natAbs := by
      rcases le_or_gt ((a - b).natAbs) 1 with hle | hgt
      · simp [Nat.sub_eq_zero_of_le hle]
      · rcases le_total b a with hba | hab
        · have hd : ((a - b).natAbs : ℤ) - 1 = a - b - 1 := by omega
          have hstep : (a - b - 1) * (M : ℤ) ≤ u - v := by nlinarith
          have hnatZ : ((((a - b).natAbs - 1) * M : ℕ) : ℤ) ≤ ((u - v).natAbs : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (a - b).natAbs), Nat.cast_one, hd]; omega
          exact_mod_cast hnatZ
        · have hd : ((a - b).natAbs : ℤ) - 1 = b - a - 1 := by omega
          have hstep : (b - a - 1) * (M : ℤ) ≤ v - u := by nlinarith
          have hnatZ : ((((a - b).natAbs - 1) * M : ℕ) : ℤ) ≤ ((u - v).natAbs : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (a - b).natAbs), Nat.cast_one, hd]; omega
          exact_mod_cast hnatZ
    have hcast : (((a - b).natAbs - 1 : ℕ) : ℝ) * (M : ℝ) ≤ ((u - v).natAbs : ℝ) := by exact_mod_cast hnat
    rwa [show ((u - v).natAbs : ℝ) = |((u - v : ℤ) : ℝ)| by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]] at hcast
  exact ⟨h1d Δ₁.1 Δ₂.1 x.1 y.1 hx.1.1 hx.1.2 hy.1.1 hy.1.2,
    h1d Δ₁.2 Δ₂.2 x.2 y.2 hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩

/-- Explicit constant for the pairwise unit-square `L⁴_δ` bound on `freeLatticeGreen`. -/
def freeGreenSqL4Const : ℝ := max (freeGreenL4Const ^ (1 / 4 : ℝ)) freeGreenExpConst

theorem freeGreenSqL4Const_pos : 0 < freeGreenSqL4Const :=
  lt_of_lt_of_le freeGreenExpConst_pos (le_max_right _ _)

/-- **Unit-Square Pair `L⁴_δ` Exponential Decay (`freeLatticeGreen_unitSquare_l4_le`):**
for `1 ≤ M`, `δ = (M : ℝ)⁻¹`, `1 ≤ m`, `m * δ ≤ 1`, and ANY two unit squares `Δ₁, Δ₂ ∈ ℤ²`:
`(δ⁴ ∑_{x ∈ Δ₁, y ∈ Δ₂} G_{δ,ℝ²}(x - y)⁴)^{1/4} ≤ (freeGreenSqL4Const / √m) * exp (-(m / 8) * gridDist Δ₁ Δ₂)`. -/
theorem freeLatticeGreen_unitSquare_l4_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Δ₁ Δ₂ : ℤ × ℤ) :
    let δ : ℝ := (M : ℝ)⁻¹
    (δ ^ 4 * ∑ x ∈ unitSquareSites M Δ₁, ∑ y ∈ unitSquareSites M Δ₂,
        (freeLatticeGreen δ m (x - y)) ^ 4) ^ (1 / 4 : ℝ) ≤
      (freeGreenSqL4Const / Real.sqrt m) * Real.exp (-(m / 8) * (gridDist Δ₁ Δ₂ : ℝ)) := by
  intro δ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδ : 0 < δ := inv_pos.mpr hMpos
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hcard1 : ((unitSquareSites M Δ₁).card : ℝ) = (M : ℝ) ^ 2 := by exact_mod_cast card_unitSquareSites M Δ₁
  have hcard2 : ((unitSquareSites M Δ₂).card : ℝ) = (M : ℝ) ^ 2 := by exact_mod_cast card_unitSquareSites M Δ₂
  by_cases hgd : gridDist Δ₁ Δ₂ = 0
  · rw [hgd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have hinner : ∀ x ∈ unitSquareSites M Δ₁,
        δ ^ 2 * ∑ y ∈ unitSquareSites M Δ₂, (freeLatticeGreen δ m (x - y)) ^ 4 ≤ freeGreenL4Const / m ^ 2 := fun x _ => by
      let S : Finset (ℤ × ℤ) := (unitSquareSites M Δ₂).image (fun y => x - y)
      have hrew : ∑ y ∈ unitSquareSites M Δ₂, (freeLatticeGreen δ m (x - y)) ^ 4 =
          ∑ z ∈ S, (freeLatticeGreen δ m z) ^ 4 :=
        (Finset.sum_image (f := fun z => (freeLatticeGreen δ m z) ^ 4) fun y₁ _ y₂ _ h => sub_right_inj.mp h).symm
      rw [hrew]; exact freeLatticeGreen_l4_sum_le hδ hm hmδ S
    have htot : δ ^ 4 * ∑ x ∈ unitSquareSites M Δ₁, ∑ y ∈ unitSquareSites M Δ₂, (freeLatticeGreen δ m (x - y)) ^ 4 ≤
        freeGreenL4Const / m ^ 2 := by
      calc δ ^ 4 * ∑ x ∈ unitSquareSites M Δ₁, ∑ y ∈ unitSquareSites M Δ₂, (freeLatticeGreen δ m (x - y)) ^ 4
          = δ ^ 2 * ∑ x ∈ unitSquareSites M Δ₁, (δ ^ 2 * ∑ y ∈ unitSquareSites M Δ₂, (freeLatticeGreen δ m (x - y)) ^ 4) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ δ ^ 2 * ∑ _x ∈ unitSquareSites M Δ₁, (freeGreenL4Const / m ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (sq_nonneg δ)
        _ = freeGreenL4Const / m ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard1]; dsimp only [δ]; field_simp [hMpos.ne']
    have hrpow := Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (freeLatticeGreen_nonneg hδ hm _) 4))
      htot (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine hrpow.trans ?_
    rw [Real.div_rpow freeGreenL4Const_pos.le (sq_nonneg m), ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le,
      show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg m)
  · have hgd1 : 1 ≤ gridDist Δ₁ Δ₂ := Nat.pos_of_ne_zero hgd
    have hpt : ∀ x ∈ unitSquareSites M Δ₁, ∀ y ∈ unitSquareSites M Δ₂,
        freeLatticeGreen δ m (x - y) ≤
          (freeGreenExpConst / m) * Real.exp (-(m / 8) * (gridDist Δ₁ Δ₂ : ℝ)) := fun x hx y hy => by
      obtain ⟨hsep1, hsep2⟩ := unitSquareSites_coord_sep hM hx hy
      have h1 : (((Δ₁.1 - Δ₂.1).natAbs - 1 : ℕ) : ℝ) ≤ |δ * ((x - y).1 : ℝ)| := by
        rw [abs_mul, abs_of_pos hδ]; dsimp only [δ]; rw [inv_mul_eq_div, le_div_iff₀ hMpos]
        simpa [Prod.fst_sub, Int.cast_sub] using hsep1
      have h2 : (((Δ₁.2 - Δ₂.2).natAbs - 1 : ℕ) : ℝ) ≤ |δ * ((x - y).2 : ℝ)| := by
        rw [abs_mul, abs_of_pos hδ]; dsimp only [δ]; rw [inv_mul_eq_div, le_div_iff₀ hMpos]
        simpa [Prod.snd_sub, Int.cast_sub] using hsep2
      have hmax1 : 1 ≤ max |δ * ((x - y).1 : ℝ)| |δ * ((x - y).2 : ℝ)| := by
        unfold gridDist at hgd1
        have hcase : 1 ≤ (Δ₁.1 - Δ₂.1).natAbs - 1 ∨ 1 ≤ (Δ₁.2 - Δ₂.2).natAbs - 1 := by omega
        rcases hcase with hc | hc
        · exact ((by exact_mod_cast hc : (1 : ℝ) ≤ _) |>.trans h1).trans (le_max_left _ _)
        · exact ((by exact_mod_cast hc : (1 : ℝ) ≤ _) |>.trans h2).trans (le_max_right _ _)
      have hne : x - y ≠ 0 := fun h0 => by
        rw [h0] at hmax1; simp at hmax1; linarith
      have hl1 : (gridDist Δ₁ Δ₂ : ℝ) ≤ δ * (|((x - y).1 : ℝ)| + |((x - y).2 : ℝ)|) := by
        have h1' : (((Δ₁.1 - Δ₂.1).natAbs - 1 : ℕ) : ℝ) ≤ δ * |((x - y).1 : ℝ)| := by
          rwa [abs_mul, abs_of_pos hδ] at h1
        have h2' : (((Δ₁.2 - Δ₂.2).natAbs - 1 : ℕ) : ℝ) ≤ δ * |((x - y).2 : ℝ)| := by
          rwa [abs_mul, abs_of_pos hδ] at h2
        unfold gridDist; push_cast; linarith
      exact (freeLatticeGreen_exp_le hδ hm hmδ hne).trans
        (mul_le_mul (div_le_div_of_nonneg_left freeGreenExpConst_pos.le hm (by nlinarith))
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by have := freeGreenExpConst_pos; positivity))
    set B : ℝ := (freeGreenExpConst / m) * Real.exp (-(m / 8) * (gridDist Δ₁ Δ₂ : ℝ))
    have hB_nn : 0 ≤ B := by have := freeGreenExpConst_pos; positivity
    have htot : δ ^ 4 * ∑ x ∈ unitSquareSites M Δ₁, ∑ y ∈ unitSquareSites M Δ₂, (freeLatticeGreen δ m (x - y)) ^ 4 ≤ B ^ 4 := by
      calc δ ^ 4 * ∑ x ∈ unitSquareSites M Δ₁, ∑ y ∈ unitSquareSites M Δ₂, (freeLatticeGreen δ m (x - y)) ^ 4
          ≤ δ ^ 4 * ∑ _x ∈ unitSquareSites M Δ₁, ∑ _y ∈ unitSquareSites M Δ₂, B ^ 4 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
              pow_le_pow_left₀ (freeLatticeGreen_nonneg hδ hm _) (hpt x hx y hy) 4) (by positivity)
        _ = B ^ 4 := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard1, hcard2]; dsimp only [δ]; field_simp [hMpos.ne']
    have hrpow := Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (freeLatticeGreen_nonneg hδ hm _) 4))
      htot (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hB_nn, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
    refine hrpow.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hsqrt_le : Real.sqrt m ≤ m := by
      nlinarith [Real.mul_self_sqrt hm.le, Real.sqrt_nonneg m]
    exact (div_le_div_of_nonneg_left freeGreenExpConst_pos.le (Real.sqrt_pos.mpr hm) hsqrt_le).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg m))

/-- Explicit row-sum bound for unit-square `L⁴_δ` decay (`m ≥ 8`). -/
theorem sum_exp_neg_gridDist_le {c : ℝ} (hc : 1 ≤ c) (Λ : Finset (ℤ × ℤ)) (Δ₁ : ℤ × ℤ) :
    ∑ Δ₂ ∈ Λ, Real.exp (-c * (gridDist Δ₁ Δ₂ : ℝ)) ≤ 25 := by
  have h1d : ∀ (a : ℤ) (s : Finset ℤ),
      ∑ b ∈ s, Real.exp (-c * (((a - b).natAbs - 1 : ℕ) : ℝ)) ≤ 5 := fun a s => by
    let R : ℕ := s.sup (fun b => (a - b).natAbs) + 1
    have hsub : s ⊆ Finset.Icc (a - (R : ℤ)) (a + (R : ℤ)) := fun b hb => by
      have hle := Finset.le_sup (f := fun b => (a - b).natAbs) hb
      simp only [Finset.mem_Icc]; omega
    have hle1 : ∑ b ∈ s, Real.exp (-c * (((a - b).natAbs - 1 : ℕ) : ℝ)) ≤
        ∑ b ∈ Finset.Icc (a - (R : ℤ)) (a + (R : ℤ)), Real.exp (-c * (((a - b).natAbs - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    have hshift : ∑ b ∈ Finset.Icc (a - (R : ℤ)) (a + (R : ℤ)), Real.exp (-c * (((a - b).natAbs - 1 : ℕ) : ℝ)) =
        ∑ d ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.exp (-c * ((d.natAbs - 1 : ℕ) : ℝ)) :=
      Finset.sum_nbij (fun b => a - b)
        (fun b hb => by simp only [Finset.mem_Icc] at hb ⊢; omega)
        (fun _ _ _ _ h => by dsimp only at h; omega)
        (fun d hd => ⟨a - d, Finset.mem_coe.mpr (by simp only [Finset.mem_coe, Finset.mem_Icc] at hd ⊢; omega), by dsimp; omega⟩)
        (fun _ _ => rfl)
    rw [hshift] at hle1
    have hsplit : ∑ d ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), Real.exp (-c * ((d.natAbs - 1 : ℕ) : ℝ)) ≤
        1 + 2 * ∑ k ∈ Finset.range R, Real.exp (-c * (k : ℝ)) := by
      have hIcc : Finset.Icc (-(R : ℤ)) (R : ℤ) =
          insert 0 ((Finset.range R).image (fun k => ((k + 1 : ℕ) : ℤ)) ∪
            (Finset.range R).image (fun k => -((k + 1 : ℕ) : ℤ))) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          by_cases h0 : d = 0
          · exact Or.inl h0
          · right
            rcases lt_or_gt_of_ne h0 with hlt | hgt
            · right; exact ⟨d.natAbs - 1, by omega, by omega⟩
            · left; exact ⟨d.natAbs - 1, by omega, by omega⟩
        · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
      rw [hIcc, Finset.sum_insert (by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
        rintro (⟨k, _, h⟩ | ⟨k, _, h⟩) <;> omega)]
      have hdisj : Disjoint ((Finset.range R).image (fun k => ((k + 1 : ℕ) : ℤ)))
          ((Finset.range R).image (fun k => -((k + 1 : ℕ) : ℤ))) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨k₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨k₂, _, h⟩; omega
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => by omega),
        Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp only [Int.natAbs_zero, Nat.zero_sub, Nat.cast_zero, mul_zero, Real.exp_zero,
        Int.natAbs_natCast, Int.natAbs_neg, Nat.add_sub_cancel]; linarith
    have hgeom : ∑ k ∈ Finset.range R, Real.exp (-c * (k : ℝ)) ≤ 2 := by
      have h1 : ∀ k ∈ Finset.range R, Real.exp (-c * (k : ℝ)) ≤ Real.exp (-(1 : ℝ) * (k : ℝ)) := fun k _ =>
        Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      exact (Finset.sum_le_sum h1).trans (by simpa using sum_exp_neg_mul_le zero_lt_one le_rfl (Finset.range R))
    linarith
  let s1 := Λ.image Prod.fst
  let s2 := Λ.image Prod.snd
  have hsub : Λ ⊆ s1 ×ˢ s2 := fun Δ hΔ => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hΔ, Finset.mem_image_of_mem _ hΔ⟩
  calc ∑ Δ₂ ∈ Λ, Real.exp (-c * (gridDist Δ₁ Δ₂ : ℝ))
      ≤ ∑ Δ₂ ∈ s1 ×ˢ s2, Real.exp (-c * (gridDist Δ₁ Δ₂ : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ = (∑ b₁ ∈ s1, Real.exp (-c * (((Δ₁.1 - b₁).natAbs - 1 : ℕ) : ℝ))) *
        (∑ b₂ ∈ s2, Real.exp (-c * (((Δ₁.2 - b₂).natAbs - 1 : ℕ) : ℝ))) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => ?_
        unfold gridDist; push_cast; rw [mul_add, Real.exp_add]
    _ ≤ 5 * 5 := mul_le_mul (h1d Δ₁.1 s1) (h1d Δ₁.2 s2) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)
    _ = 25 := by norm_num

end

end SymmetryPhysics.QFT2D.Phi42D
