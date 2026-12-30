/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4SlabLocalization
import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4GKSMonotonicity

/-!
# 4D `ℤ₂` Lattice Gauge Theory: Large-`β` Deconfined Perimeter Law & Vanishing String Tension

Combines the low-temperature cocycle polymer expansion (`Z2D4CocyclePolymer.lean`), the
topological perimeter-vs-transverse dichotomy (`Z2D4SlabLocalization.lean`), and GKS-II
monotonicity (`Z2D4GKSMonotonicity.lean`) to prove the deconfined perimeter law on the exact
same 4D pure `ℤ₂` Wilson lattice gauge theory (`wilsonRectBulkExpect`, `wilsonRectBulkLimit`):

1. **Unconditional Finite-Volume Large-`β` Lower Bound (`wilsonRectBulkExpect_lowTemp_lower_bound`):**
   Holds for ALL boxes `[lo, lo + L]` containing `(v₀, R, T)` and ALL `2^34 * exp(-2β) < 1`.
2. **Pure Finite-Volume Perimeter Lower Bound (`wilsonRectBulkExpect_perimeter_law`,
   `wilsonRectExpectation4D_isoBox_perimeter_law`):** Holds on every box with
   `R * T ≤ (L 2 + 1) * (L 3 + 1)`, including every hypercube `[0, N]⁴` and centered cube `[-n, n]⁴`.
3. **Unconditional Infinite-Volume Perimeter Law & Vanishing String Tension
   (`wilsonRectBulkLimit_perimeter_law`, `deconfined_string_tension_vanishes`,
   `tendsto_deconfPerimCoeff_zero`):** For ALL `v₀, R, T` and `2^34 * exp(-2β) < 1`,
   `exp (-deconfPerimCoeff β * 2(R + T)) ≤ wilsonRectBulkLimit v₀ R T β ≤ 1` with
   `deconfPerimCoeff β → 0` as `β → ∞` and exact vanishing string tension.
-/

namespace SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open Filter Topology
open scoped BigOperators

/-! ### 1. Deconfined Perimeter Parameters & Unconditional Finite-Volume Lower Bound -/

/-- Asymptotic large-`β` perimeter coefficient `c₁(β) → 0` as `β → ∞`. -/
noncomputable def deconfPerimCoeff (β : ℝ) : ℝ :=
  8 * ((2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β)) /
    (1 - (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β))

/-- Transverse-piercing exponential decay base `q₂(β) = 2^20 * e * exp(-2β)`. -/
noncomputable def deconfTransRate (β : ℝ) : ℝ :=
  (2 : ℝ) ^ 20 * Real.exp 1 * Real.exp (-2 * β)

/-- Transverse-piercing prefactor `c₂(β) = 4 / (1 - q₂(β))`. -/
noncomputable def deconfTransPrefactor (β : ℝ) : ℝ :=
  4 / (1 - deconfTransRate β)

private lemma two_mul_add_one_sq_le_pow (m : ℕ) (hm : 1 ≤ m) : (2 * m + 1) ^ 2 ≤ (2 ^ 4) ^ m := by
  have hLin : ∀ k : ℕ, 1 ≤ k → 2 * k + 1 ≤ 4 ^ k := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih hk; rw [pow_succ]; omega
  calc (2 * m + 1) ^ 2 ≤ (4 ^ m) ^ 2 := Nat.pow_le_pow_left (hLin m hm) 2
    _ = (2 ^ 4) ^ m := by rw [← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring

lemma deconf_window_bounds {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β) < 1 / 256 ∧
    deconfTransRate β < 1 / 256 ∧
    0 < deconfPerimCoeff β ∧ 0 < deconfTransPrefactor β ∧ 0 < deconfTransRate β := by
  have heβ : 0 < Real.exp (-2 * β) := Real.exp_pos _
  have h1 := exp_one_le_four
  have hq1 : (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β) < 1 / 256 := by
    have : (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β) ≤ (2 : ℝ) ^ 26 * Real.exp (-2 * β) := by
      calc _ ≤ (2 : ℝ) ^ 24 * 4 * Real.exp (-2 * β) := by nlinarith
        _ = (2 : ℝ) ^ 26 * Real.exp (-2 * β) := by norm_num
    nlinarith [show (2 : ℝ) ^ 34 = 256 * (2 : ℝ) ^ 26 by norm_num]
  have hq2 : deconfTransRate β < 1 / 256 := by
    unfold deconfTransRate
    nlinarith [show (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 24 by norm_num, Real.exp_pos 1]
  refine ⟨hq1, hq2, div_pos (by positivity) (by linarith), div_pos (by norm_num) (by linarith), by unfold deconfTransRate; positivity⟩

/-- **Unconditional Finite-Volume Large-`β` Lower Bound:** Holds for EVERY box `[lo, lo + L]`
containing `(v₀, R, T)` and EVERY `β` with `2^34 * exp(-2β) < 1`. -/
theorem wilsonRectBulkExpect_lowTemp_lower_bound (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    (hIn : RectInBox lo L v₀ R T) {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    Real.exp (-deconfPerimCoeff β * (2 * (R + T : ℝ)) -
      deconfTransPrefactor β * (R * T : ℝ) * (deconfTransRate β) ^ ((L 2 + 1) * (L 3 + 1))) ≤
      wilsonRectBulkExpect lo L v₀ R T β := by
  classical
  set rect := rectPlaqAtZ4 v₀ R T; set Λ := cocyclePolymers lo L
  set S := Λ.filter (fun γ => (∑ _p ∈ γ.plaqs ∩ rect, (1 : ZMod 2)) = 1)
  have hKP := koteckyPreissCond_lowTemp lo L hLarge (abs_lowTempActivity β)
  have hAgree : ∀ γ ∈ Λ \ S, lowTempWilsonActivity rect β γ = lowTempActivity β γ := fun γ hγ => by
    have hNot1 : (∑ _p ∈ γ.plaqs ∩ rect, (1 : ZMod 2)) ≠ 1 := fun h1 =>
      (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, h1⟩)
    have h0 : (∑ _p ∈ γ.plaqs ∩ rect, (1 : ZMod 2)) = 0 := (z2_cases _).resolve_right hNot1
    simp [lowTempWilsonActivity, lowTempActivity, h0, z2Spin_zero]
  have hRatio := polymerZR_ratio_ge_of_agree_outside incompatCube_refl incompatCube_symm
    (Finset.filter_subset _ Λ) hAgree (fun γ _ => by rw [abs_lowTempWilsonActivity, abs_lowTempActivity]) hKP
  rw [wilsonRectBulkExpect_eq_polymerZR_ratio lo L v₀ R T hIn β]
  refine le_trans (Real.exp_le_exp.mpr ?_) hRatio
  set S1 := S.filter (fun γ =>
    ∃ z ∈ Finset.Icc (v₀ 2 - (γ.plaqs.card : ℤ)) (v₀ 2 + (γ.plaqs.card : ℤ)),
    ∃ t ∈ Finset.Icc (v₀ 3 - (γ.plaqs.card : ℤ)) (v₀ 3 + (γ.plaqs.card : ℤ)),
    ∃ p ∈ γ.plaqs, p ∈ wallZ v₀ R T z t ∪ wallT v₀ R T z t)
  set S2 := S.filter (fun γ => (L 2 + 1) * (L 3 + 1) ≤ γ.plaqs.card)
  have hSsub : S ⊆ S1 ∪ S2 := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hΛ, hOdd⟩
    rcases odd_cocycle_perimeter_or_transverse hIn hΛ hOdd with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
  have hSplit : (∑ γ ∈ S, |lowTempActivity β γ| * Real.exp (aLow γ)) ≤
      (∑ γ ∈ S1, lowTempActivity β γ * Real.exp (aLow γ)) +
      (∑ γ ∈ S2, lowTempActivity β γ * Real.exp (aLow γ)) := by
    simp_rw [abs_lowTempActivity]
    have hUnion : (∑ γ ∈ S1 ∪ S2, lowTempActivity β γ * Real.exp (aLow γ)) ≤
        (∑ γ ∈ S1, lowTempActivity β γ * Real.exp (aLow γ)) +
        (∑ γ ∈ S2, lowTempActivity β γ * Real.exp (aLow γ)) := by
      have hUI := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun γ => lowTempActivity β γ * Real.exp (aLow γ))
      have hInt : 0 ≤ ∑ γ ∈ S1 ∩ S2, lowTempActivity β γ * Real.exp (aLow γ) :=
        Finset.sum_nonneg fun _ _ => by unfold lowTempActivity; positivity
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by unfold lowTempActivity; positivity).trans hUnion
  set eβ := Real.exp (-2 * β); set q1 := (2 : ℝ) ^ 24 * Real.exp 1 * eβ; set q2 := deconfTransRate β
  have ⟨hq1, hq2, _, _, _⟩ := deconf_window_bounds hLarge
  have hq1_nn : 0 ≤ q1 := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 24) (Real.exp_pos 1).le) (Real.exp_pos _).le
  have hq2_nn : 0 ≤ q2 := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 20) (Real.exp_pos 1).le) (Real.exp_pos _).le
  have h8RT_nn : (0 : ℝ) ≤ 8 * (R + T : ℝ) := mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg T))
  have h2RT_nn : (0 : ℝ) ≤ 2 * (R * T : ℝ) := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg T))
  set N := (shiftedBoxPlaqs lo L).card
  have hS1 : (∑ γ ∈ S1, lowTempActivity β γ * Real.exp (aLow γ)) ≤ (deconfPerimCoeff β / 2) * (2 * (R + T : ℝ)) := by
    have hGroup : (∑ γ ∈ S1, lowTempActivity β γ * Real.exp (aLow γ)) =
        ∑ m ∈ Finset.Icc 1 N, ((S1.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 1 * eβ) ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubeClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 N)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hTerm : ∀ γ ∈ S1.filter (fun γ => γ.plaqs.card = m),
            lowTempActivity β γ * Real.exp (aLow γ) = (Real.exp 1 * eβ) ^ m := fun γ hγ => by
          rw [lowTempActivity, aLow, (Finset.mem_filter.mp hγ).2, mul_pow,
            mul_comm (Real.exp 1 ^ m), ← Real.exp_nat_mul (1 : ℝ) m, mul_one]
        rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
      · intro γ hγ; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
          Finset.card_le_card (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1⟩
    have hCount1 : ∀ m ∈ Finset.Icc 1 N, (S1.filter (fun γ => γ.plaqs.card = m)).card ≤ 8 * (R + T) * (2 ^ 24) ^ m := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      set I2 := Finset.Icc (v₀ 2 - (m : ℤ)) (v₀ 2 + (m : ℤ))
      set I3 := Finset.Icc (v₀ 3 - (m : ℤ)) (v₀ 3 + (m : ℤ))
      set Anchors := (I2 ×ˢ I3).biUnion (fun zt => wallZ v₀ R T zt.1 zt.2 ∪ wallT v₀ R T zt.1 zt.2)
      have hI2 : I2.card = 2 * m + 1 := by simp [I2]; omega
      have hI3 : I3.card = 2 * m + 1 := by simp [I3]; omega
      have hAnch : Anchors.card ≤ (2 * m + 1) ^ 2 * (4 * (R + T)) := by
        calc Anchors.card ≤ ∑ zt ∈ I2 ×ˢ I3, (wallZ v₀ R T zt.1 zt.2 ∪ wallT v₀ R T zt.1 zt.2).card := Finset.card_biUnion_le
          _ ≤ ∑ _zt ∈ I2 ×ˢ I3, 4 * (R + T) := Finset.sum_le_sum fun zt _ =>
              (Finset.card_union_le _ _).trans (by have := card_wallZ_le v₀ R T zt.1 zt.2; have := card_wallT_le v₀ R T zt.1 zt.2; omega)
          _ = (I2 ×ˢ I3).card * (4 * (R + T)) := by simp
          _ = (2 * m + 1) ^ 2 * (4 * (R + T)) := by rw [Finset.card_product, hI2, hI3, sq]
      have hMaps : ∀ γ ∈ S1.filter (fun γ => γ.plaqs.card = m),
          γ.plaqs ∈ Anchors.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m) := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hS1m, hCard⟩
        rcases Finset.mem_filter.mp hS1m with ⟨hSm, z, hz, t, ht, p, hpγ, hpW⟩
        rw [hCard] at hz ht
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_biUnion.mpr ⟨(z, t), Finset.mem_product.mpr ⟨hz, ht⟩, hpW⟩,
          mem_cubeFrontierClusters_iff.mpr ⟨(mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hSm).1).1, hCard,
            fun q hq => ⟨p, hpγ, Finset.mem_singleton_self p, γ.connected p hpγ q hq⟩⟩⟩
      calc (S1.filter (fun γ => γ.plaqs.card = m)).card
          ≤ (Anchors.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m)).card :=
            Finset.card_le_card_of_injOn CubeClusterZ4.plaqs hMaps (fun _ _ _ _ h => CubeClusterZ4.ext h)
        _ ≤ ∑ p ∈ Anchors, (cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Anchors, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by simpa using card_cubeFrontierClusters_le (shiftedBoxPlaqs lo L) m {p}
        _ = Anchors.card * (2 * (2 ^ 20) ^ m) := by simp
        _ ≤ ((2 * m + 1) ^ 2 * (4 * (R + T))) * (2 * (2 ^ 20) ^ m) := Nat.mul_le_mul_right _ hAnch
        _ = 8 * (R + T) * ((2 * m + 1) ^ 2 * (2 ^ 20) ^ m) := by ring
        _ ≤ 8 * (R + T) * ((2 ^ 4) ^ m * (2 ^ 20) ^ m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (two_mul_add_one_sq_le_pow m hm1))
        _ = 8 * (R + T) * (2 ^ 24) ^ m := by rw [← mul_pow, ← pow_add]
    rw [hGroup]
    calc _ ≤ ∑ m ∈ Finset.Icc 1 N, (8 * (R + T : ℝ)) * q1 ^ m := Finset.sum_le_sum fun m hm => by
          have hC : ((S1.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 8 * (R + T : ℝ) * ((2 : ℝ) ^ 24) ^ m := by
            exact_mod_cast hCount1 m hm
          calc _ ≤ (8 * (R + T : ℝ) * ((2 : ℝ) ^ 24) ^ m) * (Real.exp 1 * eβ) ^ m := mul_le_mul_of_nonneg_right hC (by positivity)
            _ = (8 * (R + T : ℝ)) * q1 ^ m := by
              rw [mul_assoc, ← mul_pow]; congr 2; dsimp only [q1]; ring
      _ = (8 * (R + T : ℝ)) * ∑ m ∈ Finset.Icc 1 N, q1 ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ (8 * (R + T : ℝ)) * (q1 ^ 1 / (1 - q1)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq1_nn (by linarith) 1 N) h8RT_nn
      _ = (deconfPerimCoeff β / 2) * (2 * (R + T : ℝ)) := by
        have hC1 : deconfPerimCoeff β = 8 * q1 / (1 - q1) := rfl
        rw [hC1, pow_one]; ring
  have hS2 : (∑ γ ∈ S2, lowTempActivity β γ * Real.exp (aLow γ)) ≤
      (deconfTransPrefactor β / 2) * (R * T : ℝ) * q2 ^ ((L 2 + 1) * (L 3 + 1)) := by
    set M := (L 2 + 1) * (L 3 + 1)
    have hGroup : (∑ γ ∈ S2, lowTempActivity β γ * Real.exp (aLow γ)) =
        ∑ m ∈ Finset.Icc M N, ((S2.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 1 * eβ) ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubeClusterZ4 => γ.plaqs.card) (t := Finset.Icc M N)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hTerm : ∀ γ ∈ S2.filter (fun γ => γ.plaqs.card = m),
            lowTempActivity β γ * Real.exp (aLow γ) = (Real.exp 1 * eβ) ^ m := fun γ hγ => by
          rw [lowTempActivity, aLow, (Finset.mem_filter.mp hγ).2, mul_pow,
            mul_comm (Real.exp 1 ^ m), ← Real.exp_nat_mul (1 : ℝ) m, mul_one]
        rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
      · intro γ hγ; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hγ).2,
          Finset.card_le_card (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1⟩
    have hCount2 : ∀ m : ℕ, (S2.filter (fun γ => γ.plaqs.card = m)).card ≤ 2 * (R * T) * (2 ^ 20) ^ m := fun m => by
      have hRectCard : rect.card ≤ R * T := Finset.card_image_le.trans (by simp)
      have hMaps : ∀ γ ∈ S2.filter (fun γ => γ.plaqs.card = m),
          γ.plaqs ∈ rect.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m) := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hS2m, hCard⟩
        have hSm := (Finset.mem_filter.mp hS2m).1
        have hOdd := (Finset.mem_filter.mp hSm).2
        have hNe : (γ.plaqs ∩ rect).Nonempty := by
          by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
        rcases hNe with ⟨p, hp⟩; rcases Finset.mem_inter.mp hp with ⟨hpγ, hpR⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpR, mem_cubeFrontierClusters_iff.mpr
          ⟨(mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hSm).1).1, hCard,
            fun q hq => ⟨p, hpγ, Finset.mem_singleton_self p, γ.connected p hpγ q hq⟩⟩⟩
      calc (S2.filter (fun γ => γ.plaqs.card = m)).card
          ≤ (rect.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m)).card :=
            Finset.card_le_card_of_injOn CubeClusterZ4.plaqs hMaps (fun _ _ _ _ h => CubeClusterZ4.ext h)
        _ ≤ ∑ p ∈ rect, (cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ rect, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by simpa using card_cubeFrontierClusters_le (shiftedBoxPlaqs lo L) m {p}
        _ = rect.card * (2 * (2 ^ 20) ^ m) := by simp
        _ ≤ (R * T) * (2 * (2 ^ 20) ^ m) := Nat.mul_le_mul_right _ hRectCard
        _ = 2 * (R * T) * (2 ^ 20) ^ m := by ring
    rw [hGroup]
    calc _ ≤ ∑ m ∈ Finset.Icc M N, (2 * (R * T : ℝ)) * q2 ^ m := Finset.sum_le_sum fun m _ => by
          have hC : ((S2.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 2 * (R * T : ℝ) * ((2 : ℝ) ^ 20) ^ m := by
            exact_mod_cast hCount2 m
          calc _ ≤ (2 * (R * T : ℝ) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 1 * eβ) ^ m := mul_le_mul_of_nonneg_right hC (by positivity)
            _ = (2 * (R * T : ℝ)) * q2 ^ m := by
              rw [mul_assoc, ← mul_pow]; congr 2; dsimp only [q2, deconfTransRate, eβ]; ring
      _ = (2 * (R * T : ℝ)) * ∑ m ∈ Finset.Icc M N, q2 ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (R * T : ℝ)) * (q2 ^ M / (1 - q2)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq2_nn (by linarith) M N) h2RT_nn
      _ = (deconfTransPrefactor β / 2) * (R * T : ℝ) * q2 ^ M := by
        have hC2 : deconfTransPrefactor β = 4 / (1 - q2) := rfl
        rw [hC2]; ring
  linarith

/-! ### 2. Pure Finite-Volume Perimeter Law, Bulk Limit & Vanishing String Tension -/

private lemma nat_mul_pow_le_self {q : ℝ} (hq0 : 0 ≤ q) (hqHalf : 2 * q ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) * q ^ n ≤ q := by
  intro n; induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 := ih hk
      have h2k : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
      calc ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) = ((k + 1 : ℕ) : ℝ) * q * q ^ k := by rw [pow_succ]; ring
        _ ≤ (2 * (k : ℝ)) * q * q ^ k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k hq0) (pow_nonneg hq0 k)
        _ = (2 * q) * ((k : ℝ) * q ^ k) := by ring
        _ ≤ 1 * q := mul_le_mul hqHalf hk1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 k)) zero_le_one
        _ = q := one_mul q

/-- **Pure Finite-Volume Large-`β` Perimeter Lower Bound:** On EVERY box `[lo, lo + L]` containing
`(v₀, R, T)` (`R, T ≥ 1`) with transverse area `R * T ≤ (L 2 + 1) * (L 3 + 1)` (including EVERY
hypercube `[0, N]⁴` and centered cube `[-n, n]⁴` containing `(v₀, R, T)`),
`exp (-2 * deconfPerimCoeff β * (2 * (R + T))) ≤ wilsonRectBulkExpect lo L v₀ R T β`. -/
theorem wilsonRectBulkExpect_perimeter_law (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hIn : RectInBox lo L v₀ R T)
    (hTrans : R * T ≤ (L 2 + 1) * (L 3 + 1)) {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    Real.exp (-(2 * deconfPerimCoeff β) * (2 * (R + T : ℝ))) ≤ wilsonRectBulkExpect lo L v₀ R T β := by
  have ⟨hq1, hq2, hPerimPos, _, hq2Pos⟩ := deconf_window_bounds hLarge
  refine le_trans (Real.exp_le_exp.mpr ?_) (wilsonRectBulkExpect_lowTemp_lower_bound lo L v₀ R T hIn hLarge)
  have hRT1 : 1 ≤ R * T := Nat.mul_pos hR1 hT1
  have hPow : (deconfTransRate β) ^ ((L 2 + 1) * (L 3 + 1)) ≤ (deconfTransRate β) ^ (R * T) :=
    pow_le_pow_of_le_one hq2Pos.le (by linarith) hTrans
  have hMul : (R * T : ℝ) * (deconfTransRate β) ^ (R * T) ≤ deconfTransRate β := by
    have := nat_mul_pow_le_self hq2Pos.le (by linarith) (R * T) hRT1
    rwa [Nat.cast_mul] at this
  have hTransLe : deconfTransPrefactor β * (R * T : ℝ) * (deconfTransRate β) ^ ((L 2 + 1) * (L 3 + 1)) ≤
      deconfPerimCoeff β * (2 * (R + T : ℝ)) := by
    have hq2Le1 : deconfTransRate β ≤ (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β) := by
      unfold deconfTransRate; nlinarith [show (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 24 by norm_num, Real.exp_pos 1, Real.exp_pos (-2 * β)]
    have hPrefLe : deconfTransPrefactor β * deconfTransRate β ≤ deconfPerimCoeff β := by
      unfold deconfTransPrefactor deconfPerimCoeff
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hPerimGe1 : (1 : ℝ) ≤ 2 * (R + T : ℝ) := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      linarith
    have hStep1 : deconfTransPrefactor β * (R * T : ℝ) * (deconfTransRate β) ^ ((L 2 + 1) * (L 3 + 1)) ≤
        deconfTransPrefactor β * deconfTransRate β := by
      calc _ = deconfTransPrefactor β * ((R * T : ℝ) * (deconfTransRate β) ^ ((L 2 + 1) * (L 3 + 1))) := by ring
        _ ≤ deconfTransPrefactor β * ((R * T : ℝ) * (deconfTransRate β) ^ (R * T)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) (div_nonneg (by norm_num) (by linarith))
        _ ≤ deconfTransPrefactor β * deconfTransRate β :=
            mul_le_mul_of_nonneg_left hMul (div_nonneg (by norm_num) (by linarith))
    nlinarith
  linarith

/-- **Hypercube Finite-Volume Perimeter Law for `wilsonRectExpectation4D`:** Direct corollary on
every isotropic 4D hypercube `[0, N]⁴` containing `R × T`. -/
theorem wilsonRectExpectation4D_isoBox_perimeter_law (N R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    (hR : R ≤ N) (hT : T ≤ N) (z₀ t₀ : Fin (N + 1)) {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    Real.exp (-(2 * deconfPerimCoeff β) * (2 * (R + T : ℝ))) ≤
      wilsonRectExpectation4D (isoBox N) R T hR hT z₀ t₀ β := by
  let v₀ : SiteZ4 | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => (z₀.1 : ℤ) | ⟨3, _⟩ => (t₀.1 : ℤ)
  have hIn : RectInBox (fun _ => 0) (isoBox N) v₀ R T := by
    refine ⟨le_rfl, ?_, le_rfl, ?_, Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_⟩ <;>
      simp [v₀, isoBox] <;> omega
  have hEq : wilsonRectBulkExpect (fun _ => 0) (isoBox N) v₀ R T β =
      wilsonRectExpectation4D (isoBox N) R T hR hT z₀ t₀ β := by
    rw [wilsonRectBulkExpect, dif_pos hIn, wilsonSurfaceExpect4D, wilsonRectExpectation4D]
    congr 1; refine Finset.sum_congr rfl fun U _ => ?_; congr 1
    rw [wilsonSurface4D_eq_plaq_prod, wilsonRect4D]; congr 1
    ext p; simp only [shiftedRectPlaq4D, rectPlaq4D, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨xy, rfl⟩; refine ⟨xy, ?_⟩
      apply plaq4D_ext'; funext ρ; fin_cases ρ <;> apply Fin.ext <;> simp [rectSite4D, v₀]
    · rintro ⟨xy, rfl⟩; refine ⟨xy, ?_⟩
      apply plaq4D_ext'; funext ρ; fin_cases ρ <;> apply Fin.ext <;> simp [rectSite4D, v₀]
  rw [← hEq]
  exact wilsonRectBulkExpect_perimeter_law (fun _ => 0) (isoBox N) v₀ R T hR1 hT1 hIn
    (by simp [isoBox]; nlinarith) hLarge

/-- **Unconditional Infinite-Volume `ℤ⁴` Bulk Perimeter Law:** For ALL `v₀ : SiteZ4`, ALL `R, T : ℕ`,
and ALL `β` with `2^34 * exp(-2β) < 1`, the unique bulk limit `wilsonRectBulkLimit v₀ R T β`
obeys the pure perimeter lower bound `exp (-deconfPerimCoeff β * 2(R + T)) ≤ W_∞(v₀, R, T, β) ≤ 1`. -/
theorem wilsonRectBulkLimit_perimeter_law (v₀ : SiteZ4) (R T : ℕ) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    Real.exp (-deconfPerimCoeff β * (2 * (R + T : ℝ))) ≤ wilsonRectBulkLimit v₀ R T β ∧
      wilsonRectBulkLimit v₀ R T β ≤ 1 := by
  have hβpos : 0 ≤ β := by
    by_contra hNeg; push Not at hNeg
    have hGe1 : (1 : ℝ) ≤ Real.exp (-2 * β) := Real.one_le_exp (by linarith)
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 34 by norm_num]
  have ⟨_, hq2, _, _, hq2Pos⟩ := deconf_window_bounds hLarge
  have hLim := tendsto_wilsonRectBulk_centeredBox_all_beta v₀ R T hβpos
  refine ⟨?_, (wilsonRectBulkLimit_bounds_all_beta v₀ R T hβpos).2⟩
  have hPowZero : Tendsto (fun n : ℕ => (deconfTransRate β) ^ ((2 * n + 1) * (2 * n + 1))) atTop (nhds 0) := by
    have hGrow : Tendsto (fun n : ℕ => (2 * n + 1) * (2 * n + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by nlinarith⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hq2Pos.le (by linarith)).comp hGrow
  have hLhsLim : Tendsto (fun n : ℕ => Real.exp (-deconfPerimCoeff β * (2 * (R + T : ℝ)) -
      deconfTransPrefactor β * (R * T : ℝ) * (deconfTransRate β) ^ ((2 * n + 1) * (2 * n + 1))))
      atTop (nhds (Real.exp (-deconfPerimCoeff β * (2 * (R + T : ℝ))))) := by
    have hArg : Tendsto (fun n : ℕ => -deconfPerimCoeff β * (2 * (R + T : ℝ)) -
        deconfTransPrefactor β * (R * T : ℝ) * (deconfTransRate β) ^ ((2 * n + 1) * (2 * n + 1)))
        atTop (nhds (-deconfPerimCoeff β * (2 * (R + T : ℝ)))) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (hPowZero.const_mul (deconfTransPrefactor β * (R * T : ℝ)))
    exact Real.continuous_exp.continuousAt.tendsto.comp hArg
  have hEv : ∀ᶠ n in atTop, Real.exp (-deconfPerimCoeff β * (2 * (R + T : ℝ)) -
      deconfTransPrefactor β * (R * T : ℝ) * (deconfTransRate β) ^ ((2 * n + 1) * (2 * n + 1))) ≤
      wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β := by
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ 0) (loopPadL R T 0)] with n hLe
    have hIn : RectInBox (centeredBox n).lo (centeredBox n).L v₀ R T := by
      have h0 := hLe 0; have h1 := hLe 1; have h2 := hLe 2; have h3 := hLe 3
      simp [loopPadLo, loopPadL] at h0 h1 h2 h3
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    simpa [centeredBox] using wilsonRectBulkExpect_lowTemp_lower_bound (centeredBox n).lo (centeredBox n).L v₀ R T hIn hLarge
  exact le_of_tendsto_of_tendsto hLhsLim hLim hEv

/-- **Vanishing Infinite-Volume String Tension in the Deconfined Phase (`2^34 * exp(-2β) < 1`):**
For every anchor `v₀ : SiteZ4`, `-log(W_∞(v₀, n+1, n+1, β)) / (n+1)^2 → 0` as `n → ∞`. -/
theorem deconfined_string_tension_vanishes (v₀ : SiteZ4) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    Tendsto (fun n : ℕ => -Real.log (wilsonRectBulkLimit v₀ (n + 1) (n + 1) β) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      atTop (nhds 0) := by
  have hNonneg : ∀ n : ℕ, 0 ≤ -Real.log (wilsonRectBulkLimit v₀ (n + 1) (n + 1) β) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := fun n => by
    have hB := wilsonRectBulkLimit_perimeter_law v₀ (n + 1) (n + 1) hLarge
    have hLog : Real.log (wilsonRectBulkLimit v₀ (n + 1) (n + 1) β) ≤ 0 :=
      Real.log_nonpos (le_trans (Real.exp_pos _).le hB.1) hB.2
    exact div_nonneg (by linarith) (by positivity)
  have hUpper : ∀ n : ℕ, -Real.log (wilsonRectBulkLimit v₀ (n + 1) (n + 1) β) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      4 * deconfPerimCoeff β / ((n + 1 : ℕ) : ℝ) := fun n => by
    have hB := wilsonRectBulkLimit_perimeter_law v₀ (n + 1) (n + 1) hLarge
    have hLog := Real.log_le_log (Real.exp_pos _) hB.1
    rw [Real.log_exp] at hLog
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (mul_pos hn hn) hn]
    have hCast : (2 * (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) = 4 * ((n + 1 : ℕ) : ℝ) := by ring
    nlinarith
  have hLimUpper : Tendsto (fun n : ℕ => 4 * deconfPerimCoeff β / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hGrow : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hGrow
  exact squeeze_zero hNonneg hUpper hLimUpper

/-- The deconfined perimeter coefficient vanishes as `β → ∞`. -/
theorem tendsto_deconfPerimCoeff_zero : Tendsto deconfPerimCoeff atTop (nhds 0) := by
  have hExp : Tendsto (fun β : ℝ => Real.exp (-2 * β)) atTop (nhds 0) := by
    have hNeg : Tendsto (fun β : ℝ => -2 * β) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
    exact Real.tendsto_exp_atBot.comp hNeg
  have hQ : Tendsto (fun β : ℝ => (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β)) atTop (nhds 0) := by
    simpa only [mul_zero] using hExp.const_mul ((2 : ℝ) ^ 24 * Real.exp 1)
  have hNum : Tendsto (fun β : ℝ => 8 * ((2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β))) atTop (nhds 0) := by
    simpa only [mul_zero] using hQ.const_mul 8
  have hDen : Tendsto (fun β : ℝ => 1 - (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β)) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hQ
  have hEq : deconfPerimCoeff =
      (fun β : ℝ => 8 * ((2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β))) /
      (fun β : ℝ => 1 - (2 : ℝ) ^ 24 * Real.exp 1 * Real.exp (-2 * β)) := rfl
  rw [hEq]
  simpa only [zero_div] using hNum.div hDen one_ne_zero

end SymmetryPhysics.LatticeGauge.Z2Deconfinement
