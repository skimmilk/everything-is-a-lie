/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterTreeSum
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterKPRatio

/-!
# Kotecký–Preiss Convergence and Spatial Bulk Polymer Ratio Decay

Establishes Kotecký–Preiss convergence and volume-independent exponential decay of bulk
polymer partition-function ratio differences in the explicit `(M, Λ₀)`-free regime
`m ≥ mCluster0`:

1. **Spatial bulk polymer sum (`mCluster0`, `bulk_spatial_sum_le`, `bulk_koteckyPreissCond_half`):**
   for `m ≥ mCluster0`, `m * (M : ℝ)⁻¹ ≤ 1`, and `0 ≤ lam ≤ 1`, proves the `(M, Λ₀)`-uniform
   spatial sum bound `∑_{γ ∋ Δ₀} |bulkPolyAct γ| * exp (γ.card + polyDiam γ + 2) * γ.card ≤ 1 / 2`.
2. **Uniform bulk ratio bounds (`abs_bulkRatio_le`, `abs_bulkRatio_diff_le`):**
   proves `|bulkRatio U| ≤ exp (U.card / 2)` and
   `|bulkRatio (U_A ∪ U_B) - bulkRatio U_A * bulkRatio U_B| ≤ U_B.card * exp ((U_A.card + U_B.card) / 2) * exp (-gridDistBlock U_A U_B)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

/-! ### 1. Explicit `(M, Λ₀)`-Free Mass Threshold and Spatial Bulk Sum -/

/-- Explicit `(M, Λ₀)`-free mass threshold ensuring Kotecký–Preiss convergence and exponential decay. -/
def mCluster0 : ℝ := max 32 ((200 * bulkActConst * Real.exp 8) ^ 2)

theorem mCluster0_ge_32 : 32 ≤ mCluster0 := le_max_left _ _

theorem mCluster0_pos : 0 < mCluster0 := lt_of_lt_of_le (by norm_num) mCluster0_ge_32

theorem bulk_spatial_sum_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀) :
    ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ),
      |bulkPolyAct hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam γ| *
        Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) ≤ 1 / 2 := by
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  have hm8 : 8 ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have hsqrt_ge : 200 * bulkActConst * Real.exp 8 ≤ Real.sqrt m := by
    have h1 : (200 * bulkActConst * Real.exp 8) ^ 2 ≤ m := (le_max_right _ _).trans hm
    have hnn : 0 ≤ 200 * bulkActConst * Real.exp 8 :=
      mul_nonneg (mul_nonneg (by norm_num) bulkActConst_pos.le) (Real.exp_pos _).le
    calc 200 * bulkActConst * Real.exp 8
        = Real.sqrt ((200 * bulkActConst * Real.exp 8) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt h1
  set c : ℝ := m / 16 - 1
  set ε : ℝ := bulkActConst * Real.exp 2 / Real.sqrt m
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith
  have hε0 : 0 ≤ ε :=
    div_nonneg (mul_nonneg bulkActConst_pos.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hsmall : 50 * ε * Real.exp 2 ≤ 1 / 2 := by
    have hpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hmul : 100 * bulkActConst * Real.exp 4 ≤ Real.sqrt m := by
      have hexp : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
      have hpos_b := bulkActConst_pos
      nlinarith
    have hrew : 50 * ε * Real.exp 2 = (50 * bulkActConst * Real.exp 4) / Real.sqrt m := by
      dsimp only [ε]; rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; ring
    rw [hrew, div_le_iff₀ hpos]
    linarith
  have hterm_le : ∀ γ ∈ (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ),
      |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) ≤
      Real.exp 2 * (if hΔ : Δ₀ ∈ γ then
        ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
          ε ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
          ∏ e : ↥((toSingletons γ).erase {Δ₀}),
            Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
              (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
        else 0) := fun γ hγ => by
    have hΔ : Δ₀ ∈ γ := (Finset.mem_filter.mp hγ).2
    have hγ_box := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
    have hγ_sub : γ ⊆ Λ₀ := Finset.mem_powerset.mp hγ_box.1
    have hγ_card : 2 ≤ γ.card := hγ_box.2
    rw [dif_pos hΔ]
    have hact := abs_bulkPolyAct_le hM hm8 hmδ Λ₀ hlam0 hlam1 hγ_sub hγ_card
    set Δ_min := lexMin γ (Finset.card_pos.mp (by omega))
    have hmin_mem : Δ_min ∈ γ := lexMin_mem γ (Finset.card_pos.mp (by omega))
    have hreroot :
        (∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hmin_mem),
          (bulkActConst / Real.sqrt m) ^ (γ.card - 1) *
          ∏ e : ↥((toSingletons γ).erase {Δ_min}),
            Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
              (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) =
        ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
          (bulkActConst / Real.sqrt m) ^ (γ.card - 1) *
          ∏ e : ↥((toSingletons γ).erase {Δ₀}),
            Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
              (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      exact sum_rootedTrees_reroot_eq (Finset.mem_image_of_mem _ hmin_mem)
        (Finset.mem_image_of_mem _ hΔ)
        (fun u v => Real.exp (-(m / 16) * (gridDist (singSq u) (singSq v) : ℝ)))
        (fun u v => by rw [gridDist_symm])
    dsimp only at hact
    rw [hreroot] at hact
    have hcard_exp : (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have hpre_le : Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) ≤
        Real.exp 2 * Real.exp (2 * (γ.card : ℝ)) * Real.exp (polyDiam γ : ℝ) := by
      calc Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ)
          ≤ Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * Real.exp (γ.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_exp (Real.exp_pos _).le
        _ = Real.exp 2 * Real.exp (2 * (γ.card : ℝ)) * Real.exp (polyDiam γ : ℝ) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsum_nn : 0 ≤ ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
        (bulkActConst / Real.sqrt m) ^ (γ.card - 1) *
        ∏ e : ↥((toSingletons γ).erase {Δ₀}),
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) :=
      Finset.sum_nonneg fun _ _ =>
        mul_nonneg (pow_nonneg (div_nonneg bulkActConst_pos.le (Real.sqrt_nonneg _)) _)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    calc |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ)
        = |bulkPolyAct hM hm_pos Λ₀ lam γ| * (Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ)) := by ring
      _ ≤ (∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
            (bulkActConst / Real.sqrt m) ^ (γ.card - 1) *
            ∏ e : ↥((toSingletons γ).erase {Δ₀}),
              Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
          (Real.exp 2 * Real.exp (2 * (γ.card : ℝ)) * Real.exp (polyDiam γ : ℝ)) :=
          mul_le_mul hact hpre_le (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) hsum_nn
      _ = Real.exp 2 * ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
            (bulkActConst / Real.sqrt m) ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
            Real.exp (polyDiam γ : ℝ) *
            ∏ e : ↥((toSingletons γ).erase {Δ₀}),
              Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp 2 * ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
            ε ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
            ∏ e : ↥((toSingletons γ).erase {Δ₀}),
              Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (Real.exp_pos 2).le
          have hp' : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ) p :=
            (mem_rootedTrees_iff _ _).mp hp
          have hdiam := polyDiam_le_sum_tree_add_two hp'
          have hdiam_r : (polyDiam γ : ℝ) ≤ ∑ e : ↥((toSingletons γ).erase {Δ₀}),
              ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2) := by exact_mod_cast hdiam
          have hcardE : Fintype.card ↥((toSingletons γ).erase {Δ₀}) = γ.card - 1 := by
            rw [Fintype.card_coe]; unfold toSingletons
            rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hΔ)]
            exact congrArg (· - 1) (Finset.card_image_of_injective γ Finset.singleton_injective)
          have hexp2_prod : Real.exp 2 ^ (γ.card - 1) =
              ∏ _e : ↥((toSingletons γ).erase {Δ₀}), Real.exp 2 := by
            rw [Finset.prod_const, Finset.card_univ, hcardE]
          have hprod_split :
              (∏ e : ↥((toSingletons γ).erase {Δ₀}),
                Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                  (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) =
              Real.exp 2 ^ (γ.card - 1) *
              Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ₀}),
                ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                  (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2)) *
              ∏ e : ↥((toSingletons γ).erase {Δ₀}),
                Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                  (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
            rw [hexp2_prod, ← Finset.sum_neg_distrib, Real.exp_sum,
              ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c]; ring
          have hdiam_cancel : Real.exp (polyDiam γ : ℝ) *
              Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ₀}),
                ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                  (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2)) ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
          have hε_eq : (bulkActConst / Real.sqrt m) ^ (γ.card - 1) * Real.exp 2 ^ (γ.card - 1) =
              ε ^ (γ.card - 1) := by
            rw [← mul_pow]; congr 1; dsimp only [ε]; ring
          rw [hprod_split]
          calc (bulkActConst / Real.sqrt m) ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
                Real.exp (polyDiam γ : ℝ) *
                (Real.exp 2 ^ (γ.card - 1) *
                  Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ₀}),
                    ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                      (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2)) *
                  ∏ e : ↥((toSingletons γ).erase {Δ₀}),
                    Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                      (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))
              = (ε ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
                  ∏ e : ↥((toSingletons γ).erase {Δ₀}),
                    Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                      (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
                (Real.exp (polyDiam γ : ℝ) *
                  Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ₀}),
                    ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                      (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2))) := by
                rw [← hε_eq]; ring
            _ ≤ (ε ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
                  ∏ e : ↥((toSingletons γ).erase {Δ₀}),
                    Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                      (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hdiam_cancel
                  (mul_nonneg (mul_nonneg (pow_nonneg hε0 _) (Real.exp_pos _).le)
                    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            _ = _ := mul_one _
  calc (∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ),
        |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ))
      ≤ Real.exp 2 * rootedTreeSumGeTwo Λ₀ 2 c ε Δ₀ := by
        unfold rootedTreeSumGeTwo; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    _ ≤ Real.exp 2 * (100 * ε * Real.exp (2 * 2)) :=
        mul_le_mul_of_nonneg_left (rootedTreeSumGeTwo_le Λ₀ hc1 hε0 hsmall hΔ₀) (Real.exp_pos 2).le
    _ = (100 * bulkActConst * Real.exp 8) / Real.sqrt m := by
        dsimp only [ε]
        have hexp8 : Real.exp 2 * Real.exp 2 * Real.exp (2 * 2) = Real.exp 8 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        calc Real.exp 2 * (100 * (bulkActConst * Real.exp 2 / Real.sqrt m) * Real.exp (2 * 2))
            = (100 * bulkActConst * (Real.exp 2 * Real.exp 2 * Real.exp (2 * 2))) / Real.sqrt m := by ring
          _ = (100 * bulkActConst * Real.exp 8) / Real.sqrt m := by rw [hexp8]
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]; linarith

/-! ### 2. Kotecký–Preiss Condition and Spatial Bulk Ratio Bounds -/

theorem sum_over_hit_set_le (Λ₀ U : Finset (ℤ × ℤ))
    (f : Finset (ℤ × ℤ) → ℝ) (hf : ∀ γ, 0 ≤ f γ) :
    (∑ γ ∈ (polyBox Λ₀).filter (fun γ => ¬ Disjoint γ U), f γ) ≤
      ∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ), f γ := by
  calc (∑ γ ∈ (polyBox Λ₀).filter (fun γ => ¬ Disjoint γ U), f γ)
      ≤ ∑ γ ∈ (polyBox Λ₀).filter (fun γ => ¬ Disjoint γ U),
          ∑ Δ ∈ U, if Δ ∈ γ then f γ else 0 := Finset.sum_le_sum fun γ hγ => by
        obtain ⟨Δ, hΔγ, hΔU⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hγ).2
        calc f γ = (if Δ ∈ γ then f γ else 0) := (if_pos hΔγ).symm
          _ ≤ ∑ Δ' ∈ U, if Δ' ∈ γ then f γ else 0 :=
              Finset.single_le_sum (f := fun Δ' => if Δ' ∈ γ then f γ else 0)
                (fun Δ' _ => by by_cases h : Δ' ∈ γ <;> simp [h, hf γ]) hΔU
    _ = ∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => ¬ Disjoint γ U), if Δ ∈ γ then f γ else 0 :=
        Finset.sum_comm
    _ ≤ ∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ), f γ := Finset.sum_le_sum fun Δ _ => by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun γ _ _ => hf γ
        have h1 := Finset.mem_filter.mp hγ
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩

/-- Half-budget Kotecký–Preiss condition for `bulkPolyAct` on `polyBox Λ₀` for `m ≥ mCluster0`. -/
theorem bulk_koteckyPreissCond_half {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∀ γ₀ ∈ polyBox Λ₀,
      ∑ γ' ∈ closedNbhd polyIncompat (polyBox Λ₀) γ₀,
        ‖(bulkPolyAct hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam γ' : ℂ)‖ * Real.exp (γ'.card : ℝ) ≤
        (γ₀.card : ℝ) / 2 := fun γ₀ hγ₀ => by
  have hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
  have hγ₀_sub : γ₀ ⊆ Λ₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₀).1
  have hγ₀_ne : γ₀.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hγ₀).2; omega)
  have hnbhd : closedNbhd polyIncompat (polyBox Λ₀) γ₀ =
      (polyBox Λ₀).filter (fun γ' => ¬ Disjoint γ' γ₀) := by
    ext γ'; simp only [closedNbhd, Finset.mem_filter]
    exact and_congr_right fun _ => by rw [polyIncompat_iff_not_disjoint hγ₀_ne, disjoint_comm]
  rw [hnbhd]
  refine (sum_over_hit_set_le Λ₀ γ₀ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  calc (∑ Δ ∈ γ₀, ∑ γ' ∈ (polyBox Λ₀).filter (fun γ' => Δ ∈ γ'),
          ‖(bulkPolyAct hM hm_pos Λ₀ lam γ' : ℂ)‖ * Real.exp (γ'.card : ℝ))
      ≤ ∑ Δ ∈ γ₀, ∑ γ' ∈ (polyBox Λ₀).filter (fun γ' => Δ ∈ γ'),
          |bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) * (γ'.card : ℝ) :=
        Finset.sum_le_sum fun Δ _ => Finset.sum_le_sum fun γ' hγ' => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hcard1 : (1 : ℝ) ≤ (γ'.card : ℝ) := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ').1).2; exact_mod_cast (by omega : 1 ≤ γ'.card)
          have hexp : Real.exp (γ'.card : ℝ) ≤ Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) :=
            Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (polyDiam γ')])
          calc |bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp (γ'.card : ℝ)
              ≤ |bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) :=
                mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
            _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hcard1
    _ ≤ ∑ _Δ ∈ γ₀, ((1 : ℝ) / 2) := Finset.sum_le_sum fun Δ hΔ =>
        bulk_spatial_sum_le hM hm hmδ Λ₀ hlam0 hlam1 (hγ₀_sub hΔ)
    _ = (γ₀.card : ℝ) / 2 := by simp [div_eq_mul_inv]

/-- Uniform upper bound `|bulkRatio U| ≤ exp (U.card / 2)` for all `U ⊆ Λ₀`. -/
theorem abs_bulkRatio_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {U : Finset (ℤ × ℤ)} (hU : U ⊆ Λ₀) :
    |bulkRatio hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam U| ≤ Real.exp ((U.card : ℝ) / 2) := by
  have hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
  have hm1 : 1 ≤ m := by linarith [mCluster0_ge_32]
  have hKP_half := bulk_koteckyPreissCond_half hM hm hmδ Λ₀ hlam0 hlam1
  have hKP : KoteckyPreissCond polyIncompat (fun γ => (bulkPolyAct hM hm_pos Λ₀ lam γ : ℂ))
      (fun γ => (γ.card : ℝ)) (polyBox Λ₀) :=
    ⟨fun _ _ => Nat.cast_nonneg _, fun γ hγ => (hKP_half γ hγ).trans (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])⟩
  have hpoly_sdiff : polyBox (Λ₀ \ U) = polyBox Λ₀ \ (polyBox Λ₀).filter (fun γ => ¬ Disjoint γ U) := by
    ext γ; simp only [polyBox, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩, fun ⟨_, hnd⟩ => ?_⟩
      obtain ⟨Δ, h1, h2⟩ := Finset.not_disjoint_iff.mp hnd
      exact (Finset.mem_sdiff.mp (hsub h1)).2 h2
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      refine ⟨fun Δ hΔ => Finset.mem_sdiff.mpr ⟨hsub hΔ, fun hΔU => hnot ⟨⟨hsub, hcard⟩,
        Finset.not_disjoint_iff.mpr ⟨Δ, hΔ, hΔU⟩⟩⟩, hcard⟩
  have hnorm_eq : (|bulkRatio hM hm_pos Λ₀ lam U| : ℝ) =
      ‖polymerZ polyIncompat (fun γ => (bulkPolyAct hM hm_pos Λ₀ lam γ : ℂ)) (polyBox (Λ₀ \ U)) /
        polymerZ polyIncompat (fun γ => (bulkPolyAct hM hm_pos Λ₀ lam γ : ℂ)) (polyBox Λ₀)‖ := by
    rw [← normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ (Λ₀ \ U) rfl Finset.sdiff_subset,
      ← normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ Λ₀ rfl Finset.Subset.rfl,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]; rfl
  rw [hnorm_eq, hpoly_sdiff]
  refine (polymerZ_sdiff_ratio_le polyIncompat_refl (fun _ _ h => polyIncompat_symm h) hKP
    (Finset.filter_subset _ _)).trans (Real.exp_le_exp.mpr ?_)
  refine (sum_over_hit_set_le Λ₀ U _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  calc (∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ),
          ‖(bulkPolyAct hM hm_pos Λ₀ lam γ : ℂ)‖ * Real.exp (γ.card : ℝ))
      ≤ ∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ),
          |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) :=
        Finset.sum_le_sum fun Δ _ => Finset.sum_le_sum fun γ hγ => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hcard1 : (1 : ℝ) ≤ (γ.card : ℝ) := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2; exact_mod_cast (by omega : 1 ≤ γ.card)
          have hexp : Real.exp (γ.card : ℝ) ≤ Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) :=
            Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (polyDiam γ)])
          exact (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)).trans
            (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hcard1)
    _ ≤ ∑ _Δ ∈ U, ((1 : ℝ) / 2) := Finset.sum_le_sum fun Δ hΔ =>
        bulk_spatial_sum_le hM hm hmδ Λ₀ hlam0 hlam1 (hU hΔ)
    _ = (U.card : ℝ) / 2 := by simp [div_eq_mul_inv]

/-- **Spatial Bulk Polymer Ratio Difference Bound (`abs_bulkRatio_diff_le`):**
for all `m ≥ mCluster0`, `m * (M : ℝ)⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, and `U_A, U_B ⊆ Λ₀` with `U_A.Nonempty`:
`|bulkRatio (U_A ∪ U_B) - bulkRatio U_A * bulkRatio U_B| ≤ U_B.card * exp ((U_A.card + U_B.card) / 2) * exp (-gridDistBlock U_A U_B)`. -/
theorem abs_bulkRatio_diff_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {U_A U_B : Finset (ℤ × ℤ)} (hUA : U_A ⊆ Λ₀) (hUB : U_B ⊆ Λ₀) (hUA_ne : U_A.Nonempty) :
    |bulkRatio hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam (U_A ∪ U_B) -
        bulkRatio hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam U_A *
        bulkRatio hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam U_B| ≤
      (U_B.card : ℝ) * Real.exp (((U_A.card : ℝ) + (U_B.card : ℝ)) / 2) *
        Real.exp (-(gridDistBlock U_A U_B : ℝ)) := by
  have hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
  have hm1 : 1 ≤ m := by linarith [mCluster0_ge_32]
  let z : Finset (ℤ × ℤ) → ℂ := fun γ => (bulkPolyAct hM hm_pos Λ₀ lam γ : ℂ)
  let a : Finset (ℤ × ℤ) → ℝ := fun γ => (γ.card : ℝ)
  let w : Finset (ℤ × ℤ) → ℝ := fun γ => (γ.card : ℝ) * Real.exp (-(gridDistBlock U_A γ : ℝ))
  have hKP_half := bulk_koteckyPreissCond_half hM hm hmδ Λ₀ hlam0 hlam1
  have hKP : KoteckyPreissCond polyIncompat z a (polyBox Λ₀) :=
    ⟨fun _ _ => Nat.cast_nonneg _, fun γ hγ => (hKP_half γ hγ).trans (by linarith [Nat.cast_nonneg (α := ℝ) γ.card])⟩
  have hw_step : ∀ γ₀ ∈ polyBox Λ₀,
      ∑ γ' ∈ closedNbhd polyIncompat (polyBox Λ₀) γ₀, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤ w γ₀ := fun γ₀ hγ₀ => by
    have hγ₀_sub : γ₀ ⊆ Λ₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₀).1
    have hγ₀_ne : γ₀.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hγ₀).2; omega)
    have hnbhd : closedNbhd polyIncompat (polyBox Λ₀) γ₀ =
        (polyBox Λ₀).filter (fun γ' => ¬ Disjoint γ' γ₀) := by
      ext γ'; simp only [closedNbhd, Finset.mem_filter]
      exact and_congr_right fun _ => by rw [polyIncompat_iff_not_disjoint hγ₀_ne, disjoint_comm]
    rw [hnbhd]
    have hpt : ∀ γ' ∈ (polyBox Λ₀).filter (fun γ' => ¬ Disjoint γ' γ₀),
        ‖z γ'‖ * Real.exp (a γ') * w γ' ≤
        Real.exp (-(gridDistBlock U_A γ₀ : ℝ)) *
          (|bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) * (γ'.card : ℝ)) :=
      fun γ' hγ' => by
        obtain ⟨Δ, hΔ', hΔ₀⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hγ').2
        have htri := gridDistBlock_triangle_of_mem hUA_ne hΔ₀ hΔ'
        have htri_r : (gridDistBlock U_A γ₀ : ℝ) ≤ (gridDistBlock U_A γ' : ℝ) + (polyDiam γ' : ℝ) + 2 := by
          exact_mod_cast htri
        dsimp only [z, a, w]
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hexp : Real.exp (γ'.card : ℝ) * Real.exp (-(gridDistBlock U_A γ' : ℝ)) ≤
            Real.exp (-(gridDistBlock U_A γ₀ : ℝ)) * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc |bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp (γ'.card : ℝ) *
              ((γ'.card : ℝ) * Real.exp (-(gridDistBlock U_A γ' : ℝ)))
            = |bulkPolyAct hM hm_pos Λ₀ lam γ'| * (γ'.card : ℝ) *
              (Real.exp (γ'.card : ℝ) * Real.exp (-(gridDistBlock U_A γ' : ℝ))) := by ring
          _ ≤ |bulkPolyAct hM hm_pos Λ₀ lam γ'| * (γ'.card : ℝ) *
              (Real.exp (-(gridDistBlock U_A γ₀ : ℝ)) * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
          _ = _ := by ring
    have hsum_hit :
        (∑ γ' ∈ (polyBox Λ₀).filter (fun γ' => ¬ Disjoint γ' γ₀),
          |bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) * (γ'.card : ℝ)) ≤
        (γ₀.card : ℝ) * (1 / 2) := by
      have h1 := (sum_over_hit_set_le Λ₀ γ₀ _ fun _ => by positivity).trans
        (Finset.sum_le_sum fun Δ hΔ => bulk_spatial_sum_le hM hm hmδ Λ₀ hlam0 hlam1 (hγ₀_sub hΔ))
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    calc (∑ γ' ∈ (polyBox Λ₀).filter (fun γ' => ¬ Disjoint γ' γ₀), ‖z γ'‖ * Real.exp (a γ') * w γ')
        ≤ Real.exp (-(gridDistBlock U_A γ₀ : ℝ)) *
            ∑ γ' ∈ (polyBox Λ₀).filter (fun γ' => ¬ Disjoint γ' γ₀),
              |bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) * (γ'.card : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ Real.exp (-(gridDistBlock U_A γ₀ : ℝ)) * ((γ₀.card : ℝ) * (1 / 2)) :=
          mul_le_mul_of_nonneg_left hsum_hit (Real.exp_pos _).le
      _ ≤ w γ₀ := by
          dsimp only [w]
          have hpos := Real.exp_pos (-(gridDistBlock U_A γ₀ : ℝ))
          have hcard : (0 : ℝ) ≤ (γ₀.card : ℝ) := Nat.cast_nonneg _
          nlinarith
  let P_all := polyBox Λ₀
  let P_noA := polyBox (Λ₀ \ U_A)
  let T_B := P_all.filter (fun γ => ¬ Disjoint γ U_B)
  have hAB : P_noA ⊆ P_all := fun γ hγ => by
    have h := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h.1).trans Finset.sdiff_subset), h.2⟩
  have hwBA : ∀ γ ∈ P_all \ P_noA, 1 ≤ w γ := fun γ hγ => by
    have h1 := Finset.mem_sdiff.mp hγ
    have h2 := Finset.mem_filter.mp h1.1
    have hnd : ¬ Disjoint γ U_A := by
      intro hd; apply h1.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun Δ hΔ =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp h2.1 hΔ, Finset.disjoint_left.mp hd hΔ⟩, h2.2⟩
    have h0 : gridDistBlock U_A γ = 0 := gridDistBlock_eq_zero_of_not_disjoint (fun hd => hnd hd.symm)
    dsimp only [w]; rw [h0]; simp only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
    have : 1 ≤ γ.card := by have := h2.2; omega
    exact_mod_cast this
  have hdiff := polymerRatio_diff_le_weight polyIncompat_refl (fun _ _ h => polyIncompat_symm h)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => by positivity) hKP_half hw_step
    P_all.card rfl hAB Finset.Subset.rfl (Finset.filter_subset (fun γ => ¬ Disjoint γ U_B) P_all) hwBA
  have hBT : P_all \ T_B = polyBox (Λ₀ \ U_B) := by
    ext γ; simp only [P_all, T_B, polyBox, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      exact ⟨fun Δ hΔ => Finset.mem_sdiff.mpr ⟨hsub hΔ, fun hB =>
        hnot ⟨⟨hsub, hcard⟩, Finset.not_disjoint_iff.mpr ⟨Δ, hΔ, hB⟩⟩⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩, fun ⟨_, hnd⟩ => ?_⟩
      obtain ⟨Δ, h1, h2⟩ := Finset.not_disjoint_iff.mp hnd; exact (Finset.mem_sdiff.mp (hsub h1)).2 h2
  have hAT : P_noA \ T_B = polyBox (Λ₀ \ (U_A ∪ U_B)) := by
    ext γ; simp only [P_noA, P_all, T_B, polyBox, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      refine ⟨fun Δ hΔ => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hsub hΔ)).1, fun hABu => ?_⟩, hcard⟩
      rcases Finset.mem_union.mp hABu with hA | hB
      · exact (Finset.mem_sdiff.mp (hsub hΔ)).2 hA
      · exact hnot ⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩, Finset.not_disjoint_iff.mpr ⟨Δ, hΔ, hB⟩⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨fun Δ hΔ => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hsub hΔ)).1,
          fun hA => (Finset.mem_sdiff.mp (hsub hΔ)).2 (Finset.mem_union_left _ hA)⟩, hcard⟩, fun ⟨_, hnd⟩ => ?_⟩
      obtain ⟨Δ, h1, h2⟩ := Finset.not_disjoint_iff.mp hnd
      exact (Finset.mem_sdiff.mp (hsub h1)).2 (Finset.mem_union_right _ h2)
  have hneA : polymerZ polyIncompat z P_noA ≠ 0 := polymerZ_ne_zero polyIncompat_refl (fun _ _ h => polyIncompat_symm h) (hKP.mono hAB)
  have hneB : polymerZ polyIncompat z P_all ≠ 0 := polymerZ_ne_zero polyIncompat_refl (fun _ _ h => polyIncompat_symm h) hKP
  have hrat_eq : |bulkRatio hM hm_pos Λ₀ lam (U_A ∪ U_B) -
        bulkRatio hM hm_pos Λ₀ lam U_A * bulkRatio hM hm_pos Λ₀ lam U_B| =
      ‖polymerZ polyIncompat z (P_all \ T_B) / polymerZ polyIncompat z P_all -
        polymerZ polyIncompat z (P_noA \ T_B) / polymerZ polyIncompat z P_noA‖ *
      |bulkRatio hM hm_pos Λ₀ lam U_A| := by
    have hZ_all : (normBulkZ hM hm_pos Λ₀ lam Λ₀ : ℂ) = polymerZ polyIncompat z P_all :=
      normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ Λ₀ rfl Finset.Subset.rfl
    have hZ_A : (normBulkZ hM hm_pos Λ₀ lam (Λ₀ \ U_A) : ℂ) = polymerZ polyIncompat z P_noA :=
      normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ (Λ₀ \ U_A) rfl Finset.sdiff_subset
    have hZ_B : (normBulkZ hM hm_pos Λ₀ lam (Λ₀ \ U_B) : ℂ) = polymerZ polyIncompat z (P_all \ T_B) := by
      rw [hBT]; exact normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ (Λ₀ \ U_B) rfl Finset.sdiff_subset
    have hZ_AB : (normBulkZ hM hm_pos Λ₀ lam (Λ₀ \ (U_A ∪ U_B)) : ℂ) = polymerZ polyIncompat z (P_noA \ T_B) := by
      rw [hAT]; exact normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ (Λ₀ \ (U_A ∪ U_B)) rfl Finset.sdiff_subset
    have hCeq : ((bulkRatio hM hm_pos Λ₀ lam (U_A ∪ U_B) -
        bulkRatio hM hm_pos Λ₀ lam U_A * bulkRatio hM hm_pos Λ₀ lam U_B : ℝ) : ℂ) =
        -(polymerZ polyIncompat z (P_all \ T_B) / polymerZ polyIncompat z P_all -
          polymerZ polyIncompat z (P_noA \ T_B) / polymerZ polyIncompat z P_noA) *
        (bulkRatio hM hm_pos Λ₀ lam U_A : ℂ) := by
      unfold bulkRatio
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, hZ_all, hZ_A, hZ_B, hZ_AB]
      field_simp [hneA, hneB]; ring
    have hn := congrArg norm hCeq
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg] at hn
    exact hn
  have hsum_w : (∑ γ ∈ T_B, ‖z γ‖ * Real.exp (a γ) * w γ) ≤
      (U_B.card : ℝ) * Real.exp (-(gridDistBlock U_A U_B : ℝ)) := by
    have hpt : ∀ γ ∈ T_B, ‖z γ‖ * Real.exp (a γ) * w γ ≤
        Real.exp (-(gridDistBlock U_A U_B : ℝ)) *
          (|bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ)) :=
      fun γ hγ => by
        obtain ⟨Δ, hΔγ, hΔB⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hγ).2
        have htri := gridDistBlock_triangle_of_mem hUA_ne hΔB hΔγ
        have htri_r : (gridDistBlock U_A U_B : ℝ) ≤ (gridDistBlock U_A γ : ℝ) + (polyDiam γ : ℝ) + 2 := by
          exact_mod_cast htri
        dsimp only [z, a, w]; rw [Complex.norm_real, Real.norm_eq_abs]
        have hexp : Real.exp (γ.card : ℝ) * Real.exp (-(gridDistBlock U_A γ : ℝ)) ≤
            Real.exp (-(gridDistBlock U_A U_B : ℝ)) * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp (γ.card : ℝ) *
              ((γ.card : ℝ) * Real.exp (-(gridDistBlock U_A γ : ℝ)))
            = |bulkPolyAct hM hm_pos Λ₀ lam γ| * (γ.card : ℝ) *
              (Real.exp (γ.card : ℝ) * Real.exp (-(gridDistBlock U_A γ : ℝ))) := by ring
          _ ≤ |bulkPolyAct hM hm_pos Λ₀ lam γ| * (γ.card : ℝ) *
              (Real.exp (-(gridDistBlock U_A U_B : ℝ)) * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
          _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have h1 := (sum_over_hit_set_le Λ₀ U_B _ fun _ => by positivity).trans
      (Finset.sum_le_sum fun Δ hΔ => bulk_spatial_sum_le hM hm hmδ Λ₀ hlam0 hlam1 (hUB hΔ))
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hle : Real.exp (-(gridDistBlock U_A U_B : ℝ)) * ((U_B.card : ℝ) * (1 / 2)) ≤
        (U_B.card : ℝ) * Real.exp (-(gridDistBlock U_A U_B : ℝ)) := by
      have := Real.exp_pos (-(gridDistBlock U_A U_B : ℝ))
      have : (0 : ℝ) ≤ (U_B.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hle
  have hsum_S : (∑ γ ∈ T_B, ‖z γ‖ * Real.exp (a γ)) ≤ (U_B.card : ℝ) / 2 := by
    refine (sum_over_hit_set_le Λ₀ U_B _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
    calc _ ≤ ∑ Δ ∈ U_B, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ),
            |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) :=
          Finset.sum_le_sum fun Δ _ => Finset.sum_le_sum fun γ hγ => by
            dsimp only [z, a]; rw [Complex.norm_real, Real.norm_eq_abs]
            have hcard1 : (1 : ℝ) ≤ (γ.card : ℝ) := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2; exact_mod_cast (by omega : 1 ≤ γ.card)
            have hexp : Real.exp (γ.card : ℝ) ≤ Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) :=
              Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (polyDiam γ)])
            exact (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)).trans
              (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hcard1)
      _ ≤ ∑ _Δ ∈ U_B, ((1 : ℝ) / 2) := Finset.sum_le_sum fun Δ hΔ =>
          bulk_spatial_sum_le hM hm hmδ Λ₀ hlam0 hlam1 (hUB hΔ)
      _ = (U_B.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hrat_eq]
  have hT_w_nn : 0 ≤ (∑ γ ∈ T_B, ‖z γ‖ * Real.exp (a γ) * w γ) * Real.exp (∑ γ ∈ T_B, ‖z γ‖ * Real.exp (a γ)) :=
    mul_nonneg (Finset.sum_nonneg fun γ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))) (Real.exp_nonneg _)
  calc _ ≤ ((∑ γ ∈ T_B, ‖z γ‖ * Real.exp (a γ) * w γ) * Real.exp (∑ γ ∈ T_B, ‖z γ‖ * Real.exp (a γ))) *
            Real.exp ((U_A.card : ℝ) / 2) :=
          mul_le_mul hdiff (abs_bulkRatio_le hM hm hmδ Λ₀ hlam0 hlam1 hUA) (abs_nonneg _) hT_w_nn
    _ ≤ ((U_B.card : ℝ) * Real.exp (-(gridDistBlock U_A U_B : ℝ)) * Real.exp ((U_B.card : ℝ) / 2)) *
          Real.exp ((U_A.card : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hsum_w (Real.exp_le_exp.mpr hsum_S) (Real.exp_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)))
            (Real.exp_pos _).le
    _ = (U_B.card : ℝ) * Real.exp (((U_A.card : ℝ) + (U_B.card : ℝ)) / 2) *
          Real.exp (-(gridDistBlock U_A U_B : ℝ)) := by
          rw [show ((U_A.card : ℝ) + (U_B.card : ℝ)) / 2 = (U_A.card : ℝ) / 2 + (U_B.card : ℝ) / 2 by ring,
            Real.exp_add]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
