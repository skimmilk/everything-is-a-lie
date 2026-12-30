/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingBulkActLam
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterKP

/-!
# `lam²` Spatial Bulk Polymer Sum and `|bulkRatio U - 1|` Bound

Uses `abs_bulkPolyAct_le_lam_sq` and `polymerRatio_diff_le_weight` (`A = ∅`, `w γ = γ.card`)
to prove:

1. `bulk_spatial_sum_le_lam_sq`:
   `∑_{γ ∋ Δ₀} |bulkPolyAct γ| * exp (γ.card + polyDiam γ + 2) * γ.card ≤ lam ^ 2 / 2`.
2. `abs_bulkRatio_sub_one_le_lam_sq`:
   `|bulkRatio U - 1| ≤ ((U.card : ℝ) / 2) * exp ((U.card : ℝ) / 2) * lam ^ 2`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

/-- Spatial bulk polymer sum retaining the explicit `lam ^ 2` factor. -/
theorem bulk_spatial_sum_le_lam_sq {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀) :
    ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ),
      |bulkPolyAct hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam γ| *
        Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) ≤ lam ^ 2 / 2 := by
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
    have hexp : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
    have hmul : 100 * bulkActConst * Real.exp 4 ≤ Real.sqrt m := by nlinarith [bulkActConst_pos]
    have hrew : 50 * ε * Real.exp 2 = (50 * bulkActConst * Real.exp 4) / Real.sqrt m := by
      dsimp only [ε]; rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; ring
    rw [hrew, div_le_iff₀ hpos]; linarith
  have hterm_le : ∀ γ ∈ (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ),
      |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) ≤
      lam ^ 2 * Real.exp 2 * (if hΔ : Δ₀ ∈ γ then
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
    have hact := abs_bulkPolyAct_le_lam_sq hM hm8 hmδ Λ₀ hlam0 hlam1 hγ_sub hγ_card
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
      rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
      exact sum_rootedTrees_reroot_eq (Finset.mem_image_of_mem _ hmin_mem)
        (Finset.mem_image_of_mem _ hΔ)
        (fun u v => Real.exp (-(m / 16) * (gridDist (singSq u) (singSq v) : ℝ)))
        (fun u v => by rw [gridDist_symm])
    dsimp only at hact; rw [hreroot] at hact
    have hcard_exp : (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have hpre_le : Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) ≤
        Real.exp 2 * Real.exp (2 * (γ.card : ℝ)) * Real.exp (polyDiam γ : ℝ) := by
      calc _ ≤ Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * Real.exp (γ.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_exp (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsum_nn : 0 ≤ lam ^ 2 * ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
        (bulkActConst / Real.sqrt m) ^ (γ.card - 1) *
        ∏ e : ↥((toSingletons γ).erase {Δ₀}),
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) :=
      mul_nonneg (sq_nonneg lam) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (pow_nonneg (div_nonneg bulkActConst_pos.le (Real.sqrt_nonneg _)) _)
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    calc |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ)
        = |bulkPolyAct hM hm_pos Λ₀ lam γ| * (Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul hact hpre_le (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) hsum_nn
      _ = lam ^ 2 * Real.exp 2 * ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
            (bulkActConst / Real.sqrt m) ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
            Real.exp (polyDiam γ : ℝ) *
            ∏ e : ↥((toSingletons γ).erase {Δ₀}),
              Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ lam ^ 2 * Real.exp 2 * ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
            ε ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
            ∏ e : ↥((toSingletons γ).erase {Δ₀}),
              Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
          have hp' : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ) p :=
            (mem_rootedTrees_iff _ _).mp hp
          have hdiam_r : (polyDiam γ : ℝ) ≤ ∑ e : ↥((toSingletons γ).erase {Δ₀}),
              ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2) := by
            exact_mod_cast polyDiam_le_sum_tree_add_two hp'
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
            refine Finset.prod_congr rfl fun e _ => by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c]; ring
          have hdiam_cancel : Real.exp (polyDiam γ : ℝ) *
              Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ₀}),
                ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                  (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2)) ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
          have hε_eq : (bulkActConst / Real.sqrt m) ^ (γ.card - 1) * Real.exp 2 ^ (γ.card - 1) =
              ε ^ (γ.card - 1) := by rw [← mul_pow]; congr 1; dsimp only [ε]; ring
          rw [hprod_split]
          calc _ = (ε ^ (γ.card - 1) * Real.exp (2 * (γ.card : ℝ)) *
                  ∏ e : ↥((toSingletons γ).erase {Δ₀}),
                    Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                      (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
                (Real.exp (polyDiam γ : ℝ) *
                  Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ₀}),
                    ((gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
                      (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) + 2))) := by rw [← hε_eq]; ring
            _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hdiam_cancel
                  (mul_nonneg (mul_nonneg (pow_nonneg hε0 _) (Real.exp_pos _).le)
                    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            _ = _ := mul_one _
  calc (∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ),
        |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ))
      ≤ lam ^ 2 * Real.exp 2 * rootedTreeSumGeTwo Λ₀ 2 c ε Δ₀ := by
        unfold rootedTreeSumGeTwo; rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    _ ≤ lam ^ 2 * Real.exp 2 * (100 * ε * Real.exp (2 * 2)) :=
        mul_le_mul_of_nonneg_left (rootedTreeSumGeTwo_le Λ₀ hc1 hε0 hsmall hΔ₀) (by positivity)
    _ = lam ^ 2 * ((100 * bulkActConst * Real.exp 8) / Real.sqrt m) := by
        dsimp only [ε]
        have hexp8 : Real.exp 2 * Real.exp 2 * Real.exp (2 * 2) = Real.exp 8 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        calc lam ^ 2 * Real.exp 2 * (100 * (bulkActConst * Real.exp 2 / Real.sqrt m) * Real.exp (2 * 2))
            = lam ^ 2 * ((100 * bulkActConst * (Real.exp 2 * Real.exp 2 * Real.exp (2 * 2))) / Real.sqrt m) := by ring
          _ = _ := by rw [hexp8]
    _ ≤ lam ^ 2 * (1 / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam)
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]; linarith
    _ = lam ^ 2 / 2 := by ring

/-- **Uniform `O(lam²)` Bulk Ratio Deviation Bound (`abs_bulkRatio_sub_one_le_lam_sq`):**
for `m ≥ mCluster0`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, and any `U ⊆ Λ₀`:
`|bulkRatio U - 1| ≤ ((U.card : ℝ) / 2) * exp ((U.card : ℝ) / 2) * lam ^ 2`. -/
theorem abs_bulkRatio_sub_one_le_lam_sq {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {U : Finset (ℤ × ℤ)} (hU : U ⊆ Λ₀) :
    |bulkRatio hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam U - 1| ≤
      ((U.card : ℝ) / 2) * Real.exp ((U.card : ℝ) / 2) * lam ^ 2 := by
  have hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
  have hm1 : 1 ≤ m := by linarith [mCluster0_ge_32]
  let z : Finset (ℤ × ℤ) → ℂ := fun γ => (bulkPolyAct hM hm_pos Λ₀ lam γ : ℂ)
  let a : Finset (ℤ × ℤ) → ℝ := fun γ => (γ.card : ℝ)
  let w : Finset (ℤ × ℤ) → ℝ := fun γ => (γ.card : ℝ)
  have hKP_half := bulk_koteckyPreissCond_half hM hm hmδ Λ₀ hlam0 hlam1
  have hw_step : ∀ γ₀ ∈ polyBox Λ₀,
      ∑ γ' ∈ closedNbhd polyIncompat (polyBox Λ₀) γ₀, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤ w γ₀ := fun γ₀ hγ₀ => by
    have hγ₀_sub : γ₀ ⊆ Λ₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₀).1
    have hγ₀_ne : γ₀.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hγ₀).2; omega)
    have hnbhd : closedNbhd polyIncompat (polyBox Λ₀) γ₀ =
        (polyBox Λ₀).filter (fun γ' => ¬ Disjoint γ' γ₀) := by
      ext γ'; simp only [closedNbhd, Finset.mem_filter]
      exact and_congr_right fun _ => by rw [polyIncompat_iff_not_disjoint hγ₀_ne, disjoint_comm]
    rw [hnbhd]
    refine (sum_over_hit_set_le Λ₀ γ₀ _ fun _ => by positivity).trans ?_
    calc (∑ Δ ∈ γ₀, ∑ γ' ∈ (polyBox Λ₀).filter (fun γ' => Δ ∈ γ'),
            ‖z γ'‖ * Real.exp (a γ') * w γ')
        ≤ ∑ Δ ∈ γ₀, ∑ γ' ∈ (polyBox Λ₀).filter (fun γ' => Δ ∈ γ'),
            |bulkPolyAct hM hm_pos Λ₀ lam γ'| * Real.exp ((γ'.card : ℝ) + (polyDiam γ' : ℝ) + 2) * (γ'.card : ℝ) :=
          Finset.sum_le_sum fun Δ _ => Finset.sum_le_sum fun γ' _ => by
            dsimp only [z, a, w]; rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (polyDiam γ')])) (abs_nonneg _))
              (Nat.cast_nonneg _)
      _ ≤ ∑ _Δ ∈ γ₀, ((1 : ℝ) / 2) :=
          Finset.sum_le_sum fun Δ hΔ => bulk_spatial_sum_le hM hm hmδ Λ₀ hlam0 hlam1 (hγ₀_sub hΔ)
      _ = (γ₀.card : ℝ) / 2 := by simp [div_eq_mul_inv]
      _ ≤ w γ₀ := by dsimp only [w]; linarith [Nat.cast_nonneg (α := ℝ) γ₀.card]
  let T : Finset (Finset (ℤ × ℤ)) := (polyBox Λ₀).filter (fun γ => ¬ Disjoint γ U)
  have hpoly_sdiff : polyBox (Λ₀ \ U) = polyBox Λ₀ \ T := by
    ext γ; simp only [polyBox, T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩, fun ⟨_, hnd⟩ => ?_⟩
      obtain ⟨Δ, h1, h2⟩ := Finset.not_disjoint_iff.mp hnd
      exact (Finset.mem_sdiff.mp (hsub h1)).2 h2
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      refine ⟨fun Δ hΔ => Finset.mem_sdiff.mpr ⟨hsub hΔ, fun hΔU => hnot ⟨⟨hsub, hcard⟩,
        Finset.not_disjoint_iff.mpr ⟨Δ, hΔ, hΔU⟩⟩⟩, hcard⟩
  have hnorm_eq : |bulkRatio hM hm_pos Λ₀ lam U - 1| =
      ‖polymerZ polyIncompat z (polyBox Λ₀ \ T) / polymerZ polyIncompat z (polyBox Λ₀) -
        polymerZ polyIncompat z ((∅ : Finset (Finset (ℤ × ℤ))) \ T) /
          polymerZ polyIncompat z (∅ : Finset (Finset (ℤ × ℤ)))‖ := by
    have hZempty : polymerZ polyIncompat z (∅ : Finset (Finset (ℤ × ℤ))) = 1 := by
      unfold polymerZ
      have hcomp : IsCompatible polyIncompat (∅ : Finset (Finset (ℤ × ℤ))) :=
        fun _ ha => absurd ha (Finset.notMem_empty _)
      rw [Finset.powerset_empty, Finset.filter_singleton, if_pos hcomp,
        Finset.sum_singleton, Finset.prod_empty]
    rw [Finset.empty_sdiff, hZempty, div_one, ← hpoly_sdiff,
      ← normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ (Λ₀ \ U) rfl Finset.sdiff_subset,
      ← normBulkZ_eq_polymerZ hM hm1 hmδ Λ₀ hlam0 _ Λ₀ rfl Finset.Subset.rfl,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]; rfl
  rw [hnorm_eq]
  have hdiff := polymerRatio_diff_le_weight polyIncompat_refl (fun _ _ h => polyIncompat_symm h)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) hKP_half hw_step
    (polyBox Λ₀).card (A := ∅) (B := polyBox Λ₀) (T := T) rfl (Finset.empty_subset _)
    Finset.Subset.rfl (Finset.filter_subset _ _) fun γ hγ => by
      have hcard := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2
      exact_mod_cast (by omega : 1 ≤ γ.card)
  refine hdiff.trans ?_
  have hW_le : (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * w γ) ≤ ((U.card : ℝ) / 2) * lam ^ 2 := by
    refine (sum_over_hit_set_le Λ₀ U _ fun _ => by positivity).trans ?_
    calc (∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ), ‖z γ‖ * Real.exp (a γ) * w γ)
        ≤ ∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ),
            |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) :=
          Finset.sum_le_sum fun Δ _ => Finset.sum_le_sum fun γ _ => by
            dsimp only [z, a, w]; rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (polyDiam γ)])) (abs_nonneg _))
              (Nat.cast_nonneg _)
      _ ≤ ∑ _Δ ∈ U, (lam ^ 2 / 2) :=
          Finset.sum_le_sum fun Δ hΔ => bulk_spatial_sum_le_lam_sq hM hm hmδ Λ₀ hlam0 hlam1 (hU hΔ)
      _ = ((U.card : ℝ) / 2) * lam ^ 2 := by simp; ring
  have hS_le : (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) ≤ (U.card : ℝ) / 2 := by
    refine (sum_over_hit_set_le Λ₀ U _ fun _ => by positivity).trans ?_
    calc (∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ), ‖z γ‖ * Real.exp (a γ))
        ≤ ∑ Δ ∈ U, ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ ∈ γ),
            |bulkPolyAct hM hm_pos Λ₀ lam γ| * Real.exp ((γ.card : ℝ) + (polyDiam γ : ℝ) + 2) * (γ.card : ℝ) :=
          Finset.sum_le_sum fun Δ _ => Finset.sum_le_sum fun γ hγ => by
            dsimp only [z, a]; rw [Complex.norm_real, Real.norm_eq_abs]
            have hcard1 : (1 : ℝ) ≤ (γ.card : ℝ) := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2
              exact_mod_cast (by omega : 1 ≤ γ.card)
            exact (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (polyDiam γ)])) (abs_nonneg _)).trans
              (le_mul_of_one_le_right (by positivity) hcard1)
      _ ≤ ∑ _Δ ∈ U, ((1 : ℝ) / 2) :=
          Finset.sum_le_sum fun Δ hΔ => bulk_spatial_sum_le hM hm hmδ Λ₀ hlam0 hlam1 (hU hΔ)
      _ = (U.card : ℝ) / 2 := by simp [div_eq_mul_inv]
  calc (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * w γ) * Real.exp (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ))
      ≤ (((U.card : ℝ) / 2) * lam ^ 2) * Real.exp ((U.card : ℝ) / 2) :=
        mul_le_mul hW_le (Real.exp_le_exp.mpr hS_le) (Real.exp_pos _).le (by positivity)
    _ = ((U.card : ℝ) / 2) * Real.exp ((U.card : ℝ) / 2) * lam ^ 2 := by ring

end

end SymmetryPhysics.QFT2D.Phi42D
