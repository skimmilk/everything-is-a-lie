/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterKP
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsBridge

/-!
# Uniform Finite-Volume Exponential Clustering for Smeared-Product Observables

Combines the exact three-term BBF connected-correlation decomposition (`connected_corr_bbf_decomp`),
the Kotecký–Preiss bulk ratio bounds (`abs_bulkRatio_le`, `abs_bulkRatio_diff_le`), the rooted
tree-sum bounds (`rootedTreeSum_le`, `rootedTreeSumGeTwo_le`), and the observable activity bounds
(`abs_pinnedAct_le`, `abs_bridgeAct_le`) to prove:

1. **Diameter and block-distance inequalities (`polyDiam_union_le`, `gridDistBlock_le_union_diam`):**
   relates `polyDiam (A ∪ Γ)` to `polyDiam (insert Δ_A Γ)` and `gridDistBlock A B` to
   `gridDistBlock U_A U_B + polyDiam U_A + polyDiam U_B + 4`.
2. **Weighted pinned and bridging sums (`pinned_weighted_sum_le`, `bridge_weighted_sum_le`):**
   bounds both sums uniformly in `(M, Λ₀, m, lam)` for `m ≥ mCluster0`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`.
3. **Uniform exponential clustering (`hdExpect_connected_smearedProd_decay`):**
   `|⟨F G⟩_{Λ₀} - ⟨F⟩_{Λ₀} ⟨G⟩_{Λ₀}| ≤ C(A, p, Mf) * C(B, q, Mg) * exp (-gridDistBlock A B)`
   with constant `obsClusterDecayConst` strictly independent of `(M, Λ₀, m, lam)` and invariant
   under `ℤ²`-translations of the support blocks `A, B`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators

noncomputable section

/-! ### 1. Block Diameter and Distance Triangle Lemmas -/

theorem polyDiam_union_le {A Γ : Finset (ℤ × ℤ)} {Δ_A : ℤ × ℤ} (hΔ_A : Δ_A ∈ A) :
    polyDiam (A ∪ Γ) ≤ polyDiam (insert Δ_A Γ) + 2 * polyDiam A + 4 := by
  unfold polyDiam
  refine Finset.sup_le fun p hp => ?_
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  have happrox : ∀ Δ ∈ A ∪ Γ, ∃ Δ' ∈ insert Δ_A Γ, gridDist Δ Δ' ≤ polyDiam A := fun Δ hΔ => by
    rcases Finset.mem_union.mp hΔ with hA | hΓ
    · exact ⟨Δ_A, Finset.mem_insert_self _ _, gridDist_le_polyDiam hA hΔ_A⟩
    · exact ⟨Δ, Finset.mem_insert_of_mem hΓ, by simp [gridDist]⟩
  obtain ⟨Δ₁', h₁', hd₁⟩ := happrox p.1 h1
  obtain ⟨Δ₂', h₂', hd₂⟩ := happrox p.2 h2
  have ht1 := gridDist_triangle_add_two p.1 Δ₁' p.2
  have ht2 := gridDist_triangle_add_two Δ₁' Δ₂' p.2
  have hmid : gridDist Δ₁' Δ₂' ≤ polyDiam (insert Δ_A Γ) := gridDist_le_polyDiam h₁' h₂'
  have hd₂' : gridDist Δ₂' p.2 ≤ polyDiam A := by rw [gridDist_symm]; exact hd₂
  unfold polyDiam at hmid hd₁ hd₂'
  omega

theorem gridDistBlock_le_union_diam {A B U_A U_B : Finset (ℤ × ℤ)}
    (hA : A ⊆ U_A) (hB : B ⊆ U_B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    gridDistBlock A B ≤ gridDistBlock U_A U_B + polyDiam U_A + polyDiam U_B + 4 := by
  obtain ⟨Δ_A, hΔ_A⟩ := hAne
  obtain ⟨Δ_B, hΔ_B⟩ := hBne
  obtain ⟨Δ₁, hΔ₁, Δ₂, hΔ₂, hmin⟩ :=
    exists_mem_gridDistBlock_eq ⟨Δ_A, hA hΔ_A⟩ ⟨Δ_B, hB hΔ_B⟩
  have hle : gridDistBlock A B ≤ gridDist Δ_A Δ_B := gridDistBlock_le hΔ_A hΔ_B
  have ht1 := gridDist_triangle_add_two Δ_A Δ₁ Δ_B
  have ht2 := gridDist_triangle_add_two Δ₁ Δ₂ Δ_B
  have hd1 : gridDist Δ_A Δ₁ ≤ polyDiam U_A := gridDist_le_polyDiam (hA hΔ_A) hΔ₁
  have hd2 : gridDist Δ₂ Δ_B ≤ polyDiam U_B := gridDist_le_polyDiam hΔ₂ (hB hΔ_B)
  omega

/-! ### 2. Small-Parameter Tree-Sum Constants for `m ≥ mCluster0` -/

private theorem small_param_of_mCluster0 {m : ℝ} (hm : mCluster0 ≤ m) :
    50 * (bulkActConst / Real.sqrt m) * Real.exp 4 ≤ 1 / 2 ∧
      100 * (bulkActConst / Real.sqrt m) * Real.exp 8 ≤ 1 := by
  have hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge : 200 * bulkActConst * Real.exp 8 ≤ Real.sqrt m := by
    have h1 : (200 * bulkActConst * Real.exp 8) ^ 2 ≤ m := (le_max_right _ _).trans hm
    have hnn : 0 ≤ 200 * bulkActConst * Real.exp 8 :=
      mul_nonneg (mul_nonneg (by norm_num) bulkActConst_pos.le) (Real.exp_pos _).le
    calc 200 * bulkActConst * Real.exp 8
        = Real.sqrt ((200 * bulkActConst * Real.exp 8) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt h1
  have h48 : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
  constructor
  · rw [show 50 * (bulkActConst / Real.sqrt m) * Real.exp 4 =
        (50 * bulkActConst * Real.exp 4) / Real.sqrt m by ring, div_le_iff₀ hsqrt_pos]
    nlinarith [bulkActConst_pos]
  · rw [show 100 * (bulkActConst / Real.sqrt m) * Real.exp 8 =
        (100 * bulkActConst * Real.exp 8) / Real.sqrt m by ring, div_le_iff₀ hsqrt_pos]
    nlinarith [bulkActConst_pos, Real.exp_pos (8 : ℝ)]

/-! ### 3. Weighted Pinned and Bridging Cluster Sums -/

/-- `(M, Λ₀, m, lam)`-free prefactor per observable block for exponential clustering. -/
def obsClusterDecayConst (s D p : ℕ) (Mf : ℝ) : ℝ :=
  obsBlockConst s D p Mf * max 1 (s : ℝ) *
    Real.exp ((s : ℝ) / 2 + 2 * (D : ℝ) + 10) * 4

theorem obsClusterDecayConst_nonneg (s D p : ℕ) (Mf : ℝ) : 0 ≤ obsClusterDecayConst s D p Mf := by
  unfold obsClusterDecayConst
  have h1 := obsBlockConst_nonneg s D p Mf
  have h2 : (0 : ℝ) ≤ max 1 (s : ℝ) := le_trans zero_le_one (le_max_left _ _)
  positivity

private theorem pinned_weighted_sum_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) {Δ_A : ℤ × ℤ} (hΔ_A : Δ_A ∈ A)
    {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ A → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf) :
    ∑ Γ ∈ (Λ₀ \ A).powerset,
      |pinnedAct hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam A (smearedProd M Λ₀ fs) Γ| *
        ((A ∪ Γ).card : ℝ) * Real.exp (((A ∪ Γ).card : ℝ) / 2 + (polyDiam (A ∪ Γ) : ℝ)) ≤
      obsBlockConst A.card (polyDiam A) p Mf * (A.card : ℝ) *
        Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 8) * 2 := by
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  have hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
  set ε : ℝ := bulkActConst / Real.sqrt m
  have hε0 : 0 ≤ ε := div_nonneg bulkActConst_pos.le (Real.sqrt_nonneg _)
  have hsmall := (small_param_of_mCluster0 hm).1
  set pre : ℝ := obsBlockConst A.card (polyDiam A) p Mf * (A.card : ℝ) *
    Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 4)
  have hpre_nn : 0 ≤ pre :=
    mul_nonneg (mul_nonneg (obsBlockConst_nonneg _ _ _ _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hterm : ∀ Γ ∈ (Λ₀ \ A).powerset,
      |pinnedAct hM hm_pos Λ₀ lam A (smearedProd M Λ₀ fs) Γ| *
        ((A ∪ Γ).card : ℝ) * Real.exp (((A ∪ Γ).card : ℝ) / 2 + (polyDiam (A ∪ Γ) : ℝ)) ≤
      pre * (if hΔ : Δ_A ∈ insert Δ_A Γ then
        ∑ q ∈ rootedTrees (toSingletons (insert Δ_A Γ)) (Finset.mem_image_of_mem _ hΔ),
          ε ^ ((insert Δ_A Γ).card - 1) * Real.exp (4 * ((insert Δ_A Γ).card : ℝ)) *
          ∏ e : ↥((toSingletons (insert Δ_A Γ)).erase {Δ_A}),
            Real.exp (-(1 : ℝ) * (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
              (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
        else 0) := fun Γ hΓ => by
    have hΓ_sub : Γ ⊆ Λ₀ \ A := Finset.mem_powerset.mp hΓ
    have hdisj : Disjoint A Γ :=
      Finset.disjoint_left.mpr fun Δ h1 h2 => (Finset.mem_sdiff.mp (hΓ_sub h2)).2 h1
    have hΔ_not : Δ_A ∉ Γ := Finset.disjoint_left.mp hdisj hΔ_A
    set γ := insert Δ_A Γ
    have hγ_card : γ.card = Γ.card + 1 := Finset.card_insert_of_notMem hΔ_not
    have hAUΓ_card : (A ∪ Γ).card = A.card + Γ.card := Finset.card_union_of_disjoint hdisj
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨Δ_A, hΔ_A⟩
    have hcard_mul : ((A ∪ Γ).card : ℝ) ≤ (A.card : ℝ) * (γ.card : ℝ) := by
      have hnat : A.card + Γ.card ≤ A.card * (Γ.card + 1) := by nlinarith
      exact_mod_cast hAUΓ_card ▸ hγ_card ▸ hnat
    have hγ_le_exp : (γ.card : ℝ) ≤ Real.exp (γ.card : ℝ) := by
      linarith [Real.add_one_le_exp (γ.card : ℝ)]
    have hdiam_u : (polyDiam (A ∪ Γ) : ℝ) ≤ (polyDiam γ : ℝ) + 2 * (polyDiam A : ℝ) + 4 := by
      exact_mod_cast polyDiam_union_le (Γ := Γ) hΔ_A
    have hact := abs_pinnedAct_le hM hm32 hmδ Λ₀ hlam0 hlam1 hA_sub hΔ_A hΓ_sub fs hfs_supp hMf1 hfs_bd
    rw [dif_pos (Finset.mem_insert_self Δ_A Γ)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hact (Nat.cast_nonneg _))
      (Real.exp_pos _).le).trans ?_
    rw [mul_assoc (obsBlockConst _ _ _ _), Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_tree : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ_A Γ)) q := by
      simpa [rootedTrees] using hq
    have hdiam_tree : (polyDiam γ : ℝ) ≤
        (∑ e : ↥((toSingletons γ).erase {Δ_A}),
          (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) + 2 * (γ.card : ℝ) := by
      have h1 := polyDiam_le_sum_tree_add_two hq_tree
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h1
      have hce : ((toSingletons γ).erase {Δ_A}).card ≤ γ.card :=
        (Finset.card_erase_le).trans (by rw [toSingletons, Finset.card_image_of_injective _ Finset.singleton_injective])
      exact_mod_cast h1.trans (by omega)
    have hprod_split :
        (∏ e : ↥((toSingletons γ).erase {Δ_A}),
          Real.exp (-2 * (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) =
        Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ_A}),
          (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) *
        ∏ e : ↥((toSingletons γ).erase {Δ_A}),
          Real.exp (-(1 : ℝ) * (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have hexp_le :
        (γ.card : ℝ) * Real.exp (((A ∪ Γ).card : ℝ) / 2 + (polyDiam (A ∪ Γ) : ℝ)) *
        Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ_A}),
          (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) ≤
        Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 4) * Real.exp (4 * (γ.card : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_le_exp (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcard_r : ((A ∪ Γ).card : ℝ) + 1 = (A.card : ℝ) + (γ.card : ℝ) := by
        exact_mod_cast (by omega : (A ∪ Γ).card + 1 = A.card + γ.card)
      linarith [Nat.cast_nonneg (α := ℝ) γ.card]
    have hsub_eq : γ.card - 1 = Γ.card := by omega
    rw [hsub_eq, hprod_split]
    set E1 := Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ_A}),
      (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    set P1 := ∏ e : ↥((toSingletons γ).erase {Δ_A}),
      Real.exp (-(1 : ℝ) * (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
    have hP1 : 0 ≤ P1 := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hcard_mul
      (mul_nonneg (obsBlockConst_nonneg A.card (polyDiam A) p Mf)
        (mul_nonneg (pow_nonneg hε0 Γ.card) (mul_nonneg hE1 hP1)))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (((A ∪ Γ).card : ℝ) / 2 + (polyDiam (A ∪ Γ) : ℝ))).le
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg (obsBlockConst_nonneg A.card (polyDiam A) p Mf) (Nat.cast_nonneg A.card)))
      (mul_nonneg (pow_nonneg hε0 Γ.card) hP1)
    exact (le_of_eq (by dsimp only [ε, E1, P1]; ring)).trans (h2.trans
      ((le_of_eq (by dsimp only [E1, P1]; ring)).trans (h3.trans (le_of_eq (by dsimp only [pre, P1]; ring)))))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  let fΓ : Finset (ℤ × ℤ) → ℝ := fun γ =>
    if hΔ : Δ_A ∈ γ then
      ∑ q ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
        ε ^ (γ.card - 1) * Real.exp (4 * (γ.card : ℝ)) *
        ∏ e : ↥((toSingletons γ).erase {Δ_A}),
          Real.exp (-(1 : ℝ) * (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    else 0
  have hinj : Set.InjOn (fun Γ => insert Δ_A Γ) ((Λ₀ \ A).powerset : Set (Finset (ℤ × ℤ))) :=
    fun Γ₁ h₁ Γ₂ h₂ heq => by
      have hnot1 : Δ_A ∉ Γ₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp h₁) h)).2 hΔ_A
      have hnot2 : Δ_A ∉ Γ₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp h₂) h)).2 hΔ_A
      have := congrArg (fun S => S.erase Δ_A) heq
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
  have himg_sub : (Λ₀ \ A).powerset.image (fun Γ => insert Δ_A Γ) ⊆
      Λ₀.powerset.filter (fun γ => Δ_A ∈ γ ∧ γ.card ≤ Λ₀.card) := fun γ hγ => by
    obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.mp hγ
    have hsub : insert Δ_A Γ ⊆ Λ₀ := Finset.insert_subset (hA_sub hΔ_A)
      ((Finset.mem_powerset.mp hΓ).trans Finset.sdiff_subset)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.mem_insert_self _ _,
      Finset.card_le_card hsub⟩
  have hf_nn : ∀ γ, 0 ≤ fΓ γ := fun γ => by
    dsimp only [fΓ]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg hε0 _) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · exact le_rfl
  have hsum_tree : (∑ Γ ∈ (Λ₀ \ A).powerset, fΓ (insert Δ_A Γ)) ≤ 2 * Real.exp 4 := by
    calc (∑ Γ ∈ (Λ₀ \ A).powerset, fΓ (insert Δ_A Γ))
        = ∑ γ ∈ (Λ₀ \ A).powerset.image (fun Γ => insert Δ_A Γ), fΓ γ :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ γ ∈ Λ₀.powerset.filter (fun γ => Δ_A ∈ γ ∧ γ.card ≤ Λ₀.card), fΓ γ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun γ _ _ => hf_nn γ
      _ = rootedTreeSum Λ₀ 4 1 ε Λ₀.card Δ_A := rfl
      _ ≤ 2 * Real.exp 4 := rootedTreeSum_le Λ₀ le_rfl hε0 hsmall Λ₀.card Δ_A (hA_sub hΔ_A)
  refine (mul_le_mul_of_nonneg_left hsum_tree hpre_nn).trans_eq ?_
  dsimp only [pre]
  have hexp_eq : Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 4) * Real.exp 4 =
      Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 8) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (obsBlockConst A.card (polyDiam A) p Mf * (A.card : ℝ) * 2) * hexp_eq

private theorem bridge_weighted_sum_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A B : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) (hB_sub : B ⊆ Λ₀) (hAB : Disjoint A B)
    {Δ_A Δ_B : ℤ × ℤ} (hΔ_A : Δ_A ∈ A) (hΔ_B : Δ_B ∈ B)
    {p q : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ A → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf)
    (gs : Fin q → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hgs_supp : ∀ r x, sqOf M x.1 ∉ B → gs r x = 0)
    {Mg : ℝ} (hMg1 : 1 ≤ Mg) (hgs_bd : ∀ r x, |gs r x| ≤ Mg) :
    ∑ Γ ∈ (Λ₀ \ (A ∪ B)).powerset,
      |bridgeAct hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam A B
          (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs) Γ| *
        |bulkRatio hM (lt_of_lt_of_le mCluster0_pos hm) Λ₀ lam (A ∪ B ∪ Γ)| ≤
      obsBlockConst A.card (polyDiam A) p Mf * obsBlockConst B.card (polyDiam B) q Mg *
        Real.exp (((A.card : ℝ) + (B.card : ℝ)) / 2) *
        Real.exp (-(gridDistBlock A B : ℝ)) := by
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  have hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
  set ε : ℝ := bulkActConst / Real.sqrt m
  have hε0 : 0 ≤ ε := div_nonneg bulkActConst_pos.le (Real.sqrt_nonneg _)
  have hsmall := (small_param_of_mCluster0 hm).1
  have hsmall2 := (small_param_of_mCluster0 hm).2
  have hΔ_ne : Δ_A ≠ Δ_B := fun h => Finset.disjoint_left.mp hAB hΔ_A (h ▸ hΔ_B)
  set pre : ℝ := obsBlockConst A.card (polyDiam A) p Mf * obsBlockConst B.card (polyDiam B) q Mg *
    Real.exp (((A.card : ℝ) + (B.card : ℝ)) / 2) * Real.exp (-(gridDistBlock A B : ℝ))
  have hpre_nn : 0 ≤ pre := mul_nonneg (mul_nonneg (mul_nonneg
    (obsBlockConst_nonneg _ _ _ _) (obsBlockConst_nonneg _ _ _ _)) (Real.exp_pos _).le) (Real.exp_pos _).le
  let fΓ : Finset (ℤ × ℤ) → ℝ := fun γ =>
    if hΔ : Δ_A ∈ γ then
      ∑ tr ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
        ε ^ (γ.card - 1) * Real.exp (4 * (γ.card : ℝ)) *
        ∏ e : ↥((toSingletons γ).erase {Δ_A}),
          Real.exp (-(1 : ℝ) * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    else 0
  have hterm : ∀ Γ ∈ (Λ₀ \ (A ∪ B)).powerset,
      |bridgeAct hM hm_pos Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs) Γ| *
        |bulkRatio hM hm_pos Λ₀ lam (A ∪ B ∪ Γ)| ≤ pre * fΓ (insert Δ_A (insert Δ_B Γ)) := fun Γ hΓ => by
    have hΓ_sub : Γ ⊆ Λ₀ \ (A ∪ B) := Finset.mem_powerset.mp hΓ
    have hdisj_ABΓ : Disjoint (A ∪ B) Γ :=
      Finset.disjoint_left.mpr fun Δ h1 h2 => (Finset.mem_sdiff.mp (hΓ_sub h2)).2 h1
    have hΔA_not : Δ_A ∉ Γ := Finset.disjoint_left.mp hdisj_ABΓ (Finset.mem_union_left _ hΔ_A)
    have hΔB_not : Δ_B ∉ Γ := Finset.disjoint_left.mp hdisj_ABΓ (Finset.mem_union_right _ hΔ_B)
    set γ := insert Δ_A (insert Δ_B Γ)
    have hγ_card : γ.card = Γ.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hΔ_ne, hΔA_not]), Finset.card_insert_of_notMem hΔB_not]
    have hU_sub : A ∪ B ∪ Γ ⊆ Λ₀ :=
      Finset.union_subset (Finset.union_subset hA_sub hB_sub) (hΓ_sub.trans Finset.sdiff_subset)
    have hU_card : (A ∪ B ∪ Γ).card = A.card + B.card + Γ.card := by
      rw [Finset.card_union_of_disjoint hdisj_ABΓ, Finset.card_union_of_disjoint hAB]
    have hrat := abs_bulkRatio_le hM hm hmδ Λ₀ hlam0 hlam1 hU_sub
    have hact := abs_bridgeAct_le hM hm32 hmδ Λ₀ hlam0 hlam1 hA_sub hB_sub hAB hΔ_A hΔ_B hΓ_sub
      fs hfs_supp hMf1 hfs_bd gs hgs_supp hMg1 hgs_bd
    dsimp only [fΓ]
    rw [dif_pos (Finset.mem_insert_self Δ_A _)]
    refine (mul_le_mul hact hrat (abs_nonneg _) (mul_nonneg (mul_nonneg (obsBlockConst_nonneg _ _ _ _)
      (obsBlockConst_nonneg _ _ _ _)) (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hε0 _)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))).trans ?_
    rw [mul_assoc (obsBlockConst _ _ _ _ * _), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun tr htr => ?_
    have htr_tree : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ_A _)) tr := by
      simpa [rootedTrees] using htr
    have hdist_le : (gridDistBlock A B : ℝ) ≤
        (∑ e : ↥((toSingletons γ).erase {Δ_A}),
          (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) + 2 * (γ.card : ℝ) := by
      have h1 : gridDistBlock A B ≤ gridDist Δ_A Δ_B := gridDistBlock_le hΔ_A hΔ_B
      have h2 : gridDist Δ_A Δ_B ≤ polyDiam γ :=
        gridDist_le_polyDiam (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h3 := polyDiam_le_sum_tree_add_two htr_tree
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h3
      have hce : ((toSingletons γ).erase {Δ_A}).card ≤ γ.card :=
        (Finset.card_erase_le).trans (by rw [toSingletons, Finset.card_image_of_injective _ Finset.singleton_injective])
      exact_mod_cast h1.trans (h2.trans (h3.trans (by omega)))
    have hprod_split :
        (∏ e : ↥((toSingletons γ).erase {Δ_A}),
          Real.exp (-2 * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) =
        Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ_A}),
          (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) *
        ∏ e : ↥((toSingletons γ).erase {Δ_A}),
          Real.exp (-(1 : ℝ) * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have hexp_le :
        Real.exp (((A ∪ B ∪ Γ).card : ℝ) / 2) *
        Real.exp (-∑ e : ↥((toSingletons γ).erase {Δ_A}),
          (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) ≤
        Real.exp (((A.card : ℝ) + (B.card : ℝ)) / 2) * Real.exp (-(gridDistBlock A B : ℝ)) *
          Real.exp (4 * (γ.card : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc1 : ((A ∪ B ∪ Γ).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) + (Γ.card : ℝ) := by
        exact_mod_cast hU_card
      have hc2 : (Γ.card : ℝ) ≤ (γ.card : ℝ) := by exact_mod_cast (by omega : Γ.card ≤ γ.card)
      linarith [Nat.cast_nonneg (α := ℝ) γ.card]
    have hsub_eq : γ.card - 1 = Γ.card + 1 := by omega
    rw [hsub_eq, hprod_split]
    set P2 := ∏ e : ↥((toSingletons γ).erase {Δ_A}),
      Real.exp (-(1 : ℝ) * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    have hP2 : 0 ≤ P2 := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hstep := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (mul_nonneg
      (mul_nonneg (obsBlockConst_nonneg A.card (polyDiam A) p Mf) (obsBlockConst_nonneg B.card (polyDiam B) q Mg))
      (pow_nonneg hε0 (Γ.card + 1))) hP2)
    exact (le_of_eq (by dsimp only [ε, P2]; ring)).trans (hstep.trans (le_of_eq (by dsimp only [pre, P2]; ring)))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hinj : Set.InjOn (fun Γ => insert Δ_A (insert Δ_B Γ)) ((Λ₀ \ (A ∪ B)).powerset : Set (Finset (ℤ × ℤ))) :=
    fun Γ₁ h₁ Γ₂ h₂ heq => by
      have hA1 : Δ_A ∉ Γ₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp h₁) h)).2 (Finset.mem_union_left _ hΔ_A)
      have hB1 : Δ_B ∉ Γ₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp h₁) h)).2 (Finset.mem_union_right _ hΔ_B)
      have hA2 : Δ_A ∉ Γ₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp h₂) h)).2 (Finset.mem_union_left _ hΔ_A)
      have hB2 : Δ_B ∉ Γ₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp h₂) h)).2 (Finset.mem_union_right _ hΔ_B)
      have := congrArg (fun S => (S.erase Δ_A).erase Δ_B) heq
      have hnot1 : Δ_A ∉ insert Δ_B Γ₁ := by simp [hΔ_ne, hA1]
      have hnot2 : Δ_A ∉ insert Δ_B Γ₂ := by simp [hΔ_ne, hA2]
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2,
        Finset.erase_insert hB1, Finset.erase_insert hB2] using this
  have himg_sub : (Λ₀ \ (A ∪ B)).powerset.image (fun Γ => insert Δ_A (insert Δ_B Γ)) ⊆
      (polyBox Λ₀).filter (fun γ => Δ_A ∈ γ) := fun γ hγ => by
    obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.mp hγ
    have hΓ_sub := Finset.mem_powerset.mp hΓ
    have hA1 : Δ_A ∉ Γ := fun h => (Finset.mem_sdiff.mp (hΓ_sub h)).2 (Finset.mem_union_left _ hΔ_A)
    have hB1 : Δ_B ∉ Γ := fun h => (Finset.mem_sdiff.mp (hΓ_sub h)).2 (Finset.mem_union_right _ hΔ_B)
    have hsub : insert Δ_A (insert Δ_B Γ) ⊆ Λ₀ :=
      Finset.insert_subset (hA_sub hΔ_A) (Finset.insert_subset (hB_sub hΔ_B) (hΓ_sub.trans Finset.sdiff_subset))
    have hcard2 : 2 ≤ (insert Δ_A (insert Δ_B Γ)).card := by
      rw [Finset.card_insert_of_notMem (by simp [hΔ_ne, hA1]), Finset.card_insert_of_notMem hB1]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcard2⟩,
      Finset.mem_insert_self _ _⟩
  have hf_nn : ∀ γ, 0 ≤ fΓ γ := fun γ => by
    dsimp only [fΓ]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg hε0 _) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · exact le_rfl
  have hsum_tree : (∑ Γ ∈ (Λ₀ \ (A ∪ B)).powerset, fΓ (insert Δ_A (insert Δ_B Γ))) ≤ 1 := by
    calc (∑ Γ ∈ (Λ₀ \ (A ∪ B)).powerset, fΓ (insert Δ_A (insert Δ_B Γ)))
        = ∑ γ ∈ (Λ₀ \ (A ∪ B)).powerset.image (fun Γ => insert Δ_A (insert Δ_B Γ)), fΓ γ :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ_A ∈ γ), fΓ γ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun γ _ _ => hf_nn γ
      _ = rootedTreeSumGeTwo Λ₀ 4 1 ε Δ_A := rfl
      _ ≤ 100 * ε * Real.exp (2 * 4) := rootedTreeSumGeTwo_le Λ₀ le_rfl hε0 hsmall (hA_sub hΔ_A)
      _ ≤ 1 := by simpa [show (2 : ℝ) * 4 = 8 by norm_num] using hsmall2
  exact (mul_le_mul_of_nonneg_left hsum_tree hpre_nn).trans_eq (mul_one _)

/-! ### 4. Headline Finite-Volume Uniform Exponential Clustering Theorem -/

/-- **Uniform Finite-Volume Exponential Clustering (`hdExpect_connected_smearedProd_decay`):**
for all `1 ≤ M`, `mCluster0 ≤ m`, `m * (M : ℝ)⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, disjoint nonempty
blocks `A, B ⊆ Λ₀`, and smeared products supported on `A` and `B` with uniform bounds
`Mf ≥ 1` and `Mg ≥ 1`:
`|⟨F G⟩_{Λ₀} - ⟨F⟩_{Λ₀} ⟨G⟩_{Λ₀}| ≤ C(A, p, Mf) * C(B, q, Mg) * exp (-gridDistBlock A B)`,
with `obsClusterDecayConst` strictly independent of `(M, Λ₀, m, lam)`. -/
theorem hdExpect_connected_smearedProd_decay {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A B : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) (hB_sub : B ⊆ Λ₀)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hAB : Disjoint A B)
    {p q : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ A → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf)
    (gs : Fin q → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hgs_supp : ∀ r x, sqOf M x.1 ∉ B → gs r x = 0)
    {Mg : ℝ} (hMg1 : 1 ≤ Mg) (hgs_bd : ∀ r x, |gs r x| ≤ Mg) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    |hdExpect hM hm_pos Λ₀ lam (fun φ => smearedProd M Λ₀ fs φ * smearedProd M Λ₀ gs φ) -
      hdExpect hM hm_pos Λ₀ lam (smearedProd M Λ₀ fs) *
        hdExpect hM hm_pos Λ₀ lam (smearedProd M Λ₀ gs)| ≤
      obsClusterDecayConst A.card (polyDiam A) p Mf *
        obsClusterDecayConst B.card (polyDiam B) q Mg *
        Real.exp (-(gridDistBlock A B : ℝ)) := by
  intro hm_pos
  have hm1 : 1 ≤ m := by linarith [mCluster0_ge_32]
  obtain ⟨Δ_A, hΔ_A⟩ := hA_ne
  obtain ⟨Δ_B, hΔ_B⟩ := hB_ne
  rw [connected_corr_bbf_decomp hM hm1 hmδ Λ₀ hlam0 hA_sub hB_sub ⟨Δ_A, hΔ_A⟩ ⟨Δ_B, hΔ_B⟩ hAB
    (isSmoothPoly_smearedProd M Λ₀ fs) (dependsOnlyOn_smearedProd hfs_supp)
    (isSmoothPoly_smearedProd M Λ₀ gs) (dependsOnlyOn_smearedProd hgs_supp)]
  refine (abs_add_le _ _).trans ?_
  -- Part 1: double pinned sum (disjoint + overlapping)
  let wA : Finset (ℤ × ℤ) → ℝ := fun Γ_A =>
    |pinnedAct hM hm_pos Λ₀ lam A (smearedProd M Λ₀ fs) Γ_A| *
      ((A ∪ Γ_A).card : ℝ) * Real.exp (((A ∪ Γ_A).card : ℝ) / 2 + (polyDiam (A ∪ Γ_A) : ℝ))
  let wB : Finset (ℤ × ℤ) → ℝ := fun Γ_B =>
    |pinnedAct hM hm_pos Λ₀ lam B (smearedProd M Λ₀ gs) Γ_B| *
      ((B ∪ Γ_B).card : ℝ) * Real.exp (((B ∪ Γ_B).card : ℝ) / 2 + (polyDiam (B ∪ Γ_B) : ℝ))
  have hpart1 :
      |∑ Γ_A ∈ (Λ₀ \ A).powerset, ∑ Γ_B ∈ (Λ₀ \ B).powerset,
        if Disjoint (A ∪ Γ_A) (B ∪ Γ_B) then
          pinnedAct hM hm_pos Λ₀ lam A (smearedProd M Λ₀ fs) Γ_A *
            pinnedAct hM hm_pos Λ₀ lam B (smearedProd M Λ₀ gs) Γ_B *
            (bulkRatio hM hm_pos Λ₀ lam ((A ∪ Γ_A) ∪ (B ∪ Γ_B)) -
              bulkRatio hM hm_pos Λ₀ lam (A ∪ Γ_A) * bulkRatio hM hm_pos Λ₀ lam (B ∪ Γ_B))
        else
          -(pinnedAct hM hm_pos Λ₀ lam A (smearedProd M Λ₀ fs) Γ_A *
            pinnedAct hM hm_pos Λ₀ lam B (smearedProd M Λ₀ gs) Γ_B *
            (bulkRatio hM hm_pos Λ₀ lam (A ∪ Γ_A) * bulkRatio hM hm_pos Λ₀ lam (B ∪ Γ_B)))| ≤
      Real.exp 4 * Real.exp (-(gridDistBlock A B : ℝ)) *
        (∑ Γ_A ∈ (Λ₀ \ A).powerset, wA Γ_A) * (∑ Γ_B ∈ (Λ₀ \ B).powerset, wB Γ_B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ Γ_A ∈ (Λ₀ \ A).powerset,
        |∑ Γ_B ∈ (Λ₀ \ B).powerset,
          if Disjoint (A ∪ Γ_A) (B ∪ Γ_B) then
            pinnedAct hM hm_pos Λ₀ lam A (smearedProd M Λ₀ fs) Γ_A *
              pinnedAct hM hm_pos Λ₀ lam B (smearedProd M Λ₀ gs) Γ_B *
              (bulkRatio hM hm_pos Λ₀ lam ((A ∪ Γ_A) ∪ (B ∪ Γ_B)) -
                bulkRatio hM hm_pos Λ₀ lam (A ∪ Γ_A) * bulkRatio hM hm_pos Λ₀ lam (B ∪ Γ_B))
          else
            -(pinnedAct hM hm_pos Λ₀ lam A (smearedProd M Λ₀ fs) Γ_A *
              pinnedAct hM hm_pos Λ₀ lam B (smearedProd M Λ₀ gs) Γ_B *
              (bulkRatio hM hm_pos Λ₀ lam (A ∪ Γ_A) * bulkRatio hM hm_pos Λ₀ lam (B ∪ Γ_B)))| ≤
        Real.exp 4 * Real.exp (-(gridDistBlock A B : ℝ)) * wA Γ_A *
          ∑ Γ_B ∈ (Λ₀ \ B).powerset, wB Γ_B := fun Γ_A hΓ_A => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun Γ_B hΓ_B => ?_
      have hUA_sub : A ∪ Γ_A ⊆ Λ₀ :=
        Finset.union_subset hA_sub ((Finset.mem_powerset.mp hΓ_A).trans Finset.sdiff_subset)
      have hUB_sub : B ∪ Γ_B ⊆ Λ₀ :=
        Finset.union_subset hB_sub ((Finset.mem_powerset.mp hΓ_B).trans Finset.sdiff_subset)
      have hUA_ne : (A ∪ Γ_A).Nonempty := ⟨Δ_A, Finset.mem_union_left _ hΔ_A⟩
      have hUB_ne : (B ∪ Γ_B).Nonempty := ⟨Δ_B, Finset.mem_union_left _ hΔ_B⟩
      have hUA_1 : (1 : ℝ) ≤ ((A ∪ Γ_A).card : ℝ) := by exact_mod_cast hUA_ne.card_pos
      have hUB_1 : (1 : ℝ) ≤ ((B ∪ Γ_B).card : ℝ) := by exact_mod_cast hUB_ne.card_pos
      have htri : (gridDistBlock A B : ℝ) ≤ (gridDistBlock (A ∪ Γ_A) (B ∪ Γ_B) : ℝ) +
          (polyDiam (A ∪ Γ_A) : ℝ) + (polyDiam (B ∪ Γ_B) : ℝ) + 4 := by
        exact_mod_cast gridDistBlock_le_union_diam Finset.subset_union_left Finset.subset_union_left
          ⟨Δ_A, hΔ_A⟩ ⟨Δ_B, hΔ_B⟩
      set pA := |pinnedAct hM hm_pos Λ₀ lam A (smearedProd M Λ₀ fs) Γ_A|
      set pB := |pinnedAct hM hm_pos Λ₀ lam B (smearedProd M Λ₀ gs) Γ_B|
      have hpAB : 0 ≤ pA * pB := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      split_ifs with hdisj
      · rw [abs_mul, abs_mul]
        have hdiff := abs_bulkRatio_diff_le hM hm hmδ Λ₀ hlam0 hlam1 hUA_sub hUB_sub hUA_ne
        have hexp : Real.exp ((((A ∪ Γ_A).card : ℝ) + ((B ∪ Γ_B).card : ℝ)) / 2) *
              Real.exp (-(gridDistBlock (A ∪ Γ_A) (B ∪ Γ_B) : ℝ)) ≤
            Real.exp 4 * Real.exp (-(gridDistBlock A B : ℝ)) *
              Real.exp (((A ∪ Γ_A).card : ℝ) / 2 + (polyDiam (A ∪ Γ_A) : ℝ)) *
              Real.exp (((B ∪ Γ_B).card : ℝ) / 2 + (polyDiam (B ∪ Γ_B) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hdiff hpAB
        have h2 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hpAB (Nat.cast_nonneg (α := ℝ) (B ∪ Γ_B).card))
        have h3 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hpAB hUA_1)
          (show 0 ≤ ((B ∪ Γ_B).card : ℝ) * (Real.exp 4 * Real.exp (-(gridDistBlock A B : ℝ)) *
            Real.exp (((A ∪ Γ_A).card : ℝ) / 2 + (polyDiam (A ∪ Γ_A) : ℝ)) *
            Real.exp (((B ∪ Γ_B).card : ℝ) / 2 + (polyDiam (B ∪ Γ_B) : ℝ))) by positivity)
        exact h1.trans ((le_of_eq (by ring)).trans (h2.trans ((le_of_eq (by ring)).trans
          (h3.trans (le_of_eq (by dsimp only [wA, wB, pA, pB]; ring))))))
      · rw [abs_neg, abs_mul, abs_mul, abs_mul]
        have hgd0 : gridDistBlock (A ∪ Γ_A) (B ∪ Γ_B) = 0 := gridDistBlock_eq_zero_of_not_disjoint hdisj
        rw [hgd0, Nat.cast_zero, zero_add] at htri
        have hprod_r := mul_le_mul (abs_bulkRatio_le hM hm hmδ Λ₀ hlam0 hlam1 hUA_sub)
          (abs_bulkRatio_le hM hm hmδ Λ₀ hlam0 hlam1 hUB_sub) (abs_nonneg _) (Real.exp_pos _).le
        have hexp : Real.exp (((A ∪ Γ_A).card : ℝ) / 2) * Real.exp (((B ∪ Γ_B).card : ℝ) / 2) ≤
            Real.exp 4 * Real.exp (-(gridDistBlock A B : ℝ)) *
              Real.exp (((A ∪ Γ_A).card : ℝ) / 2 + (polyDiam (A ∪ Γ_A) : ℝ)) *
              Real.exp (((B ∪ Γ_B).card : ℝ) / 2 + (polyDiam (B ∪ Γ_B) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have h2 := mul_le_mul_of_nonneg_left hexp hpAB
        have h3 := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hpAB (one_le_mul_of_one_le_of_one_le hUA_1 hUB_1))
          (show 0 ≤ Real.exp 4 * Real.exp (-(gridDistBlock A B : ℝ)) *
            Real.exp (((A ∪ Γ_A).card : ℝ) / 2 + (polyDiam (A ∪ Γ_A) : ℝ)) *
            Real.exp (((B ∪ Γ_B).card : ℝ) / 2 + (polyDiam (B ∪ Γ_B) : ℝ)) by positivity)
        exact (mul_le_mul_of_nonneg_left hprod_r hpAB).trans
          (h2.trans ((le_of_eq (by ring)).trans (h3.trans (le_of_eq (by dsimp only [wA, wB, pA, pB]; ring)))))
    refine (Finset.sum_le_sum hinner).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hSA := pinned_weighted_sum_le hM hm hmδ Λ₀ hlam0 hlam1 hA_sub hΔ_A fs hfs_supp hMf1 hfs_bd
  have hSB := pinned_weighted_sum_le hM hm hmδ Λ₀ hlam0 hlam1 hB_sub hΔ_B gs hgs_supp hMg1 hgs_bd
  have hpart2 :
      |∑ Γ_AB ∈ (Λ₀ \ (A ∪ B)).powerset,
        bridgeAct hM hm_pos Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs) Γ_AB *
          bulkRatio hM hm_pos Λ₀ lam (A ∪ B ∪ Γ_AB)| ≤
      obsBlockConst A.card (polyDiam A) p Mf * obsBlockConst B.card (polyDiam B) q Mg *
        Real.exp (((A.card : ℝ) + (B.card : ℝ)) / 2) * Real.exp (-(gridDistBlock A B : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact bridge_weighted_sum_le hM hm hmδ Λ₀ hlam0 hlam1 hA_sub hB_sub hAB hΔ_A hΔ_B
      fs hfs_supp hMf1 hfs_bd gs hgs_supp hMg1 hgs_bd
  have hpart1' : Real.exp 4 * Real.exp (-(gridDistBlock A B : ℝ)) *
        (∑ Γ_A ∈ (Λ₀ \ A).powerset, wA Γ_A) * (∑ Γ_B ∈ (Λ₀ \ B).powerset, wB Γ_B) ≤
      (1 / 4 : ℝ) * (obsClusterDecayConst A.card (polyDiam A) p Mf *
        obsClusterDecayConst B.card (polyDiam B) q Mg * Real.exp (-(gridDistBlock A B : ℝ))) := by
    have hwB_nn : 0 ≤ ∑ Γ_B ∈ (Λ₀ \ B).powerset, wB Γ_B :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
    have hSA' : (∑ Γ_A ∈ (Λ₀ \ A).powerset, wA Γ_A) ≤
        obsBlockConst A.card (polyDiam A) p Mf * max 1 (A.card : ℝ) *
          Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 8) * 2 :=
      hSA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (obsBlockConst_nonneg _ _ _ _)) (Real.exp_pos _).le) (by norm_num))
    have hSB' : (∑ Γ_B ∈ (Λ₀ \ B).powerset, wB Γ_B) ≤
        obsBlockConst B.card (polyDiam B) q Mg * max 1 (B.card : ℝ) *
          Real.exp ((B.card : ℝ) / 2 + 2 * (polyDiam B : ℝ) + 8) * 2 :=
      hSB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (obsBlockConst_nonneg _ _ _ _)) (Real.exp_pos _).le) (by norm_num))
    have hmulAB := mul_le_mul hSA' hSB' hwB_nn (mul_nonneg (mul_nonneg
      (mul_nonneg (obsBlockConst_nonneg _ _ _ _) (le_trans zero_le_one (le_max_left _ _))) (Real.exp_pos _).le) (by norm_num))
    have hmul4 := mul_le_mul_of_nonneg_left hmulAB (mul_nonneg (Real.exp_pos 4).le (Real.exp_pos (-(gridDistBlock A B : ℝ))).le)
    refine (le_of_eq (by ring)).trans (hmul4.trans (le_of_eq ?_))
    unfold obsClusterDecayConst
    have hexp_eq : Real.exp 4 * Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 8) *
          Real.exp ((B.card : ℝ) / 2 + 2 * (polyDiam B : ℝ) + 8) =
        Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 10) *
          Real.exp ((B.card : ℝ) / 2 + 2 * (polyDiam B : ℝ) + 10) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (obsBlockConst A.card (polyDiam A) p Mf * max 1 (A.card : ℝ) *
      obsBlockConst B.card (polyDiam B) q Mg * max 1 (B.card : ℝ) *
      Real.exp (-(gridDistBlock A B : ℝ)) * 4) * hexp_eq
  have hterm2_final :
      obsBlockConst A.card (polyDiam A) p Mf * obsBlockConst B.card (polyDiam B) q Mg *
        Real.exp (((A.card : ℝ) + (B.card : ℝ)) / 2) * Real.exp (-(gridDistBlock A B : ℝ)) ≤
      (1 / 4 : ℝ) * (obsClusterDecayConst A.card (polyDiam A) p Mf *
        obsClusterDecayConst B.card (polyDiam B) q Mg * Real.exp (-(gridDistBlock A B : ℝ))) := by
    unfold obsClusterDecayConst
    have hexp_le : Real.exp (((A.card : ℝ) + (B.card : ℝ)) / 2) ≤
        Real.exp ((A.card : ℝ) / 2 + 2 * (polyDiam A : ℝ) + 10) *
          Real.exp ((B.card : ℝ) / 2 + 2 * (polyDiam B : ℝ) + 10) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (polyDiam A), Nat.cast_nonneg (α := ℝ) (polyDiam B)])
    have h12 : (1 : ℝ) ≤ max 1 (A.card : ℝ) * max 1 (B.card : ℝ) * 4 := by
      nlinarith [le_max_left (1 : ℝ) (A.card : ℝ), le_max_left (1 : ℝ) (B.card : ℝ)]
    have h := mul_le_mul hexp_le h12 zero_le_one (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (mul_nonneg (obsBlockConst_nonneg A.card (polyDiam A) p Mf) (obsBlockConst_nonneg B.card (polyDiam B) q Mg)))
      (Real.exp_pos (-(gridDistBlock A B : ℝ))).le
    exact (le_of_eq (by ring)).trans (h'.trans (le_of_eq (by ring)))
  have hnn_final : 0 ≤ obsClusterDecayConst A.card (polyDiam A) p Mf *
      obsClusterDecayConst B.card (polyDiam B) q Mg * Real.exp (-(gridDistBlock A B : ℝ)) :=
    mul_nonneg (mul_nonneg (obsClusterDecayConst_nonneg _ _ _ _) (obsClusterDecayConst_nonneg _ _ _ _))
      (Real.exp_pos _).le
  linarith [hpart1.trans hpart1', hpart2.trans hterm2_final]

end

end SymmetryPhysics.QFT2D.Phi42D
