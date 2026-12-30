/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingObsTreeLam
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsAct
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterKP

/-!
# `lam²` Pinned-Activity Bound for `|Γ| ≥ 2` Clusters

Combines `abs_treeExpect_obs_le_lam_sq`, `abs_bulkRatio_le`, and `rootedTreeSum_le` to prove:

1. `abs_pinnedAct_le_lam_sq`: `|pinnedAct {Δ₀} (smearedProd fs) Γ| ≤ lam ^ 2 * ...` for `2 ≤ Γ.card`.
2. `pinned_geTwo_sum_le_lam_sq`: uniform `(M, Λ₀)` bound
   `∑_{|Γ| ≥ 2} |pinnedAct {Δ₀} (smearedProd fs) Γ * bulkRatio ({Δ₀} ∪ Γ)| ≤ lam ^ 2 * (obsBlockConst 1 0 p Mf * (2 * exp 1))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Pinned activity bound retaining the explicit `lam ^ 2` factor for `2 ≤ Γ.card`. -/
theorem abs_pinnedAct_le_lam_sq {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm32 : 32 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀) {Γ : Finset (ℤ × ℤ)} (hΓ_sub : Γ ⊆ Λ₀ \ {Δ₀}) (hΓ_card : 2 ≤ Γ.card)
    {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ ({Δ₀} : Finset (ℤ × ℤ)) → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf) :
    let hm : 0 < m := by linarith
    let V₂ := toSingletons (insert Δ₀ Γ)
    |pinnedAct hM hm Λ₀ lam {Δ₀} (smearedProd M Λ₀ fs) Γ| ≤
      lam ^ 2 * obsBlockConst 1 0 p Mf *
      ∑ tr ∈ rootedTrees V₂ (Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ₀ Γ)),
        (bulkActConst / Real.sqrt m) ^ Γ.card *
        ∏ e : ↥(V₂.erase {Δ₀}),
          Real.exp (-2 * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
  classical
  intro hm V₂
  have hm1 : 1 ≤ m := by linarith
  have hΔ₀_not : Δ₀ ∉ Γ := fun h => (Finset.mem_sdiff.mp (hΓ_sub h)).2 (Finset.mem_singleton_self _)
  have hdisj_AΓ : Disjoint ({Δ₀} : Finset (ℤ × ℤ)) Γ := Finset.disjoint_singleton_left.mpr hΔ₀_not
  have hA_not : ({Δ₀} : Finset (ℤ × ℤ)) ∉ toSingletons Γ := fun h => by
    obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp h
    exact hΔ₀_not (Finset.singleton_injective heq ▸ hΔ)
  have hV_eq : insert ({Δ₀} : Finset (ℤ × ℤ)) (toSingletons Γ) = V₂ := by
    unfold V₂ toSingletons; rw [Finset.image_insert]
  have hB₂ : ({Δ₀} : Finset (ℤ × ℤ)) ∈ V₂ := Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ₀ Γ)
  have hdisj : DisjointBlockFamily V₂ := disjointBlockFamily_toSingletons (insert Δ₀ Γ)
  have hV_sub : ∀ B ∈ V₂, B ⊆ Λ₀ := fun B hB => by
    obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hB
    rcases Finset.mem_insert.mp hΔ with rfl | hΓ
    · exact Finset.singleton_subset_iff.mpr hΔ₀
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (hΓ_sub hΓ)).1
  have hV_ne : ∀ B ∈ V₂, B.Nonempty := fun B hB => by
    obtain ⟨Δ, _, rfl⟩ := mem_toSingletons.mp hB; exact Finset.singleton_nonempty Δ
  let nObs : ↥V₂ → ℕ := fun u => if u.1 = {Δ₀} then p else 0
  let fsB : ∀ u : ↥V₂, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ := fun u =>
    if h : u.1 = {Δ₀} then fun r => fs (Fin.cast (by simp [nObs, h]) r)
    else fun r => Fin.elim0 (Fin.cast (by simp [nObs, h]) r)
  let MfB : ↥V₂ → ℝ := fun u => if u.1 = {Δ₀} then Mf else 1
  have hfsB_supp : ∀ u r x, sqOf M x.1 ∉ u.1 → fsB u r x = 0 := fun u r x hx => by
    dsimp only [fsB]; split_ifs with h
    · exact hfs_supp _ x (h ▸ hx)
    · exact Fin.elim0 (Fin.cast (by simp [nObs, h]) r)
  have hMfB1 : ∀ u, 1 ≤ MfB u := fun u => by dsimp only [MfB]; split_ifs; exact hMf1; exact le_rfl
  have hfsB_bd : ∀ u r x, |fsB u r x| ≤ MfB u := fun u r x => by
    dsimp only [fsB, MfB]; split_ifs with h
    · exact hfs_bd _ x
    · exact Fin.elim0 (Fin.cast (by simp [nObs, h]) r)
  have hw_eq : ∀ u : ↥V₂, obsWeight1 M m Λ₀ lam {Δ₀} (smearedProd M Λ₀ fs) u.1 =
      obsBlockW M m Λ₀ lam u.1 (fsB u) := fun u => by
    funext φ; unfold obsWeight1 obsBlockW smearedProd; dsimp only [fsB]
    by_cases h : u.1 = {Δ₀}
    · rw [if_pos h, dif_pos h]; refine congrArg₂ (· * ·) ?_ (by rw [h])
      symm; exact Fintype.prod_equiv (finCongr (by simp [nObs, h])) _ _ fun _ => rfl
    · rw [if_neg h, dif_neg h]
      have hn0 : nObs u = 0 := by simp [nObs, h]
      have hprod1 : (∏ r : Fin (nObs u), smearedField M Λ₀ (Fin.elim0 (Fin.cast hn0 r)) φ) = 1 :=
        Finset.prod_eq_one fun r _ => Fin.elim0 (Fin.cast hn0 r)
      rw [hprod1, one_mul]
  have hbulk_ge : 2 ≤ (Finset.univ.filter fun u : ↥V₂ => u.1 ≠ {Δ₀} ∧ nObs u = 0).card := by
    have hcard_er : (Finset.univ.filter fun u : ↥V₂ => u.1 ≠ {Δ₀} ∧ nObs u = 0).card = Γ.card := by
      refine Finset.card_bij (fun u _ => singSq u)
        (fun u hu => by
          have hne : u.1 ≠ {Δ₀} := (Finset.mem_filter.mp hu).2.1
          have hmem := singSq_mem u
          rcases Finset.mem_insert.mp hmem with h | h
          · exfalso; apply hne; rw [singSq_eq_block u, h]
          · exact h)
        (fun u₁ _ u₂ _ h => singSq_injective h)
        (fun Δ hΔ => by
          have hmem : ({Δ} : Finset (ℤ × ℤ)) ∈ V₂ := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hΔ)
          have hne : ({Δ} : Finset (ℤ × ℤ)) ≠ {Δ₀} := fun heq => hΔ₀_not ((Finset.singleton_injective heq) ▸ hΔ)
          refine ⟨⟨{Δ}, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, by simp [nObs, hne]⟩, ?_⟩
          exact Finset.singleton_injective (singSq_eq_block ⟨{Δ}, hmem⟩).symm)
    omega
  let rawBulk : ℝ := degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)
  have hbbf := abs_bbfAct_le_treeSum_eq hM hm Λ₀ (obsWeight1 M m Λ₀ lam {Δ₀} (smearedProd M Λ₀ fs))
    hA_not hV_eq hB₂ hdisj (fun X _ => obsWeight1_smooth_dep hlam0 hfs_supp X)
    (fun tr => lam ^ 2 * (obsBlockRawConst 1 0 p Mf * rawBulk ^ Γ.card *
      (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card *
      ∏ e : ↥(V₂.erase {Δ₀}), Real.exp (-2 * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))))
    (fun tr htr C hC hC_le hC_diag hC_entry => by
      have htr' : IsRootedTree V₂ hB₂ tr := (Finset.mem_filter.mp htr).2
      have htree := abs_treeExpect_obs_le_lam_sq hM hm32 hmδ Λ₀ hlam0 hlam1 hdisj hV_sub hV_ne
        htr' singSq (fun u => by rw [singSq_eq_block u]; exact Finset.mem_singleton_self _)
        nObs fsB hfsB_supp MfB hMfB1 hfsB_bd
        (obsWeight1 M m Λ₀ lam {Δ₀} (smearedProd M Λ₀ fs)) hw_eq C hC hC_le hC_diag hC_entry hbulk_ge
      refine htree.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam))
      have hcardE : Fintype.card ↥(V₂.erase {Δ₀}) = Γ.card := by
        rw [Fintype.card_coe, ← hV_eq, Finset.erase_insert hA_not, toSingletons,
          Finset.card_image_of_injective Γ Finset.singleton_injective]
      rw [Finset.prod_mul_distrib (s := Finset.univ (α := ↥(V₂.erase {Δ₀}))), Finset.prod_const,
        Finset.card_univ, hcardE, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨{Δ₀}, hB₂⟩ : ↥V₂))]
      have hrest : (∏ u ∈ Finset.univ.erase (⟨{Δ₀}, hB₂⟩ : ↥V₂),
          if u.1.card = 1 ∧ nObs u = 0 then rawBulk
          else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (MfB u)) = rawBulk ^ Γ.card := by
        have heq_f : ∀ u ∈ Finset.univ.erase (⟨{Δ₀}, hB₂⟩ : ↥V₂),
            (if u.1.card = 1 ∧ nObs u = 0 then rawBulk
             else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (MfB u)) = rawBulk := fun u hu => by
          have hne : u.1 ≠ {Δ₀} := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          obtain ⟨Δ, _, hΔ⟩ := mem_toSingletons.mp u.2
          rw [if_pos ⟨by rw [hΔ, Finset.card_singleton], by simp [nObs, hne]⟩]
        rw [Finset.prod_congr rfl heq_f, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_coe, ← hV_eq, Finset.card_insert_of_notMem hA_not,
          toSingletons, Finset.card_image_of_injective Γ Finset.singleton_injective, Nat.add_sub_cancel]
      rw [hrest]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg
        (le_trans zero_le_one (one_le_degCrushConst one_le_bulkDegBase))
        (le_trans zero_le_one (le_max_left _ _))) _)
      have hdiam0 : polyDiam ({Δ₀} : Finset (ℤ × ℤ)) = 0 := by simp [polyDiam, gridDist]
      have hroot_le := singleton_bulkRaw_le_obsBlockRaw 1 0 p Mf
      simpa [nObs, MfB, hdiam0] using hroot_le)
  have hAUΓ_sub : {Δ₀} ∪ Γ ⊆ Λ₀ := Finset.union_subset (Finset.singleton_subset_iff.mpr hΔ₀) (hΓ_sub.trans Finset.sdiff_subset)
  have hprod_lb := sqZ0_prod_ge_exp hM hm1 hmδ Λ₀ hlam0 hlam1 hAUΓ_sub
  have hprod_pos : 0 < ∏ Δ ∈ ({Δ₀} : Finset (ℤ × ℤ)) ∪ Γ, sqZ0 hM hm Λ₀ lam Δ :=
    lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hprod_lb
  unfold pinnedAct
  rw [abs_div, abs_of_pos hprod_pos]
  have hdiv := div_le_div₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg lam) (mul_nonneg (mul_nonneg
      (mul_nonneg (obsBlockRawConst_nonneg _ _ _ _) (pow_nonneg (mul_nonneg
        (le_trans zero_le_one (one_le_degCrushConst one_le_bulkDegBase))
        (le_trans zero_le_one (le_max_left _ _))) _))
      (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
    hbbf (pow_pos (Real.exp_pos _) _) hprod_lb
  refine hdiv.trans ?_
  have hcard_u : (({Δ₀} : Finset (ℤ × ℤ)) ∪ Γ).card = 1 + Γ.card := by
    rw [Finset.card_union_of_disjoint hdisj_AΓ, Finset.card_singleton]
  have hexp_inv : (Real.exp (-3 * wickShiftL2Const) ^ (({Δ₀} : Finset (ℤ × ℤ)) ∪ Γ).card)⁻¹ =
      Real.exp (3 * wickShiftL2Const) ^ 1 * Real.exp (3 * wickShiftL2Const) ^ Γ.card := by
    rw [hcard_u, pow_add, mul_inv, ← inv_pow, ← inv_pow, ← Real.exp_neg,
      show -(-3 * wickShiftL2Const) = 3 * wickShiftL2Const by ring]
  rw [div_eq_mul_inv, hexp_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun tr _ => ?_
  have hre : lam ^ 2 * (obsBlockRawConst 1 0 p Mf * rawBulk ^ Γ.card *
      (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card *
      ∏ e : ↥(V₂.erase {Δ₀}), Real.exp (-2 * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
      (Real.exp (3 * wickShiftL2Const) ^ 1 * Real.exp (3 * wickShiftL2Const) ^ Γ.card) =
      lam ^ 2 * obsBlockConst 1 0 p Mf *
      (bulkVertConst ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card) *
      ∏ e : ↥(V₂.erase {Δ₀}), Real.exp (-2 * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
    unfold obsBlockConst bulkVertConst; dsimp only [rawBulk]; rw [mul_pow]; ring
  rw [hre, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) (mul_nonneg (sq_nonneg lam) (obsBlockConst_nonneg _ _ _ _))
  have hbv : bulkVertConst ^ Γ.card ≤ (bulkVertConst ^ 2) ^ Γ.card := by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_bulkVertConst (by omega)
  calc bulkVertConst ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card
      ≤ (bulkVertConst ^ 2) ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card :=
        mul_le_mul_of_nonneg_right hbv (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _)
    _ = (bulkActConst / Real.sqrt m) ^ Γ.card := by unfold bulkActConst; rw [← mul_pow]; congr 1; ring

/-- Uniform `(M, Λ₀)` `O(lam²)` bound on the sum over all `|Γ| ≥ 2` pinned clusters around `{Δ₀}`. -/
theorem pinned_geTwo_sum_le_lam_sq {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀)
    {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ ({Δ₀} : Finset (ℤ × ℤ)) → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    ∑ Γ ∈ (Λ₀ \ {Δ₀}).powerset.filter (fun Γ => 2 ≤ Γ.card),
      |pinnedAct hM hm_pos Λ₀ lam {Δ₀} (smearedProd M Λ₀ fs) Γ *
        bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ Γ)| ≤
      lam ^ 2 * (obsBlockConst 1 0 p Mf * (2 * Real.exp 1)) := by
  intro hm_pos
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  set ε : ℝ := bulkActConst / Real.sqrt m
  have hε0 : 0 ≤ ε := div_nonneg bulkActConst_pos.le (Real.sqrt_nonneg _)
  have hsmall : 50 * ε * Real.exp 1 ≤ 1 / 2 := by
    have hsqrt_ge : 200 * bulkActConst * Real.exp 8 ≤ Real.sqrt m := by
      have h1 : (200 * bulkActConst * Real.exp 8) ^ 2 ≤ m := (le_max_right _ _).trans hm
      have hnn : 0 ≤ 200 * bulkActConst * Real.exp 8 :=
        mul_nonneg (mul_nonneg (by norm_num) bulkActConst_pos.le) (Real.exp_pos _).le
      calc 200 * bulkActConst * Real.exp 8
          = Real.sqrt ((200 * bulkActConst * Real.exp 8) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt m := Real.sqrt_le_sqrt h1
    have h18 : Real.exp 1 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
    rw [show 50 * ε * Real.exp 1 = (50 * bulkActConst * Real.exp 1) / Real.sqrt m by dsimp only [ε]; ring,
      div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    nlinarith [bulkActConst_pos, Real.exp_pos (1 : ℝ)]
  let wTree : Finset (ℤ × ℤ) → ℝ := fun γ =>
    if hΔ : Δ₀ ∈ γ then
      ∑ tr ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ),
        ε ^ (γ.card - 1) * Real.exp (1 * (γ.card : ℝ)) *
        ∏ e : ↥((toSingletons γ).erase {Δ₀}),
          Real.exp (-2 * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    else 0
  have hwTree_nn : ∀ γ, 0 ≤ wTree γ := fun γ => by
    dsimp only [wTree]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg hε0 _) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · exact le_rfl
  have hterm : ∀ Γ ∈ (Λ₀ \ {Δ₀}).powerset.filter (fun Γ => 2 ≤ Γ.card),
      |pinnedAct hM hm_pos Λ₀ lam {Δ₀} (smearedProd M Λ₀ fs) Γ *
        bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ Γ)| ≤
      lam ^ 2 * obsBlockConst 1 0 p Mf * wTree (insert Δ₀ Γ) := fun Γ hΓ => by
    have hΓ_sub : Γ ⊆ Λ₀ \ {Δ₀} := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    have hΓ_card : 2 ≤ Γ.card := (Finset.mem_filter.mp hΓ).2
    have hΔ₀_not : Δ₀ ∉ Γ := fun h => (Finset.mem_sdiff.mp (hΓ_sub h)).2 (Finset.mem_singleton_self _)
    have hU_eq : ({Δ₀} : Finset (ℤ × ℤ)) ∪ Γ = insert Δ₀ Γ := Finset.singleton_union Δ₀ Γ
    have hU_sub : ({Δ₀} : Finset (ℤ × ℤ)) ∪ Γ ⊆ Λ₀ :=
      Finset.union_subset (Finset.singleton_subset_iff.mpr hΔ₀) (hΓ_sub.trans Finset.sdiff_subset)
    rw [abs_mul]
    have h1 := abs_pinnedAct_le_lam_sq hM hm32 hmδ Λ₀ hlam0 hlam1 hΔ₀ hΓ_sub hΓ_card fs hfs_supp hMf1 hfs_bd
    have h2 := abs_bulkRatio_le hM hm hmδ Λ₀ hlam0 hlam1 hU_sub
    have hexp_le : Real.exp (((({Δ₀} : Finset (ℤ × ℤ)) ∪ Γ).card : ℝ) / 2) ≤
        Real.exp (1 * ((insert Δ₀ Γ).card : ℝ)) := by
      rw [hU_eq]; exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (insert Δ₀ Γ).card])
    have hcard_sub : (insert Δ₀ Γ).card - 1 = Γ.card := by
      rw [Finset.card_insert_of_notMem hΔ₀_not, Nat.add_sub_cancel]
    refine (mul_le_mul h1 (h2.trans hexp_le) (abs_nonneg _) (by
      exact mul_nonneg (mul_nonneg (sq_nonneg lam) (obsBlockConst_nonneg _ _ _ _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hε0 _) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))).trans_eq ?_
    dsimp only [wTree]; rw [dif_pos (Finset.mem_insert_self Δ₀ Γ), hcard_sub, mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by dsimp only [ε]; ring
  have hsum_img : (∑ Γ ∈ (Λ₀ \ {Δ₀}).powerset.filter (fun Γ => 2 ≤ Γ.card), wTree (insert Δ₀ Γ)) ≤
      rootedTreeSum Λ₀ 1 2 ε Λ₀.card Δ₀ := by
    have hinj : Set.InjOn (insert Δ₀) (((Λ₀ \ {Δ₀}).powerset.filter (fun Γ => 2 ≤ Γ.card) : Finset (Finset (ℤ × ℤ))) : Set (Finset (ℤ × ℤ))) := by
      intro Γ₁ h₁ Γ₂ h₂ heq
      have h₁' := Finset.mem_coe.mp h₁
      have h₂' := Finset.mem_coe.mp h₂
      have hnot₁ : Δ₀ ∉ Γ₁ := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁').1 h)).2 (Finset.mem_singleton_self _)
      have hnot₂ : Δ₀ ∉ Γ₂ := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h₂').1 h)).2 (Finset.mem_singleton_self _)
      have := congrArg (fun S => S.erase Δ₀) heq
      rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at this
    rw [← Finset.sum_image hinj]
    unfold rootedTreeSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) (fun γ _ _ => hwTree_nn γ)
    obtain ⟨Γ, hΓ, rfl⟩ := Finset.mem_image.mp hγ
    have hΓ_sub : Γ ⊆ Λ₀ \ {Δ₀} := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    have hins_sub : insert Δ₀ Γ ⊆ Λ₀ := Finset.insert_subset hΔ₀ (hΓ_sub.trans Finset.sdiff_subset)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub,
      Finset.mem_insert_self Δ₀ Γ, Finset.card_le_card hins_sub⟩
  calc (∑ Γ ∈ (Λ₀ \ {Δ₀}).powerset.filter (fun Γ => 2 ≤ Γ.card),
        |pinnedAct hM hm_pos Λ₀ lam {Δ₀} (smearedProd M Λ₀ fs) Γ *
          bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ Γ)|)
      ≤ ∑ Γ ∈ (Λ₀ \ {Δ₀}).powerset.filter (fun Γ => 2 ≤ Γ.card),
          lam ^ 2 * obsBlockConst 1 0 p Mf * wTree (insert Δ₀ Γ) := Finset.sum_le_sum hterm
    _ = lam ^ 2 * obsBlockConst 1 0 p Mf *
          ∑ Γ ∈ (Λ₀ \ {Δ₀}).powerset.filter (fun Γ => 2 ≤ Γ.card), wTree (insert Δ₀ Γ) :=
        (Finset.mul_sum ..).symm
    _ ≤ lam ^ 2 * obsBlockConst 1 0 p Mf * rootedTreeSum Λ₀ 1 2 ε Λ₀.card Δ₀ :=
        mul_le_mul_of_nonneg_left hsum_img (mul_nonneg (sq_nonneg lam) (obsBlockConst_nonneg _ _ _ _))
    _ ≤ lam ^ 2 * obsBlockConst 1 0 p Mf * (2 * Real.exp 1) :=
        mul_le_mul_of_nonneg_left (rootedTreeSum_le Λ₀ (by norm_num) hε0 hsmall Λ₀.card Δ₀ hΔ₀)
          (mul_nonneg (sq_nonneg lam) (obsBlockConst_nonneg _ _ _ _))
    _ = lam ^ 2 * (obsBlockConst 1 0 p Mf * (2 * Real.exp 1)) := by ring

end

end SymmetryPhysics.QFT2D.Phi42D
