/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBBFLin

/-!
# Rooted Tree-Graph Upper Bound for BBF Cluster Activities

Proves the inductive pending-edge tree bound `abs_bbfAct_partial_le` and the headline
rooted spanning-tree upper bound `abs_bbfAct_le_treeSum` on `bbfAct`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 4. Inductive Tree-Graph Upper Bound (`abs_bbfAct_le_treeSum`) -/

theorem chainCov_abs_le_free {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
    (x y : ↥(unionUnitSquares M Λ₀)) :
    |chainCov M m Λ₀ blocks t x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1) := by
  have hδ : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have hc_nn : 0 ≤ chainCoupling blocks t (sqOf M x.1) (sqOf M y.1) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (bernWeight_nonneg t b) (by split_ifs <;> norm_num)
  have hc_le : chainCoupling blocks t (sqOf M x.1) (sqOf M y.1) ≤ 1 := by
    calc chainCoupling blocks t (sqOf M x.1) (sqOf M y.1)
        ≤ ∑ b : Fin k → Bool, bernWeight t b * 1 := Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (bernWeight_nonneg t b)
      _ = 1 := by simp [sum_bernWeight_eq_one]
  have hg_nn : 0 ≤ latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 :=
    latticeDirichletGreen_nonneg hδ hm _ _ _
  have hg_le : latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 ≤
      freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1) :=
    latticeDirichletGreen_le_free hδ hm _ _ _
  simp only [chainCov, bkarCovMat, Matrix.of_apply]
  rw [abs_of_nonneg (mul_nonneg hc_nn hg_nn)]
  calc chainCoupling blocks t (sqOf M x.1) (sqOf M y.1) *
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1
      ≤ 1 * freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1) :=
        mul_le_mul hc_le hg_le hg_nn zero_le_one
    _ = freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1) := one_mul _

/-- Strong induction on `n = Γ_rem.card` bounding `|bbfAct ... (partialTreeFunc blocks par) Γ_rem|`
by the pending-edge-weighted sum over rooted trees extending `(blocks, par)`. -/
theorem abs_bbfAct_partial_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    (hw : ∀ B ∈ V, IsSmoothPoly (w B) ∧ DependsOnlyOn M Λ₀ B (w B))
    (M_tree : (↥V → ↥V) → ℝ)
    (hM_tree : ∀ p ∈ rootedTrees V hB₀,
      ∀ (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef),
        (blockNeuCov hM m Λ₀ - C).PosSemidef →
        (∀ x : ↥(unionUnitSquares M Λ₀),
          C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1) →
        (∀ x y : ↥(unionUnitSquares M Λ₀),
          |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) →
        |treeExpect (m := m) (B₀ := B₀) Λ₀ w V p C hC| ≤ M_tree p) :
    ∀ (n : ℕ) (Γ_rem : Finset (Finset (ℤ × ℤ))), Γ_rem.card = n →
      ∀ {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (par : Fin k → Fin (k + 1)) (t : Fin k → ℝ),
        Function.Injective blocks → blocks 0 = B₀ → ValidPar par →
        PairwiseDisjointBlocks blocks → DisjointBlockFamily Γ_rem →
        (∀ B ∈ Γ_rem, Disjoint (blocksUnion blocks) B) →
        (∀ B ∈ Γ_rem, ∀ j : Fin (k + 1), blocks j ≠ B) →
        Finset.image blocks Finset.univ ∪ Γ_rem = V →
        |bbfAct hM hm Λ₀ w blocks t (partialTreeFunc M m Λ₀ w blocks par) Γ_rem| ≤
          ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V blocks par),
            pendingProd V blocks t p Γ_rem * M_tree p
  | 0, Γ_rem, hcard, k, blocks, par, t, hinj, h0, hpar, _, _, _, _, hV => by
    have hΓ : Γ_rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hΓ
    have hVimg : Finset.image blocks Finset.univ = V := by simpa using hV
    rw [bbfAct_empty,
      partialTreeFunc_integral_eq_treeExpect hB₀ hinj h0 hVimg par (fun B hB => (hw B hB).1),
      filter_extendsPartial_full hB₀ hinj h0 hVimg hpar,
      Finset.sum_singleton, pendingProd_empty, one_mul]
    have hpsd := chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t
    exact hM_tree _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      treeOfOrder_isRootedTree hB₀ hinj h0 hVimg hpar⟩) _ hpsd.1 hpsd.2
      (chainCov_diag M m Λ₀ blocks t) (chainCov_abs_le_free hM hm Λ₀ blocks t)
  | n + 1, Γ_rem, hcard, k, blocks, par, t, hinj, h0, hpar, hdisj_b, hdisj_Γ, hdisj_out, hdisj_img, hV => by
    have hΓ_ne : Γ_rem ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hcard; omega
    have hΓ_sub : Γ_rem ⊆ V := fun B hB => hV ▸ Finset.mem_union_right _ hB
    have himg : ∀ j : Fin (k + 1), blocks j ∈ V := fun j =>
      hV ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hhw_Γ : ∀ B ∈ Γ_rem, IsSmoothPoly (w B) := fun B hB => (hw B (hΓ_sub hB)).1
    have hhw_b : ∀ j : Fin (k + 1), IsSmoothPoly (w (blocks j)) ∧ DependsOnlyOn M Λ₀ (blocks j) (w (blocks j)) :=
      fun j => hw (blocks j) (himg j)
    have hptf_sp : IsSmoothPoly (partialTreeFunc M m Λ₀ w blocks par) :=
      isSmoothPoly_partialTreeFunc par (fun j => (hhw_b j).1)
    -- Step 1: pull finite `(x, y)` sums inside `bbfAct` via linearity + `partialTreeFunc_step`
    have hstep_eq : bbfAct hM hm Λ₀ w blocks t (partialTreeFunc M m Λ₀ w blocks par) Γ_rem =
        ∑ B' ∈ Γ_rem, ∑ i : Fin (k + 1), chainTailProd t i *
          ∫ u in (0 : ℝ)..(1 : ℝ),
            bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
              (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) (Γ_rem.erase B') := by
      rw [bbfAct_nonempty hM hm Λ₀ w blocks t _ hΓ_ne]
      refine Finset.sum_congr rfl fun B' hB' => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hhw_er : ∀ B ∈ Γ_rem.erase B', IsSmoothPoly (w B) := fun B hB => hhw_Γ B (Finset.mem_of_mem_erase hB)
      have hlin : (∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
          if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
            latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
              bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                (fun φ => coordDeriv x (partialTreeFunc M m Λ₀ w blocks par) φ * coordDeriv y (w B') φ)
                (Γ_rem.erase B')
          else 0) =
        bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
          (fun φ => ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
            if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                (coordDeriv x (partialTreeFunc M m Λ₀ w blocks par) φ * coordDeriv y (w B') φ)
            else 0) (Γ_rem.erase B') := by
        rw [bbfAct_finsetSum hM hm Λ₀ w hhw_er _ _ Finset.univ _ (fun x _ =>
          IsSmoothPoly.finsetSum Finset.univ fun y _ => by
            by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
            · simp only [hxy, and_self, ↓reduceIte]
              exact ((hptf_sp.deriv x).mul ((hhw_Γ B' hB').deriv y)).const_mul _
            · simp only [hxy, ↓reduceIte]; exact isSmoothPoly_const 0)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [bbfAct_finsetSum hM hm Λ₀ w hhw_er _ _ Finset.univ _ (fun y _ => by
          by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
          · simp only [hxy, and_self, ↓reduceIte]
            exact ((hptf_sp.deriv x).mul ((hhw_Γ B' hB').deriv y)).const_mul _
          · simp only [hxy, ↓reduceIte]; exact isSmoothPoly_const 0)]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
        · simp only [hxy, and_self, ↓reduceIte]
          exact (bbfAct_const_mul hM hm Λ₀ w _ _ rfl hhw_er _ _ _ _
            ((hptf_sp.deriv x).mul ((hhw_Γ B' hB').deriv y))).symm
        · simp only [hxy, ↓reduceIte]
          have h0 := bbfAct_const_mul hM hm Λ₀ w _ _ rfl hhw_er (snocBlock blocks B') (snocReal t u)
            0 (fun _ => 0) (isSmoothPoly_const 0)
          simpa using h0.symm
      rw [hlin]
      congr 1
      funext φ
      exact partialTreeFunc_step hdisj_b par i B' hhw_b φ
    -- Step 2: triangle inequality + IH inside `∫ u in 0..1` + `chainTailProd_mul_pendingProd_snoc`
    have hsnoc_c : Continuous (fun u : ℝ => snocReal t u) := continuous_pi fun j => by
      by_cases hj : j = Fin.last k
      · subst hj; simp only [snocReal_last]; exact continuous_id
      · have hjlt : j.1 < k := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
        have hjeq : j = (⟨j.1, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hjeq]; simp only [snocReal_castSucc]; exact continuous_const
    have hpart_V : ∀ B ∈ V, B ∈ Γ_rem ↔ ∀ i : Fin (k + 1), blocks i ≠ B := fun B hBV => by
      constructor
      · intro hB j; exact hdisj_img B hB j
      · intro hne
        rw [← hV, Finset.mem_union] at hBV
        rcases hBV with him | hmem
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him; exact absurd hj (hne j)
        · exact hmem
    have hB₀_vis : ∃ i : Fin (k + 1), blocks i = B₀ := ⟨0, h0⟩
    have hbound_Bi : ∀ B' ∈ Γ_rem, ∀ i : Fin (k + 1),
        |chainTailProd t i * ∫ u in (0 : ℝ)..(1 : ℝ),
          bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
            (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) (Γ_rem.erase B')| ≤
        ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
          pendingProd V blocks t p Γ_rem * M_tree p *
            ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹ := fun B' hB' i => by
      have hcard' : (Γ_rem.erase B').card = n := by rw [Finset.card_erase_of_mem hB', hcard]; simp
      have hinj' : Function.Injective (snocBlock blocks B') := by
        intro a b hab
        by_cases ha : a = Fin.last (k + 1) <;> by_cases hb : b = Fin.last (k + 1)
        · rw [ha, hb]
        · subst ha
          have hblt : b.1 < k + 1 := lt_of_le_of_ne (Fin.is_le b) (fun h => hb (Fin.ext h))
          have hbeq : b = (⟨b.1, hblt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [snocBlock_last, hbeq, snocBlock_castSucc] at hab
          exact absurd hab.symm (hdisj_img B' hB' _)
        · subst hb
          have halt : a.1 < k + 1 := lt_of_le_of_ne (Fin.is_le a) (fun h => ha (Fin.ext h))
          have haeq : a = (⟨a.1, halt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [snocBlock_last, haeq, snocBlock_castSucc] at hab
          exact absurd hab (hdisj_img B' hB' _)
        · have halt : a.1 < k + 1 := lt_of_le_of_ne (Fin.is_le a) (fun h => ha (Fin.ext h))
          have hblt : b.1 < k + 1 := lt_of_le_of_ne (Fin.is_le b) (fun h => hb (Fin.ext h))
          have haeq : a = (⟨a.1, halt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          have hbeq : b = (⟨b.1, hblt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [haeq, hbeq, snocBlock_castSucc, snocBlock_castSucc] at hab
          rw [haeq, hbeq, hinj hab]
      have h0' : snocBlock blocks B' 0 = B₀ := by
        have hz : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := Fin.ext rfl
        rw [hz, snocBlock_castSucc, h0]
      have hdisj_b' : PairwiseDisjointBlocks (snocBlock blocks B') :=
        snocBlock_pairwiseDisjoint hdisj_b fun j =>
          Finset.disjoint_left.mpr fun Δ hΔ =>
            Finset.disjoint_left.mp (hdisj_out B' hB') (mem_blocksUnion.mpr ⟨j, hΔ⟩)
      have hdisj_Γ' : DisjointBlockFamily (Γ_rem.erase B') :=
        fun a ha b hb hab => hdisj_Γ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
      have hdisj_out' : ∀ B ∈ Γ_rem.erase B', Disjoint (blocksUnion (snocBlock blocks B')) B := by
        intro B hB
        rw [Finset.disjoint_left]
        intro Δ hΔ
        rw [mem_blocksUnion] at hΔ
        obtain ⟨j, hj⟩ := hΔ
        by_cases hjl : j = Fin.last (k + 1)
        · subst hjl; rw [snocBlock_last] at hj
          exact Finset.disjoint_left.mp
            (hdisj_Γ B' hB' B (Finset.mem_of_mem_erase hB) (Finset.mem_erase.mp hB).1.symm) hj
        · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
          have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [hjeq, snocBlock_castSucc] at hj
          exact Finset.disjoint_left.mp (hdisj_out B (Finset.mem_of_mem_erase hB))
            (mem_blocksUnion.mpr ⟨⟨j.1, hjlt⟩, hj⟩)
      have hdisj_img' : ∀ B ∈ Γ_rem.erase B', ∀ j : Fin (k + 2), snocBlock blocks B' j ≠ B := by
        intro B hB j
        by_cases hjl : j = Fin.last (k + 1)
        · subst hjl; rw [snocBlock_last]; exact (Finset.mem_erase.mp hB).1.symm
        · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
          have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [hjeq, snocBlock_castSucc]; exact hdisj_img B (Finset.mem_of_mem_erase hB) _
      have hV' : Finset.image (snocBlock blocks B') Finset.univ ∪ Γ_rem.erase B' = V := by
        rw [← hV]; ext B
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro (⟨j, rfl⟩ | ⟨_, hB⟩)
          · by_cases hjl : j = Fin.last (k + 1)
            · subst hjl; rw [snocBlock_last]; exact Or.inr hB'
            · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hjl (Fin.ext h))
              have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
              rw [hjeq, snocBlock_castSucc]; exact Or.inl ⟨⟨j.1, hjlt⟩, rfl⟩
          · exact Or.inr hB
        · rintro (⟨j, rfl⟩ | hB)
          · exact Or.inl ⟨j.castSucc, snocBlock_castSucc blocks B' j⟩
          · by_cases hBB' : B = B'
            · rw [hBB']; exact Or.inl ⟨Fin.last (k + 1), snocBlock_last blocks B'⟩
            · exact Or.inr ⟨hBB', hB⟩
      have hptf'_sp : IsSmoothPoly (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) :=
        isSmoothPoly_partialTreeFunc (snocPar par i) fun j =>
          (hw _ (hV' ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).1
      have hcont_f : Continuous (fun u : ℝ => bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
          (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) (Γ_rem.erase B')) :=
        (continuous_bbfAct hM hm Λ₀ w n (Γ_rem.erase B') hcard'
          (fun B hB => hhw_Γ B (Finset.mem_of_mem_erase hB))
          (snocBlock blocks B') _ hptf'_sp).comp hsnoc_c
      have hcont_rhs : Continuous (fun u : ℝ =>
          ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
            pendingProd V (snocBlock blocks B') (snocReal t u) p (Γ_rem.erase B') * M_tree p) :=
        continuous_finsetSum _ fun p _ =>
          (continuous_finsetProd _ fun B _ => by
            split_ifs
            · exact (continuous_chainTailProd _).comp hsnoc_c
            · exact continuous_const).mul continuous_const
      calc |chainTailProd t i * ∫ u in (0 : ℝ)..(1 : ℝ),
            bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
              (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) (Γ_rem.erase B')|
          = chainTailProd t i * |∫ u in (0 : ℝ)..(1 : ℝ),
              bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) (Γ_rem.erase B')| := by
            rw [abs_mul, abs_of_nonneg (chainTailProd_nonneg t i)]
        _ ≤ chainTailProd t i * ∫ u in (0 : ℝ)..(1 : ℝ),
              |bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) (Γ_rem.erase B')| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by norm_num))
              (chainTailProd_nonneg t i)
        _ ≤ chainTailProd t i * ∫ u in (0 : ℝ)..(1 : ℝ),
              ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
                pendingProd V (snocBlock blocks B') (snocReal t u) p (Γ_rem.erase B') * M_tree p := by
            refine mul_le_mul_of_nonneg_left ?_ (chainTailProd_nonneg t i)
            refine intervalIntegral.integral_mono_on (by norm_num)
              (hcont_f.abs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) fun u _ => ?_
            exact abs_bbfAct_partial_le hM hm Λ₀ w hB₀ hw M_tree hM_tree n (Γ_rem.erase B') hcard'
              (snocBlock blocks B') (snocPar par i) (snocReal t u)
              hinj' h0' (validPar_snoc hpar i) hdisj_b' hdisj_Γ' hdisj_out' hdisj_img' hV'
        _ = ∫ u in (0 : ℝ)..(1 : ℝ),
              ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
                (pendingProd V blocks t p Γ_rem * M_tree p) *
                  u ^ ((treeFrontier V blocks p Γ_rem).card - 1) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_ext := (Finset.mem_filter.mp hp).2
            have hpB' : (p ⟨B', hΓ_sub hB'⟩).1 = blocks i := by
              have hls : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
              have hsn : snocBlock blocks B' (Fin.last k).succ = B' := by
                rw [hls, snocBlock_last]
              have hlast := hp_ext (Fin.last k) (by rw [hsn]; exact hΓ_sub hB')
              rw [snocPar_last, snocBlock_castSucc] at hlast
              exact (congrArg (fun x : ↥V => (p x).1) (Subtype.ext hsn.symm)).trans hlast
            rw [← mul_assoc, chainTailProd_mul_pendingProd_snoc V hinj t hdisj_img hB' (hΓ_sub hB')
              hpB' hu.1 hu.2]
            ring
        _ = ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
              pendingProd V blocks t p Γ_rem * M_tree p *
                ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹ := by
            rw [intervalIntegral.integral_finsetSum
              (f := fun p u => (pendingProd V blocks t p Γ_rem * M_tree p) *
                u ^ ((treeFrontier V blocks p Γ_rem).card - 1))
              fun p _ => (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [intervalIntegral.integral_const_mul, integral_pow]
            have htree : IsRootedTree V hB₀ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hne_f := treeFrontier_nonempty hB₀ htree hΓ_sub
              (Finset.nonempty_iff_ne_empty.mpr hΓ_ne) hpart_V hB₀_vis
            have hpos : 1 ≤ (treeFrontier V blocks p Γ_rem).card :=
              Finset.one_le_card.mpr hne_f
            have hsub1 : ((treeFrontier V blocks p Γ_rem).card - 1) + 1 =
                (treeFrontier V blocks p Γ_rem).card := Nat.sub_add_cancel hpos
            have hcast : (((treeFrontier V blocks p Γ_rem).card - 1 : ℕ) : ℝ) + 1 =
                ((treeFrontier V blocks p Γ_rem).card : ℝ) := by exact_mod_cast hsub1
            rw [hsub1, one_pow, zero_pow (by omega : (treeFrontier V blocks p Γ_rem).card ≠ 0),
              sub_zero, one_div, hcast]
    -- Step 3: swap sums over `(B', i)` and `p`, and sum `1 / c` over the `c` frontier vertices!
    have hext_iff : ∀ p ∈ rootedTrees V hB₀, ∀ B', ∀ (hB' : B' ∈ Γ_rem), ∀ i : Fin (k + 1),
        ExtendsPartial V (snocBlock blocks B') (snocPar par i) p ↔
          (ExtendsPartial V blocks par p ∧ (p ⟨B', hΓ_sub hB'⟩).1 = blocks i) := fun p _ B' hB' i => by
      constructor
      · intro h
        refine ⟨fun r hr => ?_, ?_⟩
        · have hsn : snocBlock blocks B' r.castSucc.succ = blocks r.succ := by
            have hs : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
            rw [hs, snocBlock_castSucc]
          have h1 := h r.castSucc (by rw [hsn]; exact hr)
          rw [snocPar_castSucc, snocBlock_castSucc] at h1
          exact (congrArg (fun x : ↥V => (p x).1) (Subtype.ext hsn.symm)).trans h1
        · have hsn : snocBlock blocks B' (Fin.last k).succ = B' := by
            have hls : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
            rw [hls, snocBlock_last]
          have h1 := h (Fin.last k) (by rw [hsn]; exact hΓ_sub hB')
          rw [snocPar_last, snocBlock_castSucc] at h1
          exact (congrArg (fun x : ↥V => (p x).1) (Subtype.ext hsn.symm)).trans h1
      · rintro ⟨h1, h2⟩ r hr
        by_cases hrl : r = Fin.last k
        · subst hrl
          have hsn : snocBlock blocks B' (Fin.last k).succ = B' := by
            have hls : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
            rw [hls, snocBlock_last]
          rw [snocPar_last, snocBlock_castSucc]
          exact (congrArg (fun x : ↥V => (p x).1) (Subtype.ext hsn)).trans h2
        · have hrlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => hrl (Fin.ext h))
          have hreq : r = (⟨r.1, hrlt⟩ : Fin k).castSucc := Fin.ext rfl
          have hsn : snocBlock blocks B' r.succ = blocks (⟨r.1, hrlt⟩ : Fin k).succ := by
            have hs : r.succ = (⟨r.1, hrlt⟩ : Fin k).succ.castSucc := Fin.ext (by simp)
            rw [hs, snocBlock_castSucc]
          have hr' : blocks (⟨r.1, hrlt⟩ : Fin k).succ ∈ V := hsn ▸ hr
          have hpar_eq : snocBlock blocks B' (snocPar par i r) = blocks (par ⟨r.1, hrlt⟩) := by
            rw [congrArg (snocPar par i) hreq, snocPar_castSucc, snocBlock_castSucc]
          rw [hpar_eq]
          exact (congrArg (fun x : ↥V => (p x).1) (Subtype.ext hsn)).trans (h1 ⟨r.1, hrlt⟩ hr')
    calc |bbfAct hM hm Λ₀ w blocks t (partialTreeFunc M m Λ₀ w blocks par) Γ_rem|
        ≤ ∑ B' ∈ Γ_rem, ∑ i : Fin (k + 1),
            |chainTailProd t i * ∫ u in (0 : ℝ)..(1 : ℝ),
              bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                (partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i)) (Γ_rem.erase B')| := by
          rw [hstep_eq]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun B' _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ B' ∈ Γ_rem, ∑ i : Fin (k + 1),
            ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
              pendingProd V blocks t p Γ_rem * M_tree p *
                ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹ :=
          Finset.sum_le_sum fun B' hB' => Finset.sum_le_sum fun i _ => hbound_Bi B' hB' i
      _ = ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V blocks par),
            pendingProd V blocks t p Γ_rem * M_tree p := by
          have hrewrite : ∀ B' ∈ Γ_rem, ∀ i : Fin (k + 1),
              (∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
                pendingProd V blocks t p Γ_rem * M_tree p *
                  ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹) =
              ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V blocks par),
                if ∃ hBV : B' ∈ V, (p ⟨B', hBV⟩).1 = blocks i then
                  pendingProd V blocks t p Γ_rem * M_tree p *
                    ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹
                else 0 := fun B' hB' i => by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext p; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hp, hext⟩
              exact ⟨⟨hp, ((hext_iff p hp B' hB' i).mp hext).1⟩,
                ⟨hΓ_sub hB', ((hext_iff p hp B' hB' i).mp hext).2⟩⟩
            · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
              exact ⟨hp, (hext_iff p hp B' hB' i).mpr ⟨h1, h2⟩⟩
          calc (∑ B' ∈ Γ_rem, ∑ i : Fin (k + 1),
                ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V (snocBlock blocks B') (snocPar par i)),
                  pendingProd V blocks t p Γ_rem * M_tree p *
                    ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹)
              = ∑ B' ∈ Γ_rem, ∑ i : Fin (k + 1),
                  ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V blocks par),
                    if ∃ hBV : B' ∈ V, (p ⟨B', hBV⟩).1 = blocks i then
                      pendingProd V blocks t p Γ_rem * M_tree p *
                        ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹
                    else 0 :=
                Finset.sum_congr rfl fun B' hB' => Finset.sum_congr rfl fun i _ => hrewrite B' hB' i
            _ = ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V blocks par),
                  ∑ B' ∈ Γ_rem, ∑ i : Fin (k + 1),
                    if ∃ hBV : B' ∈ V, (p ⟨B', hBV⟩).1 = blocks i then
                      pendingProd V blocks t p Γ_rem * M_tree p *
                        ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹
                    else 0 := by
                trans (∑ B' ∈ Γ_rem, ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V blocks par),
                  ∑ i : Fin (k + 1), if ∃ hBV : B' ∈ V, (p ⟨B', hBV⟩).1 = blocks i then
                    pendingProd V blocks t p Γ_rem * M_tree p *
                      ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹ else 0)
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                · exact Finset.sum_comm
            _ = ∑ p ∈ (rootedTrees V hB₀).filter (ExtendsPartial V blocks par),
                  pendingProd V blocks t p Γ_rem * M_tree p := by
                refine Finset.sum_congr rfl fun p hp => ?_
                have htree : IsRootedTree V hB₀ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                have hne_f := treeFrontier_nonempty hB₀ htree hΓ_sub
                  (Finset.nonempty_iff_ne_empty.mpr hΓ_ne) hpart_V hB₀_vis
                have hinner : ∀ B' ∈ Γ_rem,
                    (∑ i : Fin (k + 1), if ∃ hBV : B' ∈ V, (p ⟨B', hBV⟩).1 = blocks i then
                      pendingProd V blocks t p Γ_rem * M_tree p *
                        ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹ else 0) =
                    if B' ∈ treeFrontier V blocks p Γ_rem then
                      pendingProd V blocks t p Γ_rem * M_tree p *
                        ((treeFrontier V blocks p Γ_rem).card : ℝ)⁻¹ else 0 := fun B' hB' => by
                  by_cases hf : B' ∈ treeFrontier V blocks p Γ_rem
                  · rw [if_pos hf]
                    obtain ⟨hBV, i₀, hi₀⟩ := (Finset.mem_filter.mp hf).2
                    rw [Finset.sum_eq_single i₀
                      (fun j _ hji => if_neg fun ⟨_, h⟩ => hji (hinj (h.symm.trans hi₀)))
                      (fun h => absurd (Finset.mem_univ i₀) h), if_pos ⟨hBV, hi₀⟩]
                  · rw [if_neg hf]
                    exact Finset.sum_eq_zero fun j _ =>
                      if_neg fun ⟨hBV, h⟩ => hf (Finset.mem_filter.mpr ⟨hB', hBV, j, h⟩)
                rw [Finset.sum_congr rfl (fun B' hB' => hinner B' hB'), ← Finset.sum_filter,
                  show Γ_rem.filter (fun B => B ∈ treeFrontier V blocks p Γ_rem) =
                    treeFrontier V blocks p Γ_rem from by
                    ext B; simp only [Finset.mem_filter, treeFrontier]; tauto,
                  Finset.sum_const, nsmul_eq_mul]
                have hc_ne : ((treeFrontier V blocks p Γ_rem).card : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne_f)
                field_simp [hc_ne]

/-- **Headline BBF Tree-Graph Upper Bound (`abs_bbfAct_le_treeSum`):**
for any disjoint block family `insert B₀ Γ'` (`B₀ ∉ Γ'`), if `|treeExpect Λ₀ w V p C hC| ≤ M_tree p`
uniformly over all rooted spanning trees `p ∈ rootedTrees (insert B₀ Γ') hB₀` and all PSD
covariances `0 ≤ C ≤ blockNeuCov`, then
`|bbfAct ... (fun _ => B₀) Fin.elim0 (w B₀) Γ'| ≤ ∑ p ∈ rootedTrees (insert B₀ Γ') hB₀, M_tree p`. -/
theorem abs_bbfAct_le_treeSum {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {B₀ : Finset (ℤ × ℤ)} {Γ' : Finset (Finset (ℤ × ℤ))} (hB₀_not : B₀ ∉ Γ')
    (hdisj : DisjointBlockFamily (insert B₀ Γ'))
    (hw : ∀ B ∈ insert B₀ Γ', IsSmoothPoly (w B) ∧ DependsOnlyOn M Λ₀ B (w B))
    (M_tree : (↥(insert B₀ Γ') → ↥(insert B₀ Γ')) → ℝ)
    (hM_tree : ∀ p ∈ rootedTrees (insert B₀ Γ') (Finset.mem_insert_self B₀ Γ'),
      ∀ (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef),
        (blockNeuCov hM m Λ₀ - C).PosSemidef →
        (∀ x : ↥(unionUnitSquares M Λ₀),
          C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1) →
        (∀ x y : ↥(unionUnitSquares M Λ₀),
          |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) →
        |treeExpect (m := m) (B₀ := B₀) Λ₀ w (insert B₀ Γ') p C hC| ≤ M_tree p) :
    |bbfAct hM hm Λ₀ w (fun _ : Fin 1 => B₀) (fun i : Fin 0 => Fin.elim0 i) (w B₀) Γ'| ≤
      ∑ p ∈ rootedTrees (insert B₀ Γ') (Finset.mem_insert_self B₀ Γ'), M_tree p := by
  have h0 := abs_bbfAct_partial_le hM hm Λ₀ w (Finset.mem_insert_self B₀ Γ') hw M_tree hM_tree
    Γ'.card Γ' rfl (fun _ : Fin 1 => B₀) (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i)
    (fun a b _ => Fin.ext (by omega)) rfl (fun r => Fin.elim0 r)
    (fun a b h => absurd (Fin.ext (by omega)) h)
    (fun a ha b hb hab => hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
    (fun B hB => by
      have hbu : blocksUnion (fun _ : Fin 1 => B₀) = B₀ := by
        ext Δ; simp [mem_blocksUnion]
      rw [hbu]
      exact hdisj B₀ (Finset.mem_insert_self B₀ Γ') B (Finset.mem_insert_of_mem hB)
        (fun h => hB₀_not (h ▸ hB)))
    (fun B hB _ => fun h => hB₀_not (h ▸ hB))
    (by ext B; simp)
  rw [partialTreeFunc_zero] at h0
  have hfilt : (rootedTrees (insert B₀ Γ') (Finset.mem_insert_self B₀ Γ')).filter
      (ExtendsPartial (insert B₀ Γ') (fun _ : Fin 1 => B₀) (fun i : Fin 0 => Fin.elim0 i)) =
      rootedTrees (insert B₀ Γ') (Finset.mem_insert_self B₀ Γ') := by
    refine Finset.filter_true_of_mem fun p _ => fun r => Fin.elim0 r
  rw [hfilt] at h0
  refine le_trans h0 (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
  rw [pendingProd_root, one_mul]

end

end SymmetryPhysics.QFT2D.Phi42D
