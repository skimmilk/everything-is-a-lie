/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsAct

/-!
# Normalized Bridging Cluster Activity Bound

Proves `abs_bridgeAct_le`, bounding the normalized bridging BBF cluster activity
`bridgeAct ... A B (smearedProd fs) (smearedProd gs) Γ` connecting two disjoint observable
blocks `A` and `B` by an `(M, Λ₀)`-uniform rooted-tree sum over
`toSingletons (insert Δ_A (insert Δ_B Γ))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- **Uniform Rooted-Tree Bound on Bridging Cluster Activities (`abs_bridgeAct_le`):**
for `1 ≤ M`, `32 ≤ m`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, disjoint `A, B ⊆ Λ₀`, `Δ_A ∈ A`,
`Δ_B ∈ B`, `Γ ⊆ Λ₀ \ (A ∪ B)`, and smeared products supported on `A` and `B` bounded by
`Mf ≥ 1` and `Mg ≥ 1`, bounds `|bridgeAct A B (smearedProd fs) (smearedProd gs) Γ|` by an
`(M, Λ₀)`-uniform rooted-tree sum over `toSingletons (insert Δ_A (insert Δ_B Γ))`. -/
theorem abs_bridgeAct_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm32 : 32 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A B Γ : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) (hB_sub : B ⊆ Λ₀) (hAB : Disjoint A B)
    {Δ_A Δ_B : ℤ × ℤ} (hΔ_A : Δ_A ∈ A) (hΔ_B : Δ_B ∈ B) (hΓ_sub : Γ ⊆ Λ₀ \ (A ∪ B))
    {p q : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ A → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf)
    (gs : Fin q → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hgs_supp : ∀ r x, sqOf M x.1 ∉ B → gs r x = 0)
    {Mg : ℝ} (hMg1 : 1 ≤ Mg) (hgs_bd : ∀ r x, |gs r x| ≤ Mg) :
    let hm : 0 < m := by linarith
    let V₂ := toSingletons (insert Δ_A (insert Δ_B Γ))
    |bridgeAct hM hm Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs) Γ| ≤
      obsBlockConst A.card (polyDiam A) p Mf * obsBlockConst B.card (polyDiam B) q Mg *
      ∑ tr ∈ rootedTrees V₂ (Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ_A _)),
        (bulkActConst / Real.sqrt m) ^ (Γ.card + 1) *
        ∏ e : ↥(V₂.erase {Δ_A}),
          Real.exp (-2 * (gridDist (singSq (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
  classical
  intro hm V₂
  have hm1 : 1 ≤ m := by linarith
  have hdisj_ABΓ : Disjoint (A ∪ B) Γ :=
    Finset.disjoint_left.mpr fun Δ hΔ hΓ => (Finset.mem_sdiff.mp (hΓ_sub hΓ)).2 hΔ
  have hdisj_AΓ : Disjoint A Γ := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj_ABΓ
  have hdisj_BΓ : Disjoint B Γ := Finset.disjoint_of_subset_left Finset.subset_union_right hdisj_ABΓ
  have hAB_ne : A ≠ B := fun h => Finset.disjoint_left.mp hAB hΔ_A (h ▸ hΔ_A)
  have hΔ_ne : Δ_A ≠ Δ_B := fun h => Finset.disjoint_left.mp hAB hΔ_A (h ▸ hΔ_B)
  have hΔ_A_not : Δ_A ∉ Γ := Finset.disjoint_left.mp hdisj_AΓ hΔ_A
  have hΔ_B_not : Δ_B ∉ Γ := Finset.disjoint_left.mp hdisj_BΓ hΔ_B
  have hA_notΓ : A ∉ toSingletons Γ := fun h => by
    obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp h
    exact Finset.disjoint_left.mp hdisj_AΓ (by rw [heq]; exact Finset.mem_singleton_self Δ) hΔ
  have hB_notΓ : B ∉ toSingletons Γ := fun h => by
    obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp h
    exact Finset.disjoint_left.mp hdisj_BΓ (by rw [heq]; exact Finset.mem_singleton_self Δ) hΔ
  have hA_not : A ∉ insert B (toSingletons Γ) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hAB_ne, hA_notΓ⟩
  let V₁ := insert A (insert B (toSingletons Γ))
  have hB₁ : A ∈ V₁ := Finset.mem_insert_self A _
  have hB_in : B ∈ V₁ := Finset.mem_insert_of_mem (Finset.mem_insert_self B _)
  have hB₂ : ({Δ_A} : Finset (ℤ × ℤ)) ∈ V₂ := Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ_A _)
  have hdisj₁ : DisjointBlockFamily V₁ := by
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hX1 <;>
    rcases Finset.mem_insert.mp hY with rfl | hY1
    · exact absurd rfl hXY
    · rcases Finset.mem_insert.mp hY1 with rfl | hY2
      · exact hAB
      · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hY2
        exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj_AΓ hΔ)
    · rcases Finset.mem_insert.mp hX1 with rfl | hX2
      · exact hAB.symm
      · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hX2
        exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj_AΓ hΔ)
    · rcases Finset.mem_insert.mp hX1 with rfl | hX2 <;>
      rcases Finset.mem_insert.mp hY1 with rfl | hY2
      · exact absurd rfl hXY
      · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hY2
        exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj_BΓ hΔ)
      · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hX2
        exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj_BΓ hΔ)
      · exact disjointBlockFamily_toSingletons Γ X hX2 Y hY2 hXY
  have hV₁_sub : ∀ X ∈ V₁, X ⊆ Λ₀ := fun X hX => by
    rcases Finset.mem_insert.mp hX with rfl | hX1
    · exact hA_sub
    · rcases Finset.mem_insert.mp hX1 with rfl | hX2
      · exact hB_sub
      · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hX2
        exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (hΓ_sub hΔ)).1
  have hV₁_ne : ∀ X ∈ V₁, X.Nonempty := fun X hX => by
    rcases Finset.mem_insert.mp hX with rfl | hX1
    · exact ⟨Δ_A, hΔ_A⟩
    · rcases Finset.mem_insert.mp hX1 with rfl | hX2
      · exact ⟨Δ_B, hΔ_B⟩
      · obtain ⟨Δ, _, rfl⟩ := mem_toSingletons.mp hX2; exact Finset.singleton_nonempty Δ
  let anchor : ↥V₁ → ℤ × ℤ := fun u =>
    if hA : u.1 = A then Δ_A
    else if hB : u.1 = B then Δ_B
    else singSq ⟨u.1, ((Finset.mem_insert.mp u.2).resolve_left hA |> Finset.mem_insert.mp).resolve_left hB⟩
  have hanchor : ∀ u : ↥V₁, anchor u ∈ u.1 := fun u => by
    dsimp only [anchor]; split_ifs with hA hB
    · rw [hA]; exact hΔ_A
    · rw [hB]; exact hΔ_B
    · let u' : ↥(toSingletons Γ) :=
        ⟨u.1, ((Finset.mem_insert.mp u.2).resolve_left hA |> Finset.mem_insert.mp).resolve_left hB⟩
      change singSq u' ∈ u'.1
      rw [singSq_eq_block u']; exact Finset.mem_singleton_self _
  let nObs : ↥V₁ → ℕ := fun u => if u.1 = A then p else if u.1 = B then q else 0
  let fsB : ∀ u : ↥V₁, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ := fun u =>
    if hA : u.1 = A then fun r => fs (Fin.cast (by simp [nObs, hA]) r)
    else if hB : u.1 = B then fun r => gs (Fin.cast (by dsimp only [nObs]; rw [if_neg hA, if_pos hB]) r)
    else fun r => Fin.elim0 (Fin.cast (by simp [nObs, hA, hB]) r)
  let MfB : ↥V₁ → ℝ := fun u => if u.1 = A then Mf else if u.1 = B then Mg else 1
  have hfsB_supp : ∀ u r x, sqOf M x.1 ∉ u.1 → fsB u r x = 0 := fun u r x hx => by
    dsimp only [fsB]
    by_cases hA : u.1 = A
    · rw [dif_pos hA]; exact hfs_supp _ x (hA ▸ hx)
    · rw [dif_neg hA]
      by_cases hB : u.1 = B
      · rw [dif_pos hB]; exact hgs_supp _ x (hB ▸ hx)
      · rw [dif_neg hB]; exact Fin.elim0 (Fin.cast (by simp [nObs, hA, hB]) r)
  have hMfB1 : ∀ u, 1 ≤ MfB u := fun u => by
    dsimp only [MfB]; split_ifs; exact hMf1; exact hMg1; exact le_rfl
  have hfsB_bd : ∀ u r x, |fsB u r x| ≤ MfB u := fun u r x => by
    dsimp only [fsB, MfB]
    by_cases hA : u.1 = A
    · simp only [hA, ↓reduceDIte, ↓reduceIte]; exact hfs_bd _ x
    · simp only [hA, ↓reduceDIte, ↓reduceIte]
      by_cases hB : u.1 = B
      · simp only [hB, ↓reduceDIte, ↓reduceIte]; exact hgs_bd _ x
      · simp only [hB, ↓reduceDIte, ↓reduceIte]; exact Fin.elim0 (Fin.cast (by simp [nObs, hA, hB]) r)
  have hw_eq : ∀ u : ↥V₁, obsWeight2 M m Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs) u.1 =
      obsBlockW M m Λ₀ lam u.1 (fsB u) := fun u => by
    funext φ; unfold obsWeight2 obsBlockW smearedProd
    dsimp only [fsB]
    by_cases hA : u.1 = A
    · rw [if_pos hA, dif_pos hA]
      refine congrArg₂ (· * ·) ?_ (by rw [hA])
      symm; exact Fintype.prod_equiv (finCongr (by simp [nObs, hA])) _ _ fun _ => rfl
    · rw [if_neg hA, dif_neg hA]
      by_cases hB : u.1 = B
      · rw [if_pos hB, dif_pos hB]
        refine congrArg₂ (· * ·) ?_ (by rw [hB])
        symm; exact Fintype.prod_equiv (finCongr (by dsimp only [nObs]; rw [if_neg hA, if_pos hB])) _ _ fun _ => rfl
      · rw [if_neg hB, dif_neg hB]
        have hn0 : nObs u = 0 := by simp [nObs, hA, hB]
        have hprod1 : (∏ r : Fin (nObs u), smearedField M Λ₀ (Fin.elim0 (Fin.cast hn0 r)) φ) = 1 :=
          Finset.prod_eq_one fun r _ => Fin.elim0 (Fin.cast hn0 r)
        rw [hprod1, one_mul]
  let rawBulk : ℝ := degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)
  have hraw_nn : 0 ≤ rawBulk := mul_nonneg
    (le_trans zero_le_one (one_le_degCrushConst one_le_bulkDegBase))
    (le_trans zero_le_one (le_max_left _ _))
  have hbbf := abs_bbfAct_le_treeSum hM hm Λ₀
    (obsWeight2 M m Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs))
    hA_not hdisj₁ (fun X _ => obsWeight2_smooth_dep hlam0 hfs_supp hgs_supp X)
    (fun tr => obsBlockRawConst A.card (polyDiam A) p Mf * obsBlockRawConst B.card (polyDiam B) q Mg *
      rawBulk ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ (Γ.card + 1) *
      ∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))
    (fun tr htr C hC hC_le hC_diag hC_entry => by
      have htr' : IsRootedTree V₁ hB₁ tr := (Finset.mem_filter.mp htr).2
      have htree := abs_treeExpect_obs_le hM hm32 hmδ Λ₀ hlam0 hlam1 hdisj₁ hV₁_sub hV₁_ne
        htr' anchor hanchor nObs fsB hfsB_supp MfB hMfB1 hfsB_bd
        (obsWeight2 M m Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs))
        hw_eq C hC hC_le hC_diag hC_entry
      refine htree.trans ?_
      have hcardE : Fintype.card ↥(V₁.erase A) = Γ.card + 1 := by
        rw [Fintype.card_coe, Finset.erase_insert hA_not, Finset.card_insert_of_notMem hB_notΓ,
          toSingletons, Finset.card_image_of_injective Γ Finset.singleton_injective]
      rw [Finset.prod_mul_distrib (s := Finset.univ (α := ↥(V₁.erase A))), Finset.prod_const,
        Finset.card_univ, hcardE, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨A, hB₁⟩ : ↥V₁))]
      have hB_er : (⟨B, hB_in⟩ : ↥V₁) ∈ Finset.univ.erase (⟨A, hB₁⟩ : ↥V₁) :=
        Finset.mem_erase.mpr ⟨fun h => hAB_ne.symm (congrArg Subtype.val h), Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hB_er]
      have hrest : (∏ u ∈ (Finset.univ.erase (⟨A, hB₁⟩ : ↥V₁)).erase ⟨B, hB_in⟩,
          if u.1.card = 1 ∧ nObs u = 0 then rawBulk
          else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (MfB u)) = rawBulk ^ Γ.card := by
        have heq_f : ∀ u ∈ (Finset.univ.erase (⟨A, hB₁⟩ : ↥V₁)).erase ⟨B, hB_in⟩,
            (if u.1.card = 1 ∧ nObs u = 0 then rawBulk
             else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (MfB u)) = rawBulk := fun u hu => by
          have hneB : u.1 ≠ B := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          have hneA : u.1 ≠ A := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Subtype.ext h)
          obtain ⟨Δ, _, hΔ⟩ := mem_toSingletons.mp
            (((Finset.mem_insert.mp u.2).resolve_left hneA |> Finset.mem_insert.mp).resolve_left hneB)
          rw [if_pos ⟨by rw [hΔ, Finset.card_singleton], by simp [nObs, hneA, hneB]⟩]
        rw [Finset.prod_congr rfl heq_f, Finset.prod_const, Finset.card_erase_of_mem hB_er,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe,
          Finset.card_insert_of_notMem hA_not, Finset.card_insert_of_notMem hB_notΓ,
          toSingletons, Finset.card_image_of_injective Γ Finset.singleton_injective,
          Nat.add_sub_cancel, Nat.add_sub_cancel]
      rw [hrest, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hraw_nn _)
      have hA_le : (if A.card = 1 ∧ nObs ⟨A, hB₁⟩ = 0 then rawBulk
          else obsBlockRawConst A.card (polyDiam A) (nObs ⟨A, hB₁⟩) (MfB ⟨A, hB₁⟩)) ≤
          obsBlockRawConst A.card (polyDiam A) p Mf := by
        simpa [nObs, MfB, rawBulk] using singleton_bulkRaw_le_obsBlockRaw A.card (polyDiam A) p Mf
      have hB_le : (if B.card = 1 ∧ nObs ⟨B, hB_in⟩ = 0 then rawBulk
          else obsBlockRawConst B.card (polyDiam B) (nObs ⟨B, hB_in⟩) (MfB ⟨B, hB_in⟩)) ≤
          obsBlockRawConst B.card (polyDiam B) q Mg := by
        simpa [nObs, MfB, hAB_ne.symm, rawBulk] using singleton_bulkRaw_le_obsBlockRaw B.card (polyDiam B) q Mg
      have hA_nn : 0 ≤ (if A.card = 1 ∧ nObs ⟨A, hB₁⟩ = 0 then rawBulk
          else obsBlockRawConst A.card (polyDiam A) (nObs ⟨A, hB₁⟩) (MfB ⟨A, hB₁⟩)) := by
        split_ifs; exact hraw_nn; exact obsBlockRawConst_nonneg _ _ _ _
      have hB_nn : 0 ≤ (if B.card = 1 ∧ nObs ⟨B, hB_in⟩ = 0 then rawBulk
          else obsBlockRawConst B.card (polyDiam B) (nObs ⟨B, hB_in⟩) (MfB ⟨B, hB_in⟩)) := by
        split_ifs; exact hraw_nn; exact obsBlockRawConst_nonneg _ _ _ _
      exact mul_le_mul hA_le hB_le hB_nn (obsBlockRawConst_nonneg _ _ _ _))
  have hU_sub : A ∪ B ∪ Γ ⊆ Λ₀ :=
    Finset.union_subset (Finset.union_subset hA_sub hB_sub) (hΓ_sub.trans Finset.sdiff_subset)
  have hprod_lb := sqZ0_prod_ge_exp hM hm1 hmδ Λ₀ hlam0 hlam1 hU_sub
  have hprod_pos : 0 < ∏ Δ ∈ A ∪ B ∪ Γ, sqZ0 hM hm Λ₀ lam Δ :=
    lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hprod_lb
  unfold bridgeAct
  rw [abs_div, abs_of_pos hprod_pos]
  have hdiv := div_le_div₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (obsBlockRawConst_nonneg _ _ _ _) (obsBlockRawConst_nonneg _ _ _ _))
        (pow_nonneg hraw_nn _))
      (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    hbbf (pow_pos (Real.exp_pos _) _) hprod_lb
  refine hdiv.trans ?_
  have hcard_u : (A ∪ B ∪ Γ).card = A.card + B.card + Γ.card := by
    rw [Finset.card_union_of_disjoint hdisj_ABΓ, Finset.card_union_of_disjoint hAB]
  have hexp_inv : (Real.exp (-3 * wickShiftL2Const) ^ (A ∪ B ∪ Γ).card)⁻¹ =
      Real.exp (3 * wickShiftL2Const) ^ A.card * Real.exp (3 * wickShiftL2Const) ^ B.card *
      Real.exp (3 * wickShiftL2Const) ^ Γ.card := by
    rw [hcard_u, pow_add, pow_add, mul_inv, mul_inv, ← inv_pow, ← inv_pow, ← inv_pow, ← Real.exp_neg,
      show -(-3 * wickShiftL2Const) = 3 * wickShiftL2Const by ring]
  rw [div_eq_mul_inv, hexp_inv, Finset.sum_mul]
  have hsum_le : (∑ tr ∈ rootedTrees V₁ hB₁,
      obsBlockRawConst A.card (polyDiam A) p Mf * obsBlockRawConst B.card (polyDiam B) q Mg *
        rawBulk ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ (Γ.card + 1) *
        (∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        (Real.exp (3 * wickShiftL2Const) ^ A.card * Real.exp (3 * wickShiftL2Const) ^ B.card *
          Real.exp (3 * wickShiftL2Const) ^ Γ.card)) ≤
      obsBlockConst A.card (polyDiam A) p Mf * obsBlockConst B.card (polyDiam B) q Mg *
      ((bulkActConst / Real.sqrt m) ^ (Γ.card + 1) *
      ∑ tr ∈ rootedTrees V₁ hB₁,
        ∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) := by
    rw [← mul_assoc (obsBlockConst _ _ _ _ * _), Finset.mul_sum]
    refine Finset.sum_le_sum fun tr _ => ?_
    have hre : obsBlockRawConst A.card (polyDiam A) p Mf * obsBlockRawConst B.card (polyDiam B) q Mg *
        rawBulk ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ (Γ.card + 1) *
        (∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        (Real.exp (3 * wickShiftL2Const) ^ A.card * Real.exp (3 * wickShiftL2Const) ^ B.card *
          Real.exp (3 * wickShiftL2Const) ^ Γ.card) =
        (obsBlockConst A.card (polyDiam A) p Mf * obsBlockConst B.card (polyDiam B) q Mg) *
        (bulkVertConst ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ (Γ.card + 1)) *
        ∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
      unfold obsBlockConst bulkVertConst; dsimp only [rawBulk]; rw [mul_pow]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (obsBlockConst_nonneg _ _ _ _) (obsBlockConst_nonneg _ _ _ _)))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hbv : bulkVertConst ^ Γ.card ≤ (bulkVertConst ^ 2) ^ (Γ.card + 1) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_bulkVertConst (by omega)
    calc bulkVertConst ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ (Γ.card + 1)
        ≤ (bulkVertConst ^ 2) ^ (Γ.card + 1) * (freeGreenSqL4Const / Real.sqrt m) ^ (Γ.card + 1) :=
          mul_le_mul_of_nonneg_right hbv (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _)
      _ = (bulkActConst / Real.sqrt m) ^ (Γ.card + 1) := by
          unfold bulkActConst; rw [← mul_pow]; congr 1; ring
  refine hsum_le.trans_eq ?_
  rw [← Finset.mul_sum (rootedTrees V₂ hB₂)]
  congr 2
  let eV : ↥V₁ ≃ ↥V₂ :=
    { toFun := fun u => ⟨{anchor u}, by
        dsimp only [anchor, V₂, toSingletons]
        split_ifs with hA hB
        · exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have hmem := ((Finset.mem_insert.mp u.2).resolve_left hA |> Finset.mem_insert.mp).resolve_left hB
          exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (singSq_mem ⟨u.1, hmem⟩)))⟩
      invFun := fun v =>
        if hA : v.1 = {Δ_A} then ⟨A, hB₁⟩
        else if hB : v.1 = {Δ_B} then ⟨B, hB_in⟩
        else ⟨v.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
          obtain ⟨Δ, hΔ, hv⟩ := mem_toSingletons.mp v.2
          have hneA : Δ ≠ Δ_A := fun heq => hA (hv.trans (by rw [heq]))
          have hneB : Δ ≠ Δ_B := fun heq => hB (hv.trans (by rw [heq]))
          have hΔ' := ((Finset.mem_insert.mp hΔ).resolve_left hneA |> Finset.mem_insert.mp).resolve_left hneB
          exact Finset.mem_image.mpr ⟨Δ, hΔ', hv.symm⟩))⟩
      left_inv := fun u => by
        dsimp only [anchor]
        by_cases hA : u.1 = A
        · simp only [hA, ↓reduceDIte]; exact Subtype.ext hA.symm
        · simp only [hA, ↓reduceDIte]
          by_cases hB : u.1 = B
          · have hBA : ({Δ_B} : Finset (ℤ × ℤ)) ≠ {Δ_A} := fun h => hΔ_ne (Finset.singleton_injective h).symm
            simp only [hB, hBA, ↓reduceDIte]
            exact Subtype.ext hB.symm
          · simp only [hB, ↓reduceDIte]
            have hmem := ((Finset.mem_insert.mp u.2).resolve_left hA |> Finset.mem_insert.mp).resolve_left hB
            have hneA : ({singSq ⟨u.1, hmem⟩} : Finset (ℤ × ℤ)) ≠ {Δ_A} := fun h1 =>
              hΔ_A_not ((Finset.singleton_injective h1) ▸ singSq_mem ⟨u.1, hmem⟩)
            have hneB : ({singSq ⟨u.1, hmem⟩} : Finset (ℤ × ℤ)) ≠ {Δ_B} := fun h2 =>
              hΔ_B_not ((Finset.singleton_injective h2) ▸ singSq_mem ⟨u.1, hmem⟩)
            simp only [hneA, hneB, ↓reduceDIte]
            exact Subtype.ext (singSq_eq_block ⟨u.1, hmem⟩).symm
      right_inv := fun v => by
        dsimp only
        by_cases hA : v.1 = {Δ_A}
        · rw [dif_pos hA]; exact Subtype.ext (by simp [anchor, hA])
        · rw [dif_neg hA]
          by_cases hB : v.1 = {Δ_B}
          · rw [dif_pos hB]; exact Subtype.ext (by simp [anchor, hAB_ne.symm, hB])
          · rw [dif_neg hB]
            obtain ⟨Δ, hΔ, hv⟩ := mem_toSingletons.mp v.2
            have hneA : Δ ≠ Δ_A := fun h' => hA (hv.trans (by rw [h']))
            have hneB : Δ ≠ Δ_B := fun h' => hB (hv.trans (by rw [h']))
            have hΔ' := ((Finset.mem_insert.mp hΔ).resolve_left hneA |> Finset.mem_insert.mp).resolve_left hneB
            have hvA : v.1 ≠ A := fun heq => hA_notΓ (heq ▸ Finset.mem_image.mpr ⟨Δ, hΔ', hv.symm⟩)
            have hvB : v.1 ≠ B := fun heq => hB_notΓ (heq ▸ Finset.mem_image.mpr ⟨Δ, hΔ', hv.symm⟩)
            exact Subtype.ext (by
              dsimp only [anchor]; rw [dif_neg hvA, dif_neg hvB]
              exact (singSq_eq_block ⟨v.1, _⟩).symm) }
  have he_root : eV ⟨A, hB₁⟩ = ⟨{Δ_A}, hB₂⟩ := Subtype.ext (by simp [eV, anchor])
  have ha_eq : ∀ u : ↥V₁, singSq (eV u) = anchor u := fun u =>
    Finset.singleton_injective (singSq_eq_block (eV u)).symm
  exact sum_rootedTrees_equiv hB₁ hB₂ eV he_root anchor singSq ha_eq
    (fun Δ₁ Δ₂ => Real.exp (-2 * (gridDist Δ₁ Δ₂ : ℝ)))

end

end SymmetryPhysics.QFT2D.Phi42D
