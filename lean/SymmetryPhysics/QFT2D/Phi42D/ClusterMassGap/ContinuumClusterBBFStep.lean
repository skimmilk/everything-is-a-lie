/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterChainStep

/-!
# Single-Step BBF Decoupling Identity

Defines the block-family partition function `blockZ`, pairwise disjoint block families
`DisjointBlockFamily`, and proves `bbf_one_step`: one step of the rooted Brydges–Battle–Federbush
(BBF) decoupling recursion via `gaussianMeasureOfCov_interp_ftc` and `ContinuumClusterChainStep`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Partition function of a block family `R` with block weights `w` under `subCov (R.biUnion id)`. -/
def blockZ {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    (R : Finset (Finset (ℤ × ℤ))) : ℝ :=
  ∫ φ, (∏ B ∈ R, w B φ) ∂gaussianMeasureOfCov (subCov M m Λ₀ (R.biUnion id))
    (subCov_psd_and_le_blockNeu hM hm Λ₀ (R.biUnion id)).1

theorem blockZ_empty {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    blockZ hM hm Λ₀ w ∅ = 1 := by
  simp [blockZ]

/-- Pairwise disjointness predicate on a finite family of square-blocks. -/
def DisjointBlockFamily (R : Finset (Finset (ℤ × ℤ))) : Prop :=
  ∀ B₁ ∈ R, ∀ B₂ ∈ R, B₁ ≠ B₂ → Disjoint B₁ B₂

theorem snocBlock_pairwiseDisjoint {k : ℕ} {blocks : Fin k → Finset (ℤ × ℤ)}
    {U : Finset (ℤ × ℤ)} (hdisj : PairwiseDisjointBlocks blocks)
    (hU : ∀ i : Fin k, Disjoint (blocks i) U) :
    PairwiseDisjointBlocks (snocBlock blocks U) := by
  intro i j hne
  by_cases hi : i = Fin.last k
  · subst hi
    have hj : j.1 < k := lt_of_le_of_ne (Fin.is_le j) (fun h => hne.symm (Fin.ext h))
    have hjeq : j = (⟨j.1, hj⟩ : Fin k).castSucc := Fin.ext rfl
    rw [snocBlock_last, hjeq, snocBlock_castSucc]
    exact (hU ⟨j.1, hj⟩).symm
  · by_cases hj : j = Fin.last k
    · subst hj
      have hi' : i.1 < k := lt_of_le_of_ne (Fin.is_le i) (fun h => hi (Fin.ext h))
      have hieq : i = (⟨i.1, hi'⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hieq, snocBlock_castSucc, snocBlock_last]
      exact hU ⟨i.1, hi'⟩
    · have hi' : i.1 < k := lt_of_le_of_ne (Fin.is_le i) (fun h => hi (Fin.ext h))
      have hj' : j.1 < k := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
      have hieq : i = (⟨i.1, hi'⟩ : Fin k).castSucc := Fin.ext rfl
      have hjeq : j = (⟨j.1, hj'⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hieq, hjeq, snocBlock_castSucc, snocBlock_castSucc]
      exact hdisj ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))

private lemma coordDeriv_prod_support {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    {R : Finset (Finset (ℤ × ℤ))} (hR : DisjointBlockFamily R)
    {w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    (hw : ∀ B ∈ R, IsSmoothPoly (w B) ∧ DependsOnlyOn M Λ₀ B (w B))
    {B' : Finset (ℤ × ℤ)} (hB' : B' ∈ R) {y : ↥(unionUnitSquares M Λ₀)} (hy : sqOf M y.1 ∈ B')
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv y (fun ψ => ∏ B ∈ R, w B ψ) φ =
      coordDeriv y (w B') φ * ∏ B ∈ R.erase B', w B φ := by
  have hsplit : (fun ψ => ∏ B ∈ R, w B ψ) = fun ψ => w B' ψ * ∏ B ∈ R.erase B', w B ψ :=
    funext fun ψ => (Finset.mul_prod_erase R (fun B => w B ψ) hB').symm
  have hrest_sp : IsSmoothPoly (fun ψ => ∏ B ∈ R.erase B', w B ψ) :=
    IsSmoothPoly.finsetProd (R.erase B') fun B hB => (hw B (Finset.mem_of_mem_erase hB)).1
  have hrest_dep : DependsOnlyOn M Λ₀ ((R.erase B').biUnion id) (fun ψ => ∏ B ∈ R.erase B', w B ψ) :=
    DependsOnlyOn.finsetProd (R.erase B') fun B hB =>
      dependsOnlyOn_mono (Finset.subset_biUnion_of_mem id hB) (hw B (Finset.mem_of_mem_erase hB)).2
  have hy_not : sqOf M y.1 ∉ (R.erase B').biUnion id := by
    simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq]; rintro ⟨B, ⟨hne, hBR⟩, hyB⟩
    exact Finset.disjoint_left.mp (hR B hBR B' hB' hne) hyB hy
  rw [hsplit, coordDeriv_mul ((hw B' hB').1.contDiff 1 |>.differentiable (by decide) φ)
      (hrest_sp.contDiff 1 |>.differentiable (by decide) φ) y,
    coordDeriv_eq_zero_of_not_mem_support (hrest_sp.contDiff 1 |>.differentiable (by decide)) hrest_dep hy_not φ,
    mul_zero, add_zero]

/-- **1-Step BBF Decoupling Identity (`bbf_one_step`):**
decouples the visited blocks `blocks` from the unvisited block family `R` via one application of
`gaussianMeasureOfCov_interp_ftc`. -/
theorem bbf_one_step {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (hdisj_b : PairwiseDisjointBlocks blocks)
    (t : Fin k → ℝ)
    {Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} (hΦ_sp : IsSmoothPoly Φ)
    (hΦ_dep : DependsOnlyOn M Λ₀ (blocksUnion blocks) Φ)
    {w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    {R : Finset (Finset (ℤ × ℤ))} (hR_disj : DisjointBlockFamily R)
    (hR_out : ∀ B ∈ R, Disjoint (blocksUnion blocks) B)
    (hw : ∀ B ∈ R, IsSmoothPoly (w B) ∧ DependsOnlyOn M Λ₀ B (w B)) :
    let U := R.biUnion id
    ∫ φ, Φ φ * (∏ B ∈ R, w B φ)
        ∂gaussianMeasureOfCov (chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 1))
          (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1 =
      (∫ φ, Φ φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
          (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1) *
        blockZ hM hm Λ₀ w R +
      ∑ B' ∈ R, ∑ i : Fin (k + 1), chainTailProd t i *
        ∫ u in (0 : ℝ)..(1 : ℝ),
          ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
            if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                  ∂gaussianMeasureOfCov
                    (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                      (snocReal (snocReal t u) 1))
                    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
            else 0 := by
  intro U
  let Ω := unionUnitSquares M Λ₀
  have hdisj_U : ∀ i : Fin (k + 1), Disjoint (blocks i) U := fun i =>
    Finset.disjoint_left.mpr fun Δ hΔi hΔU => by
      rcases Finset.mem_biUnion.mp hΔU with ⟨B, hBR, hΔB⟩
      exact Finset.disjoint_left.mp (hR_out B hBR) (mem_blocksUnion.mpr ⟨i, hΔi⟩) hΔB
  have hdisj_snoc : PairwiseDisjointBlocks (snocBlock blocks U) :=
    snocBlock_pairwiseDisjoint hdisj_b hdisj_U
  let C₀ := chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 0)
  let C₁ := chainCov M m Λ₀ (snocBlock blocks U) (snocReal t 1)
  have hC₀ : C₀.PosSemidef := (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
  have hC₁ : C₁.PosSemidef := (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
  let Ψ : (↥Ω → ℝ) → ℝ := fun φ => ∏ B ∈ R, w B φ
  have hΨ_sp : IsSmoothPoly Ψ := IsSmoothPoly.finsetProd R fun B hB => (hw B hB).1
  have hΨ_dep : DependsOnlyOn M Λ₀ U Ψ :=
    DependsOnlyOn.finsetProd R fun B hB => dependsOnlyOn_mono (Finset.subset_biUnion_of_mem id hB) (hw B hB).2
  let F : (↥Ω → ℝ) → ℝ := fun φ => Φ φ * Ψ φ
  have hF_sp : IsSmoothPoly F := hΦ_sp.mul hΨ_sp
  have hftc := gaussianMeasureOfCov_interp_ftc hC₀ hC₁ (hF_sp.contDiff 2) hF_sp.hasPolyBound
    (fun x => (hF_sp.deriv x).hasPolyBound) (fun x y => ((hF_sp.deriv y).deriv x).hasPolyBound)
  have hz0_props := chainCov_snoc_zero_props M m Λ₀ blocks U hdisj_snoc t
  have hΨ_compl : ∀ φ ψ : ↥Ω → ℝ, (∀ x, sqOf M x.1 ∉ blocksUnion blocks → φ x = ψ x) → Ψ φ = Ψ ψ :=
    fun φ ψ hEq => hΨ_dep φ ψ fun x hx => hEq x fun hbu => by
      rcases Finset.mem_biUnion.mp hx with ⟨B, hBR, hxB⟩
      exact Finset.disjoint_left.mp (hR_out B hBR) hbu hxB
  have hdec : ∫ φ, F φ ∂gaussianMeasureOfCov C₀ hC₀ =
      (∫ φ, Φ φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1) * blockZ hM hm Λ₀ w R :=
    gaussianMeasureOfCov_decoupled_mul hC₀ (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1
      (subCov_psd_and_le_blockNeu hM hm Λ₀ U).1 hz0_props.1 hz0_props.2.1 hz0_props.2.2
      (hΦ_sp.contDiff 0).continuous (hΨ_sp.contDiff 0).continuous hΦ_dep hΨ_compl
  have hmixed : ∀ (x y : ↥Ω) (i : Fin (k + 1)) (B' : Finset (ℤ × ℤ)),
      B' ∈ R → sqOf M x.1 ∈ blocks i → sqOf M y.1 ∈ B' →
      coordDeriv x (coordDeriv y F) =
        fun φ => (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ) :=
    fun x y i B' hB' hx hy => by
      have hx_notU : sqOf M x.1 ∉ U := Finset.disjoint_left.mp (hdisj_U i) hx
      have hy_notb : sqOf M y.1 ∉ blocksUnion blocks :=
        Finset.disjoint_right.mp (hR_out B' hB') hy
      have hdy : coordDeriv y F = fun φ => Φ φ * coordDeriv y Ψ φ := funext fun φ => by
        dsimp only [F]
        rw [coordDeriv_mul ((hΦ_sp.contDiff 1).differentiable (by decide) φ)
            ((hΨ_sp.contDiff 1).differentiable (by decide) φ) y,
          coordDeriv_eq_zero_of_not_mem_support ((hΦ_sp.contDiff 1).differentiable (by decide)) hΦ_dep hy_notb φ,
          zero_mul, zero_add]
      rw [hdy]; funext φ
      rw [coordDeriv_mul ((hΦ_sp.contDiff 1).differentiable (by decide) φ)
          (((hΨ_sp.deriv y).contDiff 1).differentiable (by decide) φ) x,
        coordDeriv_eq_zero_of_not_mem_support (((hΨ_sp.deriv y).contDiff 1).differentiable (by decide))
          (hΨ_dep.deriv ((hΨ_sp.contDiff 1).differentiable (by decide)) y) hx_notU φ,
        mul_zero, add_zero, coordDeriv_prod_support hR_disj hw hB' hy φ, mul_assoc]
  have hmixed_symm : ∀ (x y : ↥Ω) (i : Fin (k + 1)) (B' : Finset (ℤ × ℤ)),
      B' ∈ R → sqOf M x.1 ∈ blocks i → sqOf M y.1 ∈ B' →
      coordDeriv y (coordDeriv x F) = coordDeriv x (coordDeriv y F) :=
    fun x y i B' hB' hx hy => by
      have hx_notU : sqOf M x.1 ∉ U := Finset.disjoint_left.mp (hdisj_U i) hx
      have hy_notb : sqOf M y.1 ∉ blocksUnion blocks :=
        Finset.disjoint_right.mp (hR_out B' hB') hy
      have hdx : coordDeriv x F = fun φ => coordDeriv x Φ φ * Ψ φ := funext fun φ => by
        dsimp only [F]
        rw [coordDeriv_mul ((hΦ_sp.contDiff 1).differentiable (by decide) φ)
            ((hΨ_sp.contDiff 1).differentiable (by decide) φ) x,
          coordDeriv_eq_zero_of_not_mem_support ((hΨ_sp.contDiff 1).differentiable (by decide)) hΨ_dep hx_notU φ,
          mul_zero, add_zero]
      rw [hdx, hmixed x y i B' hB' hx hy]; funext φ
      rw [coordDeriv_mul (((hΦ_sp.deriv x).contDiff 1).differentiable (by decide) φ)
          ((hΨ_sp.contDiff 1).differentiable (by decide) φ) y,
        coordDeriv_eq_zero_of_not_mem_support (((hΦ_sp.deriv x).contDiff 1).differentiable (by decide))
          (hΦ_dep.deriv ((hΦ_sp.contDiff 1).differentiable (by decide)) x) hy_notb φ,
        zero_mul, zero_add, coordDeriv_prod_support hR_disj hw hB' hy φ, mul_assoc]
  have hint_eq : ∀ u : ℝ,
      (1 / 2 : ℝ) * ∑ x : ↥Ω, ∑ y : ↥Ω, (C₁ x y - C₀ x y) *
          ∫ φ, coordDeriv x (coordDeriv y F) φ
            ∂gaussianMeasureOfCov (interpCov C₀ C₁ u) (interpCov_posSemidef hC₀ hC₁ u) =
        ∑ B' ∈ R, ∑ i : Fin (k + 1), chainTailProd t i *
          ∑ x : ↥Ω, ∑ y : ↥Ω,
            if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
                ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                  ∂gaussianMeasureOfCov
                    (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                      (snocReal (snocReal t u) 1))
                    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
            else 0 := fun u => by
    let μu := gaussianMeasureOfCov (interpCov C₀ C₁ u) (interpCov_posSemidef hC₀ hC₁ u)
    change (1 / 2 : ℝ) * ∑ x : ↥Ω, ∑ y : ↥Ω, (C₁ x y - C₀ x y) * ∫ φ, coordDeriv x (coordDeriv y F) φ ∂μu = _
    have hsub_u : ∀ x y : ↥Ω, (C₁ x y - C₀ x y) * ∫ φ, coordDeriv x (coordDeriv y F) φ ∂μu =
        (∑ i : Fin (k + 1), if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ U then
          chainTailProd t i * (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * ∫ φ, coordDeriv x (coordDeriv y F) φ ∂μu) else 0) +
        (∑ i : Fin (k + 1), if sqOf M y.1 ∈ blocks i ∧ sqOf M x.1 ∈ U then
          chainTailProd t i * (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * ∫ φ, coordDeriv x (coordDeriv y F) φ ∂μu) else 0) :=
      fun x y => by
        rw [chainCov_snoc_sub_entry M m Λ₀ blocks U hdisj_snoc t x y]
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [hsub_u, Finset.sum_add_distrib]
    have hswap : ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin (k + 1),
          (if sqOf M y.1 ∈ blocks i ∧ sqOf M x.1 ∈ U then
            chainTailProd t i * (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * ∫ φ, coordDeriv x (coordDeriv y F) φ ∂μu) else 0) =
        ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin (k + 1),
          (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ U then
            chainTailProd t i * (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * ∫ φ, coordDeriv x (coordDeriv y F) φ ∂μu) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rcases Finset.mem_biUnion.mp h.2 with ⟨B', hB', hyB'⟩
        rw [latticeDirichletGreen_symm, hmixed_symm x y i B' hB' h.1 hyB']
      · rfl
    rw [hswap, show ∀ a : ℝ, (1 / 2 : ℝ) * (a + a) = a from fun a => by ring]
    have hsplit_U : ∀ (x y : ↥Ω) (i : Fin (k + 1)),
        (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ U then
          chainTailProd t i * (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 * ∫ φ, coordDeriv x (coordDeriv y F) φ ∂μu) else 0) =
        ∑ B' ∈ R, if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
          chainTailProd t i * (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
            ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
              ∂gaussianMeasureOfCov
                (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                  (snocReal (snocReal t u) 1))
                (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1) else 0 := fun x y i => by
      by_cases hxi : sqOf M x.1 ∈ blocks i
      · by_cases hyU : sqOf M y.1 ∈ U
        · rcases Finset.mem_biUnion.mp hyU with ⟨B', hB', hyB'⟩
          rw [if_pos ⟨hxi, hyU⟩, Finset.sum_eq_single B'
            (fun B'' hB'' hne => if_neg fun h => Finset.disjoint_left.mp (hR_disj B'' hB'' B' hB' hne) h.2 hyB')
            (fun h => (h hB').elim), if_pos ⟨hxi, hyB'⟩]
          congr 2; rw [hmixed x y i B' hB' hxi hyB']
          have hdisj2 : PairwiseDisjointBlocks (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id)) :=
            snocBlock_pairwiseDisjoint
              (snocBlock_pairwiseDisjoint hdisj_b fun j =>
                Disjoint.mono_left (Finset.subset_biUnion_of_mem blocks (Finset.mem_univ j)) (hR_out B' hB'))
              (fun j => Finset.disjoint_left.mpr fun Δ hΔj hΔU => by
                rcases Finset.mem_biUnion.mp hΔU with ⟨B'', hB'', hΔB''⟩
                by_cases hj : j = Fin.last (k + 1)
                · subst hj; rw [snocBlock_last] at hΔj
                  exact Finset.disjoint_left.mp
                    (hR_disj B' hB' B'' (Finset.mem_of_mem_erase hB'') (Finset.ne_of_mem_erase hB'').symm) hΔj hΔB''
                · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
                  have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
                  rw [hjeq, snocBlock_castSucc] at hΔj
                  exact Finset.disjoint_left.mp (hR_out B'' (Finset.mem_of_mem_erase hB''))
                    (mem_blocksUnion.mpr ⟨⟨j.1, hjlt⟩, hΔj⟩) hΔB'')
          have hUeq : B' ∪ (R.erase B').biUnion id = U := by
            ext Δ; simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, id_eq]
            constructor
            · rintro (h | ⟨B, ⟨_, hBR⟩, hΔB⟩); exact ⟨B', hB', h⟩; exact ⟨B, hBR, hΔB⟩
            · rintro ⟨B, hBR, hΔB⟩
              by_cases hEq : B = B'
              · exact Or.inl (hEq ▸ hΔB)
              · exact Or.inr ⟨B, ⟨hEq, hBR⟩, hΔB⟩
          have hCeq : interpCov C₀ C₁ u =
              chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                (snocReal (snocReal t u) 1) := by
            rw [← chainCov_snoc_eq_interpCov M m Λ₀ blocks U hdisj_snoc t u,
              chainCov_snoc_one_eq M m Λ₀ blocks B' ((R.erase B').biUnion id) hdisj2 t u, hUeq]
          dsimp only [μu]
          rw [gaussianMeasureOfCov_congr (interpCov_posSemidef hC₀ hC₁ u)
            (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1 hCeq]
        · rw [if_neg (fun h => hyU h.2)]
          exact (Finset.sum_eq_zero fun B' hB' => if_neg fun h =>
            hyU (Finset.mem_biUnion.mpr ⟨B', hB', h.2⟩)).symm
      · rw [if_neg (fun h => hxi h.1)]
        exact (Finset.sum_eq_zero fun B' _ => if_neg fun h => hxi h.1).symm
    simp_rw [hsplit_U]
    calc ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin (k + 1), ∑ B' ∈ R,
            (if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
              chainTailProd t i * (latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
                ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
                  ∂gaussianMeasureOfCov
                    (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                      (snocReal (snocReal t u) 1))
                    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1) else 0)
        = ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ B' ∈ R, ∑ i : Fin (k + 1), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ↥Ω, ∑ B' ∈ R, ∑ y : ↥Ω, ∑ i : Fin (k + 1), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ B' ∈ R, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin (k + 1), _ := Finset.sum_comm
      _ = ∑ B' ∈ R, ∑ x : ↥Ω, ∑ i : Fin (k + 1), ∑ y : ↥Ω, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ B' ∈ R, ∑ i : Fin (k + 1), ∑ x : ↥Ω, ∑ y : ↥Ω, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun B' _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  let term : Finset (ℤ × ℤ) → Fin (k + 1) → ℝ → ℝ := fun B' i u =>
    ∑ x : ↥Ω, ∑ y : ↥Ω,
      if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
        latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
          ∫ φ, (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)
            ∂gaussianMeasureOfCov
              (chainCov M m Λ₀ (snocBlock (snocBlock blocks B') ((R.erase B').biUnion id))
                (snocReal (snocReal t u) 1))
              (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
      else 0
  have hcont_term : ∀ B' ∈ R, ∀ i : Fin (k + 1), Continuous (term B' i) := fun B' hB' i => by
    refine continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ => ?_
    by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
    · simp only [hxy, and_self, ↓reduceIte]
      have hG_sp : IsSmoothPoly (fun φ => (coordDeriv x Φ φ * coordDeriv y (w B') φ) * (∏ B ∈ R.erase B', w B φ)) :=
        ((hΦ_sp.deriv x).mul ((hw B' hB').1.deriv y)).mul
          (IsSmoothPoly.finsetProd (R.erase B') fun B hB => (hw B (Finset.mem_of_mem_erase hB)).1)
      have hsnoc_c : Continuous (fun u : ℝ => snocReal (snocReal t u) 1) :=
        continuous_pi fun j => by
          by_cases hj : j = Fin.last (k + 1)
          · subst hj; simp only [snocReal_last]; exact continuous_const
          · have hjlt : j.1 < k + 1 := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
            have hjeq : j = (⟨j.1, hjlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            rw [hjeq]; simp only [snocReal_castSucc]
            by_cases hj2 : (⟨j.1, hjlt⟩ : Fin (k + 1)) = Fin.last k
            · rw [hj2]; simp only [snocReal_last]; exact continuous_id
            · have hjlt2 : j.1 < k := lt_of_le_of_ne (by omega) (fun h => hj2 (Fin.ext h))
              have hjeq2 : (⟨j.1, hjlt⟩ : Fin (k + 1)) = (⟨j.1, hjlt2⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hjeq2]; simp only [snocReal_castSucc]; exact continuous_const
      exact continuous_const.mul ((continuous_chainCov_expect hM hm Λ₀ _
        (hG_sp.contDiff 0).continuous hG_sp.hasPolyBound).comp hsnoc_c)
    · simp only [hxy, ↓reduceIte]; exact continuous_const
  have hpull : ∫ u in (0 : ℝ)..(1 : ℝ), (∑ B' ∈ R, ∑ i : Fin (k + 1), chainTailProd t i * term B' i u) =
      ∑ B' ∈ R, ∑ i : Fin (k + 1), chainTailProd t i * ∫ u in (0 : ℝ)..(1 : ℝ), term B' i u := by
    rw [intervalIntegral.integral_finsetSum (f := fun B' u => ∑ i : Fin (k + 1), chainTailProd t i * term B' i u)
      fun B' hB' => (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul (hcont_term B' hB' i)).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun B' hB' => ?_
    rw [intervalIntegral.integral_finsetSum (f := fun i u => chainTailProd t i * term B' i u)
      fun i _ => (continuous_const.mul (hcont_term B' hB' i)).intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  have hres := eq_add_of_sub_eq' hftc
  rw [hdec] at hres
  calc ∫ φ, F φ ∂gaussianMeasureOfCov C₁ hC₁
      = (∫ φ, Φ φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
          (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1) * blockZ hM hm Λ₀ w R +
        ∫ u in (0 : ℝ)..(1 : ℝ), (1 / 2 : ℝ) * ∑ x : ↥Ω, ∑ y : ↥Ω, (C₁ x y - C₀ x y) *
          ∫ φ, coordDeriv x (coordDeriv y F) φ
            ∂gaussianMeasureOfCov (interpCov C₀ C₁ u) (interpCov_posSemidef hC₀ hC₁ u) := by
          linarith
    _ = _ := by
          congr 1; simp_rw [hint_eq]; exact hpull

end

end SymmetryPhysics.QFT2D.Phi42D
