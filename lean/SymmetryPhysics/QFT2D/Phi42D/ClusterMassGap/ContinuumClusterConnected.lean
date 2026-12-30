/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterPolymerBridge

/-!
# Exact Three-Term BBF Decomposition of Connected Correlations

Expresses finite-volume Half-Dirichlet expectations `hdExpect` in terms of normalized pinned
cluster activities `pinnedAct`, bridging cluster activities `bridgeAct`, and polymer partition
ratios `bulkRatio`, and proves the exact three-term connected-correlation identity
`connected_corr_bbf_decomp`:

`⟨F G⟩ - ⟨F⟩ ⟨G⟩` equals the sum of:
1. disjoint-cluster ratio differences `K_F Γ_A * K_G Γ_B * (R(U_A ∪ U_B) - R(U_A) R(U_B))`,
2. overlapping-cluster subtractions `- K_F Γ_A * K_G Γ_B * R(U_A) R(U_B)`, and
3. bridging clusters `K_{FG} Γ_AB * R(A ∪ B ∪ Γ_AB)` connecting `A` and `B`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Full-volume finite-box Half-Dirichlet expectation `⟨F⟩_{Λ₀}` on `unionUnitSquares M Λ₀`. -/
def hdExpect {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) : ℝ :=
  (∫ φ, F φ * blockBulkW M m Λ₀ lam Λ₀ φ
    ∂gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1) /
    bulkZ hM hm Λ₀ lam Λ₀

/-- Block weight with a single localized observable `F` inserted on block `A`. -/
def obsWeight1 (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (A : Finset (ℤ × ℤ)) (F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    (X : Finset (ℤ × ℤ)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  if X = A then F φ * blockBulkW M m Λ₀ lam A φ else blockBulkW M m Λ₀ lam X φ

/-- Block weight with two localized observables `F` on `A` and `G` on `B` (`A ≠ B`). -/
def obsWeight2 (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (A B : Finset (ℤ × ℤ)) (F G : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    (X : Finset (ℤ × ℤ)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  if X = A then F φ * blockBulkW M m Λ₀ lam A φ
  else if X = B then G φ * blockBulkW M m Λ₀ lam B φ
  else blockBulkW M m Λ₀ lam X φ

/-- Normalized pinned BBF cluster activity rooted at block `A` with observable `F`. -/
def pinnedAct {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (A : Finset (ℤ × ℤ)) (F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) (Γ : Finset (ℤ × ℤ)) : ℝ :=
  bbfAct hM hm Λ₀ (obsWeight1 M m Λ₀ lam A F) (fun _ : Fin 1 => A) (fun i : Fin 0 => Fin.elim0 i)
    (obsWeight1 M m Λ₀ lam A F A) (toSingletons Γ) /
    ∏ Δ ∈ A ∪ Γ, sqZ0 hM hm Λ₀ lam Δ

/-- Normalized bridging BBF cluster activity rooted at `A` and forced to contain `B`. -/
def bridgeAct {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (A B : Finset (ℤ × ℤ)) (F G : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) (Γ : Finset (ℤ × ℤ)) : ℝ :=
  bbfAct hM hm Λ₀ (obsWeight2 M m Λ₀ lam A B F G) (fun _ : Fin 1 => A) (fun i : Fin 0 => Fin.elim0 i)
    (obsWeight2 M m Λ₀ lam A B F G A) (insert B (toSingletons Γ)) /
    ∏ Δ ∈ A ∪ B ∪ Γ, sqZ0 hM hm Λ₀ lam Δ

/-- Polymer partition function ratio `normBulkZ (Λ₀ \ U) / normBulkZ Λ₀`. -/
def bulkRatio {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (U : Finset (ℤ × ℤ)) : ℝ :=
  normBulkZ hM hm Λ₀ lam (Λ₀ \ U) / normBulkZ hM hm Λ₀ lam Λ₀

private theorem bulkZ_ratio_eq_bulkRatio {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {U : Finset (ℤ × ℤ)} (hU : U ⊆ Λ₀) (c : ℝ) :
    (c * bulkZ hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (Λ₀ \ U)) /
        bulkZ hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam Λ₀ =
      (c / ∏ Δ ∈ U, sqZ0 hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam Δ) *
        bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam U := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hprod_ne : ∀ S ⊆ Λ₀, (∏ Δ ∈ S, sqZ0 hM hm Λ₀ lam Δ) ≠ 0 := fun S hS =>
    Finset.prod_ne_zero_iff.mpr fun Δ hΔ => (sqZ0_pos hM hm1 hmδ Λ₀ hlam (hS hΔ)).ne'
  have hsplit : (∏ Δ ∈ Λ₀, sqZ0 hM hm Λ₀ lam Δ) =
      (∏ Δ ∈ U, sqZ0 hM hm Λ₀ lam Δ) * (∏ Δ ∈ Λ₀ \ U, sqZ0 hM hm Λ₀ lam Δ) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU]
  unfold bulkRatio normBulkZ
  have hpU := hprod_ne U hU
  have hpS := hprod_ne (Λ₀ \ U) Finset.sdiff_subset
  rw [hsplit]
  by_cases hZ : bulkZ hM hm Λ₀ lam Λ₀ = 0
  · simp [hZ]
  · field_simp [hpU, hpS, hZ]

private theorem notMem_toSingletons_of_disjoint {A S : Finset (ℤ × ℤ)}
    (hdisj : Disjoint A S) : A ∉ toSingletons S := by
  intro h
  obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp h
  have hmem : Δ ∈ A := by rw [heq]; exact Finset.mem_singleton_self Δ
  exact Finset.disjoint_left.mp hdisj hmem hΔ

private theorem disjointBlockFamily_insert_singletons {A S : Finset (ℤ × ℤ)}
    (hdisj : Disjoint A S) : DisjointBlockFamily (insert A (toSingletons S)) := by
  intro X hX Y hY hXY
  rcases Finset.mem_insert.mp hX with rfl | hX' <;>
  rcases Finset.mem_insert.mp hY with rfl | hY'
  · exact absurd rfl hXY
  · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hY'
    exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hΔ)
  · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hX'
    exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj hΔ)
  · exact disjointBlockFamily_toSingletons S X hX' Y hY' hXY

private theorem blockBulkW_prod_toSingletons (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (S : Finset (ℤ × ℤ)) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    (∏ B ∈ toSingletons S, blockBulkW M m Λ₀ lam B φ) = blockBulkW M m Λ₀ lam S φ := by
  unfold toSingletons blockBulkW
  rw [Finset.prod_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  exact Finset.prod_congr rfl fun Δ _ => by simp

private theorem blockBulkW_union (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    {A B : Finset (ℤ × ℤ)} (hdisj : Disjoint A B) (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    blockBulkW M m Λ₀ lam A φ * blockBulkW M m Λ₀ lam B φ =
      blockBulkW M m Λ₀ lam (A ∪ B) φ := by
  unfold blockBulkW; rw [Finset.prod_union hdisj]

private theorem reidx_toSingletons_powerset {S : Finset (ℤ × ℤ)}
    (f : Finset (Finset (ℤ × ℤ)) → ℝ) :
    (∑ Γ' ∈ (toSingletons S).powerset, f Γ') =
      ∑ γ' ∈ S.powerset, f (toSingletons γ') := by
  symm
  refine Finset.sum_bij (fun γ' _ => toSingletons γ') ?_ ?_ ?_ (fun _ _ => rfl)
  · intro γ' hγ'
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hγ'))
  · intro a _ b _ heq
    have := congrArg (fun Γ => Γ.biUnion id) heq
    simpa [biUnion_toSingletons] using this
  · intro Γ' hΓ'
    have hsub := Finset.mem_powerset.mp hΓ'
    refine ⟨Γ'.biUnion id, Finset.mem_powerset.mpr fun Δ hΔ => ?_, ?_⟩
    · obtain ⟨B, hB, hΔB⟩ := Finset.mem_biUnion.mp hΔ
      obtain ⟨Δ', hΔ', rfl⟩ := mem_toSingletons.mp (hsub hB)
      simpa [Finset.mem_singleton.mp hΔB] using hΔ'
    · ext B; simp only [toSingletons, Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨Δ, ⟨B', hB', hΔB'⟩, rfl⟩
        obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (hsub hB')
        simpa [Finset.mem_singleton.mp hΔB'] using hB'
      · intro hB
        obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (hsub hB)
        exact ⟨Δ', ⟨{Δ'}, hB, Finset.mem_singleton_self _⟩, rfl⟩

private theorem sdiff_toSingletons (S γ : Finset (ℤ × ℤ)) :
    toSingletons S \ toSingletons γ = toSingletons (S \ γ) := by
  ext B; simp only [Finset.mem_sdiff, toSingletons, Finset.mem_image]
  constructor
  · rintro ⟨⟨Δ, hΔ, rfl⟩, hnot⟩
    exact ⟨Δ, ⟨hΔ, fun h => hnot ⟨Δ, h, rfl⟩⟩, rfl⟩
  · rintro ⟨Δ, ⟨hΔ, hnot⟩, rfl⟩
    exact ⟨⟨Δ, hΔ, rfl⟩, fun ⟨Δ', hΔ', heq⟩ => hnot (Finset.singleton_injective heq ▸ hΔ')⟩

/-- Single-observable BBF cluster expansion: `⟨F⟩ = ∑_{Γ_A ⊆ Λ₀ \ A} K_F(Γ_A) * R(A ∪ Γ_A)`. -/
theorem hdExpect_eq_sum_pinned {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m) (hmδ : m * (M : ℝ)⁻¹ ≤ 1)
    (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) (hA_ne : A.Nonempty)
    {F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} (hF_sp : IsSmoothPoly F)
    (hF_dep : DependsOnlyOn M Λ₀ A F) :
    hdExpect hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam F =
      ∑ Γ_A ∈ (Λ₀ \ A).powerset,
        pinnedAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam A F Γ_A *
          bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (A ∪ Γ_A) := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  let w₁ := obsWeight1 M m Λ₀ lam A F
  have hnotA : A ∉ toSingletons (Λ₀ \ A) :=
    notMem_toSingletons_of_disjoint Finset.disjoint_sdiff
  have hw₁_prop : ∀ X ∈ insert A (toSingletons (Λ₀ \ A)),
      IsSmoothPoly (w₁ X) ∧ DependsOnlyOn M Λ₀ X (w₁ X) := fun X _ => by
    unfold w₁ obsWeight1
    by_cases hXA : X = A
    · subst hXA; simp only [↓reduceIte]
      exact ⟨hF_sp.mul (isSmoothPoly_blockBulkW M m Λ₀ hlam X),
        fun φ ψ h => by dsimp only; rw [hF_dep φ ψ h, dependsOnlyOn_blockBulkW M m Λ₀ lam X φ ψ h]⟩
    · simp only [hXA, ↓reduceIte]
      exact ⟨isSmoothPoly_blockBulkW M m Λ₀ hlam X, dependsOnlyOn_blockBulkW M m Λ₀ lam X⟩
  have hbi : (insert A (toSingletons (Λ₀ \ A))).biUnion id = Λ₀ := by
    rw [Finset.biUnion_insert, id_eq, biUnion_toSingletons, Finset.union_sdiff_of_subset hA_sub]
  have hnum : ∫ φ, F φ * blockBulkW M m Λ₀ lam Λ₀ φ
        ∂gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1 =
      blockZ hM hm Λ₀ w₁ (insert A (toSingletons (Λ₀ \ A))) := by
    unfold blockZ
    have hcov : subCov M m Λ₀ Λ₀ = subCov M m Λ₀ ((insert A (toSingletons (Λ₀ \ A))).biUnion id) := by
      rw [hbi]
    rw [gaussianMeasureOfCov_congr _ _ hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    dsimp only
    rw [Finset.prod_insert hnotA]
    have hprod_rest : (∏ X ∈ toSingletons (Λ₀ \ A), w₁ X φ) = blockBulkW M m Λ₀ lam (Λ₀ \ A) φ := by
      rw [← blockBulkW_prod_toSingletons M m Λ₀ lam (Λ₀ \ A) φ]
      refine Finset.prod_congr rfl fun X hX => ?_
      have hXA : X ≠ A := fun h => hnotA (h ▸ hX)
      simp [w₁, obsWeight1, hXA]
    rw [hprod_rest]
    simp only [w₁, obsWeight1, ↓reduceIte]
    rw [mul_assoc, blockBulkW_union M m Λ₀ lam Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
  have hbbf := bbf_blockZ_expansion hM hm Λ₀ w₁ hnotA
    (disjointBlockFamily_insert_singletons Finset.disjoint_sdiff) hw₁_prop
  unfold hdExpect
  rw [hnum, hbbf, reidx_toSingletons_powerset, Finset.sum_div]
  refine Finset.sum_congr rfl fun Γ_A hΓ_A => ?_
  have hΓ_sub : Γ_A ⊆ Λ₀ \ A := Finset.mem_powerset.mp hΓ_A
  have hU_sub : A ∪ Γ_A ⊆ Λ₀ := Finset.union_subset hA_sub (hΓ_sub.trans Finset.sdiff_subset)
  have hZ_rest : blockZ hM hm Λ₀ w₁ (toSingletons (Λ₀ \ A) \ toSingletons Γ_A) =
      bulkZ hM hm Λ₀ lam (Λ₀ \ (A ∪ Γ_A)) := by
    have hsd : (Λ₀ \ A) \ Γ_A = Λ₀ \ (A ∪ Γ_A) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [sdiff_toSingletons, hsd]
    unfold bulkZ
    exact blockZ_congr hM hm Λ₀ fun X hX => by
      have hXA : X ≠ A := fun h => by
        obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp hX
        have : Δ ∈ A := by rw [← h, heq]; exact Finset.mem_singleton_self Δ
        exact (Finset.mem_sdiff.mp hΔ).2 (Finset.mem_union_left _ this)
      funext φ; simp [w₁, obsWeight1, hXA]
  rw [hZ_rest]
  exact bulkZ_ratio_eq_bulkRatio hM hm1 hmδ Λ₀ hlam hU_sub _

private theorem hdExpect_mul_split_R0 {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {A B : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) (hB_sub : B ⊆ Λ₀)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hAB : Disjoint A B)
    {F G : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    (hF_sp : IsSmoothPoly F) (hF_dep : DependsOnlyOn M Λ₀ A F)
    (hG_sp : IsSmoothPoly G) (hG_dep : DependsOnlyOn M Λ₀ B G) :
    ∫ φ, (F φ * G φ) * blockBulkW M m Λ₀ lam Λ₀ φ
        ∂gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1 =
      (∑ Γ_A ∈ (Λ₀ \ (A ∪ B)).powerset,
        bbfAct hM hm Λ₀ (obsWeight1 M m Λ₀ lam A F) (fun _ : Fin 1 => A) (fun i : Fin 0 => Fin.elim0 i)
            (obsWeight1 M m Λ₀ lam A F A) (toSingletons Γ_A) *
          blockZ hM hm Λ₀ (obsWeight1 M m Λ₀ lam B G) (insert B (toSingletons ((Λ₀ \ (A ∪ B)) \ Γ_A)))) +
      ∑ Γ_AB ∈ (Λ₀ \ (A ∪ B)).powerset,
        bbfAct hM hm Λ₀ (obsWeight2 M m Λ₀ lam A B F G) (fun _ : Fin 1 => A) (fun i : Fin 0 => Fin.elim0 i)
            (obsWeight2 M m Λ₀ lam A B F G A) (insert B (toSingletons Γ_AB)) *
          bulkZ hM hm Λ₀ lam (Λ₀ \ (A ∪ B ∪ Γ_AB)) := by
  have hAB_ne : A ≠ B := fun h => by
    subst h; exact Finset.disjoint_left.mp hAB hA_ne.choose_spec hA_ne.choose_spec
  let w₂ := obsWeight2 M m Λ₀ lam A B F G
  let wA := obsWeight1 M m Λ₀ lam A F
  let wB := obsWeight1 M m Λ₀ lam B G
  let R₀ := insert B (toSingletons (Λ₀ \ (A ∪ B)))
  have hnotB : B ∉ toSingletons (Λ₀ \ (A ∪ B)) :=
    notMem_toSingletons_of_disjoint
      (Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hx))
  have hnotA_sing : A ∉ toSingletons (Λ₀ \ (A ∪ B)) :=
    notMem_toSingletons_of_disjoint
      (Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx))
  have hnotA_R₀ : A ∉ R₀ := by simp [R₀, hAB_ne, hnotA_sing]
  have hdisj_all : DisjointBlockFamily (insert A R₀) := by
    intro X hX Y hY hXY
    have hB_disj : Disjoint B (Λ₀ \ (A ∪ B)) :=
      Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hx)
    have hA_disj : Disjoint A (Λ₀ \ (A ∪ B)) :=
      Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)
    rcases Finset.mem_insert.mp hX with rfl | hX' <;>
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact absurd rfl hXY
    · rcases Finset.mem_insert.mp hY' with rfl | hY''
      · exact hAB
      · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hY''
        exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hA_disj hΔ)
    · rcases Finset.mem_insert.mp hX' with rfl | hX''
      · exact hAB.symm
      · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hX''
        exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hA_disj hΔ)
    · exact disjointBlockFamily_insert_singletons hB_disj X hX' Y hY' hXY
  have hw₂_prop : ∀ X ∈ insert A R₀, IsSmoothPoly (w₂ X) ∧ DependsOnlyOn M Λ₀ X (w₂ X) := fun X _ => by
    unfold w₂ obsWeight2
    by_cases hXA : X = A
    · subst hXA; simp only [↓reduceIte]
      exact ⟨hF_sp.mul (isSmoothPoly_blockBulkW M m Λ₀ hlam X),
        fun φ ψ h => by dsimp only; rw [hF_dep φ ψ h, dependsOnlyOn_blockBulkW M m Λ₀ lam X φ ψ h]⟩
    · by_cases hXB : X = B
      · subst hXB; simp only [hXA, ↓reduceIte]
        exact ⟨hG_sp.mul (isSmoothPoly_blockBulkW M m Λ₀ hlam X),
          fun φ ψ h => by dsimp only; rw [hG_dep φ ψ h, dependsOnlyOn_blockBulkW M m Λ₀ lam X φ ψ h]⟩
      · simp only [hXA, hXB, ↓reduceIte]
        exact ⟨isSmoothPoly_blockBulkW M m Λ₀ hlam X, dependsOnlyOn_blockBulkW M m Λ₀ lam X⟩
  have hbi : (insert A R₀).biUnion id = Λ₀ := by
    simp only [R₀, Finset.biUnion_insert, id_eq, biUnion_toSingletons]
    rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (Finset.union_subset hA_sub hB_sub)]
  have hnum : ∫ φ, (F φ * G φ) * blockBulkW M m Λ₀ lam Λ₀ φ
        ∂gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1 =
      blockZ hM hm Λ₀ w₂ (insert A R₀) := by
    unfold blockZ
    have hcov : subCov M m Λ₀ Λ₀ = subCov M m Λ₀ ((insert A R₀).biUnion id) := by rw [hbi]
    rw [gaussianMeasureOfCov_congr _ _ hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    dsimp only
    rw [Finset.prod_insert hnotA_R₀, Finset.prod_insert hnotB]
    have hprod_rest : (∏ X ∈ toSingletons (Λ₀ \ (A ∪ B)), w₂ X φ) =
        blockBulkW M m Λ₀ lam (Λ₀ \ (A ∪ B)) φ := by
      rw [← blockBulkW_prod_toSingletons M m Λ₀ lam (Λ₀ \ (A ∪ B)) φ]
      refine Finset.prod_congr rfl fun X hX => ?_
      have hXA : X ≠ A := fun h => hnotA_sing (h ▸ hX)
      have hXB : X ≠ B := fun h => hnotB (h ▸ hX)
      simp [w₂, obsWeight2, hXA, hXB]
    rw [hprod_rest]
    simp only [w₂, obsWeight2, ↓reduceIte, hAB_ne.symm]
    have hW : blockBulkW M m Λ₀ lam A φ * blockBulkW M m Λ₀ lam B φ *
        blockBulkW M m Λ₀ lam (Λ₀ \ (A ∪ B)) φ = blockBulkW M m Λ₀ lam Λ₀ φ := by
      rw [blockBulkW_union M m Λ₀ lam hAB, blockBulkW_union M m Λ₀ lam Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.union_subset hA_sub hB_sub)]
    rw [← hW]; ring
  rw [hnum, bbf_blockZ_expansion hM hm Λ₀ w₂ hnotA_R₀ hdisj_all hw₂_prop,
    ← Finset.sum_filter_add_sum_filter_not R₀.powerset (fun Γ' => B ∉ Γ')]
  congr 1
  · have hfilt1 : R₀.powerset.filter (fun Γ' => B ∉ Γ') = (toSingletons (Λ₀ \ (A ∪ B))).powerset := by
      ext Γ'; simp only [Finset.mem_filter, Finset.mem_powerset, R₀]
      constructor
      · rintro ⟨hsub, hnot⟩ X hX
        rcases Finset.mem_insert.mp (hsub hX) with rfl | hX'
        · exact absurd hX hnot
        · exact hX'
      · intro hsub
        exact ⟨hsub.trans (Finset.subset_insert _ _), fun h => hnotB (hsub h)⟩
    rw [hfilt1, reidx_toSingletons_powerset]
    refine Finset.sum_congr rfl fun Γ_A hΓ_A => ?_
    have hΓ_sub := Finset.mem_powerset.mp hΓ_A
    have hactA : bbfAct hM hm Λ₀ w₂ (fun _ : Fin 1 => A) (fun i : Fin 0 => Fin.elim0 i)
          (w₂ A) (toSingletons Γ_A) =
        bbfAct hM hm Λ₀ wA (fun _ : Fin 1 => A) (fun i : Fin 0 => Fin.elim0 i)
          (wA A) (toSingletons Γ_A) := by
      have hwA_eq : w₂ A = wA A := funext fun φ => by simp [w₂, wA, obsWeight2, obsWeight1]
      rw [hwA_eq]
      refine bbfAct_congr hM hm Λ₀ _ _ rfl (fun X hX => ?_) _ _ _
      have hX_in : X ∈ toSingletons (Λ₀ \ (A ∪ B)) := Finset.image_subset_image hΓ_sub hX
      have hXA : X ≠ A := fun h => hnotA_sing (h ▸ hX_in)
      have hXB : X ≠ B := fun h => hnotB (h ▸ hX_in)
      funext φ; simp [w₂, wA, obsWeight2, obsWeight1, hXA, hXB]
    have hsdiff_R₀ : R₀ \ toSingletons Γ_A = insert B (toSingletons ((Λ₀ \ (A ∪ B)) \ Γ_A)) := by
      rw [← sdiff_toSingletons]
      ext X; simp only [R₀, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hX, hnot⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hX, hnot⟩
      · rintro (rfl | ⟨hX, hnot⟩)
        · exact ⟨Or.inl rfl, fun h => hnotB (Finset.image_subset_image hΓ_sub h)⟩
        · exact ⟨Or.inr hX, hnot⟩
    have hZB : blockZ hM hm Λ₀ w₂ (R₀ \ toSingletons Γ_A) =
        blockZ hM hm Λ₀ wB (insert B (toSingletons ((Λ₀ \ (A ∪ B)) \ Γ_A))) := by
      rw [hsdiff_R₀]
      refine blockZ_congr hM hm Λ₀ fun X hX => ?_
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · funext φ; simp [w₂, wB, obsWeight2, obsWeight1, hAB_ne.symm]
      · have hX_in : X ∈ toSingletons (Λ₀ \ (A ∪ B)) :=
          Finset.image_subset_image Finset.sdiff_subset hX'
        have hXA : X ≠ A := fun h => hnotA_sing (h ▸ hX_in)
        have hXB : X ≠ B := fun h => hnotB (h ▸ hX_in)
        funext φ; simp [w₂, wB, obsWeight2, obsWeight1, hXA, hXB]
    rw [hactA, hZB]
  · symm
    refine Finset.sum_bij (fun Γ_AB _ => insert B (toSingletons Γ_AB)) ?_ ?_ ?_ ?_
    · intro Γ_AB hΓ_AB
      have hsub := Finset.mem_powerset.mp hΓ_AB
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (Finset.mem_insert_self _ _)
          ((Finset.image_subset_image hsub).trans (Finset.subset_insert _ _))),
        by push Not; exact Finset.mem_insert_self _ _⟩
    · intro a ha b hb heq
      have ha_not : B ∉ toSingletons a := fun h =>
        hnotB (Finset.image_subset_image (Finset.mem_powerset.mp ha) h)
      have hb_not : B ∉ toSingletons b := fun h =>
        hnotB (Finset.image_subset_image (Finset.mem_powerset.mp hb) h)
      have h1 := congrArg (fun s => s.erase B) heq
      simp only [Finset.erase_insert ha_not, Finset.erase_insert hb_not] at h1
      have h2 := congrArg (fun Γ => Γ.biUnion id) h1
      simpa [biUnion_toSingletons] using h2
    · intro Γ' hΓ'
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ').1
      have hBΓ : B ∈ Γ' := by simpa using (Finset.mem_filter.mp hΓ').2
      have her_sub : Γ'.erase B ⊆ toSingletons (Λ₀ \ (A ∪ B)) := fun X hX => by
        rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hX)) with rfl | hX'
        · exact absurd rfl (Finset.mem_erase.mp hX).1
        · exact hX'
      refine ⟨(Γ'.erase B).biUnion id, Finset.mem_powerset.mpr fun Δ hΔ => ?_, ?_⟩
      · obtain ⟨Y, hY, hΔY⟩ := Finset.mem_biUnion.mp hΔ
        obtain ⟨Δ', hΔ', rfl⟩ := mem_toSingletons.mp (her_sub hY)
        simpa [Finset.mem_singleton.mp hΔY] using hΔ'
      · have hrec : toSingletons ((Γ'.erase B).biUnion id) = Γ'.erase B := by
          ext X; simp only [toSingletons, Finset.mem_image, Finset.mem_biUnion]
          constructor
          · rintro ⟨Δ, ⟨Y, hY, hΔY⟩, rfl⟩
            obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (her_sub hY)
            simpa [Finset.mem_singleton.mp hΔY] using hY
          · intro hX
            obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (her_sub hX)
            exact ⟨Δ', ⟨{Δ'}, hX, Finset.mem_singleton_self _⟩, rfl⟩
        rw [hrec, Finset.insert_erase hBΓ]
    · intro Γ_AB _
      congr 1
      have hsd : (Λ₀ \ (A ∪ B)) \ Γ_AB = Λ₀ \ (A ∪ B ∪ Γ_AB) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩,
          fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
      have hsdiff : R₀ \ insert B (toSingletons Γ_AB) = toSingletons (Λ₀ \ (A ∪ B ∪ Γ_AB)) := by
        rw [← hsd, ← sdiff_toSingletons]
        ext X; simp only [R₀, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd (Or.inl rfl) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, fun h => h.elim (fun heq => hnotB (heq ▸ h1)) h2⟩
      rw [hsdiff]; unfold bulkZ
      refine (blockZ_congr hM hm Λ₀ fun X hX => ?_).symm
      have hX_in : X ∈ toSingletons (Λ₀ \ (A ∪ B)) := by
        rw [← hsd] at hX
        exact Finset.image_subset_image Finset.sdiff_subset hX
      have hXA : X ≠ A := fun h => hnotA_sing (h ▸ hX_in)
      have hXB : X ≠ B := fun h => hnotB (h ▸ hX_in)
      funext φ; simp [w₂, obsWeight2, hXA, hXB]

/-- Two-observable BBF cluster expansion for disjoint nonempty blocks `A, B ⊆ Λ₀`. -/
theorem hdExpect_mul_eq_sum {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m) (hmδ : m * (M : ℝ)⁻¹ ≤ 1)
    (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {A B : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) (hB_sub : B ⊆ Λ₀)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hAB : Disjoint A B)
    {F G : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    (hF_sp : IsSmoothPoly F) (hF_dep : DependsOnlyOn M Λ₀ A F)
    (hG_sp : IsSmoothPoly G) (hG_dep : DependsOnlyOn M Λ₀ B G) :
    hdExpect hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (fun φ => F φ * G φ) =
      (∑ Γ_A ∈ (Λ₀ \ A).powerset, ∑ Γ_B ∈ (Λ₀ \ B).powerset,
        if Disjoint (A ∪ Γ_A) (B ∪ Γ_B) then
          pinnedAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam A F Γ_A *
            pinnedAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam B G Γ_B *
            bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam ((A ∪ Γ_A) ∪ (B ∪ Γ_B))
        else 0) +
      ∑ Γ_AB ∈ (Λ₀ \ (A ∪ B)).powerset,
        bridgeAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam A B F G Γ_AB *
          bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (A ∪ B ∪ Γ_AB) := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  let wA := obsWeight1 M m Λ₀ lam A F
  let wB := obsWeight1 M m Λ₀ lam B G
  -- Expand the second-stage `blockZ wB` for each `Γ_A` and divide by `bulkZ Λ₀`
  have hsecond : ∀ Γ_A ∈ (Λ₀ \ (A ∪ B)).powerset,
      blockZ hM hm Λ₀ wB (insert B (toSingletons ((Λ₀ \ (A ∪ B)) \ Γ_A))) =
      ∑ Γ_B ∈ ((Λ₀ \ (A ∪ B)) \ Γ_A).powerset,
        bbfAct hM hm Λ₀ wB (fun _ : Fin 1 => B) (fun i : Fin 0 => Fin.elim0 i) (wB B) (toSingletons Γ_B) *
          bulkZ hM hm Λ₀ lam (Λ₀ \ ((A ∪ Γ_A) ∪ (B ∪ Γ_B))) := fun Γ_A _ => by
    let S_B := (Λ₀ \ (A ∪ B)) \ Γ_A
    have hdisj_B : Disjoint B S_B :=
      Finset.disjoint_left.mpr fun x hx h =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_union_right _ hx)
    have hnotB_S : B ∉ toSingletons S_B := notMem_toSingletons_of_disjoint hdisj_B
    have hwB_prop : ∀ X ∈ insert B (toSingletons S_B),
        IsSmoothPoly (wB X) ∧ DependsOnlyOn M Λ₀ X (wB X) := fun X _ => by
      unfold wB obsWeight1
      by_cases hXB : X = B
      · subst hXB; simp only [↓reduceIte]
        exact ⟨hG_sp.mul (isSmoothPoly_blockBulkW M m Λ₀ hlam X),
          fun φ ψ h => by dsimp only; rw [hG_dep φ ψ h, dependsOnlyOn_blockBulkW M m Λ₀ lam X φ ψ h]⟩
      · simp only [hXB, ↓reduceIte]
        exact ⟨isSmoothPoly_blockBulkW M m Λ₀ hlam X, dependsOnlyOn_blockBulkW M m Λ₀ lam X⟩
    rw [bbf_blockZ_expansion hM hm Λ₀ wB hnotB_S (disjointBlockFamily_insert_singletons hdisj_B) hwB_prop,
      reidx_toSingletons_powerset]
    refine Finset.sum_congr rfl fun Γ_B _ => ?_
    congr 1
    rw [sdiff_toSingletons]
    have hset : S_B \ Γ_B = Λ₀ \ ((A ∪ Γ_A) ∪ (B ∪ Γ_B)) := by
      ext x
      simp only [S_B, Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨fun ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ => ⟨h1, ⟨h2, h4⟩, ⟨h3, h5⟩⟩,
        fun ⟨h1, ⟨h2, h4⟩, ⟨h3, h5⟩⟩ => ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩⟩
    rw [hset]; unfold bulkZ
    exact blockZ_congr hM hm Λ₀ fun X hX => by
      have hXB : X ≠ B := fun h => by
        obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp hX
        have : Δ ∈ B := by rw [← h, heq]; exact Finset.mem_singleton_self Δ
        exact (Finset.mem_sdiff.mp hΔ).2 (Finset.mem_union_right _ (Finset.mem_union_left _ this))
      funext φ; simp [wB, obsWeight1, hXB]
  unfold hdExpect
  rw [hdExpect_mul_split_R0 hM hm Λ₀ hlam hA_sub hB_sub hA_ne hB_ne hAB hF_sp hF_dep hG_sp hG_dep, add_div]
  congr 1
  · -- First term: double sum over disjoint `(A ∪ Γ_A, B ∪ Γ_B)`
    have hsum1 : (∑ Γ_A ∈ (Λ₀ \ (A ∪ B)).powerset,
          bbfAct hM hm Λ₀ wA (fun _ : Fin 1 => A) (fun i : Fin 0 => Fin.elim0 i) (wA A) (toSingletons Γ_A) *
            blockZ hM hm Λ₀ wB (insert B (toSingletons ((Λ₀ \ (A ∪ B)) \ Γ_A)))) /
          bulkZ hM hm Λ₀ lam Λ₀ =
        ∑ Γ_A ∈ (Λ₀ \ (A ∪ B)).powerset, ∑ Γ_B ∈ ((Λ₀ \ (A ∪ B)) \ Γ_A).powerset,
          pinnedAct hM hm Λ₀ lam A F Γ_A * pinnedAct hM hm Λ₀ lam B G Γ_B *
            bulkRatio hM hm Λ₀ lam ((A ∪ Γ_A) ∪ (B ∪ Γ_B)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun Γ_A hΓ_A => ?_
      rw [hsecond Γ_A hΓ_A, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun Γ_B hΓ_B => ?_
      have hΓA_sub := Finset.mem_powerset.mp hΓ_A
      have hΓB_sub := Finset.mem_powerset.mp hΓ_B
      have hdisj_AB : Disjoint (A ∪ Γ_A) (B ∪ Γ_B) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rcases Finset.mem_union.mp hxA with hx | hx <;> rcases Finset.mem_union.mp hxB with hy | hy
        · exact Finset.disjoint_left.mp hAB hx hy
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hΓB_sub hy)).1).2 (Finset.mem_union_left _ hx)
        · exact (Finset.mem_sdiff.mp (hΓA_sub hx)).2 (Finset.mem_union_right _ hy)
        · exact (Finset.mem_sdiff.mp (hΓB_sub hy)).2 hx
      have hU_sub : (A ∪ Γ_A) ∪ (B ∪ Γ_B) ⊆ Λ₀ := by
        refine Finset.union_subset (Finset.union_subset hA_sub (hΓA_sub.trans Finset.sdiff_subset))
          (Finset.union_subset hB_sub (hΓB_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
      rw [← mul_assoc, bulkZ_ratio_eq_bulkRatio hM hm1 hmδ Λ₀ hlam hU_sub]
      congr 1
      unfold pinnedAct
      rw [Finset.prod_union hdisj_AB, mul_div_mul_comm]
    rw [hsum1]
    -- Extend outer sum from `(Λ₀ \ (A ∪ B)).powerset` to `(Λ₀ \ A).powerset` and inner sum to `(Λ₀ \ B).powerset`
    have hsubA : (Λ₀ \ (A ∪ B)).powerset ⊆ (Λ₀ \ A).powerset :=
      Finset.powerset_mono.mpr fun x hx => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)⟩
    rw [← Finset.sum_subset hsubA (fun Γ_A hΓ_A hnot => by
      refine Finset.sum_eq_zero fun Γ_B _ => if_neg fun hdisj => hnot ?_
      rw [Finset.mem_powerset] at hΓ_A ⊢
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hΓ_A hx)).1, fun hABx => ?_⟩
      rcases Finset.mem_union.mp hABx with hAx | hBx
      · exact (Finset.mem_sdiff.mp (hΓ_A hx)).2 hAx
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hBx))]
    refine Finset.sum_congr rfl fun Γ_A hΓ_A => ?_
    have hΓA_sub := Finset.mem_powerset.mp hΓ_A
    have hsubB : ((Λ₀ \ (A ∪ B)) \ Γ_A).powerset ⊆ (Λ₀ \ B).powerset :=
      Finset.powerset_mono.mpr fun x hx => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1,
          fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (Finset.mem_union_right _ h)⟩
    rw [← Finset.sum_subset hsubB (fun Γ_B hΓ_B hnot => if_neg fun hdisj => hnot ?_)]
    · refine Finset.sum_congr rfl fun Γ_B hΓ_B => (if_pos ?_).symm
      have hΓB_sub := Finset.mem_powerset.mp hΓ_B
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_union.mp hxA with hx | hx <;> rcases Finset.mem_union.mp hxB with hy | hy
      · exact Finset.disjoint_left.mp hAB hx hy
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hΓB_sub hy)).1).2 (Finset.mem_union_left _ hx)
      · exact (Finset.mem_sdiff.mp (hΓA_sub hx)).2 (Finset.mem_union_right _ hy)
      · exact (Finset.mem_sdiff.mp (hΓB_sub hy)).2 hx
    · rw [Finset.mem_powerset] at hΓ_B ⊢
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hΓ_B hx)).1, fun h => ?_⟩,
        fun hxΓ => Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ hxΓ) (Finset.mem_union_right _ hx)⟩
      rcases Finset.mem_union.mp h with hAx | hBx
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_union_left _ hAx) (Finset.mem_union_right _ hx)
      · exact (Finset.mem_sdiff.mp (hΓ_B hx)).2 hBx
  · -- Second term: bridging clusters `Γ_AB`
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun Γ_AB hΓ_AB => ?_
    have hU_sub : A ∪ B ∪ Γ_AB ⊆ Λ₀ :=
      Finset.union_subset (Finset.union_subset hA_sub hB_sub)
        ((Finset.mem_powerset.mp hΓ_AB).trans Finset.sdiff_subset)
    exact bulkZ_ratio_eq_bulkRatio hM hm1 hmδ Λ₀ hlam hU_sub _

/-- **Exact Three-Term Connected Correlation BBF Decomposition (`connected_corr_bbf_decomp`):**
for disjoint nonempty `A, B ⊆ Λ₀` and smooth localized observables `F` on `A`, `G` on `B`,
`⟨F G⟩ - ⟨F⟩ ⟨G⟩` equals the disjoint ratio-difference sum plus the overlapping-cluster
subtraction plus the bridging-cluster sum. -/
theorem connected_corr_bbf_decomp {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {A B : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) (hB_sub : B ⊆ Λ₀)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hAB : Disjoint A B)
    {F G : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    (hF_sp : IsSmoothPoly F) (hF_dep : DependsOnlyOn M Λ₀ A F)
    (hG_sp : IsSmoothPoly G) (hG_dep : DependsOnlyOn M Λ₀ B G) :
    hdExpect hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (fun φ => F φ * G φ) -
      hdExpect hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam F *
        hdExpect hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam G =
      (∑ Γ_A ∈ (Λ₀ \ A).powerset, ∑ Γ_B ∈ (Λ₀ \ B).powerset,
        if Disjoint (A ∪ Γ_A) (B ∪ Γ_B) then
          pinnedAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam A F Γ_A *
            pinnedAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam B G Γ_B *
            (bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam ((A ∪ Γ_A) ∪ (B ∪ Γ_B)) -
              bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (A ∪ Γ_A) *
                bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (B ∪ Γ_B))
        else
          -(pinnedAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam A F Γ_A *
            pinnedAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam B G Γ_B *
            (bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (A ∪ Γ_A) *
              bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (B ∪ Γ_B)))) +
      ∑ Γ_AB ∈ (Λ₀ \ (A ∪ B)).powerset,
        bridgeAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam A B F G Γ_AB *
          bulkRatio hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam (A ∪ B ∪ Γ_AB) := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  rw [hdExpect_mul_eq_sum hM hm1 hmδ Λ₀ hlam hA_sub hB_sub hA_ne hB_ne hAB hF_sp hF_dep hG_sp hG_dep,
    hdExpect_eq_sum_pinned hM hm1 hmδ Λ₀ hlam hA_sub hA_ne hF_sp hF_dep,
    hdExpect_eq_sum_pinned hM hm1 hmδ Λ₀ hlam hB_sub hB_ne hG_sp hG_dep,
    add_sub_right_comm]
  congr 1
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Γ_A _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Γ_B _ => ?_
  split_ifs <;> ring

end

end SymmetryPhysics.QFT2D.Phi42D
