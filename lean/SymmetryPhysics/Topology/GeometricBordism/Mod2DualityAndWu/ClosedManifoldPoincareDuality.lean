/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ManifoldOrientationSystem

/-!
# Unconditional Mod-2 Poincaré Duality on Manifolds

Building unconditionally on `ManifoldOrientationSystem` and `PoincareDualityCap`, this module
proves Hatcher's Theorem 3.26 (Poincaré duality with `𝔽₂` coefficients) with zero duality
hypotheses:

1. **Euclidean convex-open base case (`dualityMap_euclideanConvexOpen_bijective`):** for every
   nonempty convex open `U ⊆ ℝ^d`, compact convex subsets containing a basepoint `x₀ ∈ U` are
   cofinal in `CompactIn U`, yielding `CompactCohomology U k ≃ₗ topRelCohomology ↥U ({x₀}ᶜ) k`
   and bijectivity of `dualityMap` via `dualityMap_convexOpen_bijective`.
2. **All open subsets of `ℝ^d` (`dualityMap_euclideanOpen_bijective`):** every open `U ⊆ ℝ^d` is
   an increasing countable union of finite unions of rational open balls, so Mayer–Vietoris
   (`dualityMap_biUnion_bijective` with `mvDualityDataOfLocallyCompact`) plus
   `dualityMap_iUnion_bijective` yields bijectivity of `dualityMap` on every open `U ⊆ ℝ^d`.
3. **All open subsets of any Hausdorff `d`-manifold (`manifold_dualityMap_bijective`):** chart
   homeomorphism transport (`dualityMap_bijective_of_openHomeomorph`), finite-union Mayer–Vietoris,
   and directed-union duality (`dualityMap_directedUnion_bijective`) establish bijectivity of
   `dualityMap (manifoldOrientationSystem d M) U hU k` for every open `U ⊆ M` (compact or
   noncompact).
4. **Unconditional closed-manifold Poincaré duality (`closedManifold_poincareDualityEquiv`,
   `closedManifold_poincare_duality_mod2`):** finite-dimensionality, linear equivalence
   `H^k(M; 𝔽₂) ≃ₗ H_{d - k}(M; 𝔽₂)`, and cup-product nondegeneracy on
   `SingularCohomology.mod2SingularCohomology` for every compact Hausdorff `d`-manifold `M`,
   instantiated concretely on `RealProjManifold 2` and `SmoothSphere n`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.Generators
open scoped BigOperators

private lemma dualityMap_bijective_of_eq {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) {U V : Set M} (hEq : U = V) (hU : IsOpen U) (hV : IsOpen V)
    {k : ℕ} (h : Function.Bijective (dualityMap O U hU k)) :
    Function.Bijective (dualityMap O V hV k) := by
  subst hEq; exact h

/-! ### 1. Compact Convex Cofinality and Euclidean Convex-Open Base Case -/

private lemma isCompact_stdSimplex_fintype (ι : Type*) [Fintype ι] :
    IsCompact (stdSimplex ℝ ι) := by
  refine (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have hEq : stdSimplex ℝ ι =
        (⋂ i : ι, (fun f : ι → ℝ ↦ f i) ⁻¹' Set.Ici 0) ∩
        ((fun f : ι → ℝ ↦ ∑ i, f i) ⁻¹' {1}) := by ext f; simp [stdSimplex]
    rw [hEq]
    exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter
      (isClosed_singleton.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply i))
  · intro f hf i _
    exact ⟨hf.1 i, by linarith [Finset.single_le_sum (fun j _ ↦ hf.1 j) (Finset.mem_univ i), hf.2]⟩

private def cubeVert {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  y + (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ if s i then δ else -δ

private lemma norm_cubeVert_sub_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Fin d → Bool) : ‖cubeVert y δ s - y‖ ≤ (d + 1 : ℝ) * δ := by
  rw [cubeVert, add_sub_cancel_left]
  have hsq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ if s i then δ else -δ)‖ ^ 2 ≤
      ((d + 1 : ℝ) * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖((WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ if s j then δ else -δ).ofLp i‖ ^ 2) =
        (d : ℝ) * δ ^ 2 := by
      calc _ = ∑ _i : Fin d, δ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
                change ‖if s i then δ else -δ‖ ^ 2 = δ ^ 2
                cases s i <;> simp [Real.norm_eq_abs, sq_abs]
        _ = (d : ℝ) * δ ^ 2 := by simp
    rw [hsum]
    have hle : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith
  have hnonneg : 0 ≤ (d + 1 : ℝ) * δ := by positivity
  nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ if s i then δ else -δ)]

/-- Convex hull of a finite set `s` in `ℝ^d` realized as the continuous image of `stdSimplex ℝ s`. -/
private def finsetSimplexHull {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range fun w : stdSimplex ℝ s ↦ ∑ p : s, w.1 p • p.1

private lemma isCompact_finsetSimplexHull {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) :
    IsCompact (finsetSimplexHull s) := by
  have hcont : Continuous (fun w : stdSimplex ℝ s ↦ ∑ p : s, w.1 p • p.1) :=
    continuous_finsetSum _ fun p _ ↦ ((continuous_apply p).comp continuous_subtype_val).smul continuous_const
  simpa [finsetSimplexHull, Set.image_univ] using
    (isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex_fintype s)).image hcont

private lemma convex_finsetSimplexHull {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (finsetSimplexHull s) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ a b ha hb hab
  refine ⟨⟨fun p ↦ a * w₁.1 p + b * w₂.1 p, fun p ↦ by nlinarith [w₁.2.1 p, w₂.2.1 p], by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, w₁.2.2, w₂.2.2, mul_one, hab]⟩, ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

private lemma finsetSimplexHull_subset {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ U) {s : Finset (EuclideanSpace ℝ (Fin d))} (hs : (s : Set _) ⊆ U) :
    finsetSimplexHull s ⊆ U := by
  rintro _ ⟨w, rfl⟩
  exact hconv.sum_mem (fun p _ ↦ w.2.1 p) w.2.2 (fun p _ ↦ hs p.2)

private lemma mem_finsetSimplexHull_of_mem {d : ℕ} {s : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ s) : p ∈ finsetSimplexHull s := by
  classical
  refine ⟨⟨fun q ↦ if q = ⟨p, hp⟩ then 1 else 0,
    fun q ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩, ?_⟩
  simp

private lemma ball_subset_finsetSimplexHull {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ : 0 < δ) {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hcube : ∀ b : Fin d → Bool, cubeVert y δ b ∈ s) :
    Metric.ball y δ ⊆ finsetSimplexHull s := by
  classical
  intro z hz
  have hcoord : ∀ i : Fin d, |z i - y i| ≤ δ := fun i ↦ by
    have h1 : |z i - y i| = ‖(z - y) i‖ := by simp [Real.norm_eq_abs]
    rw [h1]
    exact (PiLp.norm_apply_le (z - y) i).trans (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
  let w1 : Fin d → Bool → ℝ := fun i b ↦ if b then (1 + (z i - y i) / δ) / 2 else (1 - (z i - y i) / δ) / 2
  have hw1_nn : ∀ i b, 0 ≤ w1 i b := fun i b ↦ by
    have hab := (abs_le.mp (hcoord i))
    have hdiv1 : -1 ≤ (z i - y i) / δ := by rw [le_div_iff₀ hδ]; linarith
    have hdiv2 : (z i - y i) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
    cases b <;> dsimp only [w1] <;> simp <;> linarith
  have hw1_sum : ∀ i, w1 i true + w1 i false = 1 := fun i ↦ by dsimp only [w1]; simp; ring
  have hw1_val : ∀ i, ∑ b : Bool, w1 i b * (if b then δ else -δ) = z i - y i := fun i ↦ by
    simp [w1]; field_simp [hδ.ne']; ring
  let W : (Fin d → Bool) → ℝ := fun b ↦ ∏ i : Fin d, w1 i (b i)
  have hW_nn : ∀ b, 0 ≤ W b := fun b ↦ Finset.prod_nonneg fun i _ ↦ hw1_nn i (b i)
  have hW_sum : ∑ b : Fin d → Bool, W b = 1 := by
    rw [← Fintype.prod_sum (fun i b ↦ w1 i b)]; simp [hw1_sum]
  let g : s → ℝ := fun p ↦ ∑ b : Fin d → Bool, if p = ⟨cubeVert y δ b, hcube b⟩ then W b else 0
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ Finset.sum_nonneg fun b _ ↦ by split_ifs <;> [exact hW_nn b; exact le_refl 0]
  have hg_sum : ∑ p : s, g p = 1 := by
    simp only [g]; rw [Finset.sum_comm]; simp [hW_sum]
  refine ⟨⟨g, hg_nn, hg_sum⟩, ?_⟩
  have hrearr : (∑ p : s, g p • p.1) = ∑ b : Fin d → Bool, W b • cubeVert y δ b := by
    simp only [g, Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have : (∑ p : s, (if p = ⟨cubeVert y δ b, hcube b⟩ then W b else 0) • p.1) =
        ∑ p : s, if p = ⟨cubeVert y δ b, hcube b⟩ then W b • p.1 else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    rw [this]; simp
  change (∑ p : s, g p • p.1) = z
  rw [hrearr]; ext i
  have hpi : (∑ b : Fin d → Bool, W b • cubeVert y δ b).ofLp i =
      ∑ b : Fin d → Bool, W b * (y.ofLp i + if b i then δ else -δ) := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  change (∑ b : Fin d → Bool, W b • cubeVert y δ b).ofLp i = z.ofLp i
  rw [hpi]
  have hsplit : (∑ b : Fin d → Bool, W b * (y.ofLp i + if b i then δ else -δ)) =
      (∑ b : Fin d → Bool, W b) * y.ofLp i +
      ∑ b : Fin d → Bool, ∏ j : Fin d, (if j = i then w1 j (b j) * (if b j then δ else -δ) else w1 j (b j)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_add]; congr 1
    dsimp only [W]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = i then w1 j (b j) * (if b j then δ else -δ) else w1 j (b j))
        (Finset.mem_univ i)]
    simp only [↓reduceIte, mul_right_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [hsplit, hW_sum, one_mul, ← Fintype.prod_sum
    (fun j c ↦ if j = i then w1 j c * (if c then δ else -δ) else w1 j c)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i,
      ∑ c : Bool, if j = i then w1 j c * (if c then δ else -δ) else w1 j c) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1, hw1_sum j]
  simp only [↓reduceIte, hrest, mul_one, hw1_val i, add_sub_cancel]

/-- Compact convex subsets containing `x₀` are cofinal in `CompactIn U` for convex open `U ⊆ ℝ^d`. -/
private lemma exists_compactConvex_superset {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hconv : Convex ℝ U) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U)
    (K : CompactIn U) :
    ∃ L : CompactIn U, Convex ℝ L.1 ∧ x₀ ∈ L.1 ∧ K ≤ L := by
  classical
  have hr : ∀ y ∈ K.1, ∃ r > 0, Metric.ball y r ⊆ U := fun y hy ↦
    Metric.isOpen_iff.mp hU y (K.2.2 hy)
  choose r hr_pos hr_sub using fun y : K.1 ↦ hr y.1 y.2
  let δ : K.1 → ℝ := fun y ↦ r y / (2 * (d + 1 : ℝ))
  have hδ_pos : ∀ y : K.1, 0 < δ y := fun y ↦ div_pos (hr_pos y) (by positivity)
  obtain ⟨t, htCov⟩ := K.2.1.elim_finite_subcover (fun y : K.1 ↦ Metric.ball y.1 (δ y))
    (fun _ ↦ Metric.isOpen_ball) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos ⟨y, hy⟩)⟩)
  let s : Finset (EuclideanSpace ℝ (Fin d)) :=
    insert x₀ (t.biUnion fun y ↦ Finset.univ.image (cubeVert y.1 (δ y)))
  have hsU : (s : Set _) ⊆ U := by
    intro p hp
    simp only [s, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hp
    rcases hp with rfl | ⟨y, _, b, rfl⟩
    · exact hx₀
    · refine hr_sub y ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 := norm_cubeVert_sub_le y.1 (hδ_pos y).le b
      have h2 : (d + 1 : ℝ) * δ y = r y / 2 := by dsimp only [δ]; field_simp
      linarith [hr_pos y]
  refine ⟨⟨finsetSimplexHull s, isCompact_finsetSimplexHull s, finsetSimplexHull_subset hconv hsU⟩,
    convex_finsetSimplexHull s, mem_finsetSimplexHull_of_mem (Finset.mem_insert_self x₀ _), ?_⟩
  intro z hz
  obtain ⟨y, hyt, hzb⟩ := Set.mem_iUnion₂.mp (htCov hz)
  refine ball_subset_finsetSimplexHull (hδ_pos y) (fun b ↦ ?_) hzb
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y, hyt, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩)

/-- Open-neighborhood excision for `uCompl U K` on open `U ⊆ ℝ^d`. -/
private def excisionUCompl {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (K : CompactIn U) (k : ℕ) :
    Mod2RelHomology ↥U (uCompl U K) k ≃ₗ[ZMod 2] Mod2RelHomology (EuclideanSpace ℝ (Fin d)) K.1ᶜ k :=
  mod2RelHomology_excision_open hU (by
    rw [K.2.1.isClosed.isOpen_compl.interior_eq]; exact Set.compl_subset_compl.mpr K.2.2) k

/-- Restriction `compactRes U k K₀ L` is bijective whenever `L ⊆ U` is compact convex with `x₀ ∈ L`. -/
private lemma compactRes_convex_bijective {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) (L : CompactIn U)
    (hLconv : Convex ℝ L.1) (hx₀L : x₀ ∈ L.1) (k : ℕ) :
    Function.Bijective (compactRes U k
      ⟨{x₀}, isCompact_singleton, Set.singleton_subset_iff.mpr hx₀⟩ L
      (Set.singleton_subset_iff.mpr hx₀L)) := by
  let K₀ : CompactIn U := ⟨{x₀}, isCompact_singleton, Set.singleton_subset_iff.mpr hx₀⟩
  have hle : K₀ ≤ L := Set.singleton_subset_iff.mpr hx₀L
  let eL := excisionUCompl hU L k
  let e0 := excisionUCompl hU K₀ k
  have hH_bij : Function.Bijective (relHomologyMap
      (⟨ContinuousMap.id ↥U, uCompl_mapsTo U hle⟩ : PairMap ↥U (uCompl U L) ↥U (uCompl U K₀)) k) := by
    have hsq : ∀ z : Mod2RelHomology ↥U (uCompl U L) k,
        e0 (relHomologyMap (⟨ContinuousMap.id ↥U, uCompl_mapsTo U hle⟩ : PairMap ↥U (uCompl U L) ↥U (uCompl U K₀)) k z) =
        relHomologyMap (relInclPairMap (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx₀L))) k (eL z) := by
      intro z
      have h1 : ∀ (K : CompactIn U) (w : Mod2RelHomology ↥U (uCompl U K) k),
          excisionUCompl hU K k w = relHomologyMap
            (⟨subspaceInclusion U, fun _ hx ↦ hx⟩ : PairMap ↥U (uCompl U K) _ K.1ᶜ) k w := fun K w ↦
        mod2RelHomology_excision_open_apply hU _ k w
      rw [h1 K₀, h1 L, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← relHomologyMap_comp, ← relHomologyMap_comp]; rfl
    exact bijective_of_conj eL.toEquiv e0.toEquiv hsq (relHomology_convex_iso_point L.2.1 hLconv hx₀L k)
  let eC0 := (topRelCohomologyEquivMod2 ↥U (uCompl U K₀) k).trans (relUniversalCoeffEquiv ↥U (uCompl U K₀) k)
  let eCL := (topRelCohomologyEquivMod2 ↥U (uCompl U L) k).trans (relUniversalCoeffEquiv ↥U (uCompl U L) k)
  have hdual : ∀ α : topRelCohomology ↥U (uCompl U K₀) k,
      eCL (compactRes U k K₀ L hle α) =
      (relHomologyMap (⟨ContinuousMap.id ↥U, uCompl_mapsTo U hle⟩ : PairMap ↥U (uCompl U L) ↥U (uCompl U K₀)) k).dualMap
        (eC0 α) := fun α ↦ LinearMap.ext fun z ↦ by
    obtain ⟨z', rfl⟩ := (topRelHomologyEquivMod2 ↥U (uCompl U L) k).surjective z
    change relKroneckerEval ↥U (uCompl U L) k (topRelCohomologyEquivMod2 _ _ k (compactRes U k K₀ L hle α))
        (topRelHomologyEquivMod2 _ _ k z') =
      relKroneckerEval ↥U (uCompl U K₀) k (topRelCohomologyEquivMod2 _ _ k α)
        (relHomologyMap (⟨ContinuousMap.id ↥U, uCompl_mapsTo U hle⟩ : PairMap ↥U (uCompl U L) ↥U (uCompl U K₀)) k
          (topRelHomologyEquivMod2 _ _ k z'))
    rw [← topRelHomologyEquivMod2_natural, topRelCohomologyEquivMod2_kronecker, topRelCohomologyEquivMod2_kronecker]
    exact Quotient.inductionOn' α fun α ↦ Quotient.inductionOn' z' fun z' ↦
      (Mod2CapProduct.kronecker_chainMap (topSSetMap (ContinuousMap.id ↥U)) k α.1 z'.1).symm
  exact bijective_of_conj eC0.toEquiv eCL.toEquiv hdual
    (LinearEquiv.ofBijective _ hH_bij).dualMap.bijective

/-- **Euclidean Convex-Open Base Case (Unconditional):** For any nonempty convex open subset
`U ⊆ ℝ^d`, `dualityMap (manifoldOrientationSystem d _) U hU k` is bijective for every `k : ℕ`. -/
theorem dualityMap_euclideanConvexOpen_bijective {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hne : U.Nonempty) (k : ℕ) :
    Function.Bijective (dualityMap (manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))) U hU k) := by
  obtain ⟨x₀, hx₀⟩ := hne
  let K₀ : CompactIn U := ⟨{x₀}, isCompact_singleton, Set.singleton_subset_iff.mpr hx₀⟩
  have hOf_bij : ∀ m, Function.Bijective (compactCohomologyOf U m K₀) := fun m ↦ by
    constructor
    · suffices h0 : ∀ α, compactCohomologyOf U m K₀ α = 0 → α = 0 by
        intro a b hab
        have hsum : a + b = 0 := h0 (a + b) (by
          rw [map_add, hab, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul])
        calc a = a + (b + b) := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero]
          _ = (a + b) + b := (add_assoc a b b).symm
          _ = b := by rw [hsum, zero_add]
      intro α hα
      obtain ⟨K, hK₀K, hres⟩ := compactCohomologyOf_eq_zero_iff.mp hα
      obtain ⟨L, hLconv, hx₀L, hKL⟩ := exists_compactConvex_superset hU hconv hx₀ K
      have hresL : compactRes U m K₀ L (Set.singleton_subset_iff.mpr hx₀L) α = 0 := by
        rw [← compactRes_comp hK₀K hKL α, hres, map_zero]
      exact (compactRes_convex_bijective hU hx₀ L hLconv hx₀L m).1 (hresL.trans (map_zero _).symm)
    · intro x
      obtain ⟨K, β, rfl⟩ := compactCohomology_exists_of U m x
      obtain ⟨L, hLconv, hx₀L, hKL⟩ := exists_compactConvex_superset hU hconv hx₀ K
      obtain ⟨α, hα⟩ := (compactRes_convex_bijective hU hx₀ L hLconv hx₀L m).2 (compactRes U m K L hKL β)
      exact ⟨α, by rw [← compactCohomologyOf_res (Set.singleton_subset_iff.mpr hx₀L), hα, compactCohomologyOf_res hKL]⟩
  let eDualSelf : Module.Dual (ZMod 2) (ZMod 2) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofLinearMap
      { toFun := fun f ↦ f 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      { toFun := fun c ↦ c • (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
        map_add' := fun a b ↦ add_smul a b _, map_smul' := fun r a ↦ mul_smul r a _ }
      (LinearMap.ext fun c ↦ by simp)
      (LinearMap.ext fun f ↦ LinearMap.ext fun c ↦ by
        change f 1 * c = f c
        have := map_smul f c (1 : ZMod 2); simpa [smul_eq_mul, mul_comm] using this.symm)
  let eTopRel : topRelCohomology ↥U (uCompl U K₀) d ≃ₗ[ZMod 2] ZMod 2 :=
    ((topRelCohomologyEquivMod2 ↥U (uCompl U K₀) d).trans (relUniversalCoeffEquiv ↥U (uCompl U K₀) d)).trans <|
      (((excisionUCompl hU K₀ d).trans (localHomologyEquivZMod2 x₀)).dualMap.symm).trans eDualSelf
  let eTop : CompactCohomology U d ≃ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.ofBijective (compactCohomologyOf U d K₀) (hOf_bij d)).symm.trans eTopRel
  let α : topRelCohomology ↥U (uCompl U K₀) d := eTopRel.symm 1
  have hpair : Mod2CapProduct.relKronecker (topSSet ↥U) (subspaceSubcomplex ↥U (uCompl U K₀)) d α
      ((manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass U hU K₀) = 1 := by
    have hne_α : α ≠ 0 := fun h0 ↦ one_ne_zero (by
      have h := congrArg eTopRel h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at h; exact h)
    have hne_μ := (manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass_singleton_ne_zero U hU x₀ hx₀
    have hdual_ne : relUniversalCoeffEquiv ↥U (uCompl U K₀) d (topRelCohomologyEquivMod2 ↥U (uCompl U K₀) d α) ≠ 0 :=
      fun h0 ↦ hne_α ((topRelCohomologyEquivMod2 ↥U (uCompl U K₀) d).injective
        ((relUniversalCoeffEquiv ↥U (uCompl U K₀) d).injective (by rw [h0, map_zero, map_zero])))
    have hne_val : Mod2CapProduct.relKronecker (topSSet ↥U) (subspaceSubcomplex ↥U (uCompl U K₀)) d α
        ((manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass U hU K₀) ≠ 0 := by
      intro h0; apply hdual_ne; refine LinearMap.ext fun z ↦ ?_
      have hz_eq : z = 0 ∨ z = topRelHomologyEquivMod2 ↥U (uCompl U K₀) d
          ((manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass U hU K₀) := by
        let eZ := (excisionUCompl hU K₀ d).trans (localHomologyEquivZMod2 x₀)
        have hμ1 : eZ (topRelHomologyEquivMod2 ↥U (uCompl U K₀) d
            ((manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass U hU K₀)) = 1 := by
          have hμne : eZ (topRelHomologyEquivMod2 ↥U (uCompl U K₀) d
              ((manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass U hU K₀)) ≠ 0 :=
            fun h ↦ hne_μ ((topRelHomologyEquivMod2 ↥U (uCompl U K₀) d).injective
              (eZ.injective (by rw [h, map_zero, map_zero])))
          generalize hval : eZ (topRelHomologyEquivMod2 ↥U (uCompl U K₀) d
            ((manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass U hU K₀)) = c at hμne ⊢
          fin_cases c
          · exact (hμne rfl).elim
          · rfl
        generalize hzval : eZ z = cz
        fin_cases cz
        · exact Or.inl (eZ.injective (by rw [hzval, map_zero]; rfl))
        · exact Or.inr (eZ.injective (by rw [hzval, hμ1]; rfl))
      rcases hz_eq with rfl | rfl
      · simp
      · change relKroneckerEval ↥U (uCompl U K₀) d (topRelCohomologyEquivMod2 _ _ d α)
          (topRelHomologyEquivMod2 _ _ d _) = 0
        rw [topRelCohomologyEquivMod2_kronecker]; exact h0
    generalize hv : Mod2CapProduct.relKronecker (topSSet ↥U) (subspaceSubcomplex ↥U (uCompl U K₀)) d α
        ((manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))).fundClass U hU K₀) = v at hne_val ⊢
    fin_cases v
    · exact (hne_val rfl).elim
    · rfl
  have hvan : ∀ m, m ≠ d → Subsingleton (CompactCohomology U m) := fun m hm ↦ by
    have hsubH : Subsingleton (Mod2RelHomology ↥U (uCompl U K₀) m) :=
      (excisionUCompl hU K₀ m).toEquiv.subsingleton_congr.mpr (localHomology_subsingleton_of_ne x₀ hm)
    have hsubC : Subsingleton (topRelCohomology ↥U (uCompl U K₀) m) :=
      ((topRelCohomologyEquivMod2 ↥U (uCompl U K₀) m).trans
        (relUniversalCoeffEquiv ↥U (uCompl U K₀) m)).toEquiv.subsingleton_congr.mpr
        ⟨fun _ _ ↦ LinearMap.ext fun z ↦ by rw [hsubH.elim z 0, map_zero, map_zero]⟩
    exact (LinearEquiv.ofBijective (compactCohomologyOf U m K₀) (hOf_bij m)).toEquiv.subsingleton_congr.mp hsubC
  exact dualityMap_convexOpen_bijective (manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d)))
    hU hconv ⟨x₀, hx₀⟩ eTop K₀ α hpair hvan k

/-! ### 2. Arbitrary Open Subsets of `ℝ^d` and of Any Hausdorff `d`-Manifold -/

private def ratPt {d : ℕ} (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (q i : ℝ)

private lemma exists_ratBall_in_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)} (hxU : x ∈ U) :
    ∃ (q : Fin d → ℚ) (r : ℚ), 0 < (r : ℝ) ∧ x ∈ Metric.ball (ratPt q) (r : ℝ) ∧
      Metric.ball (ratPt q) (r : ℝ) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hq : ∀ i : Fin d, ∃ q : ℚ, |(q : ℝ) - x.ofLp i| < ε / (4 * (d + 1 : ℝ)) := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.ofLp i - ε / (4 * (d + 1 : ℝ)) <
        x.ofLp i + ε / (4 * (d + 1 : ℝ)) by
      have : 0 < ε / (4 * (d + 1 : ℝ)) := div_pos hε (by positivity); linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hdist : dist (ratPt q) x < ε / 4 := by
    rw [dist_eq_norm]
    have hsq : ‖ratPt q - x‖ ^ 2 < (ε / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin d, ‖(ratPt q - x).ofLp i‖ ^ 2 ≤ (ε / (4 * (d + 1 : ℝ))) ^ 2 := fun i ↦ by
        have hlt : ‖(ratPt q - x).ofLp i‖ < ε / (4 * (d + 1 : ℝ)) := by
          simpa [ratPt, Real.norm_eq_abs] using hq i
        exact sq_le_sq' (by linarith [norm_nonneg ((ratPt q - x).ofLp i)]) hlt.le
      have hsum : (∑ i : Fin d, ‖(ratPt q - x).ofLp i‖ ^ 2) ≤ (d : ℝ) * (ε / (4 * (d + 1 : ℝ))) ^ 2 := by
        calc _ ≤ ∑ _i : Fin d, (ε / (4 * (d + 1 : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = _ := by simp
      have hlt2 : (d : ℝ) * (ε / (4 * (d + 1 : ℝ))) ^ 2 < (ε / 4) ^ 2 := by
        have h1 : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
        have h2 : 0 < (ε / (4 * (d + 1 : ℝ))) ^ 2 := sq_pos_of_pos (div_pos hε (by positivity))
        have h3 : ((d : ℝ) + 1) ^ 2 * (ε / (4 * (d + 1 : ℝ))) ^ 2 = (ε / 4) ^ 2 := by field_simp
        nlinarith
      exact lt_of_le_of_lt hsum hlt2
    nlinarith [norm_nonneg (ratPt q - x)]
  refine ⟨q, r, by linarith, by rw [Metric.mem_ball, dist_comm]; linarith, fun z hz ↦ hball ?_⟩
  rw [Metric.mem_ball] at hz ⊢
  exact lt_of_le_of_lt (dist_triangle z (ratPt q) x) (by linarith)

/-- **Poincaré Duality on All Open Subsets of `ℝ^d`:** Every open `U ⊆ ℝ^d` is an increasing
countable union of finite unions of rational open balls, so `dualityMap` is bijective for every
open `U ⊆ ℝ^d` and every `k : ℕ`. -/
theorem dualityMap_euclideanOpen_bijective {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (k : ℕ) :
    Function.Bijective (dualityMap (manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))) U hU k) := by
  classical
  let O := manifoldOrientationSystem d (EuclideanSpace ℝ (Fin d))
  by_cases hne : U.Nonempty
  · let RatBall := {p : (Fin d → ℚ) × ℚ // 0 < (p.2 : ℝ) ∧ Metric.ball (ratPt p.1) (p.2 : ℝ) ⊆ U}
    have hRB_ne : Nonempty RatBall := by
      obtain ⟨x, hxU⟩ := hne
      obtain ⟨q, r, hr, _, hsub⟩ := exists_ratBall_in_open hU hxU
      exact ⟨⟨(q, r), hr, hsub⟩⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat RatBall
    let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ Metric.ball (ratPt (f i).1.1) ((f i).1.2 : ℝ)
    let W : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ ⋃ i ∈ Finset.range n, B i
    have hW_open : ∀ n, IsOpen (W n) := fun n ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hW_mono : Monotone W := fun m n hmn x hx ↦ by
      obtain ⟨i, hi, hxB⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_biUnion (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn)) hxB
    have hW_eq : (⋃ n, W n) = U := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.iUnion₂_subset fun i _ ↦ (f i).2.2) fun x hxU ↦ ?_
      obtain ⟨q, r, hr, hxB, hsub⟩ := exists_ratBall_in_open hU hxU
      obtain ⟨i, hi⟩ := hf ⟨(q, r), hr, hsub⟩
      refine Set.mem_iUnion.mpr ⟨i + 1, Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self i)) ?_⟩
      change x ∈ Metric.ball (ratPt (f i).1.1) ((f i).1.2 : ℝ); rwa [hi]
    have hW_bij : ∀ n m, Function.Bijective (dualityMap O (W n) (hW_open n) m) := fun n m ↦
      dualityMap_biUnion_bijective O (fun U₁ U₂ h₁ h₂ ↦ ⟨mvDualityDataOfLocallyCompact O U₁ U₂ h₁ h₂⟩)
        (Finset.range n).card (Finset.range n) rfl B (fun _ _ ↦ Metric.isOpen_ball) (fun t _ _ j ↦ by
          have hOpenT : IsOpen (⋂ i ∈ t, B i) := t.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball
          by_cases hneT : (⋂ i ∈ t, B i).Nonempty
          · have hConvT : Convex ℝ (⋂ i ∈ t, B i) :=
              convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_ball _ _
            exact dualityMap_euclideanConvexOpen_bijective hOpenT hConvT hneT j
          · rw [Set.not_nonempty_iff_eq_empty] at hneT
            exact dualityMap_bijective_of_eq O hneT.symm isOpen_empty hOpenT (dualityMap_empty_bijective O j)) m
    exact dualityMap_bijective_of_eq O hW_eq (isOpen_iUnion hW_open) hU
      (dualityMap_iUnion_bijective O hW_open hW_mono k fun n ↦ hW_bij n k)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact dualityMap_bijective_of_eq O hne.symm isOpen_empty hU (dualityMap_empty_bijective O k)

/-- **Unconditional Open-Manifold Poincaré Duality:** On ANY Hausdorff topological `d`-manifold
`M` (compact or noncompact), `dualityMap (manifoldOrientationSystem d M) U hU k` is bijective for
every open subset `U ⊆ M` and every `k : ℕ`. -/
theorem manifold_dualityMap_bijective {d : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {U : Set M} (hU : IsOpen U) (k : ℕ) :
    Function.Bijective (dualityMap (manifoldOrientationSystem d M) U hU k) := by
  classical
  let _ : LocallyCompactSpace M := manifoldLocallyCompactSpace (d := d) M
  let O := manifoldOrientationSystem d M
  have hChart : ∀ (W : Set M) (hW : IsOpen W) (x : M)
      (hWe : W ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source) (m : ℕ),
      Function.Bijective (dualityMap O W hW m) := by
    intro W hW x hWe m
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x
    have heW : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW hWe
    let φ : ↥W ≃ₜ ↥(e '' W) :=
      { toFun := fun w ↦ ⟨e w.1, ⟨w.1, w.2, rfl⟩⟩
        invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨w, hw, hwy⟩ := y.2; rw [← hwy, e.left_inv (hWe hw)]; exact hw⟩
        left_inv := fun w ↦ Subtype.ext (e.left_inv (hWe w.2))
        right_inv := fun y ↦ Subtype.ext (by dsimp only; obtain ⟨w, hw, hwy⟩ := y.2; rw [← hwy, e.right_inv (e.map_source (hWe hw))])
        continuous_toFun := ((e.continuousOn.mono hWe).comp_continuous continuous_subtype_val
          fun w ↦ w.2).subtype_mk _
        continuous_invFun := ((e.continuousOn_symm.mono (by
          rintro _ ⟨w, hw, rfl⟩; exact e.map_source (hWe hw))).comp_continuous continuous_subtype_val
          fun y ↦ y.2).subtype_mk fun y ↦ by
            dsimp only [Function.comp_apply]
            obtain ⟨w, hw, hwy⟩ := y.2; rw [← hwy, e.left_inv (hWe hw)]; exact hw }
    exact dualityMap_bijective_of_openHomeomorph hW heW φ m (dualityMap_euclideanOpen_bijective heW m)
  let ChartOpen := {W : Set M // IsOpen W ∧ W ⊆ U ∧ ∃ x : M, W ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source}
  let Fam : Finset ChartOpen → Set M := fun s ↦ ⋃ W ∈ s, W.1
  have hFam_open : ∀ s, IsOpen (Fam s) := fun s ↦ isOpen_biUnion fun W _ ↦ W.2.1
  have hFam_dir : Directed (· ⊆ ·) Fam := fun s₁ s₂ ↦ ⟨s₁ ∪ s₂,
    Set.iUnion₂_subset fun W hW ↦ Set.subset_biUnion_of_mem (Finset.mem_union_left s₂ hW),
    Set.iUnion₂_subset fun W hW ↦ Set.subset_biUnion_of_mem (Finset.mem_union_right s₁ hW)⟩
  have hFam_eq : (⋃ s : Finset ChartOpen, Fam s) = U := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.iUnion₂_subset fun W _ ↦ W.2.2.1) fun x hxU ↦ ?_
    let Wx : ChartOpen := ⟨U ∩ (chartAt (EuclideanSpace ℝ (Fin d)) x).source,
      hU.inter (chartAt _ x).open_source, Set.inter_subset_left, ⟨x, Set.inter_subset_right⟩⟩
    exact Set.mem_iUnion.mpr ⟨{Wx}, Set.mem_biUnion (Finset.mem_singleton_self Wx) ⟨hxU, mem_chart_source _ x⟩⟩
  have hFam_bij : ∀ s, Function.Bijective (dualityMap O (Fam s) (hFam_open s) k) := fun s ↦
    dualityMap_biUnion_bijective O (fun U₁ U₂ h₁ h₂ ↦ ⟨mvDualityDataOfLocallyCompact O U₁ U₂ h₁ h₂⟩)
      s.card s rfl (fun W ↦ W.1) (fun W _ ↦ W.2.1) (fun t _ htne m ↦ by
        obtain ⟨W₀, hW₀⟩ := htne
        obtain ⟨x, hx⟩ := W₀.2.2.2
        exact hChart (⋂ W ∈ t, W.1) (t.finite_toSet.isOpen_biInter fun W _ ↦ W.2.1) x
          ((Set.biInter_subset_of_mem hW₀).trans hx) m) k
  exact dualityMap_bijective_of_eq O hFam_eq (isOpen_iUnion hFam_open) hU
    (dualityMap_directedUnion_bijective O hFam_open hFam_dir k hFam_bij)

/-! ### 3. Unconditional Closed-Manifold Poincaré Duality and Real-Manifold Witnesses -/

/-- **Unconditional Mod-2 Poincaré Duality Isomorphism (`H^k(M; 𝔽₂) ≃ₗ H_{d - k}(M; 𝔽₂)`):**
on every compact Hausdorff `d`-manifold `M` and `k ≤ d`, with zero duality hypotheses. -/
def closedManifold_poincareDualityEquiv {d : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] {k : ℕ} (hk : k ≤ d) :
    (SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M)) ≃ₗ[ZMod 2]
      Mod2Homology M (d - k) :=
  (topCohomologyEquivSingular M k).symm.trans <|
    (poincareDualityEquiv (manifoldOrientationSystem d M)
      (fun m ↦ manifold_dualityMap_bijective M isOpen_univ m) hk).trans
      (topHomologyEquivMod2 M (d - k))

private lemma kronecker_cohomologyCast_eq {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (α : topCohomology X m) (z : topHomology X n) :
    Mod2CapProduct.homologyKronecker (topSSet X) n (Mod2CapProduct.cohomologyCast (topSSet X) h α) z =
      Mod2CapProduct.homologyKronecker (topSSet X) m α (Mod2CapProduct.homologyCast (topSSet X) h.symm z) := by
  subst h; rfl

/-- **Unconditional Closed-Manifold Mod-2 Poincaré Duality:**
For every compact Hausdorff topological `d`-manifold `M` (including every closed smooth
`d`-manifold):
1. `H^k(M; 𝔽₂)` is finite-dimensional over `𝔽₂` in every degree `k`;
2. `H^k(M; 𝔽₂) ≃ₗ[𝔽₂] H_{d - k}(M; 𝔽₂)` for every `k ≤ d`;
3. The mod-2 cup-product pairing `(x, y) ↦ ⟨x ⌣ y, [M]⟩` is nondegenerate for every `k ≤ d`. -/
theorem closedManifold_poincare_duality_mod2 (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    (∀ k : ℕ, Module.Finite (ZMod 2)
      ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M)))) ∧
    (∀ (k : ℕ) (_hk : k ≤ d), Nonempty
      ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M)) ≃ₗ[ZMod 2]
        Mod2Homology M (d - k))) ∧
    (∀ (k : ℕ) (hk : k ≤ d)
      (x : (SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M))),
      (∀ y : (SingularCohomology.mod2SingularCohomology (d - k)).obj (op (TopCat.of M)),
        singularKroneckerEval M d
          (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y))
          (manifoldFundamentalClass d M) = 0) → x = 0) := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ⟨closedManifold_poincareDualityEquiv M hk⟩, fun k hk x hx ↦ ?_⟩
  · by_cases hk : k ≤ d
    · have := manifold_homology_finite d (M := M) (d - k)
      exact Module.Finite.equiv (closedManifold_poincareDualityEquiv M hk).symm
    · have hsub : Subsingleton ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M))) :=
        (topCohomologyEquivSingular M k).toEquiv.subsingleton_congr.mp
          (poincareDuality_above_dim (manifoldOrientationSystem d M)
            (fun m ↦ manifold_dualityMap_bijective M isOpen_univ m) (by omega))
      exact ⟨⟨∅, eq_top_iff.mpr fun x _ ↦ by rw [hsub.elim x 0]; exact Submodule.zero_mem _⟩⟩
  · apply (topCohomologyEquivSingular M k).symm.injective
    rw [map_zero]
    refine poincare_duality_cup_nondeg (manifoldOrientationSystem d M)
      (fun m ↦ manifold_dualityMap_bijective M isOpen_univ m) hk
      ((topCohomologyEquivSingular M k).symm x) fun y ↦ ?_
    have hxy := hx (topCohomologyEquivSingular M (d - k) y)
    dsimp only [singularKroneckerEval] at hxy
    rw [← topHomologyEquivMod2_globalFundClass M, LinearEquiv.symm_apply_apply] at hxy
    have hcup : (topCohomologyEquivSingular M d).symm
        (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x (topCohomologyEquivSingular M (d - k) y))) =
        Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hk)
          (Mod2CapProduct.cup (topSSet M) ((topCohomologyEquivSingular M k).symm x) y) := by
      apply (topCohomologyEquivSingular M d).injective
      rw [LinearEquiv.apply_symm_apply, topCohomologyEquivSingular_cast,
        topCohomologyEquivSingular_cup, LinearEquiv.apply_symm_apply]
    rw [hcup, kronecker_cohomologyCast_eq] at hxy
    exact hxy

/-- Statement of unconditional mod-2 Poincaré duality on a compact Hausdorff `d`-manifold `M`:
finite-dimensionality, linear equivalence `H^k(M; 𝔽₂) ≃ₗ H_{d - k}(M; 𝔽₂)` for `k ≤ d`, and
cup-product nondegeneracy against `[M] = manifoldFundamentalClass d M`. -/
def ClosedManifoldPoincareDualityMod2 (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] : Prop :=
  (∀ k : ℕ, Module.Finite (ZMod 2)
    ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M)))) ∧
  (∀ (k : ℕ) (_hk : k ≤ d), Nonempty
    ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M)) ≃ₗ[ZMod 2]
      Mod2Homology M (d - k))) ∧
  (∀ (k : ℕ) (hk : k ≤ d)
    (x : (SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of M))),
    (∀ y : (SingularCohomology.mod2SingularCohomology (d - k)).obj (op (TopCat.of M)),
      singularKroneckerEval M d
        (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y))
        (manifoldFundamentalClass d M) = 0) → x = 0)

/-- Concrete non-vacuous witness: unconditional mod-2 Poincaré duality on `ℝP²`. -/
theorem realProj2_poincare_duality_mod2 :
    ClosedManifoldPoincareDualityMod2 2 (RealProjManifold 2) :=
  closedManifold_poincare_duality_mod2 2 (RealProjManifold 2)

/-- Concrete non-vacuous witness: unconditional mod-2 Poincaré duality on `S^n` for every `n : ℕ`. -/
theorem smoothSphere_poincare_duality_mod2 (n : ℕ) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    ClosedManifoldPoincareDualityMod2 n (SmoothSphere n) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  closedManifold_poincare_duality_mod2 n (SmoothSphere n)

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
