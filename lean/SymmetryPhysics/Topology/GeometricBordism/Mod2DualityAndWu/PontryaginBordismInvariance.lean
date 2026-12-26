/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.BoundaryManifoldLefschetzDuality
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SmoothWuAndStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.UncollaredBordismEquiv

/-!
# Pontryagin's Theorem and Bordism Invariance of Stiefel–Whitney Numbers

Combining unconditional closed-manifold mod-2 Poincaré duality
(`ClosedManifoldPoincareDuality`, `SmoothWuAndStiefelWhitney`), unconditional compact
manifold-with-boundary mod-2 Lefschetz duality (`BoundaryManifoldLefschetzDuality`), disjoint-union
additivity (`BordismDisjointUnion`), and the simplicial–singular bridge (`SWModelBridge`), this
module proves:

1. **Homeomorphism invariance** of `manifoldFundamentalClass`, `globalFundClass`, and `swNumber`
   (`homologyMap_manifoldFundamentalClass_of_homeomorph`,
   `topHomologyMap_globalFundClass_of_homeomorph`, `swNumber_of_homeomorph`).
2. **Disjoint-union additivity and empty-manifold vanishing** (`manifoldFundamentalClass_sum`,
   `globalFundClass_sum`, `swNumber_sum`, `swNumber_empty`).
3. **Pontryagin's theorem** (`pontryagin_sw_numbers_vanish_of_nullbordant`,
   `pontryagin_sw_numbers_vanish_of_uncollared_nullbordant`): every Stiefel–Whitney number of a
   null-bordant closed smooth `d`-manifold (collared or uncollared) vanishes.
4. **Bordism invariance and group homomorphisms** (`swNumber_eq_of_smoothBordism`,
   `swNumber_eq_of_uncollaredSmoothBordism`, `swNumberHom`, `uncollaredSwNumberHom`): each
   partition `I` of `d` defines an additive homomorphism `𝔑_d(pt) →+ ZMod 2` (and
   `UncollaredBordismGroup d PUnit →+ ZMod 2`), witnessed non-vacuously on a single point
   (`swNumberHom_point_eq_one`).

Throughout this module, `swNumber d M I` denotes the **Wu-formula** Stiefel–Whitney number
`⟨∏_{i ∈ I} w_i(M), [M]⟩` where `w_n = ∑_{i=0}^n Sq^i (v_{n - i})`; Wu's theorem equating these
classes with the tangent-bundle Stiefel–Whitney classes `bundleSWClass (TM)` is proved in
`WuTheoremTangentBundle.lean` (`wu_theorem_tangentBundle`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff CategoryTheory Opposite
open scoped Classical BigOperators
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SWModelBridge
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Homeomorphism Invariance of Fundamental Classes and Stiefel–Whitney Numbers -/

section HomeomorphismInvariance

private def homeoCont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    C(X, Y) :=
  ⟨e, e.continuous⟩

private lemma localHomologyMap_comp_homologyMap_homeo {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (y : Y) (d : ℕ)
    (μ : Mod2Homology X d) :
    localHomologyMap Y y d (Mod2RelativeHomology.homologyMap (homeoCont e) d μ) =
      relHomologyEquivOfPairHomeomorph (A := ({e.symm y}ᶜ : Set X)) (B := ({y}ᶜ : Set Y)) e
        (fun u ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact not_congr
            ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩)
        d (localHomologyMap X (e.symm y) d μ) := by
  obtain ⟨z, rfl⟩ := homologyMk_surjective X d μ
  rfl

/-- Homeomorphism invariance of the canonical mod-2 fundamental class `manifoldFundamentalClass`. -/
theorem homologyMap_manifoldFundamentalClass_of_homeomorph {d : ℕ}
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [CompactSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [CompactSpace M₂]
    (e : M₁ ≃ₜ M₂) :
    Mod2RelativeHomology.homologyMap (homeoCont e) d (manifoldFundamentalClass d M₁) =
      manifoldFundamentalClass d M₂ := by
  refine manifoldFundamentalClass_unique fun y ↦ ?_
  rw [localHomologyMap_comp_homologyMap_homeo]
  intro h0
  exact localHomologyMap_manifoldFundamentalClass_ne_zero (d := d) (M := M₁) (e.symm y)
    ((relHomologyEquivOfPairHomeomorph (A := ({e.symm y}ᶜ : Set M₁)) (B := ({y}ᶜ : Set M₂)) e
      (fun u ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact not_congr
          ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩)
      d).injective (h0.trans (map_zero _).symm))

/-- Homeomorphism invariance of `globalFundClass (manifoldOrientationSystem d M)`. -/
theorem topHomologyMap_globalFundClass_of_homeomorph {d : ℕ}
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [CompactSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [CompactSpace M₂]
    (e : M₁ ≃ₜ M₂) :
    Mod2CapProduct.homologyMap (topSSetMap (homeoCont e)) d
        (globalFundClass (manifoldOrientationSystem d M₁)) =
      globalFundClass (manifoldOrientationSystem d M₂) := by
  apply (topHomologyEquivMod2 M₂ d).injective
  rw [topHomologyEquivMod2_natural, topHomologyEquivMod2_globalFundClass M₁,
    topHomologyEquivMod2_globalFundClass M₂]
  exact homologyMap_manifoldFundamentalClass_of_homeomorph e

private lemma cohomologyMap_topSSet_homeo_cancel {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (k : ℕ)
    (x : topCohomology X k) :
    cohomologyMap (topSSetMap (homeoCont e)) k
      (cohomologyMap (topSSetMap (homeoCont e.symm)) k x) = x := by
  have hcomp : topSSetMap (homeoCont e) ≫ topSSetMap (homeoCont e.symm) = 𝟙 (topSSet X) := by
    rw [← TopCat.toSSet.map_comp (TopCat.ofHom (homeoCont e)) (TopCat.ofHom (homeoCont e.symm))]
    have heq : (homeoCont e.symm).comp (homeoCont e) = ContinuousMap.id X :=
      ContinuousMap.ext fun u ↦ e.symm_apply_apply u
    change topSSetMap ((homeoCont e.symm).comp (homeoCont e)) = _
    rw [heq]; exact TopCat.toSSet.map_id (TopCat.of X)
  refine Quotient.inductionOn' x fun α ↦ ?_
  change cohomologyMk (topSSet X) k _ = cohomologyMk (topSSet X) k α
  congr 1; apply Subtype.ext
  change cochainMap (topSSetMap (homeoCont e) ≫ topSSetMap (homeoCont e.symm)) k α.1 = α.1
  rw [hcomp]; rfl

private lemma isWuClass_manifold (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    {k : ℕ} (hk : k ≤ d) :
    PontryaginBordism.IsWuClass (topSSet M) hk
      (globalFundClass (manifoldOrientationSystem d M))
      ((PoincareDuality.topCohomologyEquivSingular M k).symm (wuClass d M k)) := by
  intro y
  rw [← evalOfTopHomology_equiv M d, ← evalOfTopHomology_equiv M d,
    ← manifoldEval_eq_evalOfTopHomology d M,
    PoincareDuality.topCohomologyEquivSingular_cast,
    PoincareDuality.topCohomologyEquivSingular_cast,
    PoincareDuality.topCohomologyEquivSingular_cup,
    SWModelBridge.topCohomologyEquivSingular_ssetSq,
    LinearEquiv.apply_symm_apply]
  exact wuClass_spec d M hk (PoincareDuality.topCohomologyEquivSingular M (d - k) y)

private lemma wuClass_unique_of_isWuClass (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    {k : ℕ} (hk : k ≤ d) (u : topCohomology M k)
    (hu : PontryaginBordism.IsWuClass (topSSet M) hk
      (globalFundClass (manifoldOrientationSystem d M)) u) :
    u = (PoincareDuality.topCohomologyEquivSingular M k).symm (wuClass d M k) := by
  apply (PoincareDuality.topCohomologyEquivSingular M k).injective
  rw [LinearEquiv.apply_symm_apply]
  refine wuClass_unique d M hk fun y ↦ ?_
  obtain ⟨y', rfl⟩ := (PoincareDuality.topCohomologyEquivSingular M (d - k)).surjective y
  rw [manifoldEval_eq_evalOfTopHomology d M,
    ← PoincareDuality.topCohomologyEquivSingular_cup,
    ← PoincareDuality.topCohomologyEquivSingular_cast,
    ← SWModelBridge.topCohomologyEquivSingular_ssetSq,
    ← PoincareDuality.topCohomologyEquivSingular_cast,
    evalOfTopHomology_equiv, evalOfTopHomology_equiv]
  exact hu y'

/-- Homeomorphism invariance of Wu-formula Stiefel–Whitney numbers `swNumber d M I` for any
homeomorphism `e : M₁ ≃ₜ M₂` between compact Hausdorff `d`-manifolds. -/
theorem swNumber_of_homeomorph {d : ℕ}
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [CompactSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [CompactSpace M₂]
    (e : M₁ ≃ₜ M₂) (I : List ℕ) (hI : I.sum = d) :
    swNumber d M₁ I = swNumber d M₂ I := by
  let f := topSSetMap (homeoCont e)
  let μ₁ := globalFundClass (manifoldOrientationSystem d M₁)
  let μ₂ := globalFundClass (manifoldOrientationSystem d M₂)
  let v₁ : ∀ k, topCohomology M₁ k := fun k ↦
    (PoincareDuality.topCohomologyEquivSingular M₁ k).symm (wuClass d M₁ k)
  let v₂ : ∀ k, topCohomology M₂ k := fun k ↦
    (PoincareDuality.topCohomologyEquivSingular M₂ k).symm (wuClass d M₂ k)
  have hμ : Mod2CapProduct.homologyMap f d μ₁ = μ₂ :=
    topHomologyMap_globalFundClass_of_homeomorph e
  have hv : ∀ k, cohomologyMap f k (v₂ k) = v₁ k := fun k ↦ by
    by_cases hk : k ≤ d
    · refine wuClass_unique_of_isWuClass d M₁ hk (cohomologyMap f k (v₂ k)) fun y ↦ ?_
      let y₂ := cohomologyMap (topSSetMap (homeoCont e.symm)) (d - k) y
      have hy : cohomologyMap f (d - k) y₂ = y := cohomologyMap_topSSet_homeo_cancel e (d - k) y
      calc homologyKronecker (topSSet M₁) d
            (Mod2CapProduct.cohomologyCast (topSSet M₁) (Nat.add_sub_of_le hk)
              (Mod2CapProduct.cup (topSSet M₁) (cohomologyMap f k (v₂ k)) y)) μ₁
          = homologyKronecker (topSSet M₁) d
              (cohomologyMap f d (Mod2CapProduct.cohomologyCast (topSSet M₂) (Nat.add_sub_of_le hk)
                (Mod2CapProduct.cup (topSSet M₂) (v₂ k) y₂))) μ₁ := by
            rw [PontryaginBordism.cohomologyMap_cast, cohomologyMap_cup, hy]
        _ = homologyKronecker (topSSet M₂) d
              (Mod2CapProduct.cohomologyCast (topSSet M₂) (Nat.add_sub_of_le hk)
                (Mod2CapProduct.cup (topSSet M₂) (v₂ k) y₂)) μ₂ := by
            rw [← hμ, PontryaginBordism.homologyKronecker_homologyMap]
        _ = homologyKronecker (topSSet M₂) d
              (Mod2CapProduct.cohomologyCast (topSSet M₂) (Nat.sub_add_cancel hk)
                (SteenrodCupI.ssetSq (topSSet M₂) (d - k) k y₂)) μ₂ :=
            isWuClass_manifold d M₂ hk y₂
        _ = homologyKronecker (topSSet M₁) d
              (cohomologyMap f d (Mod2CapProduct.cohomologyCast (topSSet M₂) (Nat.sub_add_cancel hk)
                (SteenrodCupI.ssetSq (topSSet M₂) (d - k) k y₂))) μ₁ := by
            rw [← hμ, PontryaginBordism.homologyKronecker_homologyMap]
        _ = homologyKronecker (topSSet M₁) d
              (Mod2CapProduct.cohomologyCast (topSSet M₁) (Nat.sub_add_cancel hk)
                (SteenrodCupI.ssetSq (topSSet M₁) (d - k) k y)) μ₁ := by
            rw [PontryaginBordism.cohomologyMap_cast, SteenrodCupI.cohomologyMap_ssetSq, hy]
    · have hgt : d < 2 * k := by omega
      simp only [v₁, v₂, wuClass_of_two_mul_gt d M₁ hgt, wuClass_of_two_mul_gt d M₂ hgt, map_zero]
  rw [← swNumber_eq_pontryagin d M₁ I hI, ← swNumber_eq_pontryagin d M₂ I hI]
  change homologyKronecker (topSSet M₁) d
      (Mod2CapProduct.cohomologyCast (topSSet M₁) hI
        (PontryaginBordism.swProdOfWu (topSSet M₁) v₁ I)) μ₁ =
    homologyKronecker (topSSet M₂) d
      (Mod2CapProduct.cohomologyCast (topSSet M₂) hI
        (PontryaginBordism.swProdOfWu (topSSet M₂) v₂ I)) μ₂
  rw [← PontryaginBordism.swProdOfWu_natural f v₁ v₂ hv I,
    ← PontryaginBordism.cohomologyMap_cast f hI,
    ← PontryaginBordism.homologyKronecker_homologyMap, hμ]

end HomeomorphismInvariance

/-! ### 2. Disjoint-Union Additivity and Empty-Manifold Vanishing -/

section DisjointUnionAdditivity

private lemma localHomologyMap_eq_zero_of_notMem_range {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (y : Y)
    (hy : y ∉ Set.range f) (d : ℕ) (μ : Mod2Homology X d) :
    localHomologyMap Y y d (Mod2RelativeHomology.homologyMap f d μ) = 0 := by
  let g : C(X, ↥(({y}ᶜ : Set Y))) :=
    ⟨fun x ↦ ⟨f x, fun h ↦ hy ⟨x, Set.mem_singleton_iff.mp h⟩⟩, f.continuous.subtype_mk _⟩
  have hfac : f = (subspaceInclusion ({y}ᶜ : Set Y)).comp g := rfl
  change quotHomologyMap Y ({y}ᶜ : Set Y) d (Mod2RelativeHomology.homologyMap f d μ) = 0
  rw [hfac, Mod2RelativeHomology.homologyMap_comp, LinearMap.comp_apply]
  have hmem : inclHomologyMap Y ({y}ᶜ : Set Y) d (Mod2RelativeHomology.homologyMap g d μ) ∈
      LinearMap.ker (quotHomologyMap Y ({y}ᶜ : Set Y) d) := by
    rw [← exact_incl_quot_homology]
    exact ⟨Mod2RelativeHomology.homologyMap g d μ, rfl⟩
  exact LinearMap.mem_ker.mp hmem

private lemma localHomologyMap_of_isOpenEmbedding_ne_zero {X Y : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : C(X, Y)) (hf : Topology.IsOpenEmbedding f) (x : X) (d : ℕ)
    {μ : Mod2Homology X d} (hμ : localHomologyMap X x d μ ≠ 0) :
    localHomologyMap Y (f x) d (Mod2RelativeHomology.homologyMap f d μ) ≠ 0 := by
  let S : Set Y := Set.range f
  have hS : IsOpen S := hf.isOpen_range
  have hExc : Sᶜ ⊆ interior ({f x}ᶜ : Set Y) := by
    rw [isOpen_compl_singleton.interior_eq]
    intro z hz hEq
    exact hz (Set.mem_singleton_iff.mp hEq ▸ ⟨x, rfl⟩)
  let eExc := mod2RelHomology_excision_open hS hExc d
  let φ : X ≃ₜ ↥S :=
    { toFun := fun u ↦ ⟨f u, ⟨u, rfl⟩⟩
      invFun := fun s ↦ Classical.choose s.2
      left_inv := fun u ↦ hf.injective (Classical.choose_spec (⟨u, rfl⟩ : f u ∈ S))
      right_inv := fun s ↦ Subtype.ext (Classical.choose_spec s.2)
      continuous_toFun := f.continuous.subtype_mk _
      continuous_invFun := by
        rw [hf.isInducing.continuous_iff]
        have hcomp : (f : X → Y) ∘ (fun s : ↥S ↦ Classical.choose s.2) = Subtype.val :=
          funext fun s ↦ Classical.choose_spec s.2
        rw [hcomp]; exact continuous_subtype_val }
  let eH := relHomologyEquivOfPairHomeomorph (A := ({x}ᶜ : Set X))
    (B := Subtype.val ⁻¹' ({f x}ᶜ : Set Y)) φ (fun u ↦ by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact not_congr ⟨fun h ↦ by rw [h]; rfl, fun h ↦ hf.injective h⟩) d
  have hcomm : localHomologyMap Y (f x) d (Mod2RelativeHomology.homologyMap f d μ) =
      eExc (eH (localHomologyMap X x d μ)) := by
    obtain ⟨z, rfl⟩ := homologyMk_surjective X d μ
    rw [mod2RelHomology_excision_open_apply]
    change relHomologyMk Y ({f x}ᶜ : Set Y) d _ = relHomologyMk Y ({f x}ᶜ : Set Y) d _
    congr 1; apply Subtype.ext
    change relChainMk Y ({f x}ᶜ : Set Y) d (Mod2RelativeHomology.chainMap f d z.1) =
      relChainMk Y ({f x}ᶜ : Set Y) d
        (Mod2RelativeHomology.chainMap (subspaceInclusion S) d
          (Mod2RelativeHomology.chainMap (homeoCont φ) d z.1))
    congr 1
    rw [← LinearMap.comp_apply, ← Mod2RelativeHomology.chainMap_comp]; rfl
  rw [hcomm]; intro h0
  exact hμ (eH.injective (eExc.injective (h0.trans (by simp))))

/-- Disjoint-union additivity of `manifoldFundamentalClass`: `[M₁ ⊕ M₂] = inl_* [M₁] + inr_* [M₂]`. -/
theorem manifoldFundamentalClass_sum {d : ℕ}
    (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [CompactSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [CompactSpace M₂] :
    manifoldFundamentalClass d (M₁ ⊕ M₂) =
      Mod2RelativeHomology.homologyMap (PontryaginBordism.sumInl M₁ M₂) d
          (manifoldFundamentalClass d M₁) +
        Mod2RelativeHomology.homologyMap (PontryaginBordism.sumInr M₁ M₂) d
          (manifoldFundamentalClass d M₂) := by
  symm
  refine manifoldFundamentalClass_unique fun z ↦ ?_
  cases z with
  | inl x =>
    rw [map_add,
      localHomologyMap_eq_zero_of_notMem_range (PontryaginBordism.sumInr M₁ M₂) (Sum.inl x)
        (by rintro ⟨y, h⟩; exact Sum.inr_ne_inl h) d,
      add_zero]
    exact localHomologyMap_of_isOpenEmbedding_ne_zero (PontryaginBordism.sumInl M₁ M₂)
      Topology.IsOpenEmbedding.inl x d
      (localHomologyMap_manifoldFundamentalClass_ne_zero (d := d) (M := M₁) x)
  | inr y =>
    rw [map_add,
      localHomologyMap_eq_zero_of_notMem_range (PontryaginBordism.sumInl M₁ M₂) (Sum.inr y)
        (by rintro ⟨x, h⟩; exact Sum.inl_ne_inr h) d,
      zero_add]
    exact localHomologyMap_of_isOpenEmbedding_ne_zero (PontryaginBordism.sumInr M₁ M₂)
      Topology.IsOpenEmbedding.inr y d
      (localHomologyMap_manifoldFundamentalClass_ne_zero (d := d) (M := M₂) y)

/-- Disjoint-union additivity of `globalFundClass (manifoldOrientationSystem d _)`. -/
theorem globalFundClass_sum {d : ℕ}
    (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [CompactSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [CompactSpace M₂] :
    globalFundClass (manifoldOrientationSystem d (M₁ ⊕ M₂)) =
      PontryaginBordism.sumFundClass M₁ M₂
        (globalFundClass (manifoldOrientationSystem d M₁))
        (globalFundClass (manifoldOrientationSystem d M₂)) := by
  apply (topHomologyEquivMod2 (M₁ ⊕ M₂) d).injective
  rw [topHomologyEquivMod2_globalFundClass (M₁ ⊕ M₂), PontryaginBordism.sumFundClass, map_add,
    topHomologyEquivMod2_natural, topHomologyEquivMod2_natural,
    topHomologyEquivMod2_globalFundClass M₁, topHomologyEquivMod2_globalFundClass M₂]
  exact manifoldFundamentalClass_sum M₁ M₂

/-- **Disjoint-union additivity of Stiefel–Whitney numbers:**
`swNumber d (M₁ ⊕ M₂) I = swNumber d M₁ I + swNumber d M₂ I`. -/
theorem swNumber_sum {d : ℕ}
    (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [CompactSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [CompactSpace M₂]
    (I : List ℕ) (hI : I.sum = d) :
    swNumber d (M₁ ⊕ M₂) I = swNumber d M₁ I + swNumber d M₂ I := by
  let v₁ : ∀ k, topCohomology M₁ k := fun k ↦
    (PoincareDuality.topCohomologyEquivSingular M₁ k).symm (wuClass d M₁ k)
  let v₂ : ∀ k, topCohomology M₂ k := fun k ↦
    (PoincareDuality.topCohomologyEquivSingular M₂ k).symm (wuClass d M₂ k)
  let v₁₂ : ∀ k, topCohomology (M₁ ⊕ M₂) k := fun k ↦
    (PoincareDuality.topCohomologyEquivSingular (M₁ ⊕ M₂) k).symm (wuClass d (M₁ ⊕ M₂) k)
  have hv₁ : ∀ k, cohomologyMap (topSSetMap (PontryaginBordism.sumInl M₁ M₂)) k (v₁₂ k) = v₁ k :=
    fun k ↦ by
      by_cases hk : k ≤ d
      · refine wuClass_unique_of_isWuClass d M₁ hk _ ?_
        have hwu := isWuClass_manifold d (M₁ ⊕ M₂) hk
        rw [globalFundClass_sum M₁ M₂] at hwu
        exact PontryaginBordism.isWuClass_sum_fst M₁ M₂ hk _ _ (v₁₂ k) hwu
      · have hgt : d < 2 * k := by omega
        simp only [v₁, v₁₂, wuClass_of_two_mul_gt d M₁ hgt, wuClass_of_two_mul_gt d (M₁ ⊕ M₂) hgt,
          map_zero]
  have hv₂ : ∀ k, cohomologyMap (topSSetMap (PontryaginBordism.sumInr M₁ M₂)) k (v₁₂ k) = v₂ k :=
    fun k ↦ by
      by_cases hk : k ≤ d
      · refine wuClass_unique_of_isWuClass d M₂ hk _ ?_
        have hwu := isWuClass_manifold d (M₁ ⊕ M₂) hk
        rw [globalFundClass_sum M₁ M₂] at hwu
        exact PontryaginBordism.isWuClass_sum_snd M₁ M₂ hk _ _ (v₁₂ k) hwu
      · have hgt : d < 2 * k := by omega
        simp only [v₂, v₁₂, wuClass_of_two_mul_gt d M₂ hgt, wuClass_of_two_mul_gt d (M₁ ⊕ M₂) hgt,
          map_zero]
  rw [← swNumber_eq_pontryagin d (M₁ ⊕ M₂) I hI, ← swNumber_eq_pontryagin d M₁ I hI,
    ← swNumber_eq_pontryagin d M₂ I hI, globalFundClass_sum M₁ M₂]
  exact PontryaginBordism.swNumber_sum_add M₁ M₂ _ _ v₁₂ v₁ v₂ hv₁ hv₂ I hI

/-- The fundamental class of the empty manifold `PEmpty` is `0`. -/
theorem manifoldFundamentalClass_empty (d : ℕ) :
    manifoldFundamentalClass d PEmpty = 0 :=
  (manifoldFundamentalClass_unique fun x ↦ x.elim).symm

/-- Every Stiefel–Whitney number of the empty manifold `PEmpty` is `0`. -/
theorem swNumber_empty (d : ℕ) (I : List ℕ) (hI : I.sum = d) :
    swNumber d PEmpty I = 0 := by
  have hμ0 : globalFundClass (manifoldOrientationSystem d PEmpty) = 0 := by
    apply (topHomologyEquivMod2 PEmpty d).injective
    rw [topHomologyEquivMod2_globalFundClass PEmpty, map_zero]
    exact manifoldFundamentalClass_empty d
  rw [← swNumber_eq_pontryagin d PEmpty I hI, hμ0]
  unfold PontryaginBordism.swNumber
  exact map_zero _

end DisjointUnionAdditivity

/-! ### 3. Pontryagin's Theorem and Bordism Invariance -/

section PontryaginTheorem

private lemma swNumberOfDuality_congr_eval' (X : TopCat.{0}) (d : ℕ)
    {eval₁ eval₂ : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2}
    (heq : eval₁ = eval₂)
    (hFin₁ hFin₂ : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD₁ : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval₁ (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (hPD₂ : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval₂ (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) :
    swNumberOfDuality X d eval₁ hFin₁ hPD₁ I = swNumberOfDuality X d eval₂ hFin₂ hPD₂ I := by
  subst heq; rfl

/-- Every Wu-formula Stiefel–Whitney number of the boundary `∂B.W` of any `SmoothBordism` vanishes. -/
theorem swNumber_boundary_eq_zero {d : ℕ} {X : Type*} [TopologicalSpace X]
    {s t : HausdorffSingularManifold.{0} X (∞ : WithTop ℕ∞) (𝓡 d)}
    (B : SmoothBordism s t) (I : List ℕ) (hI : I.sum = d) :
    swNumber d ↥(((𝓡 d).prod (𝓡∂ 1)).boundary B.W) I = 0 := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary B.W
  let μB := globalFundClass (manifoldOrientationSystem d ↥bdy)
  let μW := smoothBordismFundRel B
  have hLD := smoothBordism_lefschetz_duality B
  have hμB_eq : (topHomologyEquivMod2 ↥bdy d).symm (manifoldFundamentalClass d ↥bdy) = μB := by
    rw [← topHomologyEquivMod2_globalFundClass ↥bdy, LinearEquiv.symm_apply_apply]
  have hμ : Mod2CapProduct.homologyMap (SWModelBridge.subspaceSubcomplexIso B.W bdy).hom d μB =
      Mod2CapProduct.boundaryConnect (topSSet B.W) (subspaceSubcomplex B.W bdy) d μW := by
    rw [← hμB_eq]; exact hLD.1
  have heq : manifoldEval d ↥bdy = evalOfTopHomology ↥bdy d μB :=
    manifoldEval_eq_evalOfTopHomology d ↥bdy
  have hPD_eval : ∀ (k : ℕ) (hk : k ≤ d)
      (x : (mod2SingularCohomology k).obj (op (TopCat.of ↥bdy))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of ↥bdy)),
        evalOfTopHomology ↥bdy d μB
          (SingularCohomology.cohomologyCast (TopCat.of ↥bdy) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y)) = 0) → x = 0 := by
    rw [← heq]; exact manifold_poincare_nondeg d ↥bdy
  rw [SmoothWuAndStiefelWhitney.swNumber,
    swNumberOfDuality_congr_eval' (TopCat.of ↥bdy) d heq _ _ _ hPD_eval I]
  exact swNumberOfDuality_vanish_of_lefschetz_subspace B.W bdy d μB μW hμ hLD.2.1
    (manifold_cohomology_finite_singular d ↥bdy) hPD_eval I hI

/-- **Bordism invariance of Stiefel–Whitney numbers (collared):** smoothly bordant closed
`d`-manifolds have identical Wu-formula Stiefel–Whitney numbers for every partition `I` of `d`. -/
theorem swNumber_eq_of_smoothBordism {d : ℕ} {X : Type*} [TopologicalSpace X]
    {s t : HausdorffSingularManifold.{0} X (∞ : WithTop ℕ∞) (𝓡 d)}
    (hB : Nonempty (SmoothBordism s t)) (I : List ℕ) (hI : I.sum = d) :
    swNumber d s.M I = swNumber d t.M I := by
  rcases hB with ⟨B⟩
  have hsum_zero : swNumber d s.M I + swNumber d t.M I = 0 := by
    rw [← swNumber_sum s.M t.M I hI,
      swNumber_of_homeomorph B.toUncollared.bdyDiffeo.toHomeomorph I hI]
    exact swNumber_boundary_eq_zero B I hI
  generalize ha : swNumber d s.M I = a at hsum_zero ⊢
  generalize hb : swNumber d t.M I = b at hsum_zero ⊢
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hsum_zero (by decide)
  · exact absurd hsum_zero (by decide)
  · rfl

/-- **Bordism invariance of Stiefel–Whitney numbers (uncollared):** uncollared-bordant closed
`d`-manifolds have identical Wu-formula Stiefel–Whitney numbers for every partition `I` of `d`. -/
theorem swNumber_eq_of_uncollaredSmoothBordism {d : ℕ} {X : Type*} [TopologicalSpace X]
    {s t : HausdorffSingularManifold.{0} X (∞ : WithTop ℕ∞) (𝓡 d)}
    (hU : Nonempty (UncollaredSmoothBordism s t)) (I : List ℕ) (hI : I.sum = d) :
    swNumber d s.M I = swNumber d t.M I :=
  let ⟨U⟩ := hU
  swNumber_eq_of_smoothBordism U.exists_smoothBordism I hI

/-- **Pontryagin's Theorem (Collared Null-Bordant Vanishing):** if a closed smooth `d`-manifold
`s` is null-bordant via a `SmoothBordism`, then every Wu-formula Stiefel–Whitney number
`swNumber d s.M I` (`I.sum = d`) vanishes. -/
theorem pontryagin_sw_numbers_vanish_of_nullbordant
    (d : ℕ)
    (s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 d))
    (hB : Nonempty (SmoothBordism s (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 d))))
    (I : List ℕ) (hI : I.sum = d) :
    swNumber d s.M I = 0 :=
  (swNumber_eq_of_smoothBordism hB I hI).trans (swNumber_empty d I hI)

/-- **Pontryagin's Theorem (Uncollared Null-Bordant Vanishing):** if a closed smooth `d`-manifold
`s` bounds any compact Hausdorff smooth `(d + 1)`-manifold with boundary (with no collar assumed
in the data), then every Wu-formula Stiefel–Whitney number `swNumber d s.M I` (`I.sum = d`)
vanishes. -/
theorem pontryagin_sw_numbers_vanish_of_uncollared_nullbordant
    (d : ℕ)
    (s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 d))
    (hU : Nonempty (UncollaredSmoothBordism s (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 d))))
    (I : List ℕ) (hI : I.sum = d) :
    swNumber d s.M I = 0 :=
  let ⟨U⟩ := hU
  pontryagin_sw_numbers_vanish_of_nullbordant d s U.exists_smoothBordism I hI

/-! ### 4. Group Homomorphisms on `UnorientedBordismGroup` and `UncollaredBordismGroup` -/

/-- Additive group homomorphism `𝔑_d(pt) →+ ZMod 2` induced by the Wu-formula Stiefel–Whitney
number `swNumber d · I` for a partition `I` of `d`. -/
def swNumberHom (d : ℕ) (I : List ℕ) (hI : I.sum = d) :
    UnorientedBordismGroup d PUnit →+ ZMod 2 where
  toFun := Quotient.lift (fun s ↦ swNumber d s.M I) fun _ _ hB ↦
    swNumber_eq_of_smoothBordism hB I hI
  map_zero' := swNumber_empty d I hI
  map_add' a b := Quotient.inductionOn₂' a b fun s t ↦ swNumber_sum s.M t.M I hI

@[simp]
theorem swNumberHom_mk (d : ℕ) (I : List ℕ) (hI : I.sum = d)
    (s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 d)) :
    swNumberHom d I hI (UnorientedBordismGroupK.mk s) = swNumber d s.M I :=
  rfl

/-- Additive group homomorphism `UncollaredBordismGroup d PUnit →+ ZMod 2` induced by the
Wu-formula Stiefel–Whitney number `swNumber d · I` for a partition `I` of `d`. -/
def uncollaredSwNumberHom (d : ℕ) (I : List ℕ) (hI : I.sum = d) :
    UncollaredBordismGroup d PUnit →+ ZMod 2 :=
  (swNumberHom d I hI).comp (uncollaredBordismEquiv d PUnit).toAddMonoidHom

@[simp]
theorem uncollaredSwNumberHom_mk (d : ℕ) (I : List ℕ) (hI : I.sum = d)
    (s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 d)) :
    uncollaredSwNumberHom d I hI (UncollaredBordismGroup.mk s) = swNumber d s.M I :=
  rfl

/-- Concrete non-vacuous sanity check: `swNumberHom 0 [] rfl` evaluates to `1` on the single-point
`0`-manifold `pointSingularManifold`. -/
theorem swNumberHom_point_eq_one :
    swNumberHom 0 [] rfl (UnorientedBordismGroupK.mk pointSingularManifold) = 1 :=
  (@swNumber_of_homeomorph 0 Unit PUnit.{1}
    inferInstance inferInstance instChartedSpaceUnitZero inferInstance
    inferInstance inferInstance SmoothWuAndStiefelWhitney.instChartedSpacePUnitZero inferInstance
    (Homeomorph.refl Unit) [] rfl).trans punit_swNumber_nil

end PontryaginTheorem

end SymmetryPhysics.Topology.GeometricBordism
