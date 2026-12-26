/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2ExcisionMayerVietoris
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularCupProduct

/-!
# Natural Homology and Cohomology Model Bridges

This module constructs natural `ZMod 2`-linear equivalences connecting the mod-2 singular
(co)homology models used across the geometric bordism library:

1. **Homology bridges (`topHomologyEquivMod2`, `topRelHomologyEquivMod2`):** natural
   equivalences between `topHomology` / `topRelHomology` (`Mod2CapProduct`) and
   `Mod2Homology` / `Mod2RelHomology` (`Mod2RelativeHomology`), compatible with continuous
   pair maps and connecting homomorphisms (`topRelHomologyEquivMod2_boundaryConnect`).
2. **Cohomology, cup, and Kronecker bridges (`topRelCohomologyEquivMod2`,
   `topCohomologyEquivSingular`, `singularKroneckerEval`, `singularRelCup`):** natural
   equivalences intertwining Kronecker pairings and Alexander–Whitney cup products.
3. **Open-neighborhood excision on `topRelHomology` and `topRelCohomology`:**
   `topRelHomology_excision_open` and `topRelCohomology_excision_open`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

/-! ### 1. Algebraic Helpers and Chain/Subcomplex Bridge -/

/-- Canonical equivalence identifying `Mod2RelativeHomology.Mod2Chain X n` with
`Mod2CapProduct.Mod2Chain (topSSet X) n`. -/
abbrev mod2ChainToTop (X : Type) [TopologicalSpace X] (n : ℕ) :
    Mod2RelativeHomology.Mod2Chain X n ≃ₗ[ZMod 2] Mod2CapProduct.Mod2Chain (topSSet X) n :=
  Mod2RelativeHomology.mod2ChainEquivFinsupp X n

private def subtypeLinearEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (e : V ≃ₗ[ZMod 2] W)
    (P : Submodule (ZMod 2) V) (Q : Submodule (ZMod 2) W) (h : ∀ x, x ∈ P ↔ e x ∈ Q) :
    P ≃ₗ[ZMod 2] Q where
  toFun x := ⟨e x.1, (h x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (h _).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

lemma bijective_of_conj {A B C D : Type*} {f : A → B} {g : C → D}
    (e₁ : A ≃ C) (e₂ : B ≃ D) (h : ∀ a, e₂ (f a) = g (e₁ a)) (hg : Function.Bijective g) :
    Function.Bijective f :=
  ⟨fun _ _ hf ↦ e₁.injective (hg.1 (by rw [← h, ← h, hf])),
   fun b ↦ ⟨e₁.symm ((Equiv.ofBijective g hg).symm (e₂ b)), e₂.injective (by
     rw [h, e₁.apply_symm_apply]; exact (Equiv.ofBijective g hg).apply_symm_apply (e₂ b))⟩⟩

lemma mod2ChainToTop_boundary (X : Type) [TopologicalSpace X] (n : ℕ)
    (c : Mod2RelativeHomology.Mod2Chain X (n + 1)) :
    mod2ChainToTop X n (Mod2RelativeHomology.boundary X n c) =
      Mod2CapProduct.boundary (topSSet X) n (mod2ChainToTop X (n + 1) c) := by
  have h : (mod2ChainToTop X n).toLinearMap.comp (Mod2RelativeHomology.boundary X n) =
      (Mod2CapProduct.boundary (topSSet X) n).comp (mod2ChainToTop X (n + 1)).toLinearMap :=
    Mod2RelativeHomology.mod2Chain_lhom_ext fun σ ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Mod2RelativeHomology.boundary_simplexChain, map_sum,
        Mod2RelativeHomology.mod2ChainEquivFinsupp_simplexChain, Mod2CapProduct.boundary_single]
  exact LinearMap.congr_fun h c

lemma mod2ChainToTop_chainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : Mod2RelativeHomology.Mod2Chain X n) :
    mod2ChainToTop Y n (Mod2RelativeHomology.chainMap f n c) =
      Mod2CapProduct.chainMap (topSSetMap f) n (mod2ChainToTop X n c) :=
  Mod2RelativeHomology.mod2ChainEquivFinsupp_chainMap f n c

/-- Simplicial-set isomorphism identifying `topSSet ↥A` with `subspaceSubcomplex X A`. -/
def subspaceSSetIso (X : Type) [TopologicalSpace X] (A : Set X) :
    topSSet ↥A ≅ ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) where
  hom :=
    { app := fun m ↦ TypeCat.ofHom fun τ ↦
        ⟨(topSSetMap (Mod2RelativeHomology.subspaceInclusion A)).app m τ,
          fun _ ⟨t, ht⟩ ↦ ht ▸ ((TopCat.of ↥A).toSSetObjEquiv m τ t).2⟩
      naturality := fun _ _ g ↦ by
        ext τ; apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((topSSetMap (Mod2RelativeHomology.subspaceInclusion A)).naturality g) τ }
  inv :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦
        ((TopCat.of ↥A).toSSetObjEquiv m).symm
          ⟨fun t ↦ ⟨(TopCat.of X).toSSetObjEquiv m σ.1 t, σ.2 ⟨t, rfl⟩⟩,
            Continuous.subtype_mk ((TopCat.of X).toSSetObjEquiv m σ.1).continuous _⟩
      naturality := fun _ _ _ ↦ by
        ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl

lemma subspaceSSetIso_inv_incl (X : Type) [TopologicalSpace X] (A : Set X) :
    (subspaceSSetIso X A).inv ≫ topSSetMap (Mod2RelativeHomology.subspaceInclusion A) =
      (subspaceSubcomplex X A).ι :=
  Iso.inv_hom_id_assoc (subspaceSSetIso X A) (subspaceSubcomplex X A).ι

lemma mem_subcomplexChains_iff_mem_subspaceChains (X : Type) [TopologicalSpace X] (A : Set X)
    (n : ℕ) (z : Mod2CapProduct.Mod2Chain (topSSet X) n) :
    z ∈ Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) n ↔
      (mod2ChainToTop X n).symm z ∈ Mod2RelativeHomology.subspaceChains X A n := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · subst ha
    refine ⟨(mod2ChainToTop ↥A n).symm (Mod2CapProduct.chainMap (subspaceSSetIso X A).inv n a),
      (mod2ChainToTop X n).injective ?_⟩
    rw [mod2ChainToTop_chainMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      ← chainMap_comp, subspaceSSetIso_inv_incl]
  · refine ⟨Mod2CapProduct.chainMap (subspaceSSetIso X A).hom n (mod2ChainToTop ↥A n a), ?_⟩
    rw [← chainMap_comp]; change Mod2CapProduct.chainMap (topSSetMap _) n _ = _
    rw [← mod2ChainToTop_chainMap, ha, LinearEquiv.apply_symm_apply]

/-! ### 2. Natural Homology Equivalences -/

private lemma mem_cycles_iff_mod2 (X : Type) [TopologicalSpace X] (k : ℕ)
    (z : Mod2CapProduct.Mod2Chain (topSSet X) k) :
    z ∈ Mod2CapProduct.cycles (topSSet X) k ↔
      (mod2ChainToTop X k).symm z ∈ Mod2RelativeHomology.Mod2Cycles X k := by
  cases k with
  | zero => exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  | succ m =>
    change Mod2CapProduct.boundary (topSSet X) m z = 0 ↔
      Mod2RelativeHomology.boundary X m ((mod2ChainToTop X (m + 1)).symm z) = 0
    rw [← map_eq_zero_iff (mod2ChainToTop X m) (mod2ChainToTop X m).injective,
      mod2ChainToTop_boundary, LinearEquiv.apply_symm_apply]

/-- Natural `ZMod 2`-linear equivalence `topHomology X k ≃ₗ[ZMod 2] Mod2Homology X k`. -/
def topHomologyEquivMod2 (X : Type) [TopologicalSpace X] (k : ℕ) :
    topHomology X k ≃ₗ[ZMod 2] Mod2RelativeHomology.Mod2Homology X k := by
  let eZ := subtypeLinearEquiv (mod2ChainToTop X k).symm
    (Mod2CapProduct.cycles (topSSet X) k) (Mod2RelativeHomology.Mod2Cycles X k)
    (mem_cycles_iff_mod2 X k)
  refine Submodule.Quotient.equiv _ _ eZ ?_
  ext ⟨c, hc⟩
  simp only [Submodule.mem_map, Mod2CapProduct.boundaries, LinearMap.mem_range, Submodule.mem_comap,
    Submodule.coe_subtype, Mod2RelativeHomology.gradedBoundaries, Subtype.ext_iff]
  refine ⟨fun ⟨_, ⟨w, h1⟩, h2⟩ ↦ ⟨(mod2ChainToTop X (k + 1)).symm w, (mod2ChainToTop X k).injective ?_⟩,
    fun ⟨w, hw⟩ ↦ ?_⟩
  · rw [mod2ChainToTop_boundary, LinearEquiv.apply_symm_apply,
      ← (congrArg (mod2ChainToTop X k).symm h1).trans h2, LinearEquiv.apply_symm_apply]; rfl
  · refine ⟨⟨Mod2CapProduct.boundary (topSSet X) k (mod2ChainToTop X (k + 1) w), by
        rw [← mod2ChainToTop_boundary, hw, mem_cycles_iff_mod2, LinearEquiv.symm_apply_apply]; exact hc⟩,
      ⟨mod2ChainToTop X (k + 1) w, rfl⟩, by
        change (mod2ChainToTop X k).symm (Mod2CapProduct.boundary (topSSet X) k _) = c
        rw [← mod2ChainToTop_boundary, LinearEquiv.symm_apply_apply, hw]⟩

@[simp] lemma topHomologyEquivMod2_mk (X : Type) [TopologicalSpace X] (k : ℕ)
    (z : Mod2CapProduct.cycles (topSSet X) k) :
    topHomologyEquivMod2 X k (Mod2CapProduct.homologyMk (topSSet X) k z) =
      Mod2RelativeHomology.homologyMk X k
        ⟨(mod2ChainToTop X k).symm z.1, (mem_cycles_iff_mod2 X k z.1).mp z.2⟩ := rfl

lemma topHomologyEquivMod2_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (z : topHomology X k) :
    topHomologyEquivMod2 Y k (Mod2CapProduct.homologyMap (topSSetMap f) k z) =
      Mod2RelativeHomology.homologyMap f k (topHomologyEquivMod2 X k z) := by
  refine Quotient.inductionOn' z fun z ↦ ?_
  change topHomologyEquivMod2 Y k (Mod2CapProduct.homologyMap (topSSetMap f) k
      (Mod2CapProduct.homologyMk (topSSet X) k z)) =
    Mod2RelativeHomology.homologyMap f k (topHomologyEquivMod2 X k
      (Mod2CapProduct.homologyMk (topSSet X) k z))
  rw [Mod2CapProduct.homologyMap_mk, topHomologyEquivMod2_mk, topHomologyEquivMod2_mk,
    Mod2RelativeHomology.homologyMap_mk]
  congr 1; apply Subtype.ext; apply (mod2ChainToTop Y k).injective
  rw [LinearEquiv.apply_symm_apply, mod2ChainToTop_chainMap, LinearEquiv.apply_symm_apply]

private lemma relChainMk_mem_relCycles_of_top (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ)
    (z : Mod2CapProduct.relCycles (topSSet X) (subspaceSubcomplex X A) k) :
    Mod2RelativeHomology.relChainMk X A k ((mod2ChainToTop X k).symm z.1) ∈
      Mod2RelativeHomology.Mod2RelCycles X A k := by
  cases k with
  | zero => trivial
  | succ m =>
    change Mod2RelativeHomology.relBoundary X A m
      (Mod2RelativeHomology.relChainMk X A (m + 1) ((mod2ChainToTop X (m + 1)).symm z.1)) = 0
    rw [Mod2RelativeHomology.relBoundary_mk]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    have hz := (mem_subcomplexChains_iff_mem_subspaceChains X A m _).mp z.2
    have heq : (mod2ChainToTop X m).symm (Mod2CapProduct.boundary (topSSet X) m z.1) =
        Mod2RelativeHomology.boundary X m ((mod2ChainToTop X (m + 1)).symm z.1) :=
      (mod2ChainToTop X m).injective (by
        rw [LinearEquiv.apply_symm_apply, mod2ChainToTop_boundary, LinearEquiv.apply_symm_apply])
    rwa [← heq]

/-- Natural `ZMod 2`-linear equivalence `topRelHomology X A k ≃ₗ[ZMod 2] Mod2RelHomology X A k`. -/
def topRelHomologyEquivMod2 (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    topRelHomology X A k ≃ₗ[ZMod 2] Mod2RelativeHomology.Mod2RelHomology X A k := by
  let toMod2 : topRelHomology X A k →ₗ[ZMod 2] Mod2RelativeHomology.Mod2RelHomology X A k :=
    Submodule.liftQ (Mod2CapProduct.relBoundaries (topSSet X) (subspaceSubcomplex X A) k)
      { toFun := fun z ↦ Mod2RelativeHomology.relHomologyMk X A k
          ⟨Mod2RelativeHomology.relChainMk X A k ((mod2ChainToTop X k).symm z.1),
            relChainMk_mem_relCycles_of_top X A k z⟩
        map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; apply Subtype.ext; simp
        map_smul' := fun _ _ ↦ by rw [← map_smul]; congr 1; apply Subtype.ext; simp }
      (sup_le
        (by rintro _ ⟨w, rfl⟩; change Mod2RelativeHomology.relHomologyMk X A k _ = 0
            rw [Mod2RelativeHomology.relHomologyMk_eq_zero_iff]
            refine ⟨Mod2RelativeHomology.relChainMk X A (k + 1) ((mod2ChainToTop X (k + 1)).symm w), ?_⟩
            rw [Mod2RelativeHomology.relBoundary_mk]; congr 1; apply (mod2ChainToTop X k).injective
            change mod2ChainToTop X k (Mod2RelativeHomology.boundary X k _) =
              mod2ChainToTop X k ((mod2ChainToTop X k).symm (Mod2CapProduct.boundary (topSSet X) k w))
            rw [mod2ChainToTop_boundary, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
        (by rintro _ ⟨a, rfl⟩; change Mod2RelativeHomology.relHomologyMk X A k _ = 0
            rw [Mod2RelativeHomology.relHomologyMk_eq_zero_iff]
            have h0 : Mod2RelativeHomology.relChainMk X A k
                ((mod2ChainToTop X k).symm (Mod2CapProduct.chainMap (subspaceSubcomplex X A).ι k a)) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr
                ((mem_subcomplexChains_iff_mem_subspaceChains X A k _).mp ⟨a, rfl⟩)
            change Mod2RelativeHomology.relChainMk X A k
                ((mod2ChainToTop X k).symm (Mod2CapProduct.chainMap (subspaceSubcomplex X A).ι k a)) ∈
              Mod2RelativeHomology.Mod2RelBoundaries X A k
            rw [h0]; exact Submodule.zero_mem _))
  refine LinearEquiv.ofBijective toMod2 ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro z hz
    refine Quotient.inductionOn' z (fun z hz ↦ ?_) hz
    change Mod2RelativeHomology.relHomologyMk X A k _ = 0 at hz
    obtain ⟨q, hq⟩ := (Mod2RelativeHomology.relHomologyMk_eq_zero_iff _).mp hz
    obtain ⟨w, rfl⟩ := Mod2RelativeHomology.relChainMk_surjective X A (k + 1) q
    rw [Mod2RelativeHomology.relBoundary_mk] at hq
    have hdiff : (mod2ChainToTop X k).symm z.1 - Mod2RelativeHomology.boundary X k w ∈
        Mod2RelativeHomology.subspaceChains X A k :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change Mod2RelativeHomology.relChainMk X A k _ = 0; rw [map_sub, hq, sub_self])
    obtain ⟨a, ha⟩ : z.1 - Mod2CapProduct.boundary (topSSet X) k (mod2ChainToTop X (k + 1) w) ∈
        Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) k := by
      rw [mem_subcomplexChains_iff_mem_subspaceChains, map_sub, ← mod2ChainToTop_boundary,
        LinearEquiv.symm_apply_apply]; exact hdiff
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    have hEq : z = ⟨Mod2CapProduct.boundary (topSSet X) k (mod2ChainToTop X (k + 1) w),
        Mod2CapProduct.boundary_mem_relCycles _ _ k _⟩ +
      ⟨Mod2CapProduct.chainMap (subspaceSubcomplex X A).ι k a,
        Mod2CapProduct.chainMap_ι_mem_relCycles _ _ k a⟩ :=
      Subtype.ext (by
        change z.1 = Mod2CapProduct.boundary (topSSet X) k (mod2ChainToTop X (k + 1) w) +
          Mod2CapProduct.chainMap (subspaceSubcomplex X A).ι k a
        rw [ha, add_sub_cancel])
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨mod2ChainToTop X (k + 1) w, rfl⟩)
      (Submodule.mem_sup_right ⟨a, rfl⟩)
  · intro y
    obtain ⟨⟨q, hq⟩, rfl⟩ := Mod2RelativeHomology.relHomologyMk_surjective X A k y
    obtain ⟨c, rfl⟩ := Mod2RelativeHomology.relChainMk_surjective X A k q
    have hc : mod2ChainToTop X k c ∈
        Mod2CapProduct.relCycles (topSSet X) (subspaceSubcomplex X A) k := by
      cases k with
      | zero => trivial
      | succ m =>
        change Mod2CapProduct.boundary (topSSet X) m (mod2ChainToTop X (m + 1) c) ∈
          Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) m
        rw [← mod2ChainToTop_boundary, mem_subcomplexChains_iff_mem_subspaceChains,
          LinearEquiv.symm_apply_apply]
        have h0 : Mod2RelativeHomology.relBoundary X A m
            (Mod2RelativeHomology.relChainMk X A (m + 1) c) = 0 := hq
        rw [Mod2RelativeHomology.relBoundary_mk] at h0
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
    refine ⟨Mod2CapProduct.relHomologyMk (topSSet X) (subspaceSubcomplex X A) k ⟨_, hc⟩, ?_⟩
    change Mod2RelativeHomology.relHomologyMk X A k _ = Mod2RelativeHomology.relHomologyMk X A k _
    congr 1; apply Subtype.ext
    change Mod2RelativeHomology.relChainMk X A k ((mod2ChainToTop X k).symm (mod2ChainToTop X k c)) = _
    rw [LinearEquiv.symm_apply_apply]

@[simp] lemma topRelHomologyEquivMod2_mk (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ)
    (z : Mod2CapProduct.relCycles (topSSet X) (subspaceSubcomplex X A) k) :
    topRelHomologyEquivMod2 X A k
        (Mod2CapProduct.relHomologyMk (topSSet X) (subspaceSubcomplex X A) k z) =
      Mod2RelativeHomology.relHomologyMk X A k
        ⟨Mod2RelativeHomology.relChainMk X A k ((mod2ChainToTop X k).symm z.1),
          relChainMk_mem_relCycles_of_top X A k z⟩ := rfl

lemma topRelHomologyEquivMod2_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hAB : Set.MapsTo f A B) (k : ℕ)
    (z : topRelHomology X A k) :
    topRelHomologyEquivMod2 Y B k (topRelHomologyMap f hAB k z) =
      Mod2RelativeHomology.relHomologyMap ⟨f, hAB⟩ k (topRelHomologyEquivMod2 X A k z) := by
  refine Quotient.inductionOn' z fun z ↦ ?_
  change Mod2RelativeHomology.relHomologyMk Y B k _ = Mod2RelativeHomology.relHomologyMk Y B k _
  congr 1; apply Subtype.ext
  change Mod2RelativeHomology.relChainMk Y B k
      ((mod2ChainToTop Y k).symm (Mod2CapProduct.chainMap (topSSetMap f) k z.1)) =
    Mod2RelativeHomology.relChainMap ⟨f, hAB⟩ k
      (Mod2RelativeHomology.relChainMk X A k ((mod2ChainToTop X k).symm z.1))
  rw [Mod2RelativeHomology.relChainMap_mk]; congr 1; apply (mod2ChainToTop Y k).injective
  rw [LinearEquiv.apply_symm_apply, mod2ChainToTop_chainMap, LinearEquiv.apply_symm_apply]

lemma topRelHomologyEquivMod2_boundaryConnect (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ)
    (z : topRelHomology X A (k + 1)) :
    topHomologyEquivMod2 ↥A k
        (Mod2CapProduct.homologyMap (subspaceSSetIso X A).inv k
          (Mod2CapProduct.boundaryConnect (topSSet X) (subspaceSubcomplex X A) k z)) =
      Mod2RelativeHomology.relBoundaryMap X A k (topRelHomologyEquivMod2 X A (k + 1) z) := by
  refine Quotient.inductionOn' z fun z ↦ ?_
  let aTop := Mod2CapProduct.chainMap (subspaceSSetIso X A).inv k (Classical.choose z.2)
  have ha : Mod2RelativeHomology.chainMap (Mod2RelativeHomology.subspaceInclusion A) k
      ((mod2ChainToTop ↥A k).symm aTop) =
      Mod2RelativeHomology.boundary X k ((mod2ChainToTop X (k + 1)).symm z.1) := by
    apply (mod2ChainToTop X k).injective
    rw [mod2ChainToTop_chainMap, LinearEquiv.apply_symm_apply, mod2ChainToTop_boundary,
      LinearEquiv.apply_symm_apply]
    change Mod2CapProduct.chainMap (topSSetMap (Mod2RelativeHomology.subspaceInclusion A)) k
        (Mod2CapProduct.chainMap (subspaceSSetIso X A).inv k (Classical.choose z.2)) = _
    rw [← chainMap_comp, subspaceSSetIso_inv_incl]; exact Classical.choose_spec z.2
  exact (Mod2RelativeHomology.relBoundaryMap_spec
    (relChainMk_mem_relCycles_of_top X A (k + 1) z) ha).symm

/-! ### 3. Cohomology, Cup Product, and Kronecker Bridges -/

/-- Equivalence between simplicial cochains in `Mod2CapProduct` and dual-chain cochains. -/
def topCochainEquivMod2 (X : Type) [TopologicalSpace X] (n : ℕ) :
    Mod2CapProduct.Mod2Cochain (topSSet X) n ≃ₗ[ZMod 2] Mod2RelativeHomology.Mod2Cochain X n where
  toFun α := (Mod2CapProduct.kronecker (topSSet X) n α).comp (mod2ChainToTop X n).toLinearMap
  invFun φ σ := φ (Mod2RelativeHomology.simplexChain σ)
  map_add' _ _ := by ext c; simp
  map_smul' _ _ := by ext c; simp
  left_inv α := funext fun σ ↦ by
    change Mod2CapProduct.kronecker (topSSet X) n α
      (Mod2RelativeHomology.mod2ChainEquivFinsupp X n (Mod2RelativeHomology.simplexChain σ)) = α σ
    rw [Mod2RelativeHomology.mod2ChainEquivFinsupp_simplexChain, Mod2CapProduct.kronecker_single, mul_one]
  right_inv φ := Mod2RelativeHomology.mod2Chain_lhom_ext fun σ ↦ by
    change Mod2CapProduct.kronecker (topSSet X) n (fun τ ↦ φ (Mod2RelativeHomology.simplexChain τ))
      (Mod2RelativeHomology.mod2ChainEquivFinsupp X n (Mod2RelativeHomology.simplexChain σ)) = _
    rw [Mod2RelativeHomology.mod2ChainEquivFinsupp_simplexChain, Mod2CapProduct.kronecker_single, mul_one]

lemma topCochainEquivMod2_coboundary (X : Type) [TopologicalSpace X] (n : ℕ)
    (α : Mod2CapProduct.Mod2Cochain (topSSet X) n) :
    topCochainEquivMod2 X (n + 1) (Mod2CapProduct.coboundary (topSSet X) n α) =
      Mod2RelativeHomology.coboundary X n (topCochainEquivMod2 X n α) := by
  ext c; change Mod2CapProduct.kronecker (topSSet X) (n + 1) _ _ =
    Mod2CapProduct.kronecker (topSSet X) n α (mod2ChainToTop X n (Mod2RelativeHomology.boundary X n c))
  rw [Mod2CapProduct.kronecker_coboundary, mod2ChainToTop_boundary]; rfl

lemma topCochainEquivMod2_mem_relCochains_iff (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ)
    (α : Mod2CapProduct.Mod2Cochain (topSSet X) n) :
    α ∈ Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) n ↔
      topCochainEquivMod2 X n α ∈ Mod2RelativeHomology.relCochainSubmodule X A n := by
  rw [Mod2RelativeHomology.mem_relCochainSubmodule_iff]
  refine ⟨fun hα c hc ↦ Mod2CapProduct.kronecker_eq_zero_of_rel_subcomplex _ _ hα
      ((mem_subcomplexChains_iff_mem_subspaceChains X A n (mod2ChainToTop X n c)).mpr
        (by rw [LinearEquiv.symm_apply_apply]; exact hc)),
    fun hα ↦ funext fun ⟨σ, hσ⟩ ↦ ?_⟩
  have hmem : Mod2CapProduct.simplexChain (topSSet X) σ ∈
      Mod2CapProduct.subcomplexChains (topSSet X) (subspaceSubcomplex X A) n :=
    ⟨Mod2CapProduct.simplexChain _ ⟨σ, hσ⟩,
      Mod2CapProduct.chainMap_single (subspaceSubcomplex X A).ι n ⟨σ, hσ⟩ 1⟩
  have hEq : (mod2ChainToTop X n).symm (Mod2CapProduct.simplexChain (topSSet X) σ) =
      Mod2RelativeHomology.simplexChain σ :=
    (mod2ChainToTop X n).injective (by
      rw [LinearEquiv.apply_symm_apply, Mod2RelativeHomology.mod2ChainEquivFinsupp_simplexChain]; rfl)
  have h0 := hα _ (hEq ▸ (mem_subcomplexChains_iff_mem_subspaceChains X A n _).mp hmem)
  change Mod2CapProduct.kronecker (topSSet X) n α
    (Mod2RelativeHomology.mod2ChainEquivFinsupp X n (Mod2RelativeHomology.simplexChain σ)) = 0 at h0
  rwa [Mod2RelativeHomology.mod2ChainEquivFinsupp_simplexChain, Mod2CapProduct.kronecker_single,
    mul_one] at h0

/-- Natural `ZMod 2`-linear equivalence `topRelCohomology X A k ≃ₗ[ZMod 2] Mod2RelCohomology X A k`. -/
def topRelCohomologyEquivMod2 (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ) :
    topRelCohomology X A k ≃ₗ[ZMod 2] Mod2RelativeHomology.Mod2RelCohomology X A k := by
  let eR := subtypeLinearEquiv (topCochainEquivMod2 X k)
    (Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) k)
    (Mod2RelativeHomology.relCochainSubmodule X A k)
    (topCochainEquivMod2_mem_relCochains_iff X A k)
  let eZ : Mod2CapProduct.relCocycles (topSSet X) (subspaceSubcomplex X A) k ≃ₗ[ZMod 2]
      Mod2RelativeHomology.Mod2RelCocycles X A k :=
    { toFun := fun α ↦ ⟨eR ⟨α.1, α.2.1⟩, Subtype.ext (by
        change Mod2RelativeHomology.coboundary X k (topCochainEquivMod2 X k α.1) = 0
        rw [← topCochainEquivMod2_coboundary, show Mod2CapProduct.coboundary (topSSet X) k α.1 = 0 from α.2.2, map_zero])⟩
      invFun := fun φ ↦ ⟨(eR.symm φ.1).1, ⟨(eR.symm φ.1).2, by
        change Mod2CapProduct.coboundary (topSSet X) k ((topCochainEquivMod2 X k).symm φ.1.1) = 0
        apply (topCochainEquivMod2 X (k + 1)).injective
        rw [topCochainEquivMod2_coboundary, LinearEquiv.apply_symm_apply, map_zero]
        exact congrArg Subtype.val φ.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul _ _ _))
      left_inv := fun α ↦ Subtype.ext ((topCochainEquivMod2 X k).symm_apply_apply α.1)
      right_inv := fun φ ↦ Subtype.ext (Subtype.ext ((topCochainEquivMod2 X k).apply_symm_apply φ.1.1)) }
  refine Submodule.Quotient.equiv _ _ eZ ?_
  cases k with
  | zero => ext ⟨⟨φ, _⟩, _⟩; simp [Mod2CapProduct.relCoboundaries, Mod2RelativeHomology.Mod2RelCoboundaries, eZ, eR, subtypeLinearEquiv]
  | succ m =>
    ext ⟨φ, hφ⟩
    simp only [Submodule.mem_map, Mod2CapProduct.relCoboundaries, LinearMap.mem_range,
      Submodule.mem_comap, Submodule.coe_subtype, Mod2RelativeHomology.Mod2RelCoboundaries, Subtype.ext_iff]
    refine ⟨fun ⟨_, ⟨β, h1⟩, h2⟩ ↦
        ⟨⟨topCochainEquivMod2 X m β.1, (topCochainEquivMod2_mem_relCochains_iff X A m β.1).mp β.2⟩, ?_⟩,
      fun ⟨β, hβ⟩ ↦ ?_⟩
    · change Mod2RelativeHomology.coboundary X m (topCochainEquivMod2 X m β.1) = φ.1
      rw [← topCochainEquivMod2_coboundary]; exact (congrArg (topCochainEquivMod2 X (m + 1)) h1).trans h2
    · have hβ' : (topCochainEquivMod2 X m).symm β.1 ∈
          Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A) m :=
        (topCochainEquivMod2_mem_relCochains_iff X A m _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact β.2)
      exact ⟨⟨Mod2CapProduct.coboundary (topSSet X) m ((topCochainEquivMod2 X m).symm β.1),
          ⟨Mod2CapProduct.coboundary_mem_relCochains _ _ hβ', Mod2CapProduct.coboundary_coboundary _ m _⟩⟩,
        ⟨⟨_, hβ'⟩, rfl⟩, by
          change topCochainEquivMod2 X (m + 1) (Mod2CapProduct.coboundary (topSSet X) m _) = φ.1
          rw [topCochainEquivMod2_coboundary, LinearEquiv.apply_symm_apply]; exact hβ⟩

lemma topRelCohomologyEquivMod2_kronecker (X : Type) [TopologicalSpace X] (A : Set X) (k : ℕ)
    (α : topRelCohomology X A k) (z : topRelHomology X A k) :
    Mod2RelativeHomology.relKroneckerEval X A k (topRelCohomologyEquivMod2 X A k α)
        (topRelHomologyEquivMod2 X A k z) =
      Mod2CapProduct.relKronecker (topSSet X) (subspaceSubcomplex X A) k α z := by
  refine Quotient.inductionOn' α fun α ↦ Quotient.inductionOn' z fun z ↦ ?_
  change Mod2CapProduct.kronecker (topSSet X) k α.1 (mod2ChainToTop X k ((mod2ChainToTop X k).symm z.1)) = _
  rw [LinearEquiv.apply_symm_apply]; rfl

/-- Natural equivalence `topCohomology X k ≃ₗ (mod2SingularCohomology k).obj (op (TopCat.of X))`. -/
def topCohomologyEquivSingular (X : Type) [TopologicalSpace X] (k : ℕ) :
    topCohomology X k ≃ₗ[ZMod 2]
      ((SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of X))) := by
  let eC (n : ℕ) := (SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) n).symm
  have hd : ∀ (n : ℕ) (α : Mod2CapProduct.Mod2Cochain (topSSet X) n),
      (SingularCohomology.mod2SingularCochainComplex.obj (op (TopCat.of X))).d n (n + 1) (eC n α) =
        eC (n + 1) (Mod2CapProduct.coboundary (topSSet X) n α) := fun n α ↦ by
    apply (SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) (n + 1)).injective; funext σ
    rw [SingularCohomology.cochainEquiv_d_mod2]
    change ∑ i : Fin (n + 2), SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) n
        ((SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) n).symm α) _ =
      SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) (n + 1)
        ((SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) (n + 1)).symm _) σ
    simp only [LinearEquiv.apply_symm_apply]; rfl
  let eZ := subtypeLinearEquiv (eC k)
    (Mod2CapProduct.cocycles (topSSet X) k) (SingularCohomology.cocycleKer (TopCat.of X) (ZMod 2) k)
    (fun α ↦ by
      change Mod2CapProduct.coboundary (topSSet X) k α = 0 ↔
        (SingularCohomology.mod2SingularCochainComplex.obj (op (TopCat.of X))).d k (k + 1) (eC k α) = 0
      rw [hd k α, map_eq_zero_iff (eC (k + 1)) (eC (k + 1)).injective])
  refine (Submodule.Quotient.equiv _ _ eZ ?_).trans
    (SingularCohomology.cohomologyQuotEquiv (TopCat.of X) (ZMod 2) k).symm
  cases k with
  | zero =>
    ext ⟨z, hz⟩
    simp only [Submodule.mem_map, Mod2CapProduct.coboundaries, Submodule.mem_bot,
      LinearMap.mem_range, ShortComplex.moduleCatToCycles, Subtype.ext_iff]
    have hf0 : (SingularCohomology.mod2SingularCochainComplex.obj (op (TopCat.of X))).d 0 0 = 0 :=
      (SingularCohomology.mod2SingularCochainComplex.obj (op (TopCat.of X))).shape 0 0 (by simp)
    refine ⟨fun ⟨w, hw0, hwz⟩ ↦ ⟨0, by have hw' : w = 0 := Subtype.ext hw0; rw [hw', map_zero] at hwz; simpa using hwz⟩,
      fun ⟨c, hc⟩ ↦ ⟨0, rfl, by
        have hz0 : z = 0 := by
          have : (SingularCohomology.mod2SingularCochainComplex.obj (op (TopCat.of X))).d 0 0 c = z := hc
          rw [hf0] at this; exact this.symm
        simpa [eZ, subtypeLinearEquiv] using hz0.symm⟩⟩
  | succ m =>
    ext ⟨z, hz⟩
    simp only [Submodule.mem_map, Mod2CapProduct.coboundaries, LinearMap.mem_range,
      ShortComplex.moduleCatToCycles, Subtype.ext_iff]
    refine ⟨fun ⟨_, ⟨β, h1⟩, h2⟩ ↦ ⟨eC m β, ?_⟩, fun ⟨c, hc⟩ ↦
      ⟨⟨Mod2CapProduct.coboundary (topSSet X) m ((eC m).symm c),
          Mod2CapProduct.coboundary_coboundary _ m _⟩, ⟨(eC m).symm c, rfl⟩, ?_⟩⟩
    · change (SingularCohomology.mod2SingularCochainComplex.obj (op (TopCat.of X))).d m (m + 1) (eC m β) = z
      rw [hd m β]; exact (congrArg (eC (m + 1)) h1).trans h2
    · change eC (m + 1) (Mod2CapProduct.coboundary (topSSet X) m ((eC m).symm c)) = z
      rw [← hd m, LinearEquiv.apply_symm_apply]; exact hc

lemma topCohomologyEquivSingular_cup (X : Type) [TopologicalSpace X] {p q : ℕ}
    (α : topCohomology X p) (β : topCohomology X q) :
    topCohomologyEquivSingular X (p + q) (Mod2CapProduct.cup (topSSet X) α β) =
      SingularCohomology.cup (topCohomologyEquivSingular X p α)
        (topCohomologyEquivSingular X q β) := by
  refine Quotient.inductionOn' α fun α ↦ Quotient.inductionOn' β fun β ↦ ?_
  change SingularCohomology.cohomologyMk (TopCat.of X) (ZMod 2) (p + q) _ =
    SingularCohomology.cup (SingularCohomology.cohomologyMk (TopCat.of X) (ZMod 2) p _)
      (SingularCohomology.cohomologyMk (TopCat.of X) (ZMod 2) q _)
  rw [SingularCohomology.cup_cohomologyMk]; congr 1; apply Subtype.ext
  apply (SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) (p + q)).injective; funext σ
  change SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) (p + q)
      ((SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) (p + q)).symm
        (Mod2CapProduct.cochainCup (topSSet X) α.1 β.1)) σ =
    SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) (p + q)
      (SingularCohomology.cochainCup
        ((SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) p).symm α.1)
        ((SingularCohomology.cochainEquiv (TopCat.of X) (ZMod 2) q).symm β.1)) σ
  rw [LinearEquiv.apply_symm_apply, SingularCohomology.cochainEquiv_cochainCup]
  simp only [LinearEquiv.apply_symm_apply, Mod2CapProduct.cochainCup_apply]; rfl

lemma topCohomologyEquivSingular_cast (X : Type) [TopologicalSpace X] {m n : ℕ} (h : m = n)
    (α : topCohomology X m) :
    topCohomologyEquivSingular X n (Mod2CapProduct.cohomologyCast (topSSet X) h α) =
      SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) h
        (topCohomologyEquivSingular X m α) := by subst h; rfl

/-- Kronecker pairing on `SingularCohomology.mod2SingularCohomology` and `Mod2Homology`. -/
def singularKroneckerEval (X : Type) [TopologicalSpace X] (k : ℕ)
    (x : (SingularCohomology.mod2SingularCohomology k).obj (op (TopCat.of X)))
    (μ : Mod2RelativeHomology.Mod2Homology X k) : ZMod 2 :=
  Mod2CapProduct.homologyKronecker (topSSet X) k
    ((topCohomologyEquivSingular X k).symm x) ((topHomologyEquivMod2 X k).symm μ)

/-- Relative cup product bridging `SingularCohomology.mod2SingularCohomology` and `Mod2RelCohomology`. -/
def singularRelCup (X : Type) [TopologicalSpace X] (A : Set X) {p q : ℕ}
    (x : (SingularCohomology.mod2SingularCohomology p).obj (op (TopCat.of X)))
    (z : Mod2RelativeHomology.Mod2RelCohomology X A q) :
    Mod2RelativeHomology.Mod2RelCohomology X A (p + q) :=
  topRelCohomologyEquivMod2 X A (p + q)
    (Mod2CapProduct.cupRelRight (topSSet X) (subspaceSubcomplex X A)
      ((topCohomologyEquivSingular X p).symm x) ((topRelCohomologyEquivMod2 X A q).symm z))

/-! ### 4. Open-Neighborhood Excision on `topRelHomology` and `topRelCohomology` -/

/-- Open-neighborhood excision isomorphism on `topRelHomology`. -/
def topRelHomology_excision_open {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) (k : ℕ) :
    topRelHomology ↥U (Subtype.val ⁻¹' A) k ≃ₗ[ZMod 2] topRelHomology X A k :=
  LinearEquiv.ofBijective
    (topRelHomologyMap (A := Subtype.val ⁻¹' A) (B := A)
      (Mod2RelativeHomology.subspaceInclusion U) (fun _ hx ↦ hx) k)
    (bijective_of_conj (topRelHomologyEquivMod2 ↥U (Subtype.val ⁻¹' A) k).toEquiv
      (topRelHomologyEquivMod2 X A k).toEquiv
      (fun z ↦ (topRelHomologyEquivMod2_natural (A := Subtype.val ⁻¹' A) (B := A)
        (Mod2RelativeHomology.subspaceInclusion U) (fun _ hx ↦ hx) k z).trans
        (mod2RelHomology_excision_open_apply hU hUA k _).symm)
      (mod2RelHomology_excision_open hU hUA k).bijective)

/-- Open-neighborhood excision isomorphism on `topRelCohomology`, dual to `mod2RelHomology_excision_open`. -/
def topRelCohomology_excision_open {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) (k : ℕ) :
    topRelCohomology X A k ≃ₗ[ZMod 2] topRelCohomology ↥U (Subtype.val ⁻¹' A) k := by
  let f : topRelCohomology X A k →ₗ[ZMod 2] topRelCohomology ↥U (Subtype.val ⁻¹' A) k :=
    topRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A)
      (Mod2RelativeHomology.subspaceInclusion U) (fun _ hx ↦ hx) k
  let eH := mod2RelHomology_excision_open hU hUA k
  let eX := (topRelCohomologyEquivMod2 X A k).trans (Mod2RelativeHomology.relUniversalCoeffEquiv X A k)
  let eU := (topRelCohomologyEquivMod2 ↥U (Subtype.val ⁻¹' A) k).trans
    (Mod2RelativeHomology.relUniversalCoeffEquiv ↥U (Subtype.val ⁻¹' A) k)
  refine LinearEquiv.ofBijective f (bijective_of_conj eX.toEquiv eU.toEquiv
    (fun α ↦ LinearMap.ext fun z ↦ ?_) eH.dualMap.bijective)
  obtain ⟨z', rfl⟩ := (topRelHomologyEquivMod2 ↥U (Subtype.val ⁻¹' A) k).surjective z
  change Mod2RelativeHomology.relKroneckerEval ↥U _ k (topRelCohomologyEquivMod2 ↥U _ k (f α))
      (topRelHomologyEquivMod2 ↥U _ k z') =
    Mod2RelativeHomology.relKroneckerEval X A k (topRelCohomologyEquivMod2 X A k α)
      (eH (topRelHomologyEquivMod2 ↥U _ k z'))
  have hpush : eH (topRelHomologyEquivMod2 ↥U (Subtype.val ⁻¹' A) k z') =
      topRelHomologyEquivMod2 X A k
        (topRelHomologyMap (A := Subtype.val ⁻¹' A) (B := A)
          (Mod2RelativeHomology.subspaceInclusion U) (fun _ hx ↦ hx) k z') :=
    (mod2RelHomology_excision_open_apply hU hUA k _).trans
      (topRelHomologyEquivMod2_natural (A := Subtype.val ⁻¹' A) (B := A)
        (Mod2RelativeHomology.subspaceInclusion U) (fun _ hx ↦ hx) k z').symm
  rw [hpush, topRelCohomologyEquivMod2_kronecker, topRelCohomologyEquivMod2_kronecker]
  exact Quotient.inductionOn' α fun α ↦ Quotient.inductionOn' z' fun z' ↦
    (Mod2CapProduct.kronecker_chainMap
      (topSSetMap (Mod2RelativeHomology.subspaceInclusion U)) k α.1 z'.1).symm

@[simp] lemma topRelCohomology_excision_open_apply {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hUA : Uᶜ ⊆ interior A) (k : ℕ) (α : topRelCohomology X A k) :
    topRelCohomology_excision_open hU hUA k α =
      topRelCohomologyMap (A := Subtype.val ⁻¹' A) (B := A)
        (Mod2RelativeHomology.subspaceInclusion U) (fun _ hx ↦ hx) k α := rfl

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
