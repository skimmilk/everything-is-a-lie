/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2RelativeHomology

/-!
# Naturality, Pair Homotopy Invariance, and Interval Pair Sanity Check

Building on `Mod2RelativeHomology` and Mathlib's `SingularHomology.HomotopyInvariance`,
this module defines continuous maps and homotopies of topological pairs `(X, A) → (Y, B)`,
proves functoriality and naturality of the connecting homomorphisms `∂_*` and `δ^*`,
lifts Mathlib's `TopCat.Homotopy.singularChainComplexFunctorObjMap` to pair homotopy
invariance of relative mod-2 homology and cohomology, and verifies the whole construction
on the concrete interval pair `([0, 1], {0, 1})`.

## Main Definitions and Theorems

1. **Maps of pairs and naturality:** `PairMap`, `relChainMap`, `relHomologyMap`,
   `relCochainMap`, `relCohomologyMap`, `relKroneckerEval_natural`,
   `relBoundaryMap_natural`, and `relCoboundaryMap_natural`.
2. **Pair homotopy invariance:** `PairHomotopy`, `relHomologyMap_eq_of_pairHomotopy`,
   and `relCohomologyMap_eq_of_pairHomotopy`.
3. **Interval pair sanity check:** `intervalFundamentalClass`,
   `relBoundaryMap_intervalFundamentalClass`, `indicatorOneClass`,
   `relKroneckerEval_interval_sanity`, `intervalFundamentalClass_ne_zero`,
   `relCoboundaryMap_indicatorOneClass_ne_zero`, and
   `relBoundaryMap_intervalFundamentalClass_ne_zero`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology

noncomputable section

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal
open scoped BigOperators

/-! ### 1. Maps of Pairs and Naturality of Connecting Homomorphisms -/

/-- A continuous map of topological pairs `(X, A) → (Y, B)`. -/
structure PairMap (X : Type) [TopologicalSpace X] (A : Set X)
    (Y : Type) [TopologicalSpace Y] (B : Set Y) where
  toContinuousMap : C(X, Y)
  mapsTo : Set.MapsTo toContinuousMap A B

namespace PairMap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C_set : Set Z}

def id (X : Type) [TopologicalSpace X] (A : Set X) : PairMap X A X A :=
  ⟨ContinuousMap.id X, fun _ ha ↦ ha⟩

def comp (g : PairMap Y B Z C_set) (f : PairMap X A Y B) : PairMap X A Z C_set :=
  ⟨g.toContinuousMap.comp f.toContinuousMap, fun _ ha ↦ g.mapsTo (f.mapsTo ha)⟩

/-- Restriction of a pair map `(X, A) → (Y, B)` to the subspaces `A → B`. -/
def restrictSubspace (f : PairMap X A Y B) : C(A, B) :=
  ⟨fun a ↦ ⟨f.toContinuousMap a.1, f.mapsTo a.2⟩,
    (f.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma incl_comp_restrict (f : PairMap X A Y B) :
    (subspaceInclusion B).comp f.restrictSubspace =
      f.toContinuousMap.comp (subspaceInclusion A) := rfl

end PairMap

section Naturality

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C_set : Set Z}

lemma chainMap_mem_subspaceChains (f : PairMap X A Y B) {n : ℕ} {c : Mod2Chain X n}
    (hc : c ∈ subspaceChains X A n) : chainMap f.toContinuousMap n c ∈ subspaceChains Y B n := by
  obtain ⟨a, rfl⟩ := hc
  refine ⟨chainMap f.restrictSubspace n a, ?_⟩
  change ((chainMap (subspaceInclusion B) n).comp (chainMap f.restrictSubspace n)) a =
    ((chainMap f.toContinuousMap n).comp (chainMap (subspaceInclusion A) n)) a
  rw [← chainMap_comp, ← chainMap_comp, f.incl_comp_restrict]

/-- Induced map on relative chains `C_n(X, A; 𝔽₂) →ₗ[ZMod 2] C_n(Y, B; 𝔽₂)`. -/
def relChainMap (f : PairMap X A Y B) (n : ℕ) :
    Mod2RelChain X A n →ₗ[ZMod 2] Mod2RelChain Y B n :=
  Submodule.mapQ (subspaceChains X A n) (subspaceChains Y B n) (chainMap f.toContinuousMap n)
    (fun _ hc ↦ chainMap_mem_subspaceChains f hc)

@[simp] lemma relChainMap_mk (f : PairMap X A Y B) (n : ℕ) (c : Mod2Chain X n) :
    relChainMap f n (relChainMk X A n c) = relChainMk Y B n (chainMap f.toContinuousMap n c) := rfl

lemma relBoundary_relChainMap (f : PairMap X A Y B) (n : ℕ) (c : Mod2RelChain X A (n + 1)) :
    relBoundary Y B n (relChainMap f (n + 1) c) = relChainMap f n (relBoundary X A n c) := by
  obtain ⟨c, rfl⟩ := relChainMk_surjective X A (n + 1) c
  change relChainMk Y B n (boundary Y n (chainMap f.toContinuousMap (n + 1) c)) =
    relChainMk Y B n (chainMap f.toContinuousMap n (boundary X n c))
  rw [boundary_chainMap]

lemma relChainMap_mem_relCycles (f : PairMap X A Y B) {n : ℕ} {c : Mod2RelChain X A n}
    (hc : c ∈ Mod2RelCycles X A n) : relChainMap f n c ∈ Mod2RelCycles Y B n := by
  cases n with
  | zero => trivial
  | succ n =>
    change relBoundary Y B n (relChainMap f (n + 1) c) = 0
    have hc' : relBoundary X A n c = 0 := hc
    rw [relBoundary_relChainMap, hc', map_zero]

/-- Induced map on relative homology `H_n(X, A; 𝔽₂) →ₗ[ZMod 2] H_n(Y, B; 𝔽₂)`. -/
def relHomologyMap (f : PairMap X A Y B) (n : ℕ) :
    Mod2RelHomology X A n →ₗ[ZMod 2] Mod2RelHomology Y B n :=
  Submodule.mapQ (gradedBoundariesInCycles (relBoundary X A) n)
    (gradedBoundariesInCycles (relBoundary Y B) n)
    ((relChainMap f n).restrict (fun _ hc ↦ relChainMap_mem_relCycles f hc))
    (by
      rintro ⟨c, _⟩ ⟨d, hd⟩
      exact ⟨relChainMap f (n + 1) d, by
        change relBoundary Y B n (relChainMap f (n + 1) d) = relChainMap f n c
        rw [relBoundary_relChainMap, hd]; rfl⟩)

@[simp] lemma relHomologyMap_mk (f : PairMap X A Y B) (n : ℕ) (z : Mod2RelCycles X A n) :
    relHomologyMap f n (relHomologyMk X A n z) =
      relHomologyMk Y B n ⟨relChainMap f n z.1, relChainMap_mem_relCycles f z.2⟩ := rfl

lemma relHomologyMap_id (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relHomologyMap (PairMap.id X A) n = LinearMap.id := by
  ext z
  obtain ⟨c, hc⟩ := relChainMk_surjective X A n z.1
  have hz : z = ⟨relChainMk X A n c, by rw [hc]; exact z.2⟩ := Subtype.ext hc.symm
  change relHomologyMap (PairMap.id X A) n (relHomologyMk X A n z) = relHomologyMk X A n z
  rw [hz, relHomologyMap_mk]; congr 1; apply Subtype.ext
  change relChainMk X A n (chainMap (ContinuousMap.id X) n c) = relChainMk X A n c; simp

lemma relHomologyMap_comp (g : PairMap Y B Z C_set) (f : PairMap X A Y B) (n : ℕ) :
    relHomologyMap (g.comp f) n = (relHomologyMap g n).comp (relHomologyMap f n) := by
  ext z
  obtain ⟨c, hc⟩ := relChainMk_surjective X A n z.1
  have hz : z = ⟨relChainMk X A n c, by rw [hc]; exact z.2⟩ := Subtype.ext hc.symm
  change relHomologyMap (g.comp f) n (relHomologyMk X A n z) =
    relHomologyMap g n (relHomologyMap f n (relHomologyMk X A n z))
  rw [hz, relHomologyMap_mk, relHomologyMap_mk, relHomologyMap_mk]; congr 1; apply Subtype.ext
  change relChainMk Z C_set n (chainMap (g.toContinuousMap.comp f.toContinuousMap) n c) =
    relChainMk Z C_set n (chainMap g.toContinuousMap n (chainMap f.toContinuousMap n c))
  rw [chainMap_comp]; rfl

/-- Induced pullback on relative cochains `C^n(Y, B; 𝔽₂) →ₗ[ZMod 2] C^n(X, A; 𝔽₂)`. -/
def relCochainMap (f : PairMap X A Y B) (n : ℕ) :
    Mod2RelCochain Y B n →ₗ[ZMod 2] Mod2RelCochain X A n :=
  (cochainMap f.toContinuousMap n).restrict fun α hα ↦
    (mem_relCochainSubmodule_iff _).mpr fun _ hc ↦
      (mem_relCochainSubmodule_iff α).mp hα _ (chainMap_mem_subspaceChains f hc)

lemma relCoboundary_relCochainMap (f : PairMap X A Y B) (n : ℕ) (α : Mod2RelCochain Y B n) :
    relCoboundary X A n (relCochainMap f n α) = relCochainMap f (n + 1) (relCoboundary Y B n α) := by
  ext c; exact LinearMap.congr_fun (coboundary_cochainMap f.toContinuousMap n α.1) c

lemma relCochainMap_mem_cocycles (f : PairMap X A Y B) {n : ℕ} {α : Mod2RelCochain Y B n}
    (hα : α ∈ Mod2RelCocycles Y B n) : relCochainMap f n α ∈ Mod2RelCocycles X A n := by
  change relCoboundary X A n (relCochainMap f n α) = 0
  have hα' : relCoboundary Y B n α = 0 := hα
  rw [relCoboundary_relCochainMap, hα', map_zero]

/-- Induced pullback on relative cohomology `H^n(Y, B; 𝔽₂) →ₗ[ZMod 2] H^n(X, A; 𝔽₂)`. -/
def relCohomologyMap (f : PairMap X A Y B) (n : ℕ) :
    Mod2RelCohomology Y B n →ₗ[ZMod 2] Mod2RelCohomology X A n :=
  Submodule.mapQ (Mod2RelCoboundariesInCocycles Y B n) (Mod2RelCoboundariesInCocycles X A n)
    ((relCochainMap f n).restrict (fun _ hα ↦ relCochainMap_mem_cocycles f hα))
    (by
      cases n with
      | zero => rintro ⟨α, _⟩ h0; have hα0 : α = 0 := h0; change relCochainMap f 0 α = 0; simp [hα0]
      | succ n =>
        rintro ⟨α, _⟩ ⟨β, hβ⟩
        exact ⟨relCochainMap f n β, by
          change relCoboundary X A n (relCochainMap f n β) = relCochainMap f (n + 1) α
          rw [relCoboundary_relCochainMap, hβ]; rfl⟩)

lemma relKroneckerEval_natural (f : PairMap X A Y B) (n : ℕ) (x : Mod2RelCohomology Y B n)
    (y : Mod2RelHomology X A n) :
    relKroneckerEval X A n (relCohomologyMap f n x) y =
      relKroneckerEval Y B n x (relHomologyMap f n y) := by
  obtain ⟨α, rfl⟩ := relCohomologyMk_surjective Y B n x
  obtain ⟨z, rfl⟩ := relHomologyMk_surjective X A n y
  obtain ⟨c, hc⟩ := relChainMk_surjective X A n z.1
  have hz : z = ⟨relChainMk X A n c, by rw [hc]; exact z.2⟩ := Subtype.ext hc.symm
  rw [hz]; rfl

lemma relCohomologyMap_id (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relCohomologyMap (PairMap.id X A) n = LinearMap.id := by
  refine LinearMap.ext fun x ↦ (relUniversalCoeffEquiv X A n).injective (LinearMap.ext fun z ↦ ?_)
  change relKroneckerEval X A n (relCohomologyMap (PairMap.id X A) n x) z = relKroneckerEval X A n x z
  rw [relKroneckerEval_natural, relHomologyMap_id, LinearMap.id_apply]

lemma relCohomologyMap_comp (g : PairMap Y B Z C_set) (f : PairMap X A Y B) (n : ℕ) :
    relCohomologyMap (g.comp f) n = (relCohomologyMap f n).comp (relCohomologyMap g n) := by
  refine LinearMap.ext fun x ↦ (relUniversalCoeffEquiv X A n).injective (LinearMap.ext fun z ↦ ?_)
  change relKroneckerEval X A n (relCohomologyMap (g.comp f) n x) z =
    relKroneckerEval X A n (relCohomologyMap f n (relCohomologyMap g n x)) z
  rw [relKroneckerEval_natural, relKroneckerEval_natural, relKroneckerEval_natural,
    relHomologyMap_comp, LinearMap.comp_apply]

/-- Naturality of the homology connecting homomorphism `∂_*`. -/
theorem relBoundaryMap_natural (f : PairMap X A Y B) (n : ℕ) :
    (homologyMap f.restrictSubspace n).comp (relBoundaryMap X A n) =
      (relBoundaryMap Y B n).comp (relHomologyMap f (n + 1)) := by
  ext z
  obtain ⟨c, a, hc, ha⟩ := relBoundary_witness_exists z
  have hz : z = ⟨relChainMk X A (n + 1) c, by rw [hc]; exact z.2⟩ := Subtype.ext hc.symm
  have ha' : chainMap (subspaceInclusion B) n (chainMap f.restrictSubspace n a) =
      boundary Y n (chainMap f.toContinuousMap (n + 1) c) := by
    rw [boundary_chainMap, ← ha]
    change ((chainMap (subspaceInclusion B) n).comp (chainMap f.restrictSubspace n)) a =
      ((chainMap f.toContinuousMap n).comp (chainMap (subspaceInclusion A) n)) a
    rw [← chainMap_comp, ← chainMap_comp, f.incl_comp_restrict]
  change homologyMap f.restrictSubspace n (relBoundaryMap X A n (relHomologyMk X A (n + 1) z)) =
    relBoundaryMap Y B n (relHomologyMap f (n + 1) (relHomologyMk X A (n + 1) z))
  rw [hz, relBoundaryMap_spec _ ha, homologyMap_mk, relHomologyMap_mk]
  exact (relBoundaryMap_spec _ ha').symm

/-- Naturality of the cohomology connecting homomorphism `δ^*`. -/
theorem relCoboundaryMap_natural (f : PairMap X A Y B) (n : ℕ) :
    (relCohomologyMap f (n + 1)).comp (relCoboundaryMap Y B n) =
      (relCoboundaryMap X A n).comp (cohomologyMap f.restrictSubspace n) := by
  refine LinearMap.ext fun x ↦
    (relUniversalCoeffEquiv X A (n + 1)).injective (LinearMap.ext fun z ↦ ?_)
  change relKroneckerEval X A (n + 1) (relCohomologyMap f (n + 1) (relCoboundaryMap Y B n x)) z =
    relKroneckerEval X A (n + 1) (relCoboundaryMap X A n (cohomologyMap f.restrictSubspace n x)) z
  rw [relKroneckerEval_natural, relKroneckerEval_relCoboundaryMap,
    relKroneckerEval_relCoboundaryMap, kroneckerEval_natural]
  exact congrArg (kroneckerEval B n x) (LinearMap.congr_fun (relBoundaryMap_natural f n).symm z)

/-! ### 2. Pair Homotopy Invariance via `TopCat.Homotopy.singularChainComplexFunctorObjMap` -/

/-- A homotopy of pair maps `(X, A) → (Y, B)` keeping `A` inside `B` at every time `t ∈ [0, 1]`. -/
structure PairHomotopy (f g : PairMap X A Y B) where
  toHomotopy : ContinuousMap.Homotopy f.toContinuousMap g.toContinuousMap
  mapsTo : ∀ (t : unitInterval) {x : X}, x ∈ A → toHomotopy (t, x) ∈ B

/-- Restriction of a pair homotopy to a homotopy `A × I → B`. -/
def PairHomotopy.restrictSubspace {f g : PairMap X A Y B} (H : PairHomotopy f g) :
    ContinuousMap.Homotopy f.restrictSubspace g.restrictSubspace where
  toFun p := ⟨H.toHomotopy (p.1, p.2.1), H.mapsTo p.1 p.2.2⟩
  continuous_toFun :=
    (H.toHomotopy.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left a := Subtype.ext (H.toHomotopy.map_zero_left a.1)
  map_one_left a := Subtype.ext (H.toHomotopy.map_one_left a.1)

private lemma toSSet_homotopy_natural {f g : PairMap X A Y B} (H : PairHomotopy f g) :
    let H_X : TopCat.Homotopy (TopCat.ofHom f.toContinuousMap) (TopCat.ofHom g.toContinuousMap) :=
      H.toHomotopy
    let H_A : TopCat.Homotopy (TopCat.ofHom f.restrictSubspace) (TopCat.ofHom g.restrictSubspace) :=
      H.restrictSubspace
    TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion A)) ▷
        (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ≫ H_X.toSSet.h =
      H_A.toSSet.h ≫ TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion B)) := by
  intro H_X H_A
  have htop : (TopCat.ofHom (subspaceInclusion A) ▷ TopCat.I) ≫ H_X.h =
      H_A.h ≫ TopCat.ofHom (subspaceInclusion B) := by ext ⟨a, t⟩; rfl
  dsimp [TopCat.Homotopy.toSSet]
  rw [← Category.assoc, ← Category.assoc,
    ← MonoidalCategory.whisker_exchange (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion A)))
      SSet.stdSimplex.toSSetObjI,
    Category.assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc TopCat.toSSet,
    ← Functor.map_comp, htop, Functor.map_comp]
  simp only [Category.assoc]

private lemma chainHomotopy_natural {f g : PairMap X A Y B} (H : PairHomotopy f g) (n : ℕ)
    (a : Mod2Chain A n) :
    let H_X : TopCat.Homotopy (TopCat.ofHom f.toContinuousMap) (TopCat.ofHom g.toContinuousMap) :=
      H.toHomotopy
    let H_A : TopCat.Homotopy (TopCat.ofHom f.restrictSubspace) (TopCat.ofHom g.restrictSubspace) :=
      H.restrictSubspace
    ((H_X.singularChainComplexFunctorObjMap Z2Cat).hom n (n + 1)).hom
        (chainMap (subspaceInclusion A) n a) =
      chainMap (subspaceInclusion B) (n + 1)
        (((H_A.singularChainComplexFunctorObjMap Z2Cat).hom n (n + 1)).hom a) := by
  intro H_X H_A
  let lhs : Mod2Chain A n →ₗ[ZMod 2] Mod2Chain Y (n + 1) :=
    ((H_X.singularChainComplexFunctorObjMap Z2Cat).hom n (n + 1)).hom.comp
      (chainMap (subspaceInclusion A) n)
  let rhs : Mod2Chain A n →ₗ[ZMod 2] Mod2Chain Y (n + 1) :=
    (chainMap (subspaceInclusion B) (n + 1)).comp
      ((H_A.singularChainComplexFunctorObjMap Z2Cat).hom n (n + 1)).hom
  refine LinearMap.congr_fun (mod2Chain_lhom_ext (f := lhs) (g := rhs) fun σ ↦ ?_) a
  simp only [lhs, rhs, LinearMap.comp_apply, chainMap_simplexChain]
  have hnat := toSSet_homotopy_natural H
  have hsimplex : ∀ k : Fin (n + 1),
      (H_X.toSSet.toSimplicialObjectHomotopy.h k)
        ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion A))).app (.op (SimplexCategory.mk n)) σ) =
      (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion B))).app (.op (SimplexCategory.mk (n + 1)))
        ((H_A.toSSet.toSimplicialObjectHomotopy.h k) σ) := by
    intro k
    change (SSet.yonedaEquiv.symm
        ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion A))).app (.op (SimplexCategory.mk n)) σ) ▷
          SSet.stdSimplex.obj (SimplexCategory.mk 1) ≫ H_X.toSSet.h).app _ _ = _
    rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.comp_whiskerRight_assoc, hnat]
    rfl
  suffices hmor : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := Z2Cat)
      ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion A))).app (.op (SimplexCategory.mk n)) σ) ≫
      (H_X.singularChainComplexFunctorObjMap Z2Cat).hom n (n + 1) =
    (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := Z2Cat) σ ≫
      (H_A.singularChainComplexFunctorObjMap Z2Cat).hom n (n + 1) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion B))) Z2Cat).f (n + 1) by
    exact congrArg (fun φ : Z2Cat ⟶ (mod2ChainComplex Y).X (n + 1) ↦ φ.hom (1 : ZMod 2)) hmor
  change (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := Z2Cat) _ ≫
      SimplicialObject.Homotopy.ToChainHomotopy.hom
        (H_X.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z2Cat)) n (n + 1) =
    (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := Z2Cat) σ ≫
      SimplicialObject.Homotopy.ToChainHomotopy.hom
        (H_A.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z2Cat)) n (n + 1) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion B))) Z2Cat).f (n + 1)
  simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg,
    Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have h1 : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := Z2Cat)
      ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion A))).app (.op (SimplexCategory.mk n)) σ) ≫
      ((H_X.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z2Cat)).h k) =
      (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (R := Z2Cat)
        ((H_X.toSSet.toSimplicialObjectHomotopy.h k)
          ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion A))).app (.op (SimplexCategory.mk n)) σ)) := by
    dsimp [SSet.ιChainComplex, sigmaConst, Sigma.map']; exact colimit.ι_desc _ _
  have h2 : (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := Z2Cat) σ ≫
      ((H_A.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z2Cat)).h k) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion B))) Z2Cat).f (n + 1) =
      (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (R := Z2Cat)
        ((TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion B))).app (.op (SimplexCategory.mk (n + 1)))
          ((H_A.toSSet.toSimplicialObjectHomotopy.h k) σ)) := by
    rw [← Category.assoc]
    have h2a : (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := Z2Cat) σ ≫
        ((H_A.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z2Cat)).h k) =
        (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex (R := Z2Cat)
          ((H_A.toSSet.toSimplicialObjectHomotopy.h k) σ) := by
      dsimp [SSet.ιChainComplex, sigmaConst, Sigma.map']; exact colimit.ι_desc _ _
    rw [h2a, SSet.ι_chainComplexMap_f]
  rw [h1, h2, hsimplex k]

/-- Pair homotopy invariance of mod-2 relative singular homology (lifting Mathlib's
`TopCat.Homotopy.singularChainComplexFunctorObjMap`). -/
theorem relHomologyMap_eq_of_pairHomotopy {f g : PairMap X A Y B} (H : PairHomotopy f g) (n : ℕ) :
    relHomologyMap f n = relHomologyMap g n := by
  let H_X : TopCat.Homotopy (TopCat.ofHom f.toContinuousMap) (TopCat.ofHom g.toContinuousMap) :=
    H.toHomotopy
  let H_A : TopCat.Homotopy (TopCat.ofHom f.restrictSubspace) (TopCat.ofHom g.restrictSubspace) :=
    H.restrictSubspace
  let hChain := H_X.singularChainComplexFunctorObjMap Z2Cat
  let s (k : ℕ) : Mod2RelChain X A k →ₗ[ZMod 2] Mod2RelChain Y B (k + 1) :=
    Submodule.mapQ (subspaceChains X A k) (subspaceChains Y B (k + 1)) (hChain.hom k (k + 1)).hom
      (by
        rintro _ ⟨a, rfl⟩
        exact ⟨((H_A.singularChainComplexFunctorObjMap Z2Cat).hom k (k + 1)).hom a,
          (chainHomotopy_natural H k a).symm⟩)
  ext z
  obtain ⟨c, hc⟩ := relChainMk_surjective X A n z.1
  have hz : z = ⟨relChainMk X A n c, by rw [hc]; exact z.2⟩ := Subtype.ext hc.symm
  change relHomologyMap f n (relHomologyMk X A n z) = relHomologyMap g n (relHomologyMk X A n z)
  rw [hz, ← sub_eq_zero, relHomologyMap_mk, relHomologyMap_mk, ← map_sub, relHomologyMk_eq_zero_iff]
  refine ⟨s n (relChainMk X A n c), ?_⟩
  change relBoundary Y B n (relChainMk Y B (n + 1) ((hChain.hom n (n + 1)).hom c)) =
    relChainMk Y B n (chainMap f.toContinuousMap n c) -
      relChainMk Y B n (chainMap g.toContinuousMap n c)
  have hcomm := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hChain.comm n)) c
  cases n with
  | zero =>
    rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
      zero_add, ModuleCat.hom_add, ModuleCat.hom_comp] at hcomm
    have h1 : boundary Y 0 ((hChain.hom 0 1).hom c) =
        chainMap f.toContinuousMap 0 c - chainMap g.toContinuousMap 0 c :=
      eq_sub_of_add_eq hcomm.symm
    rw [relBoundary_mk, h1, map_sub]
  | succ n =>
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl),
      ModuleCat.hom_add, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp] at hcomm
    have hbd : boundary X n c ∈ subspaceChains X A n := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change relBoundary X A n (relChainMk X A (n + 1) c) = 0
      rw [hc]; exact z.2
    obtain ⟨a, ha⟩ := hbd
    have hs0 : relChainMk Y B (n + 1) ((hChain.hom n (n + 1)).hom (boundary X n c)) = 0 := by
      rw [← ha, chainHomotopy_natural H n a]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    have hq := congrArg (relChainMk Y B (n + 1)) hcomm
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at hq
    change relChainMk Y B (n + 1) (chainMap f.toContinuousMap (n + 1) c) =
      relChainMk Y B (n + 1) ((hChain.hom n (n + 1)).hom (boundary X n c)) +
        relChainMk Y B (n + 1) (boundary Y (n + 1) ((hChain.hom (n + 1) (n + 2)).hom c)) +
        relChainMk Y B (n + 1) (chainMap g.toContinuousMap (n + 1) c) at hq
    rw [hs0, zero_add] at hq
    rw [relBoundary_mk]
    exact eq_sub_of_add_eq hq.symm

/-- Pair homotopy invariance of mod-2 relative singular cohomology. -/
theorem relCohomologyMap_eq_of_pairHomotopy {f g : PairMap X A Y B} (H : PairHomotopy f g) (n : ℕ) :
    relCohomologyMap f n = relCohomologyMap g n := by
  refine LinearMap.ext fun x ↦ (relUniversalCoeffEquiv X A n).injective (LinearMap.ext fun z ↦ ?_)
  change relKroneckerEval X A n (relCohomologyMap f n x) z =
    relKroneckerEval X A n (relCohomologyMap g n x) z
  rw [relKroneckerEval_natural, relKroneckerEval_natural, relHomologyMap_eq_of_pairHomotopy H n]

end Naturality

/-! ### 3. Sanity Check on the Interval Pair `([0, 1], {0, 1})` -/

section IntervalSanityCheck

/-- The closed unit interval `[0, 1]`. -/
abbrev Interval : Type := unitInterval

/-- The boundary `{0, 1} ⊆ [0, 1]` of the unit interval. -/
def intervalBoundary : Set Interval := {0, 1}

/-- The standard 1-simplex `Δ¹ → [0, 1]` sending `t ↦ t 1`. -/
def intervalSimplex1 : SingularSimplex Interval 1 :=
  (TopCat.toSSetObjEquiv (TopCat.of Interval) (.op (SimplexCategory.mk 1))).symm
    ⟨fun t ↦ ⟨t.1 1, t.2.1 1, by
        have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
        linarith [t.2.1 0]⟩,
      ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _⟩

/-- The constant 0-simplex at `0 ∈ {0, 1}`. -/
def intervalEndpoint0 : SingularSimplex intervalBoundary 0 :=
  (TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0))).symm
    (ContinuousMap.const _ ⟨0, Or.inl rfl⟩)

/-- The constant 0-simplex at `1 ∈ {0, 1}`. -/
def intervalEndpoint1 : SingularSimplex intervalBoundary 0 :=
  (TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0))).symm
    (ContinuousMap.const _ ⟨1, Or.inr rfl⟩)

private lemma intervalSimplex1_face0 :
    (TopCat.toSSet.obj (TopCat.of Interval)).δ 0 intervalSimplex1 =
      (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion intervalBoundary))).app
        (.op (SimplexCategory.mk 0)) intervalEndpoint1 := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Interval) (.op (SimplexCategory.mk 0))).injective
  ext t
  have ht : t = stdSimplex.vertex (0 : Fin 1) := Subsingleton.elim _ _
  change ((stdSimplex.map (Fin.succAbove (0 : Fin 2)) t).1 1 : ℝ) = 1
  rw [ht, stdSimplex.map_vertex]; simp

private lemma intervalSimplex1_face1 :
    (TopCat.toSSet.obj (TopCat.of Interval)).δ 1 intervalSimplex1 =
      (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion intervalBoundary))).app
        (.op (SimplexCategory.mk 0)) intervalEndpoint0 := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Interval) (.op (SimplexCategory.mk 0))).injective
  ext t
  have ht : t = stdSimplex.vertex (0 : Fin 1) := Subsingleton.elim _ _
  change ((stdSimplex.map (Fin.succAbove (1 : Fin 2)) t).1 1 : ℝ) = 0
  rw [ht, stdSimplex.map_vertex]; simp

private lemma boundary_intervalSimplex1 :
    boundary Interval 0 (simplexChain intervalSimplex1) =
      chainMap (subspaceInclusion intervalBoundary) 0
        (simplexChain intervalEndpoint1 + simplexChain intervalEndpoint0) := by
  rw [boundary_simplexChain, Fin.sum_univ_two, map_add, chainMap_simplexChain,
    chainMap_simplexChain, intervalSimplex1_face0, intervalSimplex1_face1]

/-- The 1-simplex `[0, 1]` defines a relative 1-cycle in `Z_1([0, 1], {0, 1}; 𝔽₂)`. -/
def intervalFundamentalCycle : Mod2RelCycles Interval intervalBoundary 1 :=
  ⟨relChainMk Interval intervalBoundary 1 (simplexChain intervalSimplex1), by
    change relBoundary Interval intervalBoundary 0
      (relChainMk Interval intervalBoundary 1 (simplexChain intervalSimplex1)) = 0
    rw [relBoundary_mk, boundary_intervalSimplex1]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩⟩

/-- The fundamental relative 1-homology class `[[0, 1]] ∈ H_1([0, 1], {0, 1}; 𝔽₂)`. -/
def intervalFundamentalClass : Mod2RelHomology Interval intervalBoundary 1 :=
  relHomologyMk Interval intervalBoundary 1 intervalFundamentalCycle

/-- The connecting map sends `[[0, 1]]` to `[1] + [0] ∈ H_0({0, 1}; 𝔽₂)`. -/
theorem relBoundaryMap_intervalFundamentalClass :
    relBoundaryMap Interval intervalBoundary 0 intervalFundamentalClass =
      homologyMk intervalBoundary 0
        ⟨simplexChain intervalEndpoint1 + simplexChain intervalEndpoint0, trivial⟩ :=
  relBoundaryMap_spec intervalFundamentalCycle.2 boundary_intervalSimplex1.symm

/-- Indicator 0-cochain on `{0, 1}` evaluating to `1` at the endpoint `1` and `0` at `0`. -/
def indicatorOneCochain : Mod2Cochain intervalBoundary 0 :=
  (Finsupp.lift (ZMod 2) (ZMod 2) (SingularSimplex intervalBoundary 0) fun τ ↦
    if ((TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0)) τ)
        default).1 = (1 : Interval) then 1 else 0).comp
    (mod2ChainEquivFinsupp intervalBoundary 0).toLinearMap

@[simp] private lemma indicatorOneCochain_simplex (τ : SingularSimplex intervalBoundary 0) :
    indicatorOneCochain (simplexChain τ) =
      if ((TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0)) τ)
          default).1 = (1 : Interval) then 1 else 0 := by
  simp [indicatorOneCochain, Finsupp.lift_apply, Finsupp.sum_single_index]

private lemma intervalBoundary_simplex1_const (σ : SingularSimplex intervalBoundary 1) :
    ((TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0))
        ((TopCat.toSSet.obj (TopCat.of intervalBoundary)).δ 0 σ)) default).1 =
    ((TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0))
        ((TopCat.toSSet.obj (TopCat.of intervalBoundary)).δ 1 σ)) default).1 := by
  let f : C(stdSimplex ℝ (Fin 2), intervalBoundary) :=
    TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 1)) σ
  have hconn : _root_.IsConnected (Set.range (fun t ↦ (f t).1.1 : stdSimplex ℝ (Fin 2) → ℝ)) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image _
      (continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous)).continuousOn
  have hsub : Set.range (fun t ↦ (f t).1.1 : stdSimplex ℝ (Fin 2) → ℝ) ⊆ ({0, 1} : Set ℝ) := by
    rintro _ ⟨t, rfl⟩
    rcases (f t).2 with h0 | h1
    · left; exact congrArg Subtype.val h0
    · right; exact congrArg Subtype.val h1
  have h01 : ∀ x y : stdSimplex ℝ (Fin 2), (f x).1 = (f y).1 := by
    intro x y; apply Subtype.ext; by_contra hne
    have hboth : (0 : ℝ) ∈ Set.range (fun t ↦ (f t).1.1) ∧
        (1 : ℝ) ∈ Set.range (fun t ↦ (f t).1.1) := by
      rcases hsub ⟨x, rfl⟩ with hx | hx <;> rcases hsub ⟨y, rfl⟩ with hy | hy
      · exact (hne (hx.trans hy.symm)).elim
      · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      · exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
      · exact (hne (hx.trans hy.symm)).elim
    have hhalf : (1 / 2 : ℝ) ∈ Set.range (fun t ↦ (f t).1.1) :=
      hconn.isPreconnected.Icc_subset hboth.1 hboth.2 ⟨by norm_num, by norm_num⟩
    rcases hsub hhalf with h | h <;> norm_num at h
  exact h01 _ _

/-- The indicator 0-cochain of `{1}` is a 0-cocycle on `{0, 1}`. -/
def indicatorOneCocycle : Mod2Cocycles intervalBoundary 0 :=
  ⟨indicatorOneCochain, mod2Chain_lhom_ext fun σ ↦ by
    change indicatorOneCochain (boundary intervalBoundary 0 (simplexChain σ)) = 0
    rw [boundary_simplexChain, Fin.sum_univ_two, map_add,
      indicatorOneCochain_simplex, indicatorOneCochain_simplex,
      intervalBoundary_simplex1_const σ]
    generalize (if ((TopCat.toSSetObjEquiv (TopCat.of intervalBoundary)
        (.op (SimplexCategory.mk 0)) ((TopCat.toSSet.obj (TopCat.of intervalBoundary)).δ 1 σ))
        default).1 = (1 : Interval) then (1 : ZMod 2) else 0) = v
    fin_cases v <;> decide⟩

/-- The cohomology class `[1_{1}] ∈ H^0({0, 1}; 𝔽₂)`. -/
def indicatorOneClass : Mod2Cohomology intervalBoundary 0 :=
  cohomologyMk intervalBoundary 0 indicatorOneCocycle

/-- Sanity check: `⟨δ^* [1_{1}], [[0, 1]]⟩ = 1` in `ZMod 2`. -/
theorem relKroneckerEval_interval_sanity :
    relKroneckerEval Interval intervalBoundary 1
      (relCoboundaryMap Interval intervalBoundary 0 indicatorOneClass)
      intervalFundamentalClass = 1 := by
  rw [relKroneckerEval_relCoboundaryMap, relBoundaryMap_intervalFundamentalClass,
    indicatorOneClass, kroneckerEval_mk]
  change indicatorOneCochain (simplexChain intervalEndpoint1 + simplexChain intervalEndpoint0) = 1
  rw [map_add, indicatorOneCochain_simplex, indicatorOneCochain_simplex]
  have h1 : ((TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0))
      intervalEndpoint1) default).1 = (1 : Interval) := by simp [intervalEndpoint1]
  have h0 : ((TopCat.toSSetObjEquiv (TopCat.of intervalBoundary) (.op (SimplexCategory.mk 0))
      intervalEndpoint0) default).1 ≠ (1 : Interval) := by simp [intervalEndpoint0]
  simp [h1, h0]

theorem intervalFundamentalClass_ne_zero : intervalFundamentalClass ≠ 0 := by
  intro h; have h1 := relKroneckerEval_interval_sanity
  rw [h, map_zero] at h1; exact zero_ne_one h1

theorem relCoboundaryMap_indicatorOneClass_ne_zero :
    relCoboundaryMap Interval intervalBoundary 0 indicatorOneClass ≠ 0 := by
  intro h; have h1 := relKroneckerEval_interval_sanity
  rw [h, map_zero, LinearMap.zero_apply] at h1; exact zero_ne_one h1

theorem relBoundaryMap_intervalFundamentalClass_ne_zero :
    relBoundaryMap Interval intervalBoundary 0 intervalFundamentalClass ≠ 0 := by
  intro h; have h1 := relKroneckerEval_interval_sanity
  rw [relKroneckerEval_relCoboundaryMap, h, map_zero] at h1; exact zero_ne_one h1

end IntervalSanityCheck

end

end SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
