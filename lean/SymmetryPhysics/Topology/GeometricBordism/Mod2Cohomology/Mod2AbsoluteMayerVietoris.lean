/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2ExcisionMayerVietoris

/-!
# Natural Absolute Mod-2 Mayer–Vietoris Sequence

Building unconditionally on `Mod2ExcisionMayerVietoris` and `SingularSubdivision`, this module
establishes:

1. **Small-chains quasi-isomorphism onto open unions (`smallToUnion`, `smallToUnion_quasiIso`):**
   For any open subsets `U, V : Set X`, the canonical chain map
   `smallChains (TopCat.of X) {U, V} ⟶ C_*(U ∪ V; 𝔽₂)` is a quasi-isomorphism.
2. **Exactness transport (`exact_of_linearEquiv`):** Transports `LinearMap.range f' = LinearMap.ker g'`
   across `ZMod 2`-linear equivalences.
3. **Natural absolute Mayer–Vietoris on `Mod2Homology`:** Exactness at all three positions
   (`absMV_exact_at_prod`, `absMV_exact_at_union`, `absMV_exact_at_inter`), degree-`0`
   surjectivity (`absMVSum_zero_surjective`), and naturality of the connecting homomorphism
   (`absMVConnecting_natural`) for open inclusions `U₁ ⊆ U₂`, `V₁ ⊆ V₂`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits HomologicalComplex
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Inclusion Helpers, Exactness Transport, and `smallToUnion` -/

/-- Continuous inclusion `↥S → ↥T` induced by `S ⊆ T`. -/
def subsetIncl {X : Type} [TopologicalSpace X] {S T : Set X} (hST : S ⊆ T) : C(↥S, ↥T) :=
  ⟨fun x ↦ ⟨x.1, hST x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Pair map `(X, A) → (X, B)` induced by `A ⊆ B`. -/
def relInclPairMap {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) :
    PairMap X A X B :=
  ⟨ContinuousMap.id X, fun _ hx ↦ hAB hx⟩

/-- Transport exactness (`range = ker`) across `ZMod 2`-linear equivalences. -/
lemma exact_of_linearEquiv {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup A'] [Module (ZMod 2) A']
    [AddCommGroup B'] [Module (ZMod 2) B'] [AddCommGroup C'] [Module (ZMod 2) C']
    {f : A →ₗ[ZMod 2] B} {g : B →ₗ[ZMod 2] C}
    {f' : A' →ₗ[ZMod 2] B'} {g' : B' →ₗ[ZMod 2] C'}
    (eA : A ≃ₗ[ZMod 2] A') (eB : B ≃ₗ[ZMod 2] B') (eC : C ≃ₗ[ZMod 2] C')
    (hf : ∀ a, eB (f a) = f' (eA a)) (hg : ∀ b, eC (g b) = g' (eB b))
    (hex : LinearMap.range f' = LinearMap.ker g') :
    LinearMap.range f = LinearMap.ker g := by
  ext b
  have hker : b ∈ LinearMap.ker g ↔ eB b ∈ LinearMap.ker g' := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← map_eq_zero_iff eC eC.injective, hg]
  rw [hker, ← hex]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨eA a, (hf a).symm⟩
  · rintro ⟨a', ha'⟩; refine ⟨eA.symm a', eB.injective ?_⟩
    rw [hf, eA.apply_symm_apply, ha']

lemma isSmall_range_subset_union {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of X)).obj (.op (SimplexCategory.mk n))}
    (hσ : IsSmall (pairCover (X := TopCat.of X) U V) σ) :
    Set.range ((TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n)) σ) ⊆ U ∪ V := by
  rcases hσ with ⟨b, hb⟩; cases b
  · exact hb.trans Set.subset_union_right
  · exact hb.trans Set.subset_union_left

private def smallToUnionSSet {X : Type} [TopologicalSpace X] (U V : Set X) :
    smallSSet (TopCat.of X) (pairCover (X := TopCat.of X) U V) ⟶
      TopCat.toSSet.obj (TopCat.of ↥(U ∪ V : Set X)) where
  app n := TypeCat.ofHom fun σ ↦
    liftSimplexToSubspace (X := TopCat.of X) (S := U ∪ V) (n := n.unop.len) σ.1
      (isSmall_range_subset_union σ.2)
  naturality _ _ _ := by
    ext σ; apply ((TopCat.of ↥(U ∪ V : Set X)).toSSetObjEquiv _).injective; ext t; rfl

/-- Chain map `smallChains (TopCat.of X) {U, V} ⟶ C_*(U ∪ V; 𝔽₂)`. -/
def smallToUnion {X : Type} [TopologicalSpace X] (U V : Set X) :
    smallChains (TopCat.of X) (pairCover (X := TopCat.of X) U V) ⟶
      singularChainComplex (TopCat.of ↥(U ∪ V : Set X)) :=
  SSet.chainComplexMap (smallToUnionSSet U V) (ModuleCat.of (ZMod 2) (ZMod 2))

lemma smallToUnion_comp_subspaceIncl {X : Type} [TopologicalSpace X] (U V : Set X) :
    smallToUnion U V ≫ singularChainMap (SingularSubdivision.subspaceIncl (X := TopCat.of X) (U ∪ V)) =
      smallChainsIncl (TopCat.of X) (pairCover (X := TopCat.of X) U V) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ← Category.assoc]
  dsimp only [smallToUnion, singularChainMap, smallChainsIncl]
  rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl

/-- For open `U, V : Set X`, `smallToUnion U V : smallChains X {U, V} ⟶ C_*(U ∪ V)` is a
quasi-isomorphism. -/
theorem smallToUnion_quasiIso {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) : QuasiIso (smallToUnion U V) := by
  let Y := TopCat.of ↥(U ∪ V : Set X)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  have hCov' : (⋃ b : Bool, interior (pairCover (X := Y) U' V' b)) = Set.univ :=
    pairCover_interior_eq_univ (X := Y) (U := U') (V := V') (by
      rw [(hU.preimage continuous_subtype_val).interior_eq,
        (hV.preimage continuous_subtype_val).interior_eq]
      ext ⟨x, hx⟩; simpa [U', V'] using hx)
  let toSmall' : smallSSet (TopCat.of X) (pairCover (X := TopCat.of X) U V) ⟶
      smallSSet Y (pairCover (X := Y) U' V') :=
    { app := fun n ↦ TypeCat.ofHom fun σ ↦
        ⟨liftSimplexToSubspace (X := TopCat.of X) (S := U ∪ V) (n := n.unop.len) σ.1
            (isSmall_range_subset_union σ.2), by
          rcases σ.2 with ⟨b, hb⟩; refine ⟨b, ?_⟩
          rintro ⟨x, hx⟩ ⟨t, ht⟩
          have htx : (TopCat.of X).toSSetObjEquiv (.op (SimplexCategory.mk n.unop.len)) σ.1 t = x :=
            congrArg Subtype.val ht
          cases b <;> simpa [pairCover, U', V', ← htx] using hb ⟨t, rfl⟩⟩
      naturality := fun _ _ _ ↦ by
        ext σ; apply Subtype.ext; apply (Y.toSSetObjEquiv _).injective; ext t; rfl }
  let fromSmall' : smallSSet Y (pairCover (X := Y) U' V') ⟶
      smallSSet (TopCat.of X) (pairCover (X := TopCat.of X) U V) :=
    { app := fun n ↦ TypeCat.ofHom fun τ ↦
        ⟨(TopCat.toSSet.map (SingularSubdivision.subspaceIncl (X := TopCat.of X) (U ∪ V))).app n τ.1, by
          rcases τ.2 with ⟨b, hb⟩; refine ⟨b, ?_⟩
          rintro x ⟨t, rfl⟩; have ht := hb ⟨t, rfl⟩; cases b <;> exact ht⟩
      naturality := fun _ _ _ ↦ by
        ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  let hiso : smallSSet (TopCat.of X) (pairCover (X := TopCat.of X) U V) ≅
      smallSSet Y (pairCover (X := Y) U' V') :=
    { hom := toSmall', inv := fromSmall'
      hom_inv_id := by
        ext n σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl
      inv_hom_id := by
        ext n τ; apply Subtype.ext; apply (Y.toSSetObjEquiv _).injective; ext t; rfl }
  let eC : smallChains (TopCat.of X) (pairCover (X := TopCat.of X) U V) ≅
      smallChains Y (pairCover (X := Y) U' V') :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso hiso
  have hfac : smallToUnion U V = eC.hom ≫ smallChainsIncl Y (pairCover (X := Y) U' V') := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc]
    change _ ≫ (SSet.chainComplexMap (smallToUnionSSet U V) _).f n =
      (_ ≫ (SSet.chainComplexMap toSmall' _).f n) ≫ (SSet.chainComplexMap (smallSSetIncl Y _) _).f n
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
  rw [quasiIso_iff]; intro k
  rw [quasiIsoAt_iff_isIso_homologyMap, hfac, HomologicalComplex.homologyMap_comp]
  have : IsIso (HomologicalComplex.homologyMap eC.hom k) :=
    inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor _ _ k).map eC.hom))
  have : IsIso (HomologicalComplex.homologyMap (smallChainsIncl Y (pairCover (X := Y) U' V')) k) :=
    inferInstanceAs (IsIso (smallChainsHomologyIso Y (pairCover (X := Y) U' V') hCov' k).hom)
  infer_instance

private def smallToUnionHomologyIso {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    (smallChains (TopCat.of X) (pairCover (X := TopCat.of X) U V)).homology k ≅
      (singularChainComplex (TopCat.of ↥(U ∪ V : Set X))).homology k :=
  haveI : QuasiIsoAt (smallToUnion U V) k := (quasiIso_iff (smallToUnion U V)).mp
    (smallToUnion_quasiIso hU hV) k
  haveI : IsIso (HomologicalComplex.homologyMap (smallToUnion U V) k) :=
    (quasiIsoAt_iff_isIso_homologyMap (smallToUnion U V) k).mp inferInstance
  asIso (HomologicalComplex.homologyMap (smallToUnion U V) k)

/-! ### 2. Natural Absolute Mayer–Vietoris on `Mod2Homology` -/

/-- `H_k(U ∩ V; 𝔽₂) → H_k(U; 𝔽₂) × H_k(V; 𝔽₂)`. -/
def absMVIncl {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    Mod2Homology ↥(U ∩ V : Set X) k →ₗ[ZMod 2] Mod2Homology ↥U k × Mod2Homology ↥V k :=
  LinearMap.prod (homologyMap (subsetIncl Set.inter_subset_left) k)
    (homologyMap (subsetIncl Set.inter_subset_right) k)

/-- `H_k(U; 𝔽₂) × H_k(V; 𝔽₂) → H_k(U ∪ V; 𝔽₂)`. -/
def absMVSum {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    Mod2Homology ↥U k × Mod2Homology ↥V k →ₗ[ZMod 2] Mod2Homology ↥(U ∪ V : Set X) k :=
  LinearMap.coprod (homologyMap (subsetIncl Set.subset_union_left) k)
    (homologyMap (subsetIncl Set.subset_union_right) k)

private def mod2HomologyEquivComplex {X : Type} [TopologicalSpace X] (k : ℕ) :
    Mod2Homology X k ≃ₗ[ZMod 2] (singularChainComplex (TopCat.of X)).homology k :=
  (mod2HomologyEquivHMod2 X k).trans (isoToLinearEquiv (singularHomologyIsoHMod2 X k).symm)

private lemma mod2HomologyEquivComplex_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (x : Mod2Homology X k) :
    (HomologicalComplex.homologyMap (singularChainMap (TopCat.ofHom f)) k).hom
        (mod2HomologyEquivComplex k x) =
      mod2HomologyEquivComplex k (homologyMap f k x) :=
  mod2HomologyEquivHMod2_natural f k x

private def absMVProdEquiv {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    (Mod2Homology ↥U k × Mod2Homology ↥V k) ≃ₗ[ZMod 2]
      (singularChainComplex (TopCat.of ↥U) ⊞ singularChainComplex (TopCat.of ↥V)).homology k :=
  ((mod2HomologyEquivComplex k).prodCongr (mod2HomologyEquivComplex k)).trans
    (isoToLinearEquiv (homologyBiprodIsoProd k).symm)

private def absMVSmallEquiv {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    Mod2Homology ↥(U ∪ V : Set X) k ≃ₗ[ZMod 2]
      (smallChains (TopCat.of X) (pairCover (X := TopCat.of X) U V)).homology k :=
  (mod2HomologyEquivComplex k).trans (isoToLinearEquiv (smallToUnionHomologyIso hU hV k).symm)

/-- Absolute Mayer–Vietoris connecting homomorphism `H_{k+1}(U ∪ V; 𝔽₂) →ₗ H_k(U ∩ V; 𝔽₂)`. -/
def absMVConnecting {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    Mod2Homology ↥(U ∪ V : Set X) (k + 1) →ₗ[ZMod 2] Mod2Homology ↥(U ∩ V : Set X) k :=
  ((mod2HomologyEquivComplex k).symm.toLinearMap.comp
    ((mayerVietorisShortComplex_shortExact (X := TopCat.of X) U V).δ (k + 1) k
      (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)).hom).comp
    (absMVSmallEquiv hU hV (k + 1)).toLinearMap

private lemma absMV_comm_f {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ)
    (x : Mod2Homology ↥(U ∩ V : Set X) k) :
    absMVProdEquiv U V k (absMVIncl U V k x) =
      (HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).f k).hom
        (mod2HomologyEquivComplex k x) := by
  apply (isoToLinearEquiv (homologyBiprodIsoProd k)).injective
  have hinv : (homologyBiprodIsoProd k).hom.hom (absMVProdEquiv U V k (absMVIncl U V k x)) =
      (mod2HomologyEquivComplex k (absMVIncl U V k x).1,
        mod2HomologyEquivComplex k (absMVIncl U V k x).2) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (homologyBiprodIsoProd k).inv_hom_id) _
  let iL : TopCat.of ↥(U ∩ V : Set X) ⟶ TopCat.of ↥U := TopCat.ofHom (subsetIncl Set.inter_subset_left)
  let iR : TopCat.of ↥(U ∩ V : Set X) ⟶ TopCat.of ↥V := TopCat.ofHom (subsetIncl Set.inter_subset_right)
  have h1 := congrArg (fun φ : singularChainComplex (TopCat.of ↥(U ∩ V : Set X)) ⟶
      singularChainComplex (TopCat.of ↥U) ↦ (HomologicalComplex.homologyMap φ k).hom
        (mod2HomologyEquivComplex k x)) (biprod.lift_fst (singularChainMap iL) (singularChainMap iR))
  have h2 := congrArg (fun φ : singularChainComplex (TopCat.of ↥(U ∩ V : Set X)) ⟶
      singularChainComplex (TopCat.of ↥V) ↦ (HomologicalComplex.homologyMap φ k).hom
        (mod2HomologyEquivComplex k x)) (biprod.lift_snd (singularChainMap iL) (singularChainMap iR))
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  exact hinv.trans (Prod.ext (h1.trans (mod2HomologyEquivComplex_natural _ k x)).symm
    (h2.trans (mod2HomologyEquivComplex_natural _ k x)).symm)

private lemma absMV_comm_g {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ)
    (p : Mod2Homology ↥U k × Mod2Homology ↥V k) :
    absMVSmallEquiv hU hV k (absMVSum U V k p) =
      (HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k).hom
        (absMVProdEquiv U V k p) := by
  let CU := singularChainComplex (TopCat.of ↥U); let CV := singularChainComplex (TopCat.of ↥V)
  have hl : (biprod.inl : CU ⟶ CU ⊞ CV) ≫ (mayerVietorisShortComplex (X := TopCat.of X) U V).g ≫
      smallToUnion U V = singularChainMap (TopCat.ofHom (subsetIncl Set.subset_union_left)) := by
    rw [← Category.assoc, show (biprod.inl : CU ⟶ CU ⊞ CV) ≫
      (mayerVietorisShortComplex (X := TopCat.of X) U V).g =
      pairLeftIncl (X := TopCat.of X) U V from biprod.inl_desc _ _]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc]
    dsimp only [pairLeftIncl, smallToUnion, singularChainMap]
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
  have hr : (biprod.inr : CV ⟶ CU ⊞ CV) ≫ (mayerVietorisShortComplex (X := TopCat.of X) U V).g ≫
      smallToUnion U V = singularChainMap (TopCat.ofHom (subsetIncl Set.subset_union_right)) := by
    rw [← Category.assoc, show (biprod.inr : CV ⟶ CU ⊞ CV) ≫
      (mayerVietorisShortComplex (X := TopCat.of X) U V).g =
      pairRightIncl (X := TopCat.of X) U V from biprod.inr_desc _ _]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [HomologicalComplex.comp_f, ← Category.assoc]
    dsimp only [pairRightIncl, smallToUnion, singularChainMap]
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]; rfl
  apply (isoToLinearEquiv (smallToUnionHomologyIso hU hV k)).injective
  have hinv : (smallToUnionHomologyIso hU hV k).hom.hom (absMVSmallEquiv hU hV k (absMVSum U V k p)) =
      mod2HomologyEquivComplex k (absMVSum U V k p) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (smallToUnionHomologyIso hU hV k).inv_hom_id) _
  have h1 := congrArg (fun φ : CU ⟶ singularChainComplex (TopCat.of ↥(U ∪ V : Set X)) ↦
    (HomologicalComplex.homologyMap φ k).hom (mod2HomologyEquivComplex k p.1)) hl
  have h2 := congrArg (fun φ : CV ⟶ singularChainComplex (TopCat.of ↥(U ∪ V : Set X)) ↦
    (HomologicalComplex.homologyMap φ k).hom (mod2HomologyEquivComplex k p.2)) hr
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  have hR : (smallToUnionHomologyIso hU hV k).hom.hom
      ((HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k).hom
        (absMVProdEquiv U V k p)) =
      (HomologicalComplex.homologyMap (smallToUnion U V) k).hom
        ((HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g k).hom
          ((HomologicalComplex.homologyMap (biprod.inl : CU ⟶ CU ⊞ CV) k).hom (mod2HomologyEquivComplex k p.1) +
           (HomologicalComplex.homologyMap (biprod.inr : CV ⟶ CU ⊞ CV) k).hom (mod2HomologyEquivComplex k p.2))) := by
    simp only [smallToUnionHomologyIso, asIso_hom]; rfl
  refine hinv.trans (Eq.symm (hR.trans ?_))
  rw [map_add, map_add, h1, h2, mod2HomologyEquivComplex_natural, mod2HomologyEquivComplex_natural,
    ← map_add]; rfl

private lemma absMV_comm_δ {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) (y : Mod2Homology ↥(U ∪ V : Set X) (k + 1)) :
    mod2HomologyEquivComplex k (absMVConnecting hU hV k y) =
      ((mayerVietorisShortComplex_shortExact (X := TopCat.of X) U V).δ (k + 1) k
        (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)).hom (absMVSmallEquiv hU hV (k + 1) y) :=
  (mod2HomologyEquivComplex k).apply_symm_apply _

theorem absMVSum_zero_surjective {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) : Function.Surjective (absMVSum U V 0) := by
  have hSE := mayerVietorisShortComplex_shortExact (X := TopCat.of X) U V
  have := hSE.epi_g
  have hEpi : Epi (HomologicalComplex.homologyMap (mayerVietorisShortComplex (X := TopCat.of X) U V).g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp)
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hEpi
  intro y; obtain ⟨w, hw⟩ := hsurj (absMVSmallEquiv hU hV 0 y)
  refine ⟨(absMVProdEquiv U V 0).symm w, (absMVSmallEquiv hU hV 0).injective ?_⟩
  rw [absMV_comm_g hU hV 0, LinearEquiv.apply_symm_apply, hw]

theorem absMV_exact_at_prod {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.range (absMVIncl U V k) = LinearMap.ker (absMVSum U V k) :=
  exact_of_linearEquiv (mod2HomologyEquivComplex k) (absMVProdEquiv U V k)
    (absMVSmallEquiv hU hV k) (absMV_comm_f U V k) (absMV_comm_g hU hV k)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((mayerVietorisShortComplex_shortExact (X := TopCat.of X) U V).homology_exact₂ k))

theorem absMV_exact_at_union {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.range (absMVSum U V (k + 1)) = LinearMap.ker (absMVConnecting hU hV k) :=
  exact_of_linearEquiv (absMVProdEquiv U V (k + 1)) (absMVSmallEquiv hU hV (k + 1))
    (mod2HomologyEquivComplex k) (absMV_comm_g hU hV (k + 1)) (absMV_comm_δ hU hV k)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((mayerVietorisShortComplex_shortExact (X := TopCat.of X) U V).homology_exact₃ (k + 1) k
        (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)))

theorem absMV_exact_at_inter {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.range (absMVConnecting hU hV k) = LinearMap.ker (absMVIncl U V k) :=
  exact_of_linearEquiv (absMVSmallEquiv hU hV (k + 1)) (mod2HomologyEquivComplex k)
    (absMVProdEquiv U V k) (absMV_comm_δ hU hV k) (absMV_comm_f U V k)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((mayerVietorisShortComplex_shortExact (X := TopCat.of X) U V).homology_exact₁ (k + 1) k
        (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)))

/-- Naturality of the absolute Mayer–Vietoris connecting homomorphism for open inclusions
`U₁ ⊆ U₂` and `V₁ ⊆ V₂`. -/
theorem absMVConnecting_natural {X : Type} [TopologicalSpace X] {U₁ V₁ U₂ V₂ : Set X}
    (hU₁ : IsOpen U₁) (hV₁ : IsOpen V₁) (hU₂ : IsOpen U₂) (hV₂ : IsOpen V₂)
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) (k : ℕ) (y : Mod2Homology ↥(U₁ ∪ V₁ : Set X) (k + 1)) :
    homologyMap (subsetIncl (Set.inter_subset_inter hU hV)) k (absMVConnecting hU₁ hV₁ k y) =
      absMVConnecting hU₂ hV₂ k (homologyMap (subsetIncl (Set.union_subset_union hU hV)) (k + 1) y) := by
  let τ₁ := singularChainMap (TopCat.ofHom (subsetIncl (Set.inter_subset_inter hU hV)))
  let τ₂ := biprod.map (singularChainMap (TopCat.ofHom (subsetIncl hU)))
    (singularChainMap (TopCat.ofHom (subsetIncl hV)))
  let τ₃SSet : smallSSet (TopCat.of X) (pairCover (X := TopCat.of X) U₁ V₁) ⟶
      smallSSet (TopCat.of X) (pairCover (X := TopCat.of X) U₂ V₂) :=
    { app := fun _ ↦ TypeCat.ofHom fun σ ↦ ⟨σ.1, by
        rcases σ.2 with ⟨b, hb⟩; cases b
        · exact ⟨false, hb.trans hV⟩
        · exact ⟨true, hb.trans hU⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  let τ₃ := SSet.chainComplexMap τ₃SSet (ModuleCat.of (ZMod 2) (ZMod 2))
  let φ : mayerVietorisShortComplex (X := TopCat.of X) U₁ V₁ ⟶
      mayerVietorisShortComplex (X := TopCat.of X) U₂ V₂ :=
    { τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃
      comm₁₂ := by
        apply biprod.hom_ext
        · dsimp only [mayerVietorisShortComplex, τ₁, τ₂]
          rw [Category.assoc, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, biprod.lift_fst]
          refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
            ← Category.assoc]; dsimp only [singularChainMap]
          rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
            SSet.ι_chainComplexMap_f]; rfl
        · dsimp only [mayerVietorisShortComplex, τ₁, τ₂]
          rw [Category.assoc, Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, biprod.lift_snd]
          refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
            ← Category.assoc]; dsimp only [singularChainMap]
          rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
            SSet.ι_chainComplexMap_f]; rfl
      comm₂₃ := by
        apply biprod.hom_ext'
        · dsimp only [mayerVietorisShortComplex, τ₂, τ₃]
          rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
          refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
            ← Category.assoc]; dsimp only [singularChainMap, pairLeftIncl]
          rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
            SSet.ι_chainComplexMap_f]; rfl
        · dsimp only [mayerVietorisShortComplex, τ₂, τ₃]
          rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
          refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun τ ↦ ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
            ← Category.assoc]; dsimp only [singularChainMap, pairRightIncl]
          rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
            SSet.ι_chainComplexMap_f]; rfl }
  have hnat := HomologicalComplex.HomologySequence.δ_naturality φ
    (mayerVietorisShortComplex_shortExact (X := TopCat.of X) U₁ V₁)
    (mayerVietorisShortComplex_shortExact (X := TopCat.of X) U₂ V₂)
    (k + 1) k (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)
  have hτ₃ : τ₃ ≫ smallToUnion U₂ V₂ =
      smallToUnion U₁ V₁ ≫ singularChainMap (TopCat.ofHom (subsetIncl (Set.union_subset_union hU hV))) := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc]
    dsimp only [τ₃, smallToUnion, singularChainMap]
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
      SSet.ι_chainComplexMap_f]; rfl
  have hτ₃H : (smallToUnionHomologyIso hU₁ hV₁ (k + 1)).inv ≫ HomologicalComplex.homologyMap τ₃ (k + 1) =
      HomologicalComplex.homologyMap (singularChainMap (TopCat.ofHom (subsetIncl (Set.union_subset_union hU hV)))) (k + 1) ≫
        (smallToUnionHomologyIso hU₂ hV₂ (k + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [smallToUnionHomologyIso, asIso_hom]
    exact (HomologicalComplex.homologyMap_comp _ _ (k + 1)).symm.trans
      ((congrArg (fun f ↦ HomologicalComplex.homologyMap f (k + 1)) hτ₃).trans
        (HomologicalComplex.homologyMap_comp _ _ (k + 1)))
  apply (mod2HomologyEquivComplex k).injective
  rw [← mod2HomologyEquivComplex_natural, absMV_comm_δ, absMV_comm_δ]
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) (absMVSmallEquiv hU₁ hV₁ (k + 1) y)
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hτ₃H) (mod2HomologyEquivComplex (k + 1) y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  refine h1.trans (congrArg _ ?_)
  change (HomologicalComplex.homologyMap τ₃ (k + 1)).hom
      ((smallToUnionHomologyIso hU₁ hV₁ (k + 1)).inv.hom (mod2HomologyEquivComplex (k + 1) y)) =
    (smallToUnionHomologyIso hU₂ hV₂ (k + 1)).inv.hom
      (mod2HomologyEquivComplex (k + 1) (homologyMap (subsetIncl (Set.union_subset_union hU hV)) (k + 1) y))
  rw [h2, mod2HomologyEquivComplex_natural]

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
