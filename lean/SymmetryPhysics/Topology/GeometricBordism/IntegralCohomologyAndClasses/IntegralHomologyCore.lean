/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCapProduct
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralOpenPair

/-!
# Integral Homology Pair Exact Sequence, Excision, and Homotopy Invariance

Builds on `IntegralCapProduct` and `IntegralOpenPair` to establish:
1. **Chain-complex bridge, small chains, and homotopy invariance:** `intChainEquivComplex`,
   `intSmallSSetIncl_homology_bijective`, `intTopHomologyMap_eq_of_homotopy`, and
   `intTopRelHomologyMap_eq_of_pairHomotopy`.
2. **Homology pair long exact sequence, five-lemma criterion, and excision:** `intHomIncl`,
   `intHomQuot`, `intHomBoundaryConnect`, exactness at all three terms,
   `intRelHomologyMap_bijective_of_pair`, `intTopRelHomologyMap_bijective_of_subspace_iso`, and
   `intTopRelHomology_excision_open`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Functor.LaxMonoidal
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.IntegralSmallChains
open scoped BigOperators

/-! ### 1. Chain-Complex Bridge, Small Chains, and Homotopy Invariance -/

private def intChainToComplex (S : SSet.{0}) (n : ℕ) : IntChain S n →ₗ[ℤ] (S.chainComplex ZModObj).X n :=
  Finsupp.linearCombination ℤ fun σ => (S.ιChainComplex (R := ZModObj) σ).hom (1 : ℤ)

private def complexToIntChain (S : SSet.{0}) (n : ℕ) : (S.chainComplex ZModObj).X n ⟶ ModuleCat.of ℤ (IntChain S n) :=
  intDescChain fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (IntChain S n) (intSimplexChain S σ))

/-- Canonical `ℤ`-linear equivalence `IntChain S n ≃ₗ[ℤ] (S.chainComplex ZModObj).X n`. -/
def intChainEquivComplex (S : SSet.{0}) (n : ℕ) : IntChain S n ≃ₗ[ℤ] (S.chainComplex ZModObj).X n :=
  LinearEquiv.ofLinearMap (intChainToComplex S n) (complexToIntChain S n).hom
    (congrArg ModuleCat.Hom.hom <| SSet.chainComplex_hom_ext fun σ => ModuleCat.hom_ext <| LinearMap.ext_ring <| by
      change intChainToComplex S n ((S.ιChainComplex (R := ZModObj) σ ≫ complexToIntChain S n).hom 1) = (S.ιChainComplex (R := ZModObj) σ).hom 1
      rw [complexToIntChain, ι_intDescChain]; simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, intSimplexChain,
        intChainToComplex, Finsupp.linearCombination_single]; exact @one_smul ℤ _ _ (((S.chainComplex ZModObj).X n).isModule.toMulAction) _)
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring <| by
      change (complexToIntChain S n).hom (intChainToComplex S n (Finsupp.single σ 1)) = Finsupp.single σ 1
      simp only [intChainToComplex, Finsupp.linearCombination_single]
      rw [@one_smul ℤ _ _ (((S.chainComplex ZModObj).X n).isModule.toMulAction) _]
      change (S.ιChainComplex (R := ZModObj) σ ≫ complexToIntChain S n).hom 1 = Finsupp.single σ 1
      rw [complexToIntChain, ι_intDescChain]; simp [intSimplexChain])

lemma intChainEquivComplex_single (S : SSet.{0}) (n : ℕ) (σ : S _⦋n⦌) (r : ℤ) :
    intChainEquivComplex S n (Finsupp.single σ r) = (S.ιChainComplex (R := ZModObj) σ).hom r := by
  change Finsupp.linearCombination ℤ (fun τ => (S.ιChainComplex (R := ZModObj) τ).hom 1) (Finsupp.single σ r) = _
  rw [Finsupp.linearCombination_single]
  exact ((S.ιChainComplex (R := ZModObj) σ).hom.map_smul r (1 : ℤ)).symm.trans (by simp)

lemma intChainEquivComplex_boundary (S : SSet.{0}) (n : ℕ) (z : IntChain S (n + 1)) :
    intChainEquivComplex S n (intBoundary S n z) = ((S.chainComplex ZModObj).d (n + 1) n).hom (intChainEquivComplex S (n + 1) z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => by
    rw [intBoundary_single, map_sum, intChainEquivComplex_single]
    have hd := congrArg (fun φ => φ.hom r) (SSet.ιChainComplex_d (X := S) (R := ZModObj) (n := n) σ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul] at hd
    rw [hd]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [intChainEquivComplex_single]
    have hmul : (-1 : ℤ) ^ i.val * r = ((-1 : ℤ) ^ i.val) • r := by rw [zsmul_eq_mul, Int.cast_id]
    rw [hmul]; exact map_zsmul (S.ιChainComplex (R := ZModObj) (S.δ i σ)).hom ((-1 : ℤ) ^ i.val) r

private def complexChainMap {S₁ S₂ : SSet.{0}} (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj) (n : ℕ) : IntChain S₁ n →ₗ[ℤ] IntChain S₂ n :=
  (intChainEquivComplex S₂ n).symm.toLinearMap.comp ((f.f n).hom.comp (intChainEquivComplex S₁ n).toLinearMap)

private lemma complexChainMap_boundary {S₁ S₂ : SSet.{0}} (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj) (n : ℕ) (z : IntChain S₁ (n + 1)) :
    complexChainMap f n (intBoundary S₁ n z) = intBoundary S₂ n (complexChainMap f (n + 1) z) := by
  apply (intChainEquivComplex S₂ n).injective
  simp only [complexChainMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, intChainEquivComplex_boundary]
  exact (congrArg (fun φ => φ.hom (intChainEquivComplex S₁ (n + 1) z)) (f.comm (n + 1) n)).symm

private def complexHomologyMap {S₁ S₂ : SSet.{0}} (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj) (n : ℕ) : IntHomology S₁ n →ₗ[ℤ] IntHomology S₂ n :=
  Submodule.mapQ _ _ ((complexChainMap f n).restrict fun z hz => by
      cases n with
      | zero => trivial
      | succ k => change intBoundary S₂ k (complexChainMap f (k + 1) z) = 0; rw [← complexChainMap_boundary, show intBoundary S₁ k z = 0 from hz, map_zero])
    (by rintro _ ⟨w, rfl⟩; exact ⟨complexChainMap f (n + 1) w, Subtype.ext (complexChainMap_boundary f n w).symm⟩)

private lemma complexHomologyMap_eq_of_homotopy {S₁ S₂ : SSet.{0}} {f g : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj} (h : Homotopy f g) (n : ℕ) :
    complexHomologyMap f n = complexHomologyMap g n := by
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change intHomologyMk S₂ n _ = intHomologyMk S₂ n _; rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(intChainEquivComplex S₂ (n + 1)).symm ((h.hom n (n + 1)).hom (intChainEquivComplex S₁ n z.1)), Subtype.ext ?_⟩
  apply (intChainEquivComplex S₂ n).injective
  change intChainEquivComplex S₂ n (intBoundary S₂ n _) = intChainEquivComplex S₂ n (complexChainMap f n z.1 - complexChainMap g n z.1)
  rw [intChainEquivComplex_boundary, LinearEquiv.apply_symm_apply]
  have hcomm := congrArg (fun φ => φ.hom (intChainEquivComplex S₁ n z.1)) (h.comm n)
  simp only [ModuleCat.hom_add, LinearMap.add_apply] at hcomm
  have hdNext : (dNext n h.hom).hom (intChainEquivComplex S₁ n z.1) = 0 := by
    cases n with
    | zero => rw [dNext_eq_zero h.hom 0 (by simp)]; rfl
    | succ k =>
      rw [dNext_eq h.hom (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)]
      change (h.hom k (k + 1)).hom (((S₁.chainComplex ZModObj).d (k + 1) k).hom (intChainEquivComplex S₁ (k + 1) z.1)) = 0
      rw [← intChainEquivComplex_boundary, show intBoundary S₁ k z.1 = 0 from z.2, map_zero, map_zero]
  have hprev : (prevD n h.hom).hom (intChainEquivComplex S₁ n z.1) = ((S₂.chainComplex ZModObj).d (n + 1) n).hom ((h.hom n (n + 1)).hom (intChainEquivComplex S₁ n z.1)) := by
    rw [prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]; rfl
  rw [hdNext, zero_add, hprev] at hcomm; rw [map_sub]
  simp only [complexChainMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]; rw [hcomm, add_sub_cancel_right]

private lemma complexHomologyMap_sset {S₁ S₂ : SSet.{0}} (φ : S₁ ⟶ S₂) (n : ℕ) : complexHomologyMap (SSet.chainComplexMap φ ZModObj) n = intHomologyMap φ n :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun z => congrArg (intHomologyMk S₂ n) (Subtype.ext <| (intChainEquivComplex S₂ n).injective <| by
    change intChainEquivComplex S₂ n ((intChainEquivComplex S₂ n).symm (((SSet.chainComplexMap φ ZModObj).f n).hom (intChainEquivComplex S₁ n z.1))) = intChainEquivComplex S₂ n (intChainMap φ n z.1)
    rw [LinearEquiv.apply_symm_apply]
    refine Finsupp.induction_linear z.1 (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => ?_
    rw [intChainMap_single, intChainEquivComplex_single, intChainEquivComplex_single]
    change (S₁.ιChainComplex (R := ZModObj) σ ≫ (SSet.chainComplexMap φ ZModObj).f n).hom r = _; rw [SSet.ι_chainComplexMap_f])

private lemma complexHomologyMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁.chainComplex ZModObj ⟶ S₂.chainComplex ZModObj)
    (g : S₂.chainComplex ZModObj ⟶ S₃.chainComplex ZModObj) (n : ℕ) : complexHomologyMap (f ≫ g) n = (complexHomologyMap g n).comp (complexHomologyMap f n) :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk S₃ n) (Subtype.ext (by simp [complexChainMap]))

private lemma complexHomologyMap_id (S : SSet.{0}) (n : ℕ) : complexHomologyMap (𝟙 (S.chainComplex ZModObj)) n = LinearMap.id :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk S n) (Subtype.ext (by simp [complexChainMap]))

/-- **Small-Chains Integral Homology Bijectivity:** for any cover `⋃ i, interior (𝒰 i) = univ`,
`smallSSetIncl X 𝒰` induces a bijection on `IntHomology` in every degree. -/
theorem intSmallSSetIncl_homology_bijective {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    Function.Bijective (intHomologyMap (smallSSetIncl X 𝒰) n) := by
  let e := intSmallChainsIncl_homotopyEquiv X 𝒰 h𝒰; rw [← complexHomologyMap_sset]
  refine Function.bijective_iff_has_inverse.mpr ⟨complexHomologyMap e.inv n, fun x => ?_, fun y => ?_⟩
  · exact LinearMap.congr_fun ((complexHomologyMap_comp e.hom e.inv n).symm.trans ((complexHomologyMap_eq_of_homotopy e.homotopyHomInvId n).trans (complexHomologyMap_id _ n))) x
  · exact LinearMap.congr_fun ((complexHomologyMap_comp e.inv e.hom n).symm.trans ((complexHomologyMap_eq_of_homotopy e.homotopyInvHomId n).trans (complexHomologyMap_id _ n))) y

/-- **Homotopy Invariance of Integral Singular Homology.** -/
theorem intTopHomologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (n : ℕ) :
    intTopHomologyMap f n = intTopHomologyMap g n := by
  let H_X : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  change intHomologyMap (topSSetMap f) n = intHomologyMap (topSSetMap g) n
  rw [← complexHomologyMap_sset, ← complexHomologyMap_sset]; exact complexHomologyMap_eq_of_homotopy (H_X.singularChainComplexFunctorObjMap ZModObj) n

/-- **Pair Homotopy Invariance of Integral Relative Homology.** -/
theorem intTopRelHomologyMap_eq_of_pairHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} {hf : Set.MapsTo f A B} {hg : Set.MapsTo g A B}
    (H : ∃ H' : ContinuousMap.Homotopy f g, ∀ (t : unitInterval) (x : X), x ∈ A → H' (t, x) ∈ B) (n : ℕ) :
    intTopRelHomologyMap f hf n = intTopRelHomologyMap g hg n := by
  rcases H with ⟨H', hHA⟩
  let H_X : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H'
  let hChain : Homotopy (SSet.chainComplexMap (topSSetMap f) ZModObj) (SSet.chainComplexMap (topSSetMap g) ZModObj) :=
    H_X.singularChainComplexFunctorObjMap ZModObj
  let fA : C(↥A, ↥B) := ⟨fun a => ⟨f a.1, hf a.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let gA : C(↥A, ↥B) := ⟨fun a => ⟨g a.1, hg a.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H_A : TopCat.Homotopy (TopCat.ofHom fA) (TopCat.ofHom gA) :=
    { toFun := fun p => ⟨H' (p.1, p.2.1), hHA p.1 p.2.1 p.2.2⟩
      continuous_toFun := (H'.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun a => Subtype.ext (H'.map_zero_left a.1)
      map_one_left := fun a => Subtype.ext (H'.map_one_left a.1) }
  let hChainA : Homotopy (SSet.chainComplexMap (topSSetMap fA) ZModObj) (SSet.chainComplexMap (topSSetMap gA) ZModObj) :=
    H_A.singularChainComplexFunctorObjMap ZModObj
  have hsub_hom : ∀ (k : ℕ) (w : IntChain (topSSet X) k), w ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) k →
      (intChainEquivComplex (topSSet Y) (k + 1)).symm ((hChain.hom k (k + 1)).hom (intChainEquivComplex (topSSet X) k w)) ∈
        intSubcomplexChains (topSSet Y) (subspaceSubcomplex Y B) (k + 1) := by
    intro k w ⟨a, ha⟩; subst ha
    have htop : (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) ▷ TopCat.I) ≫ H_X.h =
        H_A.h ≫ TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y)) := by ext ⟨_, _⟩; rfl
    have hsset : topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) ▷ (SSet.stdSimplex.obj ⦋1⦌) ≫ H_X.toSSet.h =
        H_A.toSSet.h ≫ topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y)) := by
      dsimp [TopCat.Homotopy.toSSet]
      rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whisker_exchange _ SSet.stdSimplex.toSSetObjI,
        Category.assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc TopCat.toSSet,
        ← Functor.map_comp, htop, Functor.map_comp]; simp only [Category.assoc]
    refine Finsupp.induction_linear a (by simp only [map_zero]; exact Submodule.zero_mem _)
      (fun a₁ a₂ h1 h2 => by simp only [map_add]; exact Submodule.add_mem _ h1 h2) fun σ r => ?_
    let σA : (topSSet ↥A) _⦋k⦌ := ((TopCat.of ↥A).toSSetObjEquiv (op ⦋k⦌)).symm
      ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1) t, σ.2 ⟨t, rfl⟩⟩,
        (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1).continuous).subtype_mk _⟩
    have hσA : (topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))).app (op ⦋k⦌) σA = σ.1 :=
      ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).injective (by ext _; rfl)
    have hmor : (topSSet X).ιChainComplex (R := ZModObj) σ.1 ≫ hChain.hom k (k + 1) =
        (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫ hChainA.hom k (k + 1) ≫
        (SSet.chainComplexMap (topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y))) ZModObj).f (k + 1) := by
      rw [← hσA]
      change (topSSet X).ιChainComplex (R := ZModObj) _ ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
          (H_X.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)) k (k + 1) =
        (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
          (H_A.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)) k (k + 1) ≫ _
      simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg, Preadditive.neg_comp,
        Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
      have h1 : (topSSet X).ιChainComplex (R := ZModObj) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ σA) ≫
          ((H_X.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)).h j) =
          (topSSet Y).ιChainComplex (R := ZModObj) ((H_X.toSSet.toSimplicialObjectHomotopy.h j)
            ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ σA)) := colimit.ι_desc _ _
      have h2 : (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫
          ((H_A.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)).h j) ≫
          (SSet.chainComplexMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) ZModObj).f (k + 1) =
          (topSSet Y).ιChainComplex (R := ZModObj) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _
            ((H_A.toSSet.toSimplicialObjectHomotopy.h j) σA)) := by
        rw [← Category.assoc, show (topSSet ↥A).ιChainComplex (R := ZModObj) σA ≫ _ =
          (topSSet ↥B).ιChainComplex (R := ZModObj) ((H_A.toSSet.toSimplicialObjectHomotopy.h j) σA) from colimit.ι_desc _ _,
          SSet.ι_chainComplexMap_f]
      rw [h1, h2]; congr 1
      change (SSet.yonedaEquiv.symm ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ σA) ▷
          SSet.stdSimplex.obj ⦋1⦌ ≫ H_X.toSSet.h).app _ _ = _
      rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.comp_whiskerRight_assoc, hsset]; rfl
    let cB : IntChain (topSSet ↥B) (k + 1) := (intChainEquivComplex (topSSet ↥B) (k + 1)).symm
      ((hChainA.hom k (k + 1)).hom ((topSSet ↥A).ιChainComplex (R := ZModObj) σA |>.hom r))
    let ιB : topSSet ↥B ⟶ ((subspaceSubcomplex Y B : (topSSet Y).Subcomplex) : SSet.{0}) :=
      { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
          by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥B).toSSetObjEquiv m τ) t).2⟩
        naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv _).injective; ext _; rfl }
    refine ⟨intChainMap ιB (k + 1) cB, ?_⟩
    apply (intChainEquivComplex (topSSet Y) (k + 1)).injective
    rw [← intChainMap_comp, LinearEquiv.apply_symm_apply, intChainMap_single, intChainEquivComplex_single]
    have hcomp := congrArg (fun φ => φ.hom r) hmor
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
    have hcB : intChainEquivComplex (topSSet ↥B) (k + 1) cB = (hChainA.hom k (k + 1)).hom ((topSSet ↥A).ιChainComplex (R := ZModObj) σA |>.hom r) :=
      LinearEquiv.apply_symm_apply _ _
    rw [show ((subspaceSubcomplex X A).ι.app (op ⦋k⦌) σ) = σ.1 from rfl, hcomp, ← hcB]
    change intChainEquivComplex (topSSet Y) (k + 1) (intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) (k + 1) cB) = _
    refine Finsupp.induction_linear cB (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun τ s => ?_
    rw [intChainMap_single, intChainEquivComplex_single, intChainEquivComplex_single]
    change _ = ((topSSet ↥B).ιChainComplex (R := ZModObj) τ ≫ (SSet.chainComplexMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) ZModObj).f (k + 1)).hom s
    rw [SSet.ι_chainComplexMap_f]
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n _
  rw [← sub_eq_zero, ← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have hcomm := congrArg (fun φ => φ.hom (intChainEquivComplex (topSSet X) n z.1)) (hChain.comm n)
  simp only [ModuleCat.hom_add] at hcomm
  let w : IntChain (topSSet Y) (n + 1) := (intChainEquivComplex (topSSet Y) (n + 1)).symm ((hChain.hom n (n + 1)).hom (intChainEquivComplex (topSSet X) n z.1))
  have hprev : (prevD n hChain.hom).hom (intChainEquivComplex (topSSet X) n z.1) = intChainEquivComplex (topSSet Y) n (intBoundary (topSSet Y) n w) := by
    rw [intChainEquivComplex_boundary, LinearEquiv.apply_symm_apply, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]; rfl
  have hdNext_mem : (intChainEquivComplex (topSSet Y) n).symm ((dNext n hChain.hom).hom (intChainEquivComplex (topSSet X) n z.1)) ∈
      intSubcomplexChains (topSSet Y) (subspaceSubcomplex Y B) n := by
    cases n with
    | zero => rw [dNext_eq_zero _ 0 (by simp)]; change (intChainEquivComplex _ 0).symm 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
    | succ k =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)]
      change (intChainEquivComplex _ (k + 1)).symm ((hChain.hom k (k + 1)).hom (((topSSet X).chainComplex ZModObj).d (k + 1) k |>.hom _)) ∈ _
      rw [← intChainEquivComplex_boundary]; exact hsub_hom k (intBoundary (topSSet X) k z.1) z.2
  rcases hdNext_mem with ⟨aB, haB⟩
  have hdiff : intChainMap (topSSetMap f) n z.1 - intChainMap (topSSetMap g) n z.1 = intBoundary (topSSet Y) n w + intChainMap (subspaceSubcomplex Y B).ι n aB := by
    apply (intChainEquivComplex (topSSet Y) n).injective; rw [map_sub, map_add, haB, LinearEquiv.apply_symm_apply, ← hprev]
    have hmap : ∀ (φ : C(X, Y)), intChainEquivComplex (topSSet Y) n (intChainMap (topSSetMap φ) n z.1) =
        ((SSet.chainComplexMap (topSSetMap φ) ZModObj).f n).hom (intChainEquivComplex (topSSet X) n z.1) := fun φ =>
      Finsupp.induction_linear z.1 (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => by
        rw [intChainMap_single, intChainEquivComplex_single, intChainEquivComplex_single]
        change _ = ((topSSet X).ιChainComplex (R := ZModObj) σ ≫ (SSet.chainComplexMap (topSSetMap φ) ZModObj).f n).hom r
        rw [SSet.ι_chainComplexMap_f]
    rw [hmap f, hmap g, hcomm]; change _ = _; simp only [LinearMap.add_apply]; abel
  convert Submodule.add_mem (intRelBoundaries (topSSet Y) (subspaceSubcomplex Y B) n)
      (Submodule.mem_sup_left ⟨w, rfl⟩) (Submodule.mem_sup_right ⟨aB, rfl⟩) using 1
  exact Subtype.ext hdiff

/-! ### 2. Homology Pair Long Exact Sequence, Five Lemma, and Excision -/

lemma intChainMap_subcomplex_ι_inj (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Function.Injective (intChainMap A.ι n) :=
  Finsupp.mapDomain_injective fun _ _ h => Subtype.ext h

/-- Inclusion map `H_n(A; ℤ) →ₗ H_n(S; ℤ)` in the homology pair LES. -/
def intHomIncl (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : IntHomology (A : SSet.{0}) n →ₗ[ℤ] IntHomology S n := intHomologyMap A.ι n

/-- Quotient map `H_n(S; ℤ) →ₗ H_n(S, A; ℤ)` in the homology pair LES. -/
def intHomQuot (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : IntHomology S n →ₗ[ℤ] IntRelHomology S A n :=
  Submodule.mapQ _ _ (LinearMap.id.restrict fun z hz => by
      cases n with
      | zero => trivial
      | succ k => change intBoundary S k z ∈ intSubcomplexChains S A k; rw [show intBoundary S k z = 0 from hz]; exact Submodule.zero_mem _)
    (by rintro _ ⟨w, rfl⟩; exact Submodule.mem_sup_left ⟨w, rfl⟩)

lemma intHomQuot_zero_surjective (S : SSet.{0}) (A : S.Subcomplex) : Function.Surjective (intHomQuot S A 0) :=
  fun x => Quotient.inductionOn' x fun z => ⟨intHomologyMk S 0 ⟨z.1, trivial⟩, rfl⟩

lemma intHomQuot_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) (x : IntHomology S₁ n) :
    intRelHomologyMap f hf n (intHomQuot S₁ A₁ n x) = intHomQuot S₂ A₂ n (intHomologyMap f n x) := Quotient.inductionOn' x fun _ => rfl

/-- Homology connecting homomorphism `∂_* : H_{n+1}(S, A; ℤ) →ₗ H_n(A; ℤ)`. -/
def intHomBoundaryConnect (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : IntRelHomology S A (n + 1) →ₗ[ℤ] IntHomology (A : SSet.{0}) n :=
  let liftA (z : intRelCycles S A (n + 1)) : intCycles (A : SSet.{0}) n :=
    ⟨Classical.choose z.2, by
      cases n with
      | zero => trivial
      | succ k => change intBoundary (A : SSet.{0}) k _ = 0; apply intChainMap_subcomplex_ι_inj S A k; rw [intChainMap_boundary, Classical.choose_spec z.2, intBoundary_intBoundary, map_zero]⟩
  Submodule.liftQ _
    { toFun := fun z => intHomologyMk (A : SSet.{0}) n (liftA z)
      map_add' := fun z₁ z₂ => congrArg (intHomologyMk _ n) (Subtype.ext <| intChainMap_subcomplex_ι_inj S A n <| by
        change intChainMap A.ι n (Classical.choose (z₁ + z₂).2) = intChainMap A.ι n (Classical.choose z₁.2 + Classical.choose z₂.2)
        rw [map_add, Classical.choose_spec (z₁ + z₂).2, Classical.choose_spec z₁.2, Classical.choose_spec z₂.2]; exact map_add _ _ _)
      map_smul' := fun r z => congrArg (intHomologyMk _ n) (Subtype.ext <| intChainMap_subcomplex_ι_inj S A n <| by
        change intChainMap A.ι n (Classical.choose (r • z).2) = intChainMap A.ι n (r • Classical.choose z.2)
        rw [map_zsmul, Classical.choose_spec (r • z).2, Classical.choose_spec z.2]; exact map_zsmul _ _ _) }
    (sup_le
      (by rintro _ ⟨w, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext <| intChainMap_subcomplex_ι_inj S A n ?_⟩
          have hmem : intBoundary S n (intBoundary S (n + 1) w) ∈ intSubcomplexChains S A n := intBoundary_mem_relCycles S A (n + 1) w
          change intChainMap A.ι n (intBoundary (A : SSet.{0}) n 0) = intChainMap A.ι n (Classical.choose hmem)
          rw [map_zero, map_zero, Classical.choose_spec hmem]; exact (intBoundary_intBoundary S n w).symm)
      (by rintro _ ⟨a, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, Subtype.ext <| intChainMap_subcomplex_ι_inj S A n ?_⟩
          have hmem : intBoundary S n (intChainMap A.ι (n + 1) a) ∈ intSubcomplexChains S A n := intChainMap_ι_mem_relCycles S A (n + 1) a
          change intChainMap A.ι n (intBoundary (A : SSet.{0}) n a) = intChainMap A.ι n (Classical.choose hmem)
          rw [intChainMap_boundary, Classical.choose_spec hmem]))

private lemma intHomBoundaryConnect_spec {S : SSet.{0}} {A : S.Subcomplex} {n : ℕ}
    (z : intRelCycles S A (n + 1)) (a : intCycles (A : SSet.{0}) n) (ha : intChainMap A.ι n a.1 = intBoundary S n z.1) :
    intHomBoundaryConnect S A n (intRelHomologyMk S A (n + 1) z) = intHomologyMk (A : SSet.{0}) n a :=
  congrArg (intHomologyMk _ n) (Subtype.ext <| intChainMap_subcomplex_ι_inj S A n <| by
    change intChainMap A.ι n (Classical.choose z.2) = intChainMap A.ι n a.1; rw [Classical.choose_spec z.2, ha])

lemma intHomBoundaryConnect_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) (x : IntRelHomology S₁ A₁ (n + 1)) :
    intHomologyMap (intSubRestrictHom f hf) n (intHomBoundaryConnect S₁ A₁ n x) = intHomBoundaryConnect S₂ A₂ n (intRelHomologyMap f hf (n + 1) x) :=
  Quotient.inductionOn' x fun z => by
    let a₁ : intCycles (A₁ : SSet.{0}) n := ⟨Classical.choose z.2, by
      cases n with
      | zero => trivial
      | succ k => change intBoundary (A₁ : SSet.{0}) k _ = 0; apply intChainMap_subcomplex_ι_inj S₁ A₁ k; rw [intChainMap_boundary, Classical.choose_spec z.2, intBoundary_intBoundary, map_zero]⟩
    have ha₁ : intChainMap A₁.ι n a₁.1 = intBoundary S₁ n z.1 := Classical.choose_spec z.2
    change intHomologyMap (intSubRestrictHom f hf) n (intHomBoundaryConnect S₁ A₁ n (intRelHomologyMk S₁ A₁ (n + 1) z)) =
      intHomBoundaryConnect S₂ A₂ n (intRelHomologyMk S₂ A₂ (n + 1) ⟨intChainMap f (n + 1) z.1, _⟩)
    rw [intHomBoundaryConnect_spec z a₁ ha₁]
    refine (intHomBoundaryConnect_spec ⟨intChainMap f (n + 1) z.1, _⟩ ⟨intChainMap (intSubRestrictHom f hf) n a₁.1, _⟩ ?_).symm
    rw [← intChainMap_comp, show intSubRestrictHom f hf ≫ A₂.ι = A₁.ι ≫ f from rfl, intChainMap_comp, ha₁, intChainMap_boundary]

lemma intHomPairLES_exact_abs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (intHomQuot S A n) = LinearMap.range (intHomIncl S A n) := by
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change intHomologyMk S n z ∈ LinearMap.ker _ ↔ intHomologyMk S n z ∈ LinearMap.range _
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hz; rcases Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp hz) with ⟨_, ⟨w, rfl⟩, _, ⟨a, rfl⟩, hsum⟩
    have ha_cyc : a ∈ intCycles (A : SSet.{0}) n := by
      cases n with
      | zero => trivial
      | succ k =>
        change intBoundary (A : SSet.{0}) k a = 0; apply intChainMap_subcomplex_ι_inj S A k
        rw [map_zero, intChainMap_boundary]
        have h1 : intBoundary S (k + 1) w + intChainMap A.ι (k + 1) a = z.1 := congrArg Subtype.val hsum
        have h2 := congrArg (intBoundary S k) h1
        rw [map_add, intBoundary_intBoundary, zero_add, show intBoundary S k z.1 = 0 from z.2] at h2; exact h2
    refine ⟨intHomologyMk (A : SSet.{0}) n ⟨a, ha_cyc⟩, ?_⟩
    change intHomologyMk S n _ = intHomologyMk S n z; rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨-w, Subtype.ext ?_⟩
    have h1 : intBoundary S n w + intChainMap A.ι n a = z.1 := congrArg Subtype.val hsum
    change intBoundary S n (-w) = intChainMap A.ι n a - z.1; rw [map_neg, ← h1]; abel
  · rintro ⟨a, ha⟩; refine Quotient.inductionOn' a (fun a ha => ?_) ha; rw [← ha]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨a.1, rfl⟩)

lemma intHomPairLES_exact_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (intHomBoundaryConnect S A n) = LinearMap.range (intHomQuot S A (n + 1)) := by
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change intRelHomologyMk S A (n + 1) z ∈ LinearMap.ker _ ↔ intRelHomologyMk S A (n + 1) z ∈ LinearMap.range _
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hz; rcases (Submodule.Quotient.mk_eq_zero _).mp hz with ⟨b, hb⟩
    have hb1 : intBoundary (A : SSet.{0}) n b = Classical.choose z.2 := congrArg Subtype.val hb
    have hb' : intBoundary S n (z.1 - intChainMap A.ι (n + 1) b) = 0 := by
      rw [map_sub, ← intChainMap_boundary, hb1, Classical.choose_spec z.2, sub_self]
    refine ⟨intHomologyMk S (n + 1) ⟨z.1 - intChainMap A.ι (n + 1) b, hb'⟩, ?_⟩
    change intRelHomologyMk S A (n + 1) _ = intRelHomologyMk S A (n + 1) z; rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨-b, Subtype.ext ?_⟩)
    change intChainMap A.ι (n + 1) (-b) = (z.1 - intChainMap A.ι (n + 1) b) - z.1; rw [map_neg]; abel
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun y hy => ?_) hy; rw [← hy]
    exact (intHomBoundaryConnect_spec (A := A) (n := n) _ 0 (by rw [show (0 : intCycles (A : SSet.{0}) n).1 = 0 from rfl, map_zero]; exact (show intBoundary S n y.1 = 0 from y.2).symm)).trans (map_zero _)

lemma intHomPairLES_exact_sub (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (intHomIncl S A n) = LinearMap.range (intHomBoundaryConnect S A n) := by
  ext x; refine Quotient.inductionOn' x fun a => ?_
  change intHomologyMk _ n a ∈ LinearMap.ker _ ↔ intHomologyMk _ n a ∈ LinearMap.range _
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro ha; rcases (Submodule.Quotient.mk_eq_zero _).mp ha with ⟨w, hw⟩
    have hw' : intBoundary S n w = intChainMap A.ι n a.1 := congrArg Subtype.val hw
    exact ⟨intRelHomologyMk S A (n + 1) ⟨w, ⟨a.1, hw'.symm⟩⟩, intHomBoundaryConnect_spec ⟨w, ⟨a.1, hw'.symm⟩⟩ a hw'.symm⟩
  · rintro ⟨z, hz⟩; refine Quotient.inductionOn' z (fun z hz => ?_) hz; rw [← hz]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z.1, Subtype.ext (Classical.choose_spec z.2).symm⟩

/-- Five-lemma criterion for a simplicial pair map to induce bijections on `IntRelHomology`. -/
lemma intRelHomologyMap_bijective_of_pair {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (hS : ∀ k, Function.Bijective (intHomologyMap f k))
    (hA : ∀ k, Function.Bijective (intHomologyMap (intSubRestrictHom f hf) k)) (n : ℕ) :
    Function.Bijective (intRelHomologyMap f hf n) := by
  have hcommIncl : ∀ k x, intHomIncl S₂ A₂ k (intHomologyMap (intSubRestrictHom f hf) k x) = intHomologyMap f k (intHomIncl S₁ A₁ k x) := fun k x =>
    Quotient.inductionOn' x fun z => congrArg (intHomologyMk S₂ k) (Subtype.ext (by
      change intChainMap A₂.ι k (intChainMap (intSubRestrictHom f hf) k z.1) = intChainMap f k (intChainMap A₁.ι k z.1)
      rw [← intChainMap_comp, ← intChainMap_comp]; rfl))
  cases n with
  | zero =>
    refine ⟨fourLemmaZ_injective (intHomIncl S₁ A₁ 0) (intHomQuot S₁ A₁ 0) (0 : _ →ₗ[ℤ] PUnit.{1})
        (intHomIncl S₂ A₂ 0) (intHomQuot S₂ A₂ 0) (0 : _ →ₗ[ℤ] PUnit.{1})
        (intHomologyMap (intSubRestrictHom f hf) 0) (intHomologyMap f 0) (intRelHomologyMap f hf 0) 0
        (hcommIncl 0) (fun x => (intHomQuot_natural f hf 0 x).symm) (fun _ => rfl)
        (intHomPairLES_exact_abs _ _ 0) (by ext x; simp only [LinearMap.ker_zero, Submodule.mem_top, LinearMap.mem_range, true_iff]; exact intHomQuot_zero_surjective _ _ x)
        (intHomPairLES_exact_abs _ _ 0) (hA 0).2 (hS 0).1 (fun _ _ _ => rfl),
      fun y => by obtain ⟨x, rfl⟩ := intHomQuot_zero_surjective S₂ A₂ y; obtain ⟨x', rfl⟩ := (hS 0).2 x
                  exact ⟨intHomQuot S₁ A₁ 0 x', intHomQuot_natural f hf 0 x'⟩⟩
  | succ k =>
    exact fiveLemmaZ (intHomIncl S₁ A₁ (k + 1)) (intHomQuot S₁ A₁ (k + 1)) (intHomBoundaryConnect S₁ A₁ k) (intHomIncl S₁ A₁ k)
      (intHomIncl S₂ A₂ (k + 1)) (intHomQuot S₂ A₂ (k + 1)) (intHomBoundaryConnect S₂ A₂ k) (intHomIncl S₂ A₂ k)
      (intHomologyMap (intSubRestrictHom f hf) (k + 1)) (intHomologyMap f (k + 1)) (intRelHomologyMap f hf (k + 1))
      (intHomologyMap (intSubRestrictHom f hf) k) (intHomologyMap f k)
      (hcommIncl (k + 1)) (fun x => (intHomQuot_natural f hf (k + 1) x).symm)
      (fun x => (intHomBoundaryConnect_natural f hf k x).symm) (hcommIncl k)
      (intHomPairLES_exact_abs _ _ (k + 1)) (intHomPairLES_exact_rel _ _ k) (intHomPairLES_exact_sub _ _ k)
      (intHomPairLES_exact_abs _ _ (k + 1)) (intHomPairLES_exact_rel _ _ k) (intHomPairLES_exact_sub _ _ k)
      (hA (k + 1)) (hS (k + 1)) (hA k) (hS k)

private def homSubspaceTopIso (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom := { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩, ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
           naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
  inv := { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
           naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext _; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext _; rfl

lemma intHomologyMap_bijective_of_iso {S₁ S₂ : SSet.{0}} (e : S₁ ≅ S₂) (n : ℕ) : Function.Bijective (intHomologyMap e.hom n) :=
  Function.bijective_iff_has_inverse.mpr ⟨intHomologyMap e.inv n,
    fun x => Quotient.inductionOn' x fun z => congrArg (intHomologyMk S₁ n) (Subtype.ext (by change intChainMap e.inv n (intChainMap e.hom n z.1) = z.1; rw [← intChainMap_comp, e.hom_inv_id, intChainMap_id])),
    fun y => Quotient.inductionOn' y fun z => congrArg (intHomologyMk S₂ n) (Subtype.ext (by change intChainMap e.hom n (intChainMap e.inv n z.1) = z.1; rw [← intChainMap_comp, e.inv_hom_id, intChainMap_id]))⟩

lemma intHomologyMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ) :
    intHomologyMap (f ≫ g) n = (intHomologyMap g n).comp (intHomologyMap f n) :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun z => congrArg (intHomologyMk S₃ n) (Subtype.ext (intChainMap_comp f g n z.1))

/-- If `A ⊆ B ⊆ X` and `A ↪ B` induces isomorphisms on `IntTopHomology`, then `(X, A) ↪ (X, B)`
induces isomorphisms on `IntTopRelHomology`. -/
theorem intTopRelHomologyMap_bijective_of_subspace_iso {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (hiso : ∀ k, Function.Bijective (intTopHomologyMap (⟨fun a => ⟨a.1, hAB a.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(↥A, ↥B)) k)) (n : ℕ) :
    Function.Bijective (intTopRelHomologyMap (ContinuousMap.id X) hAB n) := by
  have hid : topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) := TopCat.toSSet.map_id (TopCat.of X)
  have hS : ∀ k, Function.Bijective (intHomologyMap (topSSetMap (ContinuousMap.id X)) k) := fun k => by
    have : intHomologyMap (topSSetMap (ContinuousMap.id X)) k = LinearMap.id := LinearMap.ext fun z => Quotient.inductionOn' z fun z =>
      congrArg (intHomologyMk _ k) (Subtype.ext (by rw [hid]; exact intChainMap_id _ k z.1))
    rw [this]; exact Function.bijective_id
  have hA : ∀ k, Function.Bijective (intHomologyMap (intSubRestrictHom (topSSetMap (ContinuousMap.id X))
      (A₁ := subspaceSubcomplex X A) (A₂ := subspaceSubcomplex X B) (fun _ _ (h : _ ∈ (subspaceSubcomplex X A).obj _) => h.trans hAB)) k) := fun k => by
    let eA := homSubspaceTopIso X A; let eB := homSubspaceTopIso X B
    have hfac : intSubRestrictHom (topSSetMap (ContinuousMap.id X)) (A₁ := subspaceSubcomplex X A) (A₂ := subspaceSubcomplex X B)
        (fun _ _ (h : _ ∈ (subspaceSubcomplex X A).obj _) => h.trans hAB) = eA.hom ≫ topSSetMap ⟨fun a => ⟨a.1, hAB a.2⟩, continuous_subtype_val.subtype_mk _⟩ ≫ eB.inv := by
      ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext _; rfl
    rw [hfac, intHomologyMap_comp, intHomologyMap_comp]
    exact (intHomologyMap_bijective_of_iso eB.symm k).comp ((hiso k).comp (intHomologyMap_bijective_of_iso eA k))
  exact intRelHomologyMap_bijective_of_pair (topSSetMap (ContinuousMap.id X)) (fun _ _ (h : _ ∈ (subspaceSubcomplex X A).obj _) => h.trans hAB) hS hA n

/-- Small-chains bijectivity for an interior-covered union `P ∪ Q ⊆ interior P ∪ interior Q`. -/
lemma intInteriorCover_subcomplex_homology_bijective {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hPQ : P ∪ Q ⊆ interior P ∪ interior Q) (n : ℕ) :
    Function.Bijective (intHomologyMap (intSubRestrictHom (𝟙 (topSSet X))
      (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (A₂ := subspaceSubcomplex X (P ∪ Q))
      fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right)) n) := by
  let Y := ↥(P ∪ Q : Set X)
  let 𝒰 : Bool → Set Y := fun b => if b then Subtype.val ⁻¹' P else Subtype.val ⁻¹' Q
  have h𝒰 : (⋃ b : Bool, interior (𝒰 b)) = Set.univ := by
    ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hPQ hx with h1 | h2
    · exact ⟨true, (isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h1⟩
    · exact ⟨false, (isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h2⟩
  let eTop := homSubspaceTopIso X (P ∪ Q)
  let eSm : ((subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q : (topSSet X).Subcomplex) : SSet.{0}) ≅ smallSSet (TopCat.of Y) 𝒰 :=
    { hom := { app := fun m => TypeCat.ofHom fun σ => ⟨eTop.hom.app m ⟨σ.1, σ.2.elim (fun h => h.trans Set.subset_union_left)
                  (fun h => h.trans Set.subset_union_right)⟩, σ.2.elim (fun h1 => ⟨true, by rintro _ ⟨t, rfl⟩; exact h1 ⟨t, rfl⟩⟩)
                  (fun h2 => ⟨false, by rintro _ ⟨t, rfl⟩; exact h2 ⟨t, rfl⟩⟩)⟩
               naturality := fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv _).injective; ext _; rfl }
      inv := { app := fun m => TypeCat.ofHom fun τ => ⟨(eTop.inv.app m τ.1).1, by
                  rcases τ.2 with ⟨b, hb⟩; cases b
                  · exact Or.inr (by rintro _ ⟨t, rfl⟩; exact hb ⟨t, rfl⟩)
                  · exact Or.inl (by rintro _ ⟨t, rfl⟩; exact hb ⟨t, rfl⟩)⟩
               naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext _; rfl
      inv_hom_id := by ext m τ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv m).injective; ext _; rfl }
  have hfac : intSubRestrictHom (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q)
      (A₂ := subspaceSubcomplex X (P ∪ Q)) (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right)) =
      eSm.hom ≫ smallSSetIncl (TopCat.of Y) 𝒰 ≫ eTop.inv := by
    ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext _; rfl
  rw [hfac, intHomologyMap_comp, intHomologyMap_comp]
  exact (intHomologyMap_bijective_of_iso eTop.symm n).comp
    ((intSmallSSetIncl_homology_bijective (X := TopCat.of Y) 𝒰 h𝒰 n).comp (intHomologyMap_bijective_of_iso eSm n))

/-- **Integral Homological Open Excision:** if `IsOpen U` and `Uᶜ ⊆ interior A`, then
`H_n(U, U ∩ A; ℤ) ≃ₗ[ℤ] H_n(X, A; ℤ)` via inclusion. -/
def intTopRelHomology_excision_open {X : Type} [TopologicalSpace X] {U A : Set X}
    (hU : IsOpen U) (hExc : Uᶜ ⊆ interior A) (n : ℕ) :
    IntTopRelHomology ↥U (Subtype.val ⁻¹' A) n ≃ₗ[ℤ] IntTopRelHomology X A n := by
  classical
  have hcov : U ∪ A = Set.univ := by ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; by_cases h : x ∈ U; exact Or.inl h; exact Or.inr (interior_subset (hExc h))
  let S_UA : (topSSet X).Subcomplex := subspaceSubcomplex X U ⊔ subspaceSubcomplex X A
  let A_UA : (S_UA : SSet.{0}).Subcomplex := { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex X A).obj m }, map := fun f _ h => (subspaceSubcomplex X A).map f h }
  let jU : topSSet ↥U ⟶ (S_UA : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
        Or.inl (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥U).toSSetObjEquiv m τ) t).2)⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext _; rfl }
  have hj_maps : ∀ m (τ : (topSSet ↥U).obj m), τ ∈ (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A)).obj m → jU.app m τ ∈ A_UA.obj m :=
    fun _ _ hτ => by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩
  have hS_bij : ∀ k, Function.Bijective (intHomologyMap S_UA.ι k) := fun k => by
    let eUniv : ((subspaceSubcomplex X (U ∪ A) : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet X :=
      { hom := (subspaceSubcomplex X (U ∪ A)).ι, inv := { app := fun _ => TypeCat.ofHom fun σ => ⟨σ, by rw [hcov]; exact Set.subset_univ _⟩, naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext _ ⟨_, _⟩; rfl
        inv_hom_id := by ext _ _; rfl }
    have hfac : S_UA.ι = intSubRestrictHom (𝟙 (topSSet X)) (A₁ := S_UA) (A₂ := subspaceSubcomplex X (U ∪ A))
        (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right)) ≫ eUniv.hom := by
      ext _ ⟨_, _⟩; rfl
    rw [hfac, intHomologyMap_comp]
    exact (intHomologyMap_bijective_of_iso eUniv k).comp (intInteriorCover_subcomplex_homology_bijective
      (by rw [hcov, hU.interior_eq]; intro x _; by_cases h : x ∈ U; exact Or.inl h; exact Or.inr (hExc h)) k)
  have hA_bij : ∀ k, Function.Bijective (intHomologyMap (intSubRestrictHom S_UA.ι (A₁ := A_UA) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h)) k) := fun k => by
    let eA : (A_UA : SSet.{0}) ≅ (subspaceSubcomplex X A : SSet.{0}) :=
      { hom := intSubRestrictHom S_UA.ι (A₁ := A_UA) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h)
        inv := { app := fun _ => TypeCat.ofHom fun σ => ⟨⟨σ.1, Or.inr σ.2⟩, σ.2⟩, naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext _ ⟨⟨_, _⟩, _⟩; rfl
        inv_hom_id := by ext _ ⟨_, _⟩; rfl }
    exact intHomologyMap_bijective_of_iso eA k
  have h1 : Function.Bijective (intRelHomologyMap S_UA.ι (A₁ := A_UA) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h) n) :=
    intRelHomologyMap_bijective_of_pair S_UA.ι (fun _ _ h => h) hS_bij hA_bij n
  -- Direct projection `C_k(S_UA) → C_k(U)` killing simplices in `A` gives inverse to `jU_*` on relative homology
  let projU (k : ℕ) : IntChain (S_UA : SSet.{0}) k →ₗ[ℤ] IntChain (topSSet ↥U) k :=
    Finsupp.lsum ℤ fun σ => if hA : σ.1 ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) then 0 else
      Finsupp.lsingle (R := ℤ) (((TopCat.of ↥U).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t =>
        ⟨((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1) t, (σ.2.resolve_right hA) ⟨t, rfl⟩⟩,
        (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1).continuous).subtype_mk _⟩)
  have hproj_sub : ∀ k (w : IntChain (S_UA : SSet.{0}) k), w ∈ intSubcomplexChains (S_UA : SSet.{0}) A_UA k → projU k w = 0 := fun k w ⟨a, ha⟩ => by
    subst ha; refine Finsupp.induction_linear a (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun τ r => ?_
    have hτ : ((A_UA.ι.app (op ⦋k⦌) τ) : (S_UA : SSet.{0}) _⦋k⦌).1 ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) := τ.2
    rw [intChainMap_single]; dsimp only [projU]; rw [Finsupp.lsum_single, dif_pos hτ, LinearMap.zero_apply]
  have hproj_jU : ∀ k (z : IntChain (topSSet ↥U) k), projU k (intChainMap jU k z) - z ∈ intSubcomplexChains (topSSet ↥U) (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A)) k := fun k z =>
    Finsupp.induction_linear z (by simp only [map_zero, sub_zero]; exact Submodule.zero_mem _) (fun z₁ z₂ h1 h2 => by
      have : projU k (intChainMap jU k (z₁ + z₂)) - (z₁ + z₂) = (projU k (intChainMap jU k z₁) - z₁) + (projU k (intChainMap jU k z₂) - z₂) := by simp only [map_add]; abel
      rw [this]; exact Submodule.add_mem _ h1 h2) fun τ r => by
      rw [intChainMap_single]; dsimp only [projU]; rw [Finsupp.lsum_single]
      by_cases hA : (jU.app (op ⦋k⦌) τ).1 ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌)
      · rw [dif_pos hA, LinearMap.zero_apply, zero_sub]
        let τA : ((subspaceSubcomplex ↥U (Subtype.val ⁻¹' A) : (topSSet ↥U).Subcomplex) : SSet.{0}) _⦋k⦌ := ⟨τ, by rintro _ ⟨t, rfl⟩; exact hA ⟨t, rfl⟩⟩
        exact ⟨Finsupp.single τA (-r), by rw [intChainMap_single, Finsupp.single_neg]; rfl⟩
      · rw [dif_neg hA]
        have hτ : ((TopCat.of ↥U).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t =>
            ⟨((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) (jU.app (op ⦋k⦌) τ).1) t, ((jU.app (op ⦋k⦌) τ).2.resolve_right hA) ⟨t, rfl⟩⟩,
            (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) (jU.app (op ⦋k⦌) τ).1).continuous).subtype_mk _⟩ = τ :=
          ((TopCat.of ↥U).toSSetObjEquiv (op ⦋k⦌)).injective (by ext _; rfl)
        rw [Finsupp.lsingle_apply, hτ, sub_self]; exact Submodule.zero_mem _
  have hjU_proj : ∀ k (w : IntChain (S_UA : SSet.{0}) k), intChainMap jU k (projU k w) - w ∈ intSubcomplexChains (S_UA : SSet.{0}) A_UA k := fun k w =>
    Finsupp.induction_linear w (by simp only [map_zero, sub_zero]; exact Submodule.zero_mem _) (fun w₁ w₂ h1 h2 => by
      have : intChainMap jU k (projU k (w₁ + w₂)) - (w₁ + w₂) = (intChainMap jU k (projU k w₁) - w₁) + (intChainMap jU k (projU k w₂) - w₂) := by simp only [map_add]; abel
      rw [this]; exact Submodule.add_mem _ h1 h2) fun σ r => by
      dsimp only [projU]; rw [Finsupp.lsum_single]
      by_cases hA : σ.1 ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌)
      · rw [dif_pos hA, LinearMap.zero_apply, map_zero, zero_sub]
        let σA : (A_UA : SSet.{0}) _⦋k⦌ := ⟨σ, hA⟩
        exact ⟨Finsupp.single σA (-r), by rw [intChainMap_single, Finsupp.single_neg]; rfl⟩
      · rw [dif_neg hA, Finsupp.lsingle_apply, intChainMap_single]
        have hσ : jU.app (op ⦋k⦌) (((TopCat.of ↥U).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t =>
            ⟨((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1) t, (σ.2.resolve_right hA) ⟨t, rfl⟩⟩,
            (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1).continuous).subtype_mk _⟩) = σ :=
          Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).injective (by ext _; rfl))
        rw [hσ, sub_self]; exact Submodule.zero_mem _
  have hproj_bd : ∀ k (w : IntChain (S_UA : SSet.{0}) (k + 1)),
      intBoundary (topSSet ↥U) k (projU (k + 1) w) - projU k (intBoundary (S_UA : SSet.{0}) k w) ∈
        intSubcomplexChains (topSSet ↥U) (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A)) k := fun k w => by
    have hbd_sub : intBoundary (S_UA : SSet.{0}) k (intChainMap jU (k + 1) (projU (k + 1) w) - w) ∈ intSubcomplexChains (S_UA : SSet.{0}) A_UA k := by
      rcases hjU_proj (k + 1) w with ⟨a, ha⟩; rw [← ha, ← intChainMap_boundary]; exact ⟨intBoundary _ k a, rfl⟩
    have h0 := hproj_sub k _ hbd_sub
    rw [map_sub, ← intChainMap_boundary, map_sub] at h0
    have heq : intBoundary (topSSet ↥U) k (projU (k + 1) w) - projU k (intBoundary (S_UA : SSet.{0}) k w) =
        -(projU k (intChainMap jU k (intBoundary (topSSet ↥U) k (projU (k + 1) w))) - intBoundary (topSSet ↥U) k (projU (k + 1) w)) := by
      rw [sub_eq_zero.mp h0]; abel
    rw [heq]; exact Submodule.neg_mem _ (hproj_jU k _)
  let invMap : IntRelHomology (S_UA : SSet.{0}) A_UA n →ₗ[ℤ] IntTopRelHomology ↥U (Subtype.val ⁻¹' A) n :=
    Submodule.liftQ _
      { toFun := fun z => intRelHomologyMk _ _ n ⟨projU n z.1, by
          cases n with
          | zero => trivial
          | succ k => have h1 := hproj_bd k z.1; rw [hproj_sub k _ z.2, sub_zero] at h1; exact h1⟩
        map_add' := fun _ _ => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (map_add _ _ _))
        map_smul' := fun _ _ => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (map_smul _ _ _)) }
      (sup_le
        (by rintro _ ⟨w, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_; rcases hproj_bd n w with ⟨a, ha⟩
            convert Submodule.sub_mem (intRelBoundaries (topSSet ↥U) (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A)) n)
              (Submodule.mem_sup_left ⟨projU (n + 1) w, rfl⟩) (Submodule.mem_sup_right ⟨a, rfl⟩) using 1
            exact Subtype.ext (by change projU n (intBoundary (S_UA : SSet.{0}) n w) = intBoundary (topSSet ↥U) n (projU (n + 1) w) - intChainMap _ n a; rw [ha]; abel))
        (by rintro _ ⟨a, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
            convert Submodule.zero_mem (intRelBoundaries (topSSet ↥U) (subspaceSubcomplex ↥U (Subtype.val ⁻¹' A)) n) using 1
            exact Subtype.ext (hproj_sub n _ ⟨a, rfl⟩)))
  have h2 : Function.Bijective (intRelHomologyMap jU hj_maps n) :=
    Function.bijective_iff_has_inverse.mpr ⟨invMap,
      fun z => Quotient.inductionOn' z fun z => by
        change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n z; rw [← sub_eq_zero, ← map_sub]
        rcases hproj_jU n z.1 with ⟨a, ha⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨a, Subtype.ext ha⟩),
      fun w => Quotient.inductionOn' w fun w => by
        change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n w; rw [← sub_eq_zero, ← map_sub]
        rcases hjU_proj n w.1 with ⟨a, ha⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨a, Subtype.ext ha⟩)⟩
  have hcomp : (intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) (fun _ h => h) n : _ → _) =
      intRelHomologyMap S_UA.ι (fun _ _ h => h) n ∘ intRelHomologyMap jU hj_maps n :=
    funext fun z => Quotient.inductionOn' z fun z => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (by
      change intChainMap _ n z.1 = intChainMap S_UA.ι n (intChainMap jU n z.1); rw [← intChainMap_comp]; rfl))
  exact LinearEquiv.ofBijective (intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) n) (hcomp ▸ h1.comp h2)


end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
