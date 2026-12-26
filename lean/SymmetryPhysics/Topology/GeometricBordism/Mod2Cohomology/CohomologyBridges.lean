/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.HomologyModelBridge
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2RelativeHomotopy
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SmallChains

/-!
# Small-Chains Cohomology Bridge and Pair Homotopy Invariance

This module provides the homological bridges on `Mod2CapProduct` and `topRelCohomology`:

1. **Small-chains cohomology isomorphism:** `cohomologyEquivSmallCochain`,
   `smallSSetIncl_cohomology_bijective`, and `cohomologyMap_bijective_of_iso`.
2. **Homotopy invariance on `topRelCohomology` and `topCohomology`:**
   `topRelCohomologyMap_eq_of_pairHomotopy` and `topCohomologyMap_eq_of_homotopy`,
   transported via `PoincareDuality.topRelCohomologyEquivMod2`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

/-! ### 1. Small-Chains Cohomology Bridge -/

private def ssetDualOfFun (S : SSet.{0}) (n : ℕ) (φ : Mod2Cochain S n) :
    (S.chainComplex Mod2).X n ⟶ Mod2 :=
  (S.isColimitChainComplexXCofan Mod2 n).desc
    (Cofan.mk Mod2 fun σ => ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (φ σ)))

private lemma ιChainComplex_ssetDualOfFun (S : SSet.{0}) (n : ℕ) (φ : Mod2Cochain S n) (σ : S _⦋n⦌) :
    S.ιChainComplex (R := Mod2) σ ≫ ssetDualOfFun S n φ =
      ModuleCat.ofHom (LinearMap.smulRight LinearMap.id (φ σ)) :=
  (S.isColimitChainComplexXCofan Mod2 n).fac _ ⟨σ⟩

private def ssetCochainEquivMod2Dual (S : SSet.{0}) (n : ℕ) :
    ((mod2CochainComplex (S.chainComplex Mod2)).X n : Type) ≃ₗ[ZMod 2] Mod2Cochain S n :=
  LinearEquiv.ofLinearMap
    { toFun := fun c σ => (S.ιChainComplex (R := Mod2) σ ≫ (c : (S.chainComplex Mod2).X n ⟶ Mod2)).hom (1 : ZMod 2)
      map_add' := fun c₁ c₂ => funext fun σ => by
        let h₁ : (S.chainComplex Mod2).X n ⟶ Mod2 := c₁; let h₂ : (S.chainComplex Mod2).X n ⟶ Mod2 := c₂
        change (S.ιChainComplex (R := Mod2) σ ≫ (h₁ + h₂)).hom 1 = _; rw [Preadditive.comp_add]; rfl
      map_smul' := fun r c => funext fun σ => by
        let h : (S.chainComplex Mod2).X n ⟶ Mod2 := c
        change (S.ιChainComplex (R := Mod2) σ ≫ (r • h)).hom 1 = _; rw [Linear.comp_smul]; rfl }
    { toFun := ssetDualOfFun S n
      map_add' := fun φ₁ φ₂ => SSet.chainComplex_hom_ext fun σ => by
        let f₁ : (S.chainComplex Mod2).X n ⟶ Mod2 := ssetDualOfFun S n φ₁
        let f₂ : (S.chainComplex Mod2).X n ⟶ Mod2 := ssetDualOfFun S n φ₂
        change S.ιChainComplex (R := Mod2) σ ≫ ssetDualOfFun S n (φ₁ + φ₂) =
          S.ιChainComplex (R := Mod2) σ ≫ (f₁ + f₂)
        rw [Preadditive.comp_add, ιChainComplex_ssetDualOfFun, ιChainComplex_ssetDualOfFun,
          ιChainComplex_ssetDualOfFun]
        apply ModuleCat.hom_ext; ext; simp
      map_smul' := fun r φ => SSet.chainComplex_hom_ext fun σ => by
        let f : (S.chainComplex Mod2).X n ⟶ Mod2 := ssetDualOfFun S n φ
        change S.ιChainComplex (R := Mod2) σ ≫ ssetDualOfFun S n (r • φ) =
          S.ιChainComplex (R := Mod2) σ ≫ (r • f)
        rw [Linear.comp_smul, ιChainComplex_ssetDualOfFun, ιChainComplex_ssetDualOfFun]
        apply ModuleCat.hom_ext; ext; simp }
    (LinearMap.ext fun φ => funext fun σ => by
      change (S.ιChainComplex (R := Mod2) σ ≫ ssetDualOfFun S n φ).hom 1 = φ σ
      rw [ιChainComplex_ssetDualOfFun]; simp)
    (LinearMap.ext fun c => SSet.chainComplex_hom_ext fun σ => by
      let h : (S.chainComplex Mod2).X n ⟶ Mod2 := c
      change S.ιChainComplex (R := Mod2) σ ≫ ssetDualOfFun S n _ = S.ιChainComplex (R := Mod2) σ ≫ h
      rw [ιChainComplex_ssetDualOfFun]; apply ModuleCat.hom_ext; ext; simp; rfl)

private lemma ssetCochainEquivMod2Dual_d (S : SSet.{0}) (n : ℕ)
    (c : (mod2CochainComplex (S.chainComplex Mod2)).X n) :
    ssetCochainEquivMod2Dual S (n + 1) (((mod2CochainComplex (S.chainComplex Mod2)).d n (n + 1)).hom c) =
      Mod2CapProduct.coboundary S n (ssetCochainEquivMod2Dual S n c) := by
  funext σ; let h : (S.chainComplex Mod2).X n ⟶ Mod2 := c
  change (S.ιChainComplex (R := Mod2) σ ≫ ((S.chainComplex Mod2).d (n + 1) n ≫ h)).hom 1 = _
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    Mod2CapProduct.coboundary_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, zmod2_neg_one_pow, one_mul]; rfl

private lemma up_prev_eq (n : ℕ) : (ComplexShape.up ℕ).prev n = n - 1 := by
  cases n with
  | zero => exact (ComplexShape.up ℕ).prev_eq_self 0 (by simp)
  | succ m => exact (ComplexShape.up ℕ).prev_eq' rfl

private lemma up_next_eq (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 := (ComplexShape.up ℕ).next_eq' rfl

/-- Natural equivalence `Cohomology S n ≃ₗ (mod2CochainComplex (S.chainComplex Mod2)).homology n`. -/
def cohomologyEquivSmallCochain (S : SSet.{0}) (n : ℕ) :
    Mod2CapProduct.Cohomology S n ≃ₗ[ZMod 2] (mod2CochainComplex (S.chainComplex Mod2)).homology n := by
  let K := mod2CochainComplex (S.chainComplex Mod2); let SC := K.sc' (n - 1) n (n + 1)
  let eZ : cocycles S n ≃ₗ[ZMod 2] LinearMap.ker SC.g.hom :=
    { toFun := fun α => ⟨(ssetCochainEquivMod2Dual S n).symm α.1, by
        change (K.d n (n + 1)).hom ((ssetCochainEquivMod2Dual S n).symm α.1) = 0
        apply (ssetCochainEquivMod2Dual S (n + 1)).injective
        rw [map_zero, ssetCochainEquivMod2Dual_d, LinearEquiv.apply_symm_apply]; exact α.2⟩
      invFun := fun c => ⟨ssetCochainEquivMod2Dual S n c.1, by
        let c' : (mod2CochainComplex (S.chainComplex Mod2)).X n := c.1
        change Mod2CapProduct.coboundary S n (ssetCochainEquivMod2Dual S n c') = 0
        rw [← ssetCochainEquivMod2Dual_d, show (K.d n (n + 1)).hom c' = 0 from c.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun α => Subtype.ext ((ssetCochainEquivMod2Dual S n).apply_symm_apply α.1)
      right_inv := fun c => Subtype.ext ((ssetCochainEquivMod2Dual S n).symm_apply_apply c.1) }
  have hB : Submodule.map eZ.toLinearMap (coboundaries S n) = LinearMap.range SC.moduleCatToCycles := by
    ext ⟨c, hc⟩; simp only [Submodule.mem_map, LinearMap.mem_range]
    cases n with
    | zero =>
      constructor
      · rintro ⟨a, ha, h⟩; rw [show a = 0 from ha] at h; exact ⟨0, by rw [← h, map_zero, map_zero]⟩
      · rintro ⟨b, hb⟩
        have hc0 : c = 0 := by
          have h := congrArg Subtype.val hb; change (K.d 0 0).hom b = c at h
          rw [K.shape 0 0 (by simp)] at h; exact h.symm
        exact ⟨0, Submodule.zero_mem _, Subtype.ext (by
          change (ssetCochainEquivMod2Dual S 0).symm 0 = c; rw [map_zero]; exact hc0.symm)⟩
    | succ m =>
      constructor
      · rintro ⟨_, ⟨β, rfl⟩, h⟩; refine ⟨(ssetCochainEquivMod2Dual S m).symm β, Subtype.ext ?_⟩
        rw [← congrArg Subtype.val h]; apply (ssetCochainEquivMod2Dual S (m + 1)).injective
        change ssetCochainEquivMod2Dual S (m + 1) ((K.d m (m + 1)).hom _) =
          ssetCochainEquivMod2Dual S (m + 1) ((ssetCochainEquivMod2Dual S (m + 1)).symm _)
        rw [ssetCochainEquivMod2Dual_d, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl
      · rintro ⟨b, hb⟩
        let b' : (mod2CochainComplex (S.chainComplex Mod2)).X m := b
        refine ⟨⟨Mod2CapProduct.coboundary S m (ssetCochainEquivMod2Dual S m b'),
          Mod2CapProduct.coboundary_coboundary S m _⟩, ⟨ssetCochainEquivMod2Dual S m b', rfl⟩, Subtype.ext ?_⟩
        apply (ssetCochainEquivMod2Dual S (m + 1)).injective
        change ssetCochainEquivMod2Dual S (m + 1) ((ssetCochainEquivMod2Dual S (m + 1)).symm
          (Mod2CapProduct.coboundary S m (ssetCochainEquivMod2Dual S m b'))) =
          ssetCochainEquivMod2Dual S (m + 1) c
        rw [LinearEquiv.apply_symm_apply, ← ssetCochainEquivMod2Dual_d S m b']
        exact congrArg (ssetCochainEquivMod2Dual S (m + 1)) (congrArg Subtype.val hb)
  let eIso := SC.moduleCatHomologyIso.symm ≪≫ (K.homologyIsoSc' (n - 1) n (n + 1) (up_prev_eq n) (up_next_eq n)).symm
  let eH : (↥(LinearMap.ker SC.g.hom) ⧸ LinearMap.range SC.moduleCatToCycles) ≃ₗ[ZMod 2]
      (mod2CochainComplex (S.chainComplex Mod2)).homology n :=
    { toFun := eIso.hom.hom
      invFun := eIso.inv.hom
      map_add' := fun x y => map_add eIso.hom.hom x y
      map_smul' := fun r x => map_smul eIso.hom.hom r x
      left_inv := fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eIso.hom_inv_id) x
      right_inv := fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eIso.inv_hom_id) x }
  exact (Submodule.Quotient.equiv _ _ eZ hB).trans eH

private lemma cohomologyEquivSmallCochain_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ)
    (x : Mod2CapProduct.Cohomology S₂ n) :
    (HomologicalComplex.homologyMap (mod2CochainMap (SSet.chainComplexMap f Mod2)) n).hom
        (cohomologyEquivSmallCochain S₂ n x) =
      cohomologyEquivSmallCochain S₁ n (Mod2CapProduct.cohomologyMap f n x) := by
  refine Quotient.inductionOn' x fun α => ?_
  let K₂ := mod2CochainComplex (S₂.chainComplex Mod2); let K₁ := mod2CochainComplex (S₁.chainComplex Mod2)
  let φ := mod2CochainMap (SSet.chainComplexMap f Mod2)
  let S₂' := K₂.sc' (n - 1) n (n + 1); let S₁' := K₁.sc' (n - 1) n (n + 1)
  let ψ : S₂' ⟶ S₁' := (HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n (n + 1)).map φ
  let z₂ : S₂'.moduleCatLeftHomologyData.K :=
    ⟨(ssetCochainEquivMod2Dual S₂ n).symm α.1, by
      change (K₂.d n (n + 1)).hom ((ssetCochainEquivMod2Dual S₂ n).symm α.1) = 0
      apply (ssetCochainEquivMod2Dual S₂ (n + 1)).injective
      rw [map_zero, ssetCochainEquivMod2Dual_d, LinearEquiv.apply_symm_apply]; exact α.2⟩
  let z₁ : S₁'.moduleCatLeftHomologyData.K :=
    ⟨(ssetCochainEquivMod2Dual S₁ n).symm (cochainMap f n α.1), by
      change (K₁.d n (n + 1)).hom ((ssetCochainEquivMod2Dual S₁ n).symm (cochainMap f n α.1)) = 0
      apply (ssetCochainEquivMod2Dual S₁ (n + 1)).injective
      rw [map_zero, ssetCochainEquivMod2Dual_d, LinearEquiv.apply_symm_apply, ← cochainMap_coboundary,
        show Mod2CapProduct.coboundary S₂ n α.1 = 0 from α.2, map_zero]⟩
  have hcyc : (ShortComplex.cyclesMap ψ).hom (S₂'.moduleCatCyclesIso.inv.hom z₂) =
      S₁'.moduleCatCyclesIso.inv.hom z₁ := by
    apply (ModuleCat.mono_iff_injective S₁'.iCycles).mp inferInstance
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i ψ)) (S₂'.moduleCatCyclesIso.inv.hom z₂)
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S₂'.moduleCatCyclesIso_inv_iCycles) z₂
    have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S₁'.moduleCatCyclesIso_inv_iCycles) z₁
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2 h3
    change S₁'.iCycles.hom ((ShortComplex.cyclesMap ψ).hom _) = S₁'.iCycles.hom _
    rw [h1, h2, h3]; apply (ssetCochainEquivMod2Dual S₁ n).injective; funext σ
    let g₂ : (S₂.chainComplex Mod2).X n ⟶ Mod2 := (ssetCochainEquivMod2Dual S₂ n).symm α.1
    change (S₁.ιChainComplex (R := Mod2) σ ≫ ((SSet.chainComplexMap f Mod2).f n ≫ g₂)).hom 1 =
      ssetCochainEquivMod2Dual S₁ n ((ssetCochainEquivMod2Dual S₁ n).symm (cochainMap f n α.1)) σ
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, LinearEquiv.apply_symm_apply]
    exact congrFun ((ssetCochainEquivMod2Dual S₂ n).apply_symm_apply α.1) (f.app (op ⦋n⦌) σ)
  have hπ₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S₂'.moduleCatCyclesIso_inv_π) z₂
  have hπ₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S₁'.moduleCatCyclesIso_inv_π) z₁
  have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.homologyπ_naturality ψ))
    (S₂'.moduleCatCyclesIso.inv.hom z₂)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ₂ hπ₁ hnat
  have hsc : (ShortComplex.homologyMap ψ).hom (S₂'.moduleCatHomologyIso.inv.hom (S₂'.moduleCatLeftHomologyData.π.hom z₂)) =
      S₁'.moduleCatHomologyIso.inv.hom (S₁'.moduleCatLeftHomologyData.π.hom z₁) := by rw [← hπ₂, ← hπ₁, hnat, hcyc]
  have h1 : (K₂.isoSc' (n - 1) n (n + 1) (up_prev_eq n) (up_next_eq n)).inv ≫
      (HomologicalComplex.shortComplexFunctor _ _ n).map φ =
      ψ ≫ (K₁.isoSc' (n - 1) n (n + 1) (up_prev_eq n) (up_next_eq n)).inv := by
    apply ShortComplex.hom_ext <;> simp [ψ, HomologicalComplex.isoSc']
  have hiso : (K₂.homologyIsoSc' (n - 1) n (n + 1) (up_prev_eq n) (up_next_eq n)).inv ≫
      HomologicalComplex.homologyMap φ n =
      ShortComplex.homologyMap ψ ≫ (K₁.homologyIsoSc' (n - 1) n (n + 1) (up_prev_eq n) (up_next_eq n)).inv := by
    change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ = ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
    rw [← ShortComplex.homologyMap_comp, h1, ShortComplex.homologyMap_comp]
  have hf := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hiso)
    (S₂'.moduleCatHomologyIso.inv.hom (S₂'.moduleCatLeftHomologyData.π.hom z₂))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hf; rw [hsc] at hf
  exact hf

/-- Small-chains cohomology isomorphism on `Mod2CapProduct.Cohomology`. -/
theorem smallSSetIncl_cohomology_bijective {X : Type} [TopologicalSpace X] {ι : Type*}
    (𝒰 : ι → Set X) (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    Function.Bijective (Mod2CapProduct.cohomologyMap (smallSSetIncl (TopCat.of X) 𝒰) n) := by
  let e₁ := cohomologyEquivSmallCochain (topSSet X) n
  let e₂ := cohomologyEquivSmallCochain (smallSSet (TopCat.of X) 𝒰) n
  let iso := smallChainsCohomologyIso (TopCat.of X) 𝒰 h𝒰 n
  have hcomp : (Mod2CapProduct.cohomologyMap (smallSSetIncl (TopCat.of X) 𝒰) n : _ → _) =
      e₂.symm ∘ iso.hom.hom ∘ e₁ := by
    ext x; apply e₂.injective; simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    exact (cohomologyEquivSmallCochain_natural (smallSSetIncl (TopCat.of X) 𝒰) n x).symm
  rw [hcomp]
  have hiso_bij : Function.Bijective iso.hom.hom :=
    ⟨fun a b h => by
      have := congrArg iso.inv.hom h
      simpa using (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso.hom_inv_id) a).symm.trans
        (this.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso.hom_inv_id) b)),
     fun y => ⟨iso.inv.hom y, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso.inv_hom_id) y⟩⟩
  exact e₂.symm.bijective.comp (hiso_bij.comp e₁.bijective)

lemma cohomologyMap_bijective_of_iso {S₁ S₂ : SSet.{0}} (e : S₁ ≅ S₂) (n : ℕ) :
    Function.Bijective (Mod2CapProduct.cohomologyMap e.hom n) :=
  ⟨fun a b h => by
    have hi : ∀ z, Mod2CapProduct.cohomologyMap e.inv n (Mod2CapProduct.cohomologyMap e.hom n z) = z :=
      fun z => Quotient.inductionOn' z fun _ => congrArg (cohomologyMk _ n) (Subtype.ext (by
        change cochainMap e.inv n (cochainMap e.hom n _) = _; rw [← cochainMap_comp, e.inv_hom_id]; rfl))
    rw [← hi a, ← hi b, h],
   fun y => ⟨Mod2CapProduct.cohomologyMap e.inv n y, Quotient.inductionOn' y fun _ =>
    congrArg (cohomologyMk _ n) (Subtype.ext (by
      change cochainMap e.hom n (cochainMap e.inv n _) = _; rw [← cochainMap_comp, e.hom_inv_id]; rfl))⟩⟩

/-! ### 2. Homotopy Invariance via `PoincareDuality.topRelCohomologyEquivMod2` -/

/-- **Pair Homotopy Invariance** on `topRelCohomology`. -/
theorem topRelCohomologyMap_eq_of_pairHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : C(X, Y)} {hf : Set.MapsTo f A B} {hg : Set.MapsTo g A B}
    (H : Mod2RelativeHomology.PairHomotopy (⟨f, hf⟩ : Mod2RelativeHomology.PairMap X A Y B) ⟨g, hg⟩)
    (n : ℕ) : topRelCohomologyMap f hf n = topRelCohomologyMap g hg n := by
  have hnat : ∀ (φ : C(X, Y)) (hφ : Set.MapsTo φ A B) (x : topRelCohomology Y B n),
      PoincareDuality.topRelCohomologyEquivMod2 X A n (topRelCohomologyMap φ hφ n x) =
        Mod2RelativeHomology.relCohomologyMap ⟨φ, hφ⟩ n
          (PoincareDuality.topRelCohomologyEquivMod2 Y B n x) :=
    fun φ hφ x => Quotient.inductionOn' x fun α => by
      change Mod2RelativeHomology.relCohomologyMk X A n _ =
        Mod2RelativeHomology.relCohomologyMk X A n _
      exact congrArg (Mod2RelativeHomology.relCohomologyMk X A n)
        (Subtype.ext (Subtype.ext (LinearMap.ext fun c => by
          change Mod2CapProduct.kronecker (topSSet X) n (cochainMap (topSSetMap φ) n α.1)
              (PoincareDuality.mod2ChainToTop X n c) =
            Mod2CapProduct.kronecker (topSSet Y) n α.1
              (PoincareDuality.mod2ChainToTop Y n (Mod2RelativeHomology.chainMap φ n c))
          rw [PoincareDuality.mod2ChainToTop_chainMap, Mod2CapProduct.kronecker_chainMap])))
  refine LinearMap.ext fun x => (PoincareDuality.topRelCohomologyEquivMod2 X A n).injective ?_
  rw [hnat f hf, hnat g hg, Mod2RelativeHomology.relCohomologyMap_eq_of_pairHomotopy H n]

/-- **Homotopy Invariance** on `topCohomology`. -/
theorem topCohomologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) n = Mod2CapProduct.cohomologyMap (topSSetMap g) n := by
  let toAbs : topRelCohomology X ∅ n →ₗ[ZMod 2] topCohomology X n :=
    Submodule.liftQ _
      ((Mod2CapProduct.coboundaries (topSSet X) n).mkQ.comp
        ({ toFun := fun α => ⟨α.1, α.2.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          relCocycles (topSSet X) (subspaceSubcomplex X ∅) n →ₗ[ZMod 2] Mod2CapProduct.cocycles (topSSet X) n))
      (by
        cases n with
        | zero => rintro _ rfl; simp
        | succ k =>
          rintro _ ⟨β, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β.1, rfl⟩)
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun α => ?_
  have hrel : α.1 ∈ relCochains (topSSet Y) (subspaceSubcomplex Y ∅) n := by
    funext ⟨σ, hσ⟩
    exact False.elim (hσ ⟨⟨Pi.single (0 : Fin (n + 1)) (1 : ℝ),
      fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩, rfl⟩)
  let αr : relCocycles (topSSet Y) (subspaceSubcomplex Y ∅) n := ⟨α.1, hrel, α.2⟩
  have h1 := LinearMap.congr_fun (topRelCohomologyMap_eq_of_pairHomotopy
    (A := ∅) (B := ∅) (hf := fun _ h => h) (hg := fun _ h => h)
    ⟨H, fun _ _ h => h⟩ n) (relCohomologyMk (topSSet Y) (subspaceSubcomplex Y ∅) n αr)
  exact congrArg toAbs h1

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
