/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PoincareDualityCap

/-!
# Mod-2 Lefschetz Duality via Collar Deformation Retraction

Building on `PoincareDualityCap`, this module proves:

1. **Naturality of `singularHomologyIsoMathlib` & Homotopy Invariance of `topHomology`
   (unconditional):** `homologyIsoMathlib_natural`, `topHomologyMap_eq_of_homotopy`, and
   `topHomologyEquivOfHomotopyEquiv`.
2. **Topological Boundary Collars & Interior Deformation Retraction (unconditional):**
   `TopologicalBoundaryCollar W bdy` and `collarInteriorHomologyEquiv`, proving that the interior
   inclusion `bdyᶜ ↪ W` induces `H_m(bdyᶜ; 𝔽₂) ≃ₗ[𝔽₂] H_m(W; 𝔽₂)` equal to `(collarIncl bdy)_*`.
3. **Lefschetz Duality & Cup-Product Nondegeneracy (conditional on interior `hPD` and relative
   identification `eComp` / `hCompat`, to be discharged by manifold fundamental-class and
   excision assembly):** `lefschetzDualityEquiv`, `lefschetzDuality_above_dim`,
   `lefschetz_duality_cup_nondeg_left`, and `lefschetz_duality_cup_nondeg_right`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Naturality of `singularHomologyIsoMathlib` and Homotopy Invariance of `topHomology` -/

/-- Chain-complex morphism on `mod2ChainComplex` induced by `f : S₁ ⟶ S₂`. -/
noncomputable def mod2ChainComplexMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) :
    mod2ChainComplex S₁ ⟶ mod2ChainComplex S₂ where
  f n := ModuleCat.ofHom (chainMap f n)
  comm' i j hij := by
    have hi : j + 1 = i := hij; subst hi
    dsimp only [mod2ChainComplex]; rw [ChainComplex.of_d, ChainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => (chainMap_boundary f j z).symm)

lemma mod2ChainComplexIso_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) :
    mod2ChainComplexMap f ≫ (mod2ChainComplexIso S₂).hom =
      (mod2ChainComplexIso S₁).hom ≫ SSet.chainComplexMap f (ModuleCat.of (ZMod 2) (ZMod 2)) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2) (S₁ _⦋n⦌)).hom_ext fun k => ?_
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  let ιF : ∀ (S : SSet.{0}) (x : S _⦋n⦌), R ⟶ (mod2ChainComplex S).X n :=
    fun _ x => ModuleCat.ofHom (Finsupp.lsingle x (R := ZMod 2) (M := R))
  have hfac : ∀ (S : SSet.{0}) (x : S _⦋n⦌),
      ιF S x ≫ (mod2ChainComplexIso S).hom.f n = S.ιChainComplex x := fun S x =>
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2) (S _⦋n⦌))
      (S.isColimitChainComplexXCofan R n) ⟨x⟩
  have hmap : ιF S₁ k.as ≫ (mod2ChainComplexMap f).f n = ιF S₂ (f.app (op ⦋n⦌) k.as) :=
    ModuleCat.hom_ext (LinearMap.ext fun r => chainMap_single f n k.as r)
  change ιF S₁ k.as ≫ ((mod2ChainComplexMap f).f n ≫ (mod2ChainComplexIso S₂).hom.f n) =
    ιF S₁ k.as ≫ ((mod2ChainComplexIso S₁).hom.f n ≫ (SSet.chainComplexMap f R).f n)
  rw [← Category.assoc, hmap, hfac S₂ _, ← Category.assoc, hfac S₁ _, SSet.ι_chainComplexMap_f]

private lemma shortComplex_moduleCatHomologyIso_inv_natural
    {SC₁ SC₂ : ShortComplex (ModuleCat.{0} (ZMod 2))} (φ : SC₁ ⟶ SC₂)
    (hmap : SC₁.moduleCatLeftHomologyData.K ⟶ SC₂.moduleCatLeftHomologyData.K)
    (hh : hmap ≫ SC₂.moduleCatLeftHomologyData.i = SC₁.moduleCatLeftHomologyData.i ≫ φ.τ₂)
    (qmap : SC₁.moduleCatLeftHomologyData.H ⟶ SC₂.moduleCatLeftHomologyData.H)
    (hq : SC₁.moduleCatLeftHomologyData.π ≫ qmap = hmap ≫ SC₂.moduleCatLeftHomologyData.π) :
    qmap ≫ SC₂.moduleCatHomologyIso.inv =
      SC₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ := by
  have hepi : Epi SC₁.moduleCatLeftHomologyData.π :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  rw [← cancel_epi SC₁.moduleCatLeftHomologyData.π]
  have hCyc : SC₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ =
      hmap ≫ SC₂.moduleCatCyclesIso.inv := by
    rw [← cancel_mono SC₂.iCycles, Category.assoc, Category.assoc,
      ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc, hh]
  calc SC₁.moduleCatLeftHomologyData.π ≫ qmap ≫ SC₂.moduleCatHomologyIso.inv
      = (SC₁.moduleCatLeftHomologyData.π ≫ qmap) ≫ SC₂.moduleCatHomologyIso.inv :=
        (Category.assoc _ _ _).symm
    _ = hmap ≫ SC₂.moduleCatLeftHomologyData.π ≫ SC₂.moduleCatHomologyIso.inv := by
        rw [hq, Category.assoc]
    _ = hmap ≫ SC₂.moduleCatCyclesIso.inv ≫ SC₂.homologyπ := by
        rw [← ShortComplex.moduleCatCyclesIso_inv_π]
    _ = (SC₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ) ≫ SC₂.homologyπ := by
        rw [← Category.assoc, ← hCyc]
    _ = SC₁.moduleCatCyclesIso.inv ≫ SC₁.homologyπ ≫ ShortComplex.homologyMap φ := by
        rw [Category.assoc, ShortComplex.homologyπ_naturality]
    _ = SC₁.moduleCatLeftHomologyData.π ≫ SC₁.moduleCatHomologyIso.inv ≫
          ShortComplex.homologyMap φ := by
        rw [← Category.assoc, ShortComplex.moduleCatCyclesIso_inv_π, Category.assoc]

private lemma homologyIsoSc'_inv_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (a b c : ℕ)
    (ha : (ComplexShape.down ℕ).prev b = a) (hc : (ComplexShape.down ℕ).next b = c) :
    ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' _ _ a b c).map (mod2ChainComplexMap f)) ≫
      ((mod2ChainComplex S₂).homologyIsoSc' a b c ha hc).inv =
    ((mod2ChainComplex S₁).homologyIsoSc' a b c ha hc).inv ≫
      HomologicalComplex.homologyMap (mod2ChainComplexMap f) b := by
  let φ := mod2ChainComplexMap f
  change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ a b c).map φ) ≫
      ShortComplex.homologyMap ((mod2ChainComplex S₂).isoSc' a b c ha hc).inv =
    ShortComplex.homologyMap ((mod2ChainComplex S₁).isoSc' a b c ha hc).inv ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ b).map φ)
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  exact congrArg (fun g : (mod2ChainComplex S₁).sc' a b c ⟶ (mod2ChainComplex S₂).sc b =>
      ShortComplex.homologyMap g)
    ((HomologicalComplex.natIsoSc' (ModuleCat (ZMod 2)) (ComplexShape.down ℕ) a b c ha hc).inv.naturality φ)

private lemma homologyIsoMathlib_left_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (a b c : ℕ)
    (eK₁ : cycles S₁ b ≃ₗ[ZMod 2] LinearMap.ker ((mod2ChainComplex S₁).sc' a b c).g.hom)
    (eK₂ : cycles S₂ b ≃ₗ[ZMod 2] LinearMap.ker ((mod2ChainComplex S₂).sc' a b c).g.hom)
    (heK₁ : ∀ x : cycles S₁ b, (eK₁ x).1 = x.1)
    (heK₂ : ∀ x : cycles S₂ b, (eK₂ x).1 = x.1)
    (hmap₁ : Submodule.map eK₁.toLinearMap (boundaries S₁ b) =
      LinearMap.range ((mod2ChainComplex S₁).sc' a b c).moduleCatToCycles)
    (hmap₂ : Submodule.map eK₂.toLinearMap (boundaries S₂ b) =
      LinearMap.range ((mod2ChainComplex S₂).sc' a b c).moduleCatToCycles) :
    ModuleCat.ofHom (homologyMap f b) ≫
      ((Submodule.Quotient.equiv _ _ eK₂ hmap₂).toModuleIso.hom ≫
        ((mod2ChainComplex S₂).sc' a b c).moduleCatHomologyIso.inv) =
      ((Submodule.Quotient.equiv _ _ eK₁ hmap₁).toModuleIso.hom ≫
        ((mod2ChainComplex S₁).sc' a b c).moduleCatHomologyIso.inv) ≫
        ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' _ _ a b c).map (mod2ChainComplexMap f)) := by
  let SC₁ := (mod2ChainComplex S₁).sc' a b c
  let SC₂ := (mod2ChainComplex S₂).sc' a b c
  let eQ₁ := Submodule.Quotient.equiv _ _ eK₁ hmap₁
  let eQ₂ := Submodule.Quotient.equiv _ _ eK₂ hmap₂
  let ψ : SC₁ ⟶ SC₂ :=
    (HomologicalComplex.shortComplexFunctor' _ _ a b c).map (mod2ChainComplexMap f)
  let hK : SC₁.moduleCatLeftHomologyData.K ⟶ SC₂.moduleCatLeftHomologyData.K :=
    ModuleCat.ofHom
      { toFun := fun x => ⟨ψ.τ₂.hom x.1, by
          change SC₂.g.hom (ψ.τ₂.hom x.1) = 0
          have hc := ConcreteCategory.congr_hom ψ.comm₂₃ x.1
          change SC₂.g.hom (ψ.τ₂.hom x.1) = ψ.τ₃.hom (SC₁.g.hom x.1) at hc
          rw [hc, x.2, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let qmap : SC₁.moduleCatLeftHomologyData.H ⟶ SC₂.moduleCatLeftHomologyData.H :=
    ModuleCat.ofHom (eQ₂.toLinearMap.comp ((homologyMap f b).comp eQ₁.symm.toLinearMap))
  have hh : hK ≫ SC₂.moduleCatLeftHomologyData.i = SC₁.moduleCatLeftHomologyData.i ≫ ψ.τ₂ :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hq : SC₁.moduleCatLeftHomologyData.π ≫ qmap = hK ≫ SC₂.moduleCatLeftHomologyData.π :=
    ModuleCat.hom_ext (LinearMap.ext fun (x : LinearMap.ker SC₁.g.hom) => by
      have hsymm : eQ₁.symm (Submodule.Quotient.mk x) = homologyMk S₁ b (eK₁.symm x) := by
        apply eQ₁.injective; rw [LinearEquiv.apply_symm_apply]
        change Submodule.Quotient.mk x = Submodule.Quotient.mk (eK₁ (eK₁.symm x))
        rw [LinearEquiv.apply_symm_apply]
      change eQ₂ (homologyMap f b (eQ₁.symm (Submodule.Quotient.mk x))) = Submodule.Quotient.mk _
      rw [hsymm]; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      change (eK₂ ⟨chainMap f b (eK₁.symm x).1, _⟩).1 = chainMap f b x.1
      rw [heK₂]
      have hx : (eK₁ (eK₁.symm x)).1 = x.1 := congrArg Subtype.val (LinearEquiv.apply_symm_apply eK₁ x)
      rw [← hx, heK₁])
  have hSC := shortComplex_moduleCatHomologyIso_inv_natural ψ hK hh qmap hq
  let iQ₁ : ModuleCat.of (ZMod 2) (Homology S₁ b) ⟶ SC₁.moduleCatLeftHomologyData.H :=
    eQ₁.toModuleIso.hom
  let iQ₂ : ModuleCat.of (ZMod 2) (Homology S₂ b) ⟶ SC₂.moduleCatLeftHomologyData.H :=
    eQ₂.toModuleIso.hom
  have hcommQ : ModuleCat.ofHom (homologyMap f b) ≫ iQ₂ = iQ₁ ≫ qmap :=
    ModuleCat.hom_ext (LinearMap.ext fun z => by
      change eQ₂ (homologyMap f b z) = eQ₂ (homologyMap f b (eQ₁.symm (eQ₁ z)))
      rw [LinearEquiv.symm_apply_apply])
  change ModuleCat.ofHom (homologyMap f b) ≫ (iQ₂ ≫ SC₂.moduleCatHomologyIso.inv) =
    (iQ₁ ≫ SC₁.moduleCatHomologyIso.inv) ≫ ShortComplex.homologyMap ψ
  rw [← Category.assoc, hcommQ, Category.assoc, hSC, Category.assoc]

/-- Naturality of `homologyIsoMathlib` with respect to morphisms of simplicial sets `f : S₁ ⟶ S₂`. -/
theorem homologyIsoMathlib_natural {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) :
    ModuleCat.ofHom (homologyMap f n) ≫ (homologyIsoMathlib S₂ n).hom =
      (homologyIsoMathlib S₁ n).hom ≫ SSet.homologyMap f (ModuleCat.of (ZMod 2) (ZMod 2)) n := by
  let φ := mod2ChainComplexMap f
  have hRight : HomologicalComplex.homologyMap φ n ≫
      HomologicalComplex.homologyMap (mod2ChainComplexIso S₂).hom n =
      HomologicalComplex.homologyMap (mod2ChainComplexIso S₁).hom n ≫
        SSet.homologyMap f (ModuleCat.of (ZMod 2) (ZMod 2)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      mod2ChainComplexIso_natural]
  have hStep : ∀ (a c : ℕ) (ha : (ComplexShape.down ℕ).prev n = a)
      (hc : (ComplexShape.down ℕ).next n = c)
      (eK₁ : cycles S₁ n ≃ₗ[ZMod 2] LinearMap.ker ((mod2ChainComplex S₁).sc' a n c).g.hom)
      (eK₂ : cycles S₂ n ≃ₗ[ZMod 2] LinearMap.ker ((mod2ChainComplex S₂).sc' a n c).g.hom)
      (heK₁ : ∀ x : cycles S₁ n, (eK₁ x).1 = x.1)
      (heK₂ : ∀ x : cycles S₂ n, (eK₂ x).1 = x.1)
      (hmap₁ : Submodule.map eK₁.toLinearMap (boundaries S₁ n) =
        LinearMap.range ((mod2ChainComplex S₁).sc' a n c).moduleCatToCycles)
      (hmap₂ : Submodule.map eK₂.toLinearMap (boundaries S₂ n) =
        LinearMap.range ((mod2ChainComplex S₂).sc' a n c).moduleCatToCycles),
      ModuleCat.ofHom (homologyMap f n) ≫
        (((Submodule.Quotient.equiv _ _ eK₂ hmap₂).toModuleIso.hom ≫
            ((mod2ChainComplex S₂).sc' a n c).moduleCatHomologyIso.inv ≫
            ((mod2ChainComplex S₂).homologyIsoSc' a n c ha hc).inv) ≫
          HomologicalComplex.homologyMap (mod2ChainComplexIso S₂).hom n) =
        (((Submodule.Quotient.equiv _ _ eK₁ hmap₁).toModuleIso.hom ≫
            ((mod2ChainComplex S₁).sc' a n c).moduleCatHomologyIso.inv ≫
            ((mod2ChainComplex S₁).homologyIsoSc' a n c ha hc).inv) ≫
          HomologicalComplex.homologyMap (mod2ChainComplexIso S₁).hom n) ≫
        SSet.homologyMap f (ModuleCat.of (ZMod 2) (ZMod 2)) n := fun a c ha hc eK₁ eK₂ heK₁ heK₂ hmap₁ hmap₂ => by
    have hL := homologyIsoMathlib_left_natural f a n c eK₁ eK₂ heK₁ heK₂ hmap₁ hmap₂
    have hsc := homologyIsoSc'_inv_natural f a n c ha hc
    let iQ₁ : ModuleCat.of (ZMod 2) (Homology S₁ n) ⟶
        ((mod2ChainComplex S₁).sc' a n c).moduleCatLeftHomologyData.H :=
      (Submodule.Quotient.equiv _ _ eK₁ hmap₁).toModuleIso.hom
    let iQ₂ : ModuleCat.of (ZMod 2) (Homology S₂ n) ⟶
        ((mod2ChainComplex S₂).sc' a n c).moduleCatLeftHomologyData.H :=
      (Submodule.Quotient.equiv _ _ eK₂ hmap₂).toModuleIso.hom
    let u₁ : ModuleCat.of (ZMod 2) (Homology S₁ n) ⟶ ((mod2ChainComplex S₁).sc' a n c).homology :=
      iQ₁ ≫ ((mod2ChainComplex S₁).sc' a n c).moduleCatHomologyIso.inv
    let u₂ : ModuleCat.of (ZMod 2) (Homology S₂ n) ⟶ ((mod2ChainComplex S₂).sc' a n c).homology :=
      iQ₂ ≫ ((mod2ChainComplex S₂).sc' a n c).moduleCatHomologyIso.inv
    have hL' : ModuleCat.ofHom (homologyMap f n) ≫ u₂ =
        u₁ ≫ ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' _ _ a n c).map φ) := hL
    change ModuleCat.ofHom (homologyMap f n) ≫
        ((iQ₂ ≫ ((mod2ChainComplex S₂).sc' a n c).moduleCatHomologyIso.inv ≫
            ((mod2ChainComplex S₂).homologyIsoSc' a n c ha hc).inv) ≫
          HomologicalComplex.homologyMap (mod2ChainComplexIso S₂).hom n) =
        ((iQ₁ ≫ ((mod2ChainComplex S₁).sc' a n c).moduleCatHomologyIso.inv ≫
            ((mod2ChainComplex S₁).homologyIsoSc' a n c ha hc).inv) ≫
          HomologicalComplex.homologyMap (mod2ChainComplexIso S₁).hom n) ≫
        SSet.homologyMap f (ModuleCat.of (ZMod 2) (ZMod 2)) n
    calc ModuleCat.ofHom (homologyMap f n) ≫
          ((iQ₂ ≫ ((mod2ChainComplex S₂).sc' a n c).moduleCatHomologyIso.inv ≫
              ((mod2ChainComplex S₂).homologyIsoSc' a n c ha hc).inv) ≫
            HomologicalComplex.homologyMap (mod2ChainComplexIso S₂).hom n)
        = (ModuleCat.ofHom (homologyMap f n) ≫ u₂) ≫
          ((mod2ChainComplex S₂).homologyIsoSc' a n c ha hc).inv ≫
          HomologicalComplex.homologyMap (mod2ChainComplexIso S₂).hom n := by
            simp only [u₂, Category.assoc]
      _ = u₁ ≫ (ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor' _ _ a n c).map φ) ≫
            ((mod2ChainComplex S₂).homologyIsoSc' a n c ha hc).inv) ≫
          HomologicalComplex.homologyMap (mod2ChainComplexIso S₂).hom n := by
            rw [hL']; simp only [Category.assoc]
      _ = u₁ ≫ ((mod2ChainComplex S₁).homologyIsoSc' a n c ha hc).inv ≫
          (HomologicalComplex.homologyMap φ n ≫
            HomologicalComplex.homologyMap (mod2ChainComplexIso S₂).hom n) := by
            rw [hsc]; simp only [Category.assoc]; rfl
      _ = _ := by rw [hRight]; simp only [u₁, Category.assoc]
  cases n with
  | zero => exact hStep 1 0 (by simp) (by simp) _ _ (fun _ => rfl) (fun _ => rfl) _ _
  | succ k => exact hStep (k + 2) k (by simp) (by simp) _ _ (fun _ => rfl) (fun _ => rfl) _ _

/-- Homotopic continuous maps induce the exact same linear map on `topHomology`. -/
theorem topHomologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g)) (n : ℕ) :
    homologyMap (topSSetMap f) n = homologyMap (topSSetMap g) n := by
  have hMath : SSet.homologyMap (topSSetMap f) (ModuleCat.of (ZMod 2) (ZMod 2)) n =
      SSet.homologyMap (topSSetMap g) (ModuleCat.of (ZMod 2) (ZMod 2)) n :=
    HMod2_map_eq_of_homotopy H n
  have hMod : ModuleCat.ofHom (homologyMap (topSSetMap f) n) =
      ModuleCat.ofHom (homologyMap (topSSetMap g) n) := by
    rw [← cancel_mono (homologyIsoMathlib (topSSet Y) n).hom,
      homologyIsoMathlib_natural, homologyIsoMathlib_natural, hMath]
  exact congrArg ModuleCat.Hom.hom hMod

private lemma topHomologyMap_comp_eq_id {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (h : TopCat.Homotopy (TopCat.ofHom (g.comp f)) (𝟙 (TopCat.of X))) (n : ℕ) :
    (homologyMap (topSSetMap g) n).comp (homologyMap (topSSetMap f) n) = LinearMap.id :=
  LinearMap.ext fun z => by
    have hcomp : homologyMap (topSSetMap g) n (homologyMap (topSSetMap f) n z) =
        homologyMap (topSSetMap (g.comp f)) n z := by
      refine Quotient.inductionOn' z fun z => ?_
      change homologyMk _ n _ = homologyMk _ n _; congr 1; apply Subtype.ext
      change chainMap (topSSetMap g) n (chainMap (topSSetMap f) n z.1) =
        chainMap (topSSetMap (g.comp f)) n z.1
      rw [← chainMap_comp, ← TopCat.toSSet.map_comp]; rfl
    rw [LinearMap.comp_apply, LinearMap.id_apply, hcomp,
      topHomologyMap_eq_of_homotopy (g := ContinuousMap.id X) h n]
    refine Quotient.inductionOn' z fun z => ?_
    change homologyMk _ n _ = homologyMk _ n z; congr 1; apply Subtype.ext
    have hid : topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) := TopCat.toSSet.map_id _
    change chainMap (topSSetMap (ContinuousMap.id X)) n z.1 = z.1
    rw [hid, chainMap_id]

/-- A homotopy equivalence `f : C(X, Y)` with homotopy inverse `g : C(Y, X)` induces a linear
equivalence `topHomology X n ≃ₗ[ZMod 2] topHomology Y n` whose underlying map is `f_*`. -/
noncomputable def topHomologyEquivOfHomotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : TopCat.Homotopy (TopCat.ofHom (g.comp f)) (𝟙 (TopCat.of X)))
    (hgf : TopCat.Homotopy (TopCat.ofHom (f.comp g)) (𝟙 (TopCat.of Y))) (n : ℕ) :
    topHomology X n ≃ₗ[ZMod 2] topHomology Y n :=
  LinearEquiv.ofLinearMap (homologyMap (topSSetMap f) n) (homologyMap (topSSetMap g) n)
    (topHomologyMap_comp_eq_id g f hgf n) (topHomologyMap_comp_eq_id f g hfg n)

/-! ### 2. Topological Boundary Collars and Unconditional Interior Deformation Retraction -/

/-- A compact topological boundary collar around `bdy ⊆ W`: an open neighborhood
`collarSet ⊇ bdy` homeomorphic to `B × [0, 1)` (with `B` compact) sending `B × {0}` onto `bdy`. -/
structure TopologicalBoundaryCollar (W : Type) [TopologicalSpace W] (bdy : Set W) where
  B : Type
  [instTopB : TopologicalSpace B]
  [instCompactB : CompactSpace B]
  collarSet : Set W
  isOpen_collarSet : IsOpen collarSet
  bdy_subset_collar : bdy ⊆ collarSet
  collarHomeo : (B × Set.Ico (0 : ℝ) 1) ≃ₜ collarSet
  mem_bdy_iff : ∀ p : B × Set.Ico (0 : ℝ) 1, (collarHomeo p : W) ∈ bdy ↔ p.2.1 = 0

attribute [instance] TopologicalBoundaryCollar.instTopB TopologicalBoundaryCollar.instCompactB

/-- The boundary `bdy` of a compactly collared Hausdorff space `W` is closed, so `bdyᶜ` is open. -/
lemma TopologicalBoundaryCollar.isOpen_bdyCompl {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) : IsOpen bdyᶜ := by
  have hbdy : bdy = (fun b : C.B => (C.collarHomeo (b, ⟨0, le_rfl, zero_lt_one⟩) : W)) '' Set.univ := by
    ext w; constructor
    · intro hw
      let p := C.collarHomeo.symm ⟨w, C.bdy_subset_collar hw⟩
      have hp0 : p.2.1 = 0 := (C.mem_bdy_iff p).mp (by
        rwa [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)])
      refine ⟨p.1, trivial, ?_⟩
      have hpEq : p = (p.1, ⟨0, le_rfl, zero_lt_one⟩) := Prod.ext rfl (Subtype.ext hp0)
      calc (C.collarHomeo (p.1, ⟨0, le_rfl, zero_lt_one⟩) : W)
          = (C.collarHomeo p : W) := by rw [← hpEq]
        _ = w := congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)
    · rintro ⟨b, _, rfl⟩; exact (C.mem_bdy_iff _).mpr rfl
  rw [hbdy]
  exact (isCompact_univ.image (continuous_subtype_val.comp
    (C.collarHomeo.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed.isOpen_compl

/-- Inward collar coordinate homotopy `h(s, t) = (1 - s) * t + s * max (1/4 + t/2) t` on `[0, 1)`. -/
private noncomputable def collarPushCoord (s : unitInterval) (t : Set.Ico (0 : ℝ) 1) :
    Set.Ico (0 : ℝ) 1 :=
  ⟨(1 - (s : ℝ)) * t.1 + (s : ℝ) * max (1 / 4 + t.1 / 2) t.1, by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : 0 ≤ t.1 := t.2.1; have ht1 : t.1 < 1 := t.2.2
    have hm0 : 0 ≤ max (1 / 4 + t.1 / 2) t.1 := le_trans ht0 (le_max_right _ _)
    have hm1 : max (1 / 4 + t.1 / 2) t.1 < 1 := max_lt (by linarith) ht1
    refine ⟨by nlinarith, ?_⟩
    by_cases hs : (s : ℝ) = 0
    · simp [hs, ht1]
    · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith⟩

private lemma collarPushCoord_continuous :
    Continuous (fun p : unitInterval × Set.Ico (0 : ℝ) 1 => collarPushCoord p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun p : unitInterval × Set.Ico (0 : ℝ) 1 => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : unitInterval × Set.Ico (0 : ℝ) 1 => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub hs).mul ht).add
    (hs.mul (((continuous_const.add (ht.div_const 2)).max ht)))

private lemma collarPushCoord_ge (s : unitInterval) (t : Set.Ico (0 : ℝ) 1) :
    t.1 ≤ (collarPushCoord s t).1 := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hm : t.1 ≤ max (1 / 4 + t.1 / 2) t.1 := le_max_right _ _
  change t.1 ≤ (1 - (s : ℝ)) * t.1 + (s : ℝ) * max (1 / 4 + t.1 / 2) t.1; nlinarith

private lemma collarPushCoord_eq_self_of_ge_half (s : unitInterval) {t : Set.Ico (0 : ℝ) 1}
    (ht : 1 / 2 ≤ t.1) : collarPushCoord s t = t := Subtype.ext <| by
  have hm : max (1 / 4 + t.1 / 2) t.1 = t.1 := max_eq_right (by linarith)
  change (1 - (s : ℝ)) * t.1 + (s : ℝ) * max (1 / 4 + t.1 / 2) t.1 = t.1; rw [hm]; ring

private lemma collarPushCoord_one_pos (t : Set.Ico (0 : ℝ) 1) : 0 < (collarPushCoord 1 t).1 := by
  have ht0 : 0 ≤ t.1 := t.2.1
  have hm : 1 / 4 ≤ max (1 / 4 + t.1 / 2) t.1 := le_trans (by linarith) (le_max_left _ _)
  change 0 < (1 - (1 : ℝ)) * t.1 + (1 : ℝ) * max (1 / 4 + t.1 / 2) t.1; linarith

open Classical in
private noncomputable def collarHomotopyFun {W : Type} [TopologicalSpace W] {bdy : Set W}
    (C : TopologicalBoundaryCollar W bdy) (p : unitInterval × W) : W :=
  if h : p.2 ∈ C.collarSet then
    let q := C.collarHomeo.symm ⟨p.2, h⟩
    (C.collarHomeo (q.1, collarPushCoord p.1 q.2) : W)
  else p.2

private lemma collarHomotopyFun_continuous {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) : Continuous (collarHomotopyFun C) := by
  let halfIco : Set (Set.Ico (0 : ℝ) 1) := {t | t.1 ≤ 1 / 2}
  have hHalfComp : IsCompact halfIco := by
    have himg : halfIco = (fun x : Set.Icc (0 : ℝ) (1 / 2) =>
        (⟨x.1, x.2.1, lt_of_le_of_lt x.2.2 (by norm_num)⟩ : Set.Ico (0 : ℝ) 1)) '' Set.univ := by
      ext t; exact ⟨fun ht => ⟨⟨t.1, t.2.1, ht⟩, trivial, rfl⟩, by rintro ⟨x, _, rfl⟩; exact x.2.2⟩
    rw [himg]; exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
  let K : Set W := (fun p : C.B × Set.Ico (0 : ℝ) 1 => (C.collarHomeo p : W)) ''
    (Set.univ ×ˢ halfIco)
  have hKclosed : IsClosed K :=
    ((isCompact_univ.prod hHalfComp).image
      (continuous_subtype_val.comp C.collarHomeo.continuous)).isClosed
  let U₁ : Set (unitInterval × W) := Set.univ ×ˢ C.collarSet
  let U₂ : Set (unitInterval × W) := Set.univ ×ˢ Kᶜ
  have hU₁ : IsOpen U₁ := isOpen_univ.prod C.isOpen_collarSet
  have hU₂ : IsOpen U₂ := isOpen_univ.prod hKclosed.isOpen_compl
  have hCont₁ : ContinuousOn (collarHomotopyFun C) U₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hq : Continuous (fun x : U₁ => C.collarHomeo.symm ⟨x.1.2, x.2.2⟩) :=
      C.collarHomeo.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hg : Continuous (fun x : U₁ =>
        (C.collarHomeo ((C.collarHomeo.symm ⟨x.1.2, x.2.2⟩).1,
          collarPushCoord x.1.1 (C.collarHomeo.symm ⟨x.1.2, x.2.2⟩).2) : W)) :=
      continuous_subtype_val.comp (C.collarHomeo.continuous.comp
        ((continuous_fst.comp hq).prodMk
          (collarPushCoord_continuous.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp hq)))))
    refine hg.congr fun ⟨⟨s, w⟩, ⟨_, hw⟩⟩ => ?_
    change _ = collarHomotopyFun C (s, w)
    simp only [collarHomotopyFun, dif_pos hw]
  have hCont₂ : ContinuousOn (collarHomotopyFun C) U₂ := by
    refine continuous_snd.continuousOn.congr fun ⟨s, w⟩ ⟨_, hw⟩ => ?_
    by_cases h : w ∈ C.collarSet
    · simp only [collarHomotopyFun, dif_pos h]
      let q := C.collarHomeo.symm ⟨w, h⟩
      have hgt : 1 / 2 ≤ q.2.1 := le_of_not_ge fun hle => hw ⟨q, ⟨trivial, hle⟩,
        congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, h⟩)⟩
      rw [collarPushCoord_eq_self_of_ge_half s hgt]
      exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, h⟩)
    · exact dif_neg h
  rw [continuous_iff_continuousAt]; intro p
  by_cases h : p.2 ∈ C.collarSet
  · exact hCont₁.continuousAt (hU₁.mem_nhds ⟨trivial, h⟩)
  · refine hCont₂.continuousAt (hU₂.mem_nhds ⟨trivial, fun hK => h ?_⟩)
    rcases hK with ⟨q, _, hq⟩; rw [← hq]; exact (C.collarHomeo q).2

/-- Inclusion of the interior `bdyᶜ ↪ W`. -/
def collarIncl {W : Type} [TopologicalSpace W] (bdy : Set W) : C((bdyᶜ : Set W), W) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Unconditional collar interior homology isomorphism: the inclusion `bdyᶜ ↪ W` induces
`H_m(bdyᶜ; 𝔽₂) ≃ₗ[ZMod 2] H_m(W; 𝔽₂)` equal to `(collarIncl bdy)_*`. -/
noncomputable def collarInteriorHomologyEquiv {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) (m : ℕ) :
    topHomology (bdyᶜ : Set W) m ≃ₗ[ZMod 2] topHomology W m := by
  have hContH := collarHomotopyFun_continuous C
  have h0 : ∀ w : W, collarHomotopyFun C (0, w) = w := fun w => by
    by_cases h : w ∈ C.collarSet
    · simp only [collarHomotopyFun, dif_pos h]
      have hcoord : collarPushCoord 0 (C.collarHomeo.symm ⟨w, h⟩).2 =
          (C.collarHomeo.symm ⟨w, h⟩).2 := Subtype.ext (by
        change (1 - (0 : ℝ)) * _ + (0 : ℝ) * _ = _; ring)
      rw [hcoord]; exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w, h⟩)
    · exact dif_neg h
  have h1_mem : ∀ w : W, collarHomotopyFun C (1, w) ∈ bdyᶜ := fun w => by
    by_cases h : w ∈ C.collarSet
    · simp only [collarHomotopyFun, dif_pos h, Set.mem_compl_iff, C.mem_bdy_iff]
      exact ne_of_gt (collarPushCoord_one_pos _)
    · rw [collarHomotopyFun, dif_neg h]; exact fun hw => h (C.bdy_subset_collar hw)
  have hpres : ∀ (s : unitInterval) (w : (bdyᶜ : Set W)),
      collarHomotopyFun C (s, w.1) ∈ bdyᶜ := fun s w => by
    by_cases h : w.1 ∈ C.collarSet
    · simp only [collarHomotopyFun, dif_pos h, Set.mem_compl_iff, C.mem_bdy_iff]
      let q := C.collarHomeo.symm ⟨w.1, h⟩
      have hqne : q.2.1 ≠ 0 := fun hq0 => w.2 (by
        have := (C.mem_bdy_iff q).mpr hq0
        rwa [congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w.1, h⟩)] at this)
      exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne q.2.2.1 (Ne.symm hqne)) (collarPushCoord_ge s q.2))
    · rw [collarHomotopyFun, dif_neg h]; exact w.2
  let r : C(W, (bdyᶜ : Set W)) :=
    ⟨fun w => ⟨collarHomotopyFun C (1, w), h1_mem w⟩,
      (hContH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hW : TopCat.Homotopy (𝟙 (TopCat.of W)) (TopCat.ofHom ((collarIncl bdy).comp r)) :=
    ⟨⟨collarHomotopyFun C, hContH⟩, h0, fun _ => rfl⟩
  have hInt : TopCat.Homotopy (𝟙 (TopCat.of (bdyᶜ : Set W)))
      (TopCat.ofHom (r.comp (collarIncl bdy))) :=
    ⟨⟨fun p => ⟨collarHomotopyFun C (p.1, p.2.1), hpres p.1 p.2⟩,
      (hContH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
      fun w => Subtype.ext (h0 w.1), fun _ => rfl⟩
  exact topHomologyEquivOfHomotopyEquiv (collarIncl bdy) r hInt.symm hW.symm m

@[simp]
lemma collarInteriorHomologyEquiv_apply {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) (m : ℕ)
    (z : topHomology (bdyᶜ : Set W) m) :
    collarInteriorHomologyEquiv C m z = homologyMap (topSSetMap (collarIncl bdy)) m z := rfl

/-! ### 3. Lefschetz Duality Isomorphism and Cup-Product Nondegeneracy -/

/-- **Lefschetz Duality Isomorphism (`H^k(W, ∂W; 𝔽₂) ≃ₗ H_{n-k}(W; 𝔽₂)`):**
given a compactly collared Hausdorff pair `(W, bdy)` of dimension `n` with bijective interior
`dualityMap` and compactly supported cohomology identification `eComp` intertwining `dualityMap`
with `[W, ∂W] ∩ ·`, the cap map `α ↦ [W, ∂W] ∩ α` is a linear equivalence. -/
noncomputable def lefschetzDualityEquiv {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) {n : ℕ}
    (O : Mod2OrientationSystem W n) (fundRel : topRelHomology W bdy n)
    (eComp : ∀ k, CompactCohomology (bdyᶜ : Set W) k ≃ₗ[ZMod 2] topRelCohomology W bdy k)
    (hCompat : ∀ {k : ℕ} (hk : k ≤ n) (α : topRelCohomology W bdy k),
      collarInteriorHomologyEquiv C (n - k)
        (zHomologySubEquiv (bdyᶜ : Set W) hk
          (dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k ((eComp k).symm α))) =
        relCapRel (topSSet W) (subspaceSubcomplex W bdy)
          (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm fundRel) α)
    (hPD : ∀ k, Function.Bijective (dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k))
    {k : ℕ} (hk : k ≤ n) :
    topRelCohomology W bdy k ≃ₗ[ZMod 2] topHomology W (n - k) := by
  let f : topRelCohomology W bdy k →ₗ[ZMod 2] topHomology W (n - k) :=
    relCapRel (topSSet W) (subspaceSubcomplex W bdy)
      (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm fundRel)
  have hbij : Function.Bijective f := by
    let eH := collarInteriorHomologyEquiv C (n - k)
    let eDeg := zHomologySubEquiv (bdyᶜ : Set W) hk
    have hcomp : (f : topRelCohomology W bdy k → topHomology W (n - k)) =
        eH ∘ eDeg ∘ dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k ∘ (eComp k).symm :=
      funext fun α => (hCompat hk α).symm
    rw [hcomp]
    exact eH.bijective.comp (eDeg.bijective.comp ((hPD k).comp (eComp k).symm.bijective))
  exact LinearEquiv.ofBijective f hbij

@[simp]
lemma lefschetzDualityEquiv_apply {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) {n : ℕ}
    (O : Mod2OrientationSystem W n) (fundRel : topRelHomology W bdy n)
    (eComp : ∀ k, CompactCohomology (bdyᶜ : Set W) k ≃ₗ[ZMod 2] topRelCohomology W bdy k)
    (hCompat : ∀ {k : ℕ} (hk : k ≤ n) (α : topRelCohomology W bdy k),
      collarInteriorHomologyEquiv C (n - k)
        (zHomologySubEquiv (bdyᶜ : Set W) hk
          (dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k ((eComp k).symm α))) =
        relCapRel (topSSet W) (subspaceSubcomplex W bdy)
          (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm fundRel) α)
    (hPD : ∀ k, Function.Bijective (dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k))
    {k : ℕ} (hk : k ≤ n) (α : topRelCohomology W bdy k) :
    lefschetzDualityEquiv C O fundRel eComp hCompat hPD hk α =
      relCapRel (topSSet W) (subspaceSubcomplex W bdy)
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm fundRel) α := rfl

/-- Above dimension `n`, `H^k(W, ∂W; 𝔽₂) = 0`. -/
theorem lefschetzDuality_above_dim {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) {n : ℕ}
    (O : Mod2OrientationSystem W n)
    (eComp : ∀ k, CompactCohomology (bdyᶜ : Set W) k ≃ₗ[ZMod 2] topRelCohomology W bdy k)
    (hPD : ∀ k, Function.Bijective (dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k))
    {k : ℕ} (hk : n < k) : Subsingleton (topRelCohomology W bdy k) := by
  have hInt : ((n : ℤ) - k) = Int.negSucc (k - n - 1) := by omega
  have hsub : Subsingleton (ZHomology (bdyᶜ : Set W) ((n : ℤ) - k)) := by
    rw [hInt]; exact zHomologyNeg_subsingleton _ _
  exact ((hPD k).1.comp (eComp k).symm.injective).subsingleton

/-- **Lefschetz Duality Cup-Product Nondegeneracy (Left):**
if `⟨x ⌣ z, [W, ∂W]⟩ = 0` for all `z ∈ H^{n - k}(W, ∂W; 𝔽₂)`, then `x = 0` in `H^k(W; 𝔽₂)`. -/
theorem lefschetz_duality_cup_nondeg_left {W : Type} [TopologicalSpace W] [T2Space W]
    {bdy : Set W} (C : TopologicalBoundaryCollar W bdy) {n : ℕ}
    (O : Mod2OrientationSystem W n) (fundRel : topRelHomology W bdy n)
    (eComp : ∀ k, CompactCohomology (bdyᶜ : Set W) k ≃ₗ[ZMod 2] topRelCohomology W bdy k)
    (hCompat : ∀ {k : ℕ} (hk : k ≤ n) (α : topRelCohomology W bdy k),
      collarInteriorHomologyEquiv C (n - k)
        (zHomologySubEquiv (bdyᶜ : Set W) hk
          (dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k ((eComp k).symm α))) =
        relCapRel (topSSet W) (subspaceSubcomplex W bdy)
          (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm fundRel) α)
    (hPD : ∀ k, Function.Bijective (dualityMap O (bdyᶜ : Set W) C.isOpen_bdyCompl k))
    {k : ℕ} (hk : k ≤ n) (x : topCohomology W k)
    (hzero : ∀ z : topRelCohomology W bdy (n - k),
      relKronecker (topSSet W) (subspaceSubcomplex W bdy) (k + (n - k))
        (cupRelRight (topSSet W) (subspaceSubcomplex W bdy) x z)
        (relHomologyCast _ _ (Nat.add_sub_of_le hk).symm fundRel) = 0) : x = 0 := by
  apply kronecker_injective (topSSet W) k
  rw [map_zero]; refine LinearMap.ext fun w => ?_
  have hsub : n - k ≤ n := Nat.sub_le n k
  have hnk : n - (n - k) = k := Nat.sub_sub_self hk
  obtain ⟨z, hz⟩ := (lefschetzDualityEquiv C O fundRel eComp hCompat hPD hsub).surjective
    (homologyCast (topSSet W) hnk.symm w)
  have hw : relCapRel (topSSet W) (subspaceSubcomplex W bdy)
      (relHomologyCast _ _ (Nat.add_sub_of_le hk).symm fundRel) z = w := by
    have h1 := congrArg (homologyCast (topSSet W) hnk) hz
    simp only [lefschetzDualityEquiv_apply] at h1
    have hcast : ∀ (m : ℕ) (heq : m = k) (u : topRelHomology W bdy (m + (n - k))),
        homologyCast (topSSet W) heq (relCapRel (topSSet W) (subspaceSubcomplex W bdy) u z) =
        relCapRel (topSSet W) (subspaceSubcomplex W bdy)
          (relHomologyCast _ _ (congrArg (· + (n - k)) heq) u) z := by rintro _ rfl _; rfl
    have hcomp : ∀ (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) (u : topRelHomology W bdy a),
        relHomologyCast (topSSet W) (subspaceSubcomplex W bdy) h₂ (relHomologyCast _ _ h₁ u) =
        relHomologyCast _ _ (h₁.trans h₂) u := by rintro _ _ _ rfl rfl _; rfl
    have hid : ∀ (m : ℕ) (heq : m = k),
        homologyCast (topSSet W) heq (homologyCast (topSSet W) heq.symm w) = w := by rintro _ rfl; rfl
    rw [hcast _ hnk, hcomp _ _ _ _ _ _, hid _ hnk] at h1; exact h1
  rw [← hw, kronecker_relCapRel, hzero z]; rfl

/-- **Lefschetz Duality Cup-Product Nondegeneracy (Right):**
whenever `α ↦ [W, ∂W] ∩ α : H^{n-k}(W; 𝔽₂) →ₗ H_k(W, ∂W; 𝔽₂)` is surjective,
`(∀ x ∈ H^{n-k}(W; 𝔽₂), ⟨z ⌣ x, [W, ∂W]⟩ = 0) → z = 0` in `H^k(W, ∂W; 𝔽₂)`. -/
theorem lefschetz_duality_cup_nondeg_right {W : Type} [TopologicalSpace W] {bdy : Set W}
    {n k : ℕ} (hk : k ≤ n) (fundRel : topRelHomology W bdy n)
    (hsurj : Function.Surjective
      (relCapAbs (topSSet W) (subspaceSubcomplex W bdy)
        (relHomologyCast _ _ (Nat.add_sub_of_le hk).symm fundRel)))
    (z : topRelCohomology W bdy k)
    (hzero : ∀ x : topCohomology W (n - k),
      relKronecker (topSSet W) (subspaceSubcomplex W bdy) (k + (n - k))
        (cupRelLeft (topSSet W) (subspaceSubcomplex W bdy) z x)
        (relHomologyCast _ _ (Nat.add_sub_of_le hk).symm fundRel) = 0) : z = 0 := by
  apply relKronecker_injective (topSSet W) (subspaceSubcomplex W bdy) k
  rw [map_zero]; refine LinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := hsurj w
  rw [relKronecker_relCapAbs, hzero x]; rfl

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
