/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.HomologySerreCore
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralHomologyCore

/-!
# Simplicial Integral Homology Homotopy Invariance, Triples, Excision, and Normalized Chains

Develops the simplicial integral homology building blocks for the homological Serre spectral
sequence:

1. **Simplicial homotopy invariance (`intHomologyMap_eq_of_ssetHomotopy`,
   `intRelHomologyMap_eq_of_ssetPairHomotopy`, `intHomologyEquivOfRetract`,
   `intRelHomologyEquivOfPairHomotopyEquiv`).**
2. **Triple connecting isomorphism and complement-bijection excision (`intTripleConnect`,
   `intTripleConnect_natural`, `intTripleConnect_bijective_of_subsingleton`,
   `intRelHomologyEquivOfComplBij`).**
3. **Normalized integral simplicial chains (`IntNormChain`, `intNormBoundary`, `intNormComplex`,
   `intNormHomologyEquiv`).**
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.IntegralSmallChains
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

/-! ### 1. Simplicial Homotopy Invariance for `IntHomology` and `IntRelHomology` -/

lemma intChainEquivComplex_map {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (z : IntChain S₁ n) :
    intChainEquivComplex S₂ n (intChainMap f n z) =
      ((SSet.chainComplexMap f ZModObj).f n).hom (intChainEquivComplex S₁ n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => by
    rw [intChainMap_single, intChainEquivComplex_single, intChainEquivComplex_single]
    change _ = (S₁.ιChainComplex (R := ZModObj) σ ≫ (SSet.chainComplexMap f ZModObj).f n).hom r
    rw [SSet.ι_chainComplexMap_f]

private def ssetChainHomotopy {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Homotopy (SSet.chainComplexMap f ZModObj) (SSet.chainComplexMap g ZModObj) :=
  (H.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)).toChainHomotopy

/-- Simplicial homotopy invariance of `IntHomology`. -/
theorem intHomologyMap_eq_of_ssetHomotopy {X Y : SSet.{0}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) (n : ℕ) :
    intHomologyMap f n = intHomologyMap g n := by
  let hChain := ssetChainHomotopy H
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change intHomologyMk Y n _ = intHomologyMk Y n _
  rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨(intChainEquivComplex Y (n + 1)).symm ((hChain.hom n (n + 1)).hom (intChainEquivComplex X n z.1)), Subtype.ext ?_⟩
  apply (intChainEquivComplex Y n).injective
  change intChainEquivComplex Y n (intBoundary Y n _) =
    intChainEquivComplex Y n (intChainMap f n z.1 - intChainMap g n z.1)
  rw [intChainEquivComplex_boundary, LinearEquiv.apply_symm_apply, map_sub,
    intChainEquivComplex_map, intChainEquivComplex_map]
  have hcomm := congrArg (fun φ => φ.hom (intChainEquivComplex X n z.1)) (hChain.comm n)
  simp only [ModuleCat.hom_add, LinearMap.add_apply] at hcomm
  have hdNext : (dNext n hChain.hom).hom (intChainEquivComplex X n z.1) = 0 := by
    cases n with
    | zero => rw [dNext_eq_zero hChain.hom 0 (by simp)]; rfl
    | succ k =>
      rw [dNext_eq hChain.hom (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)]
      change (hChain.hom k (k + 1)).hom (((X.chainComplex ZModObj).d (k + 1) k).hom (intChainEquivComplex X (k + 1) z.1)) = 0
      rw [← intChainEquivComplex_boundary, show intBoundary X k z.1 = 0 from z.2, map_zero, map_zero]
  have hprev : (prevD n hChain.hom).hom (intChainEquivComplex X n z.1) =
      ((Y.chainComplex ZModObj).d (n + 1) n).hom ((hChain.hom n (n + 1)).hom (intChainEquivComplex X n z.1)) := by
    rw [prevD_eq hChain.hom (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]; rfl
  rw [hdNext, zero_add, hprev] at hcomm
  rw [hcomm, add_sub_cancel_right]

/-- Simplicial pair homotopy invariance of `IntRelHomology`. -/
theorem intRelHomologyMap_eq_of_ssetPairHomotopy {X Y : SSet.{0}} {A : X.Subcomplex} {B : Y.Subcomplex}
    {f g : X ⟶ Y}
    (hf : ∀ m (σ : X.obj m), σ ∈ A.obj m → f.app m σ ∈ B.obj m)
    (hg : ∀ m (σ : X.obj m), σ ∈ A.obj m → g.app m σ ∈ B.obj m)
    (H : SSet.Homotopy f g)
    (hH : ∀ m (σ : (X ⊗ Δ[1]).obj m), σ.1 ∈ A.obj m → H.h.app m σ ∈ B.obj m) (n : ℕ) :
    intRelHomologyMap f hf n = intRelHomologyMap g hg n := by
  let hChain := ssetChainHomotopy H
  let H_A : SSet.Homotopy (intSubRestrictHom f hf) (intSubRestrictHom g hg) :=
    { h := { app := fun m => TypeCat.ofHom fun x => ⟨H.h.app m (x.1.1, x.2), hH m (x.1.1, x.2) x.1.2⟩
             naturality := fun q₁ q₂ ψ => by
               ext ⟨⟨σ, _⟩, τ⟩; apply Subtype.ext
               change H.h.app q₂ (X.map ψ σ, Δ[1].map ψ τ) = Y.map ψ (H.h.app q₁ (σ, τ))
               exact ConcreteCategory.congr_hom (H.h.naturality ψ) ((σ, τ) : (X ⊗ Δ[1]).obj q₁) }
      h₀ := by ext m x; apply Subtype.ext; change (SSet.ι₀ ≫ H.h).app m x.1 = f.app m x.1; exact ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ m) x.1
      h₁ := by ext m x; apply Subtype.ext; change (SSet.ι₁ ≫ H.h).app m x.1 = g.app m x.1; exact ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ m) x.1
      rel := by ext m ⟨⟨_, hx⟩, _⟩; exact hx.elim }
  let hChainA := ssetChainHomotopy H_A
  have hsub_hom : ∀ (k : ℕ) (w : IntChain X k), w ∈ intSubcomplexChains X A k →
      (intChainEquivComplex Y (k + 1)).symm ((hChain.hom k (k + 1)).hom (intChainEquivComplex X k w)) ∈
        intSubcomplexChains Y B (k + 1) := by
    rintro k _ ⟨a, rfl⟩
    have hsset : (A.ι ▷ Δ[1]) ≫ H.h = H_A.h ≫ B.ι := by ext _ _; rfl
    refine Finsupp.induction_linear a (by simp only [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ h1 h2 => by simp only [map_add]; exact Submodule.add_mem _ h1 h2) fun σ r => ?_
    have hmor : X.ιChainComplex (R := ZModObj) σ.1 ≫ hChain.hom k (k + 1) =
        (A : SSet.{0}).ιChainComplex (R := ZModObj) σ ≫ hChainA.hom k (k + 1) ≫
        (SSet.chainComplexMap B.ι ZModObj).f (k + 1) := by
      change X.ιChainComplex (R := ZModObj) (A.ι.app _ σ) ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
          (H.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)) k (k + 1) =
        (A : SSet.{0}).ιChainComplex (R := ZModObj) σ ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom
          (H_A.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)) k (k + 1) ≫ _
      simp only [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg, Preadditive.neg_comp,
        Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
      have h1 : X.ιChainComplex (R := ZModObj) (A.ι.app _ σ) ≫
          ((H.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)).h j) =
          Y.ιChainComplex (R := ZModObj) ((H.toSimplicialObjectHomotopy.h j) (A.ι.app _ σ)) := colimit.ι_desc _ _
      have h2 : (A : SSet.{0}).ιChainComplex (R := ZModObj) σ ≫
          ((H_A.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj ZModObj)).h j) ≫
          (SSet.chainComplexMap B.ι ZModObj).f (k + 1) =
          Y.ιChainComplex (R := ZModObj) (B.ι.app _ ((H_A.toSimplicialObjectHomotopy.h j) σ)) := by
        rw [← Category.assoc, show (A : SSet.{0}).ιChainComplex (R := ZModObj) σ ≫ _ =
          (B : SSet.{0}).ιChainComplex (R := ZModObj) ((H_A.toSimplicialObjectHomotopy.h j) σ) from colimit.ι_desc _ _,
          SSet.ι_chainComplexMap_f]
      rw [h1, h2]; congr 1
    let cB : IntChain (B : SSet.{0}) (k + 1) := (intChainEquivComplex (B : SSet.{0}) (k + 1)).symm
      ((hChainA.hom k (k + 1)).hom (((A : SSet.{0}).ιChainComplex (R := ZModObj) σ).hom r))
    refine ⟨cB, ?_⟩; apply (intChainEquivComplex Y (k + 1)).injective
    rw [intChainEquivComplex_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      intChainMap_single, intChainEquivComplex_single]
    have hcomp := congrArg (fun φ => φ.hom r) hmor
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
    exact hcomp.symm
  ext x; refine Quotient.inductionOn' x fun z => ?_
  change intRelHomologyMk Y B n _ = intRelHomologyMk Y B n _
  rw [← sub_eq_zero, ← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have hcomm := congrArg (fun φ => φ.hom (intChainEquivComplex X n z.1)) (hChain.comm n)
  simp only [ModuleCat.hom_add] at hcomm
  let w : IntChain Y (n + 1) := (intChainEquivComplex Y (n + 1)).symm
    ((hChain.hom n (n + 1)).hom (intChainEquivComplex X n z.1))
  have hprev : (prevD n hChain.hom).hom (intChainEquivComplex X n z.1) =
      intChainEquivComplex Y n (intBoundary Y n w) := by
    rw [intChainEquivComplex_boundary, LinearEquiv.apply_symm_apply,
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]; rfl
  have hdNext_mem : (intChainEquivComplex Y n).symm ((dNext n hChain.hom).hom (intChainEquivComplex X n z.1)) ∈
      intSubcomplexChains Y B n := by
    cases n with
    | zero => rw [dNext_eq_zero _ 0 (by simp)]; change (intChainEquivComplex Y 0).symm 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
    | succ k =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)]
      change (intChainEquivComplex Y (k + 1)).symm ((hChain.hom k (k + 1)).hom (((X.chainComplex ZModObj).d (k + 1) k).hom _)) ∈ _
      rw [← intChainEquivComplex_boundary]; exact hsub_hom k (intBoundary X k z.1) z.2
  rcases hdNext_mem with ⟨aB, haB⟩
  have hdiff : intChainMap f n z.1 - intChainMap g n z.1 = intBoundary Y n w + intChainMap B.ι n aB := by
    apply (intChainEquivComplex Y n).injective
    rw [map_sub, map_add, haB, LinearEquiv.apply_symm_apply, ← hprev,
      intChainEquivComplex_map, intChainEquivComplex_map, hcomm]
    simp only [LinearMap.add_apply]; abel
  convert Submodule.add_mem (intRelBoundaries Y B n)
      (Submodule.mem_sup_left ⟨w, rfl⟩) (Submodule.mem_sup_right ⟨aB, rfl⟩) using 1
  exact Subtype.ext hdiff

/-- Simplicial deformation retraction induces an isomorphism on `IntHomology`. -/
def intHomologyEquivOfRetract {A X : SSet.{0}} (i : A ⟶ X) (r : X ⟶ A) (H : X ⊗ Δ[1] ⟶ X)
    (hir : i ≫ r = 𝟙 A) (hH0 : SSet.ι₀ ≫ H = 𝟙 X) (hH1 : SSet.ι₁ ≫ H = r ≫ i) (n : ℕ) :
    IntHomology A n ≃ₗ[ℤ] IntHomology X n :=
  LinearEquiv.ofLinearMap (intHomologyMap i n) (intHomologyMap r n)
    (by
      rw [show (intHomologyMap i n).comp (intHomologyMap r n) = intHomologyMap (r ≫ i) n from
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk X n) (Subtype.ext (intChainMap_comp r i n _).symm)]
      exact (intHomologyMap_eq_of_ssetHomotopy
        { h := H, h₀ := hH0, h₁ := hH1, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim } n).symm.trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk X n) (Subtype.ext (intChainMap_id X n _))))
    (by
      rw [show (intHomologyMap r n).comp (intHomologyMap i n) = intHomologyMap (i ≫ r) n from
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk A n) (Subtype.ext (intChainMap_comp i r n _).symm), hir]
      exact LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk A n) (Subtype.ext (intChainMap_id A n _)))

/-- Simplicial pair homotopy equivalence induces an isomorphism on `IntRelHomology`. -/
def intRelHomologyEquivOfPairHomotopyEquiv {X Y : SSet.{0}} {A : X.Subcomplex} {B : Y.Subcomplex}
    (f : X ⟶ Y) (g : Y ⟶ X)
    (hf : ∀ m (σ : X.obj m), σ ∈ A.obj m → f.app m σ ∈ B.obj m)
    (hg : ∀ m (σ : Y.obj m), σ ∈ B.obj m → g.app m σ ∈ A.obj m)
    (H₁ : X ⊗ Δ[1] ⟶ X) (hH₁0 : SSet.ι₀ ≫ H₁ = f ≫ g) (hH₁1 : SSet.ι₁ ≫ H₁ = 𝟙 X)
    (hH₁A : ∀ m (σ : (X ⊗ Δ[1]).obj m), σ.1 ∈ A.obj m → H₁.app m σ ∈ A.obj m)
    (H₂ : Y ⊗ Δ[1] ⟶ Y) (hH₂0 : SSet.ι₀ ≫ H₂ = 𝟙 Y) (hH₂1 : SSet.ι₁ ≫ H₂ = g ≫ f)
    (hH₂B : ∀ m (σ : (Y ⊗ Δ[1]).obj m), σ.1 ∈ B.obj m → H₂.app m σ ∈ B.obj m) (n : ℕ) :
    IntRelHomology X A n ≃ₗ[ℤ] IntRelHomology Y B n :=
  LinearEquiv.ofLinearMap (intRelHomologyMap f hf n) (intRelHomologyMap g hg n)
    (by
      have hcomp : (intRelHomologyMap f hf n).comp (intRelHomologyMap g hg n) =
          intRelHomologyMap (g ≫ f) (fun m σ hσ => hf m _ (hg m σ hσ)) n :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intRelHomologyMk Y B n) (Subtype.ext (intChainMap_comp g f n _).symm)
      rw [hcomp]
      exact (intRelHomologyMap_eq_of_ssetPairHomotopy (A := B) (B := B) (f := 𝟙 Y) (g := g ≫ f)
        (fun _ _ h => h) (fun m σ hσ => hf m _ (hg m σ hσ))
        { h := H₂, h₀ := hH₂0, h₁ := hH₂1, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim } hH₂B n).symm.trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intRelHomologyMk Y B n) (Subtype.ext (intChainMap_id Y n _))))
    (by
      have hcomp : (intRelHomologyMap g hg n).comp (intRelHomologyMap f hf n) =
          intRelHomologyMap (f ≫ g) (fun m σ hσ => hg m _ (hf m σ hσ)) n :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intRelHomologyMk X A n) (Subtype.ext (intChainMap_comp f g n _).symm)
      rw [hcomp]
      exact (intRelHomologyMap_eq_of_ssetPairHomotopy (A := A) (B := A) (f := f ≫ g) (g := 𝟙 X)
        (fun m σ hσ => hg m _ (hf m σ hσ)) (fun _ _ h => h)
        { h := H₁, h₀ := hH₁0, h₁ := hH₁1, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim } hH₁A n).trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intRelHomologyMk X A n) (Subtype.ext (intChainMap_id X n _))))

/-! ### 2. Triple Connecting Homomorphism and Complement-Bijection Excision -/

/-- Connecting homomorphism `∂_* : H_{n+1}(X, A; ℤ) →ₗ[ℤ] H_n(A, B; ℤ)` for a triple `B ≤ A ≤ X`. -/
def intTripleConnect (X : SSet.{0}) (A B : X.Subcomplex) (_hBA : B ≤ A) (n : ℕ) :
    IntRelHomology X A (n + 1) →ₗ[ℤ] IntRelHomology (A : SSet.{0}) (B.preimage A.ι) n :=
  let liftA (z : intRelCycles X A (n + 1)) : intRelCycles (A : SSet.{0}) (B.preimage A.ι) n :=
    ⟨Classical.choose z.2, by
      cases n with
      | zero => trivial
      | succ k =>
        change intBoundary (A : SSet.{0}) k (Classical.choose z.2) ∈ intSubcomplexChains (A : SSet.{0}) (B.preimage A.ι) k
        have h0 : intBoundary (A : SSet.{0}) k (Classical.choose z.2) = 0 :=
          intChainMap_subcomplex_ι_inj X A k (by rw [intChainMap_boundary, Classical.choose_spec z.2, intBoundary_intBoundary, map_zero])
        rw [h0]; exact Submodule.zero_mem _⟩
  Submodule.liftQ _
    { toFun := fun z => intRelHomologyMk (A : SSet.{0}) (B.preimage A.ι) n (liftA z)
      map_add' := fun z₁ z₂ => congrArg (intRelHomologyMk _ _ n) (Subtype.ext <| intChainMap_subcomplex_ι_inj X A n <| by
        change intChainMap A.ι n (Classical.choose (z₁ + z₂).2) = intChainMap A.ι n (Classical.choose z₁.2 + Classical.choose z₂.2)
        rw [map_add, Classical.choose_spec (z₁ + z₂).2, Classical.choose_spec z₁.2, Classical.choose_spec z₂.2]; exact map_add _ _ _)
      map_smul' := fun r z => congrArg (intRelHomologyMk _ _ n) (Subtype.ext <| intChainMap_subcomplex_ι_inj X A n <| by
        change intChainMap A.ι n (Classical.choose (r • z).2) = intChainMap A.ι n (r • Classical.choose z.2)
        rw [map_zsmul, Classical.choose_spec (r • z).2, Classical.choose_spec z.2]; exact map_zsmul _ _ _) }
    (sup_le
      (by rintro _ ⟨w, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr <| Submodule.mem_sup_left ⟨0, Subtype.ext <| intChainMap_subcomplex_ι_inj X A n ?_⟩
          have hmem : intBoundary X n (intBoundary X (n + 1) w) ∈ intSubcomplexChains X A n := intBoundary_mem_relCycles X A (n + 1) w
          change intChainMap A.ι n (intBoundary (A : SSet.{0}) n 0) = intChainMap A.ι n (Classical.choose hmem)
          rw [map_zero, map_zero, Classical.choose_spec hmem]; exact (intBoundary_intBoundary X n w).symm)
      (by rintro _ ⟨a, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr <| Submodule.mem_sup_left ⟨a, Subtype.ext <| intChainMap_subcomplex_ι_inj X A n ?_⟩
          have hmem : intBoundary X n (intChainMap A.ι (n + 1) a) ∈ intSubcomplexChains X A n := intChainMap_ι_mem_relCycles X A (n + 1) a
          change intChainMap A.ι n (intBoundary (A : SSet.{0}) n a) = intChainMap A.ι n (Classical.choose hmem)
          rw [intChainMap_boundary, Classical.choose_spec hmem]))

lemma intTripleConnect_spec {X : SSet.{0}} {A B : X.Subcomplex} (hBA : B ≤ A) {n : ℕ}
    (z : intRelCycles X A (n + 1)) (a : intRelCycles (A : SSet.{0}) (B.preimage A.ι) n)
    (ha : intChainMap A.ι n a.1 = intBoundary X n z.1) :
    intTripleConnect X A B hBA n (intRelHomologyMk X A (n + 1) z) =
      intRelHomologyMk (A : SSet.{0}) (B.preimage A.ι) n a :=
  congrArg (intRelHomologyMk _ _ n) (Subtype.ext <| intChainMap_subcomplex_ι_inj X A n <| by
    change intChainMap A.ι n (Classical.choose z.2) = intChainMap A.ι n a.1; rw [Classical.choose_spec z.2, ha])

lemma intTripleConnect_natural {X Y : SSet.{0}} (f : X ⟶ Y) {A₁ B₁ : X.Subcomplex} {A₂ B₂ : Y.Subcomplex}
    (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂)
    (hfA : ∀ m (σ : X.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (hfB : ∀ m (σ : X.obj m), σ ∈ B₁.obj m → f.app m σ ∈ B₂.obj m) (n : ℕ)
    (x : IntRelHomology X A₁ (n + 1)) :
    intRelHomologyMap (intSubRestrictHom f hfA) (fun m σ hσ => hfB m σ.1 hσ) n (intTripleConnect X A₁ B₁ h₁ n x) =
      intTripleConnect Y A₂ B₂ h₂ n (intRelHomologyMap f hfA (n + 1) x) :=
  Quotient.inductionOn' x fun z => by
    let a₁ : intRelCycles (A₁ : SSet.{0}) (B₁.preimage A₁.ι) n :=
      ⟨Classical.choose z.2, by
        cases n with
        | zero => trivial
        | succ k =>
          have h0 : intBoundary (A₁ : SSet.{0}) k (Classical.choose z.2) = 0 :=
            intChainMap_subcomplex_ι_inj X A₁ k (by rw [intChainMap_boundary, Classical.choose_spec z.2, intBoundary_intBoundary, map_zero])
          change intBoundary (A₁ : SSet.{0}) k (Classical.choose z.2) ∈ intSubcomplexChains (A₁ : SSet.{0}) (B₁.preimage A₁.ι) k
          rw [h0]; exact Submodule.zero_mem _⟩
    have ha₁ : intChainMap A₁.ι n a₁.1 = intBoundary X n z.1 := Classical.choose_spec z.2
    change intRelHomologyMap (intSubRestrictHom f hfA) _ n (intTripleConnect X A₁ B₁ h₁ n (intRelHomologyMk X A₁ (n + 1) z)) =
      intTripleConnect Y A₂ B₂ h₂ n (intRelHomologyMk Y A₂ (n + 1) ⟨intChainMap f (n + 1) z.1, _⟩)
    rw [intTripleConnect_spec h₁ z a₁ ha₁]
    refine (intTripleConnect_spec h₂ ⟨intChainMap f (n + 1) z.1, _⟩ ⟨intChainMap (intSubRestrictHom f hfA) n a₁.1, _⟩ ?_).symm
    rw [← intChainMap_comp, show intSubRestrictHom f hfA ≫ A₂.ι = A₁.ι ≫ f from rfl, intChainMap_comp, ha₁, intChainMap_boundary]

/-- When `H_{n+1}(X, B; ℤ)` and `H_n(X, B; ℤ)` vanish, `intTripleConnect` is an isomorphism. -/
theorem intTripleConnect_bijective_of_subsingleton (X : SSet.{0}) (A B : X.Subcomplex) (hBA : B ≤ A) (n : ℕ)
    (h1 : Subsingleton (IntRelHomology X B (n + 1))) (h0 : Subsingleton (IntRelHomology X B n)) :
    Function.Bijective (intTripleConnect X A B hBA n) := by
  have hB_in_A : ∀ k (b : IntChain (B : SSet.{0}) k), intChainMap B.ι k b ∈ intSubcomplexChains X A k := fun k b =>
    ⟨intChainMap (SSet.Subcomplex.homOfLE hBA) k b, (intChainMap_comp (SSet.Subcomplex.homOfLE hBA) A.ι k b).symm⟩
  have hpre_to_B : ∀ k (u : IntChain (B.preimage A.ι : SSet.{0}) k),
      ∃ b : IntChain (B : SSet.{0}) k, intChainMap A.ι k (intChainMap (B.preimage A.ι).ι k u) = intChainMap B.ι k b := fun k u => by
    let g : (B.preimage A.ι : SSet.{0}) ⟶ (B : SSet.{0}) :=
      { app := fun _ => TypeCat.ofHom fun x => ⟨x.1.1, x.2⟩, naturality := fun _ _ _ => rfl }
    exact ⟨intChainMap g k u, by rw [← intChainMap_comp, ← intChainMap_comp]; rfl⟩
  constructor
  · intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub] at hx
    refine Quotient.inductionOn' (x₁ - x₂) (fun z hz => ?_) hx
    obtain ⟨a, ha⟩ := z.2
    have hmk : intRelHomologyMk (A : SSet.{0}) (B.preimage A.ι) n ⟨a, by
        cases n with
        | zero => trivial
        | succ k =>
          have h0' : intBoundary (A : SSet.{0}) k a = 0 :=
            intChainMap_subcomplex_ι_inj X A k (by rw [intChainMap_boundary, ha, intBoundary_intBoundary, map_zero])
          change intBoundary (A : SSet.{0}) k a ∈ intSubcomplexChains (A : SSet.{0}) (B.preimage A.ι) k
          rw [h0']; exact Submodule.zero_mem _⟩ = 0 :=
      (intTripleConnect_spec hBA z _ ha).symm.trans hz
    obtain ⟨wA, hwA, uP, huP, hsum⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp hmk)
    rcases hwA with ⟨a₁, rfl⟩; rcases huP with ⟨u, rfl⟩
    obtain ⟨b, hb⟩ := hpre_to_B n u
    have hcycB : z.1 - intChainMap A.ι (n + 1) a₁ ∈ intRelCycles X B (n + 1) := by
      change intBoundary X n (z.1 - intChainMap A.ι (n + 1) a₁) ∈ intSubcomplexChains X B n
      rw [map_sub, ← ha, ← intChainMap_boundary, ← map_sub]
      have hdiff : a - intBoundary (A : SSet.{0}) n a₁ = intChainMap (B.preimage A.ι).ι n u := by
        have h1' : intBoundary (A : SSet.{0}) n a₁ + intChainMap (B.preimage A.ι).ι n u = a := congrArg Subtype.val hsum
        rw [← h1']; abel
      rw [hdiff, hb]; exact ⟨b, rfl⟩
    have hzeroB : intRelHomologyMk X B (n + 1) ⟨z.1 - intChainMap A.ι (n + 1) a₁, hcycB⟩ = 0 := Subsingleton.elim _ _
    obtain ⟨wX, hwX, bX, hbX, hsumX⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp hzeroB)
    rcases hwX with ⟨w, rfl⟩; rcases hbX with ⟨b', rfl⟩
    obtain ⟨a₂, ha₂⟩ := hB_in_A (n + 1) b'
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    have hzEq : z.1 = intBoundary X (n + 1) w + intChainMap A.ι (n + 1) (a₁ + a₂) := by
      have h1' : intBoundary X (n + 1) w + intChainMap B.ι (n + 1) b' = z.1 - intChainMap A.ι (n + 1) a₁ := congrArg Subtype.val hsumX
      rw [map_add, ha₂]; rw [← eq_sub_iff_add_eq] at h1'; rw [h1']; abel
    convert Submodule.add_mem (intRelBoundaries X A (n + 1)) (Submodule.mem_sup_left ⟨w, rfl⟩)
      (Submodule.mem_sup_right ⟨a₁ + a₂, rfl⟩) using 1
    exact Subtype.ext hzEq
  · intro y; refine Quotient.inductionOn' y fun a => ?_
    have haB : intChainMap A.ι n a.1 ∈ intRelCycles X B n := by
      cases n with
      | zero => trivial
      | succ k =>
        change intBoundary X k (intChainMap A.ι (k + 1) a.1) ∈ intSubcomplexChains X B k
        rcases a.2 with ⟨u, hu⟩; obtain ⟨b, hb⟩ := hpre_to_B k u
        rw [← intChainMap_boundary, ← hu, hb]; exact ⟨b, rfl⟩
    have hzeroB : intRelHomologyMk X B n ⟨intChainMap A.ι n a.1, haB⟩ = 0 := Subsingleton.elim _ _
    obtain ⟨wX, hwX, bX, hbX, hsum⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp hzeroB)
    rcases hwX with ⟨w, rfl⟩; rcases hbX with ⟨b, rfl⟩
    let jB : (B : SSet.{0}) ⟶ (B.preimage A.ι : SSet.{0}) :=
      { app := fun _ => TypeCat.ofHom fun x => ⟨⟨x.1, hBA _ x.2⟩, x.2⟩, naturality := fun _ _ _ => rfl }
    have hjb : intChainMap A.ι n (intChainMap (B.preimage A.ι).ι n (intChainMap jB n b)) = intChainMap B.ι n b := by
      rw [← intChainMap_comp, ← intChainMap_comp]; rfl
    let a' : intRelCycles (A : SSet.{0}) (B.preimage A.ι) n :=
      ⟨a.1 - intChainMap (B.preimage A.ι).ι n (intChainMap jB n b), by
        cases n with
        | zero => trivial
        | succ k =>
          change intBoundary (A : SSet.{0}) k (a.1 - intChainMap (B.preimage A.ι).ι (k + 1) (intChainMap jB (k + 1) b)) ∈
            intSubcomplexChains (A : SSet.{0}) (B.preimage A.ι) k
          rw [map_sub, ← intChainMap_boundary]
          exact Submodule.sub_mem _ a.2 ⟨intBoundary _ k (intChainMap jB (k + 1) b), rfl⟩⟩
    have hwCyc : w ∈ intRelCycles X A (n + 1) := by
      change intBoundary X n w ∈ intSubcomplexChains X A n
      refine ⟨a'.1, ?_⟩
      have h1' : intBoundary X n w + intChainMap B.ι n b = intChainMap A.ι n a.1 := congrArg Subtype.val hsum
      change intChainMap A.ι n (a.1 - intChainMap (B.preimage A.ι).ι n (intChainMap jB n b)) = intBoundary X n w
      rw [map_sub, hjb, ← h1']; abel
    refine ⟨intRelHomologyMk X A (n + 1) ⟨w, hwCyc⟩, ?_⟩
    rw [intTripleConnect_spec hBA ⟨w, hwCyc⟩ a' (by
      have h1' : intBoundary X n w + intChainMap B.ι n b = intChainMap A.ι n a.1 := congrArg Subtype.val hsum
      change intChainMap A.ι n (a.1 - intChainMap (B.preimage A.ι).ι n (intChainMap jB n b)) = intBoundary X n w
      rw [map_sub, hjb, ← h1']; abel)]
    refine (Submodule.Quotient.eq _).mpr <| Submodule.mem_sup_right ⟨-intChainMap jB n b, Subtype.ext ?_⟩
    change intChainMap (B.preimage A.ι).ι n (-intChainMap jB n b) = a.1 - intChainMap (B.preimage A.ι).ι n (intChainMap jB n b) - a.1
    rw [map_neg]; abel

/-- **Complement-Bijection Excision:** if `f : X ⟶ Y` maps `A` into `B` and restricts to a
bijection between simplices outside `A` and simplices outside `B` in every degree, then
`intRelHomologyMap f hf n` is an isomorphism. -/
def intRelHomologyEquivOfComplBij {X Y : SSet.{0}} {A : X.Subcomplex} {B : Y.Subcomplex}
    (f : X ⟶ Y)
    (hf : ∀ m (σ : X.obj m), σ ∈ A.obj m → f.app m σ ∈ B.obj m)
    (hf_compl : ∀ (k : ℕ) (σ : X _⦋k⦌), σ ∉ A.obj (op ⦋k⦌) → f.app (op ⦋k⦌) σ ∉ B.obj (op ⦋k⦌))
    (hf_inj : ∀ (k : ℕ) (σ₁ σ₂ : X _⦋k⦌), σ₁ ∉ A.obj (op ⦋k⦌) → σ₂ ∉ A.obj (op ⦋k⦌) →
      f.app (op ⦋k⦌) σ₁ = f.app (op ⦋k⦌) σ₂ → σ₁ = σ₂)
    (hf_surj : ∀ (k : ℕ) (τ : Y _⦋k⦌), τ ∉ B.obj (op ⦋k⦌) → ∃ σ : X _⦋k⦌, σ ∉ A.obj (op ⦋k⦌) ∧ f.app (op ⦋k⦌) σ = τ)
    (n : ℕ) : IntRelHomology X A n ≃ₗ[ℤ] IntRelHomology Y B n := by
  let gChain (k : ℕ) : IntChain Y k →ₗ[ℤ] IntChain X k :=
    Finsupp.lsum ℤ fun τ => LinearMap.toSpanSingleton ℤ (IntChain X k)
      (if hτ : τ ∈ B.obj (op ⦋k⦌) then 0 else Finsupp.single (hf_surj k τ hτ).choose 1)
  have hg_single_mem : ∀ k (τ : Y _⦋k⦌), τ ∈ B.obj (op ⦋k⦌) → gChain k (Finsupp.single τ 1) = 0 := fun k τ hτ => by
    simp [gChain, dif_pos hτ]
  have hg_single_notMem : ∀ k (σ : X _⦋k⦌), σ ∉ A.obj (op ⦋k⦌) →
      gChain k (Finsupp.single (f.app (op ⦋k⦌) σ) 1) = Finsupp.single σ 1 := fun k σ hσ => by
    have hfσ : f.app (op ⦋k⦌) σ ∉ B.obj (op ⦋k⦌) := hf_compl k σ hσ
    simp only [gChain, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, dif_neg hfσ]
    exact congrArg (fun u => Finsupp.single u (1 : ℤ))
      (hf_inj k _ σ (hf_surj k _ hfσ).choose_spec.1 hσ (hf_surj k _ hfσ).choose_spec.2)
  have hg_zero_B : ∀ k (b : IntChain (B : SSet.{0}) k), gChain k (intChainMap B.ι k b) = 0 := fun k b =>
    Finsupp.induction_linear b (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun τ r => by
      rw [intChainMap_single, show Finsupp.single (B.ι.app (op ⦋k⦌) τ) r = r • Finsupp.single τ.1 (1 : ℤ) by simp,
        map_zsmul, hg_single_mem k τ.1 τ.2, smul_zero]
  have hgf : ∀ k (x : IntChain X k), gChain k (intChainMap f k x) - x ∈ intSubcomplexChains X A k := fun k x =>
    Finsupp.induction_linear x (by simp) (fun a₁ a₂ ha hb => by
      rw [map_add, map_add, show (gChain k (intChainMap f k a₁) + gChain k (intChainMap f k a₂)) - (a₁ + a₂) =
        (gChain k (intChainMap f k a₁) - a₁) + (gChain k (intChainMap f k a₂) - a₂) by abel]
      exact Submodule.add_mem _ ha hb) fun σ r => by
      rw [intChainMap_single]
      by_cases hσ : σ ∈ A.obj (op ⦋k⦌)
      · rw [show Finsupp.single (f.app (op ⦋k⦌) σ) r = r • Finsupp.single (f.app (op ⦋k⦌) σ) (1 : ℤ) by simp,
          map_zsmul, hg_single_mem k _ (hf _ σ hσ), smul_zero, zero_sub]
        let σA : (A : SSet.{0}) _⦋k⦌ := ⟨σ, hσ⟩
        exact Submodule.neg_mem _ ⟨Finsupp.single σA r, by rw [intChainMap_single]; rfl⟩
      · rw [show Finsupp.single (f.app (op ⦋k⦌) σ) r = r • Finsupp.single (f.app (op ⦋k⦌) σ) (1 : ℤ) by simp,
          map_zsmul, hg_single_notMem k σ hσ, Finsupp.smul_single, smul_eq_mul, mul_one, sub_self]
        exact Submodule.zero_mem _
  have hfg : ∀ k (y : IntChain Y k), intChainMap f k (gChain k y) - y ∈ intSubcomplexChains Y B k := fun k y =>
    Finsupp.induction_linear y (by simp) (fun a₁ a₂ ha hb => by
      rw [map_add, map_add, show (intChainMap f k (gChain k a₁) + intChainMap f k (gChain k a₂)) - (a₁ + a₂) =
        (intChainMap f k (gChain k a₁) - a₁) + (intChainMap f k (gChain k a₂) - a₂) by abel]
      exact Submodule.add_mem _ ha hb) fun τ r => by
      rw [show Finsupp.single τ r = r • Finsupp.single τ (1 : ℤ) by simp, map_zsmul, map_zsmul]
      by_cases hτ : τ ∈ B.obj (op ⦋k⦌)
      · rw [hg_single_mem k τ hτ, map_zero, smul_zero, zero_sub]
        let τB : (B : SSet.{0}) _⦋k⦌ := ⟨τ, hτ⟩
        exact Submodule.neg_mem _ ⟨Finsupp.single τB r, by rw [intChainMap_single]; simp; rfl⟩
      · have hτ' : gChain k (Finsupp.single τ 1) = Finsupp.single (hf_surj k τ hτ).choose 1 := by
          simp [gChain, dif_neg hτ]
        rw [hτ', intChainMap_single, (hf_surj k τ hτ).choose_spec.2, sub_self]; exact Submodule.zero_mem _
  have hg_bd : ∀ k (y : IntChain Y (k + 1)),
      gChain k (intBoundary Y k y) - intBoundary X k (gChain (k + 1) y) ∈ intSubcomplexChains X A k := fun k y => by
    rcases hfg (k + 1) y with ⟨b, hb⟩
    have hy : y = intChainMap f (k + 1) (gChain (k + 1) y) - intChainMap B.ι (k + 1) b := by rw [hb]; abel
    have hEq : gChain k (intBoundary Y k y) = gChain k (intChainMap f k (intBoundary X k (gChain (k + 1) y))) := by
      conv_lhs => rw [hy]
      rw [map_sub, map_sub, ← intChainMap_boundary, ← intChainMap_boundary, hg_zero_B, sub_zero]
    rw [hEq]; exact hgf k (intBoundary X k (gChain (k + 1) y))
  have hg_cyc : ∀ z : intRelCycles Y B n, gChain n z.1 ∈ intRelCycles X A n := fun z => by
    cases n with
    | zero => trivial
    | succ k =>
      rcases z.2 with ⟨b, hb⟩; have h1 := hg_bd k z.1; rw [← hb, hg_zero_B, zero_sub] at h1
      have h2 := Submodule.neg_mem _ h1; rwa [neg_neg] at h2
  let gHom : IntRelHomology Y B n →ₗ[ℤ] IntRelHomology X A n :=
    Submodule.liftQ _
      { toFun := fun z => intRelHomologyMk X A n ⟨gChain n z.1, hg_cyc z⟩
        map_add' := fun _ _ => congrArg (intRelHomologyMk X A n) (Subtype.ext (map_add _ _ _))
        map_smul' := fun _ _ => congrArg (intRelHomologyMk X A n) (Subtype.ext (map_smul _ _ _)) }
      (sup_le
        (by rintro _ ⟨w, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_; rcases hg_bd n w with ⟨a, ha⟩
            have heq : gChain n (intBoundary Y n w) = intBoundary X n (gChain (n + 1) w) + intChainMap A.ι n a := by rw [ha]; abel
            convert Submodule.add_mem (intRelBoundaries X A n) (Submodule.mem_sup_left ⟨gChain (n + 1) w, rfl⟩)
              (Submodule.mem_sup_right ⟨a, rfl⟩) using 1; exact Subtype.ext heq)
        (by rintro _ ⟨b, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr <| Submodule.mem_sup_left ⟨0, Subtype.ext ?_⟩
            change intBoundary X n 0 = gChain n (intChainMap B.ι n b); rw [map_zero, hg_zero_B]))
  exact LinearEquiv.ofLinearMap (intRelHomologyMap f hf n) gHom
    (LinearMap.ext fun y => Quotient.inductionOn' y fun z => by
      change intRelHomologyMk Y B n _ = intRelHomologyMk Y B n z; rw [← sub_eq_zero, ← map_sub]
      rcases hfg n z.1 with ⟨b, hb⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨b, Subtype.ext hb⟩))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun z => by
      change intRelHomologyMk X A n _ = intRelHomologyMk X A n z; rw [← sub_eq_zero, ← map_sub]
      rcases hgf n z.1 with ⟨a, ha⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨a, Subtype.ext ha⟩))

/-! ### 3. Normalized Integral Simplicial Chains -/

/-- Normalized integral `n`-chains on `S : SSet.{0}`: free abelian group on `S.nonDegenerate n`. -/
abbrev IntNormChain (S : SSet.{0}) (n : ℕ) : Type := (S.nonDegenerate n) →₀ ℤ

private def intNormChainEquivComplex (S : SSet.{0}) (n : ℕ) :
    IntNormChain S n ≃ₗ[ℤ] (S.normalizedChainComplex ZModObj).X n :=
  let toC : IntNormChain S n →ₗ[ℤ] (S.normalizedChainComplex ZModObj).X n :=
    Finsupp.linearCombination ℤ fun σ => (S.ιNormalizedChainComplex (R := ZModObj) σ.1).hom (1 : ℤ)
  let cf := Cofan.mk (ModuleCat.of ℤ (IntNormChain S n)) fun σ : S.nonDegenerate n =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (IntNormChain S n) (Finsupp.single σ 1))
  let ofCHom := (S.isColimitCofanNormalizedChainComplex ZModObj n).desc cf
  LinearEquiv.ofLinearMap toC ofCHom.hom
    (congrArg ModuleCat.Hom.hom <| (S.isColimitCofanNormalizedChainComplex ZModObj n).hom_ext fun ⟨σ⟩ =>
      ModuleCat.hom_ext <| LinearMap.ext_ring <| by
        have hfac : S.ιNormalizedChainComplex (R := ZModObj) σ.1 ≫ ofCHom =
            ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (IntNormChain S n) (Finsupp.single σ 1)) :=
          (S.isColimitCofanNormalizedChainComplex ZModObj n).fac cf ⟨σ⟩
        change toC ((S.ιNormalizedChainComplex (R := ZModObj) σ.1 ≫ ofCHom).hom 1) = _
        rw [hfac]; simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, toC, Finsupp.linearCombination_single]
        exact @one_smul ℤ _ _ (((S.normalizedChainComplex ZModObj).X n).isModule.toMulAction) _)
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring <| by
      have hfac : S.ιNormalizedChainComplex (R := ZModObj) σ.1 ≫ ofCHom =
          ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (IntNormChain S n) (Finsupp.single σ 1)) :=
        (S.isColimitCofanNormalizedChainComplex ZModObj n).fac cf ⟨σ⟩
      change ofCHom.hom (toC (Finsupp.single σ 1)) = Finsupp.single σ 1
      simp only [toC, Finsupp.linearCombination_single]
      rw [@one_smul ℤ _ _ (((S.normalizedChainComplex ZModObj).X n).isModule.toMulAction) _]
      change (S.ιNormalizedChainComplex (R := ZModObj) σ.1 ≫ ofCHom).hom 1 = Finsupp.single σ 1
      rw [hfac]; simp)

/-- Normalized integral boundary map `IntNormChain S (n + 1) →ₗ[ℤ] IntNormChain S n`. -/
def intNormBoundary (S : SSet.{0}) (n : ℕ) : IntNormChain S (n + 1) →ₗ[ℤ] IntNormChain S n :=
  (intNormChainEquivComplex S n).symm.toLinearMap.comp
    ((((S.normalizedChainComplex ZModObj).d (n + 1) n).hom).comp (intNormChainEquivComplex S (n + 1)).toLinearMap)

lemma intNormBoundary_single (S : SSet.{0}) (n : ℕ) (σ : S.nonDegenerate (n + 1)) (r : ℤ) :
    intNormBoundary S n (Finsupp.single σ r) =
      ∑ i : Fin (n + 2), if h : S.δ i σ.1 ∈ S.nonDegenerate n then
        Finsupp.single ⟨S.δ i σ.1, h⟩ ((-1 : ℤ) ^ i.val * r) else 0 := by
  apply (intNormChainEquivComplex S n).injective
  have h1 : ∀ (k : ℕ) (τ : S.nonDegenerate k) (c : ℤ),
      intNormChainEquivComplex S k (Finsupp.single τ c) = (S.ιNormalizedChainComplex (R := ZModObj) τ.1).hom c := fun k τ c => by
    change Finsupp.linearCombination ℤ (fun u => (S.ιNormalizedChainComplex (R := ZModObj) u.1).hom 1) (Finsupp.single τ c) = _
    rw [Finsupp.linearCombination_single]
    exact ((S.ιNormalizedChainComplex (R := ZModObj) τ.1).hom.map_smul c (1 : ℤ)).symm.trans (by simp)
  simp only [intNormBoundary, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [h1, map_sum]
  have hd : S.ιNormalizedChainComplex (R := ZModObj) σ.1 ≫ (S.normalizedChainComplex ZModObj).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • S.ιNormalizedChainComplex (R := ZModObj) (S.δ i σ.1) := by
    rw [← SSet.ιChainComplex_toNormalizedChainComplex_f, Category.assoc, (S.toNormalizedChainComplex ZModObj).comm (n + 1) n,
      SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => by rw [Preadditive.zsmul_comp, SSet.ιChainComplex_toNormalizedChainComplex_f]
  have hdr := congrArg (fun φ => φ.hom r) hd
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul] at hdr
  rw [hdr]; refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S.δ i σ.1 ∈ S.nonDegenerate n
  · rw [dif_pos h, h1]
    have hmul : (-1 : ℤ) ^ i.val * r = ((-1 : ℤ) ^ i.val) • r := by rw [zsmul_eq_mul, Int.cast_id]
    rw [hmul]; exact (map_zsmul (S.ιNormalizedChainComplex (R := ZModObj) (S.δ i σ.1)).hom ((-1 : ℤ) ^ i.val) r).symm
  · rw [dif_neg h, map_zero, S.ιNormalizedChainComplex_eq_zero _ (by rwa [S.mem_degenerate_iff_notMem_nonDegenerate]),
      ModuleCat.hom_zero, zsmul_zero]; rfl

/-- Normalized integral simplicial chain complex of `S : SSet.{0}` as an `IntChainComplex`. -/
abbrev intNormComplex (S : SSet.{0}) : IntChainComplex.{0} where
  C n := IntNormChain S n
  d n := intNormBoundary S n
  d_d n x := by
    apply (intNormChainEquivComplex S n).injective
    simp only [intNormBoundary, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_zero]
    change (((S.normalizedChainComplex ZModObj).d (n + 2) (n + 1) ≫ (S.normalizedChainComplex ZModObj).d (n + 1) n).hom) _ = 0
    rw [HomologicalComplex.d_comp_d]; rfl

/-- Normalized integral homology is isomorphic to standard `IntHomology`. -/
def intNormHomologyEquiv (S : SSet.{0}) (n : ℕ) :
    (intNormComplex S).Homology n ≃ₗ[ℤ] IntHomology S n := by
  let e := S.homotopyEquivNormalizedChainComplex ZModObj
  let fwdC (k : ℕ) : IntNormChain S k →ₗ[ℤ] IntChain S k :=
    (intChainEquivComplex S k).symm.toLinearMap.comp (((e.inv.f k).hom).comp (intNormChainEquivComplex S k).toLinearMap)
  let bwdC (k : ℕ) : IntChain S k →ₗ[ℤ] IntNormChain S k :=
    (intNormChainEquivComplex S k).symm.toLinearMap.comp (((e.hom.f k).hom).comp (intChainEquivComplex S k).toLinearMap)
  have hfwd_d : ∀ k x, fwdC k (intNormBoundary S k x) = intBoundary S k (fwdC (k + 1) x) := fun k x => by
    apply (intChainEquivComplex S k).injective
    simp only [fwdC, intNormBoundary, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      intChainEquivComplex_boundary]
    exact (congrArg (fun φ => φ.hom (intNormChainEquivComplex S (k + 1) x)) (e.inv.comm (k + 1) k)).symm
  have hbwd_d : ∀ k x, bwdC k (intBoundary S k x) = intNormBoundary S k (bwdC (k + 1) x) := fun k x => by
    apply (intNormChainEquivComplex S k).injective
    simp only [bwdC, intNormBoundary, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      intChainEquivComplex_boundary]
    exact (congrArg (fun φ => φ.hom (intChainEquivComplex S (k + 1) x)) (e.hom.comm (k + 1) k)).symm
  let fwd : (intNormComplex S).Homology n →ₗ[ℤ] IntHomology S n :=
    Submodule.mapQ _ _ ((fwdC n).restrict fun z hz => by
      cases n with | zero => trivial | succ k => change intBoundary S k _ = 0; rw [← hfwd_d, show intNormBoundary S k z = 0 from hz, map_zero])
      (by rintro _ ⟨w, rfl⟩; exact ⟨fwdC (n + 1) w, Subtype.ext (hfwd_d n w).symm⟩)
  let bwd : IntHomology S n →ₗ[ℤ] (intNormComplex S).Homology n :=
    Submodule.mapQ _ _ ((bwdC n).restrict fun z hz => by
      cases n with | zero => trivial | succ k => change intNormBoundary S k _ = 0; rw [← hbwd_d, show intBoundary S k z = 0 from hz, map_zero])
      (by rintro _ ⟨w, rfl⟩; exact ⟨bwdC (n + 1) w, Subtype.ext (hbwd_d n w).symm⟩)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun x => Quotient.inductionOn' x fun z => ?_)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun z => ?_)
  · change intHomologyMk S n _ = intHomologyMk S n z; rw [← sub_eq_zero, ← map_sub]
    have hcomm := congrArg (fun φ => φ.hom (intChainEquivComplex S n z.1)) (e.homotopyHomInvId.comm n)
    simp only [ModuleCat.hom_add, LinearMap.add_apply] at hcomm
    have hdNext : (dNext n e.homotopyHomInvId.hom).hom (intChainEquivComplex S n z.1) = 0 := by
      cases n with
      | zero => rw [dNext_eq_zero _ 0 (by simp)]; rfl
      | succ k =>
        rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)]
        change (e.homotopyHomInvId.hom k (k + 1)).hom (((S.chainComplex ZModObj).d (k + 1) k).hom (intChainEquivComplex S (k + 1) z.1)) = 0
        rw [← intChainEquivComplex_boundary, show intBoundary S k z.1 = 0 from z.2, map_zero, map_zero]
    have hprev : (prevD n e.homotopyHomInvId.hom).hom (intChainEquivComplex S n z.1) =
        ((S.chainComplex ZModObj).d (n + 1) n).hom ((e.homotopyHomInvId.hom n (n + 1)).hom (intChainEquivComplex S n z.1)) := by
      rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]; rfl
    rw [hdNext, zero_add, hprev, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at hcomm
    refine (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(intChainEquivComplex S (n + 1)).symm ((e.homotopyHomInvId.hom n (n + 1)).hom (intChainEquivComplex S n z.1)), Subtype.ext ?_⟩
    apply (intChainEquivComplex S n).injective
    change intChainEquivComplex S n (intBoundary S n _) = intChainEquivComplex S n (fwdC n (bwdC n z.1) - z.1)
    rw [intChainEquivComplex_boundary, LinearEquiv.apply_symm_apply, map_sub,
      show intChainEquivComplex S n (fwdC n (bwdC n z.1)) = ((e.hom ≫ e.inv).f n).hom (intChainEquivComplex S n z.1) by simp [fwdC, bwdC],
      hcomm, add_sub_cancel_right]
  · change (intNormComplex S).homologyMk n _ = (intNormComplex S).homologyMk n z; rw [← sub_eq_zero, ← map_sub]
    have hcomm := congrArg (fun φ => φ.hom (intNormChainEquivComplex S n z.1)) (e.homotopyInvHomId.comm n)
    simp only [ModuleCat.hom_add, LinearMap.add_apply] at hcomm
    have hdNext : (dNext n e.homotopyInvHomId.hom).hom (intNormChainEquivComplex S n z.1) = 0 := by
      cases n with
      | zero => rw [dNext_eq_zero _ 0 (by simp)]; rfl
      | succ k =>
        rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)]
        change (e.homotopyInvHomId.hom k (k + 1)).hom (((S.normalizedChainComplex ZModObj).d (k + 1) k).hom (intNormChainEquivComplex S (k + 1) z.1)) = 0
        rw [show ((S.normalizedChainComplex ZModObj).d (k + 1) k).hom (intNormChainEquivComplex S (k + 1) z.1) = 0 by
          have := congrArg (intNormChainEquivComplex S k) (show intNormBoundary S k z.1 = 0 from z.2); simpa [intNormBoundary] using this, map_zero]
    have hprev : (prevD n e.homotopyInvHomId.hom).hom (intNormChainEquivComplex S n z.1) =
        ((S.normalizedChainComplex ZModObj).d (n + 1) n).hom ((e.homotopyInvHomId.hom n (n + 1)).hom (intNormChainEquivComplex S n z.1)) := by
      rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]; rfl
    rw [hdNext, zero_add, hprev, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at hcomm
    refine (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(intNormChainEquivComplex S (n + 1)).symm ((e.homotopyInvHomId.hom n (n + 1)).hom (intNormChainEquivComplex S n z.1)), Subtype.ext ?_⟩
    apply (intNormChainEquivComplex S n).injective
    change intNormChainEquivComplex S n (intNormBoundary S n _) = intNormChainEquivComplex S n (bwdC n (fwdC n z.1) - z.1)
    simp only [intNormBoundary, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_sub]
    rw [show intNormChainEquivComplex S n (bwdC n (fwdC n z.1)) = ((e.inv ≫ e.hom).f n).hom (intNormChainEquivComplex S n z.1) by simp [fwdC, bwdC],
      hcomm, add_sub_cancel_right]

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
