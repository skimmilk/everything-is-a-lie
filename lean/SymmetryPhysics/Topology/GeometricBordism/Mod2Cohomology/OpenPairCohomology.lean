/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.CohomologyBridges
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PoincareDualityCap
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.RelativeCupSteenrod

/-!
# Open-Pair Cohomology, Relative Cup Product, and Excision

This module establishes the small-chains open-union and open-cover equivalences on relative
mod-2 singular cohomology, defines the relative cup product `openRelCup` for pairs of open
subspaces together with its relative Cartan formula and naturality, and proves mod-2
cohomological excision `topRelCohomology_excision`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open scoped BigOperators

private def subspaceTopIso (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm <|
        ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
          ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
        by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl

private lemma interiorCover_subcomplex_cohomology_bijective {X : Type} [TopologicalSpace X]
    {P Q : Set X} (hPQ : P ∪ Q ⊆ interior P ∪ interior Q) (n : ℕ) :
    Function.Bijective (Mod2CapProduct.cohomologyMap
      (subcomplexRestrictHom (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q)
        (A₂ := subspaceSubcomplex X (P ∪ Q)) fun _ _ h =>
          h.elim (fun h1 => h1.trans Set.subset_union_left)
            (fun h2 => h2.trans Set.subset_union_right)) n) := by
  let Y := ↥(P ∪ Q : Set X)
  let 𝒰 : Bool → Set Y := fun b => if b then Subtype.val ⁻¹' P else Subtype.val ⁻¹' Q
  have h𝒰 : (⋃ b : Bool, interior (𝒰 b)) = Set.univ := by
    ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hPQ hx with h1 | h2
    · exact ⟨true, (isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr
        (Set.preimage_mono interior_subset) h1⟩
    · exact ⟨false, (isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr
        (Set.preimage_mono interior_subset) h2⟩
  let eTop := subspaceTopIso X (P ∪ Q)
  let eSm : ((subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q : (topSSet X).Subcomplex) : SSet.{0}) ≅
      smallSSet (TopCat.of Y) 𝒰 :=
    { hom :=
        { app := fun m => TypeCat.ofHom fun σ =>
            ⟨eTop.hom.app m ⟨σ.1, σ.2.elim (fun h => h.trans Set.subset_union_left)
              (fun h => h.trans Set.subset_union_right)⟩,
              σ.2.elim (fun h1 => ⟨true, by rintro _ ⟨t, rfl⟩; exact h1 ⟨t, rfl⟩⟩)
                (fun h2 => ⟨false, by rintro _ ⟨t, rfl⟩; exact h2 ⟨t, rfl⟩⟩)⟩
          naturality := fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv _).injective; ext t; rfl }
      inv :=
        { app := fun m => TypeCat.ofHom fun τ => ⟨(eTop.inv.app m τ.1).1, by
            rcases τ.2 with ⟨b, hb⟩; cases b
            · exact Or.inr (by rintro _ ⟨t, rfl⟩; exact hb ⟨t, rfl⟩)
            · exact Or.inl (by rintro _ ⟨t, rfl⟩; exact hb ⟨t, rfl⟩)⟩
          naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
      hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
      inv_hom_id := by ext m τ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv m).injective; ext t; rfl }
  let inc := subcomplexRestrictHom (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q)
    (A₂ := subspaceSubcomplex X (P ∪ Q)) (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left)
      (fun h2 => h2.trans Set.subset_union_right))
  have hfac : inc = eSm.hom ≫ smallSSetIncl (TopCat.of Y) 𝒰 ≫ eTop.inv := by
    ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  have hc : (Mod2CapProduct.cohomologyMap inc n : _ → _) =
      Mod2CapProduct.cohomologyMap eSm.hom n ∘ Mod2CapProduct.cohomologyMap (smallSSetIncl (TopCat.of Y) 𝒰) n ∘
        Mod2CapProduct.cohomologyMap eTop.inv n :=
    funext fun x => Quotient.inductionOn' x fun _ => congrArg (cohomologyMk _ n) (Subtype.ext (by rw [hfac]; rfl))
  rw [hc]
  exact (cohomologyMap_bijective_of_iso eSm n).comp
    ((smallSSetIncl_cohomology_bijective 𝒰 h𝒰 n).comp (cohomologyMap_bijective_of_iso eTop.symm n))

/-- Five Lemma criterion for a map of simplicial pairs to induce bijections on relative cohomology. -/
lemma relCohomologyMap_bijective_of_pair {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂)
    {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (hS : ∀ k, Function.Bijective (Mod2CapProduct.cohomologyMap f k))
    (hA : ∀ k, Function.Bijective (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom f hf) k)) (n : ℕ) :
    Function.Bijective (relCohomologyMap f hf n) := by
  cases n with
  | zero =>
    refine ⟨fourLemma_injective (0 : PUnit.{1} →ₗ[ZMod 2] PUnit.{1}) (0 : PUnit.{1} →ₗ[ZMod 2] _) (relToAbs S₂ A₂ 0)
        (0 : PUnit.{1} →ₗ[ZMod 2] PUnit.{1}) (0 : PUnit.{1} →ₗ[ZMod 2] _) (relToAbs S₁ A₁ 0)
        0 0 (relCohomologyMap f hf 0) (Mod2CapProduct.cohomologyMap f 0)
        (fun _ => rfl) (fun _ => map_zero _) (fun x => (relToAbs_natural f hf 0 x).symm)
        (by ext _; simp) (by rw [LinearMap.ker_eq_bot.mpr (relToAbs_zero_injective _ _)]; ext _; simp)
        (by ext _; simp) (fun _ => ⟨PUnit.unit, rfl⟩) (fun _ _ _ => rfl) (hS 0).1,
      fourLemma_surjective (0 : PUnit.{1} →ₗ[ZMod 2] _) (relToAbs S₂ A₂ 0) (Mod2CapProduct.cohomologyMap A₂.ι 0)
        (0 : PUnit.{1} →ₗ[ZMod 2] _) (relToAbs S₁ A₁ 0) (Mod2CapProduct.cohomologyMap A₁.ι 0)
        0 (relCohomologyMap f hf 0) (Mod2CapProduct.cohomologyMap f 0)
        (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom f hf) 0)
        (fun _ => map_zero _) (fun x => (relToAbs_natural f hf 0 x).symm)
        (fun x => Quotient.inductionOn' x fun _ => rfl) (pairLES_exact_at_abs _ _ 0).symm
        (by rw [LinearMap.ker_eq_bot.mpr (relToAbs_zero_injective _ _)]; ext _; simp)
        (pairLES_exact_at_abs _ _ 0).symm (fun _ => ⟨PUnit.unit, rfl⟩) (hS 0).2 (hA 0).1⟩
  | succ k =>
    exact fiveLemma (Mod2CapProduct.cohomologyMap A₂.ι k) (coboundaryConnect S₂ A₂ k)
      (relToAbs S₂ A₂ (k + 1)) (Mod2CapProduct.cohomologyMap A₂.ι (k + 1))
      (Mod2CapProduct.cohomologyMap A₁.ι k) (coboundaryConnect S₁ A₁ k)
      (relToAbs S₁ A₁ (k + 1)) (Mod2CapProduct.cohomologyMap A₁.ι (k + 1))
      (Mod2CapProduct.cohomologyMap f k) (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom f hf) k)
      (relCohomologyMap f hf (k + 1)) (Mod2CapProduct.cohomologyMap f (k + 1))
      (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom f hf) (k + 1))
      (fun x => Quotient.inductionOn' x fun _ => rfl) (coboundaryConnect_natural f hf k)
      (fun x => (relToAbs_natural f hf (k + 1) x).symm) (fun x => Quotient.inductionOn' x fun _ => rfl)
      (pairLES_exact_at_sub _ _ k).symm (pairLES_exact_at_rel _ _ k).symm (pairLES_exact_at_abs _ _ (k + 1)).symm
      (pairLES_exact_at_sub _ _ k).symm (pairLES_exact_at_rel _ _ k).symm (pairLES_exact_at_abs _ _ (k + 1)).symm
      (hS k) (hA k) (hS (k + 1)) (hA (k + 1))

/-- **Open-Union Small-Chains Equivalence:** for open `P, Q ⊆ X`,
`H^n(X, P ∪ Q; 𝔽₂) ≃ₗ H^n(X, S_P ⊔ S_Q; 𝔽₂)`. -/
def openUnionRelEquiv {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (n : ℕ) :
    topRelCohomology X (P ∪ Q) n ≃ₗ[ZMod 2]
      RelCohomology (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) n := by
  have hle : subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q ≤ subspaceSubcomplex X (P ∪ Q) :=
    sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)
  have hcov : P ∪ Q ⊆ interior P ∪ interior Q := by rw [hP.interior_eq, hQ.interior_eq]
  have hbij := relCohomologyMap_bijective_of_pair (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q)
    (A₂ := subspaceSubcomplex X (P ∪ Q)) (fun m _ h => hle m h)
    (fun k => by convert Function.bijective_id; ext z; exact Quotient.inductionOn' z fun _ => rfl)
    (fun k => interiorCover_subcomplex_cohomology_bijective hcov k) n
  exact LinearEquiv.ofBijective (relCohomologyOfLe hle n) (by
    convert hbij using 1; ext z; exact Quotient.inductionOn' z fun _ => rfl)

/-- **Open-Pair Relative Cup Product:** for open `P, Q ⊆ X`,
`H^p(X, P; 𝔽₂) →ₗ H^q(X, Q; 𝔽₂) →ₗ H^{p+q}(X, P ∪ Q; 𝔽₂)`. -/
def openRelCup {X : Type} [TopologicalSpace X] {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q)
    {p q : ℕ} :
    topRelCohomology X P p →ₗ[ZMod 2] topRelCohomology X Q q →ₗ[ZMod 2]
      topRelCohomology X (P ∪ Q) (p + q) where
  toFun x := (openUnionRelEquiv hP hQ (p + q)).symm.toLinearMap.comp
    (cupRelSup (topSSet X) (subspaceSubcomplex X P) (subspaceSubcomplex X Q) x)
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

@[simp] lemma openUnionRelEquiv_openRelCup {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) {p q : ℕ}
    (x : topRelCohomology X P p) (y : topRelCohomology X Q q) :
    openUnionRelEquiv hP hQ (p + q) (openRelCup hP hQ x y) =
      cupRelSup (topSSet X) (subspaceSubcomplex X P) (subspaceSubcomplex X Q) x y :=
  (openUnionRelEquiv hP hQ (p + q)).apply_symm_apply _

/-- **Relative Cartan Formula** for `openRelCup`. -/
theorem relSq_openRelCup_cartan {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (p q k : ℕ)
    (x : topRelCohomology X P p) (y : topRelCohomology X Q q) :
    relSq (topSSet X) (subspaceSubcomplex X (P ∪ Q)) (p + q) k (openRelCup hP hQ x y) =
      ∑ r : Fin (k + 1),
        relCohomologyCast (topSSet X) (subspaceSubcomplex X (P ∪ Q))
          (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (openRelCup hP hQ (relSq (topSSet X) (subspaceSubcomplex X P) p r.val x)
            (relSq (topSSet X) (subspaceSubcomplex X Q) q (k - r.val) y)) := by
  apply (openUnionRelEquiv hP hQ (p + q + k)).injective
  have hle : subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q ≤ subspaceSubcomplex X (P ∪ Q) :=
    sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)
  change relCohomologyOfLe hle (p + q + k) _ = _
  rw [relCohomologyOfLe_relSq, show relCohomologyOfLe hle (p + q) (openRelCup hP hQ x y) =
      cupRelSup (topSSet X) (subspaceSubcomplex X P) (subspaceSubcomplex X Q) x y from
      openUnionRelEquiv_openRelCup hP hQ x y, relSq_cupRelSup_cartan, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcast : ∀ {m n : ℕ} (hm : m = n) (z : topRelCohomology X (P ∪ Q) m),
      openUnionRelEquiv hP hQ n (relCohomologyCast (topSSet X) (subspaceSubcomplex X (P ∪ Q)) hm z) =
        relCohomologyCast (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) hm
          (openUnionRelEquiv hP hQ m z) := by rintro _ _ rfl _; rfl
  rw [hcast, openUnionRelEquiv_openRelCup]

/-- Naturality of `openRelCup` under continuous maps of triples. -/
lemma openRelCup_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P₁ Q₁ : Set X} {P₂ Q₂ : Set Y} (hP₁ : IsOpen P₁) (hQ₁ : IsOpen Q₁)
    (hP₂ : IsOpen P₂) (hQ₂ : IsOpen Q₂) (f : C(X, Y))
    (hfP : Set.MapsTo f P₁ P₂) (hfQ : Set.MapsTo f Q₁ Q₂) {p q : ℕ}
    (x : topRelCohomology Y P₂ p) (y : topRelCohomology Y Q₂ q) :
    topRelCohomologyMap f (hfP.union_union hfQ) (p + q) (openRelCup hP₂ hQ₂ x y) =
      openRelCup hP₁ hQ₁ (topRelCohomologyMap f hfP p x) (topRelCohomologyMap f hfQ q y) := by
  apply (openUnionRelEquiv hP₁ hQ₁ (p + q)).injective; rw [openUnionRelEquiv_openRelCup]
  have hfP' : ∀ m (σ : (topSSet X).obj m), σ ∈ (subspaceSubcomplex X P₁).obj m →
      (topSSetMap f).app m σ ∈ (subspaceSubcomplex Y P₂).obj m := fun _ _ h => by
    rintro _ ⟨t, rfl⟩; exact hfP (h ⟨t, rfl⟩)
  have hfQ' : ∀ m (σ : (topSSet X).obj m), σ ∈ (subspaceSubcomplex X Q₁).obj m →
      (topSSetMap f).app m σ ∈ (subspaceSubcomplex Y Q₂).obj m := fun _ _ h => by
    rintro _ ⟨t, rfl⟩; exact hfQ (h ⟨t, rfl⟩)
  have hcomm : ∀ z : topRelCohomology Y (P₂ ∪ Q₂) (p + q),
      openUnionRelEquiv hP₁ hQ₁ (p + q) (topRelCohomologyMap f (hfP.union_union hfQ) (p + q) z) =
        relCohomologyMap (topSSetMap f)
          (A₁ := subspaceSubcomplex X P₁ ⊔ subspaceSubcomplex X Q₁)
          (A₂ := subspaceSubcomplex Y P₂ ⊔ subspaceSubcomplex Y Q₂)
          (fun m σ h => h.elim (fun h1 => Or.inl (hfP' m σ h1)) (fun h2 => Or.inr (hfQ' m σ h2)))
          (p + q) (openUnionRelEquiv hP₂ hQ₂ (p + q) z) := fun z => Quotient.inductionOn' z fun _ => rfl
  rw [hcomm, openUnionRelEquiv_openRelCup]
  exact relCohomologyMap_cupRelSup (topSSetMap f) hfP' hfQ' x y

/-- **Open-Cover Small-Chains Equivalence** for `(X, A)` under a cover `interior U ∪ interior V = univ`. -/
def openCoverRelEquiv {X : Type} [TopologicalSpace X] {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ) (A : Set X) (n : ℕ) :
    topRelCohomology X A n ≃ₗ[ZMod 2]
      RelCohomology ((subspaceSubcomplex X U ⊔ subspaceSubcomplex X V : (topSSet X).Subcomplex) : SSet.{0})
        { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex X A).obj m }
          map := fun f _ hσ => (subspaceSubcomplex X A).map f hσ } n := by
  let S_UV := (subspaceSubcomplex X U ⊔ subspaceSubcomplex X V : (topSSet X).Subcomplex)
  let A_UV : (S_UV : SSet.{0}).Subcomplex :=
    { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex X A).obj m }
      map := fun f _ hσ => (subspaceSubcomplex X A).map f hσ }
  have hUV' : U ∪ V = Set.univ := Set.eq_univ_of_subset (Set.union_subset_union interior_subset interior_subset) hUV
  have hS_bij : ∀ k, Function.Bijective (Mod2CapProduct.cohomologyMap S_UV.ι k) := fun k => by
    let inc := subcomplexRestrictHom (𝟙 (topSSet X)) (A₁ := S_UV) (A₂ := subspaceSubcomplex X (U ∪ V))
      (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right))
    have h1 := interiorCover_subcomplex_cohomology_bijective (P := U) (Q := V) (by rw [hUV]; exact Set.subset_univ _) k
    let eT : ((subspaceSubcomplex X (U ∪ V) : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet X :=
      { hom := (subspaceSubcomplex X (U ∪ V)).ι
        inv := { app := fun m => TypeCat.ofHom fun σ => ⟨σ, by rw [hUV']; exact Set.subset_univ _⟩, naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext m ⟨_, _⟩; rfl
        inv_hom_id := by ext m _; rfl }
    have hfac : S_UV.ι = inc ≫ eT.hom := by ext m ⟨_, _⟩; rfl
    have hc : (Mod2CapProduct.cohomologyMap S_UV.ι k : _ → _) =
        Mod2CapProduct.cohomologyMap inc k ∘ Mod2CapProduct.cohomologyMap eT.hom k :=
      funext fun x => Quotient.inductionOn' x fun _ => congrArg (cohomologyMk _ k) (Subtype.ext (by rw [hfac]; rfl))
    rw [hc]; exact h1.comp (cohomologyMap_bijective_of_iso eT k)
  have hA_bij : ∀ k, Function.Bijective (Mod2CapProduct.cohomologyMap
      (subcomplexRestrictHom S_UV.ι (A₁ := A_UV) (A₂ := subspaceSubcomplex X A) fun _ _ h => h) k) := fun k => by
    let UA : Set ↥A := Subtype.val ⁻¹' U; let VA : Set ↥A := Subtype.val ⁻¹' V
    have hcovA : UA ∪ VA ⊆ interior UA ∪ interior VA := fun ⟨x, _⟩ _ => by
      rcases (Set.ext_iff.mp hUV x).mpr trivial with h1 | h2
      · exact Or.inl ((isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h1)
      · exact Or.inr ((isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h2)
    have hUVA : UA ∪ VA = Set.univ := by ext ⟨x, _⟩; simpa [UA, VA] using (Set.ext_iff.mp hUV' x).mpr trivial
    let eTopA := (subspaceTopIso X A).symm
    let eU : ((subspaceSubcomplex (↥A) (UA ∪ VA) : (topSSet ↥A).Subcomplex) : SSet.{0}) ≅ topSSet ↥A :=
      { hom := (subspaceSubcomplex (↥A) (UA ∪ VA)).ι
        inv := { app := fun m => TypeCat.ofHom fun τ => ⟨τ, by rw [hUVA]; exact Set.subset_univ _⟩, naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext m ⟨_, _⟩; rfl
        inv_hom_id := by ext m _; rfl }
    let eA := eU.trans eTopA
    let eAs : ((subspaceSubcomplex (↥A) UA ⊔ subspaceSubcomplex (↥A) VA : (topSSet ↥A).Subcomplex) : SSet.{0}) ≅
        (A_UV : SSet.{0}) :=
      { hom :=
          { app := fun m => TypeCat.ofHom fun τ =>
              ⟨⟨(eTopA.hom.app m τ.1).1, τ.2.elim (fun h => Or.inl (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩))
                (fun h => Or.inr (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩))⟩, (eTopA.hom.app m τ.1).2⟩
            naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
        inv :=
          { app := fun m => TypeCat.ofHom fun σ => ⟨eTopA.inv.app m ⟨σ.1.1, σ.2⟩,
              σ.1.2.elim (fun h => Or.inl (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩))
                (fun h => Or.inr (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩))⟩
            naturality := fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
        hom_inv_id := by ext m τ; apply Subtype.ext; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl
        inv_hom_id := by ext m σ; apply Subtype.ext; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl }
    let incA := subcomplexRestrictHom (𝟙 (topSSet ↥A))
      (A₁ := subspaceSubcomplex (↥A) UA ⊔ subspaceSubcomplex (↥A) VA)
      (A₂ := subspaceSubcomplex (↥A) (UA ∪ VA))
      (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right))
    have hfac : subcomplexRestrictHom S_UV.ι (A₁ := A_UV) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h) =
        eAs.inv ≫ incA ≫ eA.hom := by
      ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
    have hc : (Mod2CapProduct.cohomologyMap (subcomplexRestrictHom S_UV.ι (A₁ := A_UV)
          (A₂ := subspaceSubcomplex X A) (fun _ _ h => h)) k : _ → _) =
        Mod2CapProduct.cohomologyMap eAs.inv k ∘ Mod2CapProduct.cohomologyMap incA k ∘ Mod2CapProduct.cohomologyMap eA.hom k :=
      funext fun x => Quotient.inductionOn' x fun _ => congrArg (cohomologyMk _ k) (Subtype.ext (by rw [hfac]; rfl))
    rw [hc]
    exact (cohomologyMap_bijective_of_iso eAs.symm k).comp
      ((interiorCover_subcomplex_cohomology_bijective hcovA k).comp (cohomologyMap_bijective_of_iso eA k))
  exact LinearEquiv.ofBijective (relCohomologyMap S_UV.ι (A₁ := A_UV) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h) n)
    (relCohomologyMap_bijective_of_pair S_UV.ι (fun _ _ h => h) hS_bij hA_bij n)

/-- **Mod-2 Cohomological Excision** on `topRelCohomology`: if `closure Z ⊆ interior A`, then
`(Zᶜ, Zᶜ ∩ A) ↪ (X, A)` induces `H^n(X, A; 𝔽₂) ≃ₗ H^n(Zᶜ, Zᶜ ∩ A; 𝔽₂)`. -/
def topRelCohomology_excision {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (n : ℕ) :
    topRelCohomology X A n ≃ₗ[ZMod 2] topRelCohomology ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A) n := by
  classical
  have hcov : interior A ∪ interior (Zᶜ : Set X) = Set.univ := by
    rw [interior_compl]; ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases h : x ∈ closure Z; exact Or.inl (hZA h); exact Or.inr h
  let S_AZ := (subspaceSubcomplex X A ⊔ subspaceSubcomplex X (Zᶜ : Set X) : (topSSet X).Subcomplex)
  let A_AZ : (S_AZ : SSet.{0}).Subcomplex :=
    { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex X A).obj m }
      map := fun f _ hσ => (subspaceSubcomplex X A).map f hσ }
  let jZc : topSSet ↥(Zᶜ : Set X) ⟶ (S_AZ : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
        Or.inr (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥(Zᶜ : Set X)).toSSetObjEquiv m τ) t).2)⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  have hj_maps : ∀ m (τ : (topSSet ↥(Zᶜ : Set X)).obj m),
      τ ∈ (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)).obj m → jZc.app m τ ∈ A_AZ.obj m :=
    fun _ _ hτ => by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩
  let liftZ : ∀ {k : ℕ} (σ : (S_AZ : SSet.{0}) _⦋k⦌),
      σ.1 ∈ (subspaceSubcomplex X (Zᶜ : Set X)).obj (op ⦋k⦌) → (topSSet ↥(Zᶜ : Set X)) _⦋k⦌ :=
    fun σ h => ((TopCat.of ↥(Zᶜ : Set X)).toSSetObjEquiv (op ⦋_⦌)).symm <|
      ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv (op ⦋_⦌) σ.1) t, h ⟨t, rfl⟩⟩,
        ((TopCat.of X).toSSetObjEquiv (op ⦋_⦌) σ.1).continuous.subtype_mk _⟩
  let eC (k : ℕ) : relCochains (S_AZ : SSet.{0}) A_AZ k ≃ₗ[ZMod 2]
      relCochains (topSSet ↥(Zᶜ : Set X)) (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)) k :=
    { toFun := fun α => ⟨cochainMap jZc k α.1, (relCochains_mem_iff _ _ _).mpr fun τ hτ =>
        (relCochains_mem_iff _ _ α.1).mp α.2 _ (hj_maps _ τ hτ)⟩
      invFun := fun β => ⟨fun σ => if h : σ.1 ∈ (subspaceSubcomplex X (Zᶜ : Set X)).obj (op ⦋k⦌) then
          β.1 (liftZ σ h) else 0, (relCochains_mem_iff _ _ _).mpr fun σ hσ => by
          change (if h : σ.1 ∈ (subspaceSubcomplex X (Zᶜ : Set X)).obj (op ⦋k⦌) then
            β.1 (liftZ σ h) else 0) = 0
          split_ifs with h
          · exact (relCochains_mem_iff _ _ β.1).mp β.2 _ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)
          · rfl⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun α => Subtype.ext (funext fun σ => by
        change (if h : σ.1 ∈ (subspaceSubcomplex X (Zᶜ : Set X)).obj (op ⦋k⦌) then
          α.1 (jZc.app (op ⦋k⦌) (liftZ σ h)) else 0) = α.1 σ
        split_ifs with h
        · congr 1
        · exact ((relCochains_mem_iff _ _ α.1).mp α.2 σ (σ.2.resolve_right h)).symm)
      right_inv := fun β => Subtype.ext (funext fun τ => by
        have h : (jZc.app (op ⦋k⦌) τ).1 ∈ (subspaceSubcomplex X (Zᶜ : Set X)).obj (op ⦋k⦌) :=
          by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥(Zᶜ : Set X)).toSSetObjEquiv _ τ) t).2
        change (if h' : (jZc.app (op ⦋k⦌) τ).1 ∈ (subspaceSubcomplex X (Zᶜ : Set X)).obj (op ⦋k⦌) then
          β.1 (liftZ (jZc.app (op ⦋k⦌) τ) h') else 0) = β.1 τ
        rw [dif_pos h]; congr 1) }
  have heC_d : ∀ k (α : relCochains (S_AZ : SSet.{0}) A_AZ k),
      (eC (k + 1) ⟨Mod2CapProduct.coboundary _ k α.1, coboundary_mem_relCochains _ _ α.2⟩).1 =
        Mod2CapProduct.coboundary _ k (eC k α).1 := fun k α => (cochainMap_coboundary jZc k α.1).symm
  let eZ : relCocycles (S_AZ : SSet.{0}) A_AZ n ≃ₗ[ZMod 2]
      relCocycles (topSSet ↥(Zᶜ : Set X)) (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)) n :=
    { toFun := fun α => ⟨(eC n ⟨α.1, α.2.1⟩).1, (eC n ⟨α.1, α.2.1⟩).2, by
        change Mod2CapProduct.coboundary _ n _ = 0; rw [← heC_d n ⟨α.1, α.2.1⟩]
        exact congrArg Subtype.val (show eC (n + 1) ⟨Mod2CapProduct.coboundary _ n α.1, _⟩ = 0 by
          have h0 : (⟨Mod2CapProduct.coboundary _ n α.1, coboundary_mem_relCochains _ _ α.2.1⟩ :
              relCochains (S_AZ : SSet.{0}) A_AZ (n + 1)) = 0 := Subtype.ext α.2.2
          rw [h0, map_zero])⟩
      invFun := fun β => ⟨((eC n).symm ⟨β.1, β.2.1⟩).1, ((eC n).symm ⟨β.1, β.2.1⟩).2, by
        change Mod2CapProduct.coboundary _ n _ = 0
        have h0 := heC_d n ((eC n).symm ⟨β.1, β.2.1⟩)
        rw [LinearEquiv.apply_symm_apply] at h0
        have h1 : (eC (n + 1) ⟨Mod2CapProduct.coboundary _ n ((eC n).symm ⟨β.1, β.2.1⟩).1,
            coboundary_mem_relCochains _ _ ((eC n).symm ⟨β.1, β.2.1⟩).2⟩) = 0 :=
          Subtype.ext (h0.trans (show Mod2CapProduct.coboundary _ n β.1 = 0 from β.2.2))
        exact congrArg Subtype.val ((eC (n + 1)).injective (h1.trans (map_zero _).symm))⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun α => Subtype.ext (by change ((eC n).symm (eC n ⟨α.1, α.2.1⟩)).1 = α.1; rw [(eC n).symm_apply_apply])
      right_inv := fun β => Subtype.ext (by change (eC n ((eC n).symm ⟨β.1, β.2.1⟩)).1 = β.1; rw [(eC n).apply_symm_apply]) }
  have hB : Submodule.map eZ.toLinearMap (relCoboundaries (S_AZ : SSet.{0}) A_AZ n) =
      relCoboundaries (topSSet ↥(Zᶜ : Set X)) (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)) n := by
    cases n with
    | zero => simp [relCoboundaries]
    | succ k =>
      ext ⟨β, _⟩; simp only [Submodule.mem_map, relCoboundaries, LinearMap.mem_range, Subtype.ext_iff]
      refine ⟨fun ⟨w, ⟨γ, hγ⟩, h⟩ => ⟨eC k γ, (heC_d k γ).symm.trans (by
          have hγ' : Mod2CapProduct.coboundary _ k γ.1 = w.1 := hγ
          change cochainMap jZc (k + 1) (Mod2CapProduct.coboundary _ k γ.1) = β
          rw [hγ']; exact h)⟩,
        fun ⟨γ, hγ⟩ => ⟨⟨Mod2CapProduct.coboundary _ k ((eC k).symm γ).1,
          coboundary_mem_relCochains _ _ ((eC k).symm γ).2, Mod2CapProduct.coboundary_coboundary _ k _⟩,
          ⟨(eC k).symm γ, rfl⟩, (heC_d k ((eC k).symm γ)).trans (by rw [LinearEquiv.apply_symm_apply]; exact hγ)⟩⟩
  let eJ := Submodule.Quotient.equiv _ _ eZ hB
  exact LinearEquiv.ofBijective (topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) n) (by
    have hcomp : (topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) n : _ → _) =
        eJ ∘ openCoverRelEquiv hcov A n := funext fun x => Quotient.inductionOn' x fun _ => by
      dsimp only [Function.comp_apply, openCoverRelEquiv, eJ, LinearEquiv.ofBijective_apply]
      exact congrArg (relCohomologyMk _ _ n) (Subtype.ext rfl)
    rw [hcomp]; exact eJ.bijective.comp (openCoverRelEquiv hcov A n).bijective)

@[simp] lemma topRelCohomology_excision_apply {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (n : ℕ) (x : topRelCohomology X A n) :
    topRelCohomology_excision hZA n x =
      topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) n x := rfl

lemma relCohomologySubCast_mk {S : SSet.{0}} {B₁ B₂ : S.Subcomplex} (h : B₁ = B₂) (n : ℕ)
    (z : relCocycles S B₁ n) :
    relCohomologySubCast h n (relCohomologyMk S B₁ n z) =
      relCohomologyMk S B₂ n ⟨z.1, by cases h; exact z.2.1, z.2.2⟩ := by
  cases h; rfl

lemma cupRelSup_assoc' (S : SSet.{0}) (A B C : S.Subcomplex) {p q r : ℕ}
    (x : RelCohomology S A p) (y : RelCohomology S B q) (z : RelCohomology S C r) :
    cupRelSup S (A ⊔ B) C (cupRelSup S A B x y) z =
      relCohomologySubCast (sup_assoc A B C).symm ((p + q) + r)
        (relCohomologyCast S (A ⊔ (B ⊔ C)) (Nat.add_assoc p q r).symm
          (cupRelSup S A (B ⊔ C) x (cupRelSup S B C y z))) := by
  have hsc : ∀ {B₁ B₂ : S.Subcomplex} (h : B₁ = B₂) (k : ℕ) (w : RelCohomology S B₁ k),
      relCohomologySubCast h.symm k (relCohomologySubCast h k w) = w := by rintro _ _ rfl _ _; rfl
  have := congrArg (relCohomologySubCast (sup_assoc A B C).symm ((p + q) + r)) (cupRelSup_assoc S A B C x y z)
  simpa only [hsc] using this

private lemma openRelCup_assoc_aux {X : Type} [TopologicalSpace X] {P Q R : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (hR : IsOpen R) (n : ℕ) :
    Function.Bijective (relCohomologyOfLe (S := topSSet X)
      (A := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q ⊔ subspaceSubcomplex X R)
      (B := subspaceSubcomplex X ((P ∪ Q) ∪ R))
      (sup_le (sup_le (fun _ _ h => h.trans (Set.subset_union_left.trans Set.subset_union_left))
        (fun _ _ h => h.trans (Set.subset_union_right.trans Set.subset_union_left)))
        (fun _ _ h => h.trans Set.subset_union_right)) n) := by
  let S₃ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q ⊔ subspaceSubcomplex X R
  let hle : S₃ ≤ subspaceSubcomplex X ((P ∪ Q) ∪ R) :=
    sup_le (sup_le (fun _ _ h => h.trans (Set.subset_union_left.trans Set.subset_union_left))
      (fun _ _ h => h.trans (Set.subset_union_right.trans Set.subset_union_left)))
      (fun _ _ h => h.trans Set.subset_union_right)
  have hbij := relCohomologyMap_bijective_of_pair (𝟙 (topSSet X)) (A₁ := S₃)
    (A₂ := subspaceSubcomplex X ((P ∪ Q) ∪ R)) (fun m _ h => hle m h)
    (fun k => by convert Function.bijective_id; ext z; exact Quotient.inductionOn' z fun _ => rfl)
    (fun k => by
      let Y := ↥((P ∪ Q) ∪ R : Set X)
      let 𝒰 : Fin 3 → Set Y := ![Subtype.val ⁻¹' P, Subtype.val ⁻¹' Q, Subtype.val ⁻¹' R]
      have h𝒰 : (⋃ i : Fin 3, interior (𝒰 i)) = Set.univ := by
        ext ⟨w, hw⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases hw with (h1 | h2) | h3
        · exact ⟨0, (hP.preimage continuous_subtype_val).interior_eq.symm ▸ h1⟩
        · exact ⟨1, (hQ.preimage continuous_subtype_val).interior_eq.symm ▸ h2⟩
        · exact ⟨2, (hR.preimage continuous_subtype_val).interior_eq.symm ▸ h3⟩
      let eTop := subspaceTopIso X ((P ∪ Q) ∪ R)
      let eSm : (S₃ : SSet.{0}) ≅ smallSSet (TopCat.of Y) 𝒰 :=
        { hom :=
            { app := fun m => TypeCat.ofHom fun σ => ⟨eTop.hom.app m ⟨σ.1, hle m σ.2⟩,
                σ.2.elim (fun h12 => h12.elim (fun h1 => ⟨0, by rintro _ ⟨t, rfl⟩; exact h1 ⟨t, rfl⟩⟩)
                  (fun h2 => ⟨1, by rintro _ ⟨t, rfl⟩; exact h2 ⟨t, rfl⟩⟩))
                  (fun h3 => ⟨2, by rintro _ ⟨t, rfl⟩; exact h3 ⟨t, rfl⟩⟩)⟩
              naturality := fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv _).injective; ext t; rfl }
          inv :=
            { app := fun m => TypeCat.ofHom fun τ => ⟨(eTop.inv.app m τ.1).1, by
                rcases τ.2 with ⟨i, hi⟩; fin_cases i
                · exact Or.inl (Or.inl (by rintro _ ⟨t, rfl⟩; exact hi ⟨t, rfl⟩))
                · exact Or.inl (Or.inr (by rintro _ ⟨t, rfl⟩; exact hi ⟨t, rfl⟩))
                · exact Or.inr (by rintro _ ⟨t, rfl⟩; exact hi ⟨t, rfl⟩)⟩
              naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
          hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
          inv_hom_id := by ext m τ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv m).injective; ext t; rfl }
      let inc := subcomplexRestrictHom (𝟙 (topSSet X)) (A₁ := S₃)
        (A₂ := subspaceSubcomplex X ((P ∪ Q) ∪ R)) (fun m _ h => hle m h)
      have hfac : inc = eSm.hom ≫ smallSSetIncl (TopCat.of Y) 𝒰 ≫ eTop.inv := by
        ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
      have hc : (Mod2CapProduct.cohomologyMap inc k : _ → _) =
          Mod2CapProduct.cohomologyMap eSm.hom k ∘ Mod2CapProduct.cohomologyMap (smallSSetIncl (TopCat.of Y) 𝒰) k ∘
            Mod2CapProduct.cohomologyMap eTop.inv k :=
        funext fun x => Quotient.inductionOn' x fun _ => congrArg (cohomologyMk _ k) (Subtype.ext (by rw [hfac]; rfl))
      rw [hc]
      exact (cohomologyMap_bijective_of_iso eSm k).comp
        ((smallSSetIncl_cohomology_bijective 𝒰 h𝒰 k).comp (cohomologyMap_bijective_of_iso eTop.symm k))) n
  convert hbij using 1; ext z; exact Quotient.inductionOn' z fun _ => rfl

/-- Associativity of `openRelCup`. -/
lemma openRelCup_assoc {X : Type} [TopologicalSpace X] {P Q R : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (hR : IsOpen R) {p q r : ℕ}
    (x : topRelCohomology X P p) (y : topRelCohomology X Q q) (z : topRelCohomology X R r) :
    openRelCup (hP.union hQ) hR (openRelCup hP hQ x y) z =
      relCohomologySubCast (by rw [Set.union_assoc]) ((p + q) + r)
        (relCohomologyCast (topSSet X) _ (Nat.add_assoc p q r).symm
          (openRelCup hP (hQ.union hR) x (openRelCup hQ hR y z))) := by
  let S := topSSet X
  let SP := subspaceSubcomplex X P; let SQ := subspaceSubcomplex X Q; let SR := subspaceSubcomplex X R
  have hle1 : SP ⊔ SQ ⊔ SR ≤ subspaceSubcomplex X ((P ∪ Q) ∪ R) :=
    sup_le (sup_le (fun _ _ h => h.trans (Set.subset_union_left.trans Set.subset_union_left))
      (fun _ _ h => h.trans (Set.subset_union_right.trans Set.subset_union_left)))
      (fun _ _ h => h.trans Set.subset_union_right)
  apply (openRelCup_assoc_aux hP hQ hR ((p + q) + r)).1
  have hL : relCohomologyOfLe hle1 ((p + q) + r) (openRelCup (hP.union hQ) hR (openRelCup hP hQ x y) z) =
      cupRelSup S (SP ⊔ SQ) SR (cupRelSup S SP SQ x y) z := by
    have hPQ_le : SP ⊔ SQ ≤ subspaceSubcomplex X (P ∪ Q) :=
      sup_le (fun _ _ h => Set.Subset.trans h Set.subset_union_left)
        (fun _ _ h => Set.Subset.trans h Set.subset_union_right)
    have hstep1 : relCohomologyOfLe hle1 ((p + q) + r) (openRelCup (hP.union hQ) hR (openRelCup hP hQ x y) z) =
        relCohomologyOfLe (sup_le_sup_right hPQ_le SR) ((p + q) + r)
          (cupRelSup S (subspaceSubcomplex X (P ∪ Q)) SR (openRelCup hP hQ x y) z) := by
      have hc := openUnionRelEquiv_openRelCup (hP.union hQ) hR (openRelCup hP hQ x y) z
      rw [← hc]; exact Quotient.inductionOn' (openRelCup (hP.union hQ) hR (openRelCup hP hQ x y) z) fun _ => rfl
    rw [hstep1, ← openUnionRelEquiv_openRelCup hP hQ x y]
    refine Quotient.inductionOn' (openRelCup hP hQ x y) fun _ => Quotient.inductionOn' z fun _ => rfl
  have hR' : relCohomologyOfLe hle1 ((p + q) + r)
      (relCohomologySubCast (by rw [Set.union_assoc]) ((p + q) + r)
        (relCohomologyCast S _ (Nat.add_assoc p q r).symm
          (openRelCup hP (hQ.union hR) x (openRelCup hQ hR y z)))) =
      relCohomologySubCast (sup_assoc SP SQ SR).symm ((p + q) + r)
        (relCohomologyCast S (SP ⊔ (SQ ⊔ SR)) (Nat.add_assoc p q r).symm
          (cupRelSup S SP (SQ ⊔ SR) x (cupRelSup S SQ SR y z))) := by
    have haux : ∀ {A₁ A₂ : S.Subcomplex} (hA : A₁ = A₂) {m n : ℕ} (hm : m = n)
        (h1 : SP ⊔ SQ ⊔ SR ≤ A₂) (h2 : SP ⊔ (SQ ⊔ SR) ≤ A₁) (u : RelCohomology S A₁ m),
        relCohomologyOfLe h1 n (relCohomologySubCast hA n (relCohomologyCast S A₁ hm u)) =
          relCohomologySubCast (sup_assoc SP SQ SR).symm n
            (relCohomologyCast S (SP ⊔ (SQ ⊔ SR)) hm (relCohomologyOfLe h2 m u)) := by
      rintro _ _ rfl _ _ rfl h1 h2 u; refine Quotient.inductionOn' u fun α => ?_
      change relCohomologyMk S (SP ⊔ SQ ⊔ SR) _ _ =
        relCohomologySubCast (sup_assoc SP SQ SR).symm _ (relCohomologyMk S (SP ⊔ (SQ ⊔ SR)) _ _)
      rw [relCohomologySubCast_mk]; rfl
    have hQR_le : SQ ⊔ SR ≤ subspaceSubcomplex X (Q ∪ R) :=
      sup_le (fun _ _ h => Set.Subset.trans h Set.subset_union_left)
        (fun _ _ h => Set.Subset.trans h Set.subset_union_right)
    have hPQR_le : SP ⊔ (SQ ⊔ SR) ≤ subspaceSubcomplex X (P ∪ (Q ∪ R)) :=
      sup_le (fun _ _ h => Set.Subset.trans h Set.subset_union_left)
        (sup_le (fun _ _ h => Set.Subset.trans h (Set.subset_union_left.trans Set.subset_union_right))
          (fun _ _ h => Set.Subset.trans h (Set.subset_union_right.trans Set.subset_union_right)))
    rw [haux (by rw [Set.union_assoc]) (Nat.add_assoc p q r).symm hle1 hPQR_le]
    congr 2
    have hstep2 : ∀ w : topRelCohomology X (P ∪ (Q ∪ R)) (p + (q + r)),
        relCohomologyOfLe hPQR_le (p + (q + r)) w =
        relCohomologyOfLe (sup_le_sup_left hQR_le SP) (p + (q + r))
          (openUnionRelEquiv hP (hQ.union hR) (p + (q + r)) w) := fun w => Quotient.inductionOn' w fun _ => rfl
    rw [hstep2, openUnionRelEquiv_openRelCup, ← openUnionRelEquiv_openRelCup hQ hR y z]
    refine Quotient.inductionOn' x fun _ => Quotient.inductionOn' (openRelCup hQ hR y z) fun _ => rfl
  rw [hL, hR']; exact cupRelSup_assoc' S SP SQ SR x y z

/-- Non-vacuous sanity check: excision on `(PUnit, ∅)` excising `∅` preserves the nonzero class in `H^0`. -/
lemma punit_excision_sanity :
    ∃ x : topRelCohomology PUnit ∅ 0,
      topRelCohomology_excision (X := PUnit) (A := ∅) (Z := ∅) (by simp) 0 x ≠ 0 := by
  have hrel : (cochainOne (topSSet PUnit)) ∈ relCochains (topSSet PUnit) (subspaceSubcomplex PUnit ∅) 0 := by
    funext ⟨σ, hσ⟩
    exact False.elim (hσ ⟨⟨Pi.single (0 : Fin 1) (1 : ℝ), fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩, rfl⟩)
  let x : topRelCohomology PUnit ∅ 0 :=
    relCohomologyMk (topSSet PUnit) (subspaceSubcomplex PUnit ∅) 0 ⟨cochainOne (topSSet PUnit), hrel, coboundary_cochainOne _⟩
  refine ⟨x, fun h0 => ?_⟩
  have h1 : x = 0 := (topRelCohomology_excision (X := PUnit) (A := ∅) (Z := ∅) (by simp) 0).injective (by simpa using h0)
  have h2 : cochainOne (topSSet PUnit) = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h1)
  have h3 := congrFun h2 (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩)
  exact one_ne_zero h3

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
