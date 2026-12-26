/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Homotopy.Contractible
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OpenPairCohomology
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCircleClassification

/-!
# Cochain-Level Absolute Mod-2 Cohomology Mayer–Vietoris Sequence

For any topological space `X` covered by two open sets `U, V : Set X` (`U ∪ V = Set.univ`), this
module constructs the absolute mod-2 cohomology Mayer–Vietoris maps on `topCohomology`:
- `absCohMVIncl : topCohomology X k →ₗ topCohomology ↥U k × topCohomology ↥V k`
- `absCohMVDiff : topCohomology ↥U k × topCohomology ↥V k →ₗ topCohomology ↥(U ∩ V) k`
- `absCohMVDelta : topCohomology ↥(U ∩ V) k →ₗ topCohomology X (k + 1)`
proves exactness at `H^k(U ∩ V)` and `H^{k+1}(X)` (`exact_absCohMV_at_inter`,
`exact_absCohMV_at_total`), proves naturality of `absCohMVDelta` under preimage pullbacks
(`absCohMVDelta_natural`), and deduces `topCohomology_one_eq_zero_of_contractible` and
`cohomology_one_prod_circle_eq_pullback`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Function Filter Topology TopologicalSpace
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

private lemma mod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
private lemma mod2_eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {a b : M} (h : a + b = 0) : a = b := by
  have h1 := congrArg (· + b) h; rwa [add_assoc, mod2_add_self, add_zero, zero_add] at h1
private lemma zmod2_add_cancel_left (x y : ZMod 2) : x + y + x = y := by revert x y; decide

/-! ### 1. Subspace Helpers and Small-Chains Open Cover Equivalence -/

section AbsMV
variable {X : Type} [TopologicalSpace X]

/-- Continuous subspace inclusion `↥A → X`. -/
def topSubIncl (A : Set X) : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
/-- Continuous inclusion `↥A → ↥B` for `A ⊆ B`. -/
def topSubsetIncl {A B : Set X} (h : A ⊆ B) : C(↥A, ↥B) := ⟨fun x ↦ ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

lemma topCohomologyMap_comp_eq {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (z : topCohomology Z k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k (Mod2CapProduct.cohomologyMap (topSSetMap g) k z) =
      Mod2CapProduct.cohomologyMap (topSSetMap h) k z :=
  Quotient.inductionOn' z fun α ↦ congrArg (cohomologyMk _ k) <| Subtype.ext <| funext fun _ ↦
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ ↦ hfg _))

lemma topCohomologyMap_id_eq {f : C(X, X)} (hf : ∀ x, f x = x) (k : ℕ) (z : topCohomology X k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k z = z :=
  Quotient.inductionOn' z fun α ↦ congrArg (cohomologyMk _ k) <| Subtype.ext <| funext fun _ ↦
    congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ ↦ hf _))

/-- Iso between `subspaceSubcomplex X A` and `topSSet ↥A`. -/
def topSubSSetIso (A : Set X) : ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom := { app := fun m ↦ TypeCat.ofHom fun σ ↦ ((TopCat.of ↥A).toSSetObjEquiv m).symm
              ⟨fun t ↦ ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩, ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
           naturality := fun _ _ _ ↦ by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  inv := { app := fun m ↦ TypeCat.ofHom fun τ ↦ ⟨(topSSetMap (topSubIncl A)).app m τ, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
           naturality := fun _ _ _ ↦ by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl

/-- Linear equivalence `H^k(↥A; 𝔽₂) ≃ₗ H^k(subspaceSubcomplex X A; 𝔽₂)`. -/
def topSubCohEquiv (A : Set X) (k : ℕ) :
    topCohomology ↥A k ≃ₗ[ZMod 2] Cohomology ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) k :=
  LinearEquiv.ofBijective (Mod2CapProduct.cohomologyMap (topSubSSetIso A).hom k) (cohomologyMap_bijective_of_iso (topSubSSetIso A) k)

/-- Open-cover small-chains equivalence `H^k(X; 𝔽₂) ≃ₗ H^k(S_U ⊔ S_V; 𝔽₂)`. -/
def openCoverCohEquiv {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    topCohomology X k ≃ₗ[ZMod 2]
      Cohomology ((subspaceSubcomplex X U ⊔ subspaceSubcomplex X V : (topSSet X).Subcomplex) : SSet.{0}) k := by
  let S_UV := (subspaceSubcomplex X U ⊔ subspaceSubcomplex X V : (topSSet X).Subcomplex)
  let 𝒰 : Bool → Set X := fun b ↦ if b then U else V
  have h𝒰 : (⋃ b : Bool, interior (𝒰 b)) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    rcases (Set.ext_iff.mp hUV x).mpr (mem_univ x) with hx | hx
    · exact ⟨true, by simpa [𝒰, hU.interior_eq] using hx⟩
    · exact ⟨false, by simpa [𝒰, hV.interior_eq] using hx⟩
  let eSm : (S_UV : SSet.{0}) ≅ smallSSet (TopCat.of X) 𝒰 :=
    { hom := { app := fun _ ↦ TypeCat.ofHom fun σ ↦ ⟨σ.1, σ.2.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)⟩, naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun _ ↦ TypeCat.ofHom fun τ ↦ ⟨τ.1, by rcases τ.2 with ⟨b, hb⟩; cases b; exact Or.inr hb; exact Or.inl hb⟩, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  have hc : (Mod2CapProduct.cohomologyMap S_UV.ι k : _ → _) =
      Mod2CapProduct.cohomologyMap eSm.hom k ∘ Mod2CapProduct.cohomologyMap (smallSSetIncl (TopCat.of X) 𝒰) k :=
    funext fun x ↦ Quotient.inductionOn' x fun _ ↦ congrArg (cohomologyMk _ k) (Subtype.ext rfl)
  exact LinearEquiv.ofBijective (Mod2CapProduct.cohomologyMap S_UV.ι k)
    (by rw [hc]; exact (cohomologyMap_bijective_of_iso eSm k).comp (smallSSetIncl_cohomology_bijective 𝒰 h𝒰 k))

/-- Restriction `H^k(X; 𝔽₂) →ₗ H^k(↥U; 𝔽₂) × H^k(↥V; 𝔽₂)`. -/
def absCohMVIncl (U V : Set X) (k : ℕ) : topCohomology X k →ₗ[ZMod 2] topCohomology ↥U k × topCohomology ↥V k :=
  LinearMap.prod (Mod2CapProduct.cohomologyMap (topSSetMap (topSubIncl U)) k) (Mod2CapProduct.cohomologyMap (topSSetMap (topSubIncl V)) k)

/-- Difference (sum mod 2) `H^k(↥U; 𝔽₂) × H^k(↥V; 𝔽₂) →ₗ H^k(↥(U ∩ V); 𝔽₂)`. -/
def absCohMVDiff (U V : Set X) (k : ℕ) : topCohomology ↥U k × topCohomology ↥V k →ₗ[ZMod 2] topCohomology ↥(U ∩ V : Set X) k :=
  LinearMap.coprod (Mod2CapProduct.cohomologyMap (topSSetMap (topSubsetIncl Set.inter_subset_left)) k)
    (Mod2CapProduct.cohomologyMap (topSSetMap (topSubsetIncl Set.inter_subset_right)) k)

/-! ### 2. Cochain-Level Gluing and Connecting Homomorphism -/

private abbrev subU (X : Type) [TopologicalSpace X] (U : Set X) : SSet.{0} :=
  (subspaceSubcomplex X U : (topSSet X).Subcomplex)
private abbrev subUV (X : Type) [TopologicalSpace X] (U V : Set X) : SSet.{0} :=
  (subspaceSubcomplex X U ⊔ subspaceSubcomplex X V : (topSSet X).Subcomplex)
private def inclUtoUV (U V : Set X) : subU X U ⟶ subUV X U V where
  app _ := TypeCat.ofHom fun σ ↦ ⟨σ.1, Or.inl σ.2⟩; naturality _ _ _ := rfl
private def inclVtoUV (U V : Set X) : subU X V ⟶ subUV X U V where
  app _ := TypeCat.ofHom fun σ ↦ ⟨σ.1, Or.inr σ.2⟩; naturality _ _ _ := rfl
private def inclInterToU (U V : Set X) : subU X (U ∩ V) ⟶ subU X U where
  app _ := TypeCat.ofHom fun σ ↦ ⟨σ.1, σ.2.trans Set.inter_subset_left⟩; naturality _ _ _ := rfl
private def inclInterToV (U V : Set X) : subU X (U ∩ V) ⟶ subU X V where
  app _ := TypeCat.ofHom fun σ ↦ ⟨σ.1, σ.2.trans Set.inter_subset_right⟩; naturality _ _ _ := rfl

private def extToU (U V : Set X) (k : ℕ) (α : Mod2Cochain (subU X (U ∩ V)) k) : Mod2Cochain (subU X U) k :=
  open Classical in fun σ ↦ if h : σ.1 ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) then α ⟨σ.1, Set.subset_inter σ.2 h⟩ else 0
private lemma extToU_on_inter (U V : Set X) (k : ℕ) (α : Mod2Cochain (subU X (U ∩ V)) k)
    (s : (topSSet X).obj (op ⦋k⦌)) (hs : s ∈ (subspaceSubcomplex X (U ∩ V)).obj (op ⦋k⦌)) :
    extToU U V k α ⟨s, hs.trans Set.inter_subset_left⟩ = α ⟨s, hs⟩ := by
  have hV : s ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) := hs.trans Set.inter_subset_right
  change (open Classical in if h : s ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) then α ⟨s, Set.subset_inter (hs.trans Set.inter_subset_left) h⟩ else 0) = α ⟨s, hs⟩
  rw [dif_pos hV]
private lemma coboundary_extToU_on_inter (U V : Set X) (k : ℕ) (α : Mod2Cochain (subU X (U ∩ V)) k)
    (s : (topSSet X).obj (op ⦋k + 1⦌)) (hs : s ∈ (subspaceSubcomplex X (U ∩ V)).obj (op ⦋k + 1⦌)) :
    coboundary (subU X U) k (extToU U V k α) ⟨s, hs.trans Set.inter_subset_left⟩ = coboundary (subU X (U ∩ V)) k α ⟨s, hs⟩ :=
  Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ extToU_on_inter U V k α ((topSSet X).δ i s) ((subspaceSubcomplex X (U ∩ V)).map (SimplexCategory.δ i).op hs)
private def glueUV (U V : Set X) (k : ℕ) (a : Mod2Cochain (subU X U) k) (b : Mod2Cochain (subU X V) k) : Mod2Cochain (subUV X U V) k :=
  open Classical in fun σ ↦ if h : σ.1 ∈ (subspaceSubcomplex X U).obj (op ⦋k⦌) then a ⟨σ.1, h⟩ else b ⟨σ.1, σ.2.resolve_left h⟩
private lemma glueUV_on_U (U V : Set X) (k : ℕ) (a : Mod2Cochain (subU X U) k) (b : Mod2Cochain (subU X V) k)
    (s : (topSSet X).obj (op ⦋k⦌)) (hs : s ∈ (subspaceSubcomplex X U).obj (op ⦋k⦌)) : glueUV U V k a b ⟨s, Or.inl hs⟩ = a ⟨s, hs⟩ := by
  change (open Classical in if h : s ∈ (subspaceSubcomplex X U).obj (op ⦋k⦌) then a ⟨s, h⟩ else _) = a ⟨s, hs⟩; rw [dif_pos hs]
private lemma glueUV_on_V (U V : Set X) (k : ℕ) (a : Mod2Cochain (subU X U) k) (b : Mod2Cochain (subU X V) k)
    (hmatch : ∀ s (hs : s ∈ (subspaceSubcomplex X (U ∩ V)).obj (op ⦋k⦌)), a ⟨s, hs.trans Set.inter_subset_left⟩ = b ⟨s, hs.trans Set.inter_subset_right⟩)
    (s : (topSSet X).obj (op ⦋k⦌)) (hs : s ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌)) : glueUV U V k a b ⟨s, Or.inr hs⟩ = b ⟨s, hs⟩ := by
  change (open Classical in if h : s ∈ (subspaceSubcomplex X U).obj (op ⦋k⦌) then a ⟨s, h⟩ else b ⟨s, _⟩) = b ⟨s, hs⟩
  split_ifs with hU
  · exact hmatch s (Set.subset_inter hU hs)
  · rfl
private lemma coboundary_glueUV (U V : Set X) (k : ℕ) (a : Mod2Cochain (subU X U) k) (b : Mod2Cochain (subU X V) k)
    (hmatch : ∀ s (hs : s ∈ (subspaceSubcomplex X (U ∩ V)).obj (op ⦋k⦌)), a ⟨s, hs.trans Set.inter_subset_left⟩ = b ⟨s, hs.trans Set.inter_subset_right⟩) :
    coboundary (subUV X U V) k (glueUV U V k a b) = glueUV U V (k + 1) (coboundary (subU X U) k a) (coboundary (subU X V) k b) := by
  funext ⟨s, hs⟩; rcases hs with hU | hV
  · have hsum : coboundary (subUV X U V) k (glueUV U V k a b) ⟨s, Or.inl hU⟩ = coboundary (subU X U) k a ⟨s, hU⟩ :=
      Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ glueUV_on_U U V k a b ((topSSet X).δ i s) ((subspaceSubcomplex X U).map (SimplexCategory.δ i).op hU)
    exact hsum.trans (glueUV_on_U U V (k + 1) _ _ s hU).symm
  · have hmatch' : ∀ s' (hs' : s' ∈ (subspaceSubcomplex X (U ∩ V)).obj (op ⦋k + 1⦌)),
        coboundary (subU X U) k a ⟨s', hs'.trans Set.inter_subset_left⟩ = coboundary (subU X V) k b ⟨s', hs'.trans Set.inter_subset_right⟩ := fun s' hs' ↦
      Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hmatch ((topSSet X).δ i s') ((subspaceSubcomplex X (U ∩ V)).map (SimplexCategory.δ i).op hs')
    have hsum : coboundary (subUV X U V) k (glueUV U V k a b) ⟨s, Or.inr hV⟩ = coboundary (subU X V) k b ⟨s, hV⟩ :=
      Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ glueUV_on_V U V k a b hmatch ((topSSet X).δ i s) ((subspaceSubcomplex X V).map (SimplexCategory.δ i).op hV)
    exact hsum.trans (glueUV_on_V U V (k + 1) _ _ hmatch' s hV).symm
private def mvDeltaCochain (U V : Set X) (k : ℕ) (α : Mod2Cochain (subU X (U ∩ V)) k) : Mod2Cochain (subUV X U V) (k + 1) :=
  glueUV U V (k + 1) (coboundary (subU X U) k (extToU U V k α)) 0
private lemma mvDeltaCochain_on_U (U V : Set X) (k : ℕ) (α : Mod2Cochain (subU X (U ∩ V)) k)
    (s : (topSSet X).obj (op ⦋k + 1⦌)) (hs : s ∈ (subspaceSubcomplex X U).obj (op ⦋k + 1⦌)) :
    mvDeltaCochain U V k α ⟨s, Or.inl hs⟩ = coboundary (subU X U) k (extToU U V k α) ⟨s, hs⟩ := glueUV_on_U U V (k + 1) _ 0 s hs
private lemma mvDeltaCochain_on_V (U V : Set X) (k : ℕ) {α : Mod2Cochain (subU X (U ∩ V)) k}
    (hα : α ∈ cocycles (subU X (U ∩ V)) k) (s : (topSSet X).obj (op ⦋k + 1⦌)) (hs : s ∈ (subspaceSubcomplex X V).obj (op ⦋k + 1⦌)) :
    mvDeltaCochain U V k α ⟨s, Or.inr hs⟩ = 0 :=
  glueUV_on_V U V (k + 1) _ 0 (fun s' hs' ↦ (coboundary_extToU_on_inter U V k α s' hs').trans (congrFun hα ⟨s', hs'⟩)) s hs
private lemma mvDeltaCochain_mem_cocycles (U V : Set X) (k : ℕ) {α : Mod2Cochain (subU X (U ∩ V)) k}
    (hα : α ∈ cocycles (subU X (U ∩ V)) k) : mvDeltaCochain U V k α ∈ cocycles (subUV X U V) (k + 1) := by
  change coboundary (subUV X U V) (k + 1) (mvDeltaCochain U V k α) = 0
  rw [mvDeltaCochain, coboundary_glueUV U V (k + 1) _ 0 (fun s' hs' ↦ (coboundary_extToU_on_inter U V k α s' hs').trans (congrFun hα ⟨s', hs'⟩)),
    coboundary_coboundary, map_zero]
  funext ⟨s, hs⟩; rcases hs with hU | hV
  · exact glueUV_on_U U V (k + 2) 0 0 s hU
  · exact glueUV_on_V U V (k + 2) 0 0 (fun _ _ ↦ rfl) s hV

private def mvDeltaSub (U V : Set X) (k : ℕ) :
    Cohomology (subU X (U ∩ V)) k →ₗ[ZMod 2] Cohomology (subUV X U V) (k + 1) :=
  Submodule.liftQ (coboundaries (subU X (U ∩ V)) k)
    { toFun := fun α ↦ cohomologyMk (subUV X U V) (k + 1) ⟨mvDeltaCochain U V k α.1, mvDeltaCochain_mem_cocycles U V k α.2⟩
      map_add' := fun α₁ α₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; funext ⟨s, hs⟩
        have hext : extToU U V k (α₁.1 + α₂.1) = extToU U V k α₁.1 + extToU U V k α₂.1 := funext fun ⟨t, ht⟩ ↦ by
          change (open Classical in if h : t ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) then (α₁.1 + α₂.1) ⟨t, Set.subset_inter ht h⟩ else (0 : ZMod 2)) =
            (open Classical in if h : t ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) then α₁.1 ⟨t, Set.subset_inter ht h⟩ else (0 : ZMod 2)) +
            (open Classical in if h : t ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) then α₂.1 ⟨t, Set.subset_inter ht h⟩ else (0 : ZMod 2))
          by_cases hV : t ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌)
          · rw [dif_pos hV, dif_pos hV, dif_pos hV]; rfl
          · rw [dif_neg hV, dif_neg hV, dif_neg hV, add_zero]
        rcases hs with hU | hV
        · exact (mvDeltaCochain_on_U U V k (α₁.1 + α₂.1) s hU).trans <|
            (congrFun (by rw [hext, map_add] : coboundary (subU X U) k (extToU U V k (α₁.1 + α₂.1)) =
              coboundary (subU X U) k (extToU U V k α₁.1) + coboundary (subU X U) k (extToU U V k α₂.1)) ⟨s, hU⟩).trans <|
            congrArg₂ (· + ·) (mvDeltaCochain_on_U U V k α₁.1 s hU).symm (mvDeltaCochain_on_U U V k α₂.1 s hU).symm
        · exact (mvDeltaCochain_on_V U V k (Submodule.add_mem _ α₁.2 α₂.2) s hV).trans <| (add_zero (0 : ZMod 2)).symm.trans <|
            congrArg₂ (· + ·) (mvDeltaCochain_on_V U V k α₁.2 s hV).symm (mvDeltaCochain_on_V U V k α₂.2 s hV).symm
      map_smul' := fun r α ↦ by
        rcases (by revert r; decide : r = 0 ∨ r = 1) with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          convert map_zero (cohomologyMk (subUV X U V) (k + 1)); funext ⟨s, hs⟩
          rcases hs with hU | hV
          · exact (mvDeltaCochain_on_U U V k 0 s hU).trans <| by
              have h0 : extToU U V k 0 = 0 := funext fun ⟨t, ht⟩ ↦ by
                change (open Classical in if h : t ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) then (0 : ZMod 2) else 0) = 0; simp
              rw [h0, map_zero]; rfl
          · exact mvDeltaCochain_on_V U V k (Submodule.zero_mem _) s hV
        · simp only [one_smul, RingHom.id_apply] }
    (by
      cases k with
      | zero => simp [coboundaries]
      | succ m =>
        rintro _ ⟨β, rfl⟩; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
        let a := extToU U V (m + 1) (coboundary (subU X (U ∩ V)) m β) + coboundary (subU X U) m (extToU U V m β)
        refine ⟨glueUV U V (m + 1) a 0, Subtype.ext ?_⟩
        change coboundary (subUV X U V) (m + 1) (glueUV U V (m + 1) a 0) = _
        rw [coboundary_glueUV U V (m + 1) a 0 (fun s hs ↦ by
          change extToU U V (m + 1) _ ⟨s, hs.trans Set.inter_subset_left⟩ + coboundary (subU X U) m (extToU U V m β) ⟨s, hs.trans Set.inter_subset_left⟩ = 0
          rw [extToU_on_inter U V (m + 1) _ s hs, coboundary_extToU_on_inter U V m β s hs, zmod2_add_self]),
          map_add, coboundary_coboundary, add_zero, map_zero]; rfl)

/-- Absolute mod-2 cohomology Mayer–Vietoris connecting homomorphism `H^k(↥(U ∩ V); 𝔽₂) →ₗ H^{k+1}(X; 𝔽₂)`. -/
def absCohMVDelta {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    topCohomology ↥(U ∩ V : Set X) k →ₗ[ZMod 2] topCohomology X (k + 1) :=
  ((openCoverCohEquiv hU hV hUV (k + 1)).symm.toLinearMap.comp (mvDeltaSub U V k)).comp (topSubCohEquiv (U ∩ V) k).toLinearMap

/-! ### 3. Exactness and Naturality of the Mayer–Vietoris Sequence -/

private lemma topSubCohEquiv_comm_incl (U V : Set X) (k : ℕ) (x : topCohomology X k) :
    ((topSubCohEquiv U k) (Mod2CapProduct.cohomologyMap (topSSetMap (topSubIncl U)) k x),
     (topSubCohEquiv V k) (Mod2CapProduct.cohomologyMap (topSSetMap (topSubIncl V)) k x)) =
    (Mod2CapProduct.cohomologyMap (inclUtoUV U V) k (Mod2CapProduct.cohomologyMap (subspaceSubcomplex X U ⊔ subspaceSubcomplex X V).ι k x),
     Mod2CapProduct.cohomologyMap (inclVtoUV U V) k (Mod2CapProduct.cohomologyMap (subspaceSubcomplex X U ⊔ subspaceSubcomplex X V).ι k x)) :=
  Quotient.inductionOn' x fun _ ↦ Prod.ext (congrArg (cohomologyMk _ k) (Subtype.ext rfl)) (congrArg (cohomologyMk _ k) (Subtype.ext rfl))

private lemma topSubCohEquiv_comm_diff (U V : Set X) (k : ℕ) (a : topCohomology ↥U k) (b : topCohomology ↥V k) :
    topSubCohEquiv (U ∩ V) k (absCohMVDiff U V k (a, b)) =
      Mod2CapProduct.cohomologyMap (inclInterToU U V) k (topSubCohEquiv U k a) +
      Mod2CapProduct.cohomologyMap (inclInterToV U V) k (topSubCohEquiv V k b) :=
  Quotient.inductionOn' a fun _ ↦ Quotient.inductionOn' b fun _ ↦ by
    change cohomologyMk _ k _ = cohomologyMk _ k _ + cohomologyMk _ k _; rw [← map_add]; congr 1

/-- Exactness at `H^k(U ∩ V)`: `ker(δ) = range(j_U^* + j_V^*)`. -/
theorem exact_absCohMV_at_inter {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.ker (absCohMVDelta hU hV hUV k) = LinearMap.range (absCohMVDiff U V k) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    have hsub0 : mvDeltaSub U V k (topSubCohEquiv (U ∩ V) k z) = 0 :=
      (openCoverCohEquiv hU hV hUV (k + 1)).symm.injective (h0.trans (map_zero _).symm)
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (topSubCohEquiv (U ∩ V) k z)
    rw [← hα] at hsub0; rcases (Submodule.Quotient.mk_eq_zero _).mp hsub0 with ⟨γ, hγ⟩
    have hγ' : coboundary (subUV X U V) k γ = mvDeltaCochain U V k α.1 := congrArg Subtype.val hγ
    let a1 : Mod2Cochain (subU X U) k := extToU U V k α.1 + cochainMap (inclUtoUV U V) k γ
    let b1 : Mod2Cochain (subU X V) k := cochainMap (inclVtoUV U V) k γ
    have ha1c : a1 ∈ cocycles (subU X U) k := by
      change coboundary (subU X U) k a1 = 0; rw [map_add, ← cochainMap_coboundary, hγ']; funext ⟨s, hs⟩
      change coboundary (subU X U) k (extToU U V k α.1) ⟨s, hs⟩ + mvDeltaCochain U V k α.1 ⟨s, Or.inl hs⟩ = 0
      rw [mvDeltaCochain_on_U U V k α.1 s hs, zmod2_add_self]
    have hb1c : b1 ∈ cocycles (subU X V) k := by
      change coboundary (subU X V) k b1 = 0; rw [← cochainMap_coboundary, hγ']; funext ⟨s, hs⟩
      exact mvDeltaCochain_on_V U V k α.2 s hs
    refine ⟨((topSubCohEquiv U k).symm (cohomologyMk (subU X U) k ⟨a1, ha1c⟩),
      (topSubCohEquiv V k).symm (cohomologyMk (subU X V) k ⟨b1, hb1c⟩)), (topSubCohEquiv (U ∩ V) k).injective ?_⟩
    rw [topSubCohEquiv_comm_diff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← hα]
    change cohomologyMk (subU X (U ∩ V)) k _ + cohomologyMk (subU X (U ∩ V)) k _ = cohomologyMk (subU X (U ∩ V)) k α
    rw [← map_add]; congr 1; apply Subtype.ext; funext ⟨s, hs⟩
    change (extToU U V k α.1 ⟨s, hs.trans Set.inter_subset_left⟩ + γ ⟨s, Or.inl (hs.trans Set.inter_subset_left)⟩) +
      γ ⟨s, Or.inr (hs.trans Set.inter_subset_right)⟩ = α.1 ⟨s, hs⟩
    rw [extToU_on_inter U V k α.1 s hs, add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨⟨a, b⟩, rfl⟩
    change (openCoverCohEquiv hU hV hUV (k + 1)).symm (mvDeltaSub U V k (topSubCohEquiv (U ∩ V) k (absCohMVDiff U V k (a, b)))) = 0
    rw [topSubCohEquiv_comm_diff]
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (topSubCohEquiv U k a)
    obtain ⟨β, hβ⟩ := Submodule.Quotient.mk_surjective _ (topSubCohEquiv V k b); rw [← hα, ← hβ]
    have hc1 : cochainMap (inclInterToU U V) k α.1 ∈ cocycles (subU X (U ∩ V)) k := by
      change coboundary _ k _ = 0; rw [← cochainMap_coboundary, show coboundary _ k α.1 = 0 from α.2, map_zero]
    have hc2 : cochainMap (inclInterToV U V) k β.1 ∈ cocycles (subU X (U ∩ V)) k := by
      change coboundary _ k _ = 0; rw [← cochainMap_coboundary, show coboundary _ k β.1 = 0 from β.2, map_zero]
    let sumC := cochainMap (inclInterToU U V) k α.1 + cochainMap (inclInterToV U V) k β.1
    suffices h0 : mvDeltaSub U V k (cohomologyMk (subU X (U ∩ V)) k ⟨sumC, Submodule.add_mem _ hc1 hc2⟩) = 0 from
      (congrArg (openCoverCohEquiv hU hV hUV (k + 1)).symm h0).trans (map_zero _)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨glueUV U V k (extToU U V k sumC + α.1) β.1, Subtype.ext ?_⟩
    change coboundary (subUV X U V) k (glueUV U V k (extToU U V k sumC + α.1) β.1) = mvDeltaCochain U V k sumC
    rw [coboundary_glueUV U V k _ β.1 (fun s hs ↦ by
      change extToU U V k sumC ⟨s, hs.trans Set.inter_subset_left⟩ + α.1 ⟨s, hs.trans Set.inter_subset_left⟩ = β.1 ⟨s, hs.trans Set.inter_subset_right⟩
      rw [extToU_on_inter U V k sumC s hs]; exact zmod2_add_cancel_left _ _),
      map_add, show coboundary (subU X U) k α.1 = 0 from α.2, add_zero, show coboundary (subU X V) k β.1 = 0 from β.2]; rfl

/-- Exactness at `H^{k+1}(X)`: `ker(i_U^*, i_V^*) = range(δ)`. -/
theorem exact_absCohMV_at_total {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.ker (absCohMVIncl U V (k + 1)) = LinearMap.range (absCohMVDelta hU hV hUV k) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    have hc := topSubCohEquiv_comm_incl U V (k + 1) x
    obtain ⟨ω, hω⟩ := Submodule.Quotient.mk_surjective _ (openCoverCohEquiv hU hV hUV (k + 1) x)
    have h1 : Mod2CapProduct.cohomologyMap (topSSetMap (topSubIncl U)) (k + 1) x = 0 := congrArg Prod.fst h0
    have h2 : Mod2CapProduct.cohomologyMap (topSSetMap (topSubIncl V)) (k + 1) x = 0 := congrArg Prod.snd h0
    rcases (Submodule.Quotient.mk_eq_zero _).mp (show Mod2CapProduct.cohomologyMap (inclUtoUV U V) (k + 1) (cohomologyMk (subUV X U V) (k + 1) ω) = 0 by
      change Mod2CapProduct.cohomologyMap (inclUtoUV U V) (k + 1) (Submodule.Quotient.mk ω) = 0
      rw [hω]; exact (congrArg Prod.fst hc).symm.trans <| (congrArg (topSubCohEquiv U (k + 1)) h1).trans (map_zero _)) with ⟨ηU, hηU⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp (show Mod2CapProduct.cohomologyMap (inclVtoUV U V) (k + 1) (cohomologyMk (subUV X U V) (k + 1) ω) = 0 by
      change Mod2CapProduct.cohomologyMap (inclVtoUV U V) (k + 1) (Submodule.Quotient.mk ω) = 0
      rw [hω]; exact (congrArg Prod.snd hc).symm.trans <| (congrArg (topSubCohEquiv V (k + 1)) h2).trans (map_zero _)) with ⟨ηV, hηV⟩
    have hηU' : coboundary (subU X U) k ηU = cochainMap (inclUtoUV U V) (k + 1) ω.1 := congrArg Subtype.val hηU
    have hηV' : coboundary (subU X V) k ηV = cochainMap (inclVtoUV U V) (k + 1) ω.1 := congrArg Subtype.val hηV
    let α : Mod2Cochain (subU X (U ∩ V)) k := cochainMap (inclInterToU U V) k ηU + cochainMap (inclInterToV U V) k ηV
    have hαc : α ∈ cocycles (subU X (U ∩ V)) k := by
      change coboundary (subU X (U ∩ V)) k α = 0
      rw [map_add, ← cochainMap_coboundary, ← cochainMap_coboundary, hηU', hηV']; funext σ; exact zmod2_add_self _
    refine ⟨(topSubCohEquiv (U ∩ V) k).symm (cohomologyMk (subU X (U ∩ V)) k ⟨α, hαc⟩), (openCoverCohEquiv hU hV hUV (k + 1)).injective ?_⟩
    change openCoverCohEquiv hU hV hUV (k + 1) ((openCoverCohEquiv hU hV hUV (k + 1)).symm
      (mvDeltaSub U V k (topSubCohEquiv (U ∩ V) k ((topSubCohEquiv (U ∩ V) k).symm (cohomologyMk _ k ⟨α, hαc⟩))))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← hω, ← sub_eq_zero]
    change cohomologyMk (subUV X U V) (k + 1) _ - cohomologyMk (subUV X U V) (k + 1) ω = 0; rw [← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨glueUV U V k (extToU U V k α + ηU) ηV, Subtype.ext ?_⟩
    change coboundary (subUV X U V) k (glueUV U V k (extToU U V k α + ηU) ηV) = mvDeltaCochain U V k α - ω.1
    rw [coboundary_glueUV U V k _ ηV (fun s hs ↦ by
      change extToU U V k α ⟨s, hs.trans Set.inter_subset_left⟩ + ηU ⟨s, hs.trans Set.inter_subset_left⟩ = ηV ⟨s, hs.trans Set.inter_subset_right⟩
      rw [extToU_on_inter U V k α s hs]; exact zmod2_add_cancel_left _ _), map_add, hηU', hηV']
    funext ⟨s, hs⟩; change _ = mvDeltaCochain U V k α ⟨s, hs⟩ - ω.1 ⟨s, hs⟩; rw [zmod2_sub_eq_add]
    rcases hs with hU' | hV'
    · exact (glueUV_on_U U V (k + 1) _ _ s hU').trans (by
        change coboundary (subU X U) k (extToU U V k α) ⟨s, hU'⟩ + ω.1 ⟨s, Or.inl hU'⟩ = _; rw [← mvDeltaCochain_on_U U V k α s hU'])
    · have hm : ∀ s' (hs' : s' ∈ (subspaceSubcomplex X (U ∩ V)).obj (op ⦋k + 1⦌)),
          (coboundary (subU X U) k (extToU U V k α) + cochainMap (inclUtoUV U V) (k + 1) ω.1) ⟨s', hs'.trans Set.inter_subset_left⟩ =
          cochainMap (inclVtoUV U V) (k + 1) ω.1 ⟨s', hs'.trans Set.inter_subset_right⟩ := fun s' hs' ↦ by
        change coboundary (subU X U) k (extToU U V k α) ⟨s', hs'.trans Set.inter_subset_left⟩ +
          ω.1 ⟨s', Or.inl (hs'.trans Set.inter_subset_left)⟩ = ω.1 ⟨s', Or.inr (hs'.trans Set.inter_subset_right)⟩
        have h0s : coboundary (subU X (U ∩ V)) k α ⟨s', hs'⟩ = 0 := congrFun hαc ⟨s', hs'⟩
        rw [coboundary_extToU_on_inter U V k α s' hs', h0s, zero_add]
      exact (glueUV_on_V U V (k + 1) _ _ hm s hV').trans (by
        change ω.1 ⟨s, Or.inr hV'⟩ = mvDeltaCochain U V k α ⟨s, Or.inr hV'⟩ + ω.1 ⟨s, Or.inr hV'⟩
        rw [mvDeltaCochain_on_V U V k hαc s hV', zero_add])
  · rintro ⟨z, rfl⟩
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (topSubCohEquiv (U ∩ V) k z)
    have hI := topSubCohEquiv_comm_incl U V (k + 1) (absCohMVDelta hU hV hUV k z)
    refine Prod.ext ((topSubCohEquiv U (k + 1)).injective ?_) ((topSubCohEquiv V (k + 1)).injective ?_)
    · exact (congrArg Prod.fst hI).trans <| by
        change Mod2CapProduct.cohomologyMap (inclUtoUV U V) (k + 1) (openCoverCohEquiv hU hV hUV (k + 1)
          ((openCoverCohEquiv hU hV hUV (k + 1)).symm (mvDeltaSub U V k (topSubCohEquiv (U ∩ V) k z)))) = (topSubCohEquiv U (k + 1)) 0
        rw [LinearEquiv.apply_symm_apply, map_zero, ← hα]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨extToU U V k α.1, Subtype.ext (funext fun ⟨s, hs⟩ ↦ (mvDeltaCochain_on_U U V k α.1 s hs).symm)⟩
    · exact (congrArg Prod.snd hI).trans <| by
        change Mod2CapProduct.cohomologyMap (inclVtoUV U V) (k + 1) (openCoverCohEquiv hU hV hUV (k + 1)
          ((openCoverCohEquiv hU hV hUV (k + 1)).symm (mvDeltaSub U V k (topSubCohEquiv (U ∩ V) k z)))) = (topSubCohEquiv V (k + 1)) 0
        rw [LinearEquiv.apply_symm_apply, map_zero, ← hα]
        change cohomologyMk (subU X V) (k + 1) _ = cohomologyMk (subU X V) (k + 1) 0
        exact congrArg (cohomologyMk (subU X V) (k + 1)) (Subtype.ext (funext fun ⟨s, hs⟩ ↦ mvDeltaCochain_on_V U V k α.2 s hs))

/-- Naturality of `absCohMVDelta` under any continuous map `π : C(E, X)`. -/
theorem absCohMVDelta_natural {E : Type} [TopologicalSpace E]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (π : C(E, X)) (k : ℕ) (z : topCohomology ↥(U ∩ V : Set X) k) :
    Mod2CapProduct.cohomologyMap (topSSetMap π) (k + 1) (absCohMVDelta hU hV hUV k z) =
      absCohMVDelta (hU.preimage π.continuous) (hV.preimage π.continuous) (by rw [← Set.preimage_union, hUV, Set.preimage_univ]) k
        (Mod2CapProduct.cohomologyMap (topSSetMap (⟨fun p ↦ ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
          C(↥(π ⁻¹' U ∩ π ⁻¹' V : Set E), ↥(U ∩ V : Set X)))) k z) := by
  let hUE := hU.preimage π.continuous; let hVE := hV.preimage π.continuous
  have hUVE : π ⁻¹' U ∪ π ⁻¹' V = Set.univ := by rw [← Set.preimage_union, hUV, Set.preimage_univ]
  let πUV : subUV E (π ⁻¹' U) (π ⁻¹' V) ⟶ subUV X U V :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦ ⟨(topSSetMap π).app m σ.1,
        σ.2.elim (fun h ↦ Or.inl (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩)) (fun h ↦ Or.inr (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩))⟩
      naturality := fun _ _ _ ↦ rfl }
  let πInter : subU E (π ⁻¹' U ∩ π ⁻¹' V) ⟶ subU X (U ∩ V) :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦ ⟨(topSSetMap π).app m σ.1, by rintro _ ⟨t, rfl⟩; exact σ.2 ⟨t, rfl⟩⟩, naturality := fun _ _ _ ↦ rfl }
  apply (openCoverCohEquiv hUE hVE hUVE (k + 1)).injective
  have hcomm : ∀ y : topCohomology X (k + 1),
      openCoverCohEquiv hUE hVE hUVE (k + 1) (Mod2CapProduct.cohomologyMap (topSSetMap π) (k + 1) y) =
        Mod2CapProduct.cohomologyMap πUV (k + 1) (openCoverCohEquiv hU hV hUV (k + 1) y) := fun y ↦
    Quotient.inductionOn' y fun _ ↦ congrArg (cohomologyMk _ (k + 1)) (Subtype.ext rfl)
  rw [hcomm]; dsimp only [absCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hSub : topSubCohEquiv (π ⁻¹' U ∩ π ⁻¹' V) k (Mod2CapProduct.cohomologyMap (topSSetMap
      (⟨fun p ↦ ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
        C(↥(π ⁻¹' U ∩ π ⁻¹' V : Set E), ↥(U ∩ V : Set X)))) k z) =
      Mod2CapProduct.cohomologyMap πInter k (topSubCohEquiv (U ∩ V) k z) :=
    Quotient.inductionOn' z fun _ ↦ congrArg (cohomologyMk _ k) (Subtype.ext rfl)
  rw [hSub]; refine Quotient.inductionOn' (topSubCohEquiv (U ∩ V) k z) fun α ↦ ?_
  change cohomologyMk _ (k + 1) _ = cohomologyMk _ (k + 1) _; congr 1; apply Subtype.ext; funext ⟨s, hs⟩
  rcases hs with hU' | hV'
  · have hπU : (topSSetMap π).app (op ⦋k + 1⦌) s ∈ (subspaceSubcomplex X U).obj (op ⦋k + 1⦌) := by rintro _ ⟨t, rfl⟩; exact hU' ⟨t, rfl⟩
    have hL := mvDeltaCochain_on_U U V k α.1 _ hπU; have hR := mvDeltaCochain_on_U (π ⁻¹' U) (π ⁻¹' V) k (cochainMap πInter k α.1) s hU'
    have hsum : coboundary (subU X U) k (extToU U V k α.1) ⟨(topSSetMap π).app (op ⦋k + 1⦌) s, hπU⟩ =
        coboundary (subU E (π ⁻¹' U)) k (extToU (π ⁻¹' U) (π ⁻¹' V) k (cochainMap πInter k α.1)) ⟨s, hU'⟩ := by
      refine Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (k + 2)))) rfl fun i _ ↦ ?_
      set tX := (topSSet X).δ i ((topSSetMap π).app (op ⦋k + 1⦌) s); set tE := (topSSet E).δ i s
      have hViff : tX ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) ↔ tE ∈ (subspaceSubcomplex E (π ⁻¹' V)).obj (op ⦋k⦌) :=
        ⟨fun h _ ⟨t, ht⟩ ↦ ht ▸ h ⟨t, rfl⟩, fun h _ ⟨t, ht⟩ ↦ ht ▸ h ⟨t, rfl⟩⟩
      change (open Classical in if h : tX ∈ (subspaceSubcomplex X V).obj (op ⦋k⦌) then α.1 ⟨tX, _⟩ else 0) =
        (open Classical in if h : tE ∈ (subspaceSubcomplex E (π ⁻¹' V)).obj (op ⦋k⦌) then (cochainMap πInter k α.1) ⟨tE, _⟩ else 0)
      by_cases hV0 : tE ∈ (subspaceSubcomplex E (π ⁻¹' V)).obj (op ⦋k⦌)
      · rw [dif_pos (hViff.mpr hV0), dif_pos hV0]; rfl
      · rw [dif_neg (mt hViff.mp hV0), dif_neg hV0]
    exact hL.trans (hsum.trans hR.symm)
  · have hπV : (topSSetMap π).app (op ⦋k + 1⦌) s ∈ (subspaceSubcomplex X V).obj (op ⦋k + 1⦌) := by rintro _ ⟨t, rfl⟩; exact hV' ⟨t, rfl⟩
    have hα' : cochainMap πInter k α.1 ∈ cocycles (subU E (π ⁻¹' U ∩ π ⁻¹' V)) k := by
      change coboundary _ k _ = 0; rw [← cochainMap_coboundary, show coboundary _ k α.1 = 0 from α.2, map_zero]
    exact (mvDeltaCochain_on_V U V k α.2 _ hπV).trans (mvDeltaCochain_on_V (π ⁻¹' U) (π ⁻¹' V) k hα' s hV').symm

end AbsMV

/-! ### 4. Contractibility, `H^0` on Path-Connected Spaces, and Circle-Product Lemma -/

private lemma stdSimplex0_eq_vertex (t : stdSimplex ℝ (Fin 1)) : t = stdSimplex.vertex 0 :=
  Subtype.ext <| funext fun i ↦ by
    fin_cases i; have h := t.2.2; simp only [Fin.sum_univ_one] at h
    have hv : (stdSimplex.vertex (0 : Fin 1) : stdSimplex ℝ (Fin 1)).1 0 = 1 := by simp
    exact h.trans hv.symm

/-- Any `0`-cocycle on a path-connected space is constant. -/
lemma cocycle_zero_const_of_pathConnected {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {α : Mod2Cochain (topSSet X) 0} (hα : α ∈ cocycles (topSSet X) 0) (x y : X) :
    α (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ x)) =
    α (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ y)) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined x y
  let σ : (topSSet X).obj (op ⦋1⦌) := ((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨fun t ↦ γ ⟨t.1 1, (t.2.1 1), by have h := t.2.2; rw [Fin.sum_univ_two] at h; linarith [t.2.1 0]⟩,
      γ.continuous.comp (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩
  have h0 : coboundary (topSSet X) 0 α σ = 0 := congrFun hα σ
  change ∑ i : Fin 2, α ((topSSet X).δ i σ) = 0 at h0; rw [Fin.sum_univ_two] at h0
  have hd0 : (topSSet X).δ 0 σ = ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ y) := by
    apply ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective; apply ContinuousMap.ext; intro t
    rw [stdSimplex0_eq_vertex t]; change γ ⟨(stdSimplex.map (SimplexCategory.δ 0) (stdSimplex.vertex 0)).1 1, _⟩ = y
    have hv : stdSimplex.map (SimplexCategory.δ 0) (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1)) =
        (stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2)) := by rw [stdSimplex.map_vertex]; rfl
    exact (congrArg γ (Subtype.ext (by simp [hv]))).trans γ.target
  have hd1 : (topSSet X).δ 1 σ = ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ x) := by
    apply ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective; apply ContinuousMap.ext; intro t
    rw [stdSimplex0_eq_vertex t]; change γ ⟨(stdSimplex.map (SimplexCategory.δ 1) (stdSimplex.vertex 0)).1 1, _⟩ = x
    have hv : stdSimplex.map (SimplexCategory.δ 1) (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1)) =
        (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) := by rw [stdSimplex.map_vertex]; rfl
    exact (congrArg γ (Subtype.ext (by simp [hv]))).trans γ.source
  rw [hd0, hd1] at h0; exact (mod2_eq_of_add_eq_zero h0).symm

/-- `H^1(X; 𝔽₂)` vanishes for every contractible space `X`. -/
theorem topCohomology_one_eq_zero_of_contractible {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    (x : topCohomology X 1) : x = 0 := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  have hid := LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H 1) x
  rw [topCohomologyMap_id_eq (fun _ ↦ rfl) 1] at hid; rw [hid]
  rw [← topCohomologyMap_comp_eq (g := ContinuousMap.const PUnit.{1} x₀) (f := ContinuousMap.const X PUnit.unit) (fun _ ↦ rfl) 1]
  have hP : ∀ y : topCohomology PUnit.{1} 1, y = 0 := fun y ↦ by
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change cohomologyMk (topSSet PUnit.{1}) 1 α = cohomologyMk (topSSet PUnit.{1}) 1 0
    refine congrArg (cohomologyMk (topSSet PUnit.{1}) 1) (Subtype.ext (funext fun σ ↦ ?_))
    let τ : (topSSet PUnit.{1}).obj (op ⦋2⦌) := ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋2⦌)).symm (ContinuousMap.const _ PUnit.unit)
    have hd : ∀ i : Fin 3, (topSSet PUnit.{1}).δ i τ = σ := fun i ↦
      ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋1⦌)).injective (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
    have hc := congrFun α.2 τ; change ∑ i : Fin 3, α.1 ((topSSet PUnit.{1}).δ i τ) = 0 at hc
    rw [Fin.sum_univ_three, hd 0, hd 1, hd 2, zmod2_add_self, zero_add] at hc; exact hc
  rw [hP (Mod2CapProduct.cohomologyMap (topSSetMap (ContinuousMap.const PUnit.{1} x₀)) 1 x), map_zero]

private lemma s1Stereo_union : s1StereoChart0.source ∪ s1StereoChart1.source = Set.univ := by
  ext z; simp only [mem_union, mem_univ, iff_true, s1StereoChart0, s1StereoChart1, mem_ofPred_eq]
  by_cases h : z.1 0 = -1
  · exact Or.inr (by linarith)
  · exact Or.inl h

/-- Circle-product criterion: for any path-connected `X` with `x₀ : X` and `u₀ : SmoothSphere 1`,
any `β ∈ H^1(X × S¹; 𝔽₂)` restricting to `0` on `{x₀} × S¹` equals `p₁^*(s^*(β))`. -/
theorem cohomology_one_prod_circle_eq_pullback {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) (u₀ : SmoothSphere 1) (β : topCohomology (X × SmoothSphere 1) 1)
    (hfib : Mod2CapProduct.cohomologyMap (topSSetMap (⟨fun u ↦ (x₀, u), continuous_const.prodMk continuous_id⟩ :
      C(SmoothSphere 1, X × SmoothSphere 1))) 1 β = 0) :
    β = Mod2CapProduct.cohomologyMap (topSSetMap (⟨Prod.fst, continuous_fst⟩ : C(X × SmoothSphere 1, X))) 1
      (Mod2CapProduct.cohomologyMap (topSSetMap (⟨fun x ↦ (x, u₀), continuous_id.prodMk continuous_const⟩ :
        C(X, X × SmoothSphere 1))) 1 β) := by
  let p₁ : C(X × SmoothSphere 1, X) := ⟨Prod.fst, continuous_fst⟩
  let p₂ : C(X × SmoothSphere 1, SmoothSphere 1) := ⟨Prod.snd, continuous_snd⟩
  let s : C(X, X × SmoothSphere 1) := ⟨fun x ↦ (x, u₀), continuous_id.prodMk continuous_const⟩
  let iF : C(SmoothSphere 1, X × SmoothSphere 1) := ⟨fun u ↦ (x₀, u), continuous_const.prodMk continuous_id⟩
  let β' := β + Mod2CapProduct.cohomologyMap (topSSetMap p₁) 1 (Mod2CapProduct.cohomologyMap (topSSetMap s) 1 β)
  suffices hβ' : β' = 0 by exact mod2_eq_of_add_eq_zero hβ'
  have hsβ' : ∀ u : SmoothSphere 1, Mod2CapProduct.cohomologyMap (topSSetMap
      (⟨fun x ↦ (x, u), continuous_id.prodMk continuous_const⟩ : C(X, X × SmoothSphere 1))) 1 β' = 0 := fun u ↦ by
    obtain ⟨θ₀, _, hθ₀⟩ := spinCircleParam_surj_Icc u₀; obtain ⟨θ₁, _, hθ₁⟩ := spinCircleParam_surj_Icc u
    let H : ContinuousMap.Homotopy s ⟨fun x ↦ (x, u), continuous_id.prodMk continuous_const⟩ :=
      { toFun := fun q ↦ (q.2, spinCircleParam ((1 - (q.1 : ℝ)) * θ₀ + (q.1 : ℝ) * θ₁))
        continuous_toFun := continuous_snd.prodMk (continuous_spinCircleParam.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
        map_zero_left := fun x ↦ Prod.ext rfl (by simp [s, hθ₀])
        map_one_left := fun x ↦ Prod.ext rfl (by simp [hθ₁]) }
    rw [← LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H 1) β']; dsimp only [β']
    rw [map_add, topCohomologyMap_comp_eq (h := ContinuousMap.id X) (fun _ ↦ rfl) 1,
      topCohomologyMap_id_eq (fun _ ↦ rfl) 1, mod2_add_self]
  let U₀ := s1StereoChart0.source; let U₁ := s1StereoChart1.source; let V₀ := p₂ ⁻¹' U₀; let V₁ := p₂ ⁻¹' U₁
  have hV₀o : IsOpen V₀ := s1StereoChart0.open_source.preimage p₂.continuous
  have hV₁o : IsOpen V₁ := s1StereoChart1.open_source.preimage p₂.continuous
  have hV01 : V₀ ∪ V₁ = Set.univ := by rw [← Set.preimage_union, s1Stereo_union, Set.preimage_univ]
  have hretract : ∀ (ch : OpenPartialHomeomorph (SmoothSphere 1) (EuclideanSpace ℝ (Fin 1))),
      ch.target = Set.univ → ∀ (u : SmoothSphere 1), ch.symm 0 = u →
      Mod2CapProduct.cohomologyMap (topSSetMap (topSubIncl (p₂ ⁻¹' ch.source))) 1 β' = 0 := fun ch htgt u hu ↦ by
    let r : C(↥(p₂ ⁻¹' ch.source), X) := ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩
    let su : C(X, X × SmoothSphere 1) := ⟨fun x ↦ (x, u), continuous_id.prodMk continuous_const⟩
    let H : ContinuousMap.Homotopy (topSubIncl (p₂ ⁻¹' ch.source)) (su.comp r) :=
      { toFun := fun q ↦ (q.2.1.1, ch.symm ((1 - (q.1 : ℝ)) • ch q.2.1.2))
        continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (ch.continuousOn_invFun.comp_continuous ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (ch.continuousOn_toFun.comp_continuous (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
              (fun q ↦ q.2.2))) (fun _ ↦ htgt.symm ▸ mem_univ _))
        map_zero_left := fun q ↦ Prod.ext rfl (by simp only [Set.Icc.coe_zero, sub_zero, one_smul]; exact ch.left_inv q.2)
        map_one_left := fun q ↦ Prod.ext rfl (by simp [su, r, hu]) }
    rw [LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy H 1) β',
      ← topCohomologyMap_comp_eq (f := r) (g := su) (fun _ ↦ rfl) 1, hsβ' u, map_zero]
  have hker : β' ∈ LinearMap.ker (absCohMVIncl V₀ V₁ 1) :=
    Prod.ext (hretract s1StereoChart0 rfl (s1StereoChart0.symm 0) rfl) (hretract s1StereoChart1 rfl (s1StereoChart1.symm 0) rfl)
  rw [exact_absCohMV_at_total hV₀o hV₁o hV01 0] at hker; obtain ⟨f, hf⟩ := hker
  let p₂I : C(↥(V₀ ∩ V₁ : Set (X × SmoothSphere 1)), ↥(U₀ ∩ U₁ : Set (SmoothSphere 1))) :=
    ⟨fun q ↦ ⟨q.1.2, q.2⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  let sI : C(↥(U₀ ∩ U₁ : Set (SmoothSphere 1)), ↥(V₀ ∩ V₁ : Set (X × SmoothSphere 1))) :=
    ⟨fun u ↦ ⟨(x₀, u.1), u.2⟩, (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  have hf_eq : f = Mod2CapProduct.cohomologyMap (topSSetMap p₂I) 0 (Mod2CapProduct.cohomologyMap (topSSetMap sI) 0 f) := by
    refine Quotient.inductionOn' f fun α ↦ ?_; change cohomologyMk _ 0 α = cohomologyMk _ 0 _
    congr 1; apply Subtype.ext; funext v
    have hv : v = ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm
        (ContinuousMap.const _ (((TopCat.of _).toSSetObjEquiv (op ⦋0⦌) v) (stdSimplex.vertex 0))) := by
      apply ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).injective; apply ContinuousMap.ext; intro t; rw [stdSimplex0_eq_vertex t]; rfl
    set q := ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌) v) (stdSimplex.vertex 0)
    let emb : C(X, ↥(V₀ ∩ V₁ : Set (X × SmoothSphere 1))) := ⟨fun x ↦ ⟨(x, q.1.2), q.2⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
    rw [hv]; exact cocycle_zero_const_of_pathConnected (α := cochainMap (topSSetMap emb) 0 α.1)
      (by change coboundary _ 0 _ = 0; rw [← cochainMap_coboundary, show coboundary _ 0 α.1 = 0 from α.2, map_zero]) q.1.1 x₀
  have hβ'_pull : β' = Mod2CapProduct.cohomologyMap (topSSetMap p₂) 1
      (absCohMVDelta s1StereoChart0.open_source s1StereoChart1.open_source s1Stereo_union 0 (Mod2CapProduct.cohomologyMap (topSSetMap sI) 0 f)) := by
    rw [absCohMVDelta_natural s1StereoChart0.open_source s1StereoChart1.open_source s1Stereo_union p₂ 0, ← hf_eq, hf]
  have hfib' : Mod2CapProduct.cohomologyMap (topSSetMap iF) 1 β' = 0 := by
    dsimp only [β']; rw [map_add, hfib, zero_add,
      topCohomologyMap_comp_eq (h := ContinuousMap.const (SmoothSphere 1) x₀) (fun _ ↦ rfl) 1,
      ← topCohomologyMap_comp_eq (f := ContinuousMap.const (SmoothSphere 1) PUnit.unit) (g := ContinuousMap.const PUnit.{1} x₀) (fun _ ↦ rfl) 1,
      topCohomology_one_eq_zero_of_contractible (Mod2CapProduct.cohomologyMap (topSSetMap (ContinuousMap.const PUnit.{1} x₀)) 1
        (Mod2CapProduct.cohomologyMap (topSSetMap s) 1 β)), map_zero]
  have hδ0 : absCohMVDelta s1StereoChart0.open_source s1StereoChart1.open_source s1Stereo_union 0 (Mod2CapProduct.cohomologyMap (topSSetMap sI) 0 f) = 0 := by
    have h1 := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap iF) 1) hβ'_pull
    rw [hfib', topCohomologyMap_comp_eq (h := ContinuousMap.id _) (fun _ ↦ rfl) 1, topCohomologyMap_id_eq (fun _ ↦ rfl) 1] at h1; exact h1.symm
  rw [hβ'_pull, hδ0, map_zero]

/-! ### 5. Non-Vacuous Sanity Check on `S¹` -/

/-- Non-vacuous sanity check: on `S¹ = s1StereoChart0.source ∪ s1StereoChart1.source`,
`absCohMVDelta` sends the upper-semicircle indicator to a nonzero class in `H^1(S¹; 𝔽₂)`. -/
theorem absCohMVDelta_sphere1_nonzero :
    ∃ c : topCohomology ↥(s1StereoChart0.source ∩ s1StereoChart1.source : Set (SmoothSphere 1)) 0,
      absCohMVDelta s1StereoChart0.open_source s1StereoChart1.open_source s1Stereo_union 0 c ≠ 0 := by
  let U₀ := s1StereoChart0.source; let U₁ := s1StereoChart1.source
  let f : Mod2Cochain (topSSet ↥(U₀ ∩ U₁ : Set (SmoothSphere 1))) 0 := open Classical in
    fun v ↦ if 0 < (((TopCat.of _).toSSetObjEquiv (op ⦋0⦌) v) (stdSimplex.vertex 0)).1.1 1 then 1 else 0
  have hfc : f ∈ cocycles (topSSet ↥(U₀ ∩ U₁ : Set (SmoothSphere 1))) 0 := by
    change coboundary _ 0 f = 0; funext σ; change ∑ i : Fin 2, f ((topSSet _).δ i σ) = 0; rw [Fin.sum_univ_two]
    let g := (TopCat.of _).toSSetObjEquiv (op ⦋1⦌) σ
    have hne : ∀ t : stdSimplex ℝ (Fin 2), (g t).1.1 1 ≠ 0 := fun t h0 ↦ by
      have hsq := sphere1_sq_sum (g t).1; rw [h0] at hsq
      rcases sq_eq_one_iff.mp (by linarith : ((g t).1.1 0) ^ 2 = 1) with h1 | hm1; exacts [(g t).2.2 h1, (g t).2.1 hm1]
    have hI := isPreconnected_iff_ordConnected.mp <| isPreconnected_range
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous)))
    have hsame : 0 < (g (stdSimplex.vertex 1)).1.1 1 ↔ 0 < (g (stdSimplex.vertex 0)).1.1 1 := by
      by_contra hiff; rcases (by
        by_cases h1 : 0 < (g (stdSimplex.vertex 1)).1.1 1
        · exact hI.out ⟨stdSimplex.vertex 0, rfl⟩ ⟨stdSimplex.vertex 1, rfl⟩
            ⟨(lt_of_le_of_ne (not_lt.mp fun h0 ↦ hiff ⟨fun _ ↦ h0, fun _ ↦ h1⟩) (hne _)).le, h1.le⟩
        · have h0gt : 0 < (g (stdSimplex.vertex 0)).1.1 1 := by by_contra h0; exact hiff ⟨fun h ↦ (h1 h).elim, fun h ↦ (h0 h).elim⟩
          exact hI.out ⟨stdSimplex.vertex 1, rfl⟩ ⟨stdSimplex.vertex 0, rfl⟩ ⟨(lt_of_le_of_ne (not_lt.mp h1) (hne _)).le, h0gt.le⟩ :
        (0 : ℝ) ∈ Set.range (fun t ↦ (g t).1.1 1)) with ⟨t, ht⟩; exact hne t ht
    have hv : ∀ i : Fin 2, (((TopCat.of _).toSSetObjEquiv (op ⦋0⦌) ((topSSet _).δ i σ)) (stdSimplex.vertex 0)) =
        g (stdSimplex.vertex (i.succAbove 0)) := fun i ↦ by
      change g (stdSimplex.map (SimplexCategory.δ i) (stdSimplex.vertex 0)) = _; rw [stdSimplex.map_vertex]; rfl
    dsimp only [f]; rw [hv 0, hv 1]
    change (if 0 < (g (stdSimplex.vertex 1)).1.1 1 then (1 : ZMod 2) else 0) + (if 0 < (g (stdSimplex.vertex 0)).1.1 1 then 1 else 0) = 0
    by_cases h1 : 0 < (g (stdSimplex.vertex 1)).1.1 1
    · rw [if_pos h1, if_pos (hsame.mp h1)]; decide
    · rw [if_neg h1, if_neg (mt hsame.mpr h1)]; decide
  refine ⟨cohomologyMk _ 0 ⟨f, hfc⟩, fun h0 ↦ ?_⟩
  rcases (by rw [← exact_absCohMV_at_inter s1StereoChart0.open_source s1StereoChart1.open_source s1Stereo_union 0]; exact h0 :
    cohomologyMk _ 0 ⟨f, hfc⟩ ∈ LinearMap.range (absCohMVDiff U₀ U₁ 0)) with ⟨⟨a, b⟩, hab⟩
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ a; obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hEq : cochainMap (topSSetMap (topSubsetIncl Set.inter_subset_left)) 0 α.1 +
      cochainMap (topSSetMap (topSubsetIncl Set.inter_subset_right)) 0 β.1 = f := by
    have h1 := (Submodule.Quotient.eq _).mp hab; rw [coboundaries, Submodule.mem_bot] at h1; exact sub_eq_zero.mp (congrArg Subtype.val h1)
  have _ : PathConnectedSpace ↥U₀ := (s1StereoChart0.toHomeomorphSourceTarget.trans (Homeomorph.Set.univ _)).symm.surjective.pathConnectedSpace
    (s1StereoChart0.toHomeomorphSourceTarget.trans (Homeomorph.Set.univ _)).symm.continuous
  have _ : PathConnectedSpace ↥U₁ := (s1StereoChart1.toHomeomorphSourceTarget.trans (Homeomorph.Set.univ _)).symm.surjective.pathConnectedSpace
    (s1StereoChart1.toHomeomorphSourceTarget.trans (Homeomorph.Set.univ _)).symm.continuous
  let pPos : ↥(U₀ ∩ U₁ : Set (SmoothSphere 1)) := ⟨spinCircleParam (Real.pi / 2),
    ⟨by change Real.cos (Real.pi / 2) ≠ -1; rw [Real.cos_pi_div_two]; norm_num,
     by change Real.cos (Real.pi / 2) ≠ 1; rw [Real.cos_pi_div_two]; norm_num⟩⟩
  let pNeg : ↥(U₀ ∩ U₁ : Set (SmoothSphere 1)) := ⟨spinCircleParam (3 * Real.pi / 2),
    ⟨by change Real.cos (3 * Real.pi / 2) ≠ -1; rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num,
     by change Real.cos (3 * Real.pi / 2) ≠ 1; rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num⟩⟩
  have hsame : (1 : ZMod 2) = 0 := by
    have h1 : f (((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ pPos)) = 1 := by
      dsimp only [f]; rw [Equiv.apply_symm_apply]; simp [pPos, spinCircleParam, Real.sin_pi_div_two]
    have h0' : f (((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ pNeg)) = 0 := by
      dsimp only [f]; rw [Equiv.apply_symm_apply]
      exact if_neg (by show ¬ (0 : ℝ) < Real.sin (3 * Real.pi / 2); rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]; norm_num)
    rw [← h1, ← h0', ← congrFun hEq _, ← congrFun hEq _, Pi.add_apply, Pi.add_apply]
    exact congrArg₂ (· + ·) (cocycle_zero_const_of_pathConnected α.2 ⟨pPos.1, pPos.2.1⟩ ⟨pNeg.1, pNeg.2.1⟩)
      (cocycle_zero_const_of_pathConnected β.2 ⟨pPos.1, pPos.2.2⟩ ⟨pNeg.1, pNeg.2.2⟩)
  exact one_ne_zero hsame

end SymmetryPhysics.Topology.GeometricBordism
