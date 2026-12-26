/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2KunnethBase

/-!
# Connecting-Map Compatibility for Compactly Supported Mod-2 Künneth

Proves `compactCrossProd_mvCompactDelta`: the compactly supported mod-2 cross product
`compactCrossProd` commutes with the Mayer–Vietoris connecting homomorphism `mvCompactDelta`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Kunneth

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open scoped BigOperators TensorProduct

section DeltaCompatibility

variable {M : Type} [TopologicalSpace M]

private def relCastCompact {X : Type} [TopologicalSpace X] {W₁ W₂ : Set X} (hW : W₁ = W₂)
    (S₁ : CompactIn W₁) (S₂ : CompactIn W₂) (hS : S₁.1 = S₂.1) (k : ℕ) :
    topRelCohomology ↥W₁ (uCompl W₁ S₁) k ≃ₗ[ZMod 2] topRelCohomology ↥W₂ (uCompl W₂ S₂) k := by
  subst hW; cases Subtype.ext hS; exact LinearEquiv.refl (ZMod 2) _

private lemma castSet_of_relCastCompact {X : Type} [TopologicalSpace X] {W₁ W₂ : Set X} (hW : W₁ = W₂)
    (S₁ : CompactIn W₁) (S₂ : CompactIn W₂) (hS : S₁.1 = S₂.1) (k : ℕ)
    (γ : topRelCohomology ↥W₁ (uCompl W₁ S₁) k) :
    compactCohomologyCastSet hW k (compactCohomologyOf W₁ k S₁ γ) =
      compactCohomologyOf W₂ k S₂ (relCastCompact hW S₁ S₂ hS k γ) := by
  subst hW; cases Subtype.ext hS; rfl

private lemma compactCohomologyCast_of {W : Set M} {k l : ℕ} (hk : k = l) (S : CompactIn W)
    (w : topRelCohomology ↥W (uCompl W S) k) :
    compactCohomologyCast hk (compactCohomologyOf W k S w) =
      compactCohomologyOf W l S (relCohomologyCast _ _ hk w) := by subst hk; rfl

private lemma relCrossProdRight_mvDelta_aux [T2Space M] [LocallyCompactSpace M]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (K : CompactIn U) (L : CompactIn V) {p q : ℕ}
    (α : topRelCohomology ↥(U ∪ V) (uCompl (U ∪ V) (compactUnion K L)) p) (β : topCohomology Y q) :
    let f := prodOpenFst (Y := Y) (U ∪ V); let g := prodOpenSnd (Y := Y) (U ∪ V)
    let A := uCompl (U ∪ V) (compactInUnionL K); let B := uCompl (U ∪ V) (compactInUnionR L)
    let A' := uCompl ((U ∪ V) ×ˢ (Set.univ : Set Y)) (compactProd (Y := Y) (compactInUnionL K))
    let B' := uCompl ((U ∪ V) ×ˢ (Set.univ : Set Y)) (compactProd (Y := Y) (compactInUnionR L))
    let δ1 := relCohMVDelta (uCompl_isOpen (U ∪ V) (compactInUnionL K))
      (uCompl_isOpen (U ∪ V) (compactInUnionR L)) p (topRelCohomologyCastSet (uCompl_union_eq_inter K L) p α)
    let hUnAB : uCompl ((U ∪ V) ×ˢ Set.univ) (compactProd (compactUnion K L)) = A' ∩ B' := by
      ext ⟨⟨x, y⟩, hx, _⟩; simp [A', B', uCompl, compactProd]
    let δ2 := relCohMVDelta (uCompl_isOpen ((U ∪ V) ×ˢ Set.univ) (compactProd (compactInUnionL K)))
      (uCompl_isOpen ((U ∪ V) ×ˢ Set.univ) (compactProd (compactInUnionR L))) (p + q)
      (topRelCohomologyCastSet hUnAB (p + q) (relCrossProdRight (compactUnion K L) α β))
    let hfAB : Set.MapsTo f (A' ∪ B') (A ∪ B) := fun _ h =>
      h.elim (fun h1 => Or.inl fun hK => h1 ⟨hK, trivial⟩) (fun h2 => Or.inr fun hL => h2 ⟨hL, trivial⟩)
    relCohomologyCast _ _ (Nat.add_comm q (p + 1))
      (cupRelRight (topSSet _) (subspaceSubcomplex _ (A' ∪ B'))
        (Mod2CapProduct.cohomologyMap (topSSetMap g) q β)
        (topRelCohomologyMap f hfAB (p + 1) δ1)) =
    relCohomologyCast _ _ (Nat.add_right_comm p q 1) δ2 := by
  intro f g A B A' B' δ1 hUnAB δ2 hfAB
  have hA' : A' = f ⁻¹' A := uCompl_compactProd_preimage (Y := Y) (compactInUnionL K)
  have hB' : B' = f ⁻¹' B := uCompl_compactProd_preimage (Y := Y) (compactInUnionR L)
  have hfAB_int : Set.MapsTo f (A' ∩ B') (A ∩ B) := fun _ h =>
    ⟨fun hK => h.1 ⟨hK, trivial⟩, fun hL => h.2 ⟨hL, trivial⟩⟩
  apply (supRelCohomologyEquiv (uCompl_isOpen ((U ∪ V) ×ˢ Set.univ) (compactProd (compactInUnionL K)))
    (uCompl_isOpen ((U ∪ V) ×ˢ Set.univ) (compactProd (compactInUnionR L))) (p + 1 + q)).injective
  have hsup_cast : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology _ (A' ∪ B') k),
      supRelCohomologyEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _) l (relCohomologyCast _ _ hk z) =
        relCohomologyCast _ _ hk (supRelCohomologyEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _) k z) := by rintro _ _ rfl _; rfl
  have hsup_cup : ∀ (b : topCohomology _ q) (z : topRelCohomology _ (A' ∪ B') (p + 1)),
      supRelCohomologyEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _) (q + (p + 1)) (cupRelRight _ _ b z) =
      cupRelRight _ _ b (supRelCohomologyEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _) (p + 1) z) := fun b z =>
    Quotient.inductionOn₂' b z fun _ _ => rfl
  have hsup_map : ∀ (z : topRelCohomology _ (A ∪ B) (p + 1)),
      supRelCohomologyEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _) (p + 1)
        (topRelCohomologyMap f hfAB (p + 1) z) =
      relCohMapSSet (topSSetMap f)
        (A₁ := subspaceSubcomplex _ A' ⊔ subspaceSubcomplex _ B') (A₂ := subspaceSubcomplex _ A ⊔ subspaceSubcomplex _ B)
        (fun _ _ h => h.elim (fun h1 => Or.inl fun _ ⟨t, ht⟩ => ht ▸ fun hK => h1 ⟨t, rfl⟩ ⟨hK, trivial⟩)
          (fun h2 => Or.inr fun _ ⟨t, ht⟩ => ht ▸ fun hL => h2 ⟨t, rfl⟩ ⟨hL, trivial⟩)) (p + 1)
        (supRelCohomologyEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _) (p + 1) z) := fun z => Quotient.inductionOn' z fun _ => rfl
  rw [hsup_cast, hsup_cast, hsup_cup, hsup_map]
  dsimp only [δ1, δ2, relCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hnat : ∀ (S₁ S₂ : Set ↥((U ∪ V) ×ˢ (Set.univ : Set Y))) (hS₁ : S₁ = f ⁻¹' A) (hS₂ : S₂ = f ⁻¹' B)
      (hM : Set.MapsTo f (S₁ ∩ S₂) (A ∩ B))
      (hSub : ∀ m (σ : (topSSet _).obj m), σ ∈ (subspaceSubcomplex _ S₁ ⊔ subspaceSubcomplex _ S₂).obj m →
        (topSSetMap f).app m σ ∈ (subspaceSubcomplex _ A ⊔ subspaceSubcomplex _ B).obj m)
      (z : topRelCohomology ↥(U ∪ V) (A ∩ B) p),
      relCohMapSSet (topSSetMap f) hSub (p + 1) (relCohDeltaSup A B p z) =
      relCohDeltaSup S₁ S₂ p (topRelCohomologyMap f hM p z) := by
    rintro _ _ rfl rfl _ _ z; exact (relCohDeltaSup_natural_preimage f A B p z).symm
  rw [hnat A' B' hA' hB' hfAB_int]
  have hcast_delta : ∀ {k l : ℕ} (hk : k = l) (w : topRelCohomology _ (A' ∩ B') k),
      relCohDeltaSup A' B' l (relCohomologyCast _ _ hk w) = relCohomologyCast _ _ (congrArg (· + 1) hk) (relCohDeltaSup A' B' k w) := by
    rintro _ _ rfl _; rfl
  have harg : topRelCohomologyCastSet hUnAB (p + q) (relCrossProdRight (compactUnion K L) α β) =
      relCohomologyCast _ _ (Nat.add_comm q p) (cupRelRight (topSSet _) (subspaceSubcomplex _ (A' ∩ B'))
        (Mod2CapProduct.cohomologyMap (topSSetMap g) q β)
        (topRelCohomologyMap f hfAB_int p (topRelCohomologyCastSet (uCompl_union_eq_inter K L) p α))) := by
    have haux : ∀ {S₁ S₂ : Set ↥((U ∪ V) ×ˢ (Set.univ : Set Y))} {T₁ T₂ : Set ↥(U ∪ V)}
        (hS : S₁ = S₂) (hT : T₁ = T₂) (h1 : Set.MapsTo f S₁ T₁) (h2 : Set.MapsTo f S₂ T₂) (w : topRelCohomology ↥(U ∪ V) T₁ p),
        topRelCohomologyCastSet hS (p + q) (relCohomologyCast _ _ (Nat.add_comm q p)
            (cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap g) q β) (topRelCohomologyMap f h1 p w))) =
        relCohomologyCast _ _ (Nat.add_comm q p) (cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap g) q β)
            (topRelCohomologyMap f h2 p (topRelCohomologyCastSet hT p w))) := by rintro _ _ _ _ rfl rfl _ _ _; rfl
    exact haux hUnAB (uCompl_union_eq_inter K L) _ hfAB_int α
  rw [harg, hcast_delta, relCohDeltaSup_cupRelRight]
  have hcc : ∀ {k l m : ℕ} (h1 : k = l) (h2 : l = m) (z : RelCohomology (topSSet _) (subspaceSubcomplex _ A' ⊔ subspaceSubcomplex _ B') k),
      relCohomologyCast _ _ h2 (relCohomologyCast _ _ h1 z) = relCohomologyCast _ _ (h1.trans h2) z := by rintro _ _ _ rfl rfl _; rfl
  rw [hcc, hcc]

/-- Compatibility of `compactCrossProd` with `mvCompactDelta`. -/
theorem compactCrossProd_mvCompactDelta [T2Space M] [LocallyCompactSpace M]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) {p q : ℕ}
    (x : CompactCohomology (U ∪ V) p) (β : topCohomology Y q) :
    compactCrossProd (U ∩ V) Y (mvCompactDelta hU hV p x) β =
      compactCohomologyCast (Nat.add_right_comm p q 1)
        (compactCohomologyCastSet (Set.inter_prod : (U ∩ V) ×ˢ (Set.univ : Set Y) = _).symm (p + q + 1)
          (mvCompactDelta (hU.prod isOpen_univ) (hV.prod isOpen_univ) (p + q)
            (compactCohomologyCastSet (Set.union_prod : (U ∪ V) ×ˢ (Set.univ : Set Y) = _) (p + q)
              (compactCrossProd (U ∪ V) Y x β)))) := by
  obtain ⟨C₀, α₀, rfl⟩ := compactCohomology_exists_of (U ∪ V) p x
  obtain ⟨K, L, hC₀⟩ := compact_union_decomp hU hV C₀
  rw [← compactCohomologyOf_res (K₂ := compactUnion K L) hC₀]
  set α := compactRes (U ∪ V) p C₀ (compactUnion K L) hC₀ α₀
  rw [mvCompactDelta_of_union, compactCrossProd_of, compactCrossProd_of]
  let P_U := U ×ˢ (Set.univ : Set Y); let P_V := V ×ˢ (Set.univ : Set Y)
  have hUn : (U ∪ V) ×ˢ (Set.univ : Set Y) = P_U ∪ P_V := Set.union_prod
  have hIn : (U ∩ V) ×ˢ (Set.univ : Set Y) = P_U ∩ P_V := Set.inter_prod
  have hKu : (compactProd (Y := Y) (compactUnion K L)).1 = (compactUnion (compactProd (Y := Y) K) (compactProd L)).1 := Set.union_prod
  have hKi : (compactInter (compactProd (Y := Y) K) (compactProd L)).1 = (compactProd (Y := Y) (compactInter K L)).1 := Set.inter_prod.symm
  rw [castSet_of_relCastCompact hUn (compactProd (compactUnion K L)) (compactUnion (compactProd K) (compactProd L)) hKu,
    mvCompactDelta_of_union,
    castSet_of_relCastCompact hIn.symm (compactInter (compactProd K) (compactProd L)) (compactProd (compactInter K L)) hKi,
    compactCohomologyCast_of]
  apply congrArg (compactCohomologyOf _ (p + 1 + q) (compactProd (compactInter K L)))
  let f := prodOpenFst (Y := Y) (U ∪ V); let g := prodOpenSnd (Y := Y) (U ∪ V)
  let A := uCompl (U ∪ V) (compactInUnionL K); let B := uCompl (U ∪ V) (compactInUnionR L)
  let A' := uCompl ((U ∪ V) ×ˢ (Set.univ : Set Y)) (compactProd (Y := Y) (compactInUnionL K))
  let B' := uCompl ((U ∪ V) ×ˢ (Set.univ : Set Y)) (compactProd (Y := Y) (compactInUnionR L))
  let hIncl : (U ∩ V) ×ˢ (Set.univ : Set Y) ⊆ (U ∪ V) ×ˢ (Set.univ : Set Y) :=
    Set.prod_mono (Set.inter_subset_left.trans Set.subset_union_left) Set.Subset.rfl
  let δ1 := relCohMVDelta (uCompl_isOpen (U ∪ V) (compactInUnionL K))
    (uCompl_isOpen (U ∪ V) (compactInUnionR L)) p (topRelCohomologyCastSet (uCompl_union_eq_inter K L) p α)
  have hUnAB : uCompl ((U ∪ V) ×ˢ Set.univ) (compactProd (compactUnion K L)) = A' ∩ B' := by
    ext ⟨⟨x, y⟩, hx, _⟩; simp [A', B', uCompl, compactProd]
  have hInAB : A' ∪ B' = uCompl ((U ∪ V) ×ˢ Set.univ) ⟨(compactProd (compactInter K L)).1,
      (compactProd (compactInter K L)).2.1, (compactProd (compactInter K L)).2.2.trans hIncl⟩ := by
    ext ⟨⟨x, y⟩, hx, _⟩; simp only [A', B', uCompl, compactProd, Set.mem_union, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_inter_iff]; tauto
  let δ2 := relCohMVDelta (uCompl_isOpen ((U ∪ V) ×ˢ Set.univ) (compactProd (compactInUnionL K)))
    (uCompl_isOpen ((U ∪ V) ×ˢ Set.univ) (compactProd (compactInUnionR L))) (p + q)
    (topRelCohomologyCastSet hUnAB (p + q) (relCrossProdRight (compactUnion K L) α β))
  have hfAB : Set.MapsTo f (A' ∪ B') (A ∪ B) := fun _ h =>
    h.elim (fun h1 => Or.inl fun hK => h1 ⟨hK, trivial⟩) (fun h2 => Or.inr fun hL => h2 ⟨hL, trivial⟩)
  have hδ_eq := relCrossProdRight_mvDelta_aux K L α β
  have hmain : relCrossProdRight (Y := Y) (compactInter K L) (mvDeltaAt hU hV K L p α) β =
      relCohomologyCast (topSSet ↥((U ∩ V) ×ˢ (Set.univ : Set Y))) _ (Nat.add_right_comm p q 1)
        (topRelCohomologyMap (openIncl hIncl) (uCompl_openIncl_mapsTo hIncl (compactProd (compactInter K L))) (p + q + 1)
          (topRelCohomologyCastSet hInAB (p + q + 1) δ2)) := by
    have hmaps : Set.MapsTo (openIncl hIncl) (uCompl _ (compactProd (compactInter K L))) (A' ∪ B') := fun x hx => by
      have hx' : x.1 ∉ (K.1 ∩ L.1) ×ˢ (Set.univ : Set Y) := hx
      by_contra hnot
      have h1 : x.1 ∈ K.1 ×ˢ (Set.univ : Set Y) := by by_contra hK; exact hnot (Or.inl hK)
      have h2 : x.1 ∈ L.1 ×ˢ (Set.univ : Set Y) := by by_contra hL; exact hnot (Or.inr hL)
      exact hx' ⟨⟨h1.1, h2.1⟩, trivial⟩
    have hpull := congrArg (topRelCohomologyMap (openIncl hIncl) hmaps (p + 1 + q)) hδ_eq
    have hmap_cast : ∀ {S₁ : Set ↥((U ∩ V) ×ˢ (Set.univ : Set Y))} {S₂ : Set ↥((U ∪ V) ×ˢ (Set.univ : Set Y))}
        (hm : Set.MapsTo (openIncl hIncl) S₁ S₂) {k l : ℕ} (hk : k = l) (z : topRelCohomology _ S₂ k),
        topRelCohomologyMap (openIncl hIncl) hm l (relCohomologyCast _ _ hk z) =
          relCohomologyCast _ _ hk (topRelCohomologyMap (openIncl hIncl) hm k z) := by rintro _ _ _ _ _ rfl _; rfl
    have hmap_castSet : ∀ {S₂ T₂ : Set ↥((U ∪ V) ×ˢ (Set.univ : Set Y))} (hST : S₂ = T₂)
        (hm1 : Set.MapsTo (openIncl hIncl) (uCompl ((U ∩ V) ×ˢ (Set.univ : Set Y)) (compactProd (compactInter K L))) S₂)
        (hm2 : Set.MapsTo (openIncl hIncl) (uCompl ((U ∩ V) ×ˢ (Set.univ : Set Y)) (compactProd (compactInter K L))) T₂)
        (k : ℕ) (z : topRelCohomology _ S₂ k),
        topRelCohomologyMap (openIncl hIncl) hm2 k (topRelCohomologyCastSet hST k z) = topRelCohomologyMap (openIncl hIncl) hm1 k z := by
      rintro _ _ rfl _ _ _ _; rfl
    have hpull' : relCohomologyCast (topSSet ↥((U ∩ V) ×ˢ (Set.univ : Set Y))) _ (Nat.add_comm q (p + 1))
          (cupRelRight _ _
            (Mod2CapProduct.cohomologyMap (topSSetMap (openIncl hIncl)) q (Mod2CapProduct.cohomologyMap (topSSetMap g) q β))
            (topRelCohomologyMap (openIncl hIncl) hmaps (p + 1) (topRelCohomologyMap f hfAB (p + 1) δ1))) =
        relCohomologyCast (topSSet ↥((U ∩ V) ×ˢ (Set.univ : Set Y))) _ (Nat.add_right_comm p q 1)
          (topRelCohomologyMap (openIncl hIncl) hmaps (p + q + 1) δ2) :=
      (congrArg (relCohomologyCast _ _ (Nat.add_comm q (p + 1)))
        (ThomCohomology.topRelCohomologyMap_cupRelRight (f := openIncl hIncl) (hAB := hmaps)
          (Mod2CapProduct.cohomologyMap (topSSetMap g) q β) (topRelCohomologyMap f hfAB (p + 1) δ1)).symm).trans <|
      ((hmap_cast hmaps (Nat.add_comm q (p + 1)) _).symm).trans <|
      hpull.trans (hmap_cast hmaps (Nat.add_right_comm p q 1) δ2)
    have hEqR : topRelCohomologyMap (openIncl hIncl) (uCompl_openIncl_mapsTo hIncl (compactProd (compactInter K L))) (p + q + 1)
        (topRelCohomologyCastSet hInAB (p + q + 1) δ2) = topRelCohomologyMap (openIncl hIncl) hmaps (p + q + 1) δ2 :=
      hmap_castSet hInAB hmaps (uCompl_openIncl_mapsTo hIncl (compactProd (compactInter K L))) (p + q + 1) δ2
    refine Eq.trans ?_ (hpull'.trans (congrArg (relCohomologyCast _ _ (Nat.add_right_comm p q 1)) hEqR.symm))
    dsimp only [relCrossProdRight, mvDeltaAt, openInclRelCohomologyEquiv_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    congr 1; apply congrArg₂ (fun a b => cupRelRight _ _ a b)
    · refine Quotient.inductionOn' β fun _ => congrArg (cohomologyMk _ q) (Subtype.ext rfl)
    · have haux2 : ∀ {T₁ T₂ : Set ↥(U ∪ V)} (hT : T₁ = T₂)
          (hm1 : Set.MapsTo (openIncl (Set.inter_subset_left.trans Set.subset_union_left)) (uCompl (U ∩ V) (compactInter K L)) T₁)
          (hm2 : Set.MapsTo (openIncl (Set.inter_subset_left.trans Set.subset_union_left)) (uCompl (U ∩ V) (compactInter K L)) T₂)
          (w : topRelCohomology ↥(U ∪ V) T₁ (p + 1)),
          topRelCohomologyMap (openIncl _) hm2 (p + 1) (topRelCohomologyCastSet hT (p + 1) w) = topRelCohomologyMap (openIncl _) hm1 (p + 1) w := by
        rintro _ _ rfl _ _ _; rfl
      have hm1 : Set.MapsTo (openIncl (Set.inter_subset_left.trans Set.subset_union_left))
          (uCompl (U ∩ V) (compactInter K L)) (uCompl (U ∪ V) (compactInUnionL K) ∪ uCompl (U ∪ V) (compactInUnionR L)) :=
        fun x hx => by
          by_contra hnot; exact hx ⟨by by_contra hK; exact hnot (Or.inl hK), by by_contra hL; exact hnot (Or.inr hL)⟩
      rw [openInclRelCohomologyEquiv_apply, haux2 (uCompl_inter_eq_union K L).symm hm1 _ δ1]
      exact Quotient.inductionOn' δ1 fun a => congrArg (relCohomologyMk _ _ (p + 1))
        (Subtype.ext (funext fun σ => congrArg a.1 (((TopCat.of ↥(U ∪ V)).toSSetObjEquiv _).injective (by ext t; rfl))))
  rw [hmain]; congr 1
  dsimp only [mvDeltaAt, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [openInclRelCohomologyEquiv_apply]
  have hFinal : ∀ (Wu Wi : Set (M × Y)) (hWu : (U ∪ V) ×ˢ (Set.univ : Set Y) = Wu)
      (hWi : (U ∩ V) ×ˢ (Set.univ : Set Y) = Wi) (hI' : Wi ⊆ Wu)
      (Su : CompactIn Wu) (hSu : (compactProd (Y := Y) (compactUnion K L)).1 = Su.1)
      (Si : CompactIn Wi) (hSi : Si.1 = (compactProd (Y := Y) (compactInter K L)).1)
      (Ku Lu : CompactIn Wu) (hKu1 : Ku.1 = (compactProd (Y := Y) (compactInUnionL (V := V) K)).1)
      (hLu1 : Lu.1 = (compactProd (Y := Y) (compactInUnionR (U := U) L)).1)
      (hS_eq : uCompl Wu Su = uCompl Wu Ku ∩ uCompl Wu Lu)
      (hI_eq : uCompl Wu Ku ∪ uCompl Wu Lu = uCompl Wu ⟨Si.1, Si.2.1, Si.2.2.trans hI'⟩)
      (w : topRelCohomology ↥((U ∪ V) ×ˢ (Set.univ : Set Y)) (uCompl _ (compactProd (compactUnion K L))) (p + q)),
      topRelCohomologyMap (openIncl hIncl) (uCompl_openIncl_mapsTo hIncl (compactProd (compactInter K L))) (p + q + 1)
          (topRelCohomologyCastSet hInAB (p + q + 1)
            (relCohMVDelta (uCompl_isOpen _ (compactProd (compactInUnionL K))) (uCompl_isOpen _ (compactProd (compactInUnionR L))) (p + q)
              (topRelCohomologyCastSet hUnAB (p + q) w))) =
        relCastCompact hWi.symm Si (compactProd (compactInter K L)) hSi (p + q + 1)
          (topRelCohomologyMap (openIncl hI') (uCompl_openIncl_mapsTo hI' Si) (p + q + 1)
            (topRelCohomologyCastSet hI_eq (p + q + 1)
              (relCohMVDelta (uCompl_isOpen Wu Ku) (uCompl_isOpen Wu Lu) (p + q)
                (topRelCohomologyCastSet hS_eq (p + q) (relCastCompact hWu (compactProd (compactUnion K L)) Su hSu (p + q) w))))) := by
    rintro _ _ rfl rfl _ Su hSu Si hSi Ku Lu hKu1 hLu1 _ _ _
    cases Subtype.ext hSu; cases Subtype.ext hSi; cases Subtype.ext hKu1; cases Subtype.ext hLu1; rfl
  exact hFinal (P_U ∪ P_V) (P_U ∩ P_V) hUn hIn (Set.inter_subset_left.trans Set.subset_union_left)
    (compactUnion (compactProd K) (compactProd L)) hKu (compactInter (compactProd K) (compactProd L)) hKi
    (compactInUnionL (compactProd K)) (compactInUnionR (compactProd L)) rfl rfl
    (uCompl_union_eq_inter (compactProd K) (compactProd L))
    (uCompl_inter_eq_union (compactProd K) (compactProd L)).symm
    (relCrossProdRight (compactUnion K L) α β)

end DeltaCompatibility

end

end SymmetryPhysics.Topology.GeometricBordism.Kunneth
