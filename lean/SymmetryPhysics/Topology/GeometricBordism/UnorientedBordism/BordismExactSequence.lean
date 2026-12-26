/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.RelativeBordism

/-!
# Pair Long Exact Sequence for Smooth Unoriented Bordism

Constructs the three homomorphisms of the smooth unoriented bordism pair long exact sequence
for any topological pair `(X, A)`:

- `bordismInclMap n X A : 𝔑_n(A) →+ 𝔑_n(X)` (pushforward along `A ↪ X`),
- `bordismQuotMap n X A : 𝔑_n(X) →+ 𝔑_n(X, A)` (viewing closed manifolds in `X` as relative
  manifolds with empty boundary),
- `bordismBoundaryMap n X A : 𝔑_{n+1}(X, A) →+ 𝔑_n(A)` (`[(M, f)] ↦ [(∂M, f|_{∂M})]`),

and proves exactness at every position (`bordism_pair_les_exact`), naturality under pair maps,
and non-vacuous sanity checks on `(PUnit, ∅)` and `(X, Set.univ)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

open RelBordismAux

/-! ### 1. The Three Homomorphisms of a Pair `(X, A)` -/

section PairHomomorphisms

variable (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X)

/-- Inclusion homomorphism `i_* : 𝔑_n(A) →+ 𝔑_n(X)` induced by `Subtype.val : A ↪ X`. -/
def bordismInclMap : UnorientedBordismGroup n (↥A) →+ UnorientedBordismGroup n X :=
  UnorientedBordismGroup.map n ⟨Subtype.val, continuous_subtype_val⟩

/-- Quotient homomorphism `j_* : 𝔑_n(X) →+ 𝔑_n(X, A)` viewing a closed `n`-manifold in `X`
as a relative `n`-manifold with empty boundary. -/
def bordismQuotMap : UnorientedBordismGroup n X →+ UnorientedRelBordismGroup n X A :=
  (relBordismMap n (ContinuousMap.id X) (empty_subset A)).comp
    (relBordismEmptyEquiv n X).symm.toAddMonoidHom

/-- View a closed `(d + 1)`-manifold in `X` as a relative singular `(d + 1)`-manifold in `(X, A)`. -/
abbrev closedAsRel {d : ℕ} {X : Type} [TopologicalSpace X] (A : Set X)
    (s : HausdorffSingularManifold.{0} X ∞ (𝓡 (d + 1))) : RelSingularManifoldPos d X A where
  M := ClosedAsHalf d s.M
  f := fun p ↦ s.f p.val
  hf := s.hf.comp ClosedAsHalf.toHomeomorph.continuous
  mapsTo_bdy := by rw [ClosedAsHalf.boundary_eq_empty]; exact mapsTo_empty _ _

lemma bordismQuotMap_zero_mk {X : Type} [TopologicalSpace X] (A : Set X)
    (s : HausdorffSingularManifold.{0} X ∞ (𝓡 0)) :
    bordismQuotMap 0 X A (UnorientedBordismGroupK.mk s) = UnorientedRelBordismGroup.mk (n := 0) (A := A) s := by
  have hsymm : (relBordismEmptyEquiv 0 X).symm (UnorientedBordismGroupK.mk s) = UnorientedRelBordismGroup.mk (n := 0) (A := ∅) s := by
    apply (relBordismEmptyEquiv 0 X).injective
    rw [AddEquiv.apply_symm_apply]; rfl
  change relBordismMap 0 (ContinuousMap.id X) (empty_subset A) ((relBordismEmptyEquiv 0 X).symm (UnorientedBordismGroupK.mk s)) = _
  rw [hsymm]
  refine Quotient.sound ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), ?_⟩
  have h1 : (UnorientedBordismGroupK.mk (s.map (ContinuousMap.id X).continuous) : UnorientedBordismGroup 0 X) =
      UnorientedBordismGroupK.mk s :=
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) s.M ∞) (fun _ ↦ rfl)⟩
  change UnorientedBordismGroupK.mk (s.map (ContinuousMap.id X).continuous) + UnorientedBordismGroupK.mk s = _
  rw [h1, UnorientedBordismGroupK.add_self_eq_zero]
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) PEmpty ∞) (fun e ↦ e.elim)⟩

lemma bordismQuotMap_succ_mk {d : ℕ} {X : Type} [TopologicalSpace X] (A : Set X)
    (s : HausdorffSingularManifold.{0} X ∞ (𝓡 (d + 1))) :
    bordismQuotMap (d + 1) X A (UnorientedBordismGroupK.mk s) =
      UnorientedRelBordismGroup.mk (n := d + 1) (A := A) (closedAsRel A s) := by
  have hsymm : (relBordismEmptyEquiv (d + 1) X).symm (UnorientedBordismGroupK.mk s) =
      UnorientedRelBordismGroup.mk (n := d + 1) (A := ∅) (closedAsRel ∅ s) := by
    apply (relBordismEmptyEquiv (d + 1) X).injective
    rw [AddEquiv.apply_symm_apply]
    have hEq : relBordismEmptyEquiv (d + 1) X (UnorientedRelBordismGroup.mk (n := d + 1) (A := ∅) (closedAsRel ∅ s)) =
        UnorientedBordismGroupK.mk s :=
      Quotient.sound ⟨SmoothBordism.ofDiffeomorph (ClosedAsHalf.equivSelf (d := d) (M := s.M)) (fun _ ↦ rfl)⟩
    exact hEq.symm
  change relBordismMap (d + 1) (ContinuousMap.id X) (empty_subset A)
    ((relBordismEmptyEquiv (d + 1) X).symm (UnorientedBordismGroupK.mk s)) = _
  rw [hsymm]
  exact Quotient.sound (relBordantPos_of_diffeo (Diffeomorph.refl _ (ClosedAsHalf d s.M) ∞) (fun _ ↦ rfl))

private def bdySumDiffeo {d : ℕ} {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂] :
    Diffeomorph (𝓡 d) (𝓡 d)
      (↥(((𝓡 d).prod (𝓡∂ 1)).boundary (M₁ ⊕ M₂)))
      (↥(((𝓡 d).prod (𝓡∂ 1)).boundary M₁) ⊕ ↥(((𝓡 d).prod (𝓡∂ 1)).boundary M₂)) ∞ := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  have hmem₁ : ∀ p : M₁, Sum.inl p ∈ J.boundary (M₁ ⊕ M₂) ↔ p ∈ J.boundary M₁ := fun p ↦ by
    rw [ModelWithCorners.boundary_disjointUnion]; simp
  have hmem₂ : ∀ q : M₂, Sum.inr q ∈ J.boundary (M₁ ⊕ M₂) ↔ q ∈ J.boundary M₂ := fun q ↦ by
    rw [ModelWithCorners.boundary_disjointUnion]; simp
  let toF : ↥(J.boundary (M₁ ⊕ M₂)) → ↥(J.boundary M₁) ⊕ ↥(J.boundary M₂) := fun
    | ⟨.inl p, hp⟩ => .inl ⟨p, (hmem₁ p).mp hp⟩
    | ⟨.inr q, hq⟩ => .inr ⟨q, (hmem₂ q).mp hq⟩
  let invF : ↥(J.boundary M₁) ⊕ ↥(J.boundary M₂) → ↥(J.boundary (M₁ ⊕ M₂)) :=
    Sum.elim (fun p ↦ ⟨.inl p.1, (hmem₁ p.1).mpr p.2⟩) (fun q ↦ ⟨.inr q.1, (hmem₂ q.1).mpr q.2⟩)
  refine ⟨⟨toF, invF, fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl, fun | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl⟩, ?_, ?_⟩
  · intro ⟨z, hz⟩
    cases z with
    | inl p =>
      let U : Opens (↥(J.boundary (M₁ ⊕ M₂))) := ⟨Subtype.val ⁻¹' Set.range Sum.inl, isOpen_range_inl.preimage continuous_subtype_val⟩
      rw [← contMDiffAt_subtype_iff (U := U) (x := ⟨⟨.inl p, hz⟩, ⟨p, rfl⟩⟩)]
      let g : U → ↥(J.boundary M₁) := fun x ↦
        ⟨Sum.elim id (fun _ ↦ p) x.1.1, by rcases x.2 with ⟨a, ha⟩; change Sum.elim id (fun _ ↦ p) x.1.1 ∈ _; rw [← ha]; exact (hmem₁ a).mp (ha ▸ x.1.2)⟩
      have hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g :=
        contMDiff_mk_boundary.mpr (((contMDiff_id.sumElim contMDiff_const).comp contMDiff_boundary_val).comp contMDiff_subtype_val)
      refine (ContMDiff.inl.comp hg).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨⟨w, hw⟩, hx⟩ ↦ ?_)
      cases w with
      | inl a => rfl
      | inr b => rcases hx with ⟨a, ha⟩; cases ha
    | inr q =>
      let U : Opens (↥(J.boundary (M₁ ⊕ M₂))) := ⟨Subtype.val ⁻¹' Set.range Sum.inr, isOpen_range_inr.preimage continuous_subtype_val⟩
      rw [← contMDiffAt_subtype_iff (U := U) (x := ⟨⟨.inr q, hz⟩, ⟨q, rfl⟩⟩)]
      let g : U → ↥(J.boundary M₂) := fun x ↦
        ⟨Sum.elim (fun _ ↦ q) id x.1.1, by rcases x.2 with ⟨b, hb⟩; change Sum.elim (fun _ ↦ q) id x.1.1 ∈ _; rw [← hb]; exact (hmem₂ b).mp (hb ▸ x.1.2)⟩
      have hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g :=
        contMDiff_mk_boundary.mpr (((contMDiff_const.sumElim contMDiff_id).comp contMDiff_boundary_val).comp contMDiff_subtype_val)
      refine (ContMDiff.inr.comp hg).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨⟨w, hw⟩, hx⟩ ↦ ?_)
      cases w with
      | inl a => rcases hx with ⟨b, hb⟩; cases hb
      | inr b => rfl
  · exact contMDiff_mk_boundary.mpr
      (((ContMDiff.inl.comp contMDiff_boundary_val).sumElim (ContMDiff.inr.comp contMDiff_boundary_val)).congr
        fun | .inl _ => rfl | .inr _ => rfl)

/-- Connecting (boundary) homomorphism `∂ : 𝔑_{n+1}(X, A) →+ 𝔑_n(A)` sending `[(M, f)]` to
`[(∂M, f|_{∂M})]`. -/
def bordismBoundaryMap :
    UnorientedRelBordismGroup (n + 1) X A →+ UnorientedBordismGroup n (↥A) where
  toFun := Quotient.lift (fun s ↦ UnorientedBordismGroupK.mk s.bdySingularManifold) fun s₁ s₂ h ↦ by
    rcases h with ⟨V, _, _, _, _, _, g, hg, c₁, c₂, cV, h₁, h₂, hV, hag₁, hag₂, _⟩
    refine Quotient.sound ⟨{
      W := V, F := g, hF := hg
      leftCollar := cV.splitSumLeft, rightCollar := cV.splitSumRight
      disjoint_collars := cV.disjoint_splitSum
      boundary_eq := by
        rw [← hV]; ext v; constructor
        · rintro ⟨q | q, rfl⟩; exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]
        · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩); exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
      left_compat := fun q ↦ Subtype.ext (by
        change (g (cV.bdy (.inl q))).1 = s₁.f q.1; rw [← h₁ q, hag₁ q])
      right_compat := fun q ↦ Subtype.ext (by
        change (g (cV.bdy (.inr q))).1 = s₂.f q.1; rw [← h₂ q, hag₂ q]) }⟩
  map_zero' := by
    have : IsEmpty (RelSingularManifoldPos.bdySingularManifold (UnorientedRelBordismGroup.emptyRel (n + 1) X A)).M :=
      ⟨fun q ↦ q.1.elim⟩
    exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph
      { toEquiv := Equiv.equivOfIsEmpty _ PEmpty
        contMDiff_toFun := fun q ↦ q.1.elim, contMDiff_invFun := fun e ↦ e.elim } (fun q ↦ q.1.elim)⟩
  map_add' x y := Quotient.inductionOn₂' x y fun s₁ s₂ ↦ Quotient.sound ⟨SmoothBordism.ofDiffeomorph
    (bdySumDiffeo (M₁ := s₁.M) (M₂ := s₂.M)) (fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl)⟩

end PairHomomorphisms

/-! ### 2. Exactness at All Three Positions of the Pair Long Exact Sequence -/

section Exactness

variable (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X)

private def emptyBdyLift {d : ℕ} {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    (h₁ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₁ = ∅) (h₂ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₂ = ∅)
    (φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) M₁ M₂ ∞) :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1)) (EmptyBdyClosed d M₁ h₁) (EmptyBdyClosed d M₂ h₂) ∞ where
  toEquiv := { toFun := fun p ↦ ⟨φ p.val⟩, invFun := fun r ↦ ⟨φ.symm r.val⟩
               left_inv := fun _ ↦ EmptyBdyClosed.ext (φ.symm_apply_apply _)
               right_inv := fun _ ↦ EmptyBdyClosed.ext (φ.apply_symm_apply _) }
  contMDiff_toFun := EmptyBdyClosed.contMDiff_to_iff.mpr
    (φ.contMDiff.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1)))))
  contMDiff_invFun := EmptyBdyClosed.contMDiff_to_iff.mpr
    (φ.symm.contMDiff.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1)))))

private def emptyBdySum {d : ℕ} {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    (h₁ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₁ = ∅) (h₂ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₂ = ∅)
    (h₁₂ : ((𝓡 d).prod (𝓡∂ 1)).boundary (M₁ ⊕ M₂) = ∅) :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1))
      (EmptyBdyClosed d (M₁ ⊕ M₂) h₁₂) (EmptyBdyClosed d M₁ h₁ ⊕ EmptyBdyClosed d M₂ h₂) ∞ where
  toEquiv :=
    { toFun := Sum.elim (Sum.inl ∘ EmptyBdyClosed.mk) (Sum.inr ∘ EmptyBdyClosed.mk) ∘ EmptyBdyClosed.val
      invFun := EmptyBdyClosed.mk ∘ Sum.elim (Sum.inl ∘ EmptyBdyClosed.val) (Sum.inr ∘ EmptyBdyClosed.val)
      left_inv := fun | ⟨.inl _⟩ => rfl | ⟨.inr _⟩ => rfl
      right_inv := fun | .inl ⟨_⟩ => rfl | .inr ⟨_⟩ => rfl }
  contMDiff_toFun := EmptyBdyClosed.contMDiff_from_iff.mpr
    ((ContMDiff.inl.comp (EmptyBdyClosed.contMDiff_to_iff.mpr contMDiff_id)).sumElim
      (ContMDiff.inr.comp (EmptyBdyClosed.contMDiff_to_iff.mpr contMDiff_id)))
  contMDiff_invFun := EmptyBdyClosed.contMDiff_to_iff.mpr
    ((ContMDiff.inl.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1))))).sumElim
      (ContMDiff.inr.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1))))))

lemma bordismQuotMap_comp_inclMap :
    (bordismQuotMap n X A).comp (bordismInclMap n X A) = 0 := by
  have hfac : (bordismQuotMap n X A).comp (bordismInclMap n X A) =
      (relBordismMap n ⟨Subtype.val, continuous_subtype_val⟩ (fun a _ ↦ a.2)).comp
        (bordismQuotMap n (↥A) Set.univ) := by
    ext x; refine Quotient.inductionOn' x fun s ↦ ?_
    cases n with
    | zero =>
      change bordismQuotMap 0 X A (UnorientedBordismGroupK.mk (s.map continuous_subtype_val)) =
        relBordismMap 0 ⟨Subtype.val, continuous_subtype_val⟩ (fun a _ ↦ a.2)
          (bordismQuotMap 0 (↥A) Set.univ (UnorientedBordismGroupK.mk s))
      rw [bordismQuotMap_zero_mk, bordismQuotMap_zero_mk]; rfl
    | succ d =>
      change bordismQuotMap (d + 1) X A (UnorientedBordismGroupK.mk (s.map continuous_subtype_val)) =
        relBordismMap (d + 1) ⟨Subtype.val, continuous_subtype_val⟩ (fun a _ ↦ a.2)
          (bordismQuotMap (d + 1) (↥A) Set.univ (UnorientedBordismGroupK.mk s))
      rw [bordismQuotMap_succ_mk, bordismQuotMap_succ_mk]
      exact Quotient.sound (relBordantPos_of_diffeo (Diffeomorph.refl _ (ClosedAsHalf d s.M) ∞) (fun _ ↦ rfl))
  rw [hfac]; ext x
  have hsub : Subsingleton (UnorientedRelBordismGroup n (↥A) Set.univ) := subsingleton_relBordism_univ n (↥A)
  change relBordismMap n _ _ (bordismQuotMap n (↥A) Set.univ x) = 0
  rw [hsub.elim (bordismQuotMap n (↥A) Set.univ x) 0, map_zero]

/-- Exactness at `𝔑_n(X)`: `im(i_*) = ker(j_*)`. -/
theorem exact_at_absolute :
    Set.range (bordismInclMap n X A) = (bordismQuotMap n X A).ker := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    exact congrFun (congrArg DFunLike.coe (bordismQuotMap_comp_inclMap n X A)) x
  · intro hy
    refine Quotient.inductionOn' y (fun s hs ↦ ?_) hy
    cases n with
    | zero =>
      have hEq : UnorientedRelBordismGroup.mk (n := 0) (A := A) s = 0 := by
        rw [← bordismQuotMap_zero_mk A s]; exact hs
      rcases Quotient.exact hEq with ⟨V, hV⟩
      refine ⟨UnorientedBordismGroupK.mk V, ?_⟩
      change (UnorientedBordismGroupK.mk (V.map continuous_subtype_val) : UnorientedBordismGroup 0 X) = UnorientedBordismGroupK.mk s
      rw [← hV]; change UnorientedBordismGroupK.mk s + 0 = UnorientedBordismGroupK.mk s; rw [add_zero]
    | succ d =>
      have hEq : UnorientedRelBordismGroup.mk (n := d + 1) (A := A) (closedAsRel A s) = 0 := by
        rw [← bordismQuotMap_succ_mk A s]; exact hs
      rcases Quotient.exact hEq with ⟨V, _, _, _, _, _, g, hg, c₁, c₂, cV, h₁, h₂, hV, _, _, hzero⟩
      have h1e : IsEmpty (↥(((𝓡 d).prod (𝓡∂ 1)).boundary (ClosedAsHalf d s.M))) :=
        ⟨fun q ↦ by rw [ClosedAsHalf.boundary_eq_empty] at q; exact q.2⟩
      have h2e : IsEmpty (↥(((𝓡 d).prod (𝓡∂ 1)).boundary PEmpty)) := ⟨fun q ↦ q.1.elim⟩
      have hVbdy : ((𝓡 d).prod (𝓡∂ 1)).boundary V = ∅ := by
        rw [← hV]; ext v; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
        rintro (q | q); exact (h1e.false q).elim; exact (h2e.false q).elim
      have hSumBdy : ((𝓡 d).prod (𝓡∂ 1)).boundary (ClosedAsHalf d s.M ⊕ V) = ∅ := by
        rw [ModelWithCorners.boundary_disjointUnion, ClosedAsHalf.boundary_eq_empty, hVbdy]; simp
      let sV : HausdorffSingularManifold.{0} (↥A) ∞ (𝓡 (d + 1)) :=
        { M := EmptyBdyClosed d V hVbdy, f := fun p ↦ g p.val, hf := hg.comp EmptyBdyClosed.toHomeomorph.continuous }
      refine ⟨UnorientedBordismGroupK.mk sV, ?_⟩
      have hsum : (UnorientedBordismGroupK.mk s : UnorientedBordismGroup (d + 1) X) +
          UnorientedBordismGroupK.mk (sV.map continuous_subtype_val) = 0 := by
        rw [← hzero]
        let D := fullGluingData (c₁.sum c₂) cV
          (range_sum_bdy_eq c₁ c₂ (by ext p; simp [h₁, ClosedAsHalf.boundary_eq_empty]) (by ext e; exact e.elim)) hV
        let φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (ClosedAsHalf d s.M ⊕ V) D.GluedManifold ∞ :=
          { toEquiv :=
              { toFun := Sum.elim (fun p ↦ D.ι₁ (.inl p)) D.ι₂
                invFun := D.liftMap (Sum.elim Sum.inl (fun e ↦ e.elim)) Sum.inr
                  (fun | .inl q => (h1e.false q).elim | .inr q => (h2e.false q).elim)
                left_inv := fun | .inl _ => rfl | .inr _ => rfl
                right_inv := fun z ↦ Quotient.inductionOn' z fun | .inl (.inl _) => rfl | .inl (.inr e) => e.elim | .inr _ => rfl }
            contMDiff_toFun := ContMDiff.sumElim
              (fun p ↦ (contMDiffAt_ι₁ D (fun ⟨q, _⟩ ↦ by rcases q with q | q; exact h1e.false q; exact h2e.false q)).comp p ContMDiff.inl.contMDiffAt)
              (fun v ↦ contMDiffAt_ι₂ D (fun ⟨q, _⟩ ↦ by rcases q with q | q; exact h1e.false q; exact h2e.false q))
            contMDiff_invFun := fun z ↦ by
              rcases Quotient.exists_rep z with ⟨(p | e) | v, rfl⟩
              · exact contMDiffAt_of_comp_ι₁ D (fun ⟨q, _⟩ ↦ by rcases q with q | q; exact h1e.false q; exact h2e.false q)
                  (ContMDiff.inl.sumElim (fun e ↦ e.elim)).contMDiffAt
              · exact e.elim
              · exact contMDiffAt_of_comp_ι₂ D (fun ⟨q, _⟩ ↦ by rcases q with q | q; exact h1e.false q; exact h2e.false q)
                  ContMDiff.inr.contMDiffAt }
        let ψ := (diffeoSumCongr (ClosedAsHalf.equivSelf (d := d) (M := s.M)).symm
            (Diffeomorph.refl (𝓡 (d + 1)) (EmptyBdyClosed d V hVbdy) ∞)).trans
          ((emptyBdySum ClosedAsHalf.boundary_eq_empty hVbdy hSumBdy).symm.trans
            (emptyBdyLift hSumBdy (boundary_fullGluingData _ _ _ _) φ))
        exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph ψ fun | .inl _ => rfl | .inr ⟨_⟩ => rfl⟩
      calc UnorientedBordismGroup.map (d + 1) ⟨Subtype.val, continuous_subtype_val⟩ (UnorientedBordismGroupK.mk sV) =
            0 + UnorientedBordismGroupK.mk (sV.map continuous_subtype_val) := (zero_add _).symm
        _ = (UnorientedBordismGroupK.mk s + UnorientedBordismGroupK.mk s) + UnorientedBordismGroupK.mk (sV.map continuous_subtype_val) := by
            rw [UnorientedBordismGroupK.add_self_eq_zero]
        _ = UnorientedBordismGroupK.mk s := by rw [add_assoc, hsum, add_zero]

lemma bordismBoundaryMap_comp_quotMap :
    (bordismBoundaryMap n X A).comp (bordismQuotMap (n + 1) X A) = 0 := by
  ext x; refine Quotient.inductionOn' x fun s ↦ ?_
  change bordismBoundaryMap n X A (bordismQuotMap (n + 1) X A (UnorientedBordismGroupK.mk s)) = 0
  rw [bordismQuotMap_succ_mk]
  have : IsEmpty (closedAsRel A s).bdySingularManifold.M :=
    ⟨fun ⟨_, hp⟩ ↦ by rw [ClosedAsHalf.boundary_eq_empty] at hp; exact hp⟩
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph
    { toEquiv := Equiv.equivOfIsEmpty _ PEmpty
      contMDiff_toFun := fun q ↦ False.elim (IsEmpty.false q), contMDiff_invFun := fun e ↦ e.elim }
    (fun q ↦ False.elim (IsEmpty.false q))⟩

/-- Exactness at `𝔑_{n+1}(X, A)`: `im(j_*) = ker(∂)`. -/
theorem exact_at_relative :
    Set.range (bordismQuotMap (n + 1) X A) = (bordismBoundaryMap n X A).ker := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    exact congrFun (congrArg DFunLike.coe (bordismBoundaryMap_comp_quotMap n X A)) x
  · intro hy
    refine Quotient.inductionOn' y (fun s hs ↦ ?_) hy
    obtain ⟨B⟩ := Quotient.exact hs
    obtain ⟨cM, hcM⟩ := exists_boundaryCollar_of_compact (d := n) (W := s.M)
    let cB : BoundaryCollar (𝓡 n) ∞ (↥(((𝓡 n).prod (𝓡∂ 1)).boundary s.M)) B.W := B.leftCollar
    have hMr : Set.range cM.bdy = ((𝓡 n).prod (𝓡∂ 1)).boundary s.M := by ext p; simp [hcM]
    have hBr : Set.range cB.bdy = ((𝓡 n).prod (𝓡∂ 1)).boundary B.W := by
      ext w; rw [B.boundary_eq]; simp only [mem_union, mem_range]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨e, _⟩ ↦ e.elim⟩
    have hag : ∀ q, s.f (cM.bdy q) = (B.F (cB.bdy q)).1 := fun q ↦ by
      rw [hcM]; exact (congrArg Subtype.val (B.left_compat q)).symm
    let Z := gluedClosedSingularManifold cM cB hMr hBr s.f (Subtype.val ∘ B.F) s.hf
      (continuous_subtype_val.comp B.hF) hag
    refine ⟨UnorientedBordismGroupK.mk Z, ?_⟩
    rw [bordismQuotMap_succ_mk]
    refine Quotient.sound ?_
    let φE := (Diffeomorph.sumComm (I := 𝓡 n) (M := PEmpty) (M' := ↥(((𝓡 n).prod (𝓡∂ 1)).boundary s.M)) (n := ∞)).trans
      (Diffeomorph.sumEmpty (I := 𝓡 n) (M := ↥(((𝓡 n).prod (𝓡∂ 1)).boundary s.M)) (M' := PEmpty) (n := ∞))
    have hZEr : Set.range (BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty) (W := ClosedAsHalf n Z.M)).bdy =
        ((𝓡 n).prod (𝓡∂ 1)).boundary (ClosedAsHalf n Z.M) := by
      rw [ClosedAsHalf.boundary_eq_empty]; ext p; simp
    have hBVr : Set.range (cB.preComp φE).bdy = ((𝓡 n).prod (𝓡∂ 1)).boundary B.W :=
      (range_preComp_bdy cB φE).trans hBr
    refine relBordantPos_mk (N₁ := PEmpty) (N₂ := ↥(((𝓡 n).prod (𝓡∂ 1)).boundary s.M)) (V := B.W)
      B.F B.hF (BoundaryCollar.empty (I := 𝓡 n) (k := ∞)) cM (cB.preComp φE)
      hZEr hMr hBVr (fun e ↦ e.elim) (fun q ↦ hag q) ?_
    let fZ : ClosedAsHalf n Z.M → X := fun p ↦ Z.f p.val
    have hfZ : Continuous fZ := Z.hf.comp ClosedAsHalf.toHomeomorph.continuous
    let cEZ := BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty) (W := ClosedAsHalf n Z.M)
    have hsplit : (gluedClosedClass (cEZ.sum cM) (cB.preComp φE) (range_sum_bdy_eq cEZ cM hZEr hMr) hBVr
        (Sum.elim fZ s.f) (Subtype.val ∘ B.F) (hfZ.sumElim s.hf) (continuous_subtype_val.comp B.hF)
        (fun | .inl e => e.elim | .inr q => hag q) : UnorientedBordismGroup (n + 1) X) =
      UnorientedBordismGroupK.mk Z + UnorientedBordismGroupK.mk Z := by
      have hstep := gluedClosedClass_sum cEZ (BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty) (W := PEmpty))
        hZEr (by ext e; exact e.elim) cM cB hMr hBr
        (range_sum_bdy_eq cEZ cM hZEr hMr) (range_sum_bdy_eq _ cB (by ext e; exact e.elim) hBr)
        fZ PEmpty.elim hfZ continuous_of_discreteTopology (fun e ↦ e.elim)
        s.f (Subtype.val ∘ B.F) s.hf (continuous_subtype_val.comp B.hF) hag
      have hrepar : gluedClosedClass (cEZ.sum cM) (cB.preComp φE) (range_sum_bdy_eq cEZ cM hZEr hMr) hBVr
          (Sum.elim fZ s.f) (Subtype.val ∘ B.F) (hfZ.sumElim s.hf) (continuous_subtype_val.comp B.hF)
          (fun | .inl e => e.elim | .inr q => hag q) =
        gluedClosedClass (cEZ.sum cM) ((BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty) (W := PEmpty)).sum cB)
          (range_sum_bdy_eq cEZ cM hZEr hMr) (range_sum_bdy_eq _ cB (by ext e; exact e.elim) hBr)
          (Sum.elim fZ s.f) (Sum.elim PEmpty.elim (Subtype.val ∘ B.F))
          (hfZ.sumElim s.hf) (continuous_of_discreteTopology.sumElim (continuous_subtype_val.comp B.hF))
          (fun | .inl e => e.elim | .inr q => hag q) :=
        (gluedClosedClass_symm (cEZ.sum cM) (cB.preComp φE) (range_sum_bdy_eq cEZ cM hZEr hMr) hBVr
          (Sum.elim fZ s.f) (Subtype.val ∘ B.F) (hfZ.sumElim s.hf) (continuous_subtype_val.comp B.hF)
          (fun | .inl e => e.elim | .inr q => hag q)).trans
        ((gluedClosedClass_reparam_left (Diffeomorph.refl _ _ _)
          ((Diffeomorph.sumComm (I := (𝓡 n).prod (𝓡∂ 1)) (M := PEmpty) (M' := B.W) (n := ∞)).trans
            (Diffeomorph.sumEmpty (I := (𝓡 n).prod (𝓡∂ 1)) (M := B.W) (M' := PEmpty) (n := ∞))).symm
          (cB.preComp φE) (cEZ.sum cM) hBVr (range_sum_bdy_eq cEZ cM hZEr hMr)
          ((BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty) (W := PEmpty)).sum cB) (cEZ.sum cM)
          (range_sum_bdy_eq (BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty) (W := PEmpty)) cB
            (by ext e; exact e.elim) hBr) (range_sum_bdy_eq cEZ cM hZEr hMr)
          (fun | .inl e => e.elim | .inr _ => rfl) (fun _ ↦ rfl)
          (Subtype.val ∘ B.F) (Sum.elim PEmpty.elim (Subtype.val ∘ B.F)) (Sum.elim fZ s.f)
          (continuous_subtype_val.comp B.hF) (continuous_of_discreteTopology.sumElim (continuous_subtype_val.comp B.hF))
          (hfZ.sumElim s.hf)
          (fun | .inl e => e.elim | .inr q => (hag q).symm) (fun | .inl e => e.elim | .inr q => (hag q).symm)
          (fun _ ↦ rfl)).trans (gluedClosedClass_symm _ (cEZ.sum cM) _ _ _ _ _ _ _))
      rw [hrepar, hstep]; congr 1
      let DE := fullGluingData cEZ (BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty) (W := PEmpty))
        hZEr (by ext e; exact e.elim)
      let φZ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) DE.GluedManifold (ClosedAsHalf n Z.M) ∞ :=
        { toEquiv := { toFun := DE.liftMap id (fun e ↦ e.elim) (fun e ↦ e.elim), invFun := DE.ι₁
                       left_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr e => e.elim
                       right_inv := fun _ ↦ rfl }
          contMDiff_toFun := fun z ↦ by
            rcases Quotient.exists_rep z with ⟨p | e, rfl⟩
            · exact contMDiffAt_of_comp_ι₁ DE (fun ⟨e, _⟩ ↦ e.elim) contMDiff_id.contMDiffAt
            · exact e.elim
          contMDiff_invFun := fun _ ↦ contMDiffAt_ι₁ DE (fun ⟨e, _⟩ ↦ e.elim) }
      let ψZ := (emptyBdyLift (boundary_fullGluingData _ _ _ _) ClosedAsHalf.boundary_eq_empty φZ).trans
        (ClosedAsHalf.equivSelf (d := n) (M := Z.M))
      exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph ψZ fun ⟨z⟩ ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr e => e.elim⟩
    rw [hsplit, UnorientedBordismGroupK.add_self_eq_zero]

lemma bordismInclMap_comp_boundaryMap :
    (bordismInclMap n X A).comp (bordismBoundaryMap n X A) = 0 := by
  ext x; refine Quotient.inductionOn' x fun s ↦ ?_
  obtain ⟨c, hc⟩ := exists_boundaryCollar_of_compact (d := n) (W := s.M)
  refine Quotient.sound ⟨{
    W := s.M, F := s.f, hF := s.hf
    leftCollar := c, rightCollar := BoundaryCollar.empty (I := 𝓡 n) (k := ∞)
    disjoint_collars := Set.disjoint_right.mpr fun w hw ↦
      ((BoundaryCollar.empty (I := 𝓡 n) (k := ∞) (M := PEmpty.{1}) (W := s.M)).symmVal ⟨w, hw⟩).1.elim
    boundary_eq := by
      ext p; simp only [mem_union, mem_range]
      exact ⟨fun hp ↦ Or.inl ⟨⟨p, hp⟩, hc ⟨p, hp⟩⟩, fun h ↦ h.elim (fun ⟨q, hq⟩ ↦ hq ▸ hc q ▸ q.2) (fun ⟨e, _⟩ ↦ e.elim)⟩
    left_compat := fun q ↦ by
      dsimp only [RelSingularManifoldPos.bdySingularManifold, HausdorffSingularManifold.map]
      exact congrArg s.f (hc q)
    right_compat := fun e ↦ e.elim }⟩

/-- Exactness at `𝔑_n(A)`: `im(∂) = ker(i_*)`. -/
theorem exact_at_subspace :
    Set.range (bordismBoundaryMap n X A) = (bordismInclMap n X A).ker := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    exact congrFun (congrArg DFunLike.coe (bordismInclMap_comp_boundaryMap n X A)) x
  · intro hy
    refine Quotient.inductionOn' y (fun s hs ↦ ?_) hy
    obtain ⟨B⟩ := Quotient.exact hs
    have hBr : Set.range B.leftCollar.bdy = ((𝓡 n).prod (𝓡∂ 1)).boundary B.W := by
      ext w; rw [B.boundary_eq]; simp only [mem_union, mem_range]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨e, _⟩ ↦ e.elim⟩
    let sW : RelSingularManifoldPos n X A :=
      { M := B.W, f := B.F, hf := B.hF
        mapsTo_bdy := fun w hw ↦ by
          rw [← hBr] at hw; rcases hw with ⟨x, rfl⟩
          rw [B.left_compat x]; exact (s.f x).2 }
    refine ⟨UnorientedRelBordismGroup.mk sW, Quotient.sound ⟨SmoothBordism.ofDiffeomorph
      (boundaryDiffeoOfCollar B.leftCollar hBr).symm fun q ↦ Subtype.ext ?_⟩⟩
    exact (B.left_compat ((boundaryDiffeoOfCollar B.leftCollar hBr).symm q)).symm.trans
      (congrArg B.F (congrArg Subtype.val ((boundaryDiffeoOfCollar B.leftCollar hBr).apply_symm_apply q)))

/-- At `n = 0`, `j_* : 𝔑_0(X) →+ 𝔑_0(X, A)` is surjective. -/
theorem bordismQuotMap_zero_surjective :
    Function.Surjective (bordismQuotMap 0 X A) := fun y ↦
  Quotient.inductionOn' y fun s ↦ ⟨UnorientedBordismGroupK.mk s, bordismQuotMap_zero_mk A s⟩

/-- **Pair Long Exact Sequence for Smooth Unoriented Bordism:**
For every topological pair `(X, A)` and every `n : ℕ`, the sequence
`⋯ → 𝔑_{n+1}(X, A) →[∂] 𝔑_n(A) →[i_*] 𝔑_n(X) →[j_*] 𝔑_n(X, A) → ⋯`
is exact at every position, and `j_* : 𝔑_0(X) → 𝔑_0(X, A)` is surjective. -/
theorem bordism_pair_les_exact :
    Set.range (bordismInclMap n X A) = (bordismQuotMap n X A).ker ∧
    Set.range (bordismQuotMap (n + 1) X A) = (bordismBoundaryMap n X A).ker ∧
    Set.range (bordismBoundaryMap n X A) = (bordismInclMap n X A).ker ∧
    Function.Surjective (bordismQuotMap 0 X A) :=
  ⟨exact_at_absolute n X A, exact_at_relative n X A, exact_at_subspace n X A,
   bordismQuotMap_zero_surjective X A⟩

end Exactness

/-! ### 3. Naturality and Sanity Checks -/

section Naturality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- Naturality of the boundary homomorphism `∂` under continuous maps of pairs. -/
theorem bordismBoundaryMap_natural (n : ℕ) (φ : C(X, Y)) (hAB : Set.MapsTo φ A B) :
    (UnorientedBordismGroup.map n (⟨fun a ↦ ⟨φ a.1, hAB a.2⟩,
        (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥A, ↥B))).comp
      (bordismBoundaryMap n X A) =
    (bordismBoundaryMap n Y B).comp (relBordismMap (n + 1) φ hAB) := by
  ext x; exact Quotient.inductionOn' x fun s ↦
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) _ ∞) (fun _ ↦ rfl)⟩

/-- Non-vacuous sanity check: on `(PUnit, ∅)`, `j_* : 𝔑_0(PUnit) → 𝔑_0(PUnit, ∅)` is bijective
and its codomain is nontrivial. -/
theorem bordismQuotMap_punit_empty_bijective :
    Function.Bijective (bordismQuotMap 0 PUnit ∅) ∧ Nontrivial (UnorientedRelBordismGroup 0 PUnit ∅) := by
  refine ⟨⟨?_, bordismQuotMap_zero_surjective PUnit ∅⟩, nontrivial_relBordism_zero_punit_empty⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmem : x ∈ Set.range (bordismInclMap 0 PUnit ∅) := by
    rw [exact_at_absolute 0 PUnit ∅]; exact hx
  rcases hmem with ⟨a, rfl⟩
  refine Quotient.inductionOn' a fun s ↦ ?_
  have : IsEmpty s.M := ⟨fun p ↦ (s.f p).2⟩
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph
    { toEquiv := Equiv.equivOfIsEmpty s.M PEmpty
      contMDiff_toFun := fun p ↦ (IsEmpty.false p).elim, contMDiff_invFun := fun e ↦ e.elim }
    (fun p ↦ (IsEmpty.false p).elim)⟩

end Naturality

end SymmetryPhysics.Topology.GeometricBordism
