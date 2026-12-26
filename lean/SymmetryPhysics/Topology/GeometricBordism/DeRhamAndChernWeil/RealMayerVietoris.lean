/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.RealSingularCohomology

/-!
# Uniform Mayer–Vietoris Long Exact Sequence for Affine-Closed Subcomplexes

Builds the Mayer–Vietoris long exact sequence in real cohomology for any affine-closed subcomplex
`S : (topSSet X).Subcomplex` (`IsAffClosed X S`) and any open cover `P, Q : Opens X` with
`(P : Set X) ∪ (Q : Set X) = Set.univ`:

1. **Open-subset restrictions:** `openSubcomplex`, `isAffClosed_openSubcomplex`, `openSubVal`,
   `openSubInterLeft`, `openSubInterRight`, and `openSubIncl`.
2. **Mayer–Vietoris sequence:** `realSubSmallEquiv`, `realSubMvRestr`, `realSubMvDiff`,
   `realSubMvDelta`, explicit characterization `realSubMvDelta_spec`, exactness at every term
   (`realSubMvRestr_zero_inj`, `realSubMv_exact_at_prod`, `realSubMv_exact_at_inter`,
   `realSubMv_exact_at_union`), and naturality under subcomplex inclusions (`realSubMvDelta_incl`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism

open CategoryTheory Limits Opposite Simplicial TopologicalSpace
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

section SubcomplexMV

variable {X : Type} [TopologicalSpace X]

/-- Restriction of a subcomplex `S ⊆ topSSet X` to an open subset `U : Opens X`. -/
def openSubcomplex (S : (topSSet X).Subcomplex) (U : Opens X) : (topSSet U).Subcomplex where
  obj m := { σ | (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m σ ∈ S.obj m }
  map f σ hσ := by
    have hnat : (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ ((topSSet U).map f σ) =
        (topSSet X).map f ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ σ) :=
      congrFun (congrArg (fun φ ↦ φ.hom) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).naturality f)) σ
    change (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app _ ((topSSet U).map f σ) ∈ S.obj _
    rw [hnat]; exact S.map f hσ

lemma isAffClosed_openSubcomplex {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) (U : Opens X) :
    IsAffClosed U (openSubcomplex S U) := fun σ hσ v ↦ by
  change (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋_⦌) (precompAff (TopCat.of U) σ v) ∈ S.obj _
  rw [precompAff_map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) σ v]; exact hS _ hσ v

/-- Simplicial map `openSubcomplex S U ⟶ S` induced by `U ↪ X`. -/
def openSubVal (S : (topSSet X).Subcomplex) (U : Opens X) : (openSubcomplex S U : SSet.{0}) ⟶ (S : SSet.{0}) where
  app m := TypeCat.ofHom fun σ ↦ ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m σ.1, σ.2⟩
  naturality _ _ f := by ext σ; exact Subtype.ext (congrFun (congrArg (fun φ ↦ φ.hom) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).naturality f)) σ.1)

private def interLeftCont (P Q : Opens X) : C(↥(P ⊓ Q), ↥P) :=
  ⟨fun x ↦ ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

private def interRightCont (P Q : Opens X) : C(↥(P ⊓ Q), ↥Q) :=
  ⟨fun x ↦ ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Simplicial inclusions `openSubcomplex S (P ⊓ Q) ⟶ openSubcomplex S P` and `⟶ openSubcomplex S Q`. -/
def openSubInterLeft (S : (topSSet X).Subcomplex) (P Q : Opens X) :
    (openSubcomplex S (P ⊓ Q) : SSet.{0}) ⟶ (openSubcomplex S P : SSet.{0}) where
  app m := TypeCat.ofHom fun σ ↦ ⟨(topSSetMap (interLeftCont P Q)).app m σ.1, by
    change (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m ((topSSetMap (interLeftCont P Q)).app m σ.1) ∈ S.obj m
    have heq : (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m ((topSSetMap (interLeftCont P Q)).app m σ.1) =
        (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m σ.1 :=
      ((TopCat.of X).toSSetObjEquiv m).injective (by ext t; rfl)
    rw [heq]; exact σ.2⟩
  naturality _ _ f := by ext σ; exact Subtype.ext (congrFun (congrArg (fun φ ↦ φ.hom) ((topSSetMap (interLeftCont P Q)).naturality f)) σ.1)

def openSubInterRight (S : (topSSet X).Subcomplex) (P Q : Opens X) :
    (openSubcomplex S (P ⊓ Q) : SSet.{0}) ⟶ (openSubcomplex S Q : SSet.{0}) where
  app m := TypeCat.ofHom fun σ ↦ ⟨(topSSetMap (interRightCont P Q)).app m σ.1, by
    change (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m ((topSSetMap (interRightCont P Q)).app m σ.1) ∈ S.obj m
    have heq : (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m ((topSSetMap (interRightCont P Q)).app m σ.1) =
        (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m σ.1 :=
      ((TopCat.of X).toSSetObjEquiv m).injective (by ext t; rfl)
    rw [heq]; exact σ.2⟩
  naturality _ _ f := by ext σ; exact Subtype.ext (congrFun (congrArg (fun φ ↦ φ.hom) ((topSSetMap (interRightCont P Q)).naturality f)) σ.1)

lemma openSubInterLeft_comp_val (S : (topSSet X).Subcomplex) (P Q : Opens X) :
    openSubInterLeft S P Q ≫ openSubVal S P = openSubInterRight S P Q ≫ openSubVal S Q := by
  ext m σ; exact Subtype.ext (((TopCat.of X).toSSetObjEquiv m).injective (by ext t; rfl))

/-- Induced inclusion `openSubcomplex S₁ U ⟶ openSubcomplex S₂ U` for `S₁ ≤ S₂`. -/
def openSubIncl {S₁ S₂ : (topSSet X).Subcomplex} (hle : S₁ ≤ S₂) (U : Opens X) :
    (openSubcomplex S₁ U : SSet.{0}) ⟶ (openSubcomplex S₂ U : SSet.{0}) where
  app _ := TypeCat.ofHom fun σ ↦ ⟨σ.1, hle _ σ.2⟩
  naturality _ _ _ := rfl

private def twoCover (P Q : Opens X) : Bool → Set X := fun b ↦ if b then (P : Set X) else (Q : Set X)

private lemma twoCover_cov {P Q : Opens X} (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) :
    (⋃ b, interior (twoCover P Q b)) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases (Set.ext_iff.mp hPQ x).mpr trivial with hxP | hxQ
  · exact ⟨true, by simpa [twoCover, P.isOpen.interior_eq] using hxP⟩
  · exact ⟨false, by simpa [twoCover, Q.isOpen.interior_eq] using hxQ⟩

private def liftToOpen {S : (topSSet X).Subcomplex} {U : Opens X} {n : ℕ}
    (σ : (S : SSet.{0}) _⦋n⦌) (hU : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1) ⊆ (U : Set X)) :
    (openSubcomplex S U : SSet.{0}) _⦋n⦌ :=
  ⟨((TopCat.of U).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t ↦ ⟨((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1) t, hU ⟨t, rfl⟩⟩,
    (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1).continuous).subtype_mk _⟩, by
    change (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) _ ∈ S.obj (op ⦋n⦌)
    have heq : (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌)
        (((TopCat.of U).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t ↦ ⟨((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1) t, hU ⟨t, rfl⟩⟩,
          (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1).continuous).subtype_mk _⟩) = σ.1 :=
      ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
    rw [heq]; exact σ.2⟩

private def subExtP {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    (η : RealCochain (openSubcomplex S (P ⊓ Q) : SSet.{0}) n) : RealCochain (openSubcomplex S P : SSet.{0}) n := by
  classical
  exact fun τ ↦ if h : ∀ t, (((TopCat.of P).toSSetObjEquiv (op ⦋n⦌) τ.1) t).1 ∈ Q then
    η (liftToOpen (S := S) (U := P ⊓ Q) ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) τ.1, τ.2⟩
      (by rintro _ ⟨t, rfl⟩; exact ⟨(((TopCat.of P).toSSetObjEquiv (op ⦋n⦌) τ.1) t).2, h t⟩)) else 0

private lemma subExtP_restrict {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    (η : RealCochain (openSubcomplex S (P ⊓ Q) : SSet.{0}) n) :
    realCochainMap (openSubInterLeft S P Q) n (subExtP η) = η := by
  classical funext τ
  have hQ : ∀ t, (((TopCat.of P).toSSetObjEquiv (op ⦋n⦌) ((openSubInterLeft S P Q).app (op ⦋n⦌) τ).1) t).1 ∈ Q :=
    fun t ↦ (((TopCat.of ↥(P ⊓ Q)).toSSetObjEquiv (op ⦋n⦌) τ.1) t).2.2
  simp only [realCochainMap, LinearMap.coe_mk, AddHom.coe_mk, subExtP, dif_pos hQ]
  exact congrArg η (Subtype.ext (((TopCat.of ↥(P ⊓ Q)).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)))

private def subGlueSmall {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    (α : RealCochain (openSubcomplex S P : SSet.{0}) n) (β : RealCochain (openSubcomplex S Q : SSet.{0}) n) :
    RealCochain (subSmallSub S (twoCover P Q) : SSet.{0}) n := by
  classical
  exact fun σ ↦ if hP : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1.1) ⊆ (P : Set X) then
    α (liftToOpen σ.1 hP)
  else β (liftToOpen σ.1 (by rcases σ.2 with ⟨b, hb⟩; cases b <;> [exact hb; exact (hP hb).elim]))

private lemma subGlueSmall_on_P {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    (α : RealCochain (openSubcomplex S P : SSet.{0}) n) (β : RealCochain (openSubcomplex S Q : SSet.{0}) n)
    (σ : (subSmallSub S (twoCover P Q) : SSet.{0}) _⦋n⦌) (hP : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1.1) ⊆ (P : Set X)) :
    subGlueSmall α β σ = α (liftToOpen σ.1 hP) := by classical exact dif_pos hP

private lemma subGlueSmall_on_Q {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    {α : RealCochain (openSubcomplex S P : SSet.{0}) n} {β : RealCochain (openSubcomplex S Q : SSet.{0}) n}
    (hagree : realCochainMap (openSubInterLeft S P Q) n α = realCochainMap (openSubInterRight S P Q) n β)
    (σ : (subSmallSub S (twoCover P Q) : SSet.{0}) _⦋n⦌) (hQ : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.1.1) ⊆ (Q : Set X)) :
    subGlueSmall α β σ = β (liftToOpen σ.1 hQ) := by
  classical unfold subGlueSmall; split_ifs with hP
  · let τI := liftToOpen (S := S) (U := P ⊓ Q) σ.1 (Set.subset_inter hP hQ)
    have h1 : (openSubInterLeft S P Q).app (op ⦋n⦌) τI = liftToOpen σ.1 hP := Subtype.ext (((TopCat.of P).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl))
    have h2 : (openSubInterRight S P Q).app (op ⦋n⦌) τI = liftToOpen σ.1 hQ := Subtype.ext (((TopCat.of Q).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl))
    have h := congrFun hagree τI; change α _ = β _ at h; rwa [h1, h2] at h
  · rfl

private lemma coboundary_subGlueSmall {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    {α : RealCochain (openSubcomplex S P : SSet.{0}) n} {β : RealCochain (openSubcomplex S Q : SSet.{0}) n}
    (hagree : realCochainMap (openSubInterLeft S P Q) n α = realCochainMap (openSubInterRight S P Q) n β) :
    realCoboundary (subSmallSub S (twoCover P Q) : SSet.{0}) n (subGlueSmall α β) =
      subGlueSmall (realCoboundary (openSubcomplex S P : SSet.{0}) n α) (realCoboundary (openSubcomplex S Q : SSet.{0}) n β) := by
  have hagree_d : realCochainMap (openSubInterLeft S P Q) (n + 1) (realCoboundary _ n α) =
      realCochainMap (openSubInterRight S P Q) (n + 1) (realCoboundary _ n β) := by
    rw [realCochainMap_coboundary, realCochainMap_coboundary, hagree]
  funext σ; rcases σ.2 with ⟨b, hb⟩; cases b
  · rw [subGlueSmall_on_Q hagree_d σ hb, realCoboundary_apply, realCoboundary_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) ((subSmallSub S (twoCover P Q) : SSet.{0}).δ i σ).1.1) ⊆ (Q : Set X) :=
      by rintro _ ⟨t, rfl⟩; exact hb ⟨stdSimplex.map (SimplexCategory.δ i).toOrderHom t, rfl⟩
    rw [subGlueSmall_on_Q hagree _ hi]; congr 2
  · rw [subGlueSmall_on_P _ _ σ hb, realCoboundary_apply, realCoboundary_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) ((subSmallSub S (twoCover P Q) : SSet.{0}).δ i σ).1.1) ⊆ (P : Set X) :=
      by rintro _ ⟨t, rfl⟩; exact hb ⟨stdSimplex.map (SimplexCategory.δ i).toOrderHom t, rfl⟩
    rw [subGlueSmall_on_P _ _ _ hi]; congr 2

private def smallToP (S : (topSSet X).Subcomplex) (P Q : Opens X) :
    (openSubcomplex S P : SSet.{0}) ⟶ (subSmallSub S (twoCover P Q) : SSet.{0}) where
  app m := TypeCat.ofHom fun τ ↦ ⟨(openSubVal S P).app m τ, ⟨true, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of P).toSSetObjEquiv m τ.1) t).2⟩⟩
  naturality _ _ f := by ext τ; exact Subtype.ext (Subtype.ext (congrFun (congrArg (fun φ ↦ φ.hom) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).naturality f)) τ.1))

private def smallToQ (S : (topSSet X).Subcomplex) (P Q : Opens X) :
    (openSubcomplex S Q : SSet.{0}) ⟶ (subSmallSub S (twoCover P Q) : SSet.{0}) where
  app m := TypeCat.ofHom fun τ ↦ ⟨(openSubVal S Q).app m τ, ⟨false, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of Q).toSSetObjEquiv m τ.1) t).2⟩⟩
  naturality _ _ f := by ext τ; exact Subtype.ext (Subtype.ext (congrFun (congrArg (fun φ ↦ φ.hom) ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).naturality f)) τ.1))

private lemma realCochainMap_smallToP_glue {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    (α : RealCochain (openSubcomplex S P : SSet.{0}) n) (β : RealCochain (openSubcomplex S Q : SSet.{0}) n) :
    realCochainMap (smallToP S P Q) n (subGlueSmall α β) = α := by
  funext τ; change subGlueSmall α β ((smallToP S P Q).app (op ⦋n⦌) τ) = α τ
  rw [subGlueSmall_on_P _ _ _ (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of P).toSSetObjEquiv (op ⦋n⦌) τ.1) t).2)]
  exact congrArg α (Subtype.ext (((TopCat.of P).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)))

private lemma realCochainMap_smallToQ_glue {S : (topSSet X).Subcomplex} {P Q : Opens X} {n : ℕ}
    {α : RealCochain (openSubcomplex S P : SSet.{0}) n} {β : RealCochain (openSubcomplex S Q : SSet.{0}) n}
    (hagree : realCochainMap (openSubInterLeft S P Q) n α = realCochainMap (openSubInterRight S P Q) n β) :
    realCochainMap (smallToQ S P Q) n (subGlueSmall α β) = β := by
  funext τ; change subGlueSmall α β ((smallToQ S P Q).app (op ⦋n⦌) τ) = β τ
  rw [subGlueSmall_on_Q hagree _ (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of Q).toSSetObjEquiv (op ⦋n⦌) τ.1) t).2)]
  exact congrArg β (Subtype.ext (((TopCat.of Q).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)))

private def glueDeltaCochain {S : (topSSet X).Subcomplex} {P Q : Opens X} {k : ℕ}
    (η : RealCochain (openSubcomplex S (P ⊓ Q) : SSet.{0}) k) :
    RealCochain (subSmallSub S (twoCover P Q) : SSet.{0}) (k + 1) :=
  subGlueSmall (realCoboundary (openSubcomplex S P : SSet.{0}) k (subExtP η)) 0

private lemma glueDelta_agree {S : (topSSet X).Subcomplex} {P Q : Opens X} {k : ℕ}
    {η : RealCochain (openSubcomplex S (P ⊓ Q) : SSet.{0}) k} (hη : realCoboundary _ k η = 0) :
    realCochainMap (openSubInterLeft S P Q) (k + 1) (realCoboundary _ k (subExtP η)) =
      realCochainMap (openSubInterRight S P Q) (k + 1) 0 := by
  rw [realCochainMap_coboundary, subExtP_restrict, hη, map_zero]

private lemma coboundary_glueDeltaCochain {S : (topSSet X).Subcomplex} {P Q : Opens X} {k : ℕ}
    {η : RealCochain (openSubcomplex S (P ⊓ Q) : SSet.{0}) k} (hη : realCoboundary _ k η = 0) :
    realCoboundary (subSmallSub S (twoCover P Q) : SSet.{0}) (k + 1) (glueDeltaCochain η) = 0 := by
  rw [glueDeltaCochain, coboundary_subGlueSmall (glueDelta_agree hη), realCoboundary_realCoboundary, map_zero]
  funext σ; rcases σ.2 with ⟨b, hb⟩; cases b <;>
    [rw [subGlueSmall_on_Q (by rfl) σ hb]; rw [subGlueSmall_on_P _ _ σ hb]] <;> rfl

/-- Small-chains cohomology isomorphism for a 2-set open cover `P ∪ Q = Set.univ`. -/
def realSubSmallEquiv {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (n : ℕ) :
    RealCohomology (S : SSet.{0}) n ≃ₗ[ℝ] RealCohomology (subSmallSub S (twoCover P Q) : SSet.{0}) n :=
  LinearEquiv.ofBijective (realCohomologyMap (subSmallSub S (twoCover P Q)).ι n)
    (smallSubIncl_bijective hS (twoCover P Q) (twoCover_cov hPQ) n)

/-- Mayer–Vietoris restriction `H^k(S; ℝ) →ₗ[ℝ] H^k(S|_P; ℝ) × H^k(S|_Q; ℝ)`. -/
def realSubMvRestr (S : (topSSet X).Subcomplex) (P Q : Opens X) (k : ℕ) :
    RealCohomology (S : SSet.{0}) k →ₗ[ℝ]
      RealCohomology (openSubcomplex S P : SSet.{0}) k × RealCohomology (openSubcomplex S Q : SSet.{0}) k :=
  LinearMap.prod (realCohomologyMap (openSubVal S P) k) (realCohomologyMap (openSubVal S Q) k)

/-- Mayer–Vietoris difference `(a, b) ↦ i_P^* a - i_Q^* b`. -/
def realSubMvDiff (S : (topSSet X).Subcomplex) (P Q : Opens X) (k : ℕ) :
    RealCohomology (openSubcomplex S P : SSet.{0}) k × RealCohomology (openSubcomplex S Q : SSet.{0}) k →ₗ[ℝ]
      RealCohomology (openSubcomplex S (P ⊓ Q) : SSet.{0}) k where
  toFun xy := realCohomologyMap (openSubInterLeft S P Q) k xy.1 - realCohomologyMap (openSubInterRight S P Q) k xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]

private def realSubMvDeltaLift (S : (topSSet X).Subcomplex) (P Q : Opens X) (k : ℕ) :
    realCocycles (openSubcomplex S (P ⊓ Q) : SSet.{0}) k →ₗ[ℝ]
      RealCohomology (subSmallSub S (twoCover P Q) : SSet.{0}) (k + 1) where
  toFun η := realCohomologyMk _ (glueDeltaCochain η.1) (coboundary_glueDeltaCochain η.2)
  map_add' η₁ η₂ := by
    have hadd : subExtP (η₁.1 + η₂.1) = subExtP η₁.1 + subExtP η₂.1 := by
      classical funext τ; simp only [subExtP, Pi.add_apply]; split_ifs <;> simp
    have h12 : realCoboundary _ k (η₁ + η₂).1 = 0 := (η₁ + η₂).2
    have h1 : realCoboundary _ k η₁.1 = 0 := η₁.2
    have h2 : realCoboundary _ k η₂.1 = 0 := η₂.2
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
    change glueDeltaCochain (η₁ + η₂).1 σ = glueDeltaCochain η₁.1 σ + glueDeltaCochain η₂.1 σ
    rcases σ.2 with ⟨b, hb⟩; cases b
    · rw [glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree h12) σ hb,
        glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree h1) σ hb,
        glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree h2) σ hb]; simp
    · rw [glueDeltaCochain, subGlueSmall_on_P _ _ σ hb, glueDeltaCochain, subGlueSmall_on_P _ _ σ hb,
        glueDeltaCochain, subGlueSmall_on_P _ _ σ hb, Submodule.coe_add, hadd, map_add]; rfl
  map_smul' c η := by
    have hsm : subExtP (c • η.1) = c • subExtP η.1 := by
      classical funext τ; simp only [subExtP, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have h1 : realCoboundary _ k (c • η).1 = 0 := (c • η).2
    have h2 : realCoboundary _ k η.1 = 0 := η.2
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
    change glueDeltaCochain (c • η).1 σ = c * glueDeltaCochain η.1 σ
    rcases σ.2 with ⟨b, hb⟩; cases b
    · rw [glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree h1) σ hb,
        glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree h2) σ hb]; simp
    · rw [glueDeltaCochain, subGlueSmall_on_P _ _ σ hb, glueDeltaCochain, subGlueSmall_on_P _ _ σ hb,
        Submodule.coe_smul, hsm, map_smul]; rfl

/-- Mayer–Vietoris connecting homomorphism `δ_MV : H^k(S|_{P⊓Q}; ℝ) →ₗ[ℝ] H^{k+1}(S; ℝ)`. -/
def realSubMvDelta {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    RealCohomology (openSubcomplex S (P ⊓ Q) : SSet.{0}) k →ₗ[ℝ] RealCohomology (S : SSet.{0}) (k + 1) :=
  (realSubSmallEquiv hS hPQ (k + 1)).symm.toLinearMap.comp
    (Submodule.liftQ (realCoboundaries (openSubcomplex S (P ⊓ Q) : SSet.{0}) k) (realSubMvDeltaLift S P Q k)
      (by cases k with
        | zero => intro z hz; rw [realCoboundaries, Submodule.mem_bot] at hz; subst hz; simp
        | succ m =>
          rintro z ⟨ζ, hζ⟩; have hζ' : realCoboundary _ m ζ = z.1 := congrArg Subtype.val hζ
          rw [LinearMap.mem_ker]; change (Submodule.Quotient.mk _ : RealCohomology _ (m + 2)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨subGlueSmall (subExtP z.1 - realCoboundary _ m (subExtP ζ)) 0, Subtype.ext ?_⟩
          have hag : realCochainMap (openSubInterLeft S P Q) (m + 1) (subExtP z.1 - realCoboundary _ m (subExtP ζ)) =
              realCochainMap (openSubInterRight S P Q) (m + 1) 0 := by
            rw [map_sub, subExtP_restrict, realCochainMap_coboundary, subExtP_restrict, hζ', sub_self, map_zero]
          change realCoboundary _ (m + 1) (subGlueSmall _ 0) = glueDeltaCochain z.1
          rw [coboundary_subGlueSmall hag, map_sub, realCoboundary_realCoboundary, sub_zero, map_zero]; rfl))

private lemma realSubSmallEquiv_mvDelta {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ)
    (η : realCocycles (openSubcomplex S (P ⊓ Q) : SSet.{0}) k) :
    realSubSmallEquiv hS hPQ (k + 1) (realSubMvDelta hS hPQ k (Quotient.mk'' η)) =
      realCohomologyMk _ (glueDeltaCochain η.1) (coboundary_glueDeltaCochain η.2) := by
  unfold realSubMvDelta; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]; rfl

/-- Characterization of `realSubMvDelta`: if `i_P^* α - i_Q^* β = η` and `γ` restricts to
`(δ α, δ β)` on `P` and `Q`, then `realSubMvDelta hS hPQ k [η] = [γ]`. -/
theorem realSubMvDelta_spec {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) {k : ℕ}
    (η : RealCochain (openSubcomplex S (P ⊓ Q) : SSet.{0}) k) (hη : realCoboundary _ k η = 0)
    (α : RealCochain (openSubcomplex S P : SSet.{0}) k) (β : RealCochain (openSubcomplex S Q : SSet.{0}) k)
    (hsplit : realCochainMap (openSubInterLeft S P Q) k α - realCochainMap (openSubInterRight S P Q) k β = η)
    (γ : RealCochain (S : SSet.{0}) (k + 1)) (hγ : realCoboundary _ (k + 1) γ = 0)
    (hγP : realCochainMap (openSubVal S P) (k + 1) γ = realCoboundary _ k α)
    (hγQ : realCochainMap (openSubVal S Q) (k + 1) γ = realCoboundary _ k β) :
    realSubMvDelta hS hPQ k (realCohomologyMk _ η hη) = realCohomologyMk _ γ hγ := by
  apply (realSubSmallEquiv hS hPQ (k + 1)).injective
  have hmv := realSubSmallEquiv_mvDelta hS hPQ k ⟨η, hη⟩
  change realSubSmallEquiv hS hPQ (k + 1) (realSubMvDelta hS hPQ k (Quotient.mk'' ⟨η, hη⟩)) = _
  rw [hmv, ← sub_eq_zero]
  change (Submodule.Quotient.mk _ : RealCohomology _ (k + 1)) = 0; rw [Submodule.Quotient.mk_eq_zero]
  have hag : realCochainMap (openSubInterLeft S P Q) k (subExtP η - α) = realCochainMap (openSubInterRight S P Q) k (-β) := by
    rw [map_sub, subExtP_restrict, map_neg, ← hsplit]; abel
  refine ⟨subGlueSmall (subExtP η - α) (-β), Subtype.ext ?_⟩
  change realCoboundary _ k (subGlueSmall (subExtP η - α) (-β)) = glueDeltaCochain η - realCochainMap (subSmallSub S (twoCover P Q)).ι (k + 1) γ
  rw [coboundary_subGlueSmall hag, map_sub, map_neg]
  funext σ; rcases σ.2 with ⟨b, hb⟩; cases b
  · rw [subGlueSmall_on_Q (by rw [← map_sub, ← map_neg, realCochainMap_coboundary, realCochainMap_coboundary, hag]) σ hb]
    change -(realCoboundary _ k β (liftToOpen σ.1 hb)) = glueDeltaCochain η σ - γ σ.1
    rw [glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree hη) σ hb]
    have hq := congrFun hγQ (liftToOpen σ.1 hb)
    have hval : (openSubVal S Q).app (op ⦋k + 1⦌) (liftToOpen σ.1 hb) = σ.1 := Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋k + 1⦌)).injective (by ext t; rfl))
    change γ ((openSubVal S Q).app (op ⦋k + 1⦌) (liftToOpen σ.1 hb)) = _ at hq; rw [hval] at hq; change _ = 0 - γ σ.1; linarith
  · rw [subGlueSmall_on_P _ _ σ hb]
    change (realCoboundary _ k (subExtP η) (liftToOpen σ.1 hb) - realCoboundary _ k α (liftToOpen σ.1 hb)) = glueDeltaCochain η σ - γ σ.1
    rw [glueDeltaCochain, subGlueSmall_on_P _ _ σ hb]
    have hp := congrFun hγP (liftToOpen σ.1 hb)
    have hval : (openSubVal S P).app (op ⦋k + 1⦌) (liftToOpen σ.1 hb) = σ.1 := Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋k + 1⦌)).injective (by ext t; rfl))
    change γ ((openSubVal S P).app (op ⦋k + 1⦌) (liftToOpen σ.1 hb)) = _ at hp; rw [hval] at hp; linarith

/-- Degree-0 injectivity of `realSubMvRestr`. -/
theorem realSubMvRestr_zero_inj {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) : Function.Injective (realSubMvRestr S P Q 0) := fun a b h ↦ by
  apply (realSubSmallEquiv hS hPQ 0).injective; refine Quotient.inductionOn₂' a b (fun α β h' ↦ ?_) h
  have hP : realCohomologyMap (openSubVal S P) 0 (Submodule.Quotient.mk (α - β)) = 0 := by
    rw [Submodule.Quotient.mk_sub, map_sub, sub_eq_zero]; exact congrArg Prod.fst h'
  have hQ : realCohomologyMap (openSubVal S Q) 0 (Submodule.Quotient.mk (α - β)) = 0 := by
    rw [Submodule.Quotient.mk_sub, map_sub, sub_eq_zero]; exact congrArg Prod.snd h'
  have hP' : realCochainMap (openSubVal S P) 0 (α.1 - β.1) = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hP)
  have hQ' : realCochainMap (openSubVal S Q) 0 (α.1 - β.1) = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hQ)
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
  change α.1 σ.1 = β.1 σ.1; rcases σ.2 with ⟨b, hb⟩; cases b
  · have h0 := congrFun hQ' (liftToOpen σ.1 hb)
    have hv : (openSubVal S Q).app (op ⦋0⦌) (liftToOpen σ.1 hb) = σ.1 := Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective (by ext t; rfl))
    change (α.1 - β.1) _ = 0 at h0; rw [hv] at h0; exact sub_eq_zero.mp h0
  · have h0 := congrFun hP' (liftToOpen σ.1 hb)
    have hv : (openSubVal S P).app (op ⦋0⦌) (liftToOpen σ.1 hb) = σ.1 := Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).injective (by ext t; rfl))
    change (α.1 - β.1) _ = 0 at h0; rw [hv] at h0; exact sub_eq_zero.mp h0

/-- Exactness at `H^k(S|_P) × H^k(S|_Q)`. -/
theorem realSubMv_exact_at_prod {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    LinearMap.ker (realSubMvDiff S P Q k) = LinearMap.range (realSubMvRestr S P Q k) := by
  ext ⟨a, b⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn₂' a b fun α β h ↦ ?_
    have h0 := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨α', hα'eq, hagree⟩ : ∃ (α' : realCocycles (openSubcomplex S P : SSet.{0}) k)
        (_ : (Submodule.Quotient.mk α' : RealCohomology _ k) = Submodule.Quotient.mk α),
        realCochainMap (openSubInterLeft S P Q) k α'.1 = realCochainMap (openSubInterRight S P Q) k β.1 := by
      cases k with
      | zero => rw [realCoboundaries, Submodule.mem_bot] at h0; exact ⟨α, rfl, sub_eq_zero.mp (congrArg Subtype.val h0)⟩
      | succ m =>
        rcases h0 with ⟨ζ, hζ⟩
        have hζ' : realCoboundary _ m ζ = realCochainMap (openSubInterLeft S P Q) _ α.1 - realCochainMap (openSubInterRight S P Q) _ β.1 := congrArg Subtype.val hζ
        let α' : realCocycles (openSubcomplex S P : SSet.{0}) (m + 1) := ⟨α.1 - realCoboundary _ m (subExtP ζ), by
          change realCoboundary _ (m + 1) (α.1 - _) = 0; rw [map_sub, show realCoboundary _ (m + 1) α.1 = 0 from α.2, realCoboundary_realCoboundary, sub_self]⟩
        refine ⟨α', ?_, ?_⟩
        · rw [← sub_eq_zero]; change (Submodule.Quotient.mk (α' - α) : RealCohomology _ (m + 1)) = 0
          rw [Submodule.Quotient.mk_eq_zero]; exact ⟨-subExtP ζ, Subtype.ext (by change realCoboundary _ m (-_) = (α.1 - _) - α.1; rw [map_neg]; abel)⟩
        · rw [show α'.1 = α.1 - realCoboundary _ m (subExtP ζ) from rfl, map_sub, realCochainMap_coboundary, subExtP_restrict, hζ']; abel
    let cSmall : RealCohomology (subSmallSub S (twoCover P Q) : SSet.{0}) k :=
      realCohomologyMk _ (subGlueSmall α'.1 β.1) (by
        rw [coboundary_subGlueSmall hagree, show realCoboundary _ k α'.1 = 0 from α'.2, show realCoboundary _ k β.1 = 0 from β.2]
        funext σ; rcases σ.2 with ⟨b, hb⟩; cases b <;> [rw [subGlueSmall_on_Q (by rfl) σ hb]; rw [subGlueSmall_on_P _ _ σ hb]] <;> rfl)
    refine ⟨(realSubSmallEquiv hS hPQ k).symm cSmall, Prod.ext ?_ ?_⟩
    · have hfac : openSubVal S P = smallToP S P Q ≫ (subSmallSub S (twoCover P Q)).ι := rfl
      change realCohomologyMap (openSubVal S P) k _ = _
      rw [hfac, realCohomologyMap_comp, LinearMap.comp_apply]
      change realCohomologyMap (smallToP S P Q) k (realSubSmallEquiv hS hPQ k ((realSubSmallEquiv hS hPQ k).symm cSmall)) = _
      rw [LinearEquiv.apply_symm_apply]; exact (congrArg Submodule.Quotient.mk (Subtype.ext (realCochainMap_smallToP_glue α'.1 β.1))).trans hα'eq
    · have hfac : openSubVal S Q = smallToQ S P Q ≫ (subSmallSub S (twoCover P Q)).ι := rfl
      change realCohomologyMap (openSubVal S Q) k _ = _
      rw [hfac, realCohomologyMap_comp, LinearMap.comp_apply]
      change realCohomologyMap (smallToQ S P Q) k (realSubSmallEquiv hS hPQ k ((realSubSmallEquiv hS hPQ k).symm cSmall)) = _
      rw [LinearEquiv.apply_symm_apply]; exact congrArg Submodule.Quotient.mk (Subtype.ext (realCochainMap_smallToQ_glue hagree))
  · rintro ⟨x, hx⟩; rw [← hx]
    change realCohomologyMap (openSubInterLeft S P Q) k (realCohomologyMap (openSubVal S P) k x) -
      realCohomologyMap (openSubInterRight S P Q) k (realCohomologyMap (openSubVal S Q) k x) = 0
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← realCohomologyMap_comp, ← realCohomologyMap_comp,
      openSubInterLeft_comp_val, sub_self]

/-- Exactness at `H^k(S|_{P⊓Q})`. -/
theorem realSubMv_exact_at_inter {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    LinearMap.ker (realSubMvDelta hS hPQ k) = LinearMap.range (realSubMvDiff S P Q k) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' z (fun η ↦ fun hη ↦ ?_)
    have h0 : realCohomologyMk _ (glueDeltaCochain η.1) (coboundary_glueDeltaCochain η.2) = 0 := by
      have := congrArg (realSubSmallEquiv hS hPQ (k + 1)) hη; rwa [realSubSmallEquiv_mvDelta, map_zero] at this
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨θ, hθ⟩
    have hθ' : realCoboundary _ k θ = glueDeltaCochain η.1 := congrArg Subtype.val hθ
    let α : realCocycles (openSubcomplex S P : SSet.{0}) k := ⟨subExtP η.1 - realCochainMap (smallToP S P Q) k θ, by
      change realCoboundary _ k (_ - _) = 0; rw [map_sub, ← realCochainMap_coboundary, hθ', glueDeltaCochain, realCochainMap_smallToP_glue, sub_self]⟩
    let β : realCocycles (openSubcomplex S Q : SSet.{0}) k := ⟨-realCochainMap (smallToQ S P Q) k θ, by
      change realCoboundary _ k (-_) = 0; rw [map_neg, ← realCochainMap_coboundary, hθ', glueDeltaCochain,
        realCochainMap_smallToQ_glue (glueDelta_agree η.2), neg_zero]⟩
    refine ⟨(Submodule.Quotient.mk α, Submodule.Quotient.mk β), congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
    change realCochainMap (openSubInterLeft S P Q) k (subExtP η.1 - realCochainMap (smallToP S P Q) k θ) -
      realCochainMap (openSubInterRight S P Q) k (-realCochainMap (smallToQ S P Q) k θ) = η.1
    rw [map_sub, subExtP_restrict, map_neg, sub_neg_eq_add]
    have hθeq : realCochainMap (openSubInterLeft S P Q) k (realCochainMap (smallToP S P Q) k θ) =
        realCochainMap (openSubInterRight S P Q) k (realCochainMap (smallToQ S P Q) k θ) := by
      funext σ; exact congrArg θ (Subtype.ext (Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; rfl))))
    rw [hθeq]; abel
  · rintro ⟨⟨a, b⟩, rfl⟩; refine Quotient.inductionOn₂' a b fun α β ↦
      realSubMvDelta_spec hS hPQ _ _ α.1 β.1 rfl 0 (map_zero _)
        (by rw [map_zero, show realCoboundary _ k α.1 = 0 from α.2])
        (by rw [map_zero, show realCoboundary _ k β.1 = 0 from β.2])

/-- Exactness at `H^{k+1}(S)`. -/
theorem realSubMv_exact_at_union {S : (topSSet X).Subcomplex} (hS : IsAffClosed X S) {P Q : Opens X}
    (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ) :
    LinearMap.ker (realSubMvRestr S P Q (k + 1)) = LinearMap.range (realSubMvDelta hS hPQ k) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' x (fun γ ↦ fun hγ ↦ ?_)
    rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hγ) with ⟨α, hα⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hγ) with ⟨β, hβ⟩
    have hα' : realCoboundary _ k α = realCochainMap (openSubVal S P) (k + 1) γ.1 := congrArg Subtype.val hα
    have hβ' : realCoboundary _ k β = realCochainMap (openSubVal S Q) (k + 1) γ.1 := congrArg Subtype.val hβ
    let η := realCochainMap (openSubInterLeft S P Q) k α - realCochainMap (openSubInterRight S P Q) k β
    have hη : realCoboundary _ k η = 0 := by
      dsimp only [η]; rw [map_sub, ← realCochainMap_coboundary, ← realCochainMap_coboundary, hα', hβ']
      funext σ; change γ.1 _ - γ.1 _ = 0
      have hσ : (openSubVal S P).app (op ⦋k + 1⦌) ((openSubInterLeft S P Q).app (op ⦋k + 1⦌) σ) =
          (openSubVal S Q).app (op ⦋k + 1⦌) ((openSubInterRight S P Q).app (op ⦋k + 1⦌) σ) :=
        Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋k + 1⦌)).injective (by ext t; rfl))
      rw [hσ, sub_self]
    exact ⟨realCohomologyMk _ η hη, realSubMvDelta_spec hS hPQ η hη α β rfl γ.1 γ.2 hα'.symm hβ'.symm⟩
  · rintro ⟨z, rfl⟩; refine Quotient.inductionOn' z fun η ↦ ?_
    refine Prod.ext ?_ ?_
    · have hfac : openSubVal S P = smallToP S P Q ≫ (subSmallSub S (twoCover P Q)).ι := rfl
      change realCohomologyMap (openSubVal S P) (k + 1) _ = 0
      rw [hfac, realCohomologyMap_comp, LinearMap.comp_apply]
      change realCohomologyMap (smallToP S P Q) (k + 1) (realSubSmallEquiv hS hPQ (k + 1) (realSubMvDelta hS hPQ k _)) = 0
      rw [realSubSmallEquiv_mvDelta]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨subExtP η.1, Subtype.ext (realCochainMap_smallToP_glue _ _).symm⟩
    · have hfac : openSubVal S Q = smallToQ S P Q ≫ (subSmallSub S (twoCover P Q)).ι := rfl
      change realCohomologyMap (openSubVal S Q) (k + 1) _ = 0
      rw [hfac, realCohomologyMap_comp, LinearMap.comp_apply]
      change realCohomologyMap (smallToQ S P Q) (k + 1) (realSubSmallEquiv hS hPQ (k + 1) (realSubMvDelta hS hPQ k _)) = 0
      rw [realSubSmallEquiv_mvDelta]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext (by
        rw [map_zero]; exact (realCochainMap_smallToQ_glue (glueDelta_agree η.2)).symm)⟩

/-- Naturality of `realSubMvDelta` under subcomplex inclusions `S₁ ≤ S₂`. -/
theorem realSubMvDelta_incl {S₁ S₂ : (topSSet X).Subcomplex} (hS₁ : IsAffClosed X S₁) (hS₂ : IsAffClosed X S₂)
    (hle : S₁ ≤ S₂) {P Q : Opens X} (hPQ : (P : Set X) ∪ (Q : Set X) = Set.univ) (k : ℕ)
    (z : RealCohomology (openSubcomplex S₂ (P ⊓ Q) : SSet.{0}) k) :
    realCohomologyMap (Subfunctor.homOfLe hle) (k + 1) (realSubMvDelta hS₂ hPQ k z) =
      realSubMvDelta hS₁ hPQ k (realCohomologyMap (openSubIncl hle (P ⊓ Q)) k z) := by
  apply (realSubSmallEquiv hS₁ hPQ (k + 1)).injective
  refine Quotient.inductionOn' z fun η ↦ ?_
  let inclSmall : (subSmallSub S₁ (twoCover P Q) : SSet.{0}) ⟶ (subSmallSub S₂ (twoCover P Q) : SSet.{0}) :=
    { app := fun _ ↦ TypeCat.ofHom fun σ ↦ ⟨⟨σ.1.1, hle _ σ.1.2⟩, σ.2⟩, naturality := fun _ _ _ ↦ rfl }
  have hcomm : (subSmallSub S₁ (twoCover P Q)).ι ≫ Subfunctor.homOfLe hle = inclSmall ≫ (subSmallSub S₂ (twoCover P Q)).ι := rfl
  change realCohomologyMap (subSmallSub S₁ (twoCover P Q)).ι (k + 1) (realCohomologyMap (Subfunctor.homOfLe hle) (k + 1) _) = _
  rw [← LinearMap.comp_apply, ← realCohomologyMap_comp, hcomm, realCohomologyMap_comp, LinearMap.comp_apply]
  have hη1 : realCoboundary _ k (realCochainMap (openSubIncl hle (P ⊓ Q)) k η.1) = 0 := by
    rw [← realCochainMap_coboundary, show realCoboundary _ k η.1 = 0 from η.2, map_zero]
  change realCohomologyMap inclSmall (k + 1) (realSubSmallEquiv hS₂ hPQ (k + 1) (realSubMvDelta hS₂ hPQ k (Quotient.mk'' η))) =
    realSubSmallEquiv hS₁ hPQ (k + 1) (realSubMvDelta hS₁ hPQ k (Quotient.mk'' ⟨realCochainMap (openSubIncl hle (P ⊓ Q)) k η.1, hη1⟩))
  rw [realSubSmallEquiv_mvDelta hS₂ hPQ k η, realSubSmallEquiv_mvDelta hS₁ hPQ k]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ ↦ ?_))
  have hExt : realCochainMap (openSubIncl hle P) k (subExtP η.1) = subExtP (realCochainMap (openSubIncl hle (P ⊓ Q)) k η.1) := by
    funext τ; classical
    simp only [realCochainMap, LinearMap.coe_mk, AddHom.coe_mk, subExtP]
    by_cases hQ : ∀ t, (((TopCat.of P).toSSetObjEquiv (op ⦋k⦌) τ.1) t).1 ∈ Q
    · rw [dif_pos (show ∀ t, (((TopCat.of P).toSSetObjEquiv (op ⦋k⦌) ((openSubIncl hle P).app (op ⦋k⦌) τ).1) t).1 ∈ Q from hQ), dif_pos hQ]; rfl
    · rw [dif_neg (show ¬∀ t, (((TopCat.of P).toSSetObjEquiv (op ⦋k⦌) ((openSubIncl hle P).app (op ⦋k⦌) τ).1) t).1 ∈ Q from hQ), dif_neg hQ]
  rcases σ.2 with ⟨b, hb⟩; cases b
  · change glueDeltaCochain η.1 (inclSmall.app (op ⦋k + 1⦌) σ) = glueDeltaCochain _ σ
    have hb2 : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋k + 1⦌) (inclSmall.app (op ⦋k + 1⦌) σ).1.1) ⊆ (Q : Set X) := hb
    rw [glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree η.2) (inclSmall.app (op ⦋k + 1⦌) σ) hb2,
      glueDeltaCochain, subGlueSmall_on_Q (glueDelta_agree hη1) σ hb]; rfl
  · change glueDeltaCochain η.1 (inclSmall.app (op ⦋k + 1⦌) σ) = glueDeltaCochain _ σ
    have hb2 : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋k + 1⦌) (inclSmall.app (op ⦋k + 1⦌) σ).1.1) ⊆ (P : Set X) := hb
    rw [glueDeltaCochain, subGlueSmall_on_P _ _ (inclSmall.app (op ⦋k + 1⦌) σ) hb2,
      glueDeltaCochain, subGlueSmall_on_P _ _ σ hb]
    have hd : realCochainMap (openSubIncl hle P) (k + 1) (realCoboundary _ k (subExtP η.1)) =
        realCoboundary _ k (subExtP (realCochainMap (openSubIncl hle (P ⊓ Q)) k η.1)) := by
      rw [realCochainMap_coboundary, hExt]
    exact congrFun hd (liftToOpen σ.1 hb)

/-- Non-vacuous sanity check: `realSubMv_exact_at_prod` instantiates on the trivial cover of `PUnit`. -/
theorem realSubMv_punit_sanity :
    LinearMap.ker (realSubMvDiff (⊤ : (topSSet PUnit).Subcomplex) ⊤ ⊤ 0) =
      LinearMap.range (realSubMvRestr (⊤ : (topSSet PUnit).Subcomplex) ⊤ ⊤ 0) :=
  realSubMv_exact_at_prod (isAffClosed_top PUnit) (by simp) 0

end SubcomplexMV

end SymmetryPhysics.Topology.GeometricBordism
