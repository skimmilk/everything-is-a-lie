/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralOpenPair

/-!
# Relative Mayer–Vietoris Long Exact Sequence over `ℤ`

Builds on `IntegralOpenPair` to establish the integral relative Mayer–Vietoris sequence:
`intMvRestr`, `intMvDiff` (`(a, b) ↦ j_P^* a - j_Q^* b`), `intMvDelta`, exactness at every term
(`intMvRestr_zero_inj`, `intMv_exact_at_prod`, `intMv_exact_at_inter`, `intMv_exact_at_union`),
and compatibility with `intCupRelRight` (`intMvDelta_cupRelRight`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

/-! ### Relative Mayer–Vietoris Long Exact Sequence over `ℤ` -/

section IntMayerVietoris

variable {Y : Type} [TopologicalSpace Y] {P Q : Set Y}

private abbrev intMvSub (Y : Type) [TopologicalSpace Y] (P Q : Set Y) : (topSSet Y).Subcomplex :=
  subspaceSubcomplex Y P ⊔ subspaceSubcomplex Y Q

private abbrev intMvRelSub (Y : Type) [TopologicalSpace Y] (P Q A : Set Y) :
    ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).Subcomplex :=
  { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex Y A).obj m }
    map := fun f _ hσ => (subspaceSubcomplex Y A).map f hσ }

private lemma intMvCov (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) :
    interior P ∪ interior Q = Set.univ := by rw [hP.interior_eq, hQ.interior_eq, hPQ]

def intMvInclP : C(↥P, Y) := ⟨Subtype.val, continuous_subtype_val⟩
def intMvInclQ : C(↥Q, Y) := ⟨Subtype.val, continuous_subtype_val⟩
def intMvInterP : C(↥(P ∩ Q), ↥P) := ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
def intMvInterQ : C(↥(P ∩ Q), ↥Q) := ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
private lemma mapsTo_intMvInclP (A : Set Y) : Set.MapsTo (intMvInclP (P := P)) (Subtype.val ⁻¹' A) A := fun _ h => Set.mem_preimage.mp h
private lemma mapsTo_intMvInclQ (A : Set Y) : Set.MapsTo (intMvInclQ (Q := Q)) (Subtype.val ⁻¹' A) A := fun _ h => Set.mem_preimage.mp h
private lemma mapsTo_intMvInterP (A : Set Y) : Set.MapsTo (intMvInterP (P := P) (Q := Q)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
private lemma mapsTo_intMvInterQ (A : Set Y) : Set.MapsTo (intMvInterQ (P := P) (Q := Q)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)

private def intLiftSimplex {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    (σ : (topSSet X) _⦋n⦌) (hσ : σ ∈ (subspaceSubcomplex X S).obj (op ⦋n⦌)) : (topSSet ↥S) _⦋n⦌ :=
  ((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) t, hσ ⟨t, rfl⟩⟩,
    (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ).continuous).subtype_mk _⟩

private lemma intLiftSimplex_δ {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ} (σ : (topSSet X) _⦋n + 1⦌)
    (hσ : σ ∈ (subspaceSubcomplex X S).obj (op ⦋n + 1⦌)) (i : Fin (n + 2)) :
    intLiftSimplex ((topSSet X).δ i σ) ((subspaceSubcomplex X S).map (SimplexCategory.δ i).op hσ) = (topSSet ↥S).δ i (intLiftSimplex σ hσ) :=
  ((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)

private lemma intTopSSetMap_val_lift {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ} (σ : (topSSet X) _⦋n⦌)
    (hσ : σ ∈ (subspaceSubcomplex X S).obj (op ⦋n⦌)) :
    (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) (intLiftSimplex σ hσ) = σ :=
  ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)

private lemma intLift_topSSetMap_val {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ} (τ : (topSSet ↥S) _⦋n⦌)
    (hτ : (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) τ ∈ (subspaceSubcomplex X S).obj (op ⦋n⦌)) :
    intLiftSimplex ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) τ) hτ = τ :=
  ((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)

private def intExtP {n : ℕ} (η : IntCochain (topSSet ↥(P ∩ Q)) n) : IntCochain (topSSet ↥P) n := by
  classical
  exact fun τ => if h : ∀ t, (((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ) t).1 ∈ Q then
      η (((TopCat.of ↥(P ∩ Q)).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t => ⟨(((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ) t).1,
        Set.mem_inter (((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ) t).2 (h t)⟩,
        (continuous_subtype_val.comp ((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ).continuous).subtype_mk _⟩) else 0

private lemma intExtP_restrict {n : ℕ} (η : IntCochain (topSSet ↥(P ∩ Q)) n) :
    intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n (intExtP η) = η := by
  classical funext τ
  have hQτ : ∀ t, (((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) ((topSSetMap (intMvInterP (P := P) (Q := Q))).app (op ⦋n⦌) τ)) t).1 ∈ Q :=
    fun t => (((TopCat.of ↥(P ∩ Q)).toSSetObjEquiv (op ⦋n⦌) τ) t).2.2
  change intExtP (P := P) (Q := Q) η ((topSSetMap (intMvInterP (P := P) (Q := Q))).app (op ⦋n⦌) τ) = η τ
  unfold intExtP; rw [dif_pos hQτ]
  exact congrArg η (((TopCat.of ↥(P ∩ Q)).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl))

private lemma intExtP_rel {A : Set Y} {n : ℕ} {η : IntCochain (topSSet ↥(P ∩ Q)) n}
    (hη : η ∈ intRelCochains (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n) :
    intExtP (P := P) (Q := Q) η ∈ intRelCochains (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n := by
  classical rw [intRelCochains_mem_iff] at hη ⊢; intro τ hτ; unfold intExtP; split_ifs with hQτ
  · exact hη _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)
  · rfl

private lemma intExtP_add {n : ℕ} (η₁ η₂ : IntCochain (topSSet ↥(P ∩ Q)) n) :
    intExtP (P := P) (Q := Q) (η₁ + η₂) = intExtP η₁ + intExtP η₂ := by
  classical funext τ; change intExtP (η₁ + η₂) τ = intExtP η₁ τ + intExtP η₂ τ; unfold intExtP; split_ifs <;> simp

private lemma intExtP_smul {n : ℕ} (c : ℤ) (η : IntCochain (topSSet ↥(P ∩ Q)) n) :
    intExtP (P := P) (Q := Q) (c • η) = c • intExtP η := by
  classical funext τ; change intExtP (c • η) τ = c * intExtP η τ; unfold intExtP; split_ifs <;> simp

private def intGlueCochain {n : ℕ} (α : IntCochain (topSSet ↥P) n) (β : IntCochain (topSSet ↥Q) n) :
    IntCochain ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) n := by
  classical exact fun σ => if hPσ : σ.1 ∈ (subspaceSubcomplex Y P).obj (op ⦋n⦌) then α (intLiftSimplex σ.1 hPσ) else β (intLiftSimplex σ.1 (σ.2.resolve_left hPσ))

private lemma intGlueCochain_on_P {n : ℕ} (α : IntCochain (topSSet ↥P) n) (β : IntCochain (topSSet ↥Q) n)
    (σ : ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) _⦋n⦌) (hPσ : σ.1 ∈ (subspaceSubcomplex Y P).obj (op ⦋n⦌)) :
    intGlueCochain α β σ = α (intLiftSimplex σ.1 hPσ) := by classical exact dif_pos hPσ

private lemma intGlueCochain_on_Q {n : ℕ} {α : IntCochain (topSSet ↥P) n} {β : IntCochain (topSSet ↥Q) n}
    (hagree : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n α = intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n β)
    (σ : ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) _⦋n⦌) (hQσ : σ.1 ∈ (subspaceSubcomplex Y Q).obj (op ⦋n⦌)) :
    intGlueCochain α β σ = β (intLiftSimplex σ.1 hQσ) := by
  classical unfold intGlueCochain; split_ifs with hPσ
  · let τI : (topSSet ↥(P ∩ Q)) _⦋n⦌ := intLiftSimplex σ.1 (by rintro _ ⟨t, rfl⟩; exact Set.mem_inter (hPσ ⟨t, rfl⟩) (hQσ ⟨t, rfl⟩))
    have h1 : (topSSetMap (intMvInterP (P := P) (Q := Q))).app (op ⦋n⦌) τI = intLiftSimplex σ.1 hPσ := ((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
    have h2 : (topSSetMap (intMvInterQ (P := P) (Q := Q))).app (op ⦋n⦌) τI = intLiftSimplex σ.1 hQσ := ((TopCat.of ↥Q).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
    have h := congrFun hagree τI; change α _ = β _ at h; rwa [h1, h2] at h
  · rfl

private lemma intGlueCochain_rel {A : Set Y} {n : ℕ} {α : IntCochain (topSSet ↥P) n} {β : IntCochain (topSSet ↥Q) n}
    (hα : α ∈ intRelCochains (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n)
    (hβ : β ∈ intRelCochains (topSSet ↥Q) (subspaceSubcomplex ↥Q (Subtype.val ⁻¹' A)) n) :
    intGlueCochain (Y := Y) (P := P) (Q := Q) α β ∈ intRelCochains ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) (intMvRelSub Y P Q A) n := by
  classical rw [intRelCochains_mem_iff] at hα hβ ⊢; intro σ hσ; unfold intGlueCochain; split_ifs with hPσ
  · exact hα _ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)
  · exact hβ _ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)

private lemma intCoboundary_glueCochain {n : ℕ} {α : IntCochain (topSSet ↥P) n} {β : IntCochain (topSSet ↥Q) n}
    (hagree : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n α = intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n β) :
    intCoboundary ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) n (intGlueCochain α β) =
      intGlueCochain (intCoboundary (topSSet ↥P) n α) (intCoboundary (topSSet ↥Q) n β) := by
  have hagree_d : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) (n + 1) (intCoboundary (topSSet ↥P) n α) =
      intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) (n + 1) (intCoboundary (topSSet ↥Q) n β) := by
    rw [intCochainMap_coboundary, intCochainMap_coboundary, hagree]
  funext σ; rcases σ.2 with hPσ | hQσ
  · rw [intGlueCochain_on_P _ _ σ hPσ]
    change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * intGlueCochain α β (((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ)) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * α ((topSSet ↥P).δ i (intLiftSimplex σ.1 hPσ)))
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ).1 ∈ (subspaceSubcomplex Y P).obj (op ⦋n⦌) :=
      (subspaceSubcomplex Y P).map (SimplexCategory.δ i).op hPσ
    rw [intGlueCochain_on_P _ _ _ hi]; congr 2
  · rw [intGlueCochain_on_Q hagree_d σ hQσ]
    change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * intGlueCochain α β (((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ)) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val * β ((topSSet ↥Q).δ i (intLiftSimplex σ.1 hQσ)))
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ).1 ∈ (subspaceSubcomplex Y Q).obj (op ⦋n⦌) :=
      (subspaceSubcomplex Y Q).map (SimplexCategory.δ i).op hQσ
    rw [intGlueCochain_on_Q hagree _ hi]; congr 2

private lemma intGlueCochain_zero_zero {n : ℕ} :
    intGlueCochain (Y := Y) (P := P) (Q := Q) (0 : IntCochain (topSSet ↥P) n) 0 = 0 := by
  funext σ; rcases σ.2 with hPσ | hQσ
  · rw [intGlueCochain_on_P _ _ σ hPσ]; rfl
  · rw [intGlueCochain_on_Q (by rfl) σ hQσ]; rfl

private def intMvSmallToP : topSSet ↥P ⟶ ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) where
  app m := TypeCat.ofHom fun τ => ⟨(topSSetMap (intMvInclP (P := P))).app m τ, Or.inl (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥P).toSSetObjEquiv m τ) t).2)⟩
  naturality _ _ _ := by ext τ; apply Subtype.ext; exact congrFun (congrArg (fun φ => φ.hom) ((topSSetMap (intMvInclP (P := P))).naturality _)) τ

private def intMvSmallToQ : topSSet ↥Q ⟶ ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) where
  app m := TypeCat.ofHom fun τ => ⟨(topSSetMap (intMvInclQ (Q := Q))).app m τ, Or.inr (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥Q).toSSetObjEquiv m τ) t).2)⟩
  naturality _ _ _ := by ext τ; apply Subtype.ext; exact congrFun (congrArg (fun φ => φ.hom) ((topSSetMap (intMvInclQ (Q := Q))).naturality _)) τ

private lemma intCochainMap_mvSmallToP_glue {n : ℕ} (α : IntCochain (topSSet ↥P) n) (β : IntCochain (topSSet ↥Q) n) :
    intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) n (intGlueCochain α β) = α := by
  funext τ; change intGlueCochain α β _ = α τ
  rw [intGlueCochain_on_P _ _ _ (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥P).toSSetObjEquiv _ τ) t).2)]
  exact congrArg α (intLift_topSSetMap_val τ _)

private lemma intCochainMap_mvSmallToQ_glue {n : ℕ} {α : IntCochain (topSSet ↥P) n} {β : IntCochain (topSSet ↥Q) n}
    (hagree : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n α = intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n β) :
    intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) n (intGlueCochain α β) = β := by
  funext τ; change intGlueCochain α β _ = β τ
  rw [intGlueCochain_on_Q hagree _ (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥Q).toSSetObjEquiv _ τ) t).2)]
  exact congrArg β (intLift_topSSetMap_val τ _)

private lemma intGlueCochain_of_small {n : ℕ} (γ : IntCochain ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) n) :
    intGlueCochain (intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) n γ) (intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) n γ) = γ := by
  classical funext σ; unfold intGlueCochain; split_ifs with hPσ
  · exact congrArg γ (Subtype.ext (intTopSSetMap_val_lift σ.1 hPσ))
  · exact congrArg γ (Subtype.ext (intTopSSetMap_val_lift σ.1 (σ.2.resolve_left hPσ)))

/-- Integral Mayer–Vietoris restriction `H^n(Y, A; ℤ) → H^n(P, A∩P; ℤ) × H^n(Q, A∩Q; ℤ)`. -/
def intMvRestr (A : Set Y) (n : ℕ) : IntTopRelCohomology Y A n →ₗ[ℤ]
    IntTopRelCohomology ↥P (Subtype.val ⁻¹' A) n × IntTopRelCohomology ↥Q (Subtype.val ⁻¹' A) n :=
  LinearMap.prod (intTopRelCohomologyMap (intMvInclP (P := P)) (mapsTo_intMvInclP A) n)
    (intTopRelCohomologyMap (intMvInclQ (Q := Q)) (mapsTo_intMvInclQ A) n)

/-- Integral Mayer–Vietoris difference `(a, b) ↦ j_P^* a - j_Q^* b`. -/
def intMvDiff (A : Set Y) (n : ℕ) : IntTopRelCohomology ↥P (Subtype.val ⁻¹' A) n × IntTopRelCohomology ↥Q (Subtype.val ⁻¹' A) n →ₗ[ℤ]
    IntTopRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' A) n where
  toFun xy := intTopRelCohomologyMap (intMvInterP (P := P) (Q := Q)) (mapsTo_intMvInterP A) n xy.1 -
    intTopRelCohomologyMap (intMvInterQ (P := P) (Q := Q)) (mapsTo_intMvInterQ A) n xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c xy := by simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, RingHom.id_apply, smul_sub]; rfl

private lemma intGlue_coboundary_extP_agree {A : Set Y} {n : ℕ}
    (η : intRelCocycles (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n) :
    intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) (n + 1) (intCoboundary (topSSet ↥P) n (intExtP η.1)) =
      intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) (n + 1) 0 := by
  rw [intCochainMap_coboundary, intExtP_restrict, show intCoboundary _ n η.1 = 0 from η.2.2]; rfl

private def intMvDeltaSmall (A : Set Y) (n : ℕ) : IntTopRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' A) n →ₗ[ℤ]
    IntRelCohomology ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) (intMvRelSub Y P Q A) (n + 1) :=
  Submodule.liftQ _ ({
    toFun := fun η => intRelCohomologyMk _ _ (n + 1) ⟨intGlueCochain (intCoboundary (topSSet ↥P) n (intExtP η.1)) 0,
        intGlueCochain_rel (A := A) (intCoboundary_mem_relCochains _ _ (intExtP_rel (A := A) η.2.1)) (Submodule.zero_mem _),
        by change intCoboundary _ (n + 1) (intGlueCochain _ 0) = 0
           rw [intCoboundary_glueCochain (intGlue_coboundary_extP_agree η), intCoboundary_intCoboundary, map_zero]; exact intGlueCochain_zero_zero⟩
    map_add' := fun η₁ η₂ => congrArg (intRelCohomologyMk _ _ (n + 1)) (Subtype.ext (funext fun σ => by
      rcases σ.2 with hPσ | hQσ
      · change intGlueCochain (intCoboundary _ n (intExtP (η₁.1 + η₂.1))) 0 σ =
          intGlueCochain (intCoboundary _ n (intExtP η₁.1)) 0 σ + intGlueCochain (intCoboundary _ n (intExtP η₂.1)) 0 σ
        rw [intGlueCochain_on_P _ _ σ hPσ, intGlueCochain_on_P _ _ σ hPσ, intGlueCochain_on_P _ _ σ hPσ, intExtP_add, map_add]; rfl
      · change intGlueCochain (intCoboundary _ n (intExtP (η₁ + η₂).1)) 0 σ =
          intGlueCochain (intCoboundary _ n (intExtP η₁.1)) 0 σ + intGlueCochain (intCoboundary _ n (intExtP η₂.1)) 0 σ
        rw [intGlueCochain_on_Q (intGlue_coboundary_extP_agree (η₁ + η₂)) σ hQσ, intGlueCochain_on_Q (intGlue_coboundary_extP_agree η₁) σ hQσ,
          intGlueCochain_on_Q (intGlue_coboundary_extP_agree η₂) σ hQσ]; simp))
    map_smul' := fun c η => congrArg (intRelCohomologyMk _ _ (n + 1)) (Subtype.ext (funext fun σ => by
      rcases σ.2 with hPσ | hQσ
      · change intGlueCochain (intCoboundary _ n (intExtP (c • η.1))) 0 σ = c * intGlueCochain (intCoboundary _ n (intExtP η.1)) 0 σ
        rw [intGlueCochain_on_P _ _ σ hPσ, intGlueCochain_on_P _ _ σ hPσ, intExtP_smul, map_smul]; rfl
      · change intGlueCochain (intCoboundary _ n (intExtP (c • η).1)) 0 σ = c * intGlueCochain (intCoboundary _ n (intExtP η.1)) 0 σ
        rw [intGlueCochain_on_Q (intGlue_coboundary_extP_agree (c • η)) σ hQσ, intGlueCochain_on_Q (intGlue_coboundary_extP_agree η) σ hQσ]; simp)) } :
    intRelCocycles (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n →ₗ[ℤ] _) (by
    cases n with
    | zero => rintro _ rfl; simp
    | succ k =>
      rintro _ ⟨ζ, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intGlueCochain (intExtP (intCoboundary _ k ζ.1) - intCoboundary _ k (intExtP ζ.1)) 0,
        intGlueCochain_rel (A := A) (Submodule.sub_mem _ (intExtP_rel (A := A) (intCoboundary_mem_relCochains _ _ ζ.2))
          (intCoboundary_mem_relCochains _ _ (intExtP_rel (A := A) ζ.2))) (Submodule.zero_mem _)⟩, Subtype.ext ?_⟩
      have hag : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) (k + 1) (intExtP (intCoboundary _ k ζ.1) - intCoboundary _ k (intExtP ζ.1)) =
          intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) (k + 1) 0 := by
        funext τ; change intCochainMap _ _ (intExtP (intCoboundary _ k ζ.1)) τ - intCochainMap _ _ (intCoboundary _ k (intExtP ζ.1)) τ = 0
        rw [intExtP_restrict, intCochainMap_coboundary, intExtP_restrict, sub_self]
      change intCoboundary _ (k + 1) (intGlueCochain _ 0) = intGlueCochain (intCoboundary _ (k + 1) (intExtP (intCoboundary _ k ζ.1))) 0
      rw [intCoboundary_glueCochain hag, map_sub, intCoboundary_intCoboundary, sub_zero, map_zero])

/-- Integral Mayer–Vietoris connecting homomorphism `δ_MV : H^n(P∩Q, A∩P∩Q; ℤ) → H^{n+1}(Y, A; ℤ)`. -/
def intMvDelta (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    IntTopRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' A) n →ₗ[ℤ] IntTopRelCohomology Y A (n + 1) :=
  (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1)).symm.toLinearMap.comp (intMvDeltaSmall (Y := Y) (P := P) (Q := Q) A n)

private lemma intMvRestr_factor (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) (x : IntTopRelCohomology Y A n) :
    intMvRestr (P := P) (Q := Q) A n x =
      (intRelCohomologyMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) (fun _ _ h => by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩) n (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A n x),
       intRelCohomologyMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) (fun _ _ h => by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩) n (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A n x)) :=
  Quotient.inductionOn' x fun _ => rfl

/-- Injectivity of `intMvRestr` in degree `0`. -/
theorem intMvRestr_zero_inj (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) :
    Function.Injective (intMvRestr (P := P) (Q := Q) A 0) := fun x₁ x₂ h => by
  apply (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A 0).injective
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  rw [intMvRestr_factor hP hQ hPQ A 0 x₁, intMvRestr_factor hP hQ hPQ A 0 x₂] at h1 h2; dsimp only at h1 h2
  refine Quotient.inductionOn₂' (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A 0 x₁)
    (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A 0 x₂) (fun γ₁ γ₂ h1 h2 => ?_) h1 h2
  have hp : intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) 0 γ₁.1 = intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) 0 γ₂.1 :=
    congrArg Subtype.val ((Submodule.Quotient.eq _).mp h1) |> sub_eq_zero.mp
  have hq : intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) 0 γ₁.1 = intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) 0 γ₂.1 :=
    congrArg Subtype.val ((Submodule.Quotient.eq _).mp h2) |> sub_eq_zero.mp
  exact congrArg (intRelCohomologyMk _ _ 0) (Subtype.ext (by rw [← intGlueCochain_of_small γ₁.1, ← intGlueCochain_of_small γ₂.1, hp, hq]))

/-- Exactness at `H^n(P) × H^n(Q)`. -/
theorem intMv_exact_at_prod (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    LinearMap.ker (intMvDiff (P := P) (Q := Q) A n) = LinearMap.range (intMvRestr (P := P) (Q := Q) A n) := by
  ext ⟨a, b⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn₂' a b fun α β h => ?_
    have hagree_mod : ∃ α' : intRelCocycles (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n,
        intRelCohomologyMk _ _ n α' = intRelCohomologyMk _ _ n α ∧
        intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n α'.1 = intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n β.1 := by
      have h0 : intRelCohomologyMk _ _ n ⟨intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n α.1 -
          intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n β.1,
          Submodule.sub_mem _
            ((intRelCochains_mem_iff (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) _).mpr fun τ hτ =>
              (intRelCochains_mem_iff _ _ α.1).mp α.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩))
            ((intRelCochains_mem_iff (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) _).mpr fun τ hτ =>
              (intRelCochains_mem_iff _ _ β.1).mp β.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)),
          by change intCoboundary _ n (_ - _) = 0
             rw [map_sub, ← intCochainMap_coboundary, ← intCochainMap_coboundary,
               show intCoboundary _ n α.1 = 0 from α.2.2, show intCoboundary _ n β.1 = 0 from β.2.2, map_zero, map_zero, sub_self]⟩ = 0 := h
      cases n with
      | zero => exact ⟨α, rfl, sub_eq_zero.mp (congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0))⟩
      | succ k =>
        rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨ζ, hζ⟩
        have hζ' : intCoboundary _ k ζ.1 = intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) (k + 1) α.1 -
            intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) (k + 1) β.1 := congrArg Subtype.val hζ
        let α' : intRelCocycles (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) (k + 1) :=
          ⟨α.1 - intCoboundary _ k (intExtP ζ.1),
            Submodule.sub_mem _ α.2.1 (intCoboundary_mem_relCochains _ _ (intExtP_rel (A := A) ζ.2)),
            by change intCoboundary _ (k + 1) _ = 0; rw [map_sub, show intCoboundary _ (k + 1) α.1 = 0 from α.2.2, intCoboundary_intCoboundary, sub_zero]⟩
        refine ⟨α', ?_, ?_⟩
        · rw [← sub_eq_zero, ← map_sub]
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨-intExtP ζ.1, Submodule.neg_mem _ (intExtP_rel (A := A) ζ.2)⟩,
            Subtype.ext (by change intCoboundary _ k (-intExtP ζ.1) = (α.1 - intCoboundary _ k (intExtP ζ.1)) - α.1; rw [map_neg]; abel)⟩
        · change intCochainMap _ (k + 1) (α.1 - intCoboundary _ k (intExtP ζ.1)) = _
          rw [map_sub, intCochainMap_coboundary, intExtP_restrict, hζ']; abel
    rcases hagree_mod with ⟨α', hα'eq, hagree⟩
    let γ : intRelCocycles ((intMvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) (intMvRelSub Y P Q A) n :=
      ⟨intGlueCochain α'.1 β.1, intGlueCochain_rel (A := A) α'.2.1 β.2.1, by
        change intCoboundary _ n (intGlueCochain α'.1 β.1) = 0
        rw [intCoboundary_glueCochain hagree, show intCoboundary _ n α'.1 = 0 from α'.2.2,
          show intCoboundary _ n β.1 = 0 from β.2.2]; exact intGlueCochain_zero_zero⟩
    refine ⟨(intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A n).symm (intRelCohomologyMk _ _ n γ), ?_⟩
    rw [intMvRestr_factor hP hQ hPQ A n, (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A n).apply_symm_apply]
    exact Prod.ext ((congrArg (intRelCohomologyMk _ _ n) (Subtype.ext (intCochainMap_mvSmallToP_glue α'.1 β.1))).trans hα'eq)
      (congrArg (intRelCohomologyMk _ _ n) (Subtype.ext (intCochainMap_mvSmallToQ_glue hagree)))
  · rintro ⟨x, hx⟩; rw [← hx]; refine Quotient.inductionOn' x fun α => ?_
    change intTopRelCohomologyMap (intMvInterP (P := P) (Q := Q)) (mapsTo_intMvInterP A) n
        (intTopRelCohomologyMap (intMvInclP (P := P)) (mapsTo_intMvInclP A) n (intRelCohomologyMk _ _ n α)) -
      intTopRelCohomologyMap (intMvInterQ (P := P) (Q := Q)) (mapsTo_intMvInterQ A) n
        (intTopRelCohomologyMap (intMvInclQ (Q := Q)) (mapsTo_intMvInclQ A) n (intRelCohomologyMk _ _ n α)) = 0
    have heq : intTopRelCohomologyMap (intMvInterP (P := P) (Q := Q)) (mapsTo_intMvInterP A) n
        (intTopRelCohomologyMap (intMvInclP (P := P)) (mapsTo_intMvInclP A) n (intRelCohomologyMk _ _ n α)) =
        intTopRelCohomologyMap (intMvInterQ (P := P) (Q := Q)) (mapsTo_intMvInterQ A) n
        (intTopRelCohomologyMap (intMvInclQ (Q := Q)) (mapsTo_intMvInclQ A) n (intRelCohomologyMk _ _ n α)) :=
      congrArg (intRelCohomologyMk _ _ n) (Subtype.ext (funext fun σ =>
        congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl))))
    rw [heq, sub_self]

/-- Exactness at `H^n(P ∩ Q)`. -/
theorem intMv_exact_at_inter (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    LinearMap.ker (intMvDelta hP hQ hPQ A n) = LinearMap.range (intMvDiff (P := P) (Q := Q) A n) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' z fun η hη => ?_
    have h0 : intMvDeltaSmall (Y := Y) (P := P) (Q := Q) A n (intRelCohomologyMk _ _ n η) = 0 :=
      (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1)).symm.injective (hη.trans (map_zero _).symm)
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨γ, hγ⟩
    have hγ' : intCoboundary _ n γ.1 = intGlueCochain (intCoboundary (topSSet ↥P) n (intExtP η.1)) 0 := congrArg Subtype.val hγ
    let γP := intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) n γ.1
    let γQ := intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) n γ.1
    have hγP_d : intCoboundary _ n γP = intCoboundary _ n (intExtP η.1) := by
      rw [← intCochainMap_coboundary, hγ']; exact intCochainMap_mvSmallToP_glue _ _
    have hγQ_d : intCoboundary _ n γQ = 0 := by
      rw [← intCochainMap_coboundary, hγ']; exact intCochainMap_mvSmallToQ_glue (intGlue_coboundary_extP_agree η)
    have hγPQ : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n γP =
        intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n γQ :=
      funext fun τ => congrArg γ.1 (Subtype.ext (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl)))
    let α : intRelCocycles (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n :=
      ⟨intExtP η.1 - γP, Submodule.sub_mem _ (intExtP_rel (A := A) η.2.1)
        ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ => (intRelCochains_mem_iff _ _ γ.1).mp γ.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)),
       by change intCoboundary _ n (intExtP η.1 - γP) = 0; rw [map_sub, hγP_d, sub_self]⟩
    let β : intRelCocycles (topSSet ↥Q) (subspaceSubcomplex ↥Q (Subtype.val ⁻¹' A)) n :=
      ⟨-γQ, Submodule.neg_mem _ ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ =>
        (intRelCochains_mem_iff _ _ γ.1).mp γ.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)),
       by change intCoboundary _ n (-γQ) = 0; rw [map_neg, hγQ_d, neg_zero]⟩
    refine ⟨(intRelCohomologyMk _ _ n α, intRelCohomologyMk _ _ n β), congrArg (intRelCohomologyMk _ _ n) (Subtype.ext ?_)⟩
    change intCochainMap _ n (intExtP η.1 - γP) - intCochainMap _ n (-γQ) = η.1
    rw [map_sub, map_neg, intExtP_restrict, hγPQ]; abel
  · rintro ⟨⟨a, b⟩, rfl⟩; refine Quotient.inductionOn₂' a b fun α β => ?_
    apply (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1)).injective; rw [map_zero]
    simp only [intMvDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change intMvDeltaSmall (Y := Y) (P := P) (Q := Q) A n (intRelCohomologyMk _ _ n _) = 0
    let η := intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n α.1 - intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n β.1
    have hag : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n (intExtP η - α.1) =
        intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n (-β.1) := by
      rw [map_sub, map_neg, intExtP_restrict]; dsimp only [η]; abel
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intGlueCochain (intExtP η - α.1) (-β.1),
      intGlueCochain_rel (A := A) (Submodule.sub_mem _ (intExtP_rel (A := A) (Submodule.sub_mem _
        ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ => (intRelCochains_mem_iff _ _ α.1).mp α.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩))
        ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ => (intRelCochains_mem_iff _ _ β.1).mp β.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)))) α.2.1)
        (Submodule.neg_mem _ β.2.1)⟩, Subtype.ext ?_⟩
    change intCoboundary _ n (intGlueCochain (intExtP η - α.1) (-β.1)) = intGlueCochain (intCoboundary _ n (intExtP η)) 0
    rw [intCoboundary_glueCochain hag, map_sub, map_neg, show intCoboundary _ n α.1 = 0 from α.2.2,
      show intCoboundary _ n β.1 = 0 from β.2.2, sub_zero, neg_zero]

/-- Exactness at `H^{n+1}(Y, A)`. -/
theorem intMv_exact_at_union (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    LinearMap.ker (intMvRestr (P := P) (Q := Q) A (n + 1)) = LinearMap.range (intMvDelta hP hQ hPQ A n) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hx
    have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
    rw [intMvRestr_factor hP hQ hPQ A (n + 1) x] at h1 h2; dsimp only at h1 h2
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1) x)
    rw [← hγ] at h1 h2
    rcases (Submodule.Quotient.mk_eq_zero _).mp h1 with ⟨α, hα⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp h2 with ⟨β, hβ⟩
    have hα' : intCoboundary _ n α.1 = intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1 := congrArg Subtype.val hα
    have hβ' : intCoboundary _ n β.1 = intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1 := congrArg Subtype.val hβ
    let η : intRelCocycles (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n :=
      ⟨intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n α.1 - intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n β.1,
        Submodule.sub_mem _ ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ => (intRelCochains_mem_iff _ _ α.1).mp α.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩))
          ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ => (intRelCochains_mem_iff _ _ β.1).mp β.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)),
        by change intCoboundary _ n (_ - _) = 0
           rw [map_sub, ← intCochainMap_coboundary, ← intCochainMap_coboundary, hα', hβ']
           have heq : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) (n + 1) (intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) =
               intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) (n + 1) (intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) :=
             funext fun τ => congrArg γ.1 (Subtype.ext (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl)))
           rw [heq, sub_self]⟩
    refine ⟨intRelCohomologyMk _ _ n η, (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1)).injective ?_⟩
    rw [← hγ]; simp only [intMvDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change intRelCohomologyMk _ _ (n + 1) _ = intRelCohomologyMk _ _ (n + 1) γ
    rw [← sub_eq_zero, ← map_sub]
    have hag : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) n (intExtP η.1 - α.1) =
        intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) n (-β.1) := by
      rw [map_sub, map_neg, intExtP_restrict]; dsimp only [η]; abel
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intGlueCochain (intExtP η.1 - α.1) (-β.1),
      intGlueCochain_rel (A := A) (Submodule.sub_mem _ (intExtP_rel (A := A) η.2.1) α.2) (Submodule.neg_mem _ β.2)⟩, Subtype.ext ?_⟩
    change intCoboundary _ n (intGlueCochain (intExtP η.1 - α.1) (-β.1)) =
      intGlueCochain (intCoboundary _ n (intExtP η.1)) 0 - γ.1
    rw [intCoboundary_glueCochain hag, map_sub, map_neg, hα', hβ']
    funext σ; rcases σ.2 with hPσ | hQσ
    · change intGlueCochain _ _ σ = intGlueCochain _ 0 σ - γ.1 σ
      rw [intGlueCochain_on_P _ _ σ hPσ, intGlueCochain_on_P _ _ σ hPσ]
      change intCoboundary _ n (intExtP η.1) _ - γ.1 ⟨_, _⟩ = intCoboundary _ n (intExtP η.1) _ - γ.1 σ
      congr 2
    · have hag_d : intCochainMap (topSSetMap (intMvInterP (P := P) (Q := Q))) (n + 1)
          (intCoboundary _ n (intExtP η.1) - intCochainMap (intMvSmallToP (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) =
          intCochainMap (topSSetMap (intMvInterQ (P := P) (Q := Q))) (n + 1)
          (-intCochainMap (intMvSmallToQ (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) := by
        rw [map_sub, map_neg, intCochainMap_coboundary, intExtP_restrict, show intCoboundary _ n η.1 = 0 from η.2.2, zero_sub]
        exact congrArg Neg.neg (funext fun τ => congrArg γ.1 (Subtype.ext (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl))))
      change intGlueCochain _ _ σ = intGlueCochain _ 0 σ - γ.1 σ
      rw [intGlueCochain_on_Q hag_d σ hQσ, intGlueCochain_on_Q (intGlue_coboundary_extP_agree η) σ hQσ]
      change -γ.1 ⟨_, _⟩ = 0 - γ.1 σ; rw [zero_sub]; congr 2
  · rintro ⟨z, rfl⟩; refine Quotient.inductionOn' z fun η => ?_
    rw [intMvRestr_factor hP hQ hPQ A (n + 1)]
    have hinv : intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1)
        (intMvDelta hP hQ hPQ A n (intRelCohomologyMk _ _ n η)) =
        intMvDeltaSmall (Y := Y) (P := P) (Q := Q) A n (intRelCohomologyMk _ _ n η) :=
      (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1)).apply_symm_apply _
    change (intRelCohomologyMap _ _ (n + 1) (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1) (intMvDelta hP hQ hPQ A n (intRelCohomologyMk _ _ n η))),
      intRelCohomologyMap _ _ (n + 1) (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) A (n + 1) (intMvDelta hP hQ hPQ A n (intRelCohomologyMk _ _ n η)))) = 0
    rw [hinv]
    refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intExtP η.1, intExtP_rel (A := A) η.2.1⟩,
        Subtype.ext (intCochainMap_mvSmallToP_glue _ _).symm⟩)
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext (by
        rw [map_zero]; exact (intCochainMap_mvSmallToQ_glue (intGlue_coboundary_extP_agree η)).symm)⟩)

private lemma intTopRelCohomologyEmptyEquiv_mk {X : Type} [TopologicalSpace X] (n : ℕ)
    (α : intRelCocycles (topSSet X) (subspaceSubcomplex X ∅) n) :
    intTopRelCohomologyEmptyEquiv X n (intRelCohomologyMk (topSSet X) (subspaceSubcomplex X ∅) n α) =
      intCohomologyMk (topSSet X) n ⟨α.1, α.2.2⟩ := by
  simp only [intTopRelCohomologyEmptyEquiv, LinearEquiv.trans_apply, intRelCohomologySubCast_mk]; rfl

/-- **Compatibility of `intMvDelta` with `intCupRelRight`:**
for `x ∈ H^m(P ∩ Q; ℤ)` and `u ∈ H^r(EY, A; ℤ)`, `δ_MV(π_I^* x ⌣ u_I) = π^*(δ_MV x) ⌣ u`. -/
theorem intMvDelta_cupRelRight {EY : Type} [TopologicalSpace EY]
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (π : C(EY, Y)) (A : Set EY) {m r : ℕ}
    (u : IntTopRelCohomology EY A r) (x : IntTopRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' (∅ : Set Y)) m) :
    intRelCohomologyCast (topSSet EY) (subspaceSubcomplex EY A) (by omega : (m + r) + 1 = (m + 1) + r)
      (intMvDelta (hP.preimage π.continuous) (hQ.preimage π.continuous) (by rw [← Set.preimage_union, hPQ, Set.preimage_univ]) A (m + r)
        (intCupRelRight (topSSet ↥(π ⁻¹' P ∩ π ⁻¹' Q)) (subspaceSubcomplex _ (Subtype.val ⁻¹' A))
          (intTopCohomologyMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ m
            (intTopRelCohomologyEmptyEquiv ↥(P ∩ Q) m x))
          (intTopRelCohomologyMap (A := Subtype.val ⁻¹' A) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => Set.mem_preimage.mp h) r u))) =
      intCupRelRight (topSSet EY) (subspaceSubcomplex EY A)
        (intTopCohomologyMap π (m + 1) (intTopRelCohomologyEmptyEquiv Y (m + 1) (intMvDelta hP hQ hPQ ∅ m x))) u := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  apply (intOpenCoverRelEquiv (intMvCov hPE hQE hPQE) A ((m + 1) + r)).injective
  refine Quotient.inductionOn₂' x u fun α β => ?_
  have hcast : ∀ {k l : ℕ} (hk : k = l) (z : IntTopRelCohomology EY A k),
      intOpenCoverRelEquiv (intMvCov hPE hQE hPQE) A l (intRelCohomologyCast (topSSet EY) (subspaceSubcomplex EY A) hk z) =
        intRelCohomologyCast _ _ hk (intOpenCoverRelEquiv (intMvCov hPE hQE hPQE) A k z) := by rintro _ _ rfl _; rfl
  rw [hcast]
  simp only [intMvDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have hR_open : intOpenCoverRelEquiv (intMvCov hPE hQE hPQE) A ((m + 1) + r)
      (intCupRelRight (topSSet EY) (subspaceSubcomplex EY A)
        (intTopCohomologyMap π (m + 1) (intTopRelCohomologyEmptyEquiv Y (m + 1)
          ((intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1)).symm (intMvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (intRelCohomologyMk _ _ m α)))))
        (intRelCohomologyMk _ _ r β)) =
      intCupRelRight ((intMvSub EY PE QE : (topSSet EY).Subcomplex) : SSet.{0}) (intMvRelSub EY PE QE A)
        (intCohomologyMap (intSubRestrictHom (topSSetMap π) (A₁ := intMvSub EY PE QE) (A₂ := intMvSub Y P Q)
          (fun _ _ h => h.elim (fun h1 => Or.inl (by rintro _ ⟨t, rfl⟩; exact h1 ⟨t, rfl⟩))
            (fun h2 => Or.inr (by rintro _ ⟨t, rfl⟩; exact h2 ⟨t, rfl⟩)))) (m + 1)
          (intRelCohomologyBotEquiv _ (m + 1) (intRelCohomologySubCast (by ext k σ; simp [subspaceSubcomplex]) (m + 1)
            (intMvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (intRelCohomologyMk _ _ m α)))))
        (intOpenCoverRelEquiv (intMvCov hPE hQE hPQE) A r (intRelCohomologyMk _ _ r β)) := by
    let w := (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1)).symm (intMvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (intRelCohomologyMk _ _ m α))
    have hw : intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1) w = intMvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (intRelCohomologyMk _ _ m α) :=
      (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1)).apply_symm_apply _
    rw [← hw]; refine Quotient.inductionOn' w fun γ => ?_
    have hstep := intRelCohomologyMap_intCupRelRight (intMvSub EY PE QE).ι
      (A₁ := intMvRelSub EY PE QE A) (A₂ := subspaceSubcomplex EY A) (fun _ _ h => h)
      (intTopCohomologyMap π (m + 1) (intTopRelCohomologyEmptyEquiv Y (m + 1)
        ((intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1)).symm
          (intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1) (intRelCohomologyMk _ _ (m + 1) γ)))))
      (intRelCohomologyMk (topSSet EY) (subspaceSubcomplex EY A) r β)
    refine hstep.trans (congrArg (fun a => intCupRelRight _ _ a _) ?_)
    rw [(intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1)).symm_apply_apply, intTopRelCohomologyEmptyEquiv_mk]
    change intCohomologyMk _ (m + 1) _ =
      intCohomologyMap _ (m + 1) (intRelCohomologyBotEquiv _ (m + 1) (intRelCohomologySubCast _ (m + 1) (intRelCohomologyMk _ _ (m + 1) _)))
    rw [intRelCohomologySubCast_mk]
    change intCohomologyMk _ (m + 1) _ = intCohomologyMk _ (m + 1) _
    exact congrArg (intCohomologyMk _ (m + 1)) (Subtype.ext (funext fun σ =>
      congrArg γ.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl))))
  change intRelCohomologyCast _ _ _ (intMvDeltaSmall (Y := EY) (P := PE) (Q := QE) A (m + r)
      (intCupRelRight _ _ (intTopCohomologyMap _ m (intTopRelCohomologyEmptyEquiv _ m (intRelCohomologyMk _ _ m α)))
        (intTopRelCohomologyMap _ _ r (intRelCohomologyMk _ _ r β)))) =
    intOpenCoverRelEquiv (intMvCov hPE hQE hPQE) A ((m + 1) + r)
      (intCupRelRight (topSSet EY) (subspaceSubcomplex EY A)
        (intTopCohomologyMap π (m + 1) (intTopRelCohomologyEmptyEquiv Y (m + 1)
          ((intOpenCoverRelEquiv (intMvCov hP hQ hPQ) ∅ (m + 1)).symm (intMvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (intRelCohomologyMk _ _ m α)))))
        (intRelCohomologyMk _ _ r β))
  rw [hR_open]
  apply (intRelCohomologyCast _ _ (by omega : (m + 1) + r = (m + r) + 1)).injective
  have hcancel : ∀ {k l : ℕ} (hk : k = l) (z : IntRelCohomology ((intMvSub EY PE QE : (topSSet EY).Subcomplex) : SSet.{0}) (intMvRelSub EY PE QE A) k),
      intRelCohomologyCast _ _ hk.symm (intRelCohomologyCast _ _ hk z) = z := by rintro _ _ rfl _; rfl
  rw [hcancel]
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let πP : C(↥PE, ↥P) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let αI := intCochainMap (topSSetMap πI) m α.1
  let βI := intCochainMap (topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY))) r β.1
  let βP := intCochainMap (topSSetMap (intMvInclP (P := PE))) r β.1
  have hαI_d : intCoboundary _ m αI = 0 := by rw [← intCochainMap_coboundary, show intCoboundary _ m α.1 = 0 from α.2.2, map_zero]
  have hβI_d : intCoboundary _ r βI = 0 := by rw [← intCochainMap_coboundary, show intCoboundary _ r β.1 = 0 from β.2.2, map_zero]
  have hβI_r : βI ∈ intRelCochains (topSSet ↥(PE ∩ QE)) (subspaceSubcomplex ↥(PE ∩ QE) (Subtype.val ⁻¹' A)) r :=
    (intRelCochains_mem_iff _ _ _).mpr fun τ hτ => (intRelCochains_mem_iff _ _ β.1).mp β.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)
  rw [intTopRelCohomologyEmptyEquiv_mk]
  change intMvDeltaSmall (Y := EY) (P := PE) (Q := QE) A (m + r)
      (intCupRelRight _ _ (intCohomologyMk _ m ⟨αI, hαI_d⟩) (intRelCohomologyMk _ _ r ⟨βI, hβI_r, hβI_d⟩)) =
    intRelCohomologyCast _ _ _ (intCupRelRight _ _ (intCohomologyMap _ (m + 1)
      (intRelCohomologyBotEquiv _ (m + 1) (intRelCohomologySubCast _ (m + 1) (intRelCohomologyMk _ _ (m + 1) _)))) (intRelCohomologyMk _ _ r _))
  rw [intCupRelRight_mk, intRelCohomologySubCast_mk]
  change intRelCohomologyMk _ _ ((m + r) + 1) _ =
    intRelCohomologyCast _ _ _ (intCupRelRight _ _ (intCohomologyMk _ (m + 1) _) (intRelCohomologyMk _ _ r _))
  rw [intCupRelRight_mk, intRelCohomologyCast_mk, ← sub_eq_zero, ← map_sub]
  let diffP : IntCochain (topSSet ↥PE) (m + r) := intExtP (intCochainCup _ αI βI) - intCochainCup _ (intCochainMap (topSSetMap πP) m (intExtP α.1)) βP
  have hdiffP_ag : intCochainMap (topSSetMap (intMvInterP (P := PE) (Q := QE))) (m + r) diffP =
      intCochainMap (topSSetMap (intMvInterQ (P := PE) (Q := QE))) (m + r) 0 := by
    funext τ; change intCochainMap _ _ (intExtP (intCochainCup _ αI βI)) τ -
      intCochainMap (topSSetMap (intMvInterP (P := PE) (Q := QE))) (m + r) (intCochainCup _ (intCochainMap (topSSetMap πP) m (intExtP α.1)) βP) τ = 0
    rw [intExtP_restrict]
    have hEq : intCochainMap (topSSetMap (intMvInterP (P := PE) (Q := QE))) (m + r)
        (intCochainCup _ (intCochainMap (topSSetMap πP) m (intExtP α.1)) βP) τ = intCochainCup _ αI βI τ := by
      have h1 : intExtP α.1 ((topSSetMap πP).app (op ⦋m⦌) ((topSSet ↥PE).map (frontFace m r).op ((topSSetMap (intMvInterP (P := PE) (Q := QE))).app (op ⦋m + r⦌) τ))) =
          αI ((topSSet ↥(PE ∩ QE)).map (frontFace m r).op τ) := by
        have hF := congrFun (congrArg (fun φ => φ.hom) ((topSSetMap (intMvInterP (P := PE) (Q := QE))).naturality (frontFace m r).op)) τ
        have hExt := congrFun (intExtP_restrict (P := P) (Q := Q) α.1) ((topSSetMap πI).app (op ⦋m⦌) ((topSSet ↥(PE ∩ QE)).map (frontFace m r).op τ))
        change intExtP α.1 _ = α.1 _
        rw [← hExt]
        exact congrArg (intExtP α.1) (((TopCat.of ↥P).toSSetObjEquiv (op ⦋m⦌)).injective (by
          ext t; exact congrArg π (congrArg (fun σ => (((TopCat.of ↥PE).toSSetObjEquiv (op ⦋m⦌) σ) t).1) hF.symm)))
      have h2 : βP ((topSSet ↥PE).map (backFace m r).op ((topSSetMap (intMvInterP (P := PE) (Q := QE))).app (op ⦋m + r⦌) τ)) =
          βI ((topSSet ↥(PE ∩ QE)).map (backFace m r).op τ) := by
        have hB := congrFun (congrArg (fun φ => φ.hom) ((topSSetMap (intMvInterP (P := PE) (Q := QE))).naturality (backFace m r).op)) τ
        exact congrArg β.1 (((TopCat.of EY).toSSetObjEquiv (op ⦋r⦌)).injective (by
          ext t; exact congrArg (fun σ => (((TopCat.of ↥PE).toSSetObjEquiv (op ⦋r⦌) σ) t).1) hB.symm))
      exact congrArg₂ (· * ·) h1 h2
    rw [hEq, sub_self]
  have hdiffP_rel : diffP ∈ intRelCochains (topSSet ↥PE) (subspaceSubcomplex ↥PE (Subtype.val ⁻¹' A)) (m + r) :=
    Submodule.sub_mem _ (intExtP_rel (A := A) ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ => by
      change αI _ * β.1 _ = 0; rw [(intRelCochains_mem_iff _ _ β.1).mp β.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨stdSimplex.map (backFace m r).toOrderHom t, rfl⟩), mul_zero]))
      ((intRelCochains_mem_iff _ _ _).mpr fun τ hτ => by
        change _ * β.1 _ = 0; rw [(intRelCochains_mem_iff _ _ β.1).mp β.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨stdSimplex.map (backFace m r).toOrderHom t, rfl⟩), mul_zero])
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intGlueCochain diffP 0, intGlueCochain_rel (A := A) hdiffP_rel (Submodule.zero_mem _)⟩, Subtype.ext ?_⟩
  have hleib := intCoboundary_intCochainCup (topSSet ↥PE) (intCochainMap (topSSetMap πP) m (intExtP α.1)) βP
  have hdβP : intCoboundary (topSSet ↥PE) r βP = 0 := by
    rw [← intCochainMap_coboundary, show intCoboundary _ r β.1 = 0 from β.2.2, map_zero]
  rw [hdβP, map_zero, smul_zero, add_zero, ← intCochainMap_coboundary] at hleib
  let fπ := intSubRestrictHom (topSSetMap π) (A₁ := intMvSub EY PE QE) (A₂ := intMvSub Y P Q)
    (fun _ _ h => h.elim (fun h1 => Or.inl (by rintro _ ⟨t, rfl⟩; exact h1 ⟨t, rfl⟩)) (fun h2 => Or.inr (by rintro _ ⟨t, rfl⟩; exact h2 ⟨t, rfl⟩)))
  funext σ
  change intCoboundary ((intMvSub EY PE QE : (topSSet EY).Subcomplex) : SSet.{0}) (m + r) (intGlueCochain diffP 0) σ =
    intGlueCochain (intCoboundary (topSSet ↥PE) (m + r) (intExtP (intCochainCup _ αI βI))) 0 σ -
    intCochainCast _ (by omega : (m + 1) + r = (m + r) + 1)
      (intCochainCup _ (intCochainMap fπ (m + 1) (intGlueCochain (intCoboundary (topSSet ↥P) m (intExtP α.1)) 0))
        (intCochainMap (intMvSub EY PE QE).ι r β.1)) σ
  rw [intCoboundary_glueCochain hdiffP_ag, map_sub, hleib, map_zero]
  let σF := fπ.app (op ⦋m + 1⦌) (((intMvSub EY PE QE : (topSSet EY).Subcomplex) : SSet.{0}).map (frontFace (m + 1) r).op
    (((intMvSub EY PE QE : (topSSet EY).Subcomplex) : SSet.{0}).map (simplexCast (by omega : (m + 1) + r = (m + r) + 1)).op σ))
  rcases σ.2 with hPσ | hQσ
  · rw [intGlueCochain_on_P _ _ σ hPσ, intGlueCochain_on_P _ _ σ hPσ]
    have hπP : σF.1 ∈ (subspaceSubcomplex Y P).obj (op ⦋m + 1⦌) := by
      rintro _ ⟨t, rfl⟩; exact hPσ ⟨stdSimplex.map (simplexCast (Nat.add_right_comm m 1 r)).toOrderHom (stdSimplex.map (frontFace (m + 1) r).toOrderHom t), rfl⟩
    change _ - intCoboundary (topSSet ↥P) m (intExtP α.1) _ * β.1 _ = _ - intGlueCochain (intCoboundary (topSSet ↥P) m (intExtP α.1)) 0 σF * β.1 _
    rw [intGlueCochain_on_P _ _ σF hπP]; congr 1
  · have hagL : intCochainMap (topSSetMap (intMvInterP (P := PE) (Q := QE))) ((m + r) + 1)
        (intCoboundary (topSSet ↥PE) (m + r) (intExtP (intCochainCup _ αI βI)) -
          intCochainCast (topSSet ↥PE) (Nat.add_right_comm m 1 r) (intCochainCup (topSSet ↥PE) (intCochainMap (topSSetMap πP) (m + 1) (intCoboundary (topSSet ↥P) m (intExtP α.1))) βP)) =
        intCochainMap (topSSetMap (intMvInterQ (P := PE) (Q := QE))) ((m + r) + 1) 0 := by
      rw [← hleib, ← map_sub, intCochainMap_coboundary, hdiffP_ag, ← intCochainMap_coboundary, map_zero]
    have hag1 : intCochainMap (topSSetMap (intMvInterP (P := PE) (Q := QE))) ((m + r) + 1)
        (intCoboundary (topSSet ↥PE) (m + r) (intExtP (intCochainCup _ αI βI))) =
        intCochainMap (topSSetMap (intMvInterQ (P := PE) (Q := QE))) ((m + r) + 1) 0 := by
      rw [intCochainMap_coboundary, intExtP_restrict, intCoboundary_intCochainCup, hαI_d, hβI_d]; simp
    rw [intGlueCochain_on_Q hagL σ hQσ, intGlueCochain_on_Q hag1 σ hQσ]
    have hπQ : σF.1 ∈ (subspaceSubcomplex Y Q).obj (op ⦋m + 1⦌) := by
      rintro _ ⟨t, rfl⟩; exact hQσ ⟨stdSimplex.map (simplexCast (Nat.add_right_comm m 1 r)).toOrderHom (stdSimplex.map (frontFace (m + 1) r).toOrderHom t), rfl⟩
    change 0 = 0 - intGlueCochain (intCoboundary (topSSet ↥P) m (intExtP α.1)) 0 σF * _
    rw [intGlueCochain_on_Q (intGlue_coboundary_extP_agree α) σF hπQ]; simp

end IntMayerVietoris

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
