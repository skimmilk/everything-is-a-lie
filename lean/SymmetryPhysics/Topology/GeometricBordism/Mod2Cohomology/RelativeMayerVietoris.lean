/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.RealLineThom

/-!
# Relative Mayer–Vietoris Long Exact Sequence for Mod-2 Cohomology

For a topological space `Y` covered by two open sets `P, Q` (`P ∪ Q = univ`) and any subset
`A ⊆ Y`, this module constructs the mod-2 relative Mayer–Vietoris sequence
`⋯ → H^n(Y, A) →[mvRestr] H^n(P, A∩P) × H^n(Q, A∩Q) →[mvDiff] H^n(P∩Q, A∩P∩Q) →[mvDelta] H^{n+1}(Y, A) → ⋯`,
proves exactness at every term (`mvRestr_zero_inj`, `mv_exact_at_prod`, `mv_exact_at_inter`,
`mv_exact_at_union`), and proves that `mvDelta` commutes with `cupRelRight` (`mvDelta_cupRelRight`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open scoped BigOperators

/-- Degree cast on `topCohomology X`. -/
def topCohomologyCast {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n) :
    topCohomology X m →ₗ[ZMod 2] topCohomology X n := by subst h; exact LinearMap.id

@[simp] lemma topCohomologyCast_rfl {X : Type} [TopologicalSpace X] {n : ℕ} (x : topCohomology X n) :
    topCohomologyCast rfl x = x := rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by fin_cases a <;> fin_cases b <;> decide

lemma zmod2_add_self_mod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) : v + v = 0 := by
  have := congrArg (· • v) (show (1 : ZMod 2) + 1 = 0 by decide); simpa [add_smul] using this

lemma zmod2_eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h; simpa [add_assoc, zmod2_add_self_mod y] using this

/-! ### 1. Subcomplex Cochain Gluing and Extension Helpers -/

section MayerVietoris

variable {Y : Type} [TopologicalSpace Y] {P Q : Set Y}

private abbrev mvSub (Y : Type) [TopologicalSpace Y] (P Q : Set Y) : (topSSet Y).Subcomplex :=
  subspaceSubcomplex Y P ⊔ subspaceSubcomplex Y Q

private abbrev mvRelSub (Y : Type) [TopologicalSpace Y] (P Q A : Set Y) :
    ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).Subcomplex :=
  { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex Y A).obj m }
    map := fun f _ hσ => (subspaceSubcomplex Y A).map f hσ }

private lemma mvCov (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) :
    interior P ∪ interior Q = Set.univ := by rw [hP.interior_eq, hQ.interior_eq, hPQ]

def mvInclP : C(↥P, Y) := ⟨Subtype.val, continuous_subtype_val⟩
def mvInclQ : C(↥Q, Y) := ⟨Subtype.val, continuous_subtype_val⟩
def mvInterP : C(↥(P ∩ Q), ↥P) := ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
def mvInterQ : C(↥(P ∩ Q), ↥Q) := ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
private lemma mapsTo_mvInclP (A : Set Y) : Set.MapsTo (mvInclP (P := P)) (Subtype.val ⁻¹' A) A := fun _ h => Set.mem_preimage.mp h
private lemma mapsTo_mvInclQ (A : Set Y) : Set.MapsTo (mvInclQ (Q := Q)) (Subtype.val ⁻¹' A) A := fun _ h => Set.mem_preimage.mp h
private lemma mapsTo_mvInterP (A : Set Y) : Set.MapsTo (mvInterP (P := P) (Q := Q)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
private lemma mapsTo_mvInterQ (A : Set Y) : Set.MapsTo (mvInterQ (P := P) (Q := Q)) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := fun _ h => Set.mem_preimage.mpr (Set.mem_preimage.mp h)
private def liftSimplex {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    (σ : (topSSet X) _⦋n⦌) (hσ : σ ∈ (subspaceSubcomplex X S).obj (op ⦋n⦌)) : (topSSet ↥S) _⦋n⦌ :=
  ((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) t, hσ ⟨t, rfl⟩⟩,
    (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ).continuous).subtype_mk _⟩
private lemma liftSimplex_δ {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ} (σ : (topSSet X) _⦋n + 1⦌) (hσ : σ ∈ (subspaceSubcomplex X S).obj (op ⦋n + 1⦌)) (i : Fin (n + 2)) :
    liftSimplex ((topSSet X).δ i σ) ((subspaceSubcomplex X S).map (SimplexCategory.δ i).op hσ) = (topSSet ↥S).δ i (liftSimplex σ hσ) :=
  ((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
private lemma topSSetMap_val_lift {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ} (σ : (topSSet X) _⦋n⦌) (hσ : σ ∈ (subspaceSubcomplex X S).obj (op ⦋n⦌)) :
    (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) (liftSimplex σ hσ) = σ := ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
private lemma lift_topSSetMap_val {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ} (τ : (topSSet ↥S) _⦋n⦌)
    (hτ : (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) τ ∈ (subspaceSubcomplex X S).obj (op ⦋n⦌)) :
    liftSimplex ((topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app (op ⦋n⦌) τ) hτ = τ := ((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
private def extP {n : ℕ} (η : Mod2Cochain (topSSet ↥(P ∩ Q)) n) : Mod2Cochain (topSSet ↥P) n := by
  classical
  exact fun τ => if h : ∀ t, (((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ) t).1 ∈ Q then
      η (((TopCat.of ↥(P ∩ Q)).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t => ⟨(((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ) t).1,
        Set.mem_inter (((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ) t).2 (h t)⟩,
        (continuous_subtype_val.comp ((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) τ).continuous).subtype_mk _⟩) else 0
private lemma extP_restrict {n : ℕ} (η : Mod2Cochain (topSSet ↥(P ∩ Q)) n) : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n (extP η) = η := by
  classical
  funext τ
  have hQτ : ∀ t, (((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌) ((topSSetMap (mvInterP (P := P) (Q := Q))).app (op ⦋n⦌) τ)) t).1 ∈ Q :=
    fun t => (((TopCat.of ↥(P ∩ Q)).toSSetObjEquiv (op ⦋n⦌) τ) t).2.2
  change extP (P := P) (Q := Q) η ((topSSetMap (mvInterP (P := P) (Q := Q))).app (op ⦋n⦌) τ) = η τ; unfold extP; rw [dif_pos hQτ]
  exact congrArg η (((TopCat.of ↥(P ∩ Q)).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl))
private lemma extP_rel {A : Set Y} {n : ℕ} {η : Mod2Cochain (topSSet ↥(P ∩ Q)) n}
    (hη : η ∈ relCochains (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n) :
    extP (P := P) (Q := Q) η ∈ relCochains (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n := by
  classical rw [relCochains_mem_iff] at hη ⊢; intro τ hτ; unfold extP; split_ifs with hQτ
  · exact hη _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)
  · rfl
private lemma extP_add {n : ℕ} (η₁ η₂ : Mod2Cochain (topSSet ↥(P ∩ Q)) n) : extP (P := P) (Q := Q) (η₁ + η₂) = extP η₁ + extP η₂ := by
  classical funext τ; change extP (η₁ + η₂) τ = extP η₁ τ + extP η₂ τ; unfold extP; split_ifs <;> simp
private lemma extP_smul {n : ℕ} (c : ZMod 2) (η : Mod2Cochain (topSSet ↥(P ∩ Q)) n) : extP (P := P) (Q := Q) (c • η) = c • extP η := by
  classical funext τ; change extP (c • η) τ = c * extP η τ; unfold extP; split_ifs <;> simp
private lemma coboundary_extP_restrict {n : ℕ} (η : Mod2Cochain (topSSet ↥(P ∩ Q)) n) :
    cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (n + 1) (coboundary (topSSet ↥P) n (extP η)) = coboundary (topSSet ↥(P ∩ Q)) n η := by
  rw [cochainMap_coboundary, extP_restrict]
private def glueCochain {n : ℕ} (α : Mod2Cochain (topSSet ↥P) n) (β : Mod2Cochain (topSSet ↥Q) n) :
    Mod2Cochain ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) n := by
  classical exact fun σ => if hPσ : σ.1 ∈ (subspaceSubcomplex Y P).obj (op ⦋n⦌) then α (liftSimplex σ.1 hPσ) else β (liftSimplex σ.1 (σ.2.resolve_left hPσ))
private lemma glueCochain_on_P {n : ℕ} (α : Mod2Cochain (topSSet ↥P) n) (β : Mod2Cochain (topSSet ↥Q) n)
    (σ : ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) _⦋n⦌) (hPσ : σ.1 ∈ (subspaceSubcomplex Y P).obj (op ⦋n⦌)) :
    glueCochain α β σ = α (liftSimplex σ.1 hPσ) := by classical exact dif_pos hPσ
private lemma glueCochain_on_Q {n : ℕ} {α : Mod2Cochain (topSSet ↥P) n} {β : Mod2Cochain (topSSet ↥Q) n}
    (hagree : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n α = cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n β)
    (σ : ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) _⦋n⦌) (hQσ : σ.1 ∈ (subspaceSubcomplex Y Q).obj (op ⦋n⦌)) :
    glueCochain α β σ = β (liftSimplex σ.1 hQσ) := by
  classical unfold glueCochain; split_ifs with hPσ
  · let τI : (topSSet ↥(P ∩ Q)) _⦋n⦌ := liftSimplex σ.1 (by rintro _ ⟨t, rfl⟩; exact Set.mem_inter (hPσ ⟨t, rfl⟩) (hQσ ⟨t, rfl⟩))
    have h1 : (topSSetMap (mvInterP (P := P) (Q := Q))).app (op ⦋n⦌) τI = liftSimplex σ.1 hPσ := ((TopCat.of ↥P).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
    have h2 : (topSSetMap (mvInterQ (P := P) (Q := Q))).app (op ⦋n⦌) τI = liftSimplex σ.1 hQσ := ((TopCat.of ↥Q).toSSetObjEquiv (op ⦋n⦌)).injective (by ext t; rfl)
    have h := congrFun hagree τI; change α _ = β _ at h; rwa [h1, h2] at h
  · rfl
private lemma glueCochain_rel {A : Set Y} {n : ℕ} {α : Mod2Cochain (topSSet ↥P) n} {β : Mod2Cochain (topSSet ↥Q) n}
    (hα : α ∈ relCochains (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n)
    (hβ : β ∈ relCochains (topSSet ↥Q) (subspaceSubcomplex ↥Q (Subtype.val ⁻¹' A)) n) :
    glueCochain (Y := Y) (P := P) (Q := Q) α β ∈ relCochains ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) (mvRelSub Y P Q A) n := by
  classical rw [relCochains_mem_iff] at hα hβ ⊢; intro σ hσ; unfold glueCochain; split_ifs with hPσ
  · exact hα _ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)
  · exact hβ _ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)
private lemma coboundary_glueCochain {n : ℕ} {α : Mod2Cochain (topSSet ↥P) n} {β : Mod2Cochain (topSSet ↥Q) n}
    (hagree : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n α = cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n β) :
    coboundary ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) n (glueCochain α β) = glueCochain (coboundary (topSSet ↥P) n α) (coboundary (topSSet ↥Q) n β) := by
  have hagree_d : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (n + 1) (coboundary (topSSet ↥P) n α) =
      cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (n + 1) (coboundary (topSSet ↥Q) n β) := by rw [cochainMap_coboundary, cochainMap_coboundary, hagree]
  funext σ; rcases σ.2 with hPσ | hQσ
  · rw [glueCochain_on_P _ _ σ hPσ]
    change (∑ i : Fin (n + 2), glueCochain α β (((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ)) = (∑ i : Fin (n + 2), α ((topSSet ↥P).δ i (liftSimplex σ.1 hPσ)))
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ).1 ∈ (subspaceSubcomplex Y P).obj (op ⦋n⦌) :=
      (subspaceSubcomplex Y P).map (SimplexCategory.δ i).op hPσ
    rw [glueCochain_on_P _ _ _ hi]; exact congrArg α (liftSimplex_δ σ.1 hPσ i)
  · rw [glueCochain_on_Q hagree_d σ hQσ]
    change (∑ i : Fin (n + 2), glueCochain α β (((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ)) = (∑ i : Fin (n + 2), β ((topSSet ↥Q).δ i (liftSimplex σ.1 hQσ)))
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}).δ i σ).1 ∈ (subspaceSubcomplex Y Q).obj (op ⦋n⦌) :=
      (subspaceSubcomplex Y Q).map (SimplexCategory.δ i).op hQσ
    rw [glueCochain_on_Q hagree _ hi]; exact congrArg β (liftSimplex_δ σ.1 hQσ i)
private lemma glueCochain_zero_zero {n : ℕ} : glueCochain (Y := Y) (P := P) (Q := Q) (0 : Mod2Cochain (topSSet ↥P) n) 0 = 0 := by
  funext σ; rcases σ.2 with hPσ | hQσ
  · rw [glueCochain_on_P _ _ σ hPσ]; rfl
  · rw [glueCochain_on_Q (by rfl) σ hQσ]; rfl
private def mvSmallToP : topSSet ↥P ⟶ ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) where
  app m := TypeCat.ofHom fun τ => ⟨(topSSetMap (mvInclP (P := P))).app m τ, Or.inl (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥P).toSSetObjEquiv m τ) t).2)⟩
  naturality _ _ _ := by ext τ; apply Subtype.ext; exact congrFun (congrArg (fun φ => φ.hom) ((topSSetMap (mvInclP (P := P))).naturality _)) τ
private def mvSmallToQ : topSSet ↥Q ⟶ ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) where
  app m := TypeCat.ofHom fun τ => ⟨(topSSetMap (mvInclQ (Q := Q))).app m τ, Or.inr (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥Q).toSSetObjEquiv m τ) t).2)⟩
  naturality _ _ _ := by ext τ; apply Subtype.ext; exact congrFun (congrArg (fun φ => φ.hom) ((topSSetMap (mvInclQ (Q := Q))).naturality _)) τ
private lemma cochainMap_mvSmallToP_glue {n : ℕ} (α : Mod2Cochain (topSSet ↥P) n) (β : Mod2Cochain (topSSet ↥Q) n) :
    cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) n (glueCochain α β) = α := by
  funext τ; change glueCochain α β _ = α τ; rw [glueCochain_on_P _ _ _ (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥P).toSSetObjEquiv _ τ) t).2)]
  exact congrArg α (lift_topSSetMap_val τ _)
private lemma cochainMap_mvSmallToQ_glue {n : ℕ} {α : Mod2Cochain (topSSet ↥P) n} {β : Mod2Cochain (topSSet ↥Q) n}
    (hagree : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n α = cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n β) :
    cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) n (glueCochain α β) = β := by
  funext τ; change glueCochain α β _ = β τ; rw [glueCochain_on_Q hagree _ (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥Q).toSSetObjEquiv _ τ) t).2)]
  exact congrArg β (lift_topSSetMap_val τ _)
private lemma glueCochain_of_small {n : ℕ} (γ : Mod2Cochain ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) n) :
    glueCochain (cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) n γ) (cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) n γ) = γ := by
  classical funext σ; unfold glueCochain; split_ifs with hPσ
  · exact congrArg γ (Subtype.ext (topSSetMap_val_lift σ.1 hPσ))
  · exact congrArg γ (Subtype.ext (topSSetMap_val_lift σ.1 (σ.2.resolve_left hPσ)))

/-! ### 2. Mayer–Vietoris Maps and Exactness -/

/-- Mayer–Vietoris restriction `H^n(Y, A) → H^n(P, A∩P) × H^n(Q, A∩Q)`. -/
def mvRestr (A : Set Y) (n : ℕ) : topRelCohomology Y A n →ₗ[ZMod 2]
    topRelCohomology ↥P (Subtype.val ⁻¹' A) n × topRelCohomology ↥Q (Subtype.val ⁻¹' A) n :=
  LinearMap.prod (topRelCohomologyMap (mvInclP (P := P)) (mapsTo_mvInclP A) n) (topRelCohomologyMap (mvInclQ (Q := Q)) (mapsTo_mvInclQ A) n)

/-- Mayer–Vietoris difference (sum mod 2) `H^n(P, A∩P) × H^n(Q, A∩Q) → H^n(P∩Q, A∩P∩Q)`. -/
def mvDiff (A : Set Y) (n : ℕ) : topRelCohomology ↥P (Subtype.val ⁻¹' A) n × topRelCohomology ↥Q (Subtype.val ⁻¹' A) n →ₗ[ZMod 2]
    topRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' A) n where
  toFun xy := topRelCohomologyMap (mvInterP (P := P) (Q := Q)) (mapsTo_mvInterP A) n xy.1 +
    topRelCohomologyMap (mvInterQ (P := P) (Q := Q)) (mapsTo_mvInterQ A) n xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c xy := by simp [smul_add]

private lemma glue_coboundary_extP_agree {A : Set Y} {n : ℕ}
    (η : relCocycles (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n) :
    cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (n + 1) (coboundary (topSSet ↥P) n (extP η.1)) =
      cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (n + 1) 0 := by rw [coboundary_extP_restrict, η.2.2]; rfl

private def mvDeltaSmall (A : Set Y) (n : ℕ) : topRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' A) n →ₗ[ZMod 2]
    RelCohomology ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) (mvRelSub Y P Q A) (n + 1) :=
  Submodule.liftQ _
    ({ toFun := fun η => relCohomologyMk _ _ (n + 1) ⟨glueCochain (coboundary (topSSet ↥P) n (extP η.1)) 0,
          glueCochain_rel (A := A) (coboundary_mem_relCochains _ _ (extP_rel (A := A) η.2.1)) (Submodule.zero_mem _),
          by change coboundary _ (n + 1) (glueCochain _ 0) = 0
             rw [coboundary_glueCochain (glue_coboundary_extP_agree η), coboundary_coboundary, map_zero]; exact glueCochain_zero_zero⟩
       map_add' := fun η₁ η₂ => congrArg (relCohomologyMk _ _ (n + 1)) (Subtype.ext (funext fun σ => by
         rcases σ.2 with hPσ | hQσ
         · change glueCochain (coboundary _ n (extP (η₁.1 + η₂.1))) 0 σ = glueCochain (coboundary _ n (extP η₁.1)) 0 σ + glueCochain (coboundary _ n (extP η₂.1)) 0 σ
           rw [glueCochain_on_P _ _ σ hPσ, glueCochain_on_P _ _ σ hPσ, glueCochain_on_P _ _ σ hPσ, extP_add, map_add]; rfl
         · change glueCochain (coboundary _ n (extP (η₁ + η₂).1)) 0 σ = glueCochain (coboundary _ n (extP η₁.1)) 0 σ + glueCochain (coboundary _ n (extP η₂.1)) 0 σ
           rw [glueCochain_on_Q (glue_coboundary_extP_agree (η₁ + η₂)) σ hQσ, glueCochain_on_Q (glue_coboundary_extP_agree η₁) σ hQσ,
             glueCochain_on_Q (glue_coboundary_extP_agree η₂) σ hQσ]; simp))
       map_smul' := fun c η => congrArg (relCohomologyMk _ _ (n + 1)) (Subtype.ext (funext fun σ => by
         rcases σ.2 with hPσ | hQσ
         · change glueCochain (coboundary _ n (extP (c • η.1))) 0 σ = c * glueCochain (coboundary _ n (extP η.1)) 0 σ
           rw [glueCochain_on_P _ _ σ hPσ, glueCochain_on_P _ _ σ hPσ, extP_smul, map_smul]; rfl
         · change glueCochain (coboundary _ n (extP (c • η).1)) 0 σ = c • glueCochain (coboundary _ n (extP η.1)) 0 σ
           rw [glueCochain_on_Q (glue_coboundary_extP_agree (c • η)) σ hQσ, glueCochain_on_Q (glue_coboundary_extP_agree η) σ hQσ]; simp)) } :
      relCocycles (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n →ₗ[ZMod 2] _)
    (by
      cases n with
      | zero => rintro _ rfl; simp
      | succ k =>
        rintro _ ⟨ζ, rfl⟩
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨glueCochain (extP (coboundary _ k ζ.1) + coboundary _ k (extP ζ.1)) 0,
          glueCochain_rel (A := A) (Submodule.add_mem _ (extP_rel (A := A) (coboundary_mem_relCochains _ _ ζ.2))
            (coboundary_mem_relCochains _ _ (extP_rel (A := A) ζ.2))) (Submodule.zero_mem _)⟩, Subtype.ext ?_⟩
        have hag : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (k + 1) (extP (coboundary _ k ζ.1) + coboundary _ k (extP ζ.1)) =
            cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (k + 1) 0 := by
          funext τ; change cochainMap _ _ (extP (coboundary _ k ζ.1)) τ + cochainMap _ _ (coboundary _ k (extP ζ.1)) τ = 0
          rw [extP_restrict, coboundary_extP_restrict]; exact zmod2_add_self _
        change coboundary _ (k + 1) (glueCochain _ 0) = glueCochain (coboundary _ (k + 1) (extP (coboundary _ k ζ.1))) 0
        rw [coboundary_glueCochain hag, map_add, coboundary_coboundary, add_zero, map_zero])

/-- Mayer–Vietoris connecting homomorphism `δ_MV : H^n(P∩Q, A∩P∩Q) → H^{n+1}(Y, A)`. -/
def mvDelta (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    topRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' A) n →ₗ[ZMod 2] topRelCohomology Y A (n + 1) :=
  (openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).symm.toLinearMap.comp (mvDeltaSmall (Y := Y) (P := P) (Q := Q) A n)

private lemma mvRestr_factor (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) (x : topRelCohomology Y A n) :
    mvRestr (P := P) (Q := Q) A n x =
      (relCohomologyMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) (fun _ _ h => by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩) n (openCoverRelEquiv (mvCov hP hQ hPQ) A n x),
       relCohomologyMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) (fun _ _ h => by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩) n (openCoverRelEquiv (mvCov hP hQ hPQ) A n x)) :=
  Quotient.inductionOn' x fun _ => rfl

/-- In degree `0`, `mvRestr` is injective. -/
theorem mvRestr_zero_inj (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) :
    Function.Injective (mvRestr (P := P) (Q := Q) A 0) := by
  intro x₁ x₂ h; apply (openCoverRelEquiv (mvCov hP hQ hPQ) A 0).injective
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  rw [mvRestr_factor hP hQ hPQ A 0 x₁, mvRestr_factor hP hQ hPQ A 0 x₂] at h1 h2; dsimp only at h1 h2
  refine Quotient.inductionOn₂' (openCoverRelEquiv (mvCov hP hQ hPQ) A 0 x₁)
    (openCoverRelEquiv (mvCov hP hQ hPQ) A 0 x₂) (fun γ₁ γ₂ h1 h2 => ?_) h1 h2
  have hp : cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) 0 γ₁.1 =
      cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) 0 γ₂.1 :=
    sub_eq_zero.mp (congrArg Subtype.val ((Submodule.Quotient.eq _).mp h1))
  have hq : cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) 0 γ₁.1 =
      cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) 0 γ₂.1 :=
    sub_eq_zero.mp (congrArg Subtype.val ((Submodule.Quotient.eq _).mp h2))
  exact congrArg (relCohomologyMk _ _ 0) (Subtype.ext (by
    rw [← glueCochain_of_small γ₁.1, ← glueCochain_of_small γ₂.1, hp, hq]))

/-- Exactness of Mayer–Vietoris at `H^n(P, A∩P) × H^n(Q, A∩Q)`. -/
theorem mv_exact_at_prod (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    LinearMap.ker (mvDiff (P := P) (Q := Q) A n) = LinearMap.range (mvRestr (P := P) (Q := Q) A n) := by
  apply le_antisymm
  · rintro ⟨x, y⟩ hxy; refine Quotient.inductionOn₂' x y (fun α β h => ?_) hxy
    have hbdry := (Submodule.Quotient.mk_eq_zero _).mp (show relCohomologyMk _ _ n _ = 0 from h)
    have hex : ∃ α' : relCocycles (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n,
        relCohomologyMk _ _ n α' = relCohomologyMk _ _ n α ∧
        cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n α'.1 =
          cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n β.1 := by
      cases n with
      | zero => exact ⟨α, rfl, zmod2_eq_of_add_eq_zero (congrArg Subtype.val (show _ = 0 from hbdry))⟩
      | succ k =>
        rcases hbdry with ⟨θ, hθ⟩
        refine ⟨⟨α.1 + coboundary (topSSet ↥P) k (extP θ.1),
          Submodule.add_mem _ α.2.1 (coboundary_mem_relCochains _ _ (extP_rel (A := A) θ.2)),
          by change coboundary _ _ _ = 0; rw [map_add, α.2.2, coboundary_coboundary, add_zero]⟩, ?_, ?_⟩
        · symm; rw [← sub_eq_zero]; exact (Submodule.Quotient.mk_eq_zero _).mpr
            ⟨⟨extP θ.1, extP_rel (A := A) θ.2⟩, Subtype.ext (funext fun σ => by
              change coboundary _ k (extP θ.1) σ = α.1 σ - (α.1 σ + coboundary _ k (extP θ.1) σ)
              rw [zmod2_sub_eq_add, ← add_assoc, zmod2_add_self, zero_add])⟩
        · have hθ' : coboundary (topSSet ↥(P ∩ Q)) k θ.1 =
              cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (k + 1) α.1 +
              cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (k + 1) β.1 := congrArg Subtype.val hθ
          funext τ; change cochainMap _ _ α.1 τ + cochainMap _ _ (coboundary _ k (extP θ.1)) τ = cochainMap _ _ β.1 τ
          rw [coboundary_extP_restrict, hθ', Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]
    rcases hex with ⟨α', hα', hagree⟩
    let γ : relCocycles ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) (mvRelSub Y P Q A) n :=
      ⟨glueCochain α'.1 β.1, glueCochain_rel (A := A) α'.2.1 β.2.1, by
        change coboundary _ n (glueCochain α'.1 β.1) = 0
        rw [coboundary_glueCochain hagree, α'.2.2, β.2.2]; exact glueCochain_zero_zero⟩
    refine ⟨(openCoverRelEquiv (mvCov hP hQ hPQ) A n).symm (relCohomologyMk _ _ n γ), ?_⟩
    rw [mvRestr_factor hP hQ hPQ A n, (openCoverRelEquiv (mvCov hP hQ hPQ) A n).apply_symm_apply]
    exact Prod.ext ((congrArg (relCohomologyMk _ _ n) (Subtype.ext (cochainMap_mvSmallToP_glue α'.1 β.1))).trans hα')
      (congrArg (relCohomologyMk _ _ n) (Subtype.ext (cochainMap_mvSmallToQ_glue hagree)))
  · rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    have hcompP : topRelCohomologyMap (mvInterP (P := P) (Q := Q)) (mapsTo_mvInterP A) n
        (topRelCohomologyMap (mvInclP (P := P)) (mapsTo_mvInclP A) n x) =
        topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => Set.mem_preimage.mp h) n x :=
      Quotient.inductionOn' x fun α => congrArg (relCohomologyMk _ _ n) (Subtype.ext (funext fun σ =>
        congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl))))
    have hcompQ : topRelCohomologyMap (mvInterQ (P := P) (Q := Q)) (mapsTo_mvInterQ A) n
        (topRelCohomologyMap (mvInclQ (Q := Q)) (mapsTo_mvInclQ A) n x) =
        topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => Set.mem_preimage.mp h) n x :=
      Quotient.inductionOn' x fun α => congrArg (relCohomologyMk _ _ n) (Subtype.ext (funext fun σ =>
        congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl))))
    change topRelCohomologyMap (mvInterP (P := P) (Q := Q)) (mapsTo_mvInterP A) n
        (topRelCohomologyMap (mvInclP (P := P)) (mapsTo_mvInclP A) n x) +
      topRelCohomologyMap (mvInterQ (P := P) (Q := Q)) (mapsTo_mvInterQ A) n
        (topRelCohomologyMap (mvInclQ (Q := Q)) (mapsTo_mvInclQ A) n x) = 0
    rw [hcompP, hcompQ]; exact zmod2_add_self_mod _

/-- Exactness of Mayer–Vietoris at `H^n(P∩Q, A∩P∩Q)`. -/
theorem mv_exact_at_inter (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    LinearMap.ker (mvDelta hP hQ hPQ A n) = LinearMap.range (mvDiff (P := P) (Q := Q) A n) := by
  apply le_antisymm
  · intro x hx
    have hx' : mvDeltaSmall (Y := Y) (P := P) (Q := Q) A n x = 0 :=
      (openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).symm.injective (hx.trans (map_zero _).symm)
    refine Quotient.inductionOn' x (fun η hη => ?_) hx'
    rcases (Submodule.Quotient.mk_eq_zero _).mp hη with ⟨ξ, hξ⟩
    have hξ' : coboundary ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) n ξ.1 =
        glueCochain (coboundary (topSSet ↥P) n (extP η.1)) 0 := congrArg Subtype.val hξ
    have hξP : coboundary (topSSet ↥P) n (cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) n ξ.1) =
        coboundary (topSSet ↥P) n (extP η.1) := by rw [← cochainMap_coboundary, hξ', cochainMap_mvSmallToP_glue]
    have hξQ : coboundary (topSSet ↥Q) n (cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) n ξ.1) = 0 := by
      rw [← cochainMap_coboundary, hξ', cochainMap_mvSmallToQ_glue (glue_coboundary_extP_agree η)]
    let α : relCocycles (topSSet ↥P) (subspaceSubcomplex ↥P (Subtype.val ⁻¹' A)) n :=
      ⟨extP η.1 + cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) n ξ.1,
       Submodule.add_mem _ (extP_rel (A := A) η.2.1) ((relCochains_mem_iff _ _ _).mpr fun τ hτ =>
         (relCochains_mem_iff _ _ _).mp ξ.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)),
       by change coboundary _ _ _ = 0; rw [map_add, hξP]; funext τ; exact zmod2_add_self _⟩
    let β : relCocycles (topSSet ↥Q) (subspaceSubcomplex ↥Q (Subtype.val ⁻¹' A)) n :=
      ⟨cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) n ξ.1,
       (relCochains_mem_iff _ _ _).mpr fun τ hτ => (relCochains_mem_iff _ _ _).mp ξ.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩), hξQ⟩
    refine ⟨(relCohomologyMk _ _ n α, relCohomologyMk _ _ n β), congrArg (relCohomologyMk _ _ n) (Subtype.ext (funext fun τ => ?_))⟩
    have hξeq : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n (cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) n ξ.1) τ =
        cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n (cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) n ξ.1) τ :=
      congrArg ξ.1 (Subtype.ext (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl)))
    change cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n (extP η.1) τ +
      cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n (cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) n ξ.1) τ +
      cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n (cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) n ξ.1) τ = η.1 τ
    rw [extP_restrict, hξeq, add_assoc, zmod2_add_self, add_zero]
  · rintro _ ⟨⟨x, y⟩, rfl⟩; rw [LinearMap.mem_ker]
    refine (openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).injective ?_
    change (openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1))
      ((openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).symm (mvDeltaSmall A n
        (topRelCohomologyMap (mvInterP (P := P) (Q := Q)) (mapsTo_mvInterP A) n x +
         topRelCohomologyMap (mvInterQ (P := P) (Q := Q)) (mapsTo_mvInterQ A) n y))) = _
    rw [(openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).apply_symm_apply, map_zero, map_add]
    refine Quotient.inductionOn₂' x y fun α β => ?_
    have hA0 : mvDeltaSmall (Y := Y) (P := P) (Q := Q) A n (topRelCohomologyMap (mvInterP (P := P) (Q := Q)) (mapsTo_mvInterP A) n (relCohomologyMk _ _ n α)) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨glueCochain (extP (cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n α.1) + α.1) 0,
        glueCochain_rel (A := A) (Submodule.add_mem _ (extP_rel (A := A) ((relCochains_mem_iff _ _ _).mpr fun τ hτ =>
          (relCochains_mem_iff _ _ _).mp α.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩))) α.2.1) (Submodule.zero_mem _)⟩, Subtype.ext ?_⟩
      have hag : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n (extP (cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n α.1) + α.1) =
          cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n 0 := by
        funext τ; change cochainMap _ n (extP _) τ + cochainMap _ n α.1 τ = 0; rw [extP_restrict]; exact zmod2_add_self _
      change coboundary _ n (glueCochain _ 0) = glueCochain _ 0; rw [coboundary_glueCochain hag, map_add, α.2.2, add_zero, map_zero]; rfl
    have hB0 : mvDeltaSmall (Y := Y) (P := P) (Q := Q) A n (topRelCohomologyMap (mvInterQ (P := P) (Q := Q)) (mapsTo_mvInterQ A) n (relCohomologyMk _ _ n β)) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨glueCochain (extP (cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n β.1)) β.1,
        glueCochain_rel (A := A) (extP_rel (A := A) ((relCochains_mem_iff _ _ _).mpr fun τ hτ =>
          (relCochains_mem_iff _ _ _).mp β.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩))) β.2.1⟩, Subtype.ext ?_⟩
      change coboundary _ n (glueCochain _ β.1) = glueCochain _ 0; rw [coboundary_glueCochain (extP_restrict _), β.2.2]; rfl
    exact (congrArg₂ (· + ·) hA0 hB0).trans (add_zero 0)

/-- Exactness of Mayer–Vietoris at `H^{n+1}(Y, A)`. -/
theorem mv_exact_at_union (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (A : Set Y) (n : ℕ) :
    LinearMap.ker (mvRestr (P := P) (Q := Q) A (n + 1)) = LinearMap.range (mvDelta hP hQ hPQ A n) := by
  apply le_antisymm
  · intro x hx
    have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
    rw [mvRestr_factor hP hQ hPQ A (n + 1) x] at h1 h2; dsimp only at h1 h2
    generalize hx' : openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1) x = y at h1 h2
    refine Quotient.inductionOn' y (fun γ h1 h2 hx' => ?_) h1 h2 hx'
    rcases (Submodule.Quotient.mk_eq_zero _).mp h1 with ⟨α, hα⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp h2 with ⟨β, hβ⟩
    have hα' : coboundary (topSSet ↥P) n α.1 = cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1 := congrArg Subtype.val hα
    have hβ' : coboundary (topSSet ↥Q) n β.1 = cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1 := congrArg Subtype.val hβ
    let η : relCocycles (topSSet ↥(P ∩ Q)) (subspaceSubcomplex ↥(P ∩ Q) (Subtype.val ⁻¹' A)) n :=
      ⟨cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n α.1 + cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n β.1,
       Submodule.add_mem _
         ((relCochains_mem_iff _ _ _).mpr fun τ hτ => (relCochains_mem_iff _ _ _).mp α.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩))
         ((relCochains_mem_iff _ _ _).mpr fun τ hτ => (relCochains_mem_iff _ _ _).mp β.2 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)),
       by
         change coboundary _ n _ = 0
         rw [map_add, ← cochainMap_coboundary, ← cochainMap_coboundary, hα', hβ']
         funext τ; change cochainMap _ _ (cochainMap _ _ γ.1) τ + cochainMap _ _ (cochainMap _ _ γ.1) τ = 0
         have hsame : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (n + 1) (cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) τ =
             cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (n + 1) (cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) τ :=
           congrArg γ.1 (Subtype.ext (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl)))
         rw [hsame]; exact zmod2_add_self _⟩
    refine ⟨relCohomologyMk _ _ n η, (openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).injective ?_⟩
    rw [mvDelta, LinearMap.comp_apply, LinearEquiv.coe_coe, (openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).apply_symm_apply, hx']
    have hag : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) n (extP η.1 + α.1) =
        cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) n β.1 := by
      funext τ; change cochainMap _ n (extP η.1) τ + cochainMap _ n α.1 τ = cochainMap _ n β.1 τ
      rw [extP_restrict]; change (cochainMap _ n α.1 τ + cochainMap _ n β.1 τ) + cochainMap _ n α.1 τ = _
      rw [add_comm (cochainMap _ n α.1 τ), add_assoc, zmod2_add_self, add_zero]
    rw [← sub_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨glueCochain (extP η.1 + α.1) β.1,
      glueCochain_rel (A := A) (Submodule.add_mem _ (extP_rel (A := A) η.2.1) α.2) β.2⟩, Subtype.ext ?_⟩
    change coboundary _ n (glueCochain (extP η.1 + α.1) β.1) = glueCochain (coboundary _ n (extP η.1)) 0 - γ.1
    rw [coboundary_glueCochain hag, map_add, hα', hβ']
    funext σ; rcases σ.2 with hPσ | hQσ
    · rw [glueCochain_on_P _ _ σ hPσ]; change _ + _ = glueCochain _ 0 σ - γ.1 σ; rw [glueCochain_on_P _ _ σ hPσ, zmod2_sub_eq_add]
      have hγP : cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1 (liftSimplex σ.1 hPσ) = γ.1 σ :=
        congrArg γ.1 (Subtype.ext (topSSetMap_val_lift σ.1 hPσ))
      rw [hγP]
    · have hag0 : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (n + 1) (coboundary (topSSet ↥P) n (extP η.1)) =
          cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (n + 1) 0 := by rw [coboundary_extP_restrict, η.2.2]; rfl
      have hag1 : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (n + 1)
            (coboundary (topSSet ↥P) n (extP η.1) + cochainMap (mvSmallToP (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) =
          cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (n + 1)
            (cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1) := by
        funext τ; change cochainMap _ _ (coboundary _ n (extP η.1)) τ + _ = _
        rw [coboundary_extP_restrict, η.2.2]; change 0 + _ = _; rw [zero_add]
        exact congrArg γ.1 (Subtype.ext (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl)))
      rw [glueCochain_on_Q hag1 σ hQσ]; change _ = glueCochain _ 0 σ - γ.1 σ; rw [glueCochain_on_Q hag0 σ hQσ, zmod2_sub_eq_add]
      have hγQ : cochainMap (mvSmallToQ (Y := Y) (P := P) (Q := Q)) (n + 1) γ.1 (liftSimplex σ.1 hQσ) = γ.1 σ :=
        congrArg γ.1 (Subtype.ext (topSSetMap_val_lift σ.1 hQσ))
      rw [hγQ]; change γ.1 σ = 0 + γ.1 σ; rw [zero_add]
  · rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    rw [mvRestr_factor hP hQ hPQ A (n + 1), mvDelta, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (openCoverRelEquiv (mvCov hP hQ hPQ) A (n + 1)).apply_symm_apply]
    refine Quotient.inductionOn' x fun η => Prod.ext ?_ ?_
    · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨extP η.1, extP_rel (A := A) η.2.1⟩,
        Subtype.ext (cochainMap_mvSmallToP_glue _ 0).symm⟩
    · have hag : cochainMap (topSSetMap (mvInterP (P := P) (Q := Q))) (n + 1) (coboundary (topSSet ↥P) n (extP η.1)) =
          cochainMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (n + 1) 0 := by rw [coboundary_extP_restrict, η.2.2]; rfl
      exact congrArg (relCohomologyMk _ _ (n + 1)) (Subtype.ext (cochainMap_mvSmallToQ_glue hag))

/-! ### 3. Compatibility of `mvDelta` with `cupRelRight` -/

private lemma relCohomologyCast_eq_mk_iff {S : SSet.{0}} {B : S.Subcomplex} {k l : ℕ} (h : k = l) (c : relCocycles S B k) (d : relCocycles S B l) :
    relCohomologyCast S B h (relCohomologyMk S B k c) = relCohomologyMk S B l d ↔ relCohomologyMk S B k c = relCohomologyCast S B h.symm (relCohomologyMk S B l d) := by subst h; rfl
private lemma cochainCast_mem_relCocycles {S : SSet.{0}} {B : S.Subcomplex} {k l : ℕ} (h : k = l) (c : relCocycles S B k) : cochainCast S h c.1 ∈ relCocycles S B l := by subst h; simp [cochainCast, c.2]
private lemma relCohomologyCast_mk' {S : SSet.{0}} {B : S.Subcomplex} {k l : ℕ} (h : k = l) (c : relCocycles S B k) :
    relCohomologyCast S B h (relCohomologyMk S B k c) = relCohomologyMk S B l ⟨cochainCast S h c.1, cochainCast_mem_relCocycles h c⟩ := by subst h; simp [relCohomologyCast, cochainCast]

/-- Compatibility of `mvDelta` with `cupRelRight` along a continuous projection `π : E_Y → Y`. -/
theorem mvDelta_cupRelRight (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ)
    {E_Y : Type} [TopologicalSpace E_Y] (π : C(E_Y, Y)) (A_E : Set E_Y) {m r : ℕ}
    (u : topRelCohomology E_Y A_E r)
    (x : topRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' (∅ : Set Y)) m) :
    let PE := π ⁻¹' P; let QE := π ⁻¹' Q
    let hPE : IsOpen PE := hP.preimage π.continuous; let hQE : IsOpen QE := hQ.preimage π.continuous
    let hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
    let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
    relCohomologyCast (topSSet E_Y) (subspaceSubcomplex E_Y A_E) (show (m + r) + 1 = (m + 1) + r by omega)
      (mvDelta hPE hQE hPQE A_E (m + r)
        (cupRelRight (topSSet ↥(PE ∩ QE)) (subspaceSubcomplex ↥(PE ∩ QE) (Subtype.val ⁻¹' A_E))
          (Mod2CapProduct.cohomologyMap (topSSetMap πI) m (topRelCohomologyEmptyEquiv ↥(P ∩ Q) m x))
          (topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => Set.mem_preimage.mp h) r u))) =
    cupRelRight (topSSet E_Y) (subspaceSubcomplex E_Y A_E)
      (Mod2CapProduct.cohomologyMap (topSSetMap π) (m + 1) (topRelCohomologyEmptyEquiv Y (m + 1) (mvDelta hP hQ hPQ ∅ m x))) u := by
  intro PE QE hPE hQE hPQE πI
  have hcast : ∀ {k l : ℕ} (h : k = l) (z : topRelCohomology E_Y A_E k),
      openCoverRelEquiv (mvCov hPE hQE hPQE) A_E l (relCohomologyCast (topSSet E_Y) (subspaceSubcomplex E_Y A_E) h z) =
        relCohomologyCast _ _ h (openCoverRelEquiv (mvCov hPE hQE hPQE) A_E k z) := by rintro _ _ rfl _; rfl
  apply (openCoverRelEquiv (mvCov hPE hQE hPQE) A_E ((m + 1) + r)).injective
  rw [hcast]
  have hmv : ∀ z, openCoverRelEquiv (mvCov hPE hQE hPQE) A_E ((m + r) + 1) (mvDelta hPE hQE hPQE A_E (m + r) z) =
      mvDeltaSmall (Y := E_Y) (P := PE) (Q := QE) A_E (m + r) z := fun z =>
    (openCoverRelEquiv (mvCov hPE hQE hPQE) A_E ((m + r) + 1)).apply_symm_apply _
  rw [hmv]
  refine Quotient.inductionOn₂' x u fun η ω => ?_
  let πS : ((mvSub E_Y PE QE : (topSSet E_Y).Subcomplex) : SSet.{0}) ⟶ ((mvSub Y P Q : (topSSet Y).Subcomplex) : SSet.{0}) :=
    { app := fun k => TypeCat.ofHom fun σ => ⟨(topSSetMap π).app k σ.1,
        σ.2.elim (fun h => Or.inl (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩))
          (fun h => Or.inr (by rintro _ ⟨t, rfl⟩; exact h ⟨t, rfl⟩))⟩
      naturality := fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv _).injective; ext t; rfl }
  have hRHS : openCoverRelEquiv (mvCov hPE hQE hPQE) A_E ((m + 1) + r)
      (cupRelRight (topSSet E_Y) (subspaceSubcomplex E_Y A_E)
        (Mod2CapProduct.cohomologyMap (topSSetMap π) (m + 1)
          (topRelCohomologyEmptyEquiv Y (m + 1) (mvDelta hP hQ hPQ ∅ m (relCohomologyMk _ _ m η))))
        (relCohomologyMk _ _ r ω)) =
      cupRelRight _ (mvRelSub E_Y PE QE A_E)
        (Mod2CapProduct.cohomologyMap πS (m + 1)
          (relCohomologyBotEquiv _ (m + 1) (relCohomologySubCast (by ext k σ; simp [subspaceSubcomplex]) (m + 1)
            (mvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (relCohomologyMk _ _ m η)))))
        (relCohomologyMap (mvSub E_Y PE QE).ι (fun _ _ h => h) r (relCohomologyMk _ _ r ω)) := by
    have hπ : openCoverRelEquiv (mvCov hP hQ hPQ) ∅ (m + 1) (mvDelta hP hQ hPQ ∅ m (relCohomologyMk _ _ m η)) =
        mvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (relCohomologyMk _ _ m η) :=
      (openCoverRelEquiv (mvCov hP hQ hPQ) ∅ (m + 1)).apply_symm_apply _
    generalize mvDelta hP hQ hPQ ∅ m (relCohomologyMk _ _ m η) = δx at hπ ⊢
    rw [← hπ]; refine Quotient.inductionOn' δx fun δ => ?_
    have hsub : relCohomologySubCast (by ext k σ; simp [subspaceSubcomplex]; rfl) (m + 1)
        (openCoverRelEquiv (mvCov hP hQ hPQ) ∅ (m + 1) (relCohomologyMk _ _ (m + 1) δ)) =
        relCohomologyMk _ ⊥ (m + 1) ⟨cochainMap (mvSub Y P Q).ι (m + 1) δ.1,
          by funext ⟨_, h⟩; exact False.elim h, by change coboundary _ _ _ = 0; rw [← cochainMap_coboundary, δ.2.2]; rfl⟩ :=
      relCohomologySubCast_mk _ (m + 1) _
    have hbot : topRelCohomologyEmptyEquiv Y (m + 1) (relCohomologyMk _ _ (m + 1) δ) =
        cohomologyMk (topSSet Y) (m + 1) ⟨δ.1, δ.2.2⟩ := rfl
    exact (congrArg (fun t => openCoverRelEquiv (mvCov hPE hQE hPQE) A_E ((m + 1) + r)
      (cupRelRight (topSSet E_Y) (subspaceSubcomplex E_Y A_E)
        (Mod2CapProduct.cohomologyMap (topSSetMap π) (m + 1) t) (relCohomologyMk _ _ r ω))) hbot).trans
      ((congrArg (relCohomologyMk _ _ ((m + 1) + r)) (Subtype.ext rfl)).trans
        (congrArg (fun t => cupRelRight _ (mvRelSub E_Y PE QE A_E)
          (Mod2CapProduct.cohomologyMap πS (m + 1) (relCohomologyBotEquiv _ (m + 1) t))
          (relCohomologyMap (mvSub E_Y PE QE).ι (fun _ _ h => h) r (relCohomologyMk _ _ r ω))) hsub).symm)
  refine Eq.trans ?_ hRHS.symm
  let πP : C(↥PE, ↥P) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let uP : Mod2Cochain (topSSet ↥PE) r := cochainMap (topSSetMap (mvInclP (P := PE))) r ω.1
  let e1 : Mod2Cochain (topSSet ↥PE) (m + r) :=
    extP (P := PE) (Q := QE) (cochainCup (topSSet ↥(PE ∩ QE)) (cochainMap (topSSetMap πI) m η.1)
      (cochainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r ω.1))
  let e2 : Mod2Cochain (topSSet ↥PE) (m + r) := cochainCup (topSSet ↥PE) (cochainMap (topSSetMap πP) m (extP η.1)) uP
  have hdiff_inter : cochainMap (topSSetMap (mvInterP (P := PE) (Q := QE))) (m + r) (e1 + e2) = 0 := by
    funext τ; change cochainMap _ _ e1 τ + cochainMap _ _ e2 τ = 0; rw [extP_restrict]
    have h2 : cochainMap (topSSetMap (mvInterP (P := PE) (Q := QE))) (m + r) e2 τ =
        cochainCup (topSSet ↥(PE ∩ QE)) (cochainMap (topSSetMap πI) m η.1)
          (cochainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r ω.1) τ := by
      change cochainMap _ m (extP η.1) _ * uP _ = _ * _; congr 1
      have hre := congrFun (extP_restrict (P := P) (Q := Q) η.1)
        ((topSSetMap πI).app (op ⦋m⦌) ((topSSet ↥(PE ∩ QE)).map (frontFace m r).op τ))
      exact (congrArg (extP η.1) (((TopCat.of ↥P).toSSetObjEquiv _).injective (by ext t; rfl))).trans hre
    rw [h2]; exact zmod2_add_self _
  have he2_rel : e2 ∈ relCochains (topSSet ↥PE) (subspaceSubcomplex ↥PE (Subtype.val ⁻¹' A_E)) (m + r) :=
    cochainCup_mem_relCochains_right _ _ _ ((relCochains_mem_iff _ _ _).mpr fun τ hτ =>
      (relCochains_mem_iff _ _ _).mp ω.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩))
  have he1_rel : e1 ∈ relCochains (topSSet ↥PE) (subspaceSubcomplex ↥PE (Subtype.val ⁻¹' A_E)) (m + r) :=
    extP_rel (A := A_E) (cochainCup_mem_relCochains_right _ _ _ ((relCochains_mem_iff _ _ _).mpr fun τ hτ =>
      (relCochains_mem_iff _ _ _).mp ω.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩)))
  have hη_bot : topRelCohomologyEmptyEquiv ↥(P ∩ Q) m (relCohomologyMk _ _ m η) = cohomologyMk _ m ⟨η.1, η.2.2⟩ := rfl
  have hsubR : relCohomologySubCast (by ext k σ; simp [subspaceSubcomplex]) (m + 1)
      (mvDeltaSmall (Y := Y) (P := P) (Q := Q) ∅ m (relCohomologyMk _ _ m η)) =
      relCohomologyMk _ ⊥ (m + 1) ⟨glueCochain (coboundary (topSSet ↥P) m (extP η.1)) 0,
        by funext ⟨_, h⟩; exact False.elim h,
        by change coboundary _ (m + 1) (glueCochain _ 0) = 0
           rw [coboundary_glueCochain (glue_coboundary_extP_agree η), coboundary_coboundary, map_zero]
           exact glueCochain_zero_zero⟩ := relCohomologySubCast_mk _ (m + 1) _
  refine (congrArg (fun t => relCohomologyCast _ _ (show (m + r) + 1 = (m + 1) + r by omega)
    (mvDeltaSmall (Y := E_Y) (P := PE) (Q := QE) A_E (m + r)
      (cupRelRight (topSSet ↥(PE ∩ QE)) (subspaceSubcomplex ↥(PE ∩ QE) (Subtype.val ⁻¹' A_E))
        (Mod2CapProduct.cohomologyMap (topSSetMap πI) m t)
        (topRelCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => Set.mem_preimage.mp h) r
          (relCohomologyMk _ _ r ω))))) hη_bot).trans
    (Eq.trans ?_ (congrArg (fun t => cupRelRight _ (mvRelSub E_Y PE QE A_E)
      (Mod2CapProduct.cohomologyMap πS (m + 1) (relCohomologyBotEquiv _ (m + 1) t))
      (relCohomologyMap (mvSub E_Y PE QE).ι (fun _ _ h => h) r (relCohomologyMk _ _ r ω))) hsubR).symm)
  refine (relCohomologyCast_eq_mk_iff (show (m + r) + 1 = (m + 1) + r by omega) _ _).mpr ?_
  refine Eq.trans ?_ (relCohomologyCast_mk' (show (m + 1) + r = (m + r) + 1 by omega) _).symm
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨glueCochain (Y := E_Y) (P := PE) (Q := QE) (e1 + e2) 0,
    glueCochain_rel (A := A_E) (Submodule.add_mem _ he1_rel he2_rel) (Submodule.zero_mem _)⟩, Subtype.ext ?_⟩
  change coboundary _ (m + r) (glueCochain (e1 + e2) 0) = glueCochain (coboundary _ (m + r) e1) 0 -
    cochainCast _ (show (m + 1) + r = (m + r) + 1 by omega) (cochainCup _ (cochainMap πS (m + 1) (glueCochain (coboundary _ m (extP η.1)) 0))
      (cochainMap (mvSub E_Y PE QE).ι r ω.1))
  rw [coboundary_glueCochain (by rw [hdiff_inter]; rfl), map_add, map_zero]
  have he2_d : coboundary (topSSet ↥PE) (m + r) e2 =
      cochainCast (topSSet ↥PE) (show (m + 1) + r = (m + r) + 1 by omega)
        (cochainCup (topSSet ↥PE) (cochainMap (topSSetMap πP) (m + 1) (coboundary (topSSet ↥P) m (extP η.1))) uP) := by
    unfold e2; rw [coboundary_cochainCup, ← cochainMap_coboundary,
      show coboundary (topSSet ↥PE) r uP = 0 from by unfold uP; rw [← cochainMap_coboundary, ω.2.2]; rfl]; simp
  have hcast_app : ∀ {S : SSet.{0}} {k l : ℕ} (h : k = l) (f : Mod2Cochain S k) (σ : S _⦋l⦌),
      cochainCast S h f σ = f (S.map (eqToHom (congrArg (fun d => op ⦋d⦌) h.symm)) σ) := by
    rintro _ _ _ rfl _ _; simp [cochainCast]
  funext σ; rcases σ.2 with hPσ | hQσ
  · rw [glueCochain_on_P _ _ σ hPσ]; change _ + _ = glueCochain _ 0 σ - _; rw [glueCochain_on_P _ _ σ hPσ, he2_d, zmod2_sub_eq_add]
    have hmatch : cochainCast (topSSet ↥PE) (show (m + 1) + r = (m + r) + 1 by omega)
          (cochainCup (topSSet ↥PE) (cochainMap (topSSetMap πP) (m + 1) (coboundary (topSSet ↥P) m (extP η.1))) uP)
          (liftSimplex σ.1 hPσ) =
        cochainCast ((mvSub E_Y PE QE : (topSSet E_Y).Subcomplex) : SSet.{0}) (show (m + 1) + r = (m + r) + 1 by omega)
          (cochainCup _ (cochainMap πS (m + 1) (glueCochain (coboundary (topSSet ↥P) m (extP η.1)) 0))
            (cochainMap (mvSub E_Y PE QE).ι r ω.1)) σ := by
      rw [hcast_app, hcast_app, cochainCup_apply, cochainCup_apply]; congr 1
      have hfP : (πS.app (op ⦋m + 1⦌) (((mvSub E_Y PE QE : (topSSet E_Y).Subcomplex) : SSet.{0}).map (frontFace (m + 1) r).op
          (((mvSub E_Y PE QE : (topSSet E_Y).Subcomplex) : SSet.{0}).map
            (eqToHom (congrArg (fun d => op ⦋d⦌) (show (m + r) + 1 = (m + 1) + r by omega))) σ))).1 ∈
          (subspaceSubcomplex Y P).obj (op ⦋m + 1⦌) := by rintro _ ⟨t, rfl⟩; exact hPσ ⟨_, rfl⟩
      change coboundary _ m (extP η.1) _ = glueCochain (coboundary _ m (extP η.1)) 0 _
      rw [glueCochain_on_P _ _ _ hfP]
      exact congrArg (coboundary _ m (extP η.1)) (((TopCat.of ↥P).toSSetObjEquiv _).injective (by ext t; rfl))
    rw [hmatch]
  · have hag_e : cochainMap (topSSetMap (mvInterP (P := PE) (Q := QE))) ((m + r) + 1) (coboundary (topSSet ↥PE) (m + r) e1 + coboundary (topSSet ↥PE) (m + r) e2) =
        cochainMap (topSSetMap (mvInterQ (P := PE) (Q := QE))) ((m + r) + 1) 0 := by rw [← map_add, cochainMap_coboundary, hdiff_inter, map_zero]; rfl
    have hag_e1 : cochainMap (topSSetMap (mvInterP (P := PE) (Q := QE))) ((m + r) + 1) (coboundary (topSSet ↥PE) (m + r) e1) =
        cochainMap (topSSetMap (mvInterQ (P := PE) (Q := QE))) ((m + r) + 1) 0 := by
      rw [coboundary_extP_restrict, coboundary_cochainCup, ← cochainMap_coboundary, η.2.2,
        show coboundary (topSSet ↥(PE ∩ QE)) r (cochainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r ω.1) = 0 from by
          rw [← cochainMap_coboundary, ω.2.2]; rfl]; simp
    rw [glueCochain_on_Q hag_e σ hQσ]; change 0 = glueCochain _ 0 σ - _; rw [glueCochain_on_Q hag_e1 σ hQσ, hcast_app]
    have hfrontQ : (πS.app (op ⦋m + 1⦌) (((mvSub E_Y PE QE : (topSSet E_Y).Subcomplex) : SSet.{0}).map (frontFace (m + 1) r).op
        (((mvSub E_Y PE QE : (topSSet E_Y).Subcomplex) : SSet.{0}).map (eqToHom (congrArg (fun d => op ⦋d⦌) (show (m + r) + 1 = (m + 1) + r by omega))) σ))).1 ∈
        (subspaceSubcomplex Y Q).obj (op ⦋m + 1⦌) := by rintro _ ⟨t, rfl⟩; exact hQσ ⟨_, rfl⟩
    change 0 = 0 - glueCochain (coboundary _ m (extP η.1)) 0 _ * _; rw [glueCochain_on_Q (glue_coboundary_extP_agree η) _ hfrontQ]; simp

end MayerVietoris

/-- Sanity check: for the trivial cover `univ ∪ univ` of `PUnit`, `mvRestr 0` is injective and `mv_exact_at_prod 0` holds. -/
lemma relativeMayerVietoris_sanity :
    Function.Injective (mvRestr (Y := PUnit.{1}) (P := Set.univ) (Q := Set.univ) ∅ 0) ∧
      LinearMap.ker (mvDiff (Y := PUnit.{1}) (P := Set.univ) (Q := Set.univ) ∅ 0) =
        LinearMap.range (mvRestr (Y := PUnit.{1}) (P := Set.univ) (Q := Set.univ) ∅ 0) :=
  ⟨mvRestr_zero_inj isOpen_univ isOpen_univ (Set.union_self _) ∅, mv_exact_at_prod isOpen_univ isOpen_univ (Set.union_self _) ∅ 0⟩

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
