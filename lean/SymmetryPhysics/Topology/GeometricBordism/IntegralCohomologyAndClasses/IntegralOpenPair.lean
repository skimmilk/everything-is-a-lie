/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralPairExcision

/-!
# Open-Pair Cup Product, Cup Algebra, and Excision over `ℤ`

Builds on `IntegralPairExcision` to establish:

1. **Open-union small-chains equivalence and relative cup product:** `intOpenUnionRelEquiv`,
   `intOpenRelCup`, `intOpenRelCup_natural`, `intOpenRelCup_assoc`, and
   `intOpenRelCup_cupRelRight_both` (with exact graded-commutativity sign `(-1)^(r₁ * m₂)`).
2. **Open-cover small-chains equivalence and excision over `ℤ`:** `intOpenCoverRelEquiv`
   and `intTopRelCohomology_excision`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

/-! ### 1. Open-Pair Equivalence, Relative Cup Product, and Excision over `ℤ` -/

private def intSubspaceTopIso (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm
        ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
          ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
        by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl

private lemma intCohomologyMap_bijective_of_iso {S₁ S₂ : SSet.{0}} (e : S₁ ≅ S₂) (n : ℕ) :
    Function.Bijective (intCohomologyMap e.hom n) :=
  Function.bijective_iff_has_inverse.mpr ⟨intCohomologyMap e.inv n,
    fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk S₂ n) (Subtype.ext (funext fun σ =>
      congrArg α.1 (congrFun (congrArg (fun φ => φ.hom) (NatTrans.congr_app e.inv_hom_id _)) σ))),
    fun y => Quotient.inductionOn' y fun α => congrArg (intCohomologyMk S₁ n) (Subtype.ext (funext fun σ =>
      congrArg α.1 (congrFun (congrArg (fun φ => φ.hom) (NatTrans.congr_app e.hom_inv_id _)) σ)))⟩

private lemma intCohomologyMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ) :
    intCohomologyMap (f ≫ g) n = (intCohomologyMap f n).comp (intCohomologyMap g n) :=
  LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl

private lemma intInteriorCover_subcomplex_bijective {X : Type} [TopologicalSpace X]
    {P Q : Set X} (hPQ : P ∪ Q ⊆ interior P ∪ interior Q) (n : ℕ) :
    Function.Bijective (intCohomologyMap (intSubRestrictHom (𝟙 (topSSet X))
      (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (A₂ := subspaceSubcomplex X (P ∪ Q))
      fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right)) n) := by
  let Y := ↥(P ∪ Q : Set X)
  let 𝒰 : Bool → Set Y := fun b => if b then Subtype.val ⁻¹' P else Subtype.val ⁻¹' Q
  have h𝒰 : (⋃ b : Bool, interior (𝒰 b)) = Set.univ := by
    ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hPQ hx with h1 | h2
    · exact ⟨true, (isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h1⟩
    · exact ⟨false, (isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h2⟩
  let eTop := intSubspaceTopIso X (P ∪ Q)
  let eSm : ((subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q : (topSSet X).Subcomplex) : SSet.{0}) ≅ smallSSet (TopCat.of Y) 𝒰 :=
    { hom :=
        { app := fun m => TypeCat.ofHom fun σ =>
            ⟨eTop.hom.app m ⟨σ.1, σ.2.elim (fun h => h.trans Set.subset_union_left) (fun h => h.trans Set.subset_union_right)⟩,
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
  let inc := intSubRestrictHom (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q)
    (A₂ := subspaceSubcomplex X (P ∪ Q)) (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right))
  have hfac : inc = eSm.hom ≫ smallSSetIncl (TopCat.of Y) 𝒰 ≫ eTop.inv := by
    ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  have hc : (intCohomologyMap inc n : _ → _) =
      intCohomologyMap eSm.hom n ∘ intCohomologyMap (smallSSetIncl (TopCat.of Y) 𝒰) n ∘ intCohomologyMap eTop.inv n := by
    rw [hfac, intCohomologyMap_comp, intCohomologyMap_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  rw [hc]
  exact (intCohomologyMap_bijective_of_iso eSm n).comp
    ((intSmallSSetIncl_cohomology_bijective (X := TopCat.of Y) 𝒰 h𝒰 n).comp (intCohomologyMap_bijective_of_iso eTop.symm n))

/-- **Open-Union Small-Chains Equivalence over `ℤ`:** `H^n(X, P ∪ Q; ℤ) ≃ₗ H^n(X, S_P ⊔ S_Q; ℤ)`. -/
def intOpenUnionRelEquiv {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (n : ℕ) :
    IntTopRelCohomology X (P ∪ Q) n ≃ₗ[ℤ]
      IntRelCohomology (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) n := by
  have hle : subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q ≤ subspaceSubcomplex X (P ∪ Q) :=
    sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)
  have hbij := intRelCohomologyMap_bijective_of_pair (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q)
    (A₂ := subspaceSubcomplex X (P ∪ Q)) (fun m _ h => hle m h)
    (fun k => by convert Function.bijective_id; ext z; exact Quotient.inductionOn' z fun _ => rfl)
    (fun k => intInteriorCover_subcomplex_bijective (by rw [hP.interior_eq, hQ.interior_eq]) k) n
  have heq : (intRelCohomologyOfLe hle n : _ → _) =
      intRelCohomologyMap (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q)
        (A₂ := subspaceSubcomplex X (P ∪ Q)) (fun m _ h => hle m h) n :=
    funext fun z => Quotient.inductionOn' z fun _ => congrArg (intRelCohomologyMk _ _ n) (Subtype.ext rfl)
  exact LinearEquiv.ofBijective (intRelCohomologyOfLe hle n) (heq.symm ▸ hbij)

private lemma intOpenUnionRelEquiv_apply_eq {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (n : ℕ) (x : IntTopRelCohomology X (P ∪ Q) n) :
    intOpenUnionRelEquiv hP hQ n x = intRelCohomologyOfLe
      (A := subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (B := subspaceSubcomplex X (P ∪ Q))
      (sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)) n x := rfl

/-- **Open-Pair Relative Cup Product over `ℤ`:** `H^p(X, P; ℤ) →ₗ H^q(X, Q; ℤ) →ₗ H^{p+q}(X, P ∪ Q; ℤ)`. -/
def intOpenRelCup {X : Type} [TopologicalSpace X] {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q) {p q : ℕ} :
    IntTopRelCohomology X P p →ₗ[ℤ] IntTopRelCohomology X Q q →ₗ[ℤ] IntTopRelCohomology X (P ∪ Q) (p + q) where
  toFun x := (intOpenUnionRelEquiv hP hQ (p + q)).symm.toLinearMap.comp
    (intCupRelSup (topSSet X) (subspaceSubcomplex X P) (subspaceSubcomplex X Q) x)
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' r x := LinearMap.ext fun y => by
    change (intOpenUnionRelEquiv hP hQ (p + q)).symm (intCupRelSup _ _ _ (r • x) y) = _
    rw [map_zsmul (intCupRelSup (topSSet X) (subspaceSubcomplex X P) (subspaceSubcomplex X Q))]; change (intOpenUnionRelEquiv hP hQ (p + q)).symm (r • _) = _; rw [map_zsmul]; rfl

@[simp] lemma intOpenUnionRelEquiv_openRelCup {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) {p q : ℕ} (x : IntTopRelCohomology X P p) (y : IntTopRelCohomology X Q q) :
    intOpenUnionRelEquiv hP hQ (p + q) (intOpenRelCup hP hQ x y) =
      intCupRelSup (topSSet X) (subspaceSubcomplex X P) (subspaceSubcomplex X Q) x y :=
  (intOpenUnionRelEquiv hP hQ (p + q)).apply_symm_apply _

lemma intOpenRelCup_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P₁ Q₁ : Set X} {P₂ Q₂ : Set Y} (hP₁ : IsOpen P₁) (hQ₁ : IsOpen Q₁) (hP₂ : IsOpen P₂) (hQ₂ : IsOpen Q₂)
    (f : C(X, Y)) (hfP : Set.MapsTo f P₁ P₂) (hfQ : Set.MapsTo f Q₁ Q₂) {p q : ℕ}
    (x : IntTopRelCohomology Y P₂ p) (y : IntTopRelCohomology Y Q₂ q) :
    intTopRelCohomologyMap f (hfP.union_union hfQ) (p + q) (intOpenRelCup hP₂ hQ₂ x y) =
      intOpenRelCup hP₁ hQ₁ (intTopRelCohomologyMap f hfP p x) (intTopRelCohomologyMap f hfQ q y) := by
  apply (intOpenUnionRelEquiv hP₁ hQ₁ (p + q)).injective; rw [intOpenUnionRelEquiv_openRelCup]
  have hfP' : ∀ m (σ : (topSSet X).obj m), σ ∈ (subspaceSubcomplex X P₁).obj m → (topSSetMap f).app m σ ∈ (subspaceSubcomplex Y P₂).obj m :=
    fun _ _ h => by rintro _ ⟨t, rfl⟩; exact hfP (h ⟨t, rfl⟩)
  have hfQ' : ∀ m (σ : (topSSet X).obj m), σ ∈ (subspaceSubcomplex X Q₁).obj m → (topSSetMap f).app m σ ∈ (subspaceSubcomplex Y Q₂).obj m :=
    fun _ _ h => by rintro _ ⟨t, rfl⟩; exact hfQ (h ⟨t, rfl⟩)
  have hcomm : ∀ z : IntTopRelCohomology Y (P₂ ∪ Q₂) (p + q),
      intOpenUnionRelEquiv hP₁ hQ₁ (p + q) (intTopRelCohomologyMap f (hfP.union_union hfQ) (p + q) z) =
        intRelCohomologyMap (topSSetMap f) (A₁ := subspaceSubcomplex X P₁ ⊔ subspaceSubcomplex X Q₁)
          (A₂ := subspaceSubcomplex Y P₂ ⊔ subspaceSubcomplex Y Q₂)
          (fun m σ h => h.elim (fun h1 => Or.inl (hfP' m σ h1)) (fun h2 => Or.inr (hfQ' m σ h2)))
          (p + q) (intOpenUnionRelEquiv hP₂ hQ₂ (p + q) z) := fun z => Quotient.inductionOn' z fun _ => rfl
  rw [hcomm, intOpenUnionRelEquiv_openRelCup]
  exact intRelCohomologyMap_intCupRelSup (topSSetMap f) hfP' hfQ' x y

/-- **Associativity of `intOpenRelCup` over `ℤ`.** -/
theorem intOpenRelCup_assoc {X : Type} [TopologicalSpace X] {P Q R : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (hR : IsOpen R) {p q r : ℕ}
    (x : IntTopRelCohomology X P p) (y : IntTopRelCohomology X Q q) (z : IntTopRelCohomology X R r) :
    intOpenRelCup hP (hQ.union hR) x (intOpenRelCup hQ hR y z) =
      intRelCohomologyCast (topSSet X) (subspaceSubcomplex X (P ∪ (Q ∪ R))) (Nat.add_assoc p q r)
        (intRelCohomologySubCast (congrArg (subspaceSubcomplex X) (Set.union_assoc P Q R)) ((p + q) + r)
          (intOpenRelCup (hP.union hQ) hR (intOpenRelCup hP hQ x y) z)) := by
  let S := topSSet X; let SP := subspaceSubcomplex X P; let SQ := subspaceSubcomplex X Q; let SR := subspaceSubcomplex X R
  let hleQR : SQ ⊔ SR ≤ subspaceSubcomplex X (Q ∪ R) := sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)
  let hlePQ : SP ⊔ SQ ≤ subspaceSubcomplex X (P ∪ Q) := sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)
  let hleR : SP ⊔ (SQ ⊔ SR) ≤ SP ⊔ subspaceSubcomplex X (Q ∪ R) := sup_le_sup_left hleQR SP
  let hleL : (SP ⊔ SQ) ⊔ SR ≤ subspaceSubcomplex X (P ∪ Q) ⊔ SR := sup_le_sup_right hlePQ SR
  have hbij : Function.Bijective (intRelCohomologyOfLe hleR (p + (q + r))) := by
    have hPQR : P ∪ (Q ∪ R) ⊆ interior P ∪ interior (Q ∪ R) := by rw [hP.interior_eq, (hQ.union hR).interior_eq]
    let h1 := intOpenUnionRelEquiv hP (hQ.union hR) (p + (q + r))
    have hleAll : SP ⊔ (SQ ⊔ SR) ≤ subspaceSubcomplex X (P ∪ (Q ∪ R)) :=
      sup_le (fun _ _ h => h.trans Set.subset_union_left) (hleQR.trans fun _ _ h => h.trans Set.subset_union_right)
    have hfac : (intRelCohomologyOfLe hleAll (p + (q + r)) : _ → _) = intRelCohomologyOfLe hleR (p + (q + r)) ∘ h1 :=
      funext fun w => by
        simp only [Function.comp_apply, h1, intOpenUnionRelEquiv_apply_eq]
        exact Quotient.inductionOn' w fun _ => rfl
    have hAll : Function.Bijective (intRelCohomologyOfLe hleAll (p + (q + r))) := by
      have hSub : ∀ k, Function.Bijective (intCohomologyMap (intSubRestrictHom (𝟙 S) (A₁ := SP ⊔ (SQ ⊔ SR))
          (A₂ := subspaceSubcomplex X (P ∪ (Q ∪ R))) fun m _ h => hleAll m h) k) := fun k => by
        let i1 := intSubRestrictHom (𝟙 S) (A₁ := SP ⊔ (SQ ⊔ SR)) (A₂ := SP ⊔ subspaceSubcomplex X (Q ∪ R)) (fun m _ h => hleR m h)
        let i2 := intSubRestrictHom (𝟙 S) (A₁ := SP ⊔ subspaceSubcomplex X (Q ∪ R)) (A₂ := subspaceSubcomplex X (P ∪ (Q ∪ R)))
          (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right))
        have hcomp : intSubRestrictHom (𝟙 S) (A₁ := SP ⊔ (SQ ⊔ SR)) (A₂ := subspaceSubcomplex X (P ∪ (Q ∪ R))) (fun m _ h => hleAll m h) = i1 ≫ i2 := rfl
        have hc : (intCohomologyMap (i1 ≫ i2) k : _ → _) = intCohomologyMap i1 k ∘ intCohomologyMap i2 k :=
          funext fun w => Quotient.inductionOn' w fun _ => rfl
        rw [hcomp, hc]
        have hi1 : Function.Bijective (intCohomologyMap i1 k) := by
          -- Factor through `P ∪ Q ∪ R` small chains using 3-element open cover `{P, Q, R}`
          let Y := ↥(P ∪ (Q ∪ R) : Set X)
          let 𝒰 : Fin 3 → Set Y := ![Subtype.val ⁻¹' P, Subtype.val ⁻¹' Q, Subtype.val ⁻¹' R]
          have h𝒰 : (⋃ b : Fin 3, interior (𝒰 b)) = Set.univ := by
            ext ⟨a, ha⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            rcases ha with h1 | h2 | h3
            · exact ⟨0, by simpa [𝒰] using (hP.preimage continuous_subtype_val).interior_eq.symm ▸ h1⟩
            · exact ⟨1, by simpa [𝒰] using (hQ.preimage continuous_subtype_val).interior_eq.symm ▸ h2⟩
            · exact ⟨2, by simpa [𝒰] using (hR.preimage continuous_subtype_val).interior_eq.symm ▸ h3⟩
          let eTop := intSubspaceTopIso X (P ∪ (Q ∪ R))
          let eSm : ((SP ⊔ (SQ ⊔ SR) : S.Subcomplex) : SSet.{0}) ≅ smallSSet (TopCat.of Y) 𝒰 :=
            { hom :=
                { app := fun m => TypeCat.ofHom fun σ =>
                    ⟨eTop.hom.app m ⟨σ.1, hleAll m σ.2⟩,
                      σ.2.elim (fun h1 => ⟨0, by rintro _ ⟨t, rfl⟩; exact h1 ⟨t, rfl⟩⟩) fun h23 =>
                        h23.elim (fun h2 => ⟨1, by rintro _ ⟨t, rfl⟩; exact h2 ⟨t, rfl⟩⟩)
                          (fun h3 => ⟨2, by rintro _ ⟨t, rfl⟩; exact h3 ⟨t, rfl⟩⟩)⟩
                  naturality := fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv _).injective; ext t; rfl }
              inv :=
                { app := fun m => TypeCat.ofHom fun τ => ⟨(eTop.inv.app m τ.1).1, by
                    rcases τ.2 with ⟨b, hb⟩; fin_cases b
                    · exact Or.inl (by rintro _ ⟨t, rfl⟩; exact hb ⟨t, rfl⟩)
                    · exact Or.inr (Or.inl (by rintro _ ⟨t, rfl⟩; exact hb ⟨t, rfl⟩))
                    · exact Or.inr (Or.inr (by rintro _ ⟨t, rfl⟩; exact hb ⟨t, rfl⟩))⟩
                  naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
              hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
              inv_hom_id := by ext m τ; apply Subtype.ext; apply ((TopCat.of Y).toSSetObjEquiv m).injective; ext t; rfl }
          have hf3 : i1 ≫ i2 = eSm.hom ≫ smallSSetIncl (TopCat.of Y) 𝒰 ≫ eTop.inv := by
            ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
          have h3 : Function.Bijective (intCohomologyMap (i1 ≫ i2) k) := by
            have hc3 : (intCohomologyMap (i1 ≫ i2) k : _ → _) =
                intCohomologyMap eSm.hom k ∘ intCohomologyMap (smallSSetIncl (TopCat.of Y) 𝒰) k ∘ intCohomologyMap eTop.inv k := by
              rw [hf3, intCohomologyMap_comp, intCohomologyMap_comp, LinearMap.coe_comp, LinearMap.coe_comp]
            rw [hc3]
            exact (intCohomologyMap_bijective_of_iso eSm k).comp
              ((intSmallSSetIncl_cohomology_bijective (X := TopCat.of Y) 𝒰 h𝒰 k).comp (intCohomologyMap_bijective_of_iso eTop.symm k))
          have hi2 : Function.Bijective (intCohomologyMap i2 k) := intInteriorCover_subcomplex_bijective hPQR k
          rw [hc] at h3
          exact ⟨fun a b h => by
              obtain ⟨a', rfl⟩ := hi2.2 a; obtain ⟨b', rfl⟩ := hi2.2 b
              exact congrArg (intCohomologyMap i2 k) (h3.1 h),
            fun c => by obtain ⟨a', ha'⟩ := h3.2 c; exact ⟨intCohomologyMap i2 k a', ha'⟩⟩
        exact hi1.comp (intInteriorCover_subcomplex_bijective hPQR k)
      exact intRelCohomologyMap_bijective_of_pair (𝟙 S) (fun m _ h => hleAll m h)
        (fun k => by convert Function.bijective_id; ext w; exact Quotient.inductionOn' w fun _ => rfl) hSub (p + (q + r))
    rw [hfac] at hAll
    exact ⟨fun a b h => by obtain ⟨a', rfl⟩ := h1.surjective a; obtain ⟨b', rfl⟩ := h1.surjective b; exact congrArg h1 (hAll.1 h),
      fun c => by obtain ⟨a', ha'⟩ := hAll.2 c; exact ⟨h1 a', ha'⟩⟩
  apply (intOpenUnionRelEquiv hP (hQ.union hR) (p + (q + r))).injective
  apply hbij.1
  have hnatR : ∀ (a : IntRelCohomology S SP p) (b : IntRelCohomology S (subspaceSubcomplex X (Q ∪ R)) (q + r)),
      intRelCohomologyOfLe hleR (p + (q + r)) (intCupRelSup S SP (subspaceSubcomplex X (Q ∪ R)) a b) =
        intCupRelSup S SP (SQ ⊔ SR) a (intRelCohomologyOfLe hleQR (q + r) b) := fun a b =>
    Quotient.inductionOn₂' a b fun _ _ => rfl
  have hnatL : ∀ (a : IntRelCohomology S (subspaceSubcomplex X (P ∪ Q)) (p + q)) (b : IntRelCohomology S SR r),
      intRelCohomologyOfLe hleL ((p + q) + r) (intCupRelSup S (subspaceSubcomplex X (P ∪ Q)) SR a b) =
        intCupRelSup S (SP ⊔ SQ) SR (intRelCohomologyOfLe hlePQ (p + q) a) b := fun a b =>
    Quotient.inductionOn₂' a b fun _ _ => rfl
  rw [intOpenUnionRelEquiv_openRelCup, hnatR]
  change intCupRelSup S SP (SQ ⊔ SR) x (intOpenUnionRelEquiv hQ hR (q + r) (intOpenRelCup hQ hR y z)) = _
  rw [intOpenUnionRelEquiv_openRelCup]
  have hRHS : intRelCohomologyOfLe hleR (p + (q + r)) (intOpenUnionRelEquiv hP (hQ.union hR) (p + (q + r))
      (intRelCohomologyCast S (subspaceSubcomplex X (P ∪ (Q ∪ R))) (Nat.add_assoc p q r)
        (intRelCohomologySubCast (congrArg (subspaceSubcomplex X) (Set.union_assoc P Q R)) ((p + q) + r)
          (intOpenRelCup (hP.union hQ) hR (intOpenRelCup hP hQ x y) z)))) =
      intRelCohomologyCast S (SP ⊔ (SQ ⊔ SR)) (Nat.add_assoc p q r)
        (intRelCohomologySubCast (sup_assoc SP SQ SR) ((p + q) + r)
          (intRelCohomologyOfLe hleL ((p + q) + r)
            (intOpenUnionRelEquiv (hP.union hQ) hR ((p + q) + r) (intOpenRelCup (hP.union hQ) hR (intOpenRelCup hP hQ x y) z)))) := by
    generalize intOpenRelCup (hP.union hQ) hR (intOpenRelCup hP hQ x y) z = w
    simp only [intOpenUnionRelEquiv_apply_eq]
    refine Quotient.inductionOn' w fun α => ?_
    have haux : ∀ {A₁ A₂ B₁ B₂ : S.Subcomplex} (hA : A₁ = A₂) (hB : B₁ = B₂) (h1 : B₁ ≤ A₁) (h2 : B₂ ≤ A₂)
        {k l : ℕ} (hk : k = l) (γ : intRelCocycles S A₁ k),
        intRelCohomologyOfLe h2 l (intRelCohomologyCast S A₂ hk (intRelCohomologySubCast hA k (intRelCohomologyMk S A₁ k γ))) =
          intRelCohomologyCast S B₂ hk (intRelCohomologySubCast hB k (intRelCohomologyOfLe h1 k (intRelCohomologyMk S A₁ k γ))) := by
      rintro _ _ _ _ rfl rfl _ _ _ _ rfl _; rfl
    have hcompLe : ∀ {C₁ C₂ C₃ : S.Subcomplex} (h12 : C₁ ≤ C₂) (h23 : C₂ ≤ C₃) {k : ℕ} (u : IntRelCohomology S C₃ k),
        intRelCohomologyOfLe h12 k (intRelCohomologyOfLe h23 k u) = intRelCohomologyOfLe (h12.trans h23) k u :=
      fun _ _ _ u => Quotient.inductionOn' u fun _ => rfl
    change intRelCohomologyOfLe hleR (p + (q + r)) (intRelCohomologyOfLe _ (p + (q + r))
        (intRelCohomologyCast S (subspaceSubcomplex X (P ∪ (Q ∪ R))) (Nat.add_assoc p q r)
          (intRelCohomologySubCast (congrArg (subspaceSubcomplex X) (Set.union_assoc P Q R)) ((p + q) + r)
            (intRelCohomologyMk S (subspaceSubcomplex X (P ∪ Q ∪ R)) ((p + q) + r) α)))) =
      intRelCohomologyCast S (SP ⊔ (SQ ⊔ SR)) (Nat.add_assoc p q r)
        (intRelCohomologySubCast (sup_assoc SP SQ SR) ((p + q) + r)
          (intRelCohomologyOfLe hleL ((p + q) + r) (intRelCohomologyOfLe _ ((p + q) + r)
            (intRelCohomologyMk S (subspaceSubcomplex X (P ∪ Q ∪ R)) ((p + q) + r) α))))
    rw [hcompLe, hcompLe]
    exact haux (congrArg (subspaceSubcomplex X) (Set.union_assoc P Q R)) (sup_assoc SP SQ SR)
      (hleL.trans (sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)))
      (hleR.trans (sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)))
      (Nat.add_assoc p q r) α
  rw [hRHS, intOpenUnionRelEquiv_openRelCup, hnatL]
  change intCupRelSup S SP (SQ ⊔ SR) x (intCupRelSup S SQ SR y z) =
    intRelCohomologyCast S (SP ⊔ (SQ ⊔ SR)) (Nat.add_assoc p q r)
      (intRelCohomologySubCast (sup_assoc SP SQ SR) ((p + q) + r)
        (intCupRelSup S (SP ⊔ SQ) SR (intOpenUnionRelEquiv hP hQ (p + q) (intOpenRelCup hP hQ x y)) z))
  rw [intOpenUnionRelEquiv_openRelCup]
  have hsub_c : ∀ {A B : S.Subcomplex} (hAB : A = B) {k l : ℕ} (hk : k = l) (w : IntRelCohomology S A k),
      intRelCohomologySubCast hAB l (intRelCohomologyCast S A hk w) = intRelCohomologyCast S B hk (intRelCohomologySubCast hAB k w) := by
    rintro _ _ rfl _ _ rfl _; rfl
  have hss : ∀ {A B : S.Subcomplex} (hAB : A = B) (k : ℕ) (w : IntRelCohomology S B k),
      intRelCohomologySubCast hAB k (intRelCohomologySubCast hAB.symm k w) = w := by rintro _ _ rfl _ _; rfl
  have h := congrArg (intRelCohomologySubCast (sup_assoc SP SQ SR) (p + (q + r))) (intCupRelSup_assoc S SP SQ SR x y z)
  rw [hsub_c, hss] at h; exact h.symm

/-- Compatibility of `intOpenRelCup` with `intCupRelRight` on both factors, with exact Koszul sign `(-1)^(r₁ * m₂)`. -/
theorem intOpenRelCup_cupRelRight_both {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) {m₁ m₂ r₁ r₂ : ℕ}
    (a : IntTopCohomology X m₁) (b : IntTopCohomology X m₂)
    (u : IntTopRelCohomology X P r₁) (v : IntTopRelCohomology X Q r₂) :
    intOpenRelCup hP hQ (intCupRelRight (topSSet X) (subspaceSubcomplex X P) a u)
        (intCupRelRight (topSSet X) (subspaceSubcomplex X Q) b v) =
      (-1 : ℤ) ^ (r₁ * m₂) •
        intRelCohomologyCast (topSSet X) (subspaceSubcomplex X (P ∪ Q))
          (by omega : (m₁ + m₂) + (r₁ + r₂) = (m₁ + r₁) + (m₂ + r₂))
          (intCupRelRight (topSSet X) (subspaceSubcomplex X (P ∪ Q))
            (intCup (topSSet X) a b) (intOpenRelCup hP hQ u v)) := by
  let S := topSSet X; let SP := subspaceSubcomplex X P; let SQ := subspaceSubcomplex X Q
  apply (intOpenUnionRelEquiv hP hQ ((m₁ + r₁) + (m₂ + r₂))).injective
  have hcast : ∀ {k l : ℕ} (hk : k = l) (z : IntTopRelCohomology X (P ∪ Q) k),
      intOpenUnionRelEquiv hP hQ l (intRelCohomologyCast S (subspaceSubcomplex X (P ∪ Q)) hk z) =
        intRelCohomologyCast S (SP ⊔ SQ) hk (intOpenUnionRelEquiv hP hQ k z) := by rintro _ _ rfl _; rfl
  have hcr : ∀ {p q : ℕ} (c : IntTopCohomology X p) (z : IntTopRelCohomology X (P ∪ Q) q),
      intOpenUnionRelEquiv hP hQ (p + q) (intCupRelRight S (subspaceSubcomplex X (P ∪ Q)) c z) =
        intCupRelRight S (SP ⊔ SQ) c (intOpenUnionRelEquiv hP hQ q z) := fun {p q} c z => by
    simp only [intOpenUnionRelEquiv_apply_eq]
    refine Quotient.inductionOn₂' c z fun α β => ?_
    change intRelCohomologyOfLe _ (p + q) (intCupRelRight S _ (intCohomologyMk S p α) (intRelCohomologyMk S _ q β)) =
      intCupRelRight S (SP ⊔ SQ) (intCohomologyMk S p α) (intRelCohomologyOfLe _ q (intRelCohomologyMk S _ q β))
    rw [intCupRelRight_mk]
    change intRelCohomologyMk S (SP ⊔ SQ) (p + q) _ =
      intCupRelRight S (SP ⊔ SQ) (intCohomologyMk S p α) (intRelCohomologyMk S (SP ⊔ SQ) q _)
    rw [intCupRelRight_mk]; rfl
  rw [intOpenUnionRelEquiv_openRelCup, map_zsmul, hcast, hcr, intOpenUnionRelEquiv_openRelCup]
  let a' := (intRelCohomologyBotEquiv S m₁).symm a; let b' := (intRelCohomologyBotEquiv S m₂).symm b
  have h1 : ∀ {A₁ A₂ B : S.Subcomplex} (h : A₁ = A₂) {p q : ℕ} (x : IntRelCohomology S A₁ p) (y : IntRelCohomology S B q),
      intCupRelSup S A₂ B (intRelCohomologySubCast h p x) y = intRelCohomologySubCast (congrArg (· ⊔ B) h) (p + q) (intCupRelSup S A₁ B x y) := by rintro _ _ _ rfl _ _ _ _; rfl
  have h2 : ∀ {A B₁ B₂ : S.Subcomplex} (h : B₁ = B₂) {p q : ℕ} (x : IntRelCohomology S A p) (y : IntRelCohomology S B₁ q),
      intCupRelSup S A B₂ x (intRelCohomologySubCast h q y) = intRelCohomologySubCast (congrArg (A ⊔ ·) h) (p + q) (intCupRelSup S A B₁ x y) := by rintro _ _ _ rfl _ _ _ _; rfl
  have h3 : ∀ {A B : S.Subcomplex} {p p' q : ℕ} (hp : p = p') (x : IntRelCohomology S A p) (y : IntRelCohomology S B q),
      intCupRelSup S A B (intRelCohomologyCast S A hp x) y = intRelCohomologyCast S (A ⊔ B) (congrArg (· + q) hp) (intCupRelSup S A B x y) := by rintro _ _ _ _ _ rfl _ _; rfl
  have h4 : ∀ {A B : S.Subcomplex} {p q q' : ℕ} (hq : q = q') (x : IntRelCohomology S A p) (y : IntRelCohomology S B q),
      intCupRelSup S A B x (intRelCohomologyCast S B hq y) = intRelCohomologyCast S (A ⊔ B) (congrArg (p + ·) hq) (intCupRelSup S A B x y) := by rintro _ _ _ _ _ rfl _ _; rfl
  have hsub_cast : ∀ {A B : S.Subcomplex} (hAB : A = B) {k l : ℕ} (hkl : k = l) (z : IntRelCohomology S A k),
      intRelCohomologySubCast hAB l (intRelCohomologyCast S A hkl z) = intRelCohomologyCast S B hkl (intRelCohomologySubCast hAB k z) := by rintro _ _ rfl _ _ rfl _; rfl
  have hsub_trans : ∀ {A B C : S.Subcomplex} (h1 : A = B) (h2 : B = C) {k : ℕ} (z : IntRelCohomology S A k),
      intRelCohomologySubCast h2 k (intRelCohomologySubCast h1 k z) = intRelCohomologySubCast (h1.trans h2) k z := by rintro _ _ _ rfl rfl _ _; rfl
  have hcast_trans : ∀ {A : S.Subcomplex} {k l m : ℕ} (h1 : k = l) (h2 : l = m) (z : IntRelCohomology S A k),
      intRelCohomologyCast S A h2 (intRelCohomologyCast S A h1 z) = intRelCohomologyCast S A (h1.trans h2) z := by rintro _ _ _ _ rfl rfl _; rfl
  have hassR : ∀ {A B C : S.Subcomplex} {p q r : ℕ} (x : IntRelCohomology S A p) (y : IntRelCohomology S B q) (z : IntRelCohomology S C r),
      intCupRelSup S A (B ⊔ C) x (intCupRelSup S B C y z) =
        intRelCohomologyCast S (A ⊔ (B ⊔ C)) (Nat.add_assoc p q r)
          (intRelCohomologySubCast (sup_assoc A B C) ((p + q) + r) (intCupRelSup S (A ⊔ B) C (intCupRelSup S A B x y) z)) := fun {A B C p q r} x y z => by
    have hss : ∀ {D₁ D₂ : S.Subcomplex} (hD : D₁ = D₂) (k : ℕ) (w : IntRelCohomology S D₂ k),
        intRelCohomologySubCast hD k (intRelCohomologySubCast hD.symm k w) = w := by rintro _ _ rfl _ _; rfl
    have h := congrArg (intRelCohomologySubCast (sup_assoc A B C) (p + (q + r))) (intCupRelSup_assoc S A B C x y z)
    rw [hsub_cast, hss] at h; exact h.symm
  have hcr_bot : ∀ (A : S.Subcomplex) {p q : ℕ} (c : IntCohomology S p) (z : IntRelCohomology S A q),
      intCupRelRight S A c z = intRelCohomologySubCast (bot_sup_eq A) (p + q)
        (intCupRelSup S ⊥ A ((intRelCohomologyBotEquiv S p).symm c) z) := fun A {p q} c z => by
    refine Quotient.inductionOn₂' c z fun α β => ?_
    change intCupRelRight S A (intCohomologyMk S p α) (intRelCohomologyMk S A q β) =
      intRelCohomologySubCast (bot_sup_eq A) (p + q)
        (intCupRelSup S ⊥ A ((intRelCohomologyBotEquiv S p).symm (intCohomologyMk S p α)) (intRelCohomologyMk S A q β))
    rw [intCupRelRight_mk, show (intRelCohomologyBotEquiv S p).symm (intCohomologyMk S p α) =
        intRelCohomologyMk S ⊥ p ⟨α.1, (intRelCochains_mem_iff _ _ _).mpr fun _ h => False.elim h, α.2⟩ from rfl,
      intCupRelSup_mk, intRelCohomologySubCast_mk]
  rw [hcr_bot SP, hcr_bot SQ, hcr_bot (SP ⊔ SQ), h1, h2, hsub_trans]
  have hab : (intRelCohomologyBotEquiv S (m₁ + m₂)).symm (intCup S a b) =
      intRelCohomologySubCast (bot_sup_eq ⊥) (m₁ + m₂) (intCupRelSup S ⊥ ⊥ a' b') := by
    dsimp only [a', b']
    refine Quotient.inductionOn₂' a b fun α β => ?_
    change (intRelCohomologyBotEquiv S (m₁ + m₂)).symm (intCup S (intCohomologyMk S m₁ α) (intCohomologyMk S m₂ β)) =
      intRelCohomologySubCast (bot_sup_eq ⊥) (m₁ + m₂) (intCupRelSup S ⊥ ⊥
        ((intRelCohomologyBotEquiv S m₁).symm (intCohomologyMk S m₁ α))
        ((intRelCohomologyBotEquiv S m₂).symm (intCohomologyMk S m₂ β)))
    rw [intCup_mk, show (intRelCohomologyBotEquiv S m₁).symm (intCohomologyMk S m₁ α) =
        intRelCohomologyMk S ⊥ m₁ ⟨α.1, (intRelCochains_mem_iff _ _ _).mpr fun _ h => False.elim h, α.2⟩ from rfl,
      show (intRelCohomologyBotEquiv S m₂).symm (intCohomologyMk S m₂ β) =
        intRelCohomologyMk S ⊥ m₂ ⟨β.1, (intRelCochains_mem_iff _ _ _).mpr fun _ h => False.elim h, β.2⟩ from rfl,
      intCupRelSup_mk, intRelCohomologySubCast_mk]; rfl
  have hassL : ∀ {A B C : S.Subcomplex} {p q r : ℕ} (x : IntRelCohomology S A p) (y : IntRelCohomology S B q) (z : IntRelCohomology S C r),
      intCupRelSup S (A ⊔ B) C (intCupRelSup S A B x y) z =
        intRelCohomologyCast S ((A ⊔ B) ⊔ C) (Nat.add_assoc p q r).symm
          (intRelCohomologySubCast (sup_assoc A B C).symm (p + (q + r)) (intCupRelSup S A (B ⊔ C) x (intCupRelSup S B C y z))) := fun {A B C p q r} x y z => by
    have hsc : ∀ {k l : ℕ} (hk : k = l) (w : IntRelCohomology S ((A ⊔ B) ⊔ C) k),
        intRelCohomologyCast S _ hk.symm (intRelCohomologyCast S _ hk w) = w := by rintro _ _ rfl _; rfl
    have h := congrArg (intRelCohomologyCast S ((A ⊔ B) ⊔ C) (Nat.add_assoc p q r).symm) (intCupRelSup_assoc S A B C x y z)
    rw [hsc] at h; exact h
  have hsmul_l : ∀ {A B : S.Subcomplex} {p q : ℕ} (c : ℤ) (x : IntRelCohomology S A p) (y : IntRelCohomology S B q),
      intCupRelSup S A B (c • x) y = c • intCupRelSup S A B x y := fun {A B _ _} c x y => by
    rw [map_zsmul (intCupRelSup S A B) c x]; rfl
  change intRelCohomologySubCast _ _ (intCupRelSup S (⊥ ⊔ SP) (⊥ ⊔ SQ) (intCupRelSup S ⊥ SP a' u) (intCupRelSup S ⊥ SQ b' v)) = _
  rw [hab, h1, hsub_trans, hassL a' u (intCupRelSup S ⊥ SQ b' v),
    hassR u b' v, intCupRelSup_comm S SP ⊥ u b']
  rw [hsmul_l, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  dsimp only [SP, SQ]
  simp only [h1, h2, h3, h4, hsub_cast, hsub_trans, hcast_trans]
  rw [hassL b' u v]
  simp only [h2, h4, hsub_cast, hsub_trans, hcast_trans]
  rw [hassR a' b' (intCupRelSup S (subspaceSubcomplex X P) (subspaceSubcomplex X Q) u v)]
  simp only [hsub_cast, hsub_trans, hcast_trans]; rfl

/-- **Open-Cover Small-Chains Equivalence over `ℤ`** for `(X, A)` under `interior U ∪ interior V = univ`. -/
def intOpenCoverRelEquiv {X : Type} [TopologicalSpace X] {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ) (A : Set X) (n : ℕ) :
    IntTopRelCohomology X A n ≃ₗ[ℤ]
      IntRelCohomology ((subspaceSubcomplex X U ⊔ subspaceSubcomplex X V : (topSSet X).Subcomplex) : SSet.{0})
        { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex X A).obj m }
          map := fun f _ hσ => (subspaceSubcomplex X A).map f hσ } n := by
  let S_UV := (subspaceSubcomplex X U ⊔ subspaceSubcomplex X V : (topSSet X).Subcomplex)
  let A_UV : (S_UV : SSet.{0}).Subcomplex :=
    { obj := fun m => { σ | σ.1 ∈ (subspaceSubcomplex X A).obj m }
      map := fun f _ hσ => (subspaceSubcomplex X A).map f hσ }
  have hUV' : U ∪ V = Set.univ := Set.eq_univ_of_subset (Set.union_subset_union interior_subset interior_subset) hUV
  have hS_bij : ∀ k, Function.Bijective (intCohomologyMap S_UV.ι k) := fun k => by
    let inc := intSubRestrictHom (𝟙 (topSSet X)) (A₁ := S_UV) (A₂ := subspaceSubcomplex X (U ∪ V))
      (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right))
    have h1 := intInteriorCover_subcomplex_bijective (P := U) (Q := V) (by rw [hUV]; exact Set.subset_univ _) k
    let eT : ((subspaceSubcomplex X (U ∪ V) : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet X :=
      { hom := (subspaceSubcomplex X (U ∪ V)).ι
        inv := { app := fun m => TypeCat.ofHom fun σ => ⟨σ, by rw [hUV']; exact Set.subset_univ _⟩, naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext m ⟨_, _⟩; rfl
        inv_hom_id := by ext m _; rfl }
    have hfac : S_UV.ι = inc ≫ eT.hom := by ext m ⟨_, _⟩; rfl
    have hc : (intCohomologyMap S_UV.ι k : _ → _) = intCohomologyMap inc k ∘ intCohomologyMap eT.hom k := by
      rw [hfac, intCohomologyMap_comp, LinearMap.coe_comp]
    rw [hc]; exact h1.comp (intCohomologyMap_bijective_of_iso eT k)
  have hA_bij : ∀ k, Function.Bijective (intCohomologyMap
      (intSubRestrictHom S_UV.ι (A₁ := A_UV) (A₂ := subspaceSubcomplex X A) fun _ _ h => h) k) := fun k => by
    let UA : Set ↥A := Subtype.val ⁻¹' U; let VA : Set ↥A := Subtype.val ⁻¹' V
    have hcovA : UA ∪ VA ⊆ interior UA ∪ interior VA := fun ⟨x, _⟩ _ => by
      rcases (Set.ext_iff.mp hUV x).mpr trivial with h1 | h2
      · exact Or.inl ((isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h1)
      · exact Or.inr ((isOpen_interior.preimage continuous_subtype_val).subset_interior_iff.mpr (Set.preimage_mono interior_subset) h2)
    have hUVA : UA ∪ VA = Set.univ := by ext ⟨x, _⟩; simpa [UA, VA] using (Set.ext_iff.mp hUV' x).mpr trivial
    let eTopA := (intSubspaceTopIso X A).symm
    let eU : ((subspaceSubcomplex (↥A) (UA ∪ VA) : (topSSet ↥A).Subcomplex) : SSet.{0}) ≅ topSSet ↥A :=
      { hom := (subspaceSubcomplex (↥A) (UA ∪ VA)).ι
        inv := { app := fun m => TypeCat.ofHom fun τ => ⟨τ, by rw [hUVA]; exact Set.subset_univ _⟩, naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext m ⟨_, _⟩; rfl
        inv_hom_id := by ext m _; rfl }
    let eA := eU.trans eTopA
    let eAs : ((subspaceSubcomplex (↥A) UA ⊔ subspaceSubcomplex (↥A) VA : (topSSet ↥A).Subcomplex) : SSet.{0}) ≅ (A_UV : SSet.{0}) :=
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
    let incA := intSubRestrictHom (𝟙 (topSSet ↥A)) (A₁ := subspaceSubcomplex (↥A) UA ⊔ subspaceSubcomplex (↥A) VA)
      (A₂ := subspaceSubcomplex (↥A) (UA ∪ VA)) (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right))
    have hfac : intSubRestrictHom S_UV.ι (A₁ := A_UV) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h) = eAs.inv ≫ incA ≫ eA.hom := by
      ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
    have hc : (intCohomologyMap (intSubRestrictHom S_UV.ι (A₁ := A_UV) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h)) k : _ → _) =
        intCohomologyMap eAs.inv k ∘ intCohomologyMap incA k ∘ intCohomologyMap eA.hom k := by
      rw [hfac, intCohomologyMap_comp, intCohomologyMap_comp, LinearMap.coe_comp, LinearMap.coe_comp]
    rw [hc]
    exact (intCohomologyMap_bijective_of_iso eAs.symm k).comp ((intInteriorCover_subcomplex_bijective hcovA k).comp (intCohomologyMap_bijective_of_iso eA k))
  exact LinearEquiv.ofBijective (intRelCohomologyMap S_UV.ι (A₁ := A_UV) (A₂ := subspaceSubcomplex X A) (fun _ _ h => h) n)
    (intRelCohomologyMap_bijective_of_pair S_UV.ι (fun _ _ h => h) hS_bij hA_bij n)

/-- **Integral Cohomological Excision:** if `closure Z ⊆ interior A`, then
`H^n(X, A; ℤ) ≃ₗ[ℤ] H^n(Zᶜ, Zᶜ ∩ A; ℤ)`. -/
def intTopRelCohomology_excision {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (n : ℕ) :
    IntTopRelCohomology X A n ≃ₗ[ℤ] IntTopRelCohomology ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A) n := by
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
  have hj_maps : ∀ m (τ : (topSSet ↥(Zᶜ : Set X)).obj m), τ ∈ (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)).obj m →
      jZc.app m τ ∈ A_AZ.obj m := fun _ _ hτ => by rintro _ ⟨t, rfl⟩; exact hτ ⟨t, rfl⟩
  let extRel (k : ℕ) : intRelCochains (topSSet ↥(Zᶜ : Set X)) (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)) k →ₗ[ℤ]
      intRelCochains (S_AZ : SSet.{0}) A_AZ k :=
    { toFun := fun α => ⟨fun σ => if hA : σ.1 ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) then 0 else
          α.1 (((TopCat.of ↥(Zᶜ : Set X)).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t =>
            ⟨((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1) t, (σ.2.resolve_left hA) ⟨t, rfl⟩⟩,
            (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ.1).continuous).subtype_mk _⟩),
        (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => dif_pos hσ⟩
      map_add' α₁ α₂ := Subtype.ext (funext fun σ => by
        change (if hA : _ then 0 else α₁.1 _ + α₂.1 _) = (if hA : _ then 0 else α₁.1 _) + (if hA : _ then 0 else α₂.1 _)
        split_ifs <;> simp)
      map_smul' r α := Subtype.ext (funext fun σ => by
        change (if hA : _ then 0 else r * α.1 _) = r * (if hA : _ then 0 else α.1 _)
        split_ifs <;> simp) }
  have hL : ∀ k (α : intRelCochains (topSSet ↥(Zᶜ : Set X)) (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)) k),
      intCochainMap jZc k (extRel k α).1 = α.1 := fun k α => funext fun τ => by
    change (if hA : _ then 0 else _) = α.1 τ; split_ifs with hA
    · exact ((intRelCochains_mem_iff _ _ α.1).mp α.2 τ (by rintro _ ⟨t, rfl⟩; exact hA ⟨t, rfl⟩)).symm
    · exact congrArg α.1 (((TopCat.of ↥(Zᶜ : Set X)).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; rfl))
  have hR : ∀ k (β : intRelCochains (S_AZ : SSet.{0}) A_AZ k),
      (extRel k ⟨intCochainMap jZc k β.1, (intRelCochains_mem_iff _ _ _).mpr fun τ hτ =>
        (intRelCochains_mem_iff _ _ β.1).mp β.2 _ (hj_maps _ τ hτ)⟩).1 = β.1 := fun k β => funext fun σ => by
    change (if hA : _ then 0 else _) = β.1 σ; split_ifs with hA
    · exact ((intRelCochains_mem_iff _ _ β.1).mp β.2 σ hA).symm
    · exact congrArg β.1 (Subtype.ext (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; rfl)))
  have hcob : ∀ k (α : intRelCochains (topSSet ↥(Zᶜ : Set X)) (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)) k),
      (extRel (k + 1) ⟨intCoboundary _ k α.1, intCoboundary_mem_relCochains _ _ α.2⟩).1 =
        intCoboundary (S_AZ : SSet.{0}) k (extRel k α).1 := fun k α => by
    have h1 := hR (k + 1) ⟨intCoboundary (S_AZ : SSet.{0}) k (extRel k α).1, intCoboundary_mem_relCochains _ _ (extRel k α).2⟩
    refine Eq.trans ?_ h1; congr 2; apply Subtype.ext
    change intCoboundary _ k α.1 = intCochainMap jZc (k + 1) (intCoboundary _ k (extRel k α).1)
    rw [intCochainMap_coboundary, hL k α]
  let eExc : IntRelCohomology (S_AZ : SSet.{0}) A_AZ n ≃ₗ[ℤ] IntTopRelCohomology ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A) n :=
    LinearEquiv.ofBijective (intRelCohomologyMap jZc hj_maps n)
      (Function.bijective_iff_has_inverse.mpr ⟨Submodule.liftQ _
        ({ toFun := fun α => intRelCohomologyMk _ _ n ⟨(extRel n ⟨α.1, α.2.1⟩).1, (extRel n ⟨α.1, α.2.1⟩).2, by
              change intCoboundary _ n (extRel n ⟨α.1, α.2.1⟩).1 = 0
              rw [← hcob n ⟨α.1, α.2.1⟩]
              have h0 : (⟨intCoboundary _ n α.1, intCoboundary_mem_relCochains _ _ α.2.1⟩ :
                  intRelCochains (topSSet ↥(Zᶜ : Set X)) (subspaceSubcomplex ↥(Zᶜ : Set X) (Subtype.val ⁻¹' A)) (n + 1)) = 0 :=
                Subtype.ext α.2.2
              rw [h0, map_zero]; rfl⟩
           map_add' := fun α₁ α₂ => by
             rw [← map_add]; refine congrArg (intRelCohomologyMk _ _ n) (Subtype.ext ?_)
             exact congrArg (Subtype.val : intRelCochains (S_AZ : SSet.{0}) A_AZ n → _)
               (map_add (extRel n) ⟨α₁.1, α₁.2.1⟩ ⟨α₂.1, α₂.2.1⟩)
           map_smul' := fun r α => by
             change intRelCohomologyMk _ _ n _ = r • intRelCohomologyMk _ _ n _
             rw [← map_zsmul]; refine congrArg (intRelCohomologyMk _ _ n) (Subtype.ext ?_)
             exact congrArg (Subtype.val : intRelCochains (S_AZ : SSet.{0}) A_AZ n → _)
               (map_smul (extRel n) r ⟨α.1, α.2.1⟩) } :
          intRelCocycles _ _ n →ₗ[ℤ] _)
        (by cases n with
          | zero => rintro _ rfl; simp
          | succ k => rintro _ ⟨η, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨extRel k η, Subtype.ext (hcob k η).symm⟩),
        fun z => Quotient.inductionOn' z fun β => congrArg (intRelCohomologyMk _ _ n) (Subtype.ext (hR n ⟨β.1, β.2.1⟩)),
        fun w => Quotient.inductionOn' w fun α => congrArg (intRelCohomologyMk _ _ n) (Subtype.ext (hL n ⟨α.1, α.2.1⟩))⟩)
  exact (intOpenCoverRelEquiv hcov A n).trans eExc

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
