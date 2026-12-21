/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Skeletal
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwistedTwoGroup

/-!
# Skeletal monoidal groupoids from Postnikov cocycles

Objects are group elements. The automorphisms at each object are the additive coefficient
group. Tensoring morphisms uses the coefficient action, and the associator is labelled by
the normalized three-cocycle. The cocycle equation is the pentagon equation.
-/

namespace EverythingIsALie.GeneralizedSymmetries
open CategoryTheory
open scoped MonoidalCategory

universe u v

variable {G : Type u} {A : Type v} [Group G] [AddCommGroup A]
variable {ρ : CoefficientAction G A}

/-- A group element as an object of the skeletal groupoid with Postnikov cocycle `β`. -/
structure PostnikovObject (β : TwistedPostnikovCocycle ρ) where
  value : G

namespace PostnikovObject

variable {β : TwistedPostnikovCocycle ρ}

local notation "C" => PostnikovObject β

/-- A morphism has a label in the coefficient group and joins equal group elements. -/
structure Hom (X Y : C) where
  same : X.value = Y.value
  label : A

@[ext] theorem Hom.ext {X Y : C} {f g : Hom X Y} (h : f.label = g.label) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Groupoid.{v} C where
  Hom X Y := Hom X Y
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.same.trans g.same, f.label + g.label⟩
  id_comp f := Hom.ext (zero_add f.label)
  comp_id f := Hom.ext (add_zero f.label)
  assoc f g h := Hom.ext (add_assoc f.label g.label h.label)
  inv f := ⟨f.same.symm, -f.label⟩
  inv_comp f := Hom.ext (neg_add_cancel f.label)
  comp_inv f := Hom.ext (add_neg_cancel f.label)

@[simp] theorem id_label (X : C) : (𝟙 X : Hom X X).label = (0 : A) := rfl

@[simp] theorem comp_label {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (show Hom X Z from f ≫ g).label = (show Hom X Y from f).label + (show Hom Y Z from g).label :=
  rfl

/-- An equality of group elements with a chosen label determines an isomorphism. -/
def labelIso {X Y : C} (h : X.value = Y.value) (a : A) : X ≅ Y where
  hom := ⟨h, a⟩
  inv := ⟨h.symm, -a⟩
  hom_inv_id := Hom.ext (add_neg_cancel a)
  inv_hom_id := Hom.ext (neg_add_cancel a)

instance : MonoidalCategoryStruct C where
  tensorObj X Y := ⟨X.value * Y.value⟩
  whiskerLeft X {_Y₁ _Y₂} f := ⟨congrArg (X.value * ·) f.same, (ρ X.value).toAdd f.label⟩
  whiskerRight f Y := ⟨congrArg (· * Y.value) f.same, f.label⟩
  tensorHom {X₁ _Y₁ _X₂ _Y₂} f g := ⟨congrArg₂ (· * ·) f.same g.same, f.label + (ρ X₁.value).toAdd g.label⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := labelIso (mul_assoc X.value Y.value Z.value)
    (β.toFun X.value Y.value Z.value)
  leftUnitor X := labelIso (one_mul X.value) 0
  rightUnitor X := labelIso (mul_one X.value) 0

@[simp] theorem tensor_value (X Y : C) : (X ⊗ Y).value = X.value * Y.value := rfl

@[simp] theorem unit_value : (𝟙_ C).value = (1 : G) := rfl

@[simp] theorem whiskerLeft_label (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (show Hom (X ⊗ Y) (X ⊗ Z) from X ◁ f).label = (ρ X.value).toAdd (show Hom Y Z from f).label :=
  rfl

@[simp] theorem whiskerRight_label {X Y : C} (f : X ⟶ Y) (Z : C) :
    (show Hom (X ⊗ Z) (Y ⊗ Z) from f ▷ Z).label = (show Hom X Y from f).label :=
  rfl

@[simp] theorem tensor_label {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (show Hom (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) from f ⊗ₘ g).label =
      (show Hom X₁ Y₁ from f).label + (ρ X₁.value).toAdd (show Hom X₂ Y₂ from g).label :=
  rfl

@[simp] theorem associator_label (X Y Z : C) :
    (show Hom ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z)) from (α_ X Y Z).hom).label =
      β.toFun X.value Y.value Z.value :=
  rfl

@[simp] theorem leftUnitor_label (X : C) :
    (show Hom ((𝟙_ C) ⊗ X) X from (λ_ X).hom).label = (0 : A) :=
  rfl

@[simp] theorem rightUnitor_label (X : C) :
    (show Hom (X ⊗ (𝟙_ C)) X from (ρ_ X).hom).label = (0 : A) :=
  rfl

instance : MonoidalCategory C where
  tensorHom_def f g := by
    apply Hom.ext
    simp only [tensor_label, comp_label, whiskerRight_label, whiskerLeft_label]
    rw [(show Hom _ _ from f).same]
  id_tensorHom_id X Y := by
    apply Hom.ext
    simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply Hom.ext
    simp only [comp_label, tensor_label, map_add]
    rw [← (show Hom _ _ from f₁).same]
    abel
  whiskerLeft_id X Y := by
    apply Hom.ext
    simp
  id_whiskerRight X Y := by
    apply Hom.ext
    rfl
  associator_naturality f₁ f₂ f₃ := by
    apply Hom.ext
    simp only [comp_label, tensor_label, associator_label, tensor_value, map_mul,
      toAdd_mul, AddAut.add_apply, map_add]
    rw [← (show Hom _ _ from f₁).same, ← (show Hom _ _ from f₂).same,
      ← (show Hom _ _ from f₃).same]
    abel
  leftUnitor_naturality f := by
    apply Hom.ext
    simp
  rightUnitor_naturality f := by
    apply Hom.ext
    simp
  pentagon W X Y Z := by
    apply Hom.ext
    simp only [comp_label, whiskerLeft_label, whiskerRight_label, associator_label, tensor_value]
    have h := β.cocycle W.value X.value Y.value Z.value
    unfold twistedCoboundary3 at h
    apply sub_eq_zero.mp
    convert h using 1
    abel
  triangle X Y := by
    apply Hom.ext
    simp [β.normalized.2.1]

/-- Inverting the group element gives a left tensor inverse. -/
def tensorInverseLeft (X : C) : ((⟨X.value⁻¹⟩ : C) ⊗ X) ≅ (𝟙_ C) :=
  labelIso (inv_mul_cancel X.value) 0

/-- Inverting the group element gives a right tensor inverse. -/
def tensorInverseRight (X : C) : (X ⊗ (⟨X.value⁻¹⟩ : C)) ≅ (𝟙_ C) :=
  labelIso (mul_inv_cancel X.value) 0

theorem value_eq_of_iso {X Y : C} (i : X ≅ Y) : X.value = Y.value :=
  (show Hom X Y from i.hom).same

/-- An isomorphism determines an equality of objects, so the groupoid is skeletal. -/
theorem skeletal : Skeletal C := by
  intro X Y h
  obtain ⟨i⟩ := h
  cases X
  cases Y
  exact congrArg PostnikovObject.mk (value_eq_of_iso i)

end PostnikovObject

/-- The nonzero negation cocycle produces an associator with label one. -/
theorem z2_negation_associator_label_one :
    let S : PostnikovObject (z2NegationPostnikov 1) := ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩
    (show PostnikovObject.Hom ((S ⊗ S) ⊗ S) (S ⊗ (S ⊗ S)) from (α_ S S S).hom).label = 1 := by
  simp only [PostnikovObject.associator_label, z2NegationPostnikov_eval]

end EverythingIsALie.GeneralizedSymmetries