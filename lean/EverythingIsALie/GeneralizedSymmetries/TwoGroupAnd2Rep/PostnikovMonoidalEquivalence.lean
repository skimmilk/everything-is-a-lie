/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.CategoryTheory.Monoidal.Functor
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.PostnikovMonoidalGroupoid

/-!
# Monoidal equivalences for marked Postnikov groupoids

For a fixed object group and coefficient action, a normalized two-cochain supplies a
tensorator precisely when its coboundary is the difference of the associator cocycles.
Conversely, the tensorator of a monoidal structure on the functor preserving object
values and morphism labels recovers such a cochain.
-/

namespace EverythingIsALie.GeneralizedSymmetries.PostnikovObject

open CategoryTheory
open scoped MonoidalCategory

universe u v

variable {G : Type u} {A : Type v} [Group G] [AddCommGroup A]
variable {ρ : CoefficientAction G A}

variable (β γ : TwistedPostnikovCocycle ρ)

/-- The underlying functor that preserves group elements and coefficient labels. -/
def relabel : PostnikovObject β ⥤ PostnikovObject γ where
  obj X := ⟨X.value⟩
  map f := ⟨f.same, f.label⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem relabel_obj_value (X : PostnikovObject β) :
    ((relabel β γ).obj X).value = X.value := rfl

@[simp] theorem relabel_map_label {X Y : PostnikovObject β} (f : X ⟶ Y) :
    (show Hom _ _ from (relabel β γ).map f).label = (show Hom _ _ from f).label := rfl

/-- The inverse relabeling gives an equivalence of the underlying categories. -/
def relabelEquivalence : PostnikovObject β ≌ PostnikovObject γ where
  functor := relabel β γ
  inverse := relabel γ β
  unitIso := NatIso.ofComponents (fun _ => labelIso rfl 0) fun _ => by
    apply Hom.ext
    change _ + 0 = 0 + _
    rw [add_zero, zero_add]
    rfl
  counitIso := NatIso.ofComponents (fun _ => labelIso rfl 0) fun _ => by
    apply Hom.ext
    change _ + 0 = 0 + _
    rw [add_zero, zero_add]
    rfl
  functor_unitIso_comp _ := by
    apply Hom.ext
    exact zero_add 0

instance : (relabel β γ).IsEquivalence :=
  (relabelEquivalence β γ).isEquivalence_functor

private theorem associativity_labels_iff (η : G → G → A) (x y z : G) :
    (η x y + (η (x * y) z + β.toFun x y z) =
      γ.toFun x y z + ((ρ x).toAdd (η y z) + η x (y * z))) ↔
      twistedCoboundary2 ρ η x y z = β.toFun x y z - γ.toFun x y z := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := twistedCoboundary2 ρ η x y z), ← neg_eq_zero]
  unfold twistedCoboundary2
  abel_nf

/-- A normalized primitive gives the tensorator of the relabeling equivalence. -/
def relabelCoreMonoidal (η : G → G → A) (hη : ∀ g, η 1 g = 0 ∧ η g 1 = 0)
    (hδ : twistedCoboundary2 ρ η = fun x y z => β.toFun x y z - γ.toFun x y z) :
    (relabel β γ).CoreMonoidal where
  εIso := labelIso rfl 0
  μIso X Y := labelIso rfl (η X.value Y.value)
  μIso_hom_natural_left f Z := by
    apply Hom.ext
    change f.label + η _ Z.value = η _ Z.value + f.label
    rw [f.same, add_comm]
  μIso_hom_natural_right Z f := by
    apply Hom.ext
    change (ρ Z.value).toAdd f.label + η Z.value _ =
      η Z.value _ + (ρ Z.value).toAdd f.label
    rw [f.same, add_comm]
  associativity X Y Z := by
    apply Hom.ext
    apply (associativity_labels_iff β γ η X.value Y.value Z.value).mpr
    exact congrFun (congrFun (congrFun hδ X.value) Y.value) Z.value
  left_unitality X := by
    apply Hom.ext
    change 0 = 0 + (η 1 X.value + 0)
    simp [(hη X.value).1]
  right_unitality X := by
    apply Hom.ext
    change 0 = (ρ X.value).toAdd 0 + (η X.value 1 + 0)
    simp [(hη X.value).2]

/-- The relabeling equivalence is monoidal exactly when its associators differ by
a twisted coboundary. The underlying functor fixes both markings. -/
theorem relabel_monoidal_iff :
    Nonempty (relabel β γ).Monoidal ↔
      IsTwistedCoboundary ρ (fun x y z => β.toFun x y z - γ.toFun x y z) := by
  constructor
  · rintro ⟨h⟩
    let _ : (relabel β γ).Monoidal := h
    let η (x y : G) : A :=
      (show Hom _ _ from Functor.LaxMonoidal.μ (relabel β γ) ⟨x⟩ ⟨y⟩).label
    refine ⟨η, ?_⟩
    funext x y z
    apply (associativity_labels_iff β γ η x y z).mp
    have hassoc := Functor.LaxMonoidal.associativity (relabel β γ) ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact congrArg Hom.label hassoc
  · intro h
    have hnorm : IsNormalized3Cocycle (fun x y z => β.toFun x y z - γ.toFun x y z) :=
      ⟨fun g h => by simp only [β.normalized.1, γ.normalized.1, sub_zero],
        fun g h => by simp only [β.normalized.2.1, γ.normalized.2.1, sub_zero],
        fun g h => by simp only [β.normalized.2.2, γ.normalized.2.2, sub_zero]⟩
    obtain ⟨η, hη, hδ⟩ := (isTwistedCoboundary_iff_exists_normalized_primitive ρ hnorm).mp h
    exact ⟨(relabelCoreMonoidal β γ η hη hδ).toMonoidal⟩

/-- For the negation action, the marked monoidal equivalences between cocycle
representatives are detected by their classes in `A / 2A`. -/
theorem z2_negation_relabel_monoidal_iff_quotient (a b : A) :
    Nonempty (relabel (z2NegationPostnikovOn a) (z2NegationPostnikovOn b)).Monoidal ↔
      QuotientAddGroup.mk' (coefficientDoubles A) a = QuotientAddGroup.mk' (coefficientDoubles A) b := by
  rw [relabel_monoidal_iff, z2_negation_same_quotient_class_iff]
  simp only [z2NegationPostnikovOn_eval]

/-- For the negation action on four-element coefficients, the marked monoidal
equivalences are detected by parity. -/
theorem z2_negation_relabel_monoidal_iff (a b : ZMod 4) :
    Nonempty (relabel (z2NegationPostnikov a) (z2NegationPostnikov b)).Monoidal ↔
      z4ReduceModTwo a = z4ReduceModTwo b := by
  rw [relabel_monoidal_iff, z2_negation_same_class_iff]
  simp only [z2NegationPostnikov_eval]

/-- The zero and two representatives give a marked monoidal equivalence.
The zero and one representatives do not. -/
theorem z2_negation_relabel_benchmarks :
    Nonempty (relabel (z2NegationPostnikov 0) (z2NegationPostnikov 2)).Monoidal ∧
      ¬ Nonempty (relabel (z2NegationPostnikov 0) (z2NegationPostnikov 1)).Monoidal := by
  rw [z2_negation_relabel_monoidal_iff, z2_negation_relabel_monoidal_iff]
  decide

end EverythingIsALie.GeneralizedSymmetries.PostnikovObject
