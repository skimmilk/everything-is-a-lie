/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.GeneralizedTwoGroupAndNonInvertible
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Postnikov cochains with an action on the coefficients

A group acts on the abelian coefficient group by additive automorphisms. The action changes
the first term of each cochain differential. For the order-two group acting on an abelian
group by negation, the normalized degree-three classes form a quotient by the doubles.
-/

namespace EverythingIsALie.GeneralizedSymmetries
/-- An action on the additive coefficient group, with group multiplication acting by
composition of additive automorphisms. -/
abbrev CoefficientAction (G A : Type*) [Group G] [AddCommGroup A] :=
  G →* Multiplicative (AddAut A)

section Differential

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- The degree-two inhomogeneous coboundary with a coefficient action. -/
def twistedCoboundary2 (ρ : CoefficientAction G A) (η : G → G → A)
    (g h k : G) : A :=
  (ρ g).toAdd (η h k) - η (g * h) k + η g (h * k) - η g h

/-- The degree-three inhomogeneous coboundary with a coefficient action. -/
def twistedCoboundary3 (ρ : CoefficientAction G A) (β : G → G → G → A)
    (g h k l : G) : A :=
  (ρ g).toAdd (β h k l) - β (g * h) k l + β g (h * k) l - β g h (k * l) + β g h k

theorem twistedCoboundary3_coboundary2 (ρ : CoefficientAction G A) (η : G → G → A)
    (g h k l : G) : twistedCoboundary3 ρ (twistedCoboundary2 ρ η) g h k l = 0 := by
  simp only [twistedCoboundary3, twistedCoboundary2, map_add, map_sub, map_mul,
    toAdd_mul, AddAut.add_apply, mul_assoc]
  abel

theorem twistedCoboundary2_trivial (η : G → G → A) :
    twistedCoboundary2 (1 : CoefficientAction G A) η = coboundary2 η := rfl

theorem twistedCoboundary3_trivial_iff (β : G → G → G → A) :
    (∀ g h k l, twistedCoboundary3 (1 : CoefficientAction G A) β g h k l = 0) ↔
      Is3Cocycle β := Iff.rfl

/-- A normalized Postnikov cocycle for a specified coefficient action. -/
structure TwistedPostnikovCocycle (ρ : CoefficientAction G A) where
  toFun : G → G → G → A
  normalized : IsNormalized3Cocycle toFun
  cocycle : ∀ g h k l, twistedCoboundary3 ρ toFun g h k l = 0

/-- A degree-three coboundary may initially have an unnormalized primitive. -/
def IsTwistedCoboundary (ρ : CoefficientAction G A) (β : G → G → G → A) : Prop :=
  ∃ η : G → G → A, twistedCoboundary2 ρ η = β

theorem isTwistedCoboundary_iff_exists_normalized_primitive
    (ρ : CoefficientAction G A) {β : G → G → G → A} (hβ : IsNormalized3Cocycle β) :
    IsTwistedCoboundary ρ β ↔
      ∃ η : G → G → A, (∀ g, η 1 g = 0 ∧ η g 1 = 0) ∧ twistedCoboundary2 ρ η = β := by
  constructor
  · rintro ⟨η, rfl⟩
    have hleft (g : G) : η 1 g = η 1 1 := by
      exact sub_eq_zero.mp (by simpa [twistedCoboundary2] using hβ.1 1 g)
    have hright (g : G) : η g 1 = (ρ g).toAdd (η 1 1) := by
      symm
      exact sub_eq_zero.mp (by simpa [twistedCoboundary2] using hβ.2.2 g 1)
    refine ⟨fun a b => η a b - (ρ a).toAdd (η 1 1), fun g => ?_, ?_⟩
    · simp [hleft g, hright g]
    · funext g h k
      simp only [twistedCoboundary2, map_sub, map_mul, toAdd_mul, AddAut.add_apply]
      abel
  · rintro ⟨η, _, hη⟩
    exact ⟨η, hη⟩

end Differential

section NegationAction

local notation "C₂" => Multiplicative (ZMod 2)
local notation "s" => Multiplicative.ofAdd (1 : ZMod 2)

private theorem z2_cases (g : C₂) : g = 1 ∨ g = s := by
  change g.toAdd = 0 ∨ g.toAdd = 1
  generalize g.toAdd = z
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem z2_generator_sq : (s : C₂) * s = 1 := by decide

/-- The nonidentity element of the order-two group acts by negation on the coefficients. -/
def z2NegationActionOn (A : Type*) [AddCommGroup A] : CoefficientAction C₂ A where
  toFun g := Multiplicative.ofAdd
    (if g = 1 then 0 else (LinearEquiv.neg ℤ : A ≃ₗ[ℤ] A).toAddEquiv)
  map_one' := by simp
  map_mul' g h := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
      simp [z2_generator_sq]
    change 0 = (LinearEquiv.neg ℤ : A ≃ₗ[ℤ] A).toAddEquiv +
      (LinearEquiv.neg ℤ : A ≃ₗ[ℤ] A).toAddEquiv
    ext x
    simp [AddAut.add_apply]

@[simp] theorem z2NegationActionOn_generator {A : Type*} [AddCommGroup A] (a : A) :
    (z2NegationActionOn A s).toAdd a = -a := by
  simp [z2NegationActionOn]

variable {A : Type*} [AddCommGroup A]

private def z2NormalizedCochain3 (a : A) (g h k : C₂) : A :=
  if g = 1 ∨ h = 1 ∨ k = 1 then 0 else a

private def z2NormalizedCochain2 (a : A) (g h : C₂) : A :=
  if g = 1 ∨ h = 1 then 0 else a

/-- A normalized cocycle taking value `a` on the triple of nonidentity elements. -/
def z2NegationPostnikovOn (a : A) : TwistedPostnikovCocycle (z2NegationActionOn A) where
  toFun := z2NormalizedCochain3 a
  normalized := ⟨fun _ _ => by simp [z2NormalizedCochain3],
    fun _ _ => by simp [z2NormalizedCochain3], fun _ _ => by simp [z2NormalizedCochain3]⟩
  cocycle g h k l := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
      rcases z2_cases k with rfl | rfl <;> rcases z2_cases l with rfl | rfl <;>
      simp [twistedCoboundary3, z2NormalizedCochain3, z2_generator_sq]

@[simp] theorem z2NegationPostnikovOn_eval (a : A) :
    (z2NegationPostnikovOn a).toFun s s s = a := by
  simp [z2NegationPostnikovOn, z2NormalizedCochain3]

private theorem z2_normalized_cochain3_eq {β : C₂ → C₂ → C₂ → A}
    (hβ : IsNormalized3Cocycle β) : β = z2NormalizedCochain3 (β s s s) := by
  funext g h k
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    rcases z2_cases k with rfl | rfl <;>
    simp [z2NormalizedCochain3, hβ.1, hβ.2.1, hβ.2.2]

private theorem z2_normalized_coboundary2 (a : A) :
    twistedCoboundary2 (z2NegationActionOn A) (z2NormalizedCochain2 a) =
      z2NormalizedCochain3 (-a - a) := by
  funext g h k
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    rcases z2_cases k with rfl | rfl <;>
    simp [twistedCoboundary2, z2NormalizedCochain2, z2NormalizedCochain3,
      z2_generator_sq]

private theorem z2_negation_coboundary_iff_exists {β : C₂ → C₂ → C₂ → A}
    (hβ : IsNormalized3Cocycle β) :
    IsTwistedCoboundary (z2NegationActionOn A) β ↔ ∃ a : A, -a - a = β s s s := by
  constructor
  · intro hb
    obtain ⟨η, hη, heq⟩ :=
      (isTwistedCoboundary_iff_exists_normalized_primitive (z2NegationActionOn A) hβ).mp hb
    refine ⟨η s s, ?_⟩
    have h := congrFun (congrFun (congrFun heq s) s) s
    simpa [twistedCoboundary2, z2_generator_sq, (hη s).1, (hη s).2] using h
  · rintro ⟨a, ha⟩
    exact ⟨z2NormalizedCochain2 a, by
      rw [z2_normalized_coboundary2, ha, ← z2_normalized_cochain3_eq hβ]⟩

/-- The subgroup `2A` of elements of the form `a + a`. -/
def coefficientDoubles (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  ({ toFun := fun a => a + a
     map_zero' := zero_add _
     map_add' := fun a b => add_add_add_comm a b a b } : A →+ A).range

/-- A normalized cochain for the negation action is a coboundary exactly when its
value on the triple of nonidentity elements is a double. -/
theorem z2_negation_coboundary_iff_mem_doubles {β : C₂ → C₂ → C₂ → A}
    (hβ : IsNormalized3Cocycle β) :
    IsTwistedCoboundary (z2NegationActionOn A) β ↔ β s s s ∈ coefficientDoubles A := by
  rw [z2_negation_coboundary_iff_exists hβ]
  change (∃ a : A, -a - a = β s s s) ↔ ∃ a : A, a + a = β s s s
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨-a, by simpa [sub_eq_add_neg] using ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨-a, by simpa [sub_eq_add_neg] using ha⟩

/-- The difference of two normalized cocycles is a coboundary exactly when their
values on the triple of nonidentity elements agree in `A / 2A`. -/
theorem z2_negation_same_quotient_class_iff
    (β γ : TwistedPostnikovCocycle (z2NegationActionOn A)) :
    IsTwistedCoboundary (z2NegationActionOn A)
        (fun g h k => β.toFun g h k - γ.toFun g h k) ↔
      QuotientAddGroup.mk' (coefficientDoubles A) (β.toFun s s s) =
        QuotientAddGroup.mk' (coefficientDoubles A) (γ.toFun s s s) := by
  have hnorm : IsNormalized3Cocycle (fun g h k => β.toFun g h k - γ.toFun g h k) :=
    ⟨fun g h => by simp only [β.normalized.1, γ.normalized.1, sub_zero],
      fun g h => by simp only [β.normalized.2.1, γ.normalized.2.1, sub_zero],
      fun g h => by simp only [β.normalized.2.2, γ.normalized.2.2, sub_zero]⟩
  rw [z2_negation_coboundary_iff_mem_doubles hnorm]
  exact QuotientAddGroup.eq_iff_sub_mem.symm

/-- The relation of differing by a coboundary for normalized cocycles under negation. -/
def z2NegationPostnikovSetoidOn (A : Type*) [AddCommGroup A] :
    Setoid (TwistedPostnikovCocycle (z2NegationActionOn A)) where
  r β γ := IsTwistedCoboundary (z2NegationActionOn A) (fun g h k => β.toFun g h k - γ.toFun g h k)
  iseqv := {
    refl β := (z2_negation_same_quotient_class_iff β β).mpr rfl
    symm {β γ} h := (z2_negation_same_quotient_class_iff γ β).mpr
      ((z2_negation_same_quotient_class_iff β γ).mp h).symm
    trans {β γ δ} h₁ h₂ := (z2_negation_same_quotient_class_iff β δ).mpr
      (((z2_negation_same_quotient_class_iff β γ).mp h₁).trans
        ((z2_negation_same_quotient_class_iff γ δ).mp h₂)) }

/-- For negation on any abelian coefficient group, evaluating at the nonidentity triple
identifies the normalized Postnikov classes with `A / 2A`. -/
noncomputable def z2NegationPostnikovQuotientEquiv (A : Type*) [AddCommGroup A] :
    Quotient (z2NegationPostnikovSetoidOn A) ≃ (A ⧸ coefficientDoubles A) := by
  let encode : Quotient (z2NegationPostnikovSetoidOn A) → A ⧸ coefficientDoubles A :=
    Quotient.lift (fun β => QuotientAddGroup.mk' (coefficientDoubles A) (β.toFun s s s))
      (fun β γ h => (z2_negation_same_quotient_class_iff β γ).mp h)
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro q r
    refine Quotient.inductionOn₂ q r fun β γ h => ?_
    exact Quotient.sound ((z2_negation_same_quotient_class_iff β γ).mpr h)
  · intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientDoubles A) q
    refine ⟨Quotient.mk _ (z2NegationPostnikovOn a), ?_⟩
    change QuotientAddGroup.mk' (coefficientDoubles A)
      ((z2NegationPostnikovOn a).toFun s s s) = QuotientAddGroup.mk' (coefficientDoubles A) a
    rw [z2NegationPostnikovOn_eval]

/-- Surjective doubling makes all normalized negation cocycles cohomologous. -/
theorem z2_negation_unique_class_of_surjective_doubling
    (h : Function.Surjective (fun a : A => a + a)) :
    Subsingleton (Quotient (z2NegationPostnikovSetoidOn A)) := by
  have hdoubles : coefficientDoubles A = ⊤ := by
    ext a
    exact iff_true_intro (h a)
  have hsub : Subsingleton (A ⧸ coefficientDoubles A) :=
    QuotientAddGroup.subsingleton_iff.mpr hdoubles
  exact ⟨fun x y => (z2NegationPostnikovQuotientEquiv A).injective (hsub.elim _ _)⟩

/-- Odd-order cyclic coefficients have a single Postnikov class for the negation action. -/
theorem z2_negation_unique_class_zmod_odd {n : ℕ} (hn : Odd n) :
    Subsingleton (Quotient (z2NegationPostnikovSetoidOn (ZMod n))) := by
  apply z2_negation_unique_class_of_surjective_doubling
  let u := ZMod.unitOfCoprime 2 hn.coprime_two_left
  intro a
  refine ⟨(↑u⁻¹ : ZMod n) * a, ?_⟩
  change (↑u⁻¹ : ZMod n) * a + (↑u⁻¹ : ZMod n) * a = a
  rw [← two_mul, ← mul_assoc]
  change (u : ZMod n) * (↑u⁻¹ : ZMod n) * a = a
  simp

/-- The integer cochain with value one on the nonidentity triple is nonsplit. -/
theorem z2_negation_int_one_nonsplit :
    ¬ IsTwistedCoboundary (z2NegationActionOn ℤ) (z2NegationPostnikovOn (1 : ℤ)).toFun := by
  rw [z2_negation_coboundary_iff_exists (z2NegationPostnikovOn (1 : ℤ)).normalized,
    z2NegationPostnikovOn_eval]
  rintro ⟨a, ha⟩
  omega

/-- The order-two negation action on four-element coefficients. -/
def z2NegationAction : CoefficientAction C₂ (ZMod 4) :=
  z2NegationActionOn (ZMod 4)

@[simp] theorem z2NegationAction_generator (a : ZMod 4) :
    (z2NegationAction s).toAdd a = -a :=
  z2NegationActionOn_generator a

/-- A normalized four-element cocycle represented by its value on the nonidentity triple. -/
def z2NegationPostnikov (a : ZMod 4) : TwistedPostnikovCocycle z2NegationAction :=
  z2NegationPostnikovOn a

@[simp] theorem z2NegationPostnikov_eval (a : ZMod 4) :
    (z2NegationPostnikov a).toFun s s s = a :=
  z2NegationPostnikovOn_eval a

/-- Reduction of coefficients modulo two. -/
def z4ReduceModTwo : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem z4_exists_double_neg_iff (a : ZMod 4) :
    (∃ x : ZMod 4, -x - x = a) ↔ z4ReduceModTwo a = 0 := by
  revert a
  decide

/-- With four-element coefficients, coboundaries are detected by parity. -/
theorem z2_negation_coboundary_iff {β : C₂ → C₂ → C₂ → ZMod 4}
    (hβ : IsNormalized3Cocycle β) :
    IsTwistedCoboundary z2NegationAction β ↔ z4ReduceModTwo (β s s s) = 0 :=
  (z2_negation_coboundary_iff_exists hβ).trans (z4_exists_double_neg_iff _)

/-- Two normalized Postnikov cocycles for the negation action differ by a coboundary
exactly when their reductions at the triple of nonidentity elements agree. -/
theorem z2_negation_same_class_iff (β γ : TwistedPostnikovCocycle z2NegationAction) :
    IsTwistedCoboundary z2NegationAction (fun g h k => β.toFun g h k - γ.toFun g h k) ↔
      z4ReduceModTwo (β.toFun s s s) = z4ReduceModTwo (γ.toFun s s s) := by
  rw [z2_negation_coboundary_iff]
  · simp [map_sub, sub_eq_zero]
  · exact ⟨fun g h => by simp only [β.normalized.1, γ.normalized.1, sub_zero],
      fun g h => by simp only [β.normalized.2.1, γ.normalized.2.1, sub_zero],
      fun g h => by simp only [β.normalized.2.2, γ.normalized.2.2, sub_zero]⟩

/-- Cohomology identifies normalized cocycles whose difference is a twisted coboundary. -/
def z2NegationPostnikovSetoid : Setoid (TwistedPostnikovCocycle z2NegationAction) :=
  z2NegationPostnikovSetoidOn (ZMod 4)

private theorem z4_reduce_representative (x : ZMod 2) : z4ReduceModTwo (x.val : ZMod 4) = x := by
  revert x
  decide

/-- The degree-three cohomology classes for the negation action are in bijection
with `ℤ/2ℤ`, via reduction of the value at the triple of nonidentity elements. -/
def z2NegationPostnikovClassesEquiv :
    Quotient z2NegationPostnikovSetoid ≃ ZMod 2 where
  toFun := Quotient.lift (fun β => z4ReduceModTwo (β.toFun s s s))
    (fun β γ h => (z2_negation_same_class_iff β γ).mp h)
  invFun x := Quotient.mk _ (z2NegationPostnikov (x.val : ZMod 4))
  left_inv q := by
    refine Quotient.inductionOn q fun β => Quotient.sound ?_
    apply (z2_negation_same_class_iff _ _).mpr
    simp
  right_inv x := by
    change z4ReduceModTwo ((z2NegationPostnikov (x.val : ZMod 4)).toFun s s s) = x
    rw [z2NegationPostnikov_eval, z4_reduce_representative]

/-- The zero class is split and the cocycle with value one represents a distinct class. -/
theorem z2_negation_distinct_classes :
    IsTwistedCoboundary z2NegationAction (z2NegationPostnikov 0).toFun ∧
      ¬ IsTwistedCoboundary z2NegationAction (z2NegationPostnikov 1).toFun := by
  rw [z2_negation_coboundary_iff (z2NegationPostnikov 0).normalized,
    z2_negation_coboundary_iff (z2NegationPostnikov 1).normalized]
  simp

end NegationAction

end EverythingIsALie.GeneralizedSymmetries