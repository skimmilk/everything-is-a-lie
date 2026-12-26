/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularCohomology

/-!
# The Alexander–Whitney Cochain Cup Product and Graded Leibniz Rule

This module defines the Alexander–Whitney cup product on the singular cochain complex
`singularCochainComplexFunctor R` (built from Mathlib's `singularChainComplexFunctor`)
using explicit front and back face morphisms in `SimplexCategory`.

## Main Definitions and Theorems

1. **Simplicial front and back inclusions:** `frontHom p q : ⦋p⦌ ⟶ ⦋p + q⦌`,
   `backHom p q : ⦋q⦌ ⟶ ⦋p + q⦌`, and `simplexEqHom`.
2. **Cochain cup product:** `cochainCast`, `cochainCup`, unit `cochainOne`,
   associativity `cochainCup_assoc`, unit laws `cochainCup_one_left` /
   `cochainCup_one_right`, and naturality `cochainCup_natural`.
3. **Graded Leibniz rule:** `d_cochainCup` (`d (a ⌣ b) = (d a) ⌣ b + (-1)^p • (a ⌣ d b)`)
   and its sign-free mod-2 specialization `d_cochainCup_mod2`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SingularCohomology

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

universe w

/-! ### 1. Front, Back, and Degree-Cast Morphisms in `SimplexCategory` -/

/-- Front `p`-face inclusion `⦋p⦌ ⟶ ⦋p + q⦌`, sending `i ↦ i`. -/
def frontHom (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i : Fin (p + 1) => ⟨i.1, by omega⟩, fun _ _ h => h⟩

/-- Back `q`-face inclusion `⦋q⦌ ⟶ ⦋p + q⦌`, sending `j ↦ p + j`. -/
def backHom (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun j : Fin (q + 1) => ⟨p + j.1, by omega⟩,
    fun _ _ h => Nat.add_le_add_left h p⟩

/-- Canonical isomorphism `⦋m⦌ ⟶ ⦋n⦌` from an equality of dimensions `m = n`. -/
def simplexEqHom {m n : ℕ} (h : m = n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i : Fin (m + 1) => ⟨i.1, by omega⟩, fun _ _ hle => hle⟩

private lemma val_succAbove {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (i.succAbove a : ℕ) = if a.1 < i.1 then a.1 else a.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

private lemma delta_frontHom_le {p q : ℕ} (i : Fin (p + 1)) :
    frontHom p q ≫ SimplexCategory.δ (⟨i.1, by omega⟩ : Fin (p + q + 2)) =
      (SimplexCategory.δ i.castSucc ≫ frontHom (p + 1) q) ≫
        simplexEqHom (Nat.add_right_comm p 1 q) := by
  ext k; have hk : k.1 < p + 1 := k.2
  change ((⟨i.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨k.1, by omega⟩ : ℕ) =
    ((i.castSucc.succAbove k : Fin (p + 2)) : ℕ)
  simp only [val_succAbove, Fin.val_castSucc]

private lemma delta_backHom_le {p q : ℕ} (i : Fin (p + 1)) :
    backHom p q ≫ SimplexCategory.δ (⟨i.1, by omega⟩ : Fin (p + q + 2)) =
      backHom (p + 1) q ≫ simplexEqHom (Nat.add_right_comm p 1 q) := by
  ext l; have hl : l.1 < q + 1 := l.2
  change ((⟨i.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨p + l.1, by omega⟩ : ℕ) = p + 1 + l.1
  simp only [val_succAbove]; split_ifs <;> omega

private lemma delta_frontHom_gt {p q : ℕ} (j : Fin (q + 1)) :
    frontHom p q ≫ SimplexCategory.δ (⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)) =
      frontHom p (q + 1) ≫ simplexEqHom (Nat.add_succ p q) := by
  ext k; have hk : k.1 < p + 1 := k.2
  change ((⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨k.1, by omega⟩ : ℕ) = k.1
  simp only [val_succAbove]; split_ifs <;> omega

private lemma delta_backHom_gt {p q : ℕ} (j : Fin (q + 1)) :
    backHom p q ≫ SimplexCategory.δ (⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)) =
      (SimplexCategory.δ j.succ ≫ backHom p (q + 1)) ≫
        simplexEqHom (Nat.add_succ p q) := by
  ext l; have hl : l.1 < q + 1 := l.2
  change ((⟨p + 1 + j.1, by omega⟩ : Fin (p + q + 2)).succAbove ⟨p + l.1, by omega⟩ : ℕ) =
    p + (j.succ.succAbove l : ℕ)
  simp only [val_succAbove, Fin.val_succ]; split_ifs <;> omega

private lemma frontHom_last_eq {p q : ℕ} :
    (SimplexCategory.δ (Fin.last (p + 1)) ≫ frontHom (p + 1) q) ≫
        simplexEqHom (Nat.add_right_comm p 1 q) =
      frontHom p (q + 1) ≫ simplexEqHom (Nat.add_succ p q) := by
  ext k; have hk : k.1 < p + 1 := k.2
  change ((Fin.last (p + 1)).succAbove k : ℕ) = k.1
  simp only [val_succAbove, Fin.val_last]; split_ifs <;> omega

private lemma backHom_zero_eq {p q : ℕ} :
    backHom (p + 1) q ≫ simplexEqHom (Nat.add_right_comm p 1 q) =
      (SimplexCategory.δ (0 : Fin (q + 2)) ≫ backHom p (q + 1)) ≫
        simplexEqHom (Nat.add_succ p q) := by
  ext l
  change p + 1 + l.1 = p + ((0 : Fin (q + 2)).succAbove l : ℕ)
  simp only [val_succAbove, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]; omega

/-- Pure simplicial-set Leibniz rule for the Alexander–Whitney cup product on simplex functions. -/
private lemma sset_leibniz {S : SSet.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (f : S _⦋p⦌ → R) (g : S _⦋q⦌ → R) (σ : S _⦋p + q + 1⦌) :
    (∑ i : Fin (p + q + 2), (-1 : R) ^ i.val *
      (f (S.map (frontHom p q).op (S.δ i σ)) * g (S.map (backHom p q).op (S.δ i σ)))) =
    (∑ i : Fin (p + 2), (-1 : R) ^ i.val *
      f (S.δ i (S.map (frontHom (p + 1) q).op
        (S.map (simplexEqHom (Nat.add_right_comm p 1 q)).op σ)))) *
      g (S.map (backHom (p + 1) q).op
        (S.map (simplexEqHom (Nat.add_right_comm p 1 q)).op σ)) +
    (-1 : R) ^ p *
      (f (S.map (frontHom p (q + 1)).op (S.map (simplexEqHom (Nat.add_succ p q)).op σ)) *
      ∑ j : Fin (q + 2), (-1 : R) ^ j.val *
        g (S.δ j (S.map (backHom p (q + 1)).op
          (S.map (simplexEqHom (Nat.add_succ p q)).op σ)))) := by
  have hmap : ∀ {k m l : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌) (v : ⦋m⦌ ⟶ ⦋l⦌) (τ : S _⦋l⦌),
      S.map u.op (S.map v.op τ) = S.map (u ≫ v).op τ := fun u v τ => by
    rw [op_comp, Functor.map_comp]; rfl
  have hδ : ∀ {m : ℕ} (i : Fin (m + 2)) (τ : S _⦋m + 1⦌),
      S.δ i τ = S.map (SimplexCategory.δ i).op τ := fun _ _ => rfl
  simp only [Finset.sum_mul, Finset.mul_sum]
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  have hS1 :
      (∑ i : Fin (p + 1), (-1 : R) ^ ((e (Fin.castAdd (q + 1) i) : Fin (p + q + 2)) : ℕ) *
        (f (S.map (frontHom p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)) *
         g (S.map (backHom p q).op (S.δ (e (Fin.castAdd (q + 1) i)) σ)))) =
      ∑ i : Fin (p + 1), (-1 : R) ^ (i.castSucc : ℕ) *
        f (S.δ i.castSucc
          (S.map (frontHom (p + 1) q).op (S.map (simplexEqHom (Nat.add_right_comm p 1 q)).op σ))) *
        g (S.map (backHom (p + 1) q).op (S.map (simplexEqHom (Nat.add_right_comm p 1 q)).op σ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : e (Fin.castAdd (q + 1) i) = ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [he, hδ, hδ, hmap, hmap, hmap, hmap, hmap, delta_frontHom_le i, delta_backHom_le i,
      Fin.val_castSucc, mul_assoc]
  have hS2 :
      (∑ j : Fin (q + 1), (-1 : R) ^ ((e (Fin.natAdd (p + 1) j) : Fin (p + q + 2)) : ℕ) *
        (f (S.map (frontHom p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)) *
         g (S.map (backHom p q).op (S.δ (e (Fin.natAdd (p + 1) j)) σ)))) =
      ∑ j : Fin (q + 1), (-1 : R) ^ p *
        (f (S.map (frontHom p (q + 1)).op (S.map (simplexEqHom (Nat.add_succ p q)).op σ)) *
          ((-1 : R) ^ (j.succ : ℕ) * g (S.δ j.succ (S.map (backHom p (q + 1)).op
            (S.map (simplexEqHom (Nat.add_succ p q)).op σ))))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : e (Fin.natAdd (p + 1) j) = ⟨p + 1 + j.1, by omega⟩ := Fin.ext rfl
    rw [he, hδ, hδ, hmap, hmap, hmap, hmap, hmap, delta_frontHom_gt j, delta_backHom_gt j]
    simp only [Fin.val_succ]
    rw [show p + 1 + j.1 = p + (j.1 + 1) by omega, pow_add]; ring
  have hmidF : S.δ (Fin.last (p + 1))
      (S.map (frontHom (p + 1) q).op (S.map (simplexEqHom (Nat.add_right_comm p 1 q)).op σ)) =
      S.map (frontHom p (q + 1)).op (S.map (simplexEqHom (Nat.add_succ p q)).op σ) := by
    rw [hδ, hmap, hmap, hmap, frontHom_last_eq]
  have hmidB : S.map (backHom (p + 1) q).op
      (S.map (simplexEqHom (Nat.add_right_comm p 1 q)).op σ) =
      S.δ (0 : Fin (q + 2)) (S.map (backHom p (q + 1)).op
        (S.map (simplexEqHom (Nat.add_succ p q)).op σ)) := by
    rw [hδ, hmap, hmap, hmap, backHom_zero_eq]
  rw [hS1, hS2, hmidF, hmidB, Fin.val_last, Fin.val_zero, pow_zero, one_mul]
  have hcancel : ∀ s₁ s₂ x y : R,
      s₁ + s₂ = (s₁ + (-1 : R) ^ (p + 1) * x * y) + ((-1 : R) ^ p * (x * y) + s₂) :=
    fun s₁ s₂ x y => by rw [pow_succ]; ring
  exact hcancel _ _ _ _

/-! ### 2. Alexander–Whitney Cochain Cup Product and Graded Leibniz Rule -/

/-- Canonical `R`-linear equivalence `C^m(X; R) ≃ₗ[R] C^n(X; R)` from `m = n`. -/
noncomputable def cochainCast {X : TopCat.{w}} {R : Type w} [CommRing R] {m n : ℕ} (h : m = n) :
    ((singularCochainComplexFunctor R).obj (op X)).X m ≃ₗ[R]
    ((singularCochainComplexFunctor R).obj (op X)).X n := by
  subst h; exact LinearEquiv.refl R _

@[simp]
lemma cochainCast_refl {X : TopCat.{w}} {R : Type w} [CommRing R] (n : ℕ)
    (c : ((singularCochainComplexFunctor R).obj (op X)).X n) :
    cochainCast (rfl : n = n) c = c := rfl

lemma cochainCast_trans {X : TopCat.{w}} {R : Type w} [CommRing R] {k m n : ℕ}
    (h₁ : k = m) (h₂ : m = n) (c : ((singularCochainComplexFunctor R).obj (op X)).X k) :
    cochainCast h₂ (cochainCast h₁ c) = cochainCast (h₁.trans h₂) c := by
  subst h₁; subst h₂; rfl

lemma cochainEquiv_cochainCast {X : TopCat.{w}} {R : Type w} [CommRing R] {m n : ℕ} (h : m = n)
    (c : ((singularCochainComplexFunctor R).obj (op X)).X m)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEquiv X R n (cochainCast h c) σ =
      cochainEquiv X R m c ((TopCat.toSSet.obj X).map (simplexEqHom h).op σ) := by
  subst h
  have hid : simplexEqHom (rfl : m = m) = 𝟙 ⦋m⦌ := by ext i; rfl
  rw [hid, op_id, CategoryTheory.Functor.map_id]; rfl

/-- Alexander–Whitney cup product on singular cochains. -/
noncomputable def cochainCup {X : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ} :
    ((singularCochainComplexFunctor R).obj (op X)).X p →ₗ[R]
    ((singularCochainComplexFunctor R).obj (op X)).X q →ₗ[R]
    ((singularCochainComplexFunctor R).obj (op X)).X (p + q) :=
  LinearMap.mk₂ R
    (fun a b => (cochainEquiv X R (p + q)).symm fun σ =>
      cochainEquiv X R p a ((TopCat.toSSet.obj X).map (frontHom p q).op σ) *
      cochainEquiv X R q b ((TopCat.toSSet.obj X).map (backHom p q).op σ))
    (fun _ _ _ => by
      apply (cochainEquiv X R (p + q)).injective; funext σ
      simp only [LinearEquiv.apply_symm_apply, map_add, Pi.add_apply, add_mul])
    (fun _ _ _ => by
      apply (cochainEquiv X R (p + q)).injective; funext σ
      simp only [LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun _ _ _ => by
      apply (cochainEquiv X R (p + q)).injective; funext σ
      simp only [LinearEquiv.apply_symm_apply, map_add, Pi.add_apply, mul_add])
    (fun _ _ _ => by
      apply (cochainEquiv X R (p + q)).injective; funext σ
      simp only [LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul]; ring)

theorem cochainEquiv_cochainCup {X : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (a : ((singularCochainComplexFunctor R).obj (op X)).X p)
    (b : ((singularCochainComplexFunctor R).obj (op X)).X q)
    (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    cochainEquiv X R (p + q) (cochainCup a b) σ =
      cochainEquiv X R p a ((TopCat.toSSet.obj X).map (frontHom p q).op σ) *
      cochainEquiv X R q b ((TopCat.toSSet.obj X).map (backHom p q).op σ) :=
  congrFun ((cochainEquiv X R (p + q)).apply_symm_apply _) σ

/-- Constant `1` singular `0`-cochain. -/
noncomputable def cochainOne (X : TopCat.{w}) (R : Type w) [CommRing R] :
    ((singularCochainComplexFunctor R).obj (op X)).X 0 :=
  (cochainEquiv X R 0).symm (fun _ => 1)

lemma cochainEquiv_cochainOne (X : TopCat.{w}) (R : Type w) [CommRing R]
    (σ : (TopCat.toSSet.obj X) _⦋0⦌) :
    cochainEquiv X R 0 (cochainOne X R) σ = 1 :=
  congrFun ((cochainEquiv X R 0).apply_symm_apply (fun _ => 1)) σ

theorem d_cochainOne (X : TopCat.{w}) (R : Type w) [CommRing R] :
    ((singularCochainComplexFunctor R).obj (op X)).d 0 1 (cochainOne X R) = 0 := by
  apply (cochainEquiv X R 1).injective; funext σ
  rw [cochainEquiv_d, map_zero, Pi.zero_apply, Fin.sum_univ_two]
  simp only [cochainEquiv_cochainOne, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
    add_neg_cancel]

/-- Associativity of the cochain cup product. -/
theorem cochainCup_assoc {X : TopCat.{w}} {R : Type w} [CommRing R] {p q r : ℕ}
    (a : ((singularCochainComplexFunctor R).obj (op X)).X p)
    (b : ((singularCochainComplexFunctor R).obj (op X)).X q)
    (c : ((singularCochainComplexFunctor R).obj (op X)).X r) :
    cochainCast (Nat.add_assoc p q r) (cochainCup (cochainCup a b) c) =
      cochainCup a (cochainCup b c) := by
  apply (cochainEquiv X R (p + (q + r))).injective; funext σ
  rw [cochainEquiv_cochainCast, cochainEquiv_cochainCup, cochainEquiv_cochainCup,
    cochainEquiv_cochainCup, cochainEquiv_cochainCup]
  have h1 : (frontHom p q ≫ frontHom (p + q) r) ≫ simplexEqHom (Nat.add_assoc p q r) =
      frontHom p (q + r) := by ext k; rfl
  have h2 : (backHom p q ≫ frontHom (p + q) r) ≫ simplexEqHom (Nat.add_assoc p q r) =
      frontHom q r ≫ backHom p (q + r) := by ext k; rfl
  have h3 : backHom (p + q) r ≫ simplexEqHom (Nat.add_assoc p q r) =
      backHom q r ≫ backHom p (q + r) := by ext k; change p + q + k.1 = p + (q + k.1); omega
  have hf : ∀ {m n l : ℕ} (u : ⦋m⦌ ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ ⦋l⦌) (τ : (TopCat.toSSet.obj X) _⦋l⦌),
      (TopCat.toSSet.obj X).map u.op ((TopCat.toSSet.obj X).map v.op τ) =
        (TopCat.toSSet.obj X).map (u ≫ v).op τ := fun u v τ => by
    rw [op_comp, Functor.map_comp]; rfl
  rw [hf, hf, hf, hf, hf, hf, hf, h1, h2, h3, mul_assoc]

/-- Left unit law `1 ⌣ b = b` on cochains. -/
theorem cochainCup_one_left {X : TopCat.{w}} {R : Type w} [CommRing R] {q : ℕ}
    (b : ((singularCochainComplexFunctor R).obj (op X)).X q) :
    cochainCast (Nat.zero_add q) (cochainCup (cochainOne X R) b) = b := by
  apply (cochainEquiv X R q).injective; funext σ
  rw [cochainEquiv_cochainCast, cochainEquiv_cochainCup, cochainEquiv_cochainOne, one_mul]
  have h : backHom 0 q ≫ simplexEqHom (Nat.zero_add q) = 𝟙 ⦋q⦌ := by
    ext j; change 0 + j.1 = j.1; omega
  have hf : (TopCat.toSSet.obj X).map (backHom 0 q).op
      ((TopCat.toSSet.obj X).map (simplexEqHom (Nat.zero_add q)).op σ) =
      (TopCat.toSSet.obj X).map (backHom 0 q ≫ simplexEqHom (Nat.zero_add q)).op σ := by
    rw [op_comp, Functor.map_comp]; rfl
  rw [hf, h, op_id, CategoryTheory.Functor.map_id]; rfl

/-- Right unit law `a ⌣ 1 = a` on cochains. -/
theorem cochainCup_one_right {X : TopCat.{w}} {R : Type w} [CommRing R] {p : ℕ}
    (a : ((singularCochainComplexFunctor R).obj (op X)).X p) :
    cochainCast (Nat.add_zero p) (cochainCup a (cochainOne X R)) = a := by
  apply (cochainEquiv X R p).injective; funext σ
  rw [cochainEquiv_cochainCast, cochainEquiv_cochainCup, cochainEquiv_cochainOne, mul_one]
  have h : frontHom p 0 ≫ simplexEqHom (Nat.add_zero p) = 𝟙 ⦋p⦌ := by ext i; rfl
  have hf : (TopCat.toSSet.obj X).map (frontHom p 0).op
      ((TopCat.toSSet.obj X).map (simplexEqHom (Nat.add_zero p)).op σ) =
      (TopCat.toSSet.obj X).map (frontHom p 0 ≫ simplexEqHom (Nat.add_zero p)).op σ := by
    rw [op_comp, Functor.map_comp]; rfl
  rw [hf, h, op_id, CategoryTheory.Functor.map_id]; rfl

/-- Naturality of the cochain cup product under pullback along `f : X ⟶ Y`. -/
theorem cochainCup_natural {X Y : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (f : X ⟶ Y)
    (a : ((singularCochainComplexFunctor R).obj (op Y)).X p)
    (b : ((singularCochainComplexFunctor R).obj (op Y)).X q) :
    ((singularCochainComplexFunctor R).map f.op).f (p + q) (cochainCup a b) =
      cochainCup (((singularCochainComplexFunctor R).map f.op).f p a)
        (((singularCochainComplexFunctor R).map f.op).f q b) := by
  apply (cochainEquiv X R (p + q)).injective; funext σ
  rw [cochainEquiv_map, cochainEquiv_cochainCup, cochainEquiv_cochainCup,
    cochainEquiv_map, cochainEquiv_map]
  have hnat : ∀ {m : ℕ} (u : ⦋m⦌ ⟶ ⦋p + q⦌),
      (TopCat.toSSet.map f).app (op ⦋m⦌) ((TopCat.toSSet.obj X).map u.op σ) =
        (TopCat.toSSet.obj Y).map u.op ((TopCat.toSSet.map f).app (op ⦋p + q⦌) σ) :=
    fun u => (congrArg (fun g => g σ) ((TopCat.toSSet.map f).naturality u.op)).symm
  rw [hnat (frontHom p q), hnat (backHom p q)]

/-- Graded Leibniz rule: `d (a ⌣ b) = (d a) ⌣ b + (-1)^p • (a ⌣ d b)`. -/
theorem d_cochainCup {X : TopCat.{w}} {R : Type w} [CommRing R] {p q : ℕ}
    (a : ((singularCochainComplexFunctor R).obj (op X)).X p)
    (b : ((singularCochainComplexFunctor R).obj (op X)).X q) :
    ((singularCochainComplexFunctor R).obj (op X)).d (p + q) (p + q + 1) (cochainCup a b) =
      cochainCast (Nat.add_right_comm p 1 q)
        (cochainCup (((singularCochainComplexFunctor R).obj (op X)).d p (p + 1) a) b) +
      (-1 : R) ^ p • cochainCast (Nat.add_succ p q)
        (cochainCup a (((singularCochainComplexFunctor R).obj (op X)).d q (q + 1) b)) := by
  apply (cochainEquiv X R (p + q + 1)).injective; funext σ
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cochainEquiv_d, cochainEquiv_cochainCast, cochainEquiv_cochainCast,
    cochainEquiv_cochainCup, cochainEquiv_cochainCup, cochainEquiv_d, cochainEquiv_d]
  have hL : (∑ i : Fin (p + q + 2), (-1 : R) ^ i.val *
      cochainEquiv X R (p + q) (cochainCup a b) ((TopCat.toSSet.obj X).δ i σ)) =
      ∑ i : Fin (p + q + 2), (-1 : R) ^ i.val *
        (cochainEquiv X R p a ((TopCat.toSSet.obj X).map (frontHom p q).op
            ((TopCat.toSSet.obj X).δ i σ)) *
         cochainEquiv X R q b ((TopCat.toSSet.obj X).map (backHom p q).op
            ((TopCat.toSSet.obj X).δ i σ))) :=
    Finset.sum_congr rfl fun i _ => by rw [cochainEquiv_cochainCup]
  rw [hL]
  exact sset_leibniz (cochainEquiv X R p a) (cochainEquiv X R q b) σ

/-- Sign-free mod-2 Leibniz rule: `d (a ⌣ b) = (d a) ⌣ b + a ⌣ (d b)`. -/
theorem d_cochainCup_mod2 {X : TopCat.{0}} {p q : ℕ}
    (a : (mod2SingularCochainComplex.obj (op X)).X p)
    (b : (mod2SingularCochainComplex.obj (op X)).X q) :
    (mod2SingularCochainComplex.obj (op X)).d (p + q) (p + q + 1) (cochainCup a b) =
      cochainCast (Nat.add_right_comm p 1 q)
        (cochainCup ((mod2SingularCochainComplex.obj (op X)).d p (p + 1) a) b) +
      cochainCast (Nat.add_succ p q)
        (cochainCup a ((mod2SingularCochainComplex.obj (op X)).d q (q + 1) b)) := by
  rw [d_cochainCup]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg, one_pow, one_smul]

end SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
