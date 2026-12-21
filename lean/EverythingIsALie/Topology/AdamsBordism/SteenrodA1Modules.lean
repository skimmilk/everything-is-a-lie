/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1AlgebraBase

/-!
# Graded `𝒜(1)`-Modules, Morphisms, Suspension, and Free Generators

Defines `GradedA1Module`, homogeneous basis action `actBasis` with `basisMul` compatibility,
degree-0 `𝒜(1)`-homomorphisms `A1Hom`, the trivial module `trivialA1Module`, suspension
`suspend`, and single-generator free `𝒜(1)`-modules `freeA1Gen`.
-/

namespace EverythingIsALie.Topology.SteenrodA1Algebra

open scoped BigOperators

/-! ### Part 1: Graded `𝒜(1)`-Modules, Basis Actions, and Morphisms -/

/-- A `ℕ`-graded left `𝒜(1)`-module over `𝔽₂`. -/
structure GradedA1Module where
  carrier : ℕ → Type
  addCommGroup : ∀ t, AddCommGroup (carrier t)
  module : ∀ t, Module (ZMod 2) (carrier t)
  actSq1 : ∀ t, carrier t →ₗ[ZMod 2] carrier (t + 1)
  actSq2 : ∀ t, carrier t →ₗ[ZMod 2] carrier (t + 2)
  sq1_sq1 : ∀ t (x : carrier t), actSq1 (t + 1) (actSq1 t x) = 0
  sq2_sq2 : ∀ t (x : carrier t),
    actSq2 (t + 2) (actSq2 t x) = actSq1 (t + 3) (actSq2 (t + 1) (actSq1 t x))
  top_rel : ∀ t (x : carrier t),
    actSq1 (t + 5) (actSq2 (t + 3) (actSq1 (t + 2) (actSq2 t x))) =
    actSq2 (t + 4) (actSq1 (t + 3) (actSq2 (t + 1) (actSq1 t x))) :=
    fun t x => by rw [← sq2_sq2 (t + 2) (actSq2 t x), sq2_sq2 t x]

attribute [instance] GradedA1Module.addCommGroup GradedA1Module.module

namespace GradedA1Module

/-- Linear isomorphism transporting a graded piece across equal degrees. -/
def castDeg (M : GradedA1Module) {t₁ t₂ : ℕ} (h : t₁ = t₂) :
    M.carrier t₁ ≃ₗ[ZMod 2] M.carrier t₂ :=
  h ▸ LinearEquiv.refl (ZMod 2) (M.carrier t₁)

@[simp] lemma castDeg_refl (M : GradedA1Module) (t : ℕ) (x : M.carrier t) :
    M.castDeg (rfl : t = t) x = x := rfl

lemma castDeg_trans (M : GradedA1Module) {t₁ t₂ t₃ : ℕ} (h1 : t₁ = t₂) (h2 : t₂ = t₃)
    (x : M.carrier t₁) :
    M.castDeg h2 (M.castDeg h1 x) = M.castDeg (h1.trans h2) x := by
  subst h1; subst h2; rfl

/-- Action of each of the 8 basis elements of `𝒜(1)` on `M`. -/
def actBasis (M : GradedA1Module) :
    ∀ (b : Fin 8) (t : ℕ), M.carrier t →ₗ[ZMod 2] M.carrier (t + basisDeg b)
  | 0, _ => LinearMap.id
  | 1, t => M.actSq1 t
  | 2, t => M.actSq2 t
  | 3, t => (M.actSq1 (t + 2)).comp (M.actSq2 t)
  | 4, t => (M.actSq2 (t + 1)).comp (M.actSq1 t)
  | 5, t => (M.actSq1 (t + 3)).comp ((M.actSq2 (t + 1)).comp (M.actSq1 t))
  | 6, t => (M.actSq2 (t + 3)).comp ((M.actSq1 (t + 2)).comp (M.actSq2 t))
  | 7, t => (M.actSq1 (t + 5)).comp
      ((M.actSq2 (t + 3)).comp ((M.actSq1 (t + 2)).comp (M.actSq2 t)))

lemma actSq1_actSq2_actSq2 (M : GradedA1Module) (t : ℕ) (x : M.carrier t) :
    M.actSq1 (t + 4) (M.actSq2 (t + 2) (M.actSq2 t x)) = 0 := by
  rw [M.sq2_sq2 t x, M.sq1_sq1 (t + 3)]

lemma actSq2_actSq2_actSq1 (M : GradedA1Module) (t : ℕ) (x : M.carrier t) :
    M.actSq2 (t + 3) (M.actSq2 (t + 1) (M.actSq1 t x)) = 0 := by
  rw [M.sq2_sq2 (t + 1), M.sq1_sq1 t, map_zero, map_zero]

private lemma actSq1_actBasis_none (M : GradedA1Module) :
    ∀ (j : Fin 8), basisMul 1 j = none →
      ∀ t (x : M.carrier t), M.actSq1 (t + basisDeg j) (M.actBasis j t x) = 0
  | 1, _, t, x => M.sq1_sq1 t x
  | 3, _, t, x => M.sq1_sq1 (t + 2) (M.actSq2 t x)
  | 5, _, t, x => M.sq1_sq1 (t + 3) (M.actSq2 (t + 1) (M.actSq1 t x))
  | 7, _, t, x => M.sq1_sq1 (t + 5) (M.actSq2 (t + 3) (M.actSq1 (t + 2) (M.actSq2 t x)))

private lemma actSq2_actBasis_none (M : GradedA1Module) :
    ∀ (j : Fin 8), basisMul 2 j = none →
      ∀ t (x : M.carrier t), M.actSq2 (t + basisDeg j) (M.actBasis j t x) = 0
  | 4, _, t, x => M.actSq2_actSq2_actSq1 t x
  | 6, _, t, x => M.actSq2_actSq2_actSq1 (t + 2) (M.actSq2 t x)
  | 7, _, t, x => by
    change M.actSq2 (t + 6)
      (M.actSq1 (t + 5) (M.actSq2 (t + 3) (M.actSq1 (t + 2) (M.actSq2 t x)))) = 0
    rw [M.top_rel t x, M.sq2_sq2 (t + 4), M.sq1_sq1 (t + 3), map_zero, map_zero]

private lemma actSq1_actBasis_some (M : GradedA1Module) :
    ∀ (j k : Fin 8) (h : basisMul 1 j = some k) (t : ℕ) (x : M.carrier t),
      M.castDeg (by have := basisMul_deg 1 j k h; have h1 : basisDeg 1 = 1 := rfl; omega)
        (M.actSq1 (t + basisDeg j) (M.actBasis j t x)) = M.actBasis k t x
  | 0, 1, _, _, _ => rfl
  | 2, 3, _, _, _ => rfl
  | 4, 5, _, _, _ => rfl
  | 6, 7, _, _, _ => rfl

private lemma actSq2_actBasis_some (M : GradedA1Module) :
    ∀ (j k : Fin 8) (h : basisMul 2 j = some k) (t : ℕ) (x : M.carrier t),
      M.castDeg (by have := basisMul_deg 2 j k h; have h2 : basisDeg 2 = 2 := rfl; omega)
        (M.actSq2 (t + basisDeg j) (M.actBasis j t x)) = M.actBasis k t x
  | 0, 2, _, _, _ => rfl
  | 1, 4, _, _, _ => rfl
  | 2, 5, _, t, x => M.sq2_sq2 t x
  | 3, 6, _, _, _ => rfl
  | 5, 7, _, t, x => (M.top_rel t x).symm

/-- Action compatibility when `basisMul i j = none`: `e_i (e_j x) = 0`. -/
theorem actBasis_comp_none (M : GradedA1Module) (i j : Fin 8) (h : basisMul i j = none)
    (t : ℕ) (x : M.carrier t) :
    M.actBasis i (t + basisDeg j) (M.actBasis j t x) = 0 := by
  have h1 := M.actSq1_actBasis_none
  have h2 := M.actSq2_actBasis_none
  have h1s := M.actSq1_actBasis_some
  have h2s := M.actSq2_actBasis_some
  match i with
  | 0 => simp [basisMul] at h
  | 1 => exact h1 j h t x
  | 2 => exact h2 j h t x
  | 3 =>
    change M.actSq1 (t + basisDeg j + 2) (M.actSq2 (t + basisDeg j) (M.actBasis j t x)) = 0
    cases hm : basisMul 2 j with
    | none => rw [h2 j hm t x, map_zero]
    | some m =>
      have hm1 : basisMul 1 m = none := by
        have := basisMul_assoc 1 2 j
        simp only [show basisMul 1 2 = some 3 from rfl, Option.bind_some, h, hm] at this
        exact this.symm
      have hdeg : t + basisDeg j + 2 = t + basisDeg m := by
        have := basisMul_deg 2 j m hm; simp [basisDeg] at this ⊢; omega
      have hstep : M.castDeg hdeg (M.actSq2 (t + basisDeg j) (M.actBasis j t x)) =
          M.actBasis m t x := h2s j m hm t x
      have hcast : ∀ {a b : ℕ} (e : a = b) (y : M.carrier a),
          M.actSq1 a y = M.castDeg (by omega) (M.actSq1 b (M.castDeg e y)) := by
        rintro a _ rfl y; rfl
      rw [hcast hdeg, hstep, h1 m hm1 t x, map_zero]
  | 4 =>
    change M.actSq2 (t + basisDeg j + 1) (M.actSq1 (t + basisDeg j) (M.actBasis j t x)) = 0
    cases hm : basisMul 1 j with
    | none => rw [h1 j hm t x, map_zero]
    | some m =>
      have hm2 : basisMul 2 m = none := by
        have := basisMul_assoc 2 1 j
        simp only [show basisMul 2 1 = some 4 from rfl, Option.bind_some, h, hm] at this
        exact this.symm
      have hdeg : t + basisDeg j + 1 = t + basisDeg m := by
        have := basisMul_deg 1 j m hm; simp [basisDeg] at this ⊢; omega
      have hstep := h1s j m hm t x
      have hcast : ∀ {a b : ℕ} (e : a = b) (y : M.carrier a),
          M.actSq2 a y = M.castDeg (by omega) (M.actSq2 b (M.castDeg e y)) := by
        rintro a _ rfl y; rfl
      rw [hcast hdeg, hstep, h2 m hm2 t x, map_zero]
  | 5 =>
    change M.actSq1 (t + basisDeg j + basisDeg 4) (M.actBasis 4 (t + basisDeg j) (M.actBasis j t x)) = 0
    cases hm : basisMul 4 j with
    | none => rw [M.actBasis_comp_none 4 j hm t x, map_zero]
    | some m =>
      have hm1 : basisMul 1 m = none := by
        have := basisMul_assoc 1 4 j
        simp only [show basisMul 1 4 = some 5 from rfl, Option.bind_some, h, hm] at this
        exact this.symm
      have hdeg : t + basisDeg j + basisDeg 4 = t + basisDeg m := by
        have := basisMul_deg 4 j m hm; omega
      have hcast : ∀ {a b : ℕ} (e : a = b) (y : M.carrier a),
          M.actSq1 a y = M.castDeg (by omega) (M.actSq1 b (M.castDeg e y)) := by
        rintro a _ rfl y; rfl
      rw [hcast hdeg]
      have h4 : M.castDeg hdeg (M.actBasis 4 (t + basisDeg j) (M.actBasis j t x)) =
          M.actBasis m t x := by
        revert hdeg
        match j, m, hm with
        | 0, 4, _ => intro _; rfl
        | 2, 6, _ => intro _; rfl
        | 4, 7, _ => intro _; exact (M.top_rel t x).symm
      rw [h4, h1 m hm1 t x, map_zero]
  | 6 =>
    change M.actSq2 (t + basisDeg j + basisDeg 3) (M.actBasis 3 (t + basisDeg j) (M.actBasis j t x)) = 0
    cases hm : basisMul 3 j with
    | none => rw [M.actBasis_comp_none 3 j hm t x, map_zero]
    | some m =>
      have hm2 : basisMul 2 m = none := by
        have := basisMul_assoc 2 3 j
        simp only [show basisMul 2 3 = some 6 from rfl, Option.bind_some, h, hm] at this
        exact this.symm
      have hdeg : t + basisDeg j + basisDeg 3 = t + basisDeg m := by
        have := basisMul_deg 3 j m hm; omega
      have hcast : ∀ {a b : ℕ} (e : a = b) (y : M.carrier a),
          M.actSq2 a y = M.castDeg (by omega) (M.actSq2 b (M.castDeg e y)) := by
        rintro a _ rfl y; rfl
      rw [hcast hdeg]
      have h3 : M.castDeg hdeg (M.actBasis 3 (t + basisDeg j) (M.actBasis j t x)) =
          M.actBasis m t x := by
        revert hdeg
        match j, m, hm with
        | 0, 3, _ => intro _; rfl
        | 1, 5, _ => intro _; rfl
        | 3, 7, _ => intro _; rfl
      rw [h3, h2 m hm2 t x, map_zero]
  | 7 =>
    change M.actSq1 (t + basisDeg j + basisDeg 6) (M.actBasis 6 (t + basisDeg j) (M.actBasis j t x)) = 0
    cases hm : basisMul 6 j with
    | none => rw [M.actBasis_comp_none 6 j hm t x, map_zero]
    | some m =>
      have hm1 : basisMul 1 m = none := by
        have := basisMul_assoc 1 6 j
        simp only [show basisMul 1 6 = some 7 from rfl, Option.bind_some, h, hm] at this
        exact this.symm
      have hdeg : t + basisDeg j + basisDeg 6 = t + basisDeg m := by
        have := basisMul_deg 6 j m hm; omega
      have hcast : ∀ {a b : ℕ} (e : a = b) (y : M.carrier a),
          M.actSq1 a y = M.castDeg (by omega) (M.actSq1 b (M.castDeg e y)) := by
        rintro a _ rfl y; rfl
      rw [hcast hdeg]
      have h6 : M.castDeg hdeg (M.actBasis 6 (t + basisDeg j) (M.actBasis j t x)) =
          M.actBasis m t x := by
        revert hdeg
        match j, m, hm with
        | 0, 6, _ => intro _; rfl
        | 1, 7, _ => intro _; exact (M.top_rel t x).symm
      rw [h6, h1 m hm1 t x, map_zero]

/-- Action compatibility when `basisMul i j = some k`: `e_i (e_j x) = e_k x`. -/
theorem actBasis_comp_some (M : GradedA1Module) :
    ∀ (i j k : Fin 8) (h : basisMul i j = some k) (t : ℕ) (x : M.carrier t),
      M.castDeg (by have := basisMul_deg i j k h; omega)
        (M.actBasis i (t + basisDeg j) (M.actBasis j t x)) =
      M.actBasis k t x
  | 0, _, _, h, _, _ => by cases h; rfl
  | 1, j, k, h, t, x => M.actSq1_actBasis_some j k h t x
  | 2, j, k, h, t, x => M.actSq2_actBasis_some j k h t x
  | 3, 0, 3, _, _, _ => rfl
  | 3, 1, 5, _, _, _ => rfl
  | 3, 3, 7, _, _, _ => rfl
  | 4, 0, 4, _, _, _ => rfl
  | 4, 2, 6, _, _, _ => rfl
  | 4, 4, 7, _, t, x => (M.top_rel t x).symm
  | 5, 0, 5, _, _, _ => rfl
  | 5, 2, 7, _, t, x => rfl
  | 6, 0, 6, _, _, _ => rfl
  | 6, 1, 7, _, t, x => (M.top_rel t x).symm
  | 7, 0, 7, _, _, _ => rfl

end GradedA1Module

/-- Degree-0 `𝒜(1)`-linear homomorphism between graded `𝒜(1)`-modules. -/
@[ext]
structure A1Hom (M N : GradedA1Module) where
  toFun : ∀ t, M.carrier t →ₗ[ZMod 2] N.carrier t
  map_sq1 : ∀ t x, toFun (t + 1) (M.actSq1 t x) = N.actSq1 t (toFun t x)
  map_sq2 : ∀ t x, toFun (t + 2) (M.actSq2 t x) = N.actSq2 t (toFun t x)

namespace A1Hom

def id (M : GradedA1Module) : A1Hom M M where
  toFun _ := LinearMap.id
  map_sq1 _ _ := rfl
  map_sq2 _ _ := rfl

def comp {M N K : GradedA1Module} (g : A1Hom N K) (f : A1Hom M N) : A1Hom M K where
  toFun t := (g.toFun t).comp (f.toFun t)
  map_sq1 t x := by simp [f.map_sq1, g.map_sq1]
  map_sq2 t x := by simp [f.map_sq2, g.map_sq2]

instance (M N : GradedA1Module) : Zero (A1Hom M N) :=
  ⟨⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩⟩
instance (M N : GradedA1Module) : Add (A1Hom M N) :=
  ⟨fun f g => ⟨fun t => f.toFun t + g.toFun t,
    fun t x => by simp [f.map_sq1, g.map_sq1],
    fun t x => by simp [f.map_sq2, g.map_sq2]⟩⟩
instance (M N : GradedA1Module) : Neg (A1Hom M N) :=
  ⟨fun f => ⟨fun t => -f.toFun t,
    fun t x => by simp [f.map_sq1], fun t x => by simp [f.map_sq2]⟩⟩
instance (M N : GradedA1Module) : Sub (A1Hom M N) :=
  ⟨fun f g => ⟨fun t => f.toFun t - g.toFun t,
    fun t x => by simp [f.map_sq1, g.map_sq1],
    fun t x => by simp [f.map_sq2, g.map_sq2]⟩⟩
instance (M N : GradedA1Module) : SMul (ZMod 2) (A1Hom M N) :=
  ⟨fun c f => ⟨fun t => c • f.toFun t,
    fun t x => by simp [f.map_sq1], fun t x => by simp [f.map_sq2]⟩⟩

instance (M N : GradedA1Module) : AddCommGroup (A1Hom M N) where
  add_assoc a b c := by ext t x; exact add_assoc _ _ _
  zero_add a := by ext t x; exact zero_add _
  add_zero a := by ext t x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext t x; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext t x; exact sub_eq_add_neg _ _
  add_comm a b := by ext t x; exact add_comm _ _

instance (M N : GradedA1Module) : Module (ZMod 2) (A1Hom M N) where
  one_smul a := by ext t x; exact one_smul _ _
  mul_smul r s a := by ext t x; exact mul_smul _ _ _
  smul_zero r := by ext t x; exact smul_zero _
  smul_add r a b := by ext t x; exact smul_add _ _ _
  add_smul r s a := by ext t x; exact add_smul _ _ _
  zero_smul a := by ext t x; exact zero_smul _ _

lemma map_basis {M N : GradedA1Module} (f : A1Hom M N) :
    ∀ (b : Fin 8) (t : ℕ) (x : M.carrier t),
      f.toFun (t + basisDeg b) (M.actBasis b t x) = N.actBasis b t (f.toFun t x)
  | 0, _, _ => rfl
  | 1, t, x => f.map_sq1 t x
  | 2, t, x => f.map_sq2 t x
  | 3, t, x => by
    change f.toFun (t + 3) (M.actSq1 (t + 2) (M.actSq2 t x)) =
      N.actSq1 (t + 2) (N.actSq2 t (f.toFun t x))
    rw [f.map_sq1, f.map_sq2]
  | 4, t, x => by
    change f.toFun (t + 3) (M.actSq2 (t + 1) (M.actSq1 t x)) =
      N.actSq2 (t + 1) (N.actSq1 t (f.toFun t x))
    rw [f.map_sq2, f.map_sq1]
  | 5, t, x => by
    change f.toFun (t + 4) (M.actSq1 (t + 3) (M.actSq2 (t + 1) (M.actSq1 t x))) =
      N.actSq1 (t + 3) (N.actSq2 (t + 1) (N.actSq1 t (f.toFun t x)))
    rw [f.map_sq1, f.map_sq2, f.map_sq1]
  | 6, t, x => by
    change f.toFun (t + 5) (M.actSq2 (t + 3) (M.actSq1 (t + 2) (M.actSq2 t x))) =
      N.actSq2 (t + 3) (N.actSq1 (t + 2) (N.actSq2 t (f.toFun t x)))
    rw [f.map_sq2, f.map_sq1, f.map_sq2]
  | 7, t, x => by
    change f.toFun (t + 6) (M.actSq1 (t + 5) (M.actSq2 (t + 3) (M.actSq1 (t + 2) (M.actSq2 t x)))) =
      N.actSq1 (t + 5) (N.actSq2 (t + 3) (N.actSq1 (t + 2) (N.actSq2 t (f.toFun t x))))
    rw [f.map_sq1, f.map_sq2, f.map_sq1, f.map_sq2]

lemma map_castDeg {M N : GradedA1Module} (f : A1Hom M N) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (x : M.carrier t₁) :
    f.toFun t₂ (M.castDeg h x) = N.castDeg h (f.toFun t₁ x) := by
  subst h; rfl

end A1Hom

/-- Trivial `𝒜(1)`-module `𝔽₂` concentrated in degree `0`. -/
def trivialA1Module : GradedA1Module where
  carrier t := PLift (t = 0) → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 _ := 0
  actSq2 _ := 0
  sq1_sq1 _ _ := rfl
  sq2_sq2 _ _ := rfl

/-- Suspension `Σ^k M` shifting homogeneous degrees up by `k`. -/
def suspend (k : ℕ) (M : GradedA1Module) : GradedA1Module where
  carrier t := PLift (k ≤ t) → M.carrier (t - k)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t :=
    { toFun := fun f _ =>
        if h : k ≤ t then M.castDeg (by omega) (M.actSq1 (t - k) (f ⟨h⟩)) else 0
      map_add' := fun f g => funext fun _ => by split_ifs <;> simp [map_add]
      map_smul' := fun c f => funext fun _ => by split_ifs <;> simp [map_smul] }
  actSq2 t :=
    { toFun := fun f _ =>
        if h : k ≤ t then M.castDeg (by omega) (M.actSq2 (t - k) (f ⟨h⟩)) else 0
      map_add' := fun f g => funext fun _ => by split_ifs <;> simp [map_add]
      map_smul' := fun c f => funext fun _ => by split_ifs <;> simp [map_smul] }
  sq1_sq1 t f := funext fun _ => by
    by_cases h : k ≤ t
    · have h1 : k ≤ t + 1 := by omega
      simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_pos h, dif_pos h1, Pi.zero_apply]
      have haux : ∀ (m : ℕ) (e1 : t - k + 1 = m) (e2 : m + 1 = t + 2 - k) (y : M.carrier (t - k)),
          M.castDeg e2 (M.actSq1 m (M.castDeg e1 (M.actSq1 (t - k) y))) = 0 := by
        rintro _ rfl e2 y; simp [M.sq1_sq1]
      exact haux (t + 1 - k) (by omega) (by omega) (f ⟨h⟩)
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_neg h, Pi.zero_apply]
      split_ifs <;> simp
  sq2_sq2 t f := funext fun _ => by
    by_cases h : k ≤ t
    · have h1 : k ≤ t + 1 := by omega
      have h2 : k ≤ t + 2 := by omega
      have h3 : k ≤ t + 3 := by omega
      simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_pos h, dif_pos h1, dif_pos h2, dif_pos h3]
      have haux : ∀ (m1 m2 m3 : ℕ)
          (e1 : t - k + 1 = m1) (e2 : t - k + 2 = m2) (e3 : m1 + 2 = m3)
          (e4a : m2 + 2 = t + 4 - k) (e4b : m3 + 1 = t + 4 - k) (y : M.carrier (t - k)),
          M.castDeg e4a (M.actSq2 m2 (M.castDeg e2 (M.actSq2 (t - k) y))) =
          M.castDeg e4b (M.actSq1 m3 (M.castDeg e3
            (M.actSq2 m1 (M.castDeg e1 (M.actSq1 (t - k) y))))) := by
        rintro _ _ _ rfl rfl rfl e4a e4b y; simp [M.sq2_sq2]
      exact haux (t + 1 - k) (t + 2 - k) (t + 3 - k) (by omega) (by omega) (by omega)
        (by omega) (by omega) (f ⟨h⟩)
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_neg h]
      split_ifs <;> simp

lemma suspend_trivial_actBasis_eq_zero (k : ℕ) :
    ∀ (b : Fin 8), b ≠ 0 → ∀ (t : ℕ) (x : (suspend k trivialA1Module).carrier t),
      (suspend k trivialA1Module).actBasis b t x = 0 := by
  have h1 : ∀ u (y : (suspend k trivialA1Module).carrier u),
      (suspend k trivialA1Module).actSq1 u y = 0 := fun u y => funext fun _ => by
    change (if h : k ≤ u then
      trivialA1Module.castDeg _ (trivialA1Module.actSq1 (u - k) (y ⟨h⟩)) else 0) = 0
    split_ifs
    · exact map_zero _
    · rfl
  have h2 : ∀ u (y : (suspend k trivialA1Module).carrier u),
      (suspend k trivialA1Module).actSq2 u y = 0 := fun u y => funext fun _ => by
    change (if h : k ≤ u then
      trivialA1Module.castDeg _ (trivialA1Module.actSq2 (u - k) (y ⟨h⟩)) else 0) = 0
    split_ifs
    · exact map_zero _
    · rfl
  intro b hb t x
  match b with
  | 0 => exact absurd rfl hb
  | 1 => exact h1 t x
  | 2 => exact h2 t x
  | 3 => change (suspend k trivialA1Module).actSq1 (t + 2) _ = 0; exact h1 _ _
  | 4 => change (suspend k trivialA1Module).actSq2 (t + 1) _ = 0; exact h2 _ _
  | 5 => change (suspend k trivialA1Module).actSq1 (t + 3) _ = 0; exact h1 _ _
  | 6 => change (suspend k trivialA1Module).actSq2 (t + 3) _ = 0; exact h2 _ _
  | 7 => change (suspend k trivialA1Module).actSq1 (t + 5) _ = 0; exact h1 _ _

/-! ### Part 2: Free `𝒜(1)`-Modules and Universal Property -/

/-- Homogeneous degree-`t` vector space of the free `𝒜(1)`-module generated in degree `d`. -/
abbrev FreeA1Carrier (d t : ℕ) := { b : Fin 8 // d + basisDeg b = t } → ZMod 2

/-- Plain-function left multiplication by basis element `i` on `FreeA1Carrier d`. -/
def freeA1ActFun (d : ℕ) (i : Fin 8) (t : ℕ) (f : FreeA1Carrier d t) :
    FreeA1Carrier d (t + basisDeg i) :=
  fun b' => ∑ b : { b : Fin 8 // d + basisDeg b = t },
    if basisMul i b.1 = some b'.1 then f b else 0

/-- Left multiplication by basis element `i` on `FreeA1Carrier d`. -/
def freeA1Act (d : ℕ) (i : Fin 8) (t : ℕ) :
    FreeA1Carrier d t →ₗ[ZMod 2] FreeA1Carrier d (t + basisDeg i) where
  toFun := freeA1ActFun d i t
  map_add' f g := funext fun _ => by
    simp only [freeA1ActFun, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
  map_smul' c f := funext fun _ => by
    simp only [freeA1ActFun, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> simp

private lemma freeA1ActFun_comp (d : ℕ) (i j : Fin 8) (t : ℕ)
    (f : FreeA1Carrier d t)
    (b'' : { b : Fin 8 // d + basisDeg b = t + basisDeg j + basisDeg i }) :
    freeA1ActFun d i (t + basisDeg j) (freeA1ActFun d j t f) b'' =
    ∑ b : { b : Fin 8 // d + basisDeg b = t },
      if (basisMul i j).bind (fun k => basisMul k b.1) = some b''.1 then f b else 0 := by
  simp only [freeA1ActFun]
  trans (∑ b' : { b : Fin 8 // d + basisDeg b = t + basisDeg j },
    ∑ b : { b : Fin 8 // d + basisDeg b = t },
      if basisMul i b'.1 = some b''.1 ∧ basisMul j b.1 = some b'.1 then f b else 0)
  · refine Finset.sum_congr rfl fun b' _ => ?_
    split_ifs with h
    · refine Finset.sum_congr rfl fun b _ => by simp [h]
    · simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [basisMul_assoc i j b.1]
    cases hjb : basisMul j b.1 with
    | none => simp
    | some m =>
      have hm : d + basisDeg m = t + basisDeg j := by
        have := basisMul_deg j b.1 m hjb; omega
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro x _ hx
        have hne : m ≠ x.1 := fun h => hx (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Free `𝒜(1)`-module on a single generator in degree `d`. -/
def freeA1Gen (d : ℕ) : GradedA1Module where
  carrier t := FreeA1Carrier d t
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t := freeA1Act d 1 t
  actSq2 t := freeA1Act d 2 t
  sq1_sq1 t f := funext fun b'' => by
    change freeA1ActFun d 1 (t + basisDeg 1) (freeA1ActFun d 1 t f) b'' = 0
    rw [freeA1ActFun_comp d 1 1 t f b'']; simp [basisMul]
  sq2_sq2 t f := funext fun b'' => by
    change freeA1ActFun d 2 (t + basisDeg 2) (freeA1ActFun d 2 t f) b'' =
      freeA1ActFun d 1 (t + 3) (freeA1ActFun d 2 (t + 1) (freeA1ActFun d 1 t f)) b''
    rw [freeA1ActFun_comp d 2 2 t f b'']
    change _ = freeA1ActFun d 1 (t + 1 + basisDeg 2)
      (freeA1ActFun d 2 (t + 1) (freeA1ActFun d 1 t f)) b''
    rw [freeA1ActFun_comp d 1 2 (t + 1) (freeA1ActFun d 1 t f) b'']
    change _ = freeA1ActFun d 3 (t + basisDeg 1) (freeA1ActFun d 1 t f) b''
    rw [freeA1ActFun_comp d 3 1 t f b'']
    rfl

lemma freeA1Gen_actBasis (d : ℕ) :
    ∀ (b : Fin 8) (t : ℕ) (f : (freeA1Gen d).carrier t),
      (freeA1Gen d).actBasis b t f = freeA1ActFun d b t f
  | 0, _, f => funext fun x => by
    change f ⟨x.1, x.2⟩ = ∑ b : { b : Fin 8 // d + basisDeg b = _ },
      if basisMul 0 b.1 = some x.1 then f b else 0
    rw [Finset.sum_eq_single ⟨x.1, x.2⟩]
    · simp [basisMul_zero_left]
    · intro y _ hy; simp [basisMul_zero_left, show y.1 ≠ x.1 from fun h => hy (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, t, f => funext fun x => freeA1ActFun_comp d 1 2 t f x
  | 4, t, f => funext fun x => freeA1ActFun_comp d 2 1 t f x
  | 5, t, f => funext fun x => by
    change freeA1ActFun d 1 (t + basisDeg 1 + basisDeg 2)
      (freeA1ActFun d 2 (t + basisDeg 1) (freeA1ActFun d 1 t f)) x = _
    rw [freeA1ActFun_comp d 1 2 (t + basisDeg 1) _ x]
    exact freeA1ActFun_comp d 3 1 t f x
  | 6, t, f => funext fun x => by
    change freeA1ActFun d 2 (t + basisDeg 2 + basisDeg 1)
      (freeA1ActFun d 1 (t + basisDeg 2) (freeA1ActFun d 2 t f)) x = _
    rw [freeA1ActFun_comp d 2 1 (t + basisDeg 2) _ x]
    exact freeA1ActFun_comp d 4 2 t f x
  | 7, t, f => funext fun x => by
    change freeA1ActFun d 1 (t + basisDeg 2 + basisDeg 1 + basisDeg 2)
      (freeA1ActFun d 2 (t + basisDeg 2 + basisDeg 1)
        (freeA1ActFun d 1 (t + basisDeg 2) (freeA1ActFun d 2 t f))) x = _
    rw [freeA1ActFun_comp d 1 2 (t + basisDeg 2 + basisDeg 1) _ x]
    change freeA1ActFun d 3 (t + basisDeg 2 + basisDeg 1)
      (freeA1ActFun d 1 (t + basisDeg 2) (freeA1ActFun d 2 t f)) x = _
    rw [freeA1ActFun_comp d 3 1 (t + basisDeg 2) _ x]
    exact freeA1ActFun_comp d 5 2 t f x


end EverythingIsALie.Topology.SteenrodA1Algebra
