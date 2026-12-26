/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodA1Inclusion
import SymmetryPhysics.Topology.AdamsBordism.SteenrodA1Modules

/-!
# Graded Left `𝒜`-Modules and Restriction to `𝒜(1)`

Defines `ℕ`-graded left modules over the full mod-2 Steenrod algebra `𝒜` and connects them to
the graded `𝒜(1)`-module framework of `SteenrodA1Modules`:

1. `GradedAModule`: `ℕ`-graded `𝔽₂`-vector spaces with a graded left action `actA` sending
   `𝒜_p × M_q → M_{q + p}` satisfying unit (`q + 0 = q`) and associativity axioms, plus
   `castDeg` and `actSq`.
2. `restrictAToA1`: restriction functor from graded `𝒜`-modules to `GradedA1Module` along
   `𝒜(1) ↪ 𝒜`, with `restrictAToA1_actBasis` identifying the action of all 8 basis elements.
3. `AHom`, `homPullbackA`: degree-0 `𝒜`-linear homomorphisms and their `𝔽₂`-vector space structure.
4. `trivialAModule`, `suspendA`, and `restrictAToA1_suspendA_trivial`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.SteenrodA1Algebra

/-- A `ℕ`-graded left `𝒜`-module over `𝔽₂`. The action of `𝒜_p` on degree `q` lands in `q + p`,
matching the degree convention of `GradedA1Module`. -/
structure GradedAModule where
  carrier : ℕ → Type
  addCommGroup : ∀ t, AddCommGroup (carrier t)
  module : ∀ t, Module (ZMod 2) (carrier t)
  actA : ∀ p q, steenrodDeg p →ₗ[ZMod 2] (carrier q →ₗ[ZMod 2] carrier (q + p))
  actA_one : ∀ q (x : carrier q),
    actA 0 q ⟨1, one_mem_steenrodDeg⟩ x = x
  actA_mul : ∀ p₁ p₂ q (a : steenrodDeg p₁) (b : steenrodDeg p₂) (x : carrier q),
    actA (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩ x =
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) ▸ actA p₁ (q + p₂) a (actA p₂ q b x)

attribute [instance] GradedAModule.addCommGroup GradedAModule.module

namespace GradedAModule

/-- Linear isomorphism transporting a graded piece across equal degrees. -/
def castDeg (N : GradedAModule) {t₁ t₂ : ℕ} (h : t₁ = t₂) :
    N.carrier t₁ ≃ₗ[ZMod 2] N.carrier t₂ :=
  h ▸ LinearEquiv.refl (ZMod 2) (N.carrier t₁)

@[simp] lemma castDeg_refl (N : GradedAModule) (t : ℕ) (x : N.carrier t) :
    N.castDeg (rfl : t = t) x = x := rfl

lemma castDeg_trans (N : GradedAModule) {t₁ t₂ t₃ : ℕ} (h1 : t₁ = t₂) (h2 : t₂ = t₃)
    (x : N.carrier t₁) :
    N.castDeg h2 (N.castDeg h1 x) = N.castDeg (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma castDeg_eq_rec (N : GradedAModule) {t₁ t₂ : ℕ} (h : t₁ = t₂) (x : N.carrier t₁) :
    N.castDeg h x = h ▸ x := by
  subst h; rfl

/-- Action of `Sq^k` shifting degree `t ↦ t + k`. -/
def actSq (N : GradedAModule) (k t : ℕ) : N.carrier t →ₗ[ZMod 2] N.carrier (t + k) :=
  N.actA k t ⟨sqGen k, sqGen_mem_steenrodDeg k⟩

lemma actA_eq_of_val_eq (N : GradedAModule) {p q : ℕ} {a b : steenrodDeg p}
    (h : a.1 = b.1) (x : N.carrier q) : N.actA p q a x = N.actA p q b x := by
  have hab : a = b := Subtype.ext h
  rw [hab]

lemma actA_castDeg (N : GradedAModule) {p q₁ q₂ : ℕ} (h : q₁ = q₂) (a : steenrodDeg p)
    (x : N.carrier q₁) :
    N.actA p q₂ a (N.castDeg h x) = N.castDeg (congrArg (· + p) h) (N.actA p q₁ a x) := by
  subst h; rfl

lemma actA_mul_cast (N : GradedAModule) (p₁ p₂ q : ℕ) (a : steenrodDeg p₁) (b : steenrodDeg p₂)
    (x : N.carrier q) :
    N.actA (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩ x =
      N.castDeg (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) (N.actA p₁ (q + p₂) a (N.actA p₂ q b x)) := by
  rw [N.actA_mul, N.castDeg_eq_rec]

end GradedAModule

/-- Restriction of a graded left `𝒜`-module along `𝒜(1) ↪ 𝒜`. -/
def restrictAToA1 (N : GradedAModule) : GradedA1Module where
  carrier := N.carrier
  addCommGroup := N.addCommGroup
  module := N.module
  actSq1 t := N.actSq 1 t
  actSq2 t := N.actSq 2 t
  sq1_sq1 t x := by
    change N.actA 1 (t + 1) ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩
      (N.actA 1 t ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ x) = 0
    have hm := N.actA_mul_cast 1 1 t ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩
      ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ x
    have h0 : N.actA (1 + 1) t ⟨sqGen 1 * sqGen 1,
        mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 1) (sqGen_mem_steenrodDeg 1)⟩ x = 0 := by
      rw [show (⟨sqGen 1 * sqGen 1, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 1)
        (sqGen_mem_steenrodDeg 1)⟩ : steenrodDeg (1 + 1)) = 0 from Subtype.ext sqGen_one_mul_one,
        map_zero, LinearMap.zero_apply]
    apply (N.castDeg (show t + 1 + 1 = t + (1 + 1) by omega)).injective
    rw [← hm, h0, map_zero]
  sq2_sq2 t x := by
    change N.actA 2 (t + 2) ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩
        (N.actA 2 t ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ x) =
      N.actA 1 (t + 1 + 2) ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩
        (N.actA 2 (t + 1) ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩
          (N.actA 1 t ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ x))
    have hL := N.actA_mul_cast 2 2 t ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩
      ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ x
    have hR1 := N.actA_mul_cast 1 2 (t + 1) ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩
      ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ (N.actA 1 t ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ x)
    have hR2 := N.actA_mul_cast (1 + 2) 1 t
      ⟨sqGen 1 * sqGen 2, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 1) (sqGen_mem_steenrodDeg 2)⟩
      ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ x
    apply (N.castDeg (show t + 2 + 2 = t + (2 + 2) by omega)).injective
    rw [← hL, N.actA_eq_of_val_eq (b := ⟨sqGen 1 * sqGen 2 * sqGen 1,
      mul_mem_steenrodDeg (mul_mem_steenrodDeg (sqGen_mem_steenrodDeg 1) (sqGen_mem_steenrodDeg 2))
        (sqGen_mem_steenrodDeg 1)⟩) sqGen_two_mul_two_eq_sq1_sq2_sq1 x]
    change N.actA (1 + 2 + 1) t _ x = _
    rw [hR2, hR1, GradedAModule.castDeg_trans]

lemma restrictAToA1_actBasis (N : GradedAModule) (b : Fin 8) (q : ℕ) (x : N.carrier q) :
    (restrictAToA1 N).actBasis b q x =
      N.actA (basisDeg b) q ⟨a1BasisImg b, a1BasisImg_mem_deg b⟩ x := by
  have hstep : ∀ (p₁ p₂ : ℕ) (a : steenrodDeg p₁) (c : steenrodDeg p₂) (y : N.carrier q),
      N.actA p₁ (q + p₂) a (N.actA p₂ q c y) =
        N.castDeg (show q + (p₁ + p₂) = q + p₂ + p₁ by omega)
          (N.actA (p₁ + p₂) q ⟨a.1 * c.1, mul_mem_steenrodDeg a.2 c.2⟩ y) := by
    intro p₁ p₂ a c y
    rw [N.actA_mul_cast, N.castDeg_trans, N.castDeg_refl]
  match b with
  | 0 => exact (N.actA_one q x).symm
  | 1 => rfl
  | 2 => rfl
  | 3 =>
    change N.actA 1 (q + 2) ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩
      (N.actA 2 q ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ x) = _
    rw [hstep 1 2 ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ x]
    rfl
  | 4 =>
    change N.actA 2 (q + 1) ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩
      (N.actA 1 q ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ x) = _
    rw [hstep 2 1 ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ x]
    rfl
  | 5 =>
    have h4 : (restrictAToA1 N).actBasis 4 q x = N.actA 3 q ⟨a1BasisImg 4, a1BasisImg_mem_deg 4⟩ x :=
      restrictAToA1_actBasis N 4 q x
    change N.actA 1 (q + 3) ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ ((restrictAToA1 N).actBasis 4 q x) = _
    rw [h4, hstep 1 3 ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ ⟨a1BasisImg 4, a1BasisImg_mem_deg 4⟩ x]
    exact N.actA_eq_of_val_eq (by simp [a1BasisImg, mul_assoc]) x
  | 6 =>
    have h3 : (restrictAToA1 N).actBasis 3 q x = N.actA 3 q ⟨a1BasisImg 3, a1BasisImg_mem_deg 3⟩ x :=
      restrictAToA1_actBasis N 3 q x
    change N.actA 2 (q + 3) ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ ((restrictAToA1 N).actBasis 3 q x) = _
    rw [h3, hstep 2 3 ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ ⟨a1BasisImg 3, a1BasisImg_mem_deg 3⟩ x]
    exact N.actA_eq_of_val_eq (by simp [a1BasisImg, mul_assoc]) x
  | 7 =>
    have h6 : (restrictAToA1 N).actBasis 6 q x = N.actA 5 q ⟨a1BasisImg 6, a1BasisImg_mem_deg 6⟩ x :=
      restrictAToA1_actBasis N 6 q x
    change N.actA 1 (q + 5) ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ ((restrictAToA1 N).actBasis 6 q x) = _
    rw [h6, hstep 1 5 ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ ⟨a1BasisImg 6, a1BasisImg_mem_deg 6⟩ x]
    exact N.actA_eq_of_val_eq (by simp [a1BasisImg, mul_assoc]) x

/-- Degree-0 `𝒜`-linear homomorphism between graded left `𝒜`-modules. -/
@[ext]
structure AHom (M N : GradedAModule) where
  toFun : ∀ t, M.carrier t →ₗ[ZMod 2] N.carrier t
  map_actA : ∀ p q (a : steenrodDeg p) (x : M.carrier q),
    toFun (q + p) (M.actA p q a x) = N.actA p q a (toFun q x)

namespace AHom

def id (M : GradedAModule) : AHom M M := ⟨fun _ => LinearMap.id, fun _ _ _ _ => rfl⟩

def comp {M N K : GradedAModule} (g : AHom N K) (f : AHom M N) : AHom M K where
  toFun t := (g.toFun t).comp (f.toFun t)
  map_actA p q a x := by simp [f.map_actA, g.map_actA]

instance (M N : GradedAModule) : Zero (AHom M N) := ⟨⟨fun _ => 0, fun _ _ _ _ => by simp⟩⟩
instance (M N : GradedAModule) : Add (AHom M N) :=
  ⟨fun f g => ⟨fun t => f.toFun t + g.toFun t, fun _ _ _ _ => by simp [f.map_actA, g.map_actA]⟩⟩
instance (M N : GradedAModule) : Neg (AHom M N) :=
  ⟨fun f => ⟨fun t => -f.toFun t, fun _ _ _ _ => by simp [f.map_actA]⟩⟩
instance (M N : GradedAModule) : Sub (AHom M N) :=
  ⟨fun f g => ⟨fun t => f.toFun t - g.toFun t, fun _ _ _ _ => by simp [f.map_actA, g.map_actA]⟩⟩
instance (M N : GradedAModule) : SMul (ZMod 2) (AHom M N) :=
  ⟨fun r f => ⟨fun t => r • f.toFun t, fun _ _ _ _ => by simp [f.map_actA]⟩⟩

instance (M N : GradedAModule) : AddCommGroup (AHom M N) where
  add_assoc _ _ _ := by ext _ _; exact add_assoc _ _ _
  zero_add _ := by ext _ _; exact zero_add _
  add_zero _ := by ext _ _; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext _ _; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext _ _; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext _ _; exact add_comm _ _

instance (M N : GradedAModule) : Module (ZMod 2) (AHom M N) where
  one_smul _ := by ext _ _; exact one_smul _ _
  mul_smul _ _ _ := by ext _ _; exact mul_smul _ _ _
  smul_zero _ := by ext _ _; exact smul_zero _
  smul_add _ _ _ := by ext _ _; exact smul_add _ _ _
  add_smul _ _ _ := by ext _ _; exact add_smul _ _ _
  zero_smul _ := by ext _ _; exact zero_smul _ _

lemma map_castDeg {M N : GradedAModule} (f : AHom M N) {t₁ t₂ : ℕ} (h : t₁ = t₂) (x : M.carrier t₁) :
    f.toFun t₂ (M.castDeg h x) = N.castDeg h (f.toFun t₁ x) := by subst h; rfl

end AHom

/-- Pullback linear map `f^* : Hom_𝒜(N, K) →ₗ Hom_𝒜(M, K)`. -/
def homPullbackA {M N K : GradedAModule} (f : AHom M N) : AHom N K →ₗ[ZMod 2] AHom M K where
  toFun φ := φ.comp f
  map_add' _ _ := by ext _ _; rfl
  map_smul' _ _ := by ext _ _; rfl

/-- Trivial graded `𝒜`-module `𝔽₂` concentrated in degree `0`. -/
def trivialAModule : GradedAModule where
  carrier t := PLift (t = 0) → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a =>
        { toFun := fun x h =>
            if hp : p = 0 then steenrodCounit a.1 * x ⟨by have := h.down; omega⟩ else 0
          map_add' := fun x y => funext fun _ => by split_ifs <;> simp [mul_add]
          map_smul' := fun r x => funext fun _ => by split_ifs <;> simp [mul_left_comm] }
      map_add' := fun a b => by ext x h; split_ifs <;> simp [map_add, add_mul]
      map_smul' := fun r a => by ext x h; split_ifs <;> simp [map_smul, mul_assoc] }
  actA_one q x := by funext u; cases u; simp
  actA_mul p₁ p₂ q a b x := by
    have hrec : ∀ {m₁ m₂ : ℕ} (e : m₁ = m₂) (y : PLift (m₁ = 0) → ZMod 2) (u : PLift (m₂ = 0)),
        (e ▸ y : PLift (m₂ = 0) → ZMod 2) u = y ⟨e.symm ▸ u.down⟩ := by
      rintro _ _ rfl _ _; rfl
    funext u; conv_rhs => rw [hrec]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : p₁ = 0 <;> by_cases h2 : p₂ = 0
    · subst h1; subst h2; simp [map_mul, mul_assoc]
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1]

/-- Suspension `Σ^k N` of a graded `𝒜`-module. -/
def suspendA (k : ℕ) (N : GradedAModule) : GradedAModule where
  carrier t := PLift (k ≤ t) → N.carrier (t - k)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a =>
        { toFun := fun x _ =>
            if hq : k ≤ q then N.castDeg (by omega) (N.actA p (q - k) a (x ⟨hq⟩)) else 0
          map_add' := fun x y => funext fun _ => by split_ifs <;> simp [map_add]
          map_smul' := fun r x => funext fun _ => by split_ifs <;> simp [map_smul] }
      map_add' := fun a b => by ext x _; split_ifs <;> simp [map_add]
      map_smul' := fun r a => by ext x _; split_ifs <;> simp [map_smul] }
  actA_one q x := by
    funext u; cases u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_pos (show k ≤ q from ‹_›),
      N.actA_one, N.castDeg_refl]
  actA_mul p₁ p₂ q a b x := by
    have hrec : ∀ {m₁ m₂ : ℕ} (e : m₁ = m₂) (y : PLift (k ≤ m₁) → N.carrier (m₁ - k))
        (u : PLift (k ≤ m₂)),
        (e ▸ y : PLift (k ≤ m₂) → N.carrier (m₂ - k)) u =
          N.castDeg (congrArg (· - k) e) (y ⟨e.symm ▸ u.down⟩) := by
      rintro _ _ rfl _ _; rfl
    funext u; conv_rhs => rw [hrec]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hq : k ≤ q
    · have h2 : k ≤ q + p₂ := by omega
      rw [dif_pos hq, dif_pos h2, dif_pos hq, N.actA_castDeg, N.castDeg_trans, N.castDeg_trans,
        N.actA_mul_cast, N.castDeg_trans]
    · simp only [dif_neg hq]
      split_ifs <;> simp

lemma restrictAToA1_suspendA_trivial (k : ℕ) :
    restrictAToA1 (suspendA k trivialAModule) = suspend k trivialA1Module := by
  dsimp only [restrictAToA1, suspendA, suspend, trivialAModule, trivialA1Module]
  congr 1

/-- Sanity check: restricting the trivial `𝒜`-module gives trivial `Sq¹` action and preserves the unit. -/
theorem sanity_trivialAModule :
    (restrictAToA1 trivialAModule).actSq1 0 (fun _ => 1) = 0 ∧
    (trivialAModule.actA 0 0 ⟨1, one_mem_steenrodDeg⟩ (fun _ => 1)) ⟨rfl⟩ = 1 :=
  ⟨funext fun _ => rfl, by change steenrodCounit 1 * 1 = 1; simp⟩

end SymmetryPhysics.Topology.GeometricBordism
