/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Exterior Hopf Algebra `ℰ(1) = Λ(Q₀, Q₁)` and Graded `ℰ(1)`-Module Homological Algebra

Constructs the 4-dimensional graded exterior Hopf algebra `ℰ(1) = Λ(Q₀, Q₁)` (`deg Q₀ = 1`,
`deg Q₁ = 3`), graded `ℰ(1)`-modules (`GradedE1Module`), free `ℰ(1)`-modules (`freeE1Sum`)
with their universal property (`freeE1SumHomEquiv`), minimal differentials (`IsMinimalDiff`),
and exact infinite minimal free resolutions (`InfiniteMinimalE1Resolution`) with the exact
cohomology dimension theorem `dim_{𝔽₂} Ext^{s,t}_{ℰ(1)}(M, 𝔽₂) = (R.gens s).count t` for all
`(s, t) : ℕ × ℕ`.
-/

namespace EverythingIsALie.Topology.AdamsExtSpinC

open scoped BigOperators

lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h : (1 : ZMod 2) • v + (1 : ZMod 2) • v = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
  rw [one_smul] at h
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, h2, zero_smul]

/-! ### 1. Concrete 4-Dimensional Graded Exterior Hopf Algebra `ℰ(1) = Λ(Q₀, Q₁)` -/

/-- Homogeneous degrees of the 4 basis elements of `ℰ(1)`:
`0 ↦ 1 (deg 0)`, `1 ↦ Q₀ (deg 1)`, `2 ↦ Q₁ (deg 3)`, `3 ↦ Q₀ Q₁ (deg 4)`. -/
@[simp] def e1Deg : Fin 4 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4

/-- Basis monomial multiplication table for `ℰ(1) = Λ(Q₀, Q₁)`. -/
def e1Mul : Fin 4 → Fin 4 → Option (Fin 4)
  | 0, j => some j
  | i, 0 => some i
  | 1, 2 => some 3
  | 2, 1 => some 3
  | _, _ => none

lemma e1Mul_deg (i j k : Fin 4) (h : e1Mul i j = some k) : e1Deg i + e1Deg j = e1Deg k := by
  revert i j k h; decide

lemma e1Mul_comm (i j : Fin 4) : e1Mul i j = e1Mul j i := by revert i j; decide

/-- The 4-dimensional graded exterior Hopf algebra `ℰ(1) = Λ(Q₀, Q₁)` over `𝔽₂`. -/
@[ext]
structure ExteriorE1 where
  coeff : Fin 4 → ZMod 2
  deriving DecidableEq

namespace ExteriorE1

instance : Fintype ExteriorE1 :=
  Fintype.ofEquiv (Fin 4 → ZMod 2) ⟨fun f => ⟨f⟩, fun x => x.coeff, fun _ => rfl, fun _ => rfl⟩

instance : Zero ExteriorE1 := ⟨⟨fun _ => 0⟩⟩
instance : One ExteriorE1 := ⟨⟨fun k => if k = 0 then 1 else 0⟩⟩
instance : Add ExteriorE1 := ⟨fun x y => ⟨fun k => x.coeff k + y.coeff k⟩⟩
instance : Neg ExteriorE1 := ⟨fun x => ⟨fun k => -x.coeff k⟩⟩
instance : Sub ExteriorE1 := ⟨fun x y => ⟨fun k => x.coeff k - y.coeff k⟩⟩
instance : SMul (ZMod 2) ExteriorE1 := ⟨fun c x => ⟨fun k => c * x.coeff k⟩⟩
instance : Mul ExteriorE1 :=
  ⟨fun x y => ⟨fun k => match k with
    | 0 => x.coeff 0 * y.coeff 0
    | 1 => x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0
    | 2 => x.coeff 0 * y.coeff 2 + x.coeff 2 * y.coeff 0
    | 3 => x.coeff 0 * y.coeff 3 + x.coeff 1 * y.coeff 2 +
           x.coeff 2 * y.coeff 1 + x.coeff 3 * y.coeff 0⟩⟩

@[simp] lemma zero_coeff (k : Fin 4) : (0 : ExteriorE1).coeff k = 0 := rfl
@[simp] lemma one_coeff (k : Fin 4) : (1 : ExteriorE1).coeff k = if k = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff (x y : ExteriorE1) (k : Fin 4) : (x + y).coeff k = x.coeff k + y.coeff k := rfl
@[simp] lemma neg_coeff (x : ExteriorE1) (k : Fin 4) : (-x).coeff k = -x.coeff k := rfl
@[simp] lemma sub_coeff (x y : ExteriorE1) (k : Fin 4) : (x - y).coeff k = x.coeff k - y.coeff k := rfl
@[simp] lemma smul_coeff (c : ZMod 2) (x : ExteriorE1) (k : Fin 4) : (c • x).coeff k = c * x.coeff k := rfl

lemma mul_coeff_0 (x y : ExteriorE1) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := rfl
lemma mul_coeff_1 (x y : ExteriorE1) : (x * y).coeff 1 = x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 := rfl
lemma mul_coeff_2 (x y : ExteriorE1) : (x * y).coeff 2 = x.coeff 0 * y.coeff 2 + x.coeff 2 * y.coeff 0 := rfl
lemma mul_coeff_3 (x y : ExteriorE1) :
    (x * y).coeff 3 = x.coeff 0 * y.coeff 3 + x.coeff 1 * y.coeff 2 + x.coeff 2 * y.coeff 1 + x.coeff 3 * y.coeff 0 := rfl

instance : AddCommGroup ExteriorE1 where
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext k; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext k; exact add_comm _ _

instance : Module (ZMod 2) ExteriorE1 where
  one_smul _ := by ext k; exact one_mul _
  mul_smul _ _ _ := by ext k; exact mul_assoc _ _ _
  smul_zero _ := by ext k; exact mul_zero _
  smul_add _ _ _ := by ext k; exact mul_add _ _ _
  add_smul _ _ _ := by ext k; exact add_mul _ _ _
  zero_smul _ := by ext k; exact zero_mul _

instance : CommRing ExteriorE1 where
  left_distrib _ _ _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;> ring
  right_distrib _ _ _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;> ring
  zero_mul _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3]
  mul_zero _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3]
  one_mul _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3]
  mul_one _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3]
  mul_assoc _ _ _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;> ring
  mul_comm _ _ := by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;> ring

instance : Algebra (ZMod 2) ExteriorE1 :=
  Algebra.ofModule
    (fun _ _ _ => by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;> ring)
    (fun _ _ _ => by ext k; fin_cases k <;> simp [mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;> ring)

/-- Linear equivalence `ExteriorE1 ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)`. -/
def coeffEquiv : ExteriorE1 ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  ⟨⟨⟨ExteriorE1.coeff, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f => ⟨f⟩, fun _ => rfl, fun _ => rfl⟩

theorem finrank_eq_four : Module.finrank (ZMod 2) ExteriorE1 = 4 := by
  rw [coeffEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Basis element `e_i` of `ℰ(1)` and Milnor primitives `Q₀` (deg `1`), `Q₁` (deg `3`). -/
def basisElem (i : Fin 4) : ExteriorE1 := ⟨fun k => if k = i then 1 else 0⟩
def q0 : ExteriorE1 := basisElem 1
def q1 : ExteriorE1 := basisElem 2

@[simp] lemma basisElem_coeff (i k : Fin 4) : (basisElem i).coeff k = if k = i then 1 else 0 := rfl

theorem q0_sq : q0 * q0 = 0 := by ext k; fin_cases k <;> decide
theorem q1_sq : q1 * q1 = 0 := by ext k; fin_cases k <;> decide
theorem q0_q1_eq : q0 * q1 = basisElem 3 := by ext k; fin_cases k <;> decide
theorem q0_q1_comm : q0 * q1 = q1 * q0 := mul_comm q0 q1
theorem q0_q1_ne_zero : q0 * q1 ≠ 0 := fun h => by
  have hc := congrArg (fun x : ExteriorE1 => x.coeff 3) h; revert hc; decide

/-- Augmentation / counit `ε : ℰ(1) →+* 𝔽₂`. -/
def counit : ExteriorE1 →+* ZMod 2 :=
  ⟨⟨⟨fun x => x.coeff 0, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

/-- Elementary tensor `a ⊗ b` and tensor-product multiplication on `ℰ(1) ⊗ ℰ(1)`. -/
def tensorElem (a b : ExteriorE1) : Fin 4 × Fin 4 → ZMod 2 := fun p => a.coeff p.1 * b.coeff p.2

def mulTensor (x y : Fin 4 × Fin 4 → ZMod 2) : Fin 4 × Fin 4 → ZMod 2 :=
  fun p => ∑ i : Fin 4, ∑ i' : Fin 4, if e1Mul i i' = some p.1 then
    ∑ j : Fin 4, ∑ j' : Fin 4, if e1Mul j j' = some p.2 then x (i, j) * y (i', j') else 0 else 0

def coprodSupport : Fin 4 → Fin 4 → Fin 4 → Bool
  | 0, 0, 0 => true
  | 1, 1, 0 | 1, 0, 1 => true
  | 2, 2, 0 | 2, 0, 2 => true
  | 3, 3, 0 | 3, 1, 2 | 3, 2, 1 | 3, 0, 3 => true
  | _, _, _ => false

/-- Hopf coproduct `Δ : ℰ(1) →ₗ[ZMod 2] (ℰ(1) ⊗ ℰ(1))` making `Q₀` and `Q₁` primitive. -/
def coprod : ExteriorE1 →ₗ[ZMod 2] (Fin 4 × Fin 4 → ZMod 2) where
  toFun a p := ∑ k : Fin 4, if coprodSupport k p.1 p.2 then a.coeff k else 0
  map_add' _ _ := funext fun _ => by simp [ite_add_zero, Finset.sum_add_distrib]
  map_smul' c a := funext fun _ => by
    simp only [Pi.smul_apply, smul_coeff, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem coprod_q0 : coprod q0 = tensorElem q0 1 + tensorElem 1 q0 := by
  funext ⟨i, j⟩; revert i j; decide

theorem coprod_q1 : coprod q1 = tensorElem q1 1 + tensorElem 1 q1 := by
  funext ⟨i, j⟩; revert i j; decide

theorem coprod_mul (x y : ExteriorE1) : coprod (x * y) = mulTensor (coprod x) (coprod y) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  funext ⟨p1, p2⟩
  simp only [coprod, mulTensor, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four]
  fin_cases p1 <;> fin_cases p2 <;>
    simp [coprodSupport, e1Mul, mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;>
    ring_nf <;> simp [h2, h4]

/-- In characteristic `2` with primitive commuting generators, the Hopf antipode is `id`. -/
theorem antipode_law (x : ExteriorE1) :
    (∑ i : Fin 4, ∑ j : Fin 4, coprod x (i, j) • (basisElem i * basisElem j)) =
    algebraMap (ZMod 2) ExteriorE1 (counit x) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  have hsum : ∀ (f : Fin 4 → ExteriorE1) (k : Fin 4),
      (∑ i : Fin 4, f i).coeff k = ∑ i : Fin 4, (f i).coeff k := fun f k => by
    simp [Fin.sum_univ_four]
  ext k; rw [hsum]
  simp_rw [hsum, smul_coeff, coprod, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four]
  simp only [counit, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Algebra.algebraMap_eq_smul_one, smul_coeff, one_coeff]
  fin_cases k <;>
    simp [coprodSupport, basisElem, mul_coeff_0, mul_coeff_1, mul_coeff_2, mul_coeff_3] <;>
    ring_nf <;> simp [h2, h4]

end ExteriorE1

/-! ### 2. Graded `ℰ(1)`-Modules, Free Modules, and Infinite Minimal Resolutions -/

/-- A `ℕ`-graded left `ℰ(1)`-module over `𝔽₂`. -/
structure GradedE1Module where
  carrier : ℕ → Type
  addCommGroup : ∀ t, AddCommGroup (carrier t)
  module : ∀ t, Module (ZMod 2) (carrier t)
  actQ0 : ∀ t, carrier t →ₗ[ZMod 2] carrier (t + 1)
  actQ1 : ∀ t, carrier t →ₗ[ZMod 2] carrier (t + 3)
  q0_q0 : ∀ t (x : carrier t), actQ0 (t + 1) (actQ0 t x) = 0
  q1_q1 : ∀ t (x : carrier t), actQ1 (t + 3) (actQ1 t x) = 0
  q0_q1_comm : ∀ t (x : carrier t), actQ0 (t + 3) (actQ1 t x) = actQ1 (t + 1) (actQ0 t x)

attribute [instance] GradedE1Module.addCommGroup GradedE1Module.module

namespace GradedE1Module

def castDeg (M : GradedE1Module) {t₁ t₂ : ℕ} (h : t₁ = t₂) :
    M.carrier t₁ ≃ₗ[ZMod 2] M.carrier t₂ :=
  h ▸ LinearEquiv.refl (ZMod 2) (M.carrier t₁)

@[simp] lemma castDeg_refl (M : GradedE1Module) (t : ℕ) (x : M.carrier t) :
    M.castDeg (rfl : t = t) x = x := rfl

def actBasis (M : GradedE1Module) :
    ∀ (b : Fin 4) (t : ℕ), M.carrier t →ₗ[ZMod 2] M.carrier (t + e1Deg b)
  | 0, _ => LinearMap.id
  | 1, t => M.actQ0 t
  | 2, t => M.actQ1 t
  | 3, t => (M.actQ0 (t + 3)).comp (M.actQ1 t)

end GradedE1Module

/-- Degree-0 `ℰ(1)`-linear homomorphism between graded `ℰ(1)`-modules. -/
@[ext]
structure E1Hom (M N : GradedE1Module) where
  toFun : ∀ t, M.carrier t →ₗ[ZMod 2] N.carrier t
  map_q0 : ∀ t x, toFun (t + 1) (M.actQ0 t x) = N.actQ0 t (toFun t x)
  map_q1 : ∀ t x, toFun (t + 3) (M.actQ1 t x) = N.actQ1 t (toFun t x)

namespace E1Hom

def comp {M N K : GradedE1Module} (g : E1Hom N K) (f : E1Hom M N) : E1Hom M K where
  toFun t := (g.toFun t).comp (f.toFun t)
  map_q0 t x := by simp [f.map_q0, g.map_q0]
  map_q1 t x := by simp [f.map_q1, g.map_q1]

instance (M N : GradedE1Module) : Zero (E1Hom M N) :=
  ⟨⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩⟩
instance (M N : GradedE1Module) : Add (E1Hom M N) :=
  ⟨fun f g => ⟨fun t => f.toFun t + g.toFun t,
    fun t x => by simp [f.map_q0, g.map_q0], fun t x => by simp [f.map_q1, g.map_q1]⟩⟩
instance (M N : GradedE1Module) : Neg (E1Hom M N) :=
  ⟨fun f => ⟨fun t => -f.toFun t, fun t x => by simp [f.map_q0], fun t x => by simp [f.map_q1]⟩⟩
instance (M N : GradedE1Module) : Sub (E1Hom M N) :=
  ⟨fun f g => ⟨fun t => f.toFun t - g.toFun t,
    fun t x => by simp [f.map_q0, g.map_q0], fun t x => by simp [f.map_q1, g.map_q1]⟩⟩
instance (M N : GradedE1Module) : SMul (ZMod 2) (E1Hom M N) :=
  ⟨fun c f => ⟨fun t => c • f.toFun t, fun t x => by simp [f.map_q0], fun t x => by simp [f.map_q1]⟩⟩

instance (M N : GradedE1Module) : AddCommGroup (E1Hom M N) where
  add_assoc _ _ _ := by ext t x; exact add_assoc _ _ _
  zero_add _ := by ext t x; exact zero_add _
  add_zero _ := by ext t x; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext t x; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext t x; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext t x; exact add_comm _ _

instance (M N : GradedE1Module) : Module (ZMod 2) (E1Hom M N) where
  one_smul _ := by ext t x; exact one_smul _ _
  mul_smul _ _ _ := by ext t x; exact mul_smul _ _ _
  smul_zero _ := by ext t x; exact smul_zero _
  smul_add _ _ _ := by ext t x; exact smul_add _ _ _
  add_smul _ _ _ := by ext t x; exact add_smul _ _ _
  zero_smul _ := by ext t x; exact zero_smul _ _

lemma map_basis {M N : GradedE1Module} (f : E1Hom M N) :
    ∀ (b : Fin 4) (t : ℕ) (x : M.carrier t),
      f.toFun (t + e1Deg b) (M.actBasis b t x) = N.actBasis b t (f.toFun t x)
  | 0, _, _ => rfl
  | 1, t, x => f.map_q0 t x
  | 2, t, x => f.map_q1 t x
  | 3, t, x => by
    change f.toFun (t + 4) (M.actQ0 (t + 3) (M.actQ1 t x)) = N.actQ0 (t + 3) (N.actQ1 t (f.toFun t x))
    rw [f.map_q0, f.map_q1]

lemma map_castDeg {M N : GradedE1Module} (f : E1Hom M N) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (x : M.carrier t₁) : f.toFun t₂ (M.castDeg h x) = N.castDeg h (f.toFun t₁ x) := by
  subst h; rfl

end E1Hom

/-- Suspended trivial `ℰ(1)`-module `Σ^k 𝔽₂` concentrated in degree `k`, and `𝔽₂ = Σ^0 𝔽₂`. -/
def suspendTrivial (k : ℕ) : GradedE1Module where
  carrier t := PLift (t = k) → ZMod 2
  addCommGroup _ := inferInstance; module _ := inferInstance
  actQ0 _ := 0; actQ1 _ := 0
  q0_q0 _ _ := rfl; q1_q1 _ _ := rfl; q0_q1_comm _ _ := rfl

abbrev trivialE1Module : GradedE1Module := suspendTrivial 0

lemma suspendTrivial_actBasis_eq_zero (k : ℕ) :
    ∀ (b : Fin 4), b ≠ 0 → ∀ (t : ℕ) (x : (suspendTrivial k).carrier t),
      (suspendTrivial k).actBasis b t x = 0
  | 0, hb, _, _ => absurd rfl hb
  | 1, _, _, _ | 2, _, _, _ | 3, _, _, _ => rfl

/-- Homogeneous degree-`t` vector space of the free `ℰ(1)`-module on one generator in degree `d`. -/
abbrev FreeE1Carrier (d t : ℕ) := { b : Fin 4 // d + e1Deg b = t } → ZMod 2

/-- Left multiplication by `Q₀` and `Q₁` on `FreeE1Carrier d`. -/
def freeE1ActQ0Fun (d t : ℕ) (f : FreeE1Carrier d t) : FreeE1Carrier d (t + 1) :=
  fun ⟨b', hb'⟩ => match b' with
    | 1 => f ⟨0, by simp [e1Deg] at hb' ⊢; omega⟩
    | 3 => f ⟨2, by simp [e1Deg] at hb' ⊢; omega⟩
    | _ => 0

def freeE1ActQ1Fun (d t : ℕ) (f : FreeE1Carrier d t) : FreeE1Carrier d (t + 3) :=
  fun ⟨b', hb'⟩ => match b' with
    | 2 => f ⟨0, by simp [e1Deg] at hb' ⊢; omega⟩
    | 3 => f ⟨1, by simp [e1Deg] at hb' ⊢; omega⟩
    | _ => 0

/-- Finite direct sum of free `ℰ(1)`-modules generated in degrees `degs`. -/
def freeE1Sum (degs : List ℕ) : GradedE1Module where
  carrier t := ∀ i : Fin degs.length, FreeE1Carrier (degs.get i) t
  addCommGroup _ := inferInstance; module _ := inferInstance
  actQ0 t :=
    { toFun := fun v i => freeE1ActQ0Fun (degs.get i) t (v i)
      map_add' := fun _ _ => funext fun _ => funext fun ⟨b, _⟩ => by fin_cases b <;> rfl
      map_smul' := fun c _ => funext fun _ => funext fun ⟨b, _⟩ => by
        match b with | 0 | 2 => exact (mul_zero c).symm | 1 | 3 => rfl }
  actQ1 t :=
    { toFun := fun v i => freeE1ActQ1Fun (degs.get i) t (v i)
      map_add' := fun _ _ => funext fun _ => funext fun ⟨b, _⟩ => by fin_cases b <;> rfl
      map_smul' := fun c _ => funext fun _ => funext fun ⟨b, _⟩ => by
        match b with | 0 | 1 => exact (mul_zero c).symm | 2 | 3 => rfl }
  q0_q0 _ _ := funext fun _ => funext fun ⟨b, _⟩ => by fin_cases b <;> rfl
  q1_q1 _ _ := funext fun _ => funext fun ⟨b, _⟩ => by fin_cases b <;> rfl
  q0_q1_comm _ _ := funext fun _ => funext fun ⟨b, _⟩ => by fin_cases b <;> rfl

/-- The `i`-th free generator of `freeE1Sum degs` in degree `degs.get i`. -/
def freeE1SumGen (degs : List ℕ) (i : Fin degs.length) :
    (freeE1Sum degs).carrier (degs.get i) :=
  fun j b => if j = i ∧ b.1 = 0 then 1 else 0

lemma freeE1Sum_actBasis_gen (degs : List ℕ) (i j : Fin degs.length) (b : Fin 4)
    (b' : { c : Fin 4 // degs.get j + e1Deg c = degs.get i + e1Deg b }) :
    ((freeE1Sum degs).actBasis b (degs.get i) (freeE1SumGen degs i)) j b' =
      if j = i ∧ b'.1 = b then 1 else 0 := by
  rcases b' with ⟨c, hc⟩
  match b, c with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 => change freeE1SumGen degs i j ⟨_, hc⟩ = _; simp [freeE1SumGen]
  | 1, 0 | 1, 2 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => change (0 : ZMod 2) = _; simp
  | 1, 3 => change freeE1SumGen degs i j ⟨2, _⟩ = _; simp [freeE1SumGen]
  | 2, 3 => change freeE1SumGen degs i j ⟨1, _⟩ = _; simp [freeE1SumGen]
  | 1, 1 | 2, 2 | 3, 3 => change freeE1SumGen degs i j ⟨0, _⟩ = _; simp [freeE1SumGen]

lemma freeE1Sum_decomp (degs : List ℕ) (t : ℕ) (v : (freeE1Sum degs).carrier t) :
    v = ∑ i : Fin degs.length, ∑ b : { b : Fin 4 // degs.get i + e1Deg b = t },
      v i b • (freeE1Sum degs).castDeg b.2
        ((freeE1Sum degs).actBasis b.1 (degs.get i) (freeE1SumGen degs i)) := by
  let e (i : Fin degs.length) (b : { b : Fin 4 // degs.get i + e1Deg b = t }) :
      ∀ k : Fin degs.length, FreeE1Carrier (degs.get k) t :=
    (freeE1Sum degs).castDeg b.2 ((freeE1Sum degs).actBasis b.1 (degs.get i) (freeE1SumGen degs i))
  suffices h : ∀ (w : ∀ i : Fin degs.length, FreeE1Carrier (degs.get i) t)
      (j : Fin degs.length) (b' : { b : Fin 4 // degs.get j + e1Deg b = t }),
      w j b' = (∑ i : Fin degs.length, ∑ b : { b : Fin 4 // degs.get i + e1Deg b = t },
        w i b • e i b) j b' from
    funext fun j => funext fun b' => h v j b'
  intro w j b'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single b']
    · rcases b' with ⟨b', hb'⟩; subst hb'
      change w j ⟨b', rfl⟩ = w j ⟨b', rfl⟩ *
        ((freeE1Sum degs).castDeg rfl ((freeE1Sum degs).actBasis b' (degs.get j) (freeE1SumGen degs j))) j ⟨b', rfl⟩
      rw [GradedE1Module.castDeg_refl, freeE1Sum_actBasis_gen]; simp
    · intro ⟨b, hbdeg⟩ _ hb; subst hbdeg
      change w j ⟨b, rfl⟩ *
        ((freeE1Sum degs).castDeg rfl ((freeE1Sum degs).actBasis b (degs.get j) (freeE1SumGen degs j))) j b' = 0
      rw [GradedE1Module.castDeg_refl, freeE1Sum_actBasis_gen]
      simp [show b'.1 ≠ b from fun h => hb (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ b') h
  · intro i _ hi
    refine Finset.sum_eq_zero fun ⟨b, hbdeg⟩ _ => ?_; subst hbdeg
    change w i ⟨b, rfl⟩ *
      ((freeE1Sum degs).castDeg rfl ((freeE1Sum degs).actBasis b (degs.get i) (freeE1SumGen degs i))) j b' = 0
    rw [GradedE1Module.castDeg_refl, freeE1Sum_actBasis_gen]; simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma sum_freeE1_single {V : Type*} [AddCommMonoid V] (d t : ℕ) (b₀ : Fin 4)
    (hb₀ : d + e1Deg b₀ = t) (F : { b : Fin 4 // d + e1Deg b = t } → V) :
    (∑ b : { b : Fin 4 // d + e1Deg b = t }, F b) = F ⟨b₀, hb₀⟩ :=
  Finset.sum_eq_single ⟨b₀, hb₀⟩
    (fun b _ hne => absurd (Subtype.ext (by
      rcases b with ⟨b, hb⟩
      fin_cases b₀ <;> fin_cases b <;> simp [e1Deg] at hb hb₀ ⊢ <;> omega)) hne)
    (fun h => absurd (Finset.mem_univ _) h)

private lemma sum_freeE1_empty {V : Type*} [AddCommMonoid V] (d t : ℕ)
    (h : ∀ b : Fin 4, d + e1Deg b ≠ t) (F : { b : Fin 4 // d + e1Deg b = t } → V) :
    (∑ b : { b : Fin 4 // d + e1Deg b = t }, F b) = 0 :=
  Finset.sum_eq_zero fun ⟨b, hb⟩ _ => absurd hb (h b)

private lemma freeE1Sum_inv_comm_q0 (degs : List ℕ) (M : GradedE1Module)
    (imgs : ∀ i : Fin degs.length, M.carrier (degs.get i)) (t : ℕ)
    (v : ∀ i : Fin degs.length, FreeE1Carrier (degs.get i) t) :
    (∑ i : Fin degs.length, ∑ b' : { b : Fin 4 // degs.get i + e1Deg b = t + 1 },
      freeE1ActQ0Fun (degs.get i) t (v i) b' • M.castDeg b'.2 (M.actBasis b'.1 (degs.get i) (imgs i))) =
    M.actQ0 t (∑ i : Fin degs.length, ∑ b : { b : Fin 4 // degs.get i + e1Deg b = t },
      v i b • M.castDeg b.2 (M.actBasis b.1 (degs.get i) (imgs i))) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  set d := degs.get i
  by_cases h0 : d = t
  · subst h0; rw [sum_freeE1_single d (d + 1) 1 rfl, sum_freeE1_single d d 0 rfl, map_smul]; rfl
  · by_cases h1 : d + 1 = t
    · subst h1
      rw [sum_freeE1_empty d (d + 1 + 1) (fun b => by fin_cases b <;> (dsimp [e1Deg]; omega)),
        sum_freeE1_single d (d + 1) 1 rfl, map_smul]
      change 0 = v i ⟨1, rfl⟩ • M.actQ0 (d + 1) (M.actQ0 d (imgs i)); rw [M.q0_q0, smul_zero]
    · by_cases h2 : d + 3 = t
      · subst h2; rw [sum_freeE1_single d (d + 3 + 1) 3 rfl, sum_freeE1_single d (d + 3) 2 rfl, map_smul]; rfl
      · by_cases h3 : d + 4 = t
        · subst h3
          rw [sum_freeE1_empty d (d + 4 + 1) (fun b => by fin_cases b <;> (dsimp [e1Deg]; omega)),
            sum_freeE1_single d (d + 4) 3 rfl, map_smul]
          change 0 = v i ⟨3, rfl⟩ • M.actQ0 (d + 4) (M.actQ0 (d + 3) (M.actQ1 d (imgs i))); rw [M.q0_q0, smul_zero]
        · rw [sum_freeE1_empty d t (fun b => by fin_cases b <;> simp [e1Deg] <;> omega), map_zero]
          refine Finset.sum_eq_zero fun ⟨b', hb'⟩ _ => ?_
          match b', hb' with
          | 0, _ | 2, _ => simp [freeE1ActQ0Fun]
          | 1, hb' => change d + 1 = t + 1 at hb'; omega
          | 3, hb' => change d + 4 = t + 1 at hb'; omega

private lemma freeE1Sum_inv_comm_q1 (degs : List ℕ) (M : GradedE1Module)
    (imgs : ∀ i : Fin degs.length, M.carrier (degs.get i)) (t : ℕ)
    (v : ∀ i : Fin degs.length, FreeE1Carrier (degs.get i) t) :
    (∑ i : Fin degs.length, ∑ b' : { b : Fin 4 // degs.get i + e1Deg b = t + 3 },
      freeE1ActQ1Fun (degs.get i) t (v i) b' • M.castDeg b'.2 (M.actBasis b'.1 (degs.get i) (imgs i))) =
    M.actQ1 t (∑ i : Fin degs.length, ∑ b : { b : Fin 4 // degs.get i + e1Deg b = t },
      v i b • M.castDeg b.2 (M.actBasis b.1 (degs.get i) (imgs i))) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  set d := degs.get i
  by_cases h0 : d = t
  · subst h0; rw [sum_freeE1_single d (d + 3) 2 rfl, sum_freeE1_single d d 0 rfl, map_smul]; rfl
  · by_cases h1 : d + 1 = t
    · subst h1; rw [sum_freeE1_single d (d + 1 + 3) 3 rfl, sum_freeE1_single d (d + 1) 1 rfl, map_smul]
      change v i ⟨1, rfl⟩ • M.actQ0 (d + 3) (M.actQ1 d (imgs i)) = v i ⟨1, rfl⟩ • M.actQ1 (d + 1) (M.actQ0 d (imgs i))
      rw [M.q0_q1_comm]
    · by_cases h2 : d + 3 = t
      · subst h2
        rw [sum_freeE1_empty d (d + 3 + 3) (fun b => by fin_cases b <;> (dsimp [e1Deg]; omega)),
          sum_freeE1_single d (d + 3) 2 rfl, map_smul]
        change 0 = v i ⟨2, rfl⟩ • M.actQ1 (d + 3) (M.actQ1 d (imgs i)); rw [M.q1_q1, smul_zero]
      · by_cases h3 : d + 4 = t
        · subst h3
          rw [sum_freeE1_empty d (d + 4 + 3) (fun b => by fin_cases b <;> (dsimp [e1Deg]; omega)),
            sum_freeE1_single d (d + 4) 3 rfl, map_smul]
          change 0 = v i ⟨3, rfl⟩ • M.actQ1 (d + 4) (M.actQ0 (d + 3) (M.actQ1 d (imgs i)))
          rw [M.q0_q1_comm, M.q1_q1, smul_zero]
        · rw [sum_freeE1_empty d t (fun b => by fin_cases b <;> simp [e1Deg] <;> omega), map_zero]
          refine Finset.sum_eq_zero fun ⟨b', hb'⟩ _ => ?_
          match b', hb' with
          | 0, _ | 1, _ => simp [freeE1ActQ1Fun]
          | 2, hb' => change d + 3 = t + 3 at hb'; omega
          | 3, hb' => change d + 4 = t + 3 at hb'; omega

/-- Universal property of `freeE1Sum degs`: `E1Hom (freeE1Sum degs) M` is linearly equivalent
to choosing an image in `M.carrier (degs.get i)` for each generator `i`. -/
def freeE1SumHomEquiv (degs : List ℕ) (M : GradedE1Module) :
    E1Hom (freeE1Sum degs) M ≃ₗ[ZMod 2] (∀ i : Fin degs.length, M.carrier (degs.get i)) where
  toFun f i := f.toFun (degs.get i) (freeE1SumGen degs i)
  invFun imgs :=
    { toFun := fun t =>
        { toFun := fun v =>
            ∑ i : Fin degs.length, ∑ b : { b : Fin 4 // degs.get i + e1Deg b = t },
              v i b • M.castDeg b.2 (M.actBasis b.1 (degs.get i) (imgs i))
          map_add' := fun u v => by
            change (∑ i, ∑ b, (u i b + v i b) • _) = _
            simp only [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            change (∑ i, ∑ b, (c * u i b) • _) = c • _
            simp only [mul_smul, Finset.smul_sum] }
      map_q0 := fun t v => freeE1Sum_inv_comm_q0 degs M imgs t v
      map_q1 := fun t v => freeE1Sum_inv_comm_q1 degs M imgs t v }
  left_inv f := by
    ext t v
    change (∑ i, ∑ b, v i b • _) = f.toFun t v
    conv_rhs => rw [freeE1Sum_decomp degs t v]
    simp only [map_sum, map_smul, E1Hom.map_castDeg, E1Hom.map_basis]
  right_inv imgs := by
    funext i
    change (∑ j, ∑ b, freeE1SumGen degs i j b • _) = imgs i
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single ⟨0, by simp [e1Deg]⟩]
      · rw [show freeE1SumGen degs i i ⟨0, by simp [e1Deg]⟩ = 1 by simp [freeE1SumGen]]
        change (1 : ZMod 2) • imgs i = imgs i; exact one_smul _ _
      · intro b _ hb; simp [freeE1SumGen, show b.1 ≠ 0 from fun h => hb (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [freeE1SumGen, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Augmentation ideal `I(ℰ(1)) · F(L)` (`coeff 0 = 0`) and minimal differential predicate. -/
def inAugIdeal (L : List ℕ) (t : ℕ) (v : (freeE1Sum L).carrier t) : Prop :=
  ∀ (i : Fin L.length) (h : L.get i + e1Deg 0 = t), v i ⟨0, h⟩ = 0

def IsMinimalDiff {L₁ L₂ : List ℕ} (d : E1Hom (freeE1Sum L₁) (freeE1Sum L₂)) : Prop :=
  ∀ j : Fin L₁.length, inAugIdeal L₂ (L₁.get j) (d.toFun (L₁.get j) (freeE1SumGen L₁ j))

def homPullback {M N K : GradedE1Module} (f : E1Hom M N) : E1Hom N K →ₗ[ZMod 2] E1Hom M K where
  toFun φ := φ.comp f
  map_add' _ _ := by ext t x; rfl
  map_smul' _ _ := by ext t x; rfl

/-- Minimal Resolution Pullback Lemma: if `d` is minimal, `d^* = 0` on `Hom_{ℰ(1)}(-, Σ^t 𝔽₂)`. -/
theorem homPullback_eq_zero_of_isMinimalDiff {L₁ L₂ : List ℕ}
    (d : E1Hom (freeE1Sum L₁) (freeE1Sum L₂)) (hd : IsMinimalDiff d) (t : ℕ) :
    homPullback (K := suspendTrivial t) d = 0 := by
  apply LinearMap.ext; intro φ
  apply (freeE1SumHomEquiv L₁ (suspendTrivial t)).injective
  funext j
  change φ.toFun (L₁.get j) (d.toFun (L₁.get j) (freeE1SumGen L₁ j)) = 0
  set y := d.toFun (L₁.get j) (freeE1SumGen L₁ j)
  have hy : inAugIdeal L₂ (L₁.get j) y := hd j
  conv_lhs => rw [freeE1Sum_decomp L₂ (L₁.get j) y]
  simp only [map_sum, map_smul, E1Hom.map_castDeg, E1Hom.map_basis]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hb0 : b.1 = 0
  · rcases b with ⟨b, hb⟩; subst hb0; rw [hy i hb, zero_smul]
  · rw [suspendTrivial_actBasis_eq_zero t b.1 hb0, map_zero, smul_zero]

lemma card_fin_get_eq (L : List ℕ) (t : ℕ) :
    (Finset.univ.filter (fun i : Fin L.length => L.get i = t)).card = L.count t := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, ← ih]
    have hsum : ∀ M : List ℕ,
        (Finset.univ.filter (fun i : Fin M.length => M.get i = t)).card =
        ∑ i : Fin M.length, if M.get i = t then 1 else 0 := fun M => by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hsum (a :: l), hsum l]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]; simp only [List.get_cons_zero, beq_iff_eq]
    rw [add_comm]; congr 1

private def suspendTrivialEquiv {t d : ℕ} (h : d = t) :
    ((suspendTrivial t).carrier d) ≃ₗ[ZMod 2] ZMod 2 :=
  ⟨⟨⟨fun f => f ⟨h⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun c _ => c, fun _ => rfl, fun _ => rfl⟩

private lemma instFinite_suspendTrivial (t d : ℕ) :
    Module.Finite (ZMod 2) ((suspendTrivial t).carrier d) := by
  by_cases heq : d = t
  · exact Module.Finite.equiv (suspendTrivialEquiv heq).symm
  · have : Subsingleton ((suspendTrivial t).carrier d) := ⟨fun _ _ => funext fun ⟨h⟩ => False.elim (heq h)⟩
    infer_instance

private lemma finrank_suspendTrivial (t d : ℕ) :
    Module.finrank (ZMod 2) ((suspendTrivial t).carrier d) = if d = t then 1 else 0 := by
  by_cases heq : d = t
  · rw [if_pos heq, (suspendTrivialEquiv heq).finrank_eq, Module.finrank_self]
  · rw [if_neg heq]
    have : Subsingleton ((suspendTrivial t).carrier d) := ⟨fun _ _ => funext fun ⟨h⟩ => False.elim (heq h)⟩
    exact Module.finrank_zero_of_subsingleton

lemma instFinite_hom_freeE1Sum_suspendTrivial (L : List ℕ) (t : ℕ) :
    Module.Finite (ZMod 2) (E1Hom (freeE1Sum L) (suspendTrivial t)) := by
  have : ∀ i : Fin L.length, Module.Finite (ZMod 2) ((suspendTrivial t).carrier (L.get i)) :=
    fun i => instFinite_suspendTrivial t (L.get i)
  exact Module.Finite.equiv (freeE1SumHomEquiv L (suspendTrivial t)).symm

theorem finrank_hom_freeE1Sum_suspendTrivial (L : List ℕ) (t : ℕ) :
    Module.finrank (ZMod 2) (E1Hom (freeE1Sum L) (suspendTrivial t)) = L.count t := by
  rw [(freeE1SumHomEquiv L (suspendTrivial t)).finrank_eq]
  have : ∀ i : Fin L.length, Module.Finite (ZMod 2) ((suspendTrivial t).carrier (L.get i)) :=
    fun i => instFinite_suspendTrivial t (L.get i)
  rw [Module.finrank_pi_fintype (ZMod 2)]
  simp_rw [finrank_suspendTrivial, Finset.sum_boole, Nat.cast_id]
  exact card_fin_get_eq L t

/-- An exact infinite minimal free `ℰ(1)`-resolution of `M` for ALL `(s, t) : ℕ × ℕ`. -/
structure InfiniteMinimalE1Resolution (M : GradedE1Module) where
  gens : ℕ → List ℕ
  aug : E1Hom (freeE1Sum (gens 0)) M
  diff : ∀ s : ℕ, E1Hom (freeE1Sum (gens (s + 1))) (freeE1Sum (gens s))
  aug_surj : ∀ t, Function.Surjective (aug.toFun t)
  exact_zero : ∀ t, LinearMap.range ((diff 0).toFun t) = LinearMap.ker (aug.toFun t)
  exact_succ : ∀ s t, LinearMap.range ((diff (s + 1)).toFun t) = LinearMap.ker ((diff s).toFun t)
  minimal : ∀ s, IsMinimalDiff (diff s)

namespace InfiniteMinimalE1Resolution

def extBdry {M : GradedE1Module} (R : InfiniteMinimalE1Resolution M) (s t : ℕ) :
    Submodule (ZMod 2) (E1Hom (freeE1Sum (R.gens s)) (suspendTrivial t)) :=
  match s with
  | 0 => ⊥
  | s' + 1 => LinearMap.range (homPullback (K := suspendTrivial t) (R.diff s'))

def extKer {M : GradedE1Module} (R : InfiniteMinimalE1Resolution M) (s t : ℕ) :
    Submodule (ZMod 2) (E1Hom (freeE1Sum (R.gens s)) (suspendTrivial t)) :=
  LinearMap.ker (homPullback (K := suspendTrivial t) (R.diff s))

/-- `Ext^{s,t}_{ℰ(1)}(M, 𝔽₂)` computed from an exact infinite minimal free resolution. -/
abbrev ext {M : GradedE1Module} (R : InfiniteMinimalE1Resolution M) (s t : ℕ) :=
  R.extKer s t ⧸ (R.extBdry s t).comap (R.extKer s t).subtype

/-- Exact `Ext` dimension theorem for EVERY `s, t : ℕ`. -/
theorem ext_finrank {M : GradedE1Module} (R : InfiniteMinimalE1Resolution M) (s t : ℕ) :
    Module.finrank (ZMod 2) (R.ext s t) = (R.gens s).count t := by
  have hker : R.extKer s t = ⊤ := by
    rw [extKer, homPullback_eq_zero_of_isMinimalDiff (R.diff s) (R.minimal s) t]
    exact LinearMap.ker_zero
  have hbdry : R.extBdry s t = ⊥ := by
    cases s with
    | zero => rfl
    | succ s' =>
      rw [extBdry, homPullback_eq_zero_of_isMinimalDiff (R.diff s') (R.minimal s') t]
      exact LinearMap.range_zero
  have hcomap : (R.extBdry s t).comap (R.extKer s t).subtype = ⊥ := by
    rw [hbdry, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr Subtype.val_injective]
  dsimp only [ext]
  rw [hcomap, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
    (LinearEquiv.ofEq _ _ hker).finrank_eq, Submodule.topEquiv.finrank_eq]
  exact finrank_hom_freeE1Sum_suspendTrivial (R.gens s) t

end InfiniteMinimalE1Resolution

end EverythingIsALie.Topology.AdamsExtSpinC
