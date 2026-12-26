/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Pointed Maps, Pointed Homotopy, and Functoriality of `HomotopyGroup.Pi`

This file provides the base pointed-homotopy layer built directly on Mathlib's cube-based
homotopy groups `HomotopyGroup.Pi n X x₀` (`π_ n X x₀`):

1. Pointed continuous maps `PointedMap x₀ y₀`, pointed homotopies `PointedHomotopy f g`
   (`ContinuousMap.HomotopyRel f.toContinuousMap g.toContinuousMap {x₀}`), and pointed homotopy
   classes `PointedHomotopyClass x₀ y₀`.
2. The additive wrapper `PointedHomotopyGroup n X x₀ := Additive (HomotopyGroup.Pi n X x₀)`,
   inheriting `AddGroup` when `Nonempty (Fin n)` (`1 ≤ n`) and `AddCommGroup` when
   `Nontrivial (Fin n)` (`2 ≤ n`).
3. Functoriality `inducedMap`, `inducedHom`, and `inducedAddHom`, together with pointed homotopy
   invariance (`ContinuousMap.HomotopicRel f g {x₀} → inducedHom n f hf = inducedHom n g hg`).
4. Triviality of `π_ n(PUnit, ())` and `PointedHomotopyGroup n PUnit ()`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Topology Topology.Homotopy

namespace SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

/-! ### 1. Pointed maps, pointed homotopies, and pointed homotopy classes -/

/-- A continuous map between pointed topological spaces preserving the basepoint. -/
structure PointedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) where
  toContinuousMap : C(X, Y)
  map_base : toContinuousMap x₀ = y₀

namespace PointedMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x₀ : X} {y₀ : Y} {z₀ : Z}

instance : FunLike (PointedMap x₀ y₀) X Y where
  coe f := f.toContinuousMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toContinuousMap (f : PointedMap x₀ y₀) : ⇑f.toContinuousMap = f := rfl
@[simp] theorem apply_base (f : PointedMap x₀ y₀) : f x₀ = y₀ := f.map_base

@[ext] theorem ext {f g : PointedMap x₀ y₀} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.coe_injective (funext h)

@[fun_prop] theorem continuous (f : PointedMap x₀ y₀) : Continuous f :=
  f.toContinuousMap.continuous

/-- The identity pointed map on `(X, x₀)`. -/
def id (x₀ : X) : PointedMap x₀ x₀ := ⟨ContinuousMap.id X, rfl⟩

/-- Composition of pointed maps. -/
def comp (g : PointedMap y₀ z₀) (f : PointedMap x₀ y₀) : PointedMap x₀ z₀ :=
  ⟨g.toContinuousMap.comp f.toContinuousMap, by simp [f.map_base, g.map_base]⟩

/-- The constant pointed map sending every point of `X` to `y₀`. -/
def const (x₀ : X) (y₀ : Y) : PointedMap x₀ y₀ := ⟨ContinuousMap.const X y₀, rfl⟩

@[simp] theorem id_apply (x : X) : PointedMap.id x₀ x = x := rfl
@[simp] theorem comp_apply (g : PointedMap y₀ z₀) (f : PointedMap x₀ y₀) (x : X) :
    g.comp f x = g (f x) := rfl
@[simp] theorem const_apply (x : X) : PointedMap.const x₀ y₀ x = y₀ := rfl

end PointedMap

/-- A pointed homotopy between pointed maps is a homotopy relative to `{x₀}`. -/
abbrev PointedHomotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f g : PointedMap x₀ y₀) : Type _ :=
  ContinuousMap.HomotopyRel f.toContinuousMap g.toContinuousMap {x₀}

/-- Pointed homotopy relation between pointed maps. -/
abbrev PointedHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f g : PointedMap x₀ y₀) : Prop :=
  ContinuousMap.HomotopicRel f.toContinuousMap g.toContinuousMap {x₀}

namespace PointedHomotopic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x₀ : X} {y₀ : Y} {z₀ : Z}

@[refl] theorem refl (f : PointedMap x₀ y₀) : PointedHomotopic f f :=
  ContinuousMap.HomotopicRel.refl f.toContinuousMap

@[symm] nonrec theorem symm {f g : PointedMap x₀ y₀} (h : PointedHomotopic f g) :
    PointedHomotopic g f := ContinuousMap.HomotopicRel.symm h

@[trans] nonrec theorem trans {f g h : PointedMap x₀ y₀} (h₁ : PointedHomotopic f g)
    (h₂ : PointedHomotopic g h) : PointedHomotopic f h :=
  ContinuousMap.HomotopicRel.trans h₁ h₂

theorem equivalence (x₀ : X) (y₀ : Y) : Equivalence (@PointedHomotopic X Y _ _ x₀ y₀) :=
  ⟨refl, fun h => symm h, fun h₁ h₂ => trans h₁ h₂⟩

/-- Setoid of pointed maps up to pointed homotopy. -/
def setoid (x₀ : X) (y₀ : Y) : Setoid (PointedMap x₀ y₀) :=
  ⟨PointedHomotopic, equivalence x₀ y₀⟩

theorem comp_left (g : PointedMap y₀ z₀) {f₀ f₁ : PointedMap x₀ y₀}
    (h : PointedHomotopic f₀ f₁) : PointedHomotopic (g.comp f₀) (g.comp f₁) :=
  h.comp_continuousMap g.toContinuousMap

theorem comp_right {g₀ g₁ : PointedMap y₀ z₀} (h : PointedHomotopic g₀ g₁)
    (f : PointedMap x₀ y₀) : PointedHomotopic (g₀.comp f) (g₁.comp f) := by
  rcases h with ⟨H⟩
  refine ⟨⟨⟨⟨fun p => H (p.1, f p.2),
    H.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩,
    fun x => H.apply_zero (f x), fun x => H.apply_one (f x)⟩, ?_⟩⟩
  intro t x hx
  rcases mem_singleton_iff.mp hx with rfl
  exact H.eq_fst t (by simp)

theorem comp {g₀ g₁ : PointedMap y₀ z₀} {f₀ f₁ : PointedMap x₀ y₀}
    (hg : PointedHomotopic g₀ g₁) (hf : PointedHomotopic f₀ f₁) :
    PointedHomotopic (g₀.comp f₀) (g₁.comp f₁) :=
  (comp_left g₀ hf).trans (comp_right hg f₁)

end PointedHomotopic

/-- Pointed homotopy classes `[(X, x₀), (Y, y₀)]_*` of pointed continuous maps. -/
def PointedHomotopyClass {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) : Type _ :=
  Quotient (PointedHomotopic.setoid x₀ y₀)

namespace PointedHomotopyClass

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Quotient projection sending a pointed map to its pointed homotopy class. -/
def mk (f : PointedMap x₀ y₀) : PointedHomotopyClass x₀ y₀ :=
  Quotient.mk (PointedHomotopic.setoid x₀ y₀) f

/-- The trivial pointed homotopy class represented by the constant pointed map. -/
def const (x₀ : X) (y₀ : Y) : PointedHomotopyClass x₀ y₀ := mk (PointedMap.const x₀ y₀)

instance : Inhabited (PointedHomotopyClass x₀ y₀) := ⟨const x₀ y₀⟩

theorem sound {f g : PointedMap x₀ y₀} (h : PointedHomotopic f g) : mk f = mk g :=
  Quotient.sound h

theorem exact {f g : PointedMap x₀ y₀} (h : mk f = mk g) : PointedHomotopic f g :=
  Quotient.exact h

theorem eq_iff {f g : PointedMap x₀ y₀} : mk f = mk g ↔ PointedHomotopic f g := ⟨exact, sound⟩

/-- Functorial postcomposition on pointed homotopy classes. -/
def postcomp (g : PointedMap y₀ z₀) :
    PointedHomotopyClass x₀ y₀ → PointedHomotopyClass x₀ z₀ :=
  Quotient.lift (fun f => mk (g.comp f)) (fun _ _ h => sound (PointedHomotopic.comp_left g h))

@[simp] theorem postcomp_mk (g : PointedMap y₀ z₀) (f : PointedMap x₀ y₀) :
    postcomp g (mk f) = mk (g.comp f) := rfl

theorem postcomp_eq_of_homotopic {g₀ g₁ : PointedMap y₀ z₀} (h : PointedHomotopic g₀ g₁) :
    postcomp (x₀ := x₀) g₀ = postcomp g₁ := by
  funext c; refine Quotient.inductionOn c fun f => sound (PointedHomotopic.comp_right h f)

end PointedHomotopyClass

/-! ### 2. Functoriality and additive interface for Mathlib's `HomotopyGroup.Pi` -/

/-- Additive wrapper around Mathlib's `HomotopyGroup.Pi n X x₀`.
Inherits `AddGroup` whenever `Nonempty (Fin n)` (`1 ≤ n`) and `AddCommGroup` whenever
`Nontrivial (Fin n)` (`2 ≤ n`). -/
abbrev PointedHomotopyGroup (n : ℕ) (X : Type*) [TopologicalSpace X] (x₀ : X) : Type _ :=
  Additive (HomotopyGroup.Pi n X x₀)

theorem fin_nonempty_of_one_le {m : ℕ} (hm : 1 ≤ m) : Nonempty (Fin m) :=
  Fin.pos_iff_nonempty.mp hm

theorem fin_nontrivial_of_two_le {m : ℕ} (hm : 2 ≤ m) : Nontrivial (Fin m) :=
  Fin.nontrivial_iff_two_le.mpr hm

/-- Convenience constructor for `AddGroup (PointedHomotopyGroup m X x₀)` from `1 ≤ m`. -/
@[instance_reducible]
def pointedHomotopyGroupAddGroup {m : ℕ} (hm : 1 ≤ m) (X : Type*) [TopologicalSpace X] (x₀ : X) :
    AddGroup (PointedHomotopyGroup m X x₀) :=
  haveI : Nonempty (Fin m) := fin_nonempty_of_one_le hm
  inferInstance

/-- Convenience constructor for `AddCommGroup (PointedHomotopyGroup m X x₀)` from `2 ≤ m`. -/
@[instance_reducible]
def pointedHomotopyGroupAddCommGroup {m : ℕ} (hm : 2 ≤ m)
    (X : Type*) [TopologicalSpace X] (x₀ : X) :
    AddCommGroup (PointedHomotopyGroup m X x₀) :=
  haveI : Nontrivial (Fin m) := fin_nontrivial_of_two_le hm
  inferInstance

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Pushforward of a generalized loop along a basepoint-preserving continuous map. -/
def genLoopMap {N : Type*} (f : C(X, Y)) (hf : f x₀ = y₀) (p : Ω^ N X x₀) : Ω^ N Y y₀ :=
  ⟨f.comp p.1, fun t ht => by simp [p.2 t ht, hf]⟩

@[simp] theorem genLoopMap_apply {N : Type*} (f : C(X, Y)) (hf : f x₀ = y₀)
    (p : Ω^ N X x₀) (t : I^N) : genLoopMap f hf p t = f (p t) := rfl

@[simp] theorem genLoopMap_const {N : Type*} (f : C(X, Y)) (hf : f x₀ = y₀) :
    genLoopMap (N := N) f hf GenLoop.const = GenLoop.const := by ext t; simp [hf]

theorem genLoopMap_transAt {N : Type*} [DecidableEq N] (i : N)
    (f : C(X, Y)) (hf : f x₀ = y₀) (p q : Ω^ N X x₀) :
    genLoopMap f hf (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMap f hf p) (genLoopMap f hf q) := by
  ext t; simp only [genLoopMap_apply, GenLoop.transAt, GenLoop.coe_copy]; exact apply_ite f _ _ _

/-- Induced map `π_ n X x₀ → π_ n Y y₀` of a basepoint-preserving continuous map. -/
def inducedMap (n : ℕ) (f : C(X, Y)) (hf : f x₀ = y₀) : π_ n X x₀ → π_ n Y y₀ :=
  Quotient.lift (fun p => Quotient.mk _ (genLoopMap f hf p))
    (fun _ _ h => Quotient.sound (h.comp_continuousMap f))

@[simp] theorem inducedMap_mk (n : ℕ) (f : C(X, Y)) (hf : f x₀ = y₀) (p : Ω^ (Fin n) X x₀) :
    inducedMap n f hf (Quotient.mk (GenLoop.Homotopic.setoid (Fin n) x₀) p) =
      Quotient.mk (GenLoop.Homotopic.setoid (Fin n) y₀) (genLoopMap f hf p) := rfl

theorem inducedMap_id (n : ℕ) :
    inducedMap n (ContinuousMap.id X) rfl = (_root_.id : π_ n X x₀ → π_ n X x₀) := by
  funext c; refine Quotient.inductionOn c fun _ => rfl

theorem inducedMap_comp (n : ℕ) (g : C(Y, Z)) (hg : g y₀ = z₀)
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    inducedMap n (g.comp f) (by simp [hf, hg]) = inducedMap n g hg ∘ inducedMap n f hf := by
  funext c; refine Quotient.inductionOn c fun _ => rfl

/-- Pointed homotopy invariance of `inducedMap`. -/
theorem inducedMap_eq_of_homotopicRel (n : ℕ) {f g : C(X, Y)}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) (h : ContinuousMap.HomotopicRel f g {x₀}) :
    inducedMap n f hf = inducedMap n g hg := by
  rcases h with ⟨H⟩
  funext c
  refine Quotient.inductionOn c fun p => Quotient.sound ?_
  refine ⟨⟨⟨⟨fun q => H (q.1, p q.2),
    H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))⟩,
    fun t => H.apply_zero (p t), fun t => H.apply_one (p t)⟩, ?_⟩⟩
  intro s t ht
  exact H.eq_fst s (mem_singleton_iff.mpr (p.2 t ht))

/-- Induced group homomorphism `π_ n X x₀ →* π_ n Y y₀` for `1 ≤ n`. -/
def inducedHom (n : ℕ) [Nonempty (Fin n)] (f : C(X, Y)) (hf : f x₀ = y₀) :
    π_ n X x₀ →* π_ n Y y₀ where
  toFun := inducedMap n f hf
  map_one' := by
    change Quotient.mk _ (genLoopMap f hf GenLoop.const) = Quotient.mk _ GenLoop.const
    rw [genLoopMap_const]
  map_mul' a b := Quotient.inductionOn₂ a b fun p q => by
    let i : Fin n := Classical.arbitrary (Fin n)
    have hL : ((· * ·) : π_ n X x₀ → π_ n X x₀ → π_ n X x₀) ⟦p⟧ ⟦q⟧ =
        ⟦GenLoop.transAt i q p⟧ := HomotopyGroup.mul_spec (i := i)
    have hR : ((· * ·) : π_ n Y y₀ → π_ n Y y₀ → π_ n Y y₀)
        ⟦genLoopMap f hf p⟧ ⟦genLoopMap f hf q⟧ =
        ⟦GenLoop.transAt i (genLoopMap f hf q) (genLoopMap f hf p)⟧ :=
      HomotopyGroup.mul_spec (i := i)
    change inducedMap n f hf (((· * ·) : π_ n X x₀ → π_ n X x₀ → π_ n X x₀) ⟦p⟧ ⟦q⟧) =
      ((· * ·) : π_ n Y y₀ → π_ n Y y₀ → π_ n Y y₀)
        (inducedMap n f hf ⟦p⟧) (inducedMap n f hf ⟦q⟧)
    rw [hL, inducedMap_mk, inducedMap_mk, inducedMap_mk, hR, genLoopMap_transAt]

@[simp] theorem inducedHom_apply (n : ℕ) [Nonempty (Fin n)] (f : C(X, Y)) (hf : f x₀ = y₀)
    (a : π_ n X x₀) : inducedHom n f hf a = inducedMap n f hf a := rfl

theorem inducedHom_id (n : ℕ) [Nonempty (Fin n)] :
    inducedHom n (ContinuousMap.id X) rfl = MonoidHom.id (π_ n X x₀) :=
  MonoidHom.ext (congrFun (inducedMap_id n))

theorem inducedHom_comp (n : ℕ) [Nonempty (Fin n)] (g : C(Y, Z)) (hg : g y₀ = z₀)
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    inducedHom n (g.comp f) (by simp [hf, hg]) = (inducedHom n g hg).comp (inducedHom n f hf) :=
  MonoidHom.ext (congrFun (inducedMap_comp n g hg f hf))

theorem inducedHom_eq_of_homotopicRel (n : ℕ) [Nonempty (Fin n)] {f g : C(X, Y)}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) (h : ContinuousMap.HomotopicRel f g {x₀}) :
    inducedHom n f hf = inducedHom n g hg :=
  MonoidHom.ext (congrFun (inducedMap_eq_of_homotopicRel n hf hg h))

/-- Induced additive group homomorphism `PointedHomotopyGroup n X x₀ →+ PointedHomotopyGroup n Y y₀`
for `1 ≤ n`. -/
def inducedAddHom (n : ℕ) [Nonempty (Fin n)] (f : C(X, Y)) (hf : f x₀ = y₀) :
    PointedHomotopyGroup n X x₀ →+ PointedHomotopyGroup n Y y₀ :=
  MonoidHom.toAdditive (inducedHom n f hf)

theorem inducedAddHom_id (n : ℕ) [Nonempty (Fin n)] :
    inducedAddHom n (ContinuousMap.id X) rfl = AddMonoidHom.id (PointedHomotopyGroup n X x₀) :=
  AddMonoidHom.ext fun a => congrFun (inducedMap_id n) (Additive.toMul a)

theorem inducedAddHom_comp (n : ℕ) [Nonempty (Fin n)] (g : C(Y, Z)) (hg : g y₀ = z₀)
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    inducedAddHom n (g.comp f) (by simp [hf, hg]) =
      (inducedAddHom n g hg).comp (inducedAddHom n f hf) :=
  AddMonoidHom.ext fun a => congrFun (inducedMap_comp n g hg f hf) (Additive.toMul a)

theorem inducedAddHom_eq_of_homotopicRel (n : ℕ) [Nonempty (Fin n)] {f g : C(X, Y)}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) (h : ContinuousMap.HomotopicRel f g {x₀}) :
    inducedAddHom n f hf = inducedAddHom n g hg :=
  AddMonoidHom.ext fun a => congrFun (inducedMap_eq_of_homotopicRel n hf hg h) (Additive.toMul a)

end Functoriality

/-! ### 3. Triviality on `PUnit` -/

/-- `π_ n(PUnit, ())` is trivial for every `n : ℕ`. -/
instance pi_punit_subsingleton (n : ℕ) : Subsingleton (π_ n PUnit PUnit.unit) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    have hpq : p = q := by ext t
    rw [hpq]⟩

/-- `PointedHomotopyGroup n PUnit ()` is trivial for every `n : ℕ`. -/
instance pointedHomotopyGroup_punit_subsingleton (n : ℕ) :
    Subsingleton (PointedHomotopyGroup n PUnit PUnit.unit) :=
  inferInstanceAs (Subsingleton (Additive (π_ n PUnit PUnit.unit)))

end SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
