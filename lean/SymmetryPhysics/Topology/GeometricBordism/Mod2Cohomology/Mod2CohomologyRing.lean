/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DirectSum.Algebra
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodSSetBridge
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RP2SingularCocycle

/-!
# The Graded Commutative Mod-2 Singular Cohomology Ring

This module packages Mathlib's mod-2 singular cohomology groups
`H^n(X; ZMod 2) := (mod2SingularCohomology n).obj (op X)` into the graded commutative
`ZMod 2`-algebra `Mod2CohomologyRing X := ⨁ n : ℕ, H^n(X; ZMod 2)`, equipped with
graded Steenrod squares and contravariant homotopy-invariant algebra homomorphisms.

## Main Definitions and Theorems

1. **Graded commutative `𝔽₂`-algebra (`Mod2CohomologyRing X`):**
   - `DirectSum.GCommRing` and `DirectSum.GAlgebra (ZMod 2)` instances induced by
     `SingularCohomology.cup`, `SingularCohomology.cohomologyOne`,
     `SingularCohomology.cup_assoc`, `SingularCohomology.cup_one_left`,
     `SingularCohomology.cup_one_right`, and
     `SteenrodSSetBridge.mod2SingularCohomology_cup_comm`.
   - Homogeneous degree-`k` submodules `homog X k` with `one_mem_homog`, `mul_mem_homog`,
     `homog_eq_zero_of_subsingleton`, `of_mul_of`, and degree-`d` evaluation lifting
     `evalDegree` (`evalDegree_of_self`, `evalDegree_eq_zero_of_ne`).
2. **Graded Steenrod squares (`ringSq`):**
   - `ringSq X i : Mod2CohomologyRing X →ₗ[ZMod 2] Mod2CohomologyRing X` lifting
     `SteenrodSSetBridge.topSq X k i`, satisfying `ringSq_of`, `ringSq_mem_homog`,
     `ringSq_zero`, `ringSq_self`, `ringSq_gt`, and the full ring-level Cartan formula
     `ringSq_cartan`.
3. **Contravariant `AlgHom` pullback & homotopy invariance (`pullbackAlgHom`):**
   - `pullbackAlgHom f : Mod2CohomologyRing Y →ₐ[ZMod 2] Mod2CohomologyRing X` with
     `pullbackAlgHom_id`, `pullbackAlgHom_comp`, `pullbackAlgHom_ringSq`,
     `pullbackAlgHom_eq_of_homotopy`, and `pullbackAlgHom_eq_of_homotopic`.
4. **Non-vacuity sanity check on `ℝℙ²`:**
   - Verifies for `rp2RingX := DirectSum.of _ 1 RP2Cohomology.rp2ClassX` in
     `Mod2CohomologyRing (TopCat.of (RealProjManifold 2))` that `rp2RingX ^ 2 ≠ 0`,
     `evalDegree _ 2 RP2Cohomology.rp2KroneckerEval (rp2RingX ^ 2) = 1`, and
     `ringSq _ 1 rp2RingX = rp2RingX ^ 2 ≠ 0`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing

open CategoryTheory Opposite
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Generators
open scoped BigOperators

/-! ### 1. Graded Commutative `𝔽₂`-Algebra Structure on `Mod2CohomologyRing X` -/

set_option linter.dupNamespace false in
/-- The graded mod-2 singular cohomology ring `H^*(X; 𝔽₂) = ⨁ n : ℕ, H^n(X; 𝔽₂)` of a
topological space `X : TopCat.{0}`. -/
abbrev Mod2CohomologyRing (X : TopCat.{0}) : Type :=
  DirectSum ℕ (fun n => (mod2SingularCohomology n).obj (op X))

private lemma gradedMonoid_mk_eq_of_cohomologyCast {X : TopCat.{0}} {m n : ℕ} (h : m = n)
    {x : (mod2SingularCohomology m).obj (op X)}
    {y : (mod2SingularCohomology n).obj (op X)}
    (hxy : SingularCohomology.cohomologyCast X (ZMod 2) h x = y) :
    (GradedMonoid.mk m x :
        GradedMonoid (fun k => (mod2SingularCohomology k).obj (op X))) =
      GradedMonoid.mk n y := by
  subst h
  exact congrArg (GradedMonoid.mk m) hxy

/-- Graded unit on `n ↦ H^n(X; ZMod 2)` given by `cohomologyOne X (ZMod 2) ∈ H^0`. -/
noncomputable instance instGOneMod2SingularCohomology (X : TopCat.{0}) :
    GradedMonoid.GOne (fun n => (mod2SingularCohomology n).obj (op X)) where
  one := cohomologyOne X (ZMod 2)

/-- Graded multiplication on `n ↦ H^n(X; ZMod 2)` given by `SingularCohomology.cup`. -/
noncomputable instance instGMulMod2SingularCohomology (X : TopCat.{0}) :
    GradedMonoid.GMul (fun n => (mod2SingularCohomology n).obj (op X)) where
  mul := fun a b => cup a b

/-- Graded commutative ring structure on `n ↦ H^n(X; ZMod 2)` induced by the cup product. -/
noncomputable instance instGCommRingMod2SingularCohomology (X : TopCat.{0}) :
    DirectSum.GCommRing (fun n => (mod2SingularCohomology n).obj (op X)) where
  mul_zero := fun a => map_zero (cupBilin X (ZMod 2) a)
  zero_mul := fun b => by simp only [GradedMonoid.GMul.mul, cup, map_zero, LinearMap.zero_apply]
  mul_add := fun a b c => map_add (cupBilin X (ZMod 2) a) b c
  add_mul := fun a b c => by simp only [GradedMonoid.GMul.mul, cup, map_add, LinearMap.add_apply]
  one_mul := fun ⟨q, b⟩ =>
    gradedMonoid_mk_eq_of_cohomologyCast (Nat.zero_add q) (cup_one_left b)
  mul_one := fun ⟨p, a⟩ =>
    gradedMonoid_mk_eq_of_cohomologyCast (Nat.add_zero p) (cup_one_right a)
  mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ =>
    gradedMonoid_mk_eq_of_cohomologyCast (Nat.add_assoc p q r) (cup_assoc a b c)
  mul_comm := fun ⟨p, a⟩ ⟨q, b⟩ =>
    gradedMonoid_mk_eq_of_cohomologyCast (Nat.add_comm p q)
      (mod2SingularCohomology_cup_comm X p q a b)
  natCast := fun n => n • cohomologyOne X (ZMod 2)
  natCast_zero := zero_nsmul _
  natCast_succ := fun n => succ_nsmul (cohomologyOne X (ZMod 2)) n
  intCast := fun z => z • cohomologyOne X (ZMod 2)
  intCast_ofNat := fun n => natCast_zsmul _ n
  intCast_negSucc_ofNat := fun n => negSucc_zsmul _ n

/-- Graded `ZMod 2`-algebra structure on `n ↦ H^n(X; ZMod 2)`. -/
noncomputable instance instGAlgebraMod2SingularCohomology (X : TopCat.{0}) :
    DirectSum.GAlgebra (ZMod 2) (fun n => (mod2SingularCohomology n).obj (op X)) where
  toFun :=
    (LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (cohomologyOne X (ZMod 2))).toAddMonoidHom
  map_one := one_smul (ZMod 2) (cohomologyOne X (ZMod 2))
  map_mul := fun r s => by
    refine (gradedMonoid_mk_eq_of_cohomologyCast (Nat.zero_add 0) ?_).symm
    change SingularCohomology.cohomologyCast X (ZMod 2) (Nat.zero_add 0)
        (cup (r • cohomologyOne X (ZMod 2)) (s • cohomologyOne X (ZMod 2))) =
      (r * s) • cohomologyOne X (ZMod 2)
    have hsmul : cup (r • cohomologyOne X (ZMod 2)) (s • cohomologyOne X (ZMod 2)) =
        (r * s) • cup (cohomologyOne X (ZMod 2)) (cohomologyOne X (ZMod 2)) := by
      simp only [cup, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    rw [hsmul, map_smul, cup_one_left]
  commutes := fun r ⟨i, x⟩ =>
    gradedMonoid_mk_eq_of_cohomologyCast (Nat.add_comm 0 i)
      (mod2SingularCohomology_cup_comm X 0 i (r • cohomologyOne X (ZMod 2)) x)
  smul_def := fun r ⟨i, x⟩ => by
    refine (gradedMonoid_mk_eq_of_cohomologyCast (Nat.zero_add i) ?_).symm
    change SingularCohomology.cohomologyCast X (ZMod 2) (Nat.zero_add i)
        (cup (r • cohomologyOne X (ZMod 2)) x) = r • x
    have hsmul : cup (r • cohomologyOne X (ZMod 2)) x =
        r • cup (cohomologyOne X (ZMod 2)) x := by
      simp only [cup, map_smul, LinearMap.smul_apply]
    rw [hsmul, map_smul, cup_one_left]

/-- Multiplication of homogeneous elements in `Mod2CohomologyRing X` is the cup product. -/
@[simp]
theorem of_mul_of (X : TopCat.{0}) {p q : ℕ}
    (x : (mod2SingularCohomology p).obj (op X))
    (y : (mod2SingularCohomology q).obj (op X)) :
    DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) p x *
      DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) q y =
    DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) (p + q)
      (cup x y) :=
  DirectSum.of_mul_of (A := fun n => (mod2SingularCohomology n).obj (op X)) x y

/-- Degree transport inside `DirectSum.of` leaves the element of `Mod2CohomologyRing X` unchanged. -/
lemma of_cohomologyCast (X : TopCat.{0}) {m n : ℕ} (h : m = n)
    (x : (mod2SingularCohomology m).obj (op X)) :
    DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) n
      (SingularCohomology.cohomologyCast X (ZMod 2) h x) =
    DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) m x := by
  subst h; rfl

/-- Homogeneous degree-`k` submodule `H^k(X; 𝔽₂) ⊆ Mod2CohomologyRing X`. -/
noncomputable def homog (X : TopCat.{0}) (k : ℕ) :
    Submodule (ZMod 2) (Mod2CohomologyRing X) :=
  LinearMap.range
    (DirectSum.lof (ZMod 2) ℕ (fun n => (mod2SingularCohomology n).obj (op X)) k)

/-- Every generator `DirectSum.of _ k a` lies in `homog X k`. -/
theorem of_mem_homog (X : TopCat.{0}) (k : ℕ) (a : (mod2SingularCohomology k).obj (op X)) :
    DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) k a ∈ homog X k :=
  ⟨a, rfl⟩

/-- Characterization of homogeneous elements of degree `k`. -/
theorem mem_homog_iff {X : TopCat.{0}} {k : ℕ} {x : Mod2CohomologyRing X} :
    x ∈ homog X k ↔
      ∃ a : (mod2SingularCohomology k).obj (op X),
        DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) k a = x :=
  Iff.rfl

/-- The unit `1 ∈ Mod2CohomologyRing X` lies in degree `0`. -/
theorem one_mem_homog (X : TopCat.{0}) : (1 : Mod2CohomologyRing X) ∈ homog X 0 :=
  ⟨cohomologyOne X (ZMod 2), rfl⟩

/-- The cup product adds homogeneous degrees: `H^i · H^j ⊆ H^{i + j}`. -/
theorem mul_mem_homog {X : TopCat.{0}} {i j : ℕ} {x y : Mod2CohomologyRing X}
    (hx : x ∈ homog X i) (hy : y ∈ homog X j) :
    x * y ∈ homog X (i + j) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  refine ⟨cup a b, ?_⟩
  simp only [DirectSum.lof_eq_of, of_mul_of]

/-- If `H^k(X; 𝔽₂)` is a `Subsingleton`, then `homog X k` vanishes. -/
theorem homog_eq_zero_of_subsingleton {X : TopCat.{0}} {k : ℕ}
    (hsub : Subsingleton ((mod2SingularCohomology k).obj (op X))) :
    ∀ x ∈ homog X k, x = 0 := by
  rintro _ ⟨a, rfl⟩
  rw [Subsingleton.elim a 0, map_zero]

/-- Lift a degree-`d` linear functional `φ : H^d(X; 𝔽₂) →ₗ[ZMod 2] ZMod 2` to the entire
graded cohomology ring `Mod2CohomologyRing X` by projecting onto grade `d`. -/
noncomputable def evalDegree (X : TopCat.{0}) (d : ℕ)
    (φ : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2) :
    Mod2CohomologyRing X →ₗ[ZMod 2] ZMod 2 :=
  φ.comp (DirectSum.component (ZMod 2) ℕ
    (fun n => (mod2SingularCohomology n).obj (op X)) d)

/-- `evalDegree X d φ` recovers `φ` on degree-`d` generators. -/
@[simp]
theorem evalDegree_of_self (X : TopCat.{0}) (d : ℕ)
    (φ : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (x : (mod2SingularCohomology d).obj (op X)) :
    evalDegree X d φ
        (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) d x) = φ x := by
  change φ (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) d x d) = φ x
  rw [DirectSum.of_eq_same]

/-- `evalDegree X d φ` vanishes on homogeneous classes of degree `k ≠ d`. -/
theorem evalDegree_eq_zero_of_ne {X : TopCat.{0}} {d k : ℕ}
    (φ : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hk : k ≠ d) {x : Mod2CohomologyRing X} (hx : x ∈ homog X k) :
    evalDegree X d φ x = 0 := by
  rcases hx with ⟨a, rfl⟩
  change φ (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) k a d) = 0
  rw [DirectSum.of_eq_of_ne _ _ _ hk.symm, map_zero]

/-! ### 2. Graded Steenrod Squares on `Mod2CohomologyRing X` -/

/-- The `i`-th Steenrod square `Sq^i : H^*(X; 𝔽₂) →ₗ[ZMod 2] H^*(X; 𝔽₂)` on the graded
mod-2 singular cohomology ring, lifting `SteenrodSSetBridge.topSq`. -/
noncomputable def ringSq (X : TopCat.{0}) (i : ℕ) :
    Mod2CohomologyRing X →ₗ[ZMod 2] Mod2CohomologyRing X :=
  DirectSum.toModule (ZMod 2) ℕ (Mod2CohomologyRing X)
    (fun k =>
      (DirectSum.lof (ZMod 2) ℕ (fun n => (mod2SingularCohomology n).obj (op X)) (k + i)).comp
        (topSq X k i))

/-- Evaluation of `ringSq X i` on a homogeneous generator `DirectSum.of _ k x`. -/
@[simp]
theorem ringSq_of (X : TopCat.{0}) (i k : ℕ) (x : (mod2SingularCohomology k).obj (op X)) :
    ringSq X i (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) k x) =
      DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) (k + i) (topSq X k i x) := by
  rw [← DirectSum.lof_eq_of (ZMod 2), ringSq, DirectSum.toModule_lof, LinearMap.comp_apply,
    DirectSum.lof_eq_of]

/-- `ringSq X i` raises homogeneous degree by `i`. -/
theorem ringSq_mem_homog {X : TopCat.{0}} {i k : ℕ} {x : Mod2CohomologyRing X}
    (hx : x ∈ homog X k) :
    ringSq X i x ∈ homog X (k + i) := by
  rcases hx with ⟨a, rfl⟩
  rw [DirectSum.lof_eq_of, ringSq_of]
  exact of_mem_homog X (k + i) (topSq X k i a)

/-- `Sq^0 = id` on `Mod2CohomologyRing X`. -/
theorem ringSq_zero (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 0 x = x := by
  refine DirectSum.induction_on x (map_zero _) (fun k a => ?_) (fun u v hu hv => ?_)
  · rw [ringSq_of, topSq_zero]; rfl
  · rw [map_add, hu, hv]

/-- `Sq^k x = x²` for every homogeneous degree-`k` class `x ∈ homog X k`. -/
theorem ringSq_self {X : TopCat.{0}} {k : ℕ} {x : Mod2CohomologyRing X}
    (hx : x ∈ homog X k) :
    ringSq X k x = x ^ 2 := by
  rcases hx with ⟨a, rfl⟩
  rw [DirectSum.lof_eq_of, ringSq_of, topSq_self_eq_cup, ← of_mul_of, sq]

/-- `Sq^i x = 0` whenever `i > deg x`. -/
theorem ringSq_gt {X : TopCat.{0}} {i k : ℕ} (h : k < i) {x : Mod2CohomologyRing X}
    (hx : x ∈ homog X k) :
    ringSq X i x = 0 := by
  rcases hx with ⟨a, rfl⟩
  rw [DirectSum.lof_eq_of, ringSq_of, topSq_of_gt X h, map_zero]

/-- **Cartan Formula on `Mod2CohomologyRing X`:**
`Sq^n (x * y) = ∑_{i = 0}^n Sq^i x * Sq^{n - i} y` for all (not necessarily homogeneous)
classes `x, y : Mod2CohomologyRing X`. -/
theorem ringSq_cartan (X : TopCat.{0}) (n : ℕ) (x y : Mod2CohomologyRing X) :
    ringSq X n (x * y) =
      ∑ i ∈ Finset.range (n + 1), ringSq X i x * ringSq X (n - i) y := by
  refine DirectSum.induction_on x
    (by simp only [zero_mul, map_zero, Finset.sum_const_zero])
    (fun p a => ?_)
    (fun u v hu hv => by
      simp only [add_mul, map_add, hu, hv, Finset.sum_add_distrib])
  refine DirectSum.induction_on y
    (by simp only [mul_zero, map_zero, Finset.sum_const_zero])
    (fun q b => ?_)
    (fun u v hu hv => by
      simp only [mul_add, map_add, hu, hv, Finset.sum_add_distrib])
  rw [of_mul_of, ringSq_of, topSq_cup_cartan, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [of_cohomologyCast, ← of_mul_of, ringSq_of, ringSq_of]

/-! ### 3. Contravariant `AlgHom` Pullback and Homotopy Invariance -/

private lemma coboundary_constOne (X : TopCat.{0}) :
    SimplicialOrderFaces.coboundary (singularFaceComplex X) 0 (fun _ => (1 : ZMod 2)) = 0 := by
  funext σ
  rw [SimplicialOrderFaces.coboundary_apply, Fin.sum_univ_two]
  exact CharTwo.add_self_eq_zero (1 : ZMod 2)

private lemma singularCohomologyEquiv_constOne (X : TopCat.{0}) :
    singularCohomologyEquiv X 0
        (SimplicialOrderFaces.cohomologyClass (fun _ => (1 : ZMod 2)) (coboundary_constOne X)) =
      cohomologyOne X (ZMod 2) :=
  rfl

/-- Pullback along any continuous map `f : X ⟶ Y` preserves the cup-product unit `1 ∈ H^0`. -/
theorem pullback_cohomologyOne {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ((mod2SingularCohomology 0).map f.op) (cohomologyOne Y (ZMod 2)) =
      cohomologyOne X (ZMod 2) := by
  rw [← singularCohomologyEquiv_constOne Y, singularCohomologyEquiv_map,
    SimplicialOrderFaces.cohomologyMap_class]
  exact singularCohomologyEquiv_constOne X

/-- Contravariant `ZMod 2`-algebra homomorphism `f^* : H^*(Y; 𝔽₂) →ₐ[ZMod 2] H^*(X; 𝔽₂)`
induced by a continuous map `f : X ⟶ Y`. -/
noncomputable def pullbackAlgHom {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Mod2CohomologyRing Y →ₐ[ZMod 2] Mod2CohomologyRing X :=
  DirectSum.toAlgebra (ZMod 2)
    (fun n => (mod2SingularCohomology n).obj (op Y))
    (fun n =>
      (DirectSum.lof (ZMod 2) ℕ (fun k => (mod2SingularCohomology k).obj (op X)) n).comp
        ((mod2SingularCohomology n).map f.op).hom)
    (by
      change DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) 0
          (((mod2SingularCohomology 0).map f.op) (cohomologyOne Y (ZMod 2))) = 1
      rw [pullback_cohomologyOne]
      rfl)
    (fun {p q} a b => by
      change DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) (p + q)
          (((mod2SingularCohomology (p + q)).map f.op) (cup a b)) =
        DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) p
          (((mod2SingularCohomology p).map f.op) a) *
        DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) q
          (((mod2SingularCohomology q).map f.op) b)
      rw [pullback_cup, of_mul_of])

/-- Evaluation of `pullbackAlgHom f` on a homogeneous generator `DirectSum.of _ k y`. -/
@[simp]
theorem pullbackAlgHom_of {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (y : (mod2SingularCohomology k).obj (op Y)) :
    pullbackAlgHom f
        (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op Y)) k y) =
      DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) k
        (((mod2SingularCohomology k).map f.op) y) := by
  change DirectSum.toAddMonoid
      (fun n =>
        ((DirectSum.lof (ZMod 2) ℕ (fun j => (mod2SingularCohomology j).obj (op X)) n).comp
          ((mod2SingularCohomology n).map f.op).hom).toAddMonoidHom)
      (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op Y)) k y) = _
  rw [DirectSum.toAddMonoid_of]
  rfl

/-- Pullback preserves homogeneous degrees. -/
theorem pullbackAlgHom_mem_homog {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ}
    {y : Mod2CohomologyRing Y} (hy : y ∈ homog Y k) :
    pullbackAlgHom f y ∈ homog X k := by
  rcases hy with ⟨b, rfl⟩
  rw [DirectSum.lof_eq_of, pullbackAlgHom_of]
  exact of_mem_homog X k _

/-- Identity functoriality: `(𝟙 X)^* = id`. -/
theorem pullbackAlgHom_id (X : TopCat.{0}) :
    pullbackAlgHom (𝟙 X) = AlgHom.id (ZMod 2) (Mod2CohomologyRing X) := by
  refine DirectSum.algHom_ext (ZMod 2) (fun n => (mod2SingularCohomology n).obj (op X))
    fun k x => ?_
  rw [pullbackAlgHom_of, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Contravariant composition functoriality: `(f ≫ g)^* = f^* ∘ g^*`. -/
theorem pullbackAlgHom_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackAlgHom (f ≫ g) = (pullbackAlgHom f).comp (pullbackAlgHom g) := by
  refine DirectSum.algHom_ext (ZMod 2) (fun n => (mod2SingularCohomology n).obj (op Z))
    fun k z => ?_
  rw [AlgHom.comp_apply, pullbackAlgHom_of, pullbackAlgHom_of, pullbackAlgHom_of, op_comp,
    Functor.map_comp]
  rfl

/-- Naturality of graded Steenrod squares under continuous-map pullback:
`f^*(Sq^i y) = Sq^i (f^* y)`. -/
theorem pullbackAlgHom_ringSq {X Y : TopCat.{0}} (f : X ⟶ Y) (i : ℕ)
    (y : Mod2CohomologyRing Y) :
    pullbackAlgHom f (ringSq Y i y) = ringSq X i (pullbackAlgHom f y) := by
  refine DirectSum.induction_on y
    (by simp only [map_zero])
    (fun k b => by
      rw [ringSq_of, pullbackAlgHom_of, pullbackAlgHom_of, ringSq_of, topSq_natural])
    (fun u v hu hv => by
      simp only [map_add, hu, hv])

/-- Homotopy invariance of the graded cohomology ring pullback `pullbackAlgHom`. -/
theorem pullbackAlgHom_eq_of_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) :
    pullbackAlgHom f = pullbackAlgHom g := by
  refine DirectSum.algHom_ext (ZMod 2) (fun n => (mod2SingularCohomology n).obj (op Y))
    fun k y => ?_
  rw [pullbackAlgHom_of, pullbackAlgHom_of,
    singularCohomology_map_eq_of_homotopy (ZMod 2) k H]

/-- Homotopic continuous maps induce identical `AlgHom` pullbacks on `Mod2CohomologyRing`. -/
theorem pullbackAlgHom_eq_of_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    pullbackAlgHom f = pullbackAlgHom g :=
  h.elim pullbackAlgHom_eq_of_homotopy

/-! ### 4. Real Manifold Non-Vacuity Check on `ℝℙ²` -/

/-- The degree-1 generator `x ∈ H^*(ℝℙ²; 𝔽₂)` lifted into `Mod2CohomologyRing`. -/
noncomputable def rp2RingX : Mod2CohomologyRing (TopCat.of (RealProjManifold 2)) :=
  DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of (RealProjManifold 2))))
    1 RP2Cohomology.rp2ClassX

/-- `rp2RingX` lies in the homogeneous degree-1 submodule `homog _ 1`. -/
theorem rp2RingX_mem_homog :
    rp2RingX ∈ homog (TopCat.of (RealProjManifold 2)) 1 :=
  of_mem_homog _ 1 RP2Cohomology.rp2ClassX

/-- Non-vanishing of `x²` in `Mod2CohomologyRing (TopCat.of (RealProjManifold 2))`. -/
theorem rp2RingX_sq_ne_zero : rp2RingX ^ 2 ≠ 0 := by
  intro h
  have hmul :
      DirectSum.of
          (fun n => (mod2SingularCohomology n).obj (op (TopCat.of (RealProjManifold 2))))
          (1 + 1) (cup RP2Cohomology.rp2ClassX RP2Cohomology.rp2ClassX) = 0 := by
    rw [← of_mul_of, ← sq]
    exact h
  have hzero : cup RP2Cohomology.rp2ClassX RP2Cohomology.rp2ClassX = 0 := by
    have heval := congrArg (fun z : Mod2CohomologyRing (TopCat.of (RealProjManifold 2)) => z (1 + 1))
      hmul
    simpa only [DirectSum.of_eq_same, DirectSum.zero_apply] using heval
  exact RP2Cohomology.rp2ClassX_cup_self_ne_zero hzero

/-- Evaluating `x²` on the explicit mod-2 fundamental 2-cycle `[ℝℙ²]` yields `1 ∈ ZMod 2`. -/
theorem rp2RingX_sq_evalTop :
    evalDegree (TopCat.of (RealProjManifold 2)) 2 RP2Cohomology.rp2KroneckerEval
      (rp2RingX ^ 2) = 1 := by
  rw [sq, rp2RingX, of_mul_of]
  exact (evalDegree_of_self _ 2 RP2Cohomology.rp2KroneckerEval _).trans
    RP2Cohomology.rp2KroneckerEval_cup_self

/-- In `H^*(ℝℙ²; 𝔽₂)`, `Sq¹ x = x² ≠ 0` and `Sq² x = 0`. -/
theorem rp2RingX_steenrod_sanity :
    ringSq (TopCat.of (RealProjManifold 2)) 1 rp2RingX = rp2RingX ^ 2 ∧
    ringSq (TopCat.of (RealProjManifold 2)) 1 rp2RingX ≠ 0 ∧
    ringSq (TopCat.of (RealProjManifold 2)) 2 rp2RingX = 0 := by
  have hsq : ringSq (TopCat.of (RealProjManifold 2)) 1 rp2RingX = rp2RingX ^ 2 :=
    ringSq_self rp2RingX_mem_homog
  refine ⟨hsq, ?_, ringSq_gt (by decide : 1 < 2) rp2RingX_mem_homog⟩
  rw [hsq]
  exact rp2RingX_sq_ne_zero

end SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
