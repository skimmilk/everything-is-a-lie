/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodLowAdem
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodSSetBridge

/-!
# Low-Degree Adem Relations and Steenrod Square Axioms on Mod-2 Singular Cohomology

This module transports the low-degree Adem relations (`Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`,
`Sq¹ Sq³ = 0`, `Sq² Sq² = Sq³ Sq¹`) from `SteenrodSquares.sq` onto Mathlib's mod-2 singular
cohomology operations `SteenrodSSetBridge.topSq` via `singularCohomologyEquiv`, and packages
the full Steenrod square axioms into `steenrod_squares_axioms`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

open CategoryTheory Opposite
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge

/-! ## Low-Degree Adem Relations on `topSq` -/

/-- `Sq¹ Sq¹ = 0` on Mathlib's mod-2 singular cohomology of any topological space `X`. -/
theorem topSq_one_sq_one (X : TopCat.{0}) (n : ℕ)
    (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X (n + 1) 1 (topSq X n 1 x) = 0 := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    sq_one_sq_one, map_zero]

/-- `Sq¹ Sq² = Sq³` on Mathlib's mod-2 singular cohomology of any topological space `X`. -/
theorem topSq_one_sq_two (X : TopCat.{0}) (n : ℕ)
    (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X (n + 2) 1 (topSq X n 2 x) =
      SingularCohomology.cohomologyCast X (ZMod 2) (by omega) (topSq X n 3 x) := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    sq_one_sq_two, singularCohomologyEquiv_cast]

/-- `Sq¹ Sq³ = 0` on Mathlib's mod-2 singular cohomology of any topological space `X`. -/
theorem topSq_one_sq_three (X : TopCat.{0}) (n : ℕ)
    (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X (n + 3) 1 (topSq X n 3 x) = 0 := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    sq_one_sq_three, map_zero]

/-- `Sq² Sq² = Sq³ Sq¹` on Mathlib's mod-2 singular cohomology of any topological space `X`. -/
theorem topSq_two_sq_two (X : TopCat.{0}) (n : ℕ)
    (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X (n + 2) 2 (topSq X n 2 x) =
      SingularCohomology.cohomologyCast X (ZMod 2) (by omega)
        (topSq X (n + 1) 3 (topSq X n 1 x)) := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    sq_two_sq_two, singularCohomologyEquiv_cast]

/-! ## Bundled Steenrod Square Axioms on Mod-2 Singular Cohomology -/

/-- The Steenrod square axioms on Mathlib's mod-2 singular cohomology functor
`mod2SingularCohomology`:
1. `Sq^0 = id`,
2. `Sq^n x = x ⌣ x`,
3. `Sq^k x = 0` for `k > n`,
4. naturality under continuous maps `f : X ⟶ Y`,
5. Cartan formula `Sq^k (x ⌣ y) = ∑_{r = 0}^k Sq^r x ⌣ Sq^{k - r} y`,
6. low-degree Adem relations `Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`, and `Sq² Sq² = Sq³ Sq¹`,
7. non-vacuity witness on `TopCat.of Bool`. -/
theorem steenrod_squares_axioms :
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X n 0 x = x) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X n n x = SingularCohomology.cup x x) ∧
    (∀ (X : TopCat.{0}) {n k : ℕ}, n < k →
      ∀ (x : (mod2SingularCohomology n).obj (op X)), topSq X n k x = 0) ∧
    (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (n k : ℕ) (x : (mod2SingularCohomology n).obj (op Y)),
      ((mod2SingularCohomology (n + k)).map f.op) (topSq Y n k x) =
        topSq X n k (((mod2SingularCohomology n).map f.op) x)) ∧
    (∀ (X : TopCat.{0}) (p q k : ℕ)
      (x : (mod2SingularCohomology p).obj (op X))
      (y : (mod2SingularCohomology q).obj (op X)),
      topSq X (p + q) k (SingularCohomology.cup x y) =
        ∑ r : Fin (k + 1),
          SingularCohomology.cohomologyCast X (ZMod 2)
            (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
            (SingularCohomology.cup (topSq X p r.val x) (topSq X q (k - r.val) y))) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X (n + 1) 1 (topSq X n 1 x) = 0) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X (n + 2) 1 (topSq X n 2 x) =
        SingularCohomology.cohomologyCast X (ZMod 2) (by omega) (topSq X n 3 x)) ∧
    (∀ (X : TopCat.{0}) (n : ℕ) (x : (mod2SingularCohomology n).obj (op X)),
      topSq X (n + 2) 2 (topSq X n 2 x) =
        SingularCohomology.cohomologyCast X (ZMod 2) (by omega)
          (topSq X (n + 1) 3 (topSq X n 1 x))) ∧
    topSq (TopCat.of Bool) 0 0 boolIdemFalse ≠ 0 :=
  ⟨topSq_zero, topSq_self_eq_cup, fun X _ _ h x => topSq_of_gt X h x,
    fun f => topSq_natural f, topSq_cup_cartan,
    topSq_one_sq_one, topSq_one_sq_two, topSq_two_sq_two, bool_topSq_checks.2.2.1⟩

end SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
