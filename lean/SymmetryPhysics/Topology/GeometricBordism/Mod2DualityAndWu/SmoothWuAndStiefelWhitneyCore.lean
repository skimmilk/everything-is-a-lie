/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CohomologyRing
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAxioms
import SymmetryPhysics.Topology.Cobordism.WuAdemCobordismRelations

/-!
# Wu Classes, Stiefel–Whitney Classes, and `PoincareSteenrodManifold` from Mod-2 Poincaré Duality

Given any topological space `X : TopCat.{0}`, dimension `d : ℕ`, and degree-`d` mod-2 evaluation
functional `eval : H^d(X; 𝔽₂) →ₗ[𝔽₂] 𝔽₂` satisfying finite-dimensionality and nondegeneracy of
the cup-product pairing `H^k(X; 𝔽₂) × H^{d - k}(X; 𝔽₂) → 𝔽₂`, this module constructs:

1. **Ring-level low-degree Adem relations on `Mod2CohomologyRing X`:**
   `ringSq_adem_1_1`, `ringSq_adem_1_2`, and `ringSq_adem_2_2`.
2. **Finite-dimensional Poincaré duality Riesz isomorphism (`poincareDualEquiv`):**
   `H^k(X; 𝔽₂) ≃ₗ[𝔽₂] Module.Dual 𝔽₂ (H^{d - k}(X; 𝔽₂))` for every `k ≤ d`.
3. **Wu classes, Stiefel–Whitney classes, and Stiefel–Whitney numbers:**
   `wuClassOfDuality` (with `wuClassOfDuality_spec`, `wuClassOfDuality_unique`,
   `wuClassOfDuality_zero`, and `wuClassOfDuality_of_two_mul_gt`), `swClassOfDuality`, and
   `swNumberOfDuality`.
4. **`PoincareSteenrodManifold` engine (`poincareSteenrodManifoldOfDuality`):**
   packages `Mod2CohomologyRing X`, `evalDegree X d eval`, `ringSq X`, and `wuClassOfDuality`
   into `WuAdemCobordism.PoincareSteenrodManifold d`, matching `w` (`poincareSteenrodManifoldOfDuality_w`)
   and Stiefel–Whitney numbers (`swNumberOfDuality_eq_evalTop_prod`).
5. **Non-vacuity sanity check on `TopCat.of PUnit.{1}` (`d = 0`):**
   constructs `punitPoincareSteenrodManifold` and verifies `v 0 = 1`, `w 0 = 1`, and
   `swNumberOfDuality ... [] = 1`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore

open CategoryTheory Opposite
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.WuAdemCobordism
open scoped BigOperators

/-! ### 1. Ring-Level Low-Degree Adem Relations on `Mod2CohomologyRing X` -/

/-- Ring-level Adem relation `Sq¹ Sq¹ = 0` on `Mod2CohomologyRing X`. -/
theorem ringSq_adem_1_1 (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 1 (ringSq X 1 x) = 0 := by
  refine DirectSum.induction_on x
    (by simp only [map_zero])
    (fun k a => by
      rw [ringSq_of, ringSq_of, SteenrodCupI.topSq_one_sq_one, map_zero])
    (fun u v hu hv => by
      simp only [map_add, hu, hv, add_zero])

/-- Ring-level Adem relation `Sq¹ Sq² = Sq³` on `Mod2CohomologyRing X`. -/
theorem ringSq_adem_1_2 (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 1 (ringSq X 2 x) = ringSq X 3 x := by
  refine DirectSum.induction_on x
    (by simp only [map_zero])
    (fun k a => by
      rw [ringSq_of, ringSq_of, ringSq_of, SteenrodCupI.topSq_one_sq_two, of_cohomologyCast])
    (fun u v hu hv => by
      simp only [map_add, hu, hv])

/-- Ring-level Adem relation `Sq² Sq² = Sq³ Sq¹` on `Mod2CohomologyRing X`. -/
theorem ringSq_adem_2_2 (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 2 (ringSq X 2 x) = ringSq X 3 (ringSq X 1 x) := by
  refine DirectSum.induction_on x
    (by simp only [map_zero])
    (fun k a => by
      rw [ringSq_of, ringSq_of, ringSq_of, ringSq_of, SteenrodCupI.topSq_two_sq_two,
        of_cohomologyCast])
    (fun u v hu hv => by
      simp only [map_add, hu, hv])

/-! ### 2. Finite-Dimensional Mod-2 Poincaré Duality Riesz Isomorphism -/

/-- The cup-product pairing map `H^k(X; 𝔽₂) →ₗ[𝔽₂] Dual(H^{d - k}(X; 𝔽₂))` induced by a
degree-`d` evaluation functional `eval : H^d(X; 𝔽₂) →ₗ[𝔽₂] 𝔽₂`. -/
noncomputable def poincareDualMap (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    {k : ℕ} (hk : k ≤ d) :
    (mod2SingularCohomology k).obj (op X) →ₗ[ZMod 2]
      Module.Dual (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X)) where
  toFun x :=
    (eval.comp (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)).toLinearMap).comp
      (SingularCohomology.cupBilin X (ZMod 2) x)
  map_add' x₁ x₂ := by
    ext y
    change eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
      (SingularCohomology.cup (x₁ + x₂) y)) = _
    simp only [SingularCohomology.cup, map_add, LinearMap.add_apply]
    rfl
  map_smul' r x := by
    ext y
    change eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
      (SingularCohomology.cup (r • x) y)) = _
    simp only [SingularCohomology.cup, map_smul, LinearMap.smul_apply, RingHom.id_apply]
    rfl

@[simp]
theorem poincareDualMap_apply (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    {k : ℕ} (hk : k ≤ d)
    (x : (mod2SingularCohomology k).obj (op X))
    (y : (mod2SingularCohomology (d - k)).obj (op X)) :
    poincareDualMap X d eval hk x y =
      eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
        (SingularCohomology.cup x y)) :=
  rfl

/-- Nondegeneracy of the cup-product pairing makes `poincareDualMap` injective. -/
theorem poincareDualMap_injective (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : k ≤ d) :
    Function.Injective (poincareDualMap X d eval hk) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hPD k hk x fun y => ?_
  have hxy := LinearMap.congr_fun hx y
  simpa only [poincareDualMap_apply, LinearMap.zero_apply] using hxy

/-- **Mod-2 Poincaré Duality Riesz Isomorphism:**
For finite-dimensional cohomology groups with a nondegenerate cup-product pairing in every degree
`k ≤ d`, the pairing map `H^k(X; 𝔽₂) ≃ₗ[𝔽₂] Dual(H^{d - k}(X; 𝔽₂))` is a linear equivalence. -/
noncomputable def poincareDualEquiv (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : k ≤ d) :
    ((mod2SingularCohomology k).obj (op X)) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)) := hFin k
  haveI : Module.Finite (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X)) := hFin (d - k)
  haveI : Module.Finite (ZMod 2) ((mod2SingularCohomology (d - (d - k))).obj (op X)) :=
    hFin (d - (d - k))
  have hinj : Function.Injective (poincareDualMap X d eval hk) :=
    poincareDualMap_injective X d eval hPD hk
  have hinj' : Function.Injective (poincareDualMap X d eval (Nat.sub_le d k)) :=
    poincareDualMap_injective X d eval hPD (Nat.sub_le d k)
  have hle1 : Module.finrank (ZMod 2) ((mod2SingularCohomology k).obj (op X)) ≤
      Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X))) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hdual1 : Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X))) =
      Module.finrank (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X)) :=
    Subspace.dual_finrank_eq
  have hle2 : Module.finrank (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X)) ≤
      Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) ((mod2SingularCohomology (d - (d - k))).obj (op X))) :=
    LinearMap.finrank_le_finrank_of_injective hinj'
  have hdual2 : Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) ((mod2SingularCohomology (d - (d - k))).obj (op X))) =
      Module.finrank (ZMod 2) ((mod2SingularCohomology (d - (d - k))).obj (op X)) :=
    Subspace.dual_finrank_eq
  have hcast : Module.finrank (ZMod 2) ((mod2SingularCohomology (d - (d - k))).obj (op X)) =
      Module.finrank (ZMod 2) ((mod2SingularCohomology k).obj (op X)) :=
    (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.sub_sub_self hk)).finrank_eq
  have hfinEq : Module.finrank (ZMod 2) ((mod2SingularCohomology k).obj (op X)) =
      Module.finrank (ZMod 2)
        (Module.Dual (ZMod 2) ((mod2SingularCohomology (d - k)).obj (op X))) :=
    le_antisymm hle1 (by omega)
  have hsurj : Function.Surjective (poincareDualMap X d eval hk) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinEq).mp hinj
  exact LinearEquiv.ofBijective (poincareDualMap X d eval hk) ⟨hinj, hsurj⟩

@[simp]
theorem poincareDualEquiv_apply (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : k ≤ d)
    (x : (mod2SingularCohomology k).obj (op X))
    (y : (mod2SingularCohomology (d - k)).obj (op X)) :
    poincareDualEquiv X d eval hFin hPD hk x y =
      eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
        (SingularCohomology.cup x y)) :=
  rfl

/-! ### 3. Wu Classes, Stiefel–Whitney Classes, and Stiefel–Whitney Numbers -/

/-- The `k`-th Wu class `v_k ∈ H^k(X; 𝔽₂)` defined via Poincaré duality by
`eval (v_k ⌣ y) = eval (Sq^k y)` for `k ≤ d`, and `0` for `k > d`. -/
noncomputable def wuClassOfDuality (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (k : ℕ) : (mod2SingularCohomology k).obj (op X) :=
  if hk : k ≤ d then
    (poincareDualEquiv X d eval hFin hPD hk).symm
      ((eval.comp (SingularCohomology.cohomologyCast X (ZMod 2)
        (Nat.sub_add_cancel hk)).toLinearMap).comp (topSq X (d - k) k))
  else
    0

/-- Wu class characterization: for `k ≤ d` and `y ∈ H^{d - k}(X; 𝔽₂)`,
`eval (v_k ⌣ y) = eval (Sq^k y)`. -/
theorem wuClassOfDuality_spec (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : k ≤ d)
    (y : (mod2SingularCohomology (d - k)).obj (op X)) :
    eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
        (SingularCohomology.cup (wuClassOfDuality X d eval hFin hPD k) y)) =
      eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.sub_add_cancel hk)
        (topSq X (d - k) k y)) := by
  rw [wuClassOfDuality, dif_pos hk]
  change (poincareDualEquiv X d eval hFin hPD hk
    ((poincareDualEquiv X d eval hFin hPD hk).symm
      ((eval.comp (SingularCohomology.cohomologyCast X (ZMod 2)
        (Nat.sub_add_cancel hk)).toLinearMap).comp (topSq X (d - k) k)))) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Uniqueness of Wu classes: any `u ∈ H^k(X; 𝔽₂)` (`k ≤ d`) satisfying the Wu duality identity
equals `wuClassOfDuality X d eval hFin hPD k`. -/
theorem wuClassOfDuality_unique (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : k ≤ d) {u : (mod2SingularCohomology k).obj (op X)}
    (hu : ∀ y : (mod2SingularCohomology (d - k)).obj (op X),
      eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup u y)) =
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.sub_add_cancel hk)
          (topSq X (d - k) k y))) :
    u = wuClassOfDuality X d eval hFin hPD k := by
  apply (poincareDualEquiv X d eval hFin hPD hk).injective
  ext y
  rw [poincareDualEquiv_apply, poincareDualEquiv_apply, hu y,
    wuClassOfDuality_spec X d eval hFin hPD hk y]

/-- `v_0 = 1 ∈ H^0(X; 𝔽₂)`. -/
theorem wuClassOfDuality_zero (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0) :
    wuClassOfDuality X d eval hFin hPD 0 = SingularCohomology.cohomologyOne X (ZMod 2) := by
  symm
  refine wuClassOfDuality_unique X d eval hFin hPD (Nat.zero_le d) fun y => ?_
  have hL : SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le (Nat.zero_le d))
      (SingularCohomology.cup (SingularCohomology.cohomologyOne X (ZMod 2)) y) = y :=
    SingularCohomology.cup_one_left y
  have hR : SingularCohomology.cohomologyCast X (ZMod 2) (Nat.sub_add_cancel (Nat.zero_le d))
      (topSq X (d - 0) 0 y) = y := by
    rw [topSq_zero]
    rfl
  rw [hL, hR]

/-- Wu vanishing above half-dimension: `v_k = 0` whenever `2 * k > d`. -/
theorem wuClassOfDuality_of_two_mul_gt (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : d < 2 * k) :
    wuClassOfDuality X d eval hFin hPD k = 0 := by
  by_cases hkd : k ≤ d
  · symm
    refine wuClassOfDuality_unique X d eval hFin hPD hkd fun y => ?_
    have hcup : SingularCohomology.cup (0 : (mod2SingularCohomology k).obj (op X)) y = 0 := by
      simp only [SingularCohomology.cup, map_zero, LinearMap.zero_apply]
    rw [hcup, topSq_of_gt X (by omega : d - k < k), map_zero, map_zero, map_zero, map_zero]
  · rw [wuClassOfDuality, dif_neg hkd]

/-- The `n`-th Stiefel–Whitney class `w_n ∈ H^n(X; 𝔽₂)` defined via Wu's formula
`w_n = ∑_{i = 0}^n Sq^i (v_{n - i})`. -/
noncomputable def swClassOfDuality (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (n : ℕ) : (mod2SingularCohomology n).obj (op X) :=
  ∑ i : Fin (n + 1),
    SingularCohomology.cohomologyCast X (ZMod 2)
      (by have := i.isLt; omega : (n - i.val) + i.val = n)
      (topSq X (n - i.val) i.val (wuClassOfDuality X d eval hFin hPD (n - i.val)))

/-- Stiefel–Whitney number `⟨∏_{i ∈ I} w_i, [X]⟩ ∈ 𝔽₂` associated to a list of degrees `I`. -/
noncomputable def swNumberOfDuality (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) : ZMod 2 :=
  evalDegree X d eval
    (I.map (fun i =>
      DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) i
        (swClassOfDuality X d eval hFin hPD i))).prod

/-! ### 4. `PoincareSteenrodManifold` Engine -/

/-- Package any space `X : TopCat.{0}` equipped with a degree-`d` mod-2 Poincaré duality
evaluation `eval`, vanishing above degree `d`, and finite-dimensional cohomology into a
`WuAdemCobordism.PoincareSteenrodManifold d`. -/
noncomputable def poincareSteenrodManifoldOfDuality (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hVan : ∀ k, d < k → Subsingleton ((mod2SingularCohomology k).obj (op X)))
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0) :
    PoincareSteenrodManifold d where
  A := Mod2CohomologyRing X
  commRing := inferInstance
  algebra := inferInstance
  homog := Mod2CohomologyRing.homog X
  one_mem_homog := Mod2CohomologyRing.one_mem_homog X
  mul_mem_homog := Mod2CohomologyRing.mul_mem_homog
  homog_eq_zero_of_gt := fun hk hx => homog_eq_zero_of_subsingleton (hVan _ hk) _ hx
  evalTop := evalDegree X d eval
  evalTop_eq_zero_of_ne := fun hk hx => evalDegree_eq_zero_of_ne eval hk hx
  poincare_nondeg := by
    intro k x hx hzero
    by_cases hgt : d < k
    · exact homog_eq_zero_of_subsingleton (hVan k hgt) x hx
    · have hk : k ≤ d := Nat.le_of_not_lt hgt
      rcases hx with ⟨a, rfl⟩
      rw [DirectSum.lof_eq_of]
      have ha : a = 0 := by
        refine hPD k hk a fun b => ?_
        have hstep := hzero
          (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) (d - k) b)
          (of_mem_homog X (d - k) b)
        rw [DirectSum.lof_eq_of, of_mul_of,
          ← of_cohomologyCast X (Nat.add_sub_of_le hk), evalDegree_of_self] at hstep
        exact hstep
      rw [ha, map_zero]
  Sq := ringSq X
  sq_mem_homog := ringSq_mem_homog
  sq_zero := ringSq_zero X
  sq_self := ringSq_self
  sq_gt := fun h hx => ringSq_gt h hx
  cartan := ringSq_cartan X
  adem_1_1 := ringSq_adem_1_1 X
  adem_1_2 := ringSq_adem_1_2 X
  adem_2_2 := ringSq_adem_2_2 X
  v := fun k =>
    DirectSum.of (fun n => (mod2SingularCohomology n).obj (op X)) k
      (wuClassOfDuality X d eval hFin hPD k)
  v_zero := by
    rw [wuClassOfDuality_zero]
    rfl
  v_mem_homog := fun k => of_mem_homog X k _
  wu_duality := by
    intro k x hk hx
    rcases hx with ⟨y, rfl⟩
    rw [DirectSum.lof_eq_of, ringSq_of, of_mul_of,
      ← of_cohomologyCast X (Nat.sub_add_cancel hk),
      ← of_cohomologyCast X (Nat.add_sub_of_le hk),
      evalDegree_of_self, evalDegree_of_self]
    exact (wuClassOfDuality_spec X d eval hFin hPD hk y).symm

/-- The Stiefel–Whitney classes of `poincareSteenrodManifoldOfDuality` agree with the
homogeneous lifts of `swClassOfDuality`. -/
theorem poincareSteenrodManifoldOfDuality_w (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hVan : ∀ k, d < k → Subsingleton ((mod2SingularCohomology k).obj (op X)))
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (n : ℕ) :
    (poincareSteenrodManifoldOfDuality X d eval hVan hFin hPD).w n =
      DirectSum.of (fun m => (mod2SingularCohomology m).obj (op X)) n
        (swClassOfDuality X d eval hFin hPD n) := by
  change ∑ i ∈ Finset.range (n + 1),
      ringSq X i
        (DirectSum.of (fun m => (mod2SingularCohomology m).obj (op X)) (n - i)
          (wuClassOfDuality X d eval hFin hPD (n - i))) = _
  rw [← Fin.sum_univ_eq_sum_range, swClassOfDuality, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ringSq_of, of_cohomologyCast]

/-- `swNumberOfDuality` equals `evalTop (∏_{i ∈ I} w_i)` inside
`poincareSteenrodManifoldOfDuality`. -/
theorem swNumberOfDuality_eq_evalTop_prod (X : TopCat.{0}) (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2)
    (hVan : ∀ k, d < k → Subsingleton ((mod2SingularCohomology k).obj (op X)))
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) :
    swNumberOfDuality X d eval hFin hPD I =
      (poincareSteenrodManifoldOfDuality X d eval hVan hFin hPD).evalTop
        (I.map (poincareSteenrodManifoldOfDuality X d eval hVan hFin hPD).w).prod := by
  rw [swNumberOfDuality]
  have hw :
      (fun i => DirectSum.of (fun m => (mod2SingularCohomology m).obj (op X)) i
        (swClassOfDuality X d eval hFin hPD i)) =
      (poincareSteenrodManifoldOfDuality X d eval hVan hFin hPD).w :=
    funext fun i => (poincareSteenrodManifoldOfDuality_w X d eval hVan hFin hPD i).symm
  rw [hw]
  rfl

/-! ### 5. Non-Vacuous Sanity Check on the 0-Manifold `TopCat.of PUnit.{1}` -/

private noncomputable def punitEval :
    (mod2SingularCohomology 0).obj (op (TopCat.of PUnit.{1})) →ₗ[ZMod 2] ZMod 2 :=
  mod2CohomologyPUnitZeroEquiv.toLinearMap

private lemma punit_vanishing :
    ∀ k, 0 < k → Subsingleton ((mod2SingularCohomology k).obj (op (TopCat.of PUnit.{1}))) := by
  intro k hk
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ m => exact mod2CohomologyPUnit_subsingleton m

private lemma punit_finite :
    ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of PUnit.{1}))) := by
  intro k
  cases k with
  | zero => exact Module.Finite.equiv mod2CohomologyPUnitZeroEquiv.symm
  | succ m =>
    have : Subsingleton ((mod2SingularCohomology (m + 1)).obj (op (TopCat.of PUnit.{1}))) :=
      mod2CohomologyPUnit_subsingleton m
    exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩

private lemma punit_pd :
    ∀ (k : ℕ) (hk : k ≤ 0)
      (x : (mod2SingularCohomology k).obj (op (TopCat.of PUnit.{1}))),
      (∀ y : (mod2SingularCohomology (0 - k)).obj (op (TopCat.of PUnit.{1})),
        punitEval (SingularCohomology.cohomologyCast (TopCat.of PUnit.{1}) (ZMod 2)
          (Nat.add_sub_of_le hk) (SingularCohomology.cup x y)) = 0) → x = 0 := by
  intro k hk x hx
  cases k with
  | zero =>
    have h1 := hx (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2))
    rw [SingularCohomology.cup_one_right] at h1
    exact mod2CohomologyPUnitZeroEquiv.injective (by simpa [punitEval] using h1)
  | succ m => exact (Nat.not_succ_le_zero m hk).elim

private lemma punitEval_cohomologyOne :
    punitEval (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2)) = 1 := by
  have hne : SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2) ≠ 0 := by
    intro h0
    let f : TopCat.of Bool ⟶ TopCat.of PUnit.{1} :=
      TopCat.ofHom (ContinuousMap.const (TopCat.of Bool) PUnit.unit)
    have hpull := pullback_cohomologyOne f
    rw [h0, map_zero] at hpull
    exact boolIdem_nontrivial.1 hpull.symm
  have hne2 : punitEval (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2)) ≠ 0 := by
    intro h0
    apply hne
    exact mod2CohomologyPUnitZeroEquiv.injective (by simpa [punitEval] using h0)
  have hz2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact hz2 _ hne2

/-- Concrete `PoincareSteenrodManifold 0` instance for the 0-dimensional manifold `PUnit`. -/
noncomputable def punitPoincareSteenrodManifold : PoincareSteenrodManifold 0 :=
  poincareSteenrodManifoldOfDuality (TopCat.of PUnit.{1}) 0
    punitEval punit_vanishing punit_finite punit_pd

/-- Non-vacuous sanity check on the point `TopCat.of PUnit.{1}` (`d = 0`):
`v 0 = 1`, `w 0 = 1`, and the empty Stiefel–Whitney number evaluates to `1 ∈ 𝔽₂`. -/
theorem punit_poincareSteenrodManifold_sanity :
    punitPoincareSteenrodManifold.v 0 = 1 ∧
    punitPoincareSteenrodManifold.w 0 = 1 ∧
    swNumberOfDuality (TopCat.of PUnit.{1}) 0 punitEval punit_finite punit_pd [] = 1 := by
  refine ⟨punitPoincareSteenrodManifold.v_zero, punitPoincareSteenrodManifold.w_zero, ?_⟩
  rw [swNumberOfDuality, List.map_nil, List.prod_nil]
  change evalDegree (TopCat.of PUnit.{1}) 0 punitEval
    (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of PUnit.{1}))) 0
      (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2))) = 1
  rw [evalDegree_of_self]
  exact punitEval_cohomologyOne

end SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore
