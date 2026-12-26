/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SimplicialAdemRelations
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CohomologyRing
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAlgebraCore

/-!
# Full Topological Adem Relations on `Mod2CohomologyRing`

Lifts the full simplicial Adem relations (`SimplicialAdemRelations.simplicial_steenrod_adem_relation`)
onto Mathlib's mod-2 singular cohomology (`mod2SingularCohomology`) and the graded mod-2
cohomology ring (`Mod2CohomologyRing X`), equipping `H^*(X; 𝔽₂)` with a natural left action
of the full mod-2 Steenrod algebra `SteenrodAlgebra`.

## Main Definitions and Theorems

1. **Degree-level topological Adem relations (`topSq_adem_relation`):**
   for every `X : TopCat.{0}`, `n, a, b : ℕ` with `0 < a < 2 * b`, and
   `x ∈ (mod2SingularCohomology n).obj (op X)`,
   `Sq^a (Sq^b x) = ∑_{c = 0}^{⌊a/2⌋} C(b - c - 1, a - 2c) • Sq^{a + b - c} (Sq^c x)`.
2. **Ring-level topological Adem relations (`topological_steenrod_adem_relation`):**
   the ungraded identity on `Mod2CohomologyRing X` for arbitrary (not necessarily homogeneous)
   classes `x : Mod2CohomologyRing X`.
3. **Full `SteenrodAlgebra` action (`steenrodActionAlgHom`, `mod2CohomologyRingSteenrodModule`):**
   the canonical `𝔽₂`-algebra homomorphism `𝒜 →ₐ[ZMod 2] End_{𝔽₂}(H^*(X; 𝔽₂))` sending
   `sqGen k ↦ ringSq X k`, together with naturality under continuous maps
   (`pullbackAlgHom_steenrodAction`).
4. **Explicit specializations and non-vacuous sanity checks:**
   explicit relations `Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`, `Sq² Sq² = Sq³ Sq¹`,
   `Sq² Sq³ = Sq⁵ + Sq⁴ Sq¹`, `Sq³ Sq³ = Sq⁵ Sq¹`, `Sq³ Sq⁴ = Sq⁷`, the Cartan power
   formula `ringSq_pow_of_homog_one`, and concrete non-vacuous checks on
   `TopCat.of (RealProjManifold 2)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open CategoryTheory Opposite
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open scoped BigOperators

/-! ## 1. Full Topological Adem Relations -/

/-- **Topological Adem Relations** on Mathlib's degree-`n` mod-2 singular cohomology
`(mod2SingularCohomology n).obj (op X)` for every topological space `X : TopCat.{0}`. -/
theorem topSq_adem_relation (X : TopCat.{0}) (n a b : ℕ) (ha : 0 < a) (hab : a < 2 * b)
    (x : (mod2SingularCohomology n).obj (op X)) :
    topSq X (n + b) a (topSq X n b x) =
      ∑ c : Fin (a / 2 + 1),
        (Nat.choose (b - c.val - 1) (a - 2 * c.val) : ZMod 2) •
          SingularCohomology.cohomologyCast X (ZMod 2)
            (by have := c.isLt; omega : (n + c.val) + (a + b - c.val) = (n + b) + a)
            (topSq X (n + c.val) (a + b - c.val) (topSq X n c.val x)) := by
  simp only [topSq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [simplicial_steenrod_adem_relation (singularFaceComplex X) n a b ha hab
    ((singularCohomologyEquiv X n).symm x), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, singularCohomologyEquiv_cast]

/-- **Full Topological Adem Relations** on `Mod2CohomologyRing X` for every topological
space `X : TopCat.{0}`, all `0 < a < 2 * b`, and every (not necessarily homogeneous) class
`x : Mod2CohomologyRing X`. -/
theorem topological_steenrod_adem_relation (X : TopCat.{0}) (a b : ℕ) (ha : 0 < a)
    (hab : a < 2 * b) (x : Mod2CohomologyRing X) :
    ringSq X a (ringSq X b x) =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
          ringSq X (a + b - c) (ringSq X c x) := by
  refine DirectSum.induction_on x
    (by simp only [map_zero, smul_zero, Finset.sum_const_zero])
    (fun n y => ?_)
    (fun u v hu hv => by simp only [map_add, smul_add, Finset.sum_add_distrib, hu, hv])
  rw [ringSq_of, ringSq_of, topSq_adem_relation X n a b ha hab y, map_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← DirectSum.lof_eq_of (ZMod 2), map_smul, DirectSum.lof_eq_of, of_cohomologyCast,
    ringSq_of, ringSq_of]

/-! ## 2. Full Left `SteenrodAlgebra`-Module Structure on `Mod2CohomologyRing X` -/

/-- Canonical `𝔽₂`-algebra homomorphism `𝒜 →ₐ[ZMod 2] End_{𝔽₂}(H^*(X; 𝔽₂))` sending
`sqGen k ↦ ringSq X k`, equipping `Mod2CohomologyRing X` with a genuine left action of
the full mod-2 Steenrod algebra. -/
noncomputable def steenrodActionAlgHom (X : TopCat.{0}) :
    SteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (Mod2CohomologyRing X) :=
  steenrodLift (ringSq X)
    (LinearMap.ext (ringSq_zero X))
    (fun a b ha hab => LinearMap.ext fun x => by
      change ringSq X a (ringSq X b x) =
        (∑ c ∈ Finset.range (a / 2 + 1),
          (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) •
            (ringSq X (a + b - c) * ringSq X c)) x
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, Module.End.mul_apply]
      exact topological_steenrod_adem_relation X a b ha hab x)

@[simp]
theorem steenrodActionAlgHom_sqGen (X : TopCat.{0}) (k : ℕ) :
    steenrodActionAlgHom X (sqGen k) = ringSq X k :=
  steenrodLift_sqGen _ _ _ k

/-- Left `SteenrodAlgebra`-module structure on `Mod2CohomologyRing X`. -/
@[instance_reducible]
noncomputable def mod2CohomologyRingSteenrodModule (X : TopCat.{0}) :
    Module SteenrodAlgebra (Mod2CohomologyRing X) :=
  Module.compHom (Mod2CohomologyRing X) (steenrodActionAlgHom X).toRingHom

/-- Naturality of the full `SteenrodAlgebra` action under continuous maps `f : X ⟶ Y`:
`f^*(α · y) = α · (f^* y)` for all `α ∈ 𝒜` and `y ∈ H^*(Y; 𝔽₂)`. -/
theorem pullbackAlgHom_steenrodAction {X Y : TopCat.{0}} (f : X ⟶ Y) (α : SteenrodAlgebra)
    (y : Mod2CohomologyRing Y) :
    pullbackAlgHom f (steenrodActionAlgHom Y α y) =
      steenrodActionAlgHom X α (pullbackAlgHom f y) := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel α
  induction u using FreeAlgebra.induction generalizing y with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
      Module.End.one_apply]
  | grade1 n =>
    change pullbackAlgHom f (steenrodActionAlgHom Y (sqGen n) y) =
      steenrodActionAlgHom X (sqGen n) (pullbackAlgHom f y)
    simp only [steenrodActionAlgHom_sqGen]
    exact pullbackAlgHom_ringSq f n y
  | add u v ihu ihv =>
    have hadd : RingQuot.mkAlgHom (ZMod 2) SteenrodRel (u + v) =
        RingQuot.mkAlgHom (ZMod 2) SteenrodRel u + RingQuot.mkAlgHom (ZMod 2) SteenrodRel v :=
      map_add _ u v
    rw [hadd]
    simp only [map_add, LinearMap.add_apply, ihu, ihv]
  | mul u v ihu ihv =>
    have hmul : RingQuot.mkAlgHom (ZMod 2) SteenrodRel (u * v) =
        RingQuot.mkAlgHom (ZMod 2) SteenrodRel u * RingQuot.mkAlgHom (ZMod 2) SteenrodRel v :=
      map_mul _ u v
    rw [hmul]
    simp only [map_mul, Module.End.mul_apply, ihu, ihv]

/-! ## 3. Explicit Adem Specializations and Concrete Non-Vacuous Sanity Checks -/

theorem ringSq_one_one (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 1 (ringSq X 1 x) = 0 := by
  have h := topological_steenrod_adem_relation X 1 1 (by omega) (by omega) x
  simpa using h

theorem ringSq_one_two (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 1 (ringSq X 2 x) = ringSq X 3 x := by
  have h := topological_steenrod_adem_relation X 1 2 (by omega) (by omega) x
  simpa [ringSq_zero] using h

theorem ringSq_two_two (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 2 (ringSq X 2 x) = ringSq X 3 (ringSq X 1 x) := by
  have h := topological_steenrod_adem_relation X 2 2 (by omega) (by omega) x
  simp only [show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    show Nat.choose 1 2 = 0 by decide, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one,
    zero_smul, one_smul] at h
  exact h

theorem ringSq_two_three (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 2 (ringSq X 3 x) = ringSq X 5 x + ringSq X 4 (ringSq X 1 x) := by
  have h := topological_steenrod_adem_relation X 2 3 (by omega) (by omega) x
  simp only [show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    show Nat.choose 2 2 = 1 by decide, Nat.choose_zero_right, Nat.cast_one, one_smul,
    ringSq_zero] at h
  exact h

theorem ringSq_three_three (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 3 (ringSq X 3 x) = ringSq X 5 (ringSq X 1 x) := by
  have h := topological_steenrod_adem_relation X 3 3 (by omega) (by omega) x
  simp only [show 3 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    show Nat.choose 2 3 = 0 by decide, show Nat.choose 1 1 = 1 by decide,
    Nat.cast_zero, Nat.cast_one, zero_smul, one_smul] at h
  exact h

theorem ringSq_three_four (X : TopCat.{0}) (x : Mod2CohomologyRing X) :
    ringSq X 3 (ringSq X 4 x) = ringSq X 7 x := by
  have h := topological_steenrod_adem_relation X 3 4 (by omega) (by omega) x
  simp only [show 3 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    show Nat.choose 3 3 = 1 by decide, show ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 by decide,
    Nat.cast_one, zero_smul, one_smul, add_zero, ringSq_zero] at h
  exact h

/-- Cartan power formula on any degree-1 cohomology class `x ∈ homog X 1`:
`Sq^k (x^t) = C(t, k) • x^{t + k}`. -/
theorem ringSq_pow_of_homog_one {X : TopCat.{0}} {x : Mod2CohomologyRing X}
    (hx : x ∈ homog X 1) :
    ∀ t k : ℕ, ringSq X k (x ^ t) = (Nat.choose t k : ZMod 2) • x ^ (t + k) := by
  intro t
  induction t with
  | zero =>
    intro k
    cases k with
    | zero => simp [ringSq_zero]
    | succ k =>
      rw [pow_zero, ringSq_gt (Nat.succ_pos k) (one_mem_homog X),
        Nat.choose_zero_succ, Nat.cast_zero, zero_smul]
  | succ t ih =>
    intro k
    rw [pow_succ, ringSq_cartan]
    cases k with
    | zero => simp [ringSq_zero, pow_succ]
    | succ k =>
      have hterm : ∀ i ∈ Finset.range (k + 2),
          ringSq X i (x ^ t) * ringSq X (k + 1 - i) x =
            if i = k then (Nat.choose t k : ZMod 2) • x ^ (t + 1 + (k + 1))
            else if i = k + 1 then (Nat.choose t (k + 1) : ZMod 2) • x ^ (t + 1 + (k + 1))
            else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hik : i = k
        · rw [hik, if_pos rfl, show k + 1 - k = 1 by omega, ringSq_self hx, ih k, smul_mul_assoc,
            ← pow_add, show t + k + 2 = t + 1 + (k + 1) by omega]
        · by_cases hik1 : i = k + 1
          · rw [hik1, if_neg (by omega : k + 1 ≠ k), if_pos rfl, Nat.sub_self, ringSq_zero,
              ih (k + 1), smul_mul_assoc, ← pow_succ, show t + (k + 1) + 1 = t + 1 + (k + 1) by omega]
          · rw [if_neg hik, if_neg hik1, ringSq_gt (by omega : 1 < k + 1 - i) hx, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest :
          ∑ i ∈ Finset.range k,
            (if i = k then (Nat.choose t k : ZMod 2) • x ^ (t + 1 + (k + 1))
             else if i = k + 1 then (Nat.choose t (k + 1) : ZMod 2) • x ^ (t + 1 + (k + 1))
             else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi
          rw [if_neg (by omega), if_neg (by omega)]
      rw [hrest, zero_add, if_pos rfl, if_neg (by omega : k + 1 ≠ k), if_pos rfl,
        ← add_smul, ← Nat.cast_add, ← Nat.choose_succ_succ]

/-- Concrete non-vacuous sanity check on `TopCat.of (RealProjManifold 2)`:
`Sq¹ x = x² ≠ 0`, `steenrodActionAlgHom` acts faithfully on generators, and the Adem
relations `Sq¹ Sq² = Sq³`, `Sq² Sq² = Sq³ Sq¹`, `Sq² Sq³ = Sq⁵ + Sq⁴ Sq¹`, and
`Sq³ Sq⁴ = Sq⁷` hold on `rp2RingX`. -/
theorem topological_adem_rp2_sanity :
    let X := TopCat.of (Generators.RealProjManifold 2)
    ringSq X 1 rp2RingX ≠ 0 ∧
    steenrodActionAlgHom X (sqGen 1) rp2RingX = rp2RingX ^ 2 ∧
    ringSq X 1 (ringSq X 2 rp2RingX) = ringSq X 3 rp2RingX ∧
    ringSq X 2 (ringSq X 2 rp2RingX) = ringSq X 3 (ringSq X 1 rp2RingX) ∧
    ringSq X 2 (ringSq X 3 rp2RingX) = ringSq X 5 rp2RingX + ringSq X 4 (ringSq X 1 rp2RingX) ∧
    ringSq X 3 (ringSq X 4 rp2RingX) = ringSq X 7 rp2RingX := by
  intro X
  refine ⟨rp2RingX_steenrod_sanity.2.1, ?_, ringSq_one_two X rp2RingX, ringSq_two_two X rp2RingX,
    ringSq_two_three X rp2RingX, ringSq_three_four X rp2RingX⟩
  rw [steenrodActionAlgHom_sqGen]
  exact rp2RingX_steenrod_sanity.1

end SymmetryPhysics.Topology.GeometricBordism
