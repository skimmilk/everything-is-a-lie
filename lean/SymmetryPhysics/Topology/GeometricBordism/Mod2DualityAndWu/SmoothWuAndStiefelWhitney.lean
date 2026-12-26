/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ClosedManifoldPoincareDuality
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SWModelBridge

/-!
# Unconditional Wu Classes, Wu-Formula Stiefel–Whitney Classes, and `PoincareSteenrodManifold` on Closed Manifolds

Wiring unconditional closed-manifold mod-2 Poincaré duality
(`ClosedManifoldPoincareDuality.closedManifold_poincare_duality_mod2`) into the
Poincaré–Steenrod–Wu engine (`SmoothWuAndStiefelWhitneyCore.poincareSteenrodManifoldOfDuality`),
this module constructs—for EVERY compact Hausdorff topological `d`-manifold `M`
(`[TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]`,
which automatically includes every closed smooth `d`-manifold `IsManifold (𝓡 d) ∞ M`,
`BoundarylessManifold (𝓡 d) M`):

1. **Fundamental-class evaluation (`manifoldEval`):**
   `manifoldEval d M : H^d(M; 𝔽₂) →ₗ[𝔽₂] 𝔽₂`, sending `x ↦ ⟨x, [M]⟩`, proved equal to
   `SWModelBridge.evalOfTopHomology M d (globalFundClass (manifoldOrientationSystem d M))`
   and nonzero whenever `M` is nonempty (`manifoldEval_ne_zero`).
2. **Unconditional Wu classes, Wu-formula Stiefel–Whitney classes, and Stiefel–Whitney numbers:**
   `wuClass d M k`, `swClass d M n`, and `swNumber d M I`, together with the characterizing Wu
   duality identity (`wuClass_spec`), uniqueness (`wuClass_unique`), degree-0 normalization
   (`wuClass_zero`), half-dimension vanishing (`wuClass_of_two_mul_gt`), and exact agreement with
   `PontryaginBordism.swNumber` (`swNumber_eq_pontryagin`).
   Note that `swClass d M n` and `swNumber d M I` are defined via the **Wu formula**
   `w_n = ∑_{i=0}^n Sq^i (v_{n - i})`; Wu's theorem equating these classes with the
   tangent-bundle Stiefel–Whitney classes `bundleSWClass (TM)` is proved in
   `WuTheoremTangentBundle.lean` (`wu_theorem_tangentBundle`).
3. **Unconditional `PoincareSteenrodManifold d` bridge (`smoothPoincareSteenrodManifold`):**
   packages every compact Hausdorff `d`-manifold `M` into `WuAdemCobordism.PoincareSteenrodManifold d`,
   yielding unconditional universal cobordism relations in dimensions `d = 1, 2, 3, 4, 5` for every
   closed manifold (`closedManifold_sw_dim1` through `closedManifold_sw_dim5`).
4. **Non-vacuous manifold witnesses:**
   - Smooth `ℝℙ²`: `swNumber 2 (RealProjManifold 2) [2] = 1` and
     `swNumber 2 (RealProjManifold 2) [1, 1] = 1`, plus `swVector2 = ![1, 1]`.
   - Smooth spheres `S^n`: `smoothSphere_poincareSteenrodManifold n` with
     `manifoldEval n (SmoothSphere n) ≠ 0` and vanishing Stiefel–Whitney numbers in dimensions `1, 3`.
   - The `0`-manifold `PUnit.{1}`: `swNumber 0 PUnit.{1} [] = 1`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney

noncomputable section

open CategoryTheory Opposite
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SWModelBridge
open SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.WuAdemCobordism
open scoped BigOperators

/-! ### 1. Fundamental-Class Evaluation and Unconditional Duality Hypotheses -/

/-- Degree-`d` mod-2 fundamental-class evaluation functional `x ↦ ⟨x, [M]⟩` on Mathlib's singular
cohomology `H^d(M; 𝔽₂)` for any compact Hausdorff `d`-manifold `M`. -/
def manifoldEval (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    (mod2SingularCohomology d).obj (op (TopCat.of M)) →ₗ[ZMod 2] ZMod 2 where
  toFun x := singularKroneckerEval M d x (manifoldFundamentalClass d M)
  map_add' x y := by
    simp only [singularKroneckerEval, map_add, LinearMap.add_apply]
  map_smul' r x := by
    simp only [singularKroneckerEval, map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp]
theorem manifoldEval_apply (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    (x : (mod2SingularCohomology d).obj (op (TopCat.of M))) :
    manifoldEval d M x = singularKroneckerEval M d x (manifoldFundamentalClass d M) :=
  rfl

/-- `manifoldEval d M` coincides identically with `SWModelBridge.evalOfTopHomology` evaluated on
`globalFundClass (manifoldOrientationSystem d M)`. -/
theorem manifoldEval_eq_evalOfTopHomology (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    manifoldEval d M =
      evalOfTopHomology M d (globalFundClass (manifoldOrientationSystem d M)) := by
  ext x
  simp only [manifoldEval_apply, singularKroneckerEval, evalOfTopHomology_apply]
  rw [← topHomologyEquivMod2_globalFundClass M, LinearEquiv.symm_apply_apply]

/-- On every nonempty compact Hausdorff `d`-manifold `M`, the fundamental-class evaluation
functional `manifoldEval d M` is nonzero. -/
theorem manifoldEval_ne_zero (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] [Nonempty M] :
    manifoldEval d M ≠ 0 := by
  rw [manifoldEval_eq_evalOfTopHomology]
  refine evalOfTopHomology_ne_zero M d fun h0 =>
    manifoldFundamentalClass_ne_zero (d := d) (M := M) ?_
  rw [← topHomologyEquivMod2_globalFundClass M, h0, map_zero]

/-- Mod-2 singular cohomology of a compact Hausdorff `d`-manifold vanishes strictly above
dimension `d`. -/
theorem manifold_cohomology_vanish_gt (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (k : ℕ) (hk : d < k) :
    Subsingleton ((mod2SingularCohomology k).obj (op (TopCat.of M))) :=
  (PoincareDuality.topCohomologyEquivSingular M k).toEquiv.subsingleton_congr.mp
    (poincareDuality_above_dim (manifoldOrientationSystem d M)
      (fun m => manifold_dualityMap_bijective M isOpen_univ m) hk)

/-- Every mod-2 singular cohomology group of a compact Hausdorff `d`-manifold is
finite-dimensional over `𝔽₂`. -/
theorem manifold_cohomology_finite_singular (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (k : ℕ) :
    Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of M))) :=
  (closedManifold_poincare_duality_mod2 d M).1 k

/-- Cup-product pairing against `manifoldEval d M` is nondegenerate in every degree `k ≤ d`. -/
theorem manifold_poincare_nondeg (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    (k : ℕ) (hk : k ≤ d)
    (x : (mod2SingularCohomology k).obj (op (TopCat.of M))) :
    (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of M)),
      manifoldEval d M
        (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0 :=
  (closedManifold_poincare_duality_mod2 d M).2.2 k hk x

/-! ### 2. Unconditional Wu Classes, Wu-Formula Stiefel–Whitney Classes, and Numbers -/

/-- Unconditional `k`-th Wu class `v_k(M) ∈ H^k(M; 𝔽₂)` of a compact Hausdorff `d`-manifold `M`,
characterized by `⟨v_k ⌣ y, [M]⟩ = ⟨Sq^k y, [M]⟩` for `k ≤ d` and `0` for `k > d`. -/
def wuClass (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (k : ℕ) :
    (mod2SingularCohomology k).obj (op (TopCat.of M)) :=
  wuClassOfDuality (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M) k

/-- Unconditional `n`-th Wu-formula Stiefel–Whitney class `w_n(M) ∈ H^n(M; 𝔽₂)` of a compact
Hausdorff `d`-manifold `M`, defined by `w_n = ∑_{i=0}^n Sq^i (v_{n - i})`. -/
def swClass (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (n : ℕ) :
    (mod2SingularCohomology n).obj (op (TopCat.of M)) :=
  swClassOfDuality (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M) n

/-- Unconditional Wu-formula Stiefel–Whitney number `⟨∏_{i ∈ I} w_i(M), [M]⟩ ∈ 𝔽₂` of a compact
Hausdorff `d`-manifold `M`. -/
def swNumber (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (I : List ℕ) : ZMod 2 :=
  swNumberOfDuality (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M) I

/-- Wu duality characterization: for `k ≤ d` and `y ∈ H^{d - k}(M; 𝔽₂)`,
`⟨v_k(M) ⌣ y, [M]⟩ = ⟨Sq^k y, [M]⟩`. -/
theorem wuClass_spec (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    {k : ℕ} (hk : k ≤ d)
    (y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of M))) :
    manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2)
        (Nat.add_sub_of_le hk) (SingularCohomology.cup (wuClass d M k) y)) =
      manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2)
        (Nat.sub_add_cancel hk) (topSq (TopCat.of M) (d - k) k y)) :=
  wuClassOfDuality_spec (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M) hk y

/-- Uniqueness of Wu classes: any class `u ∈ H^k(M; 𝔽₂)` (`k ≤ d`) satisfying Wu duality equals
`wuClass d M k`. -/
theorem wuClass_unique (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    {k : ℕ} (hk : k ≤ d) {u : (mod2SingularCohomology k).obj (op (TopCat.of M))}
    (hu : ∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of M)),
      manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2)
          (Nat.add_sub_of_le hk) (SingularCohomology.cup u y)) =
        manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2)
          (Nat.sub_add_cancel hk) (topSq (TopCat.of M) (d - k) k y))) :
    u = wuClass d M k :=
  wuClassOfDuality_unique (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M) hk hu

/-- Degree-0 normalization: `v_0(M) = 1 ∈ H^0(M; 𝔽₂)`. -/
theorem wuClass_zero (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    wuClass d M 0 = SingularCohomology.cohomologyOne (TopCat.of M) (ZMod 2) :=
  wuClassOfDuality_zero (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M)

/-- Half-dimension vanishing: `v_k(M) = 0` whenever `2 * k > d`. -/
theorem wuClass_of_two_mul_gt (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] {k : ℕ} (hk : d < 2 * k) :
    wuClass d M k = 0 :=
  wuClassOfDuality_of_two_mul_gt (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M) hk

private lemma wuClassOfDuality_congr_eval (X : TopCat.{0}) (d : ℕ)
    {eval₁ eval₂ : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2}
    (heq : eval₁ = eval₂)
    (hFin₁ hFin₂ : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD₁ : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval₁ (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (hPD₂ : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval₂ (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (k : ℕ) :
    wuClassOfDuality X d eval₁ hFin₁ hPD₁ k = wuClassOfDuality X d eval₂ hFin₂ hPD₂ k := by
  subst heq; rfl

private lemma swNumberOfDuality_congr_eval (X : TopCat.{0}) (d : ℕ)
    {eval₁ eval₂ : (mod2SingularCohomology d).obj (op X) →ₗ[ZMod 2] ZMod 2}
    (heq : eval₁ = eval₂)
    (hFin₁ hFin₂ : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op X)))
    (hPD₁ : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval₁ (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (hPD₂ : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op X)),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op X),
        eval₂ (SingularCohomology.cohomologyCast X (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) :
    swNumberOfDuality X d eval₁ hFin₁ hPD₁ I = swNumberOfDuality X d eval₂ hFin₂ hPD₂ I := by
  subst heq; rfl

/-- Exact agreement between `swNumber d M I` and the simplicial Stiefel–Whitney number
`PontryaginBordism.swNumber` evaluated on `globalFundClass (manifoldOrientationSystem d M)`. -/
theorem swNumber_eq_pontryagin (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    (I : List ℕ) (hI : I.sum = d) :
    PontryaginBordism.swNumber (topSSet M)
        (fun k => (PoincareDuality.topCohomologyEquivSingular M k).symm (wuClass d M k))
        (globalFundClass (manifoldOrientationSystem d M)) I hI =
      swNumber d M I := by
  have heq := manifoldEval_eq_evalOfTopHomology d M
  have hPD_eval : ∀ (k : ℕ) (hk : k ≤ d)
      (x : (mod2SingularCohomology k).obj (op (TopCat.of M))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of M)),
        evalOfTopHomology M d (globalFundClass (manifoldOrientationSystem d M))
          (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y)) = 0) → x = 0 := by
    rw [← heq]
    exact manifold_poincare_nondeg d M
  have hwu :
      (fun k => (PoincareDuality.topCohomologyEquivSingular M k).symm (wuClass d M k)) =
        wuFamilyOfDuality M d
          (evalOfTopHomology M d (globalFundClass (manifoldOrientationSystem d M)))
          (manifold_cohomology_finite_singular d M) hPD_eval :=
    funext fun k =>
      congrArg (PoincareDuality.topCohomologyEquivSingular M k).symm
        (wuClassOfDuality_congr_eval (TopCat.of M) d heq _ _ _ _ k)
  rw [hwu, swNumber_eq_swNumberOfDuality M d (globalFundClass (manifoldOrientationSystem d M))
    (manifold_cohomology_finite_singular d M) hPD_eval I hI]
  exact (swNumberOfDuality_congr_eval (TopCat.of M) d heq _ _ _ _ I).symm

/-! ### 3. Unconditional `PoincareSteenrodManifold d` Bridge and Universal Relations -/

/-- **Unconditional `PoincareSteenrodManifold d` instance for every closed manifold:**
packages any compact Hausdorff `d`-manifold `M` (including every closed smooth `d`-manifold) into
`WuAdemCobordism.PoincareSteenrodManifold d` with zero duality or finiteness hypotheses. -/
def smoothPoincareSteenrodManifold (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    PoincareSteenrodManifold d :=
  poincareSteenrodManifoldOfDuality (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_vanish_gt d M)
    (manifold_cohomology_finite_singular d M)
    (manifold_poincare_nondeg d M)

/-- The `n`-th Stiefel–Whitney class of `smoothPoincareSteenrodManifold d M` is the homogeneous
lift of `swClass d M n`. -/
theorem smoothPoincareSteenrodManifold_w (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (n : ℕ) :
    (smoothPoincareSteenrodManifold d M).w n =
      DirectSum.of (fun m => (mod2SingularCohomology m).obj (op (TopCat.of M))) n
        (swClass d M n) :=
  poincareSteenrodManifoldOfDuality_w (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_vanish_gt d M)
    (manifold_cohomology_finite_singular d M)
    (manifold_poincare_nondeg d M) n

/-- `swNumber d M I` equals `evalTop (∏_{i ∈ I} w_i)` inside `smoothPoincareSteenrodManifold d M`. -/
theorem swNumber_eq_evalTop_prod (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (I : List ℕ) :
    swNumber d M I =
      (smoothPoincareSteenrodManifold d M).evalTop
        (I.map (smoothPoincareSteenrodManifold d M).w).prod :=
  swNumberOfDuality_eq_evalTop_prod (TopCat.of M) d (manifoldEval d M)
    (manifold_cohomology_vanish_gt d M)
    (manifold_cohomology_finite_singular d M)
    (manifold_poincare_nondeg d M) I

/-- **Universal Dimension-1 Relation:** every closed `1`-manifold satisfies `w₁[M¹] = 0`. -/
theorem closedManifold_sw_dim1 (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [CompactSpace M] :
    swNumber 1 M [1] = 0 := by
  rw [swNumber_eq_evalTop_prod]
  simpa using (smoothPoincareSteenrodManifold 1 M).sw_relations_dim1.2

/-- **Universal Dimension-2 Relation:** every closed `2`-manifold satisfies `w₁²[M²] = w₂[M²]`. -/
theorem closedManifold_sw_dim2 (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M] :
    swNumber 2 M [1, 1] = swNumber 2 M [2] := by
  rw [swNumber_eq_evalTop_prod, swNumber_eq_evalTop_prod]
  simpa [sq] using (smoothPoincareSteenrodManifold 2 M).sw_relations_dim2.2

/-- **Universal Dimension-3 Relations:** every closed `3`-manifold has all three degree-3
Stiefel–Whitney numbers equal to `0`: `w₃[M³] = 0`, `w₁ w₂[M³] = 0`, and `w₁³[M³] = 0`. -/
theorem closedManifold_sw_dim3 (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [CompactSpace M] :
    swNumber 3 M [3] = 0 ∧ swNumber 3 M [1, 2] = 0 ∧ swNumber 3 M [1, 1, 1] = 0 := by
  have h := (smoothPoincareSteenrodManifold 3 M).sw_relations_dim3
  refine ⟨?_, ?_, ?_⟩
  · rw [swNumber_eq_evalTop_prod]; simpa using h.1
  · rw [swNumber_eq_evalTop_prod]; simpa using h.2.1
  · rw [swNumber_eq_evalTop_prod]
    simpa [pow_succ, mul_assoc] using h.2.2

/-- **Universal Dimension-4 Relations:** every closed `4`-manifold satisfies all three universal
Wu–Adem relations: `w₁ w₃[M⁴] = 0`, `w₁² w₂[M⁴] = 0`, and
`(w₄ + w₂² + w₁⁴)[M⁴] = 0`. -/
theorem closedManifold_sw_dim4 (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [CompactSpace M] :
    swNumber 4 M [1, 3] = 0 ∧
    swNumber 4 M [1, 1, 2] = 0 ∧
    swNumber 4 M [4] + swNumber 4 M [2, 2] + swNumber 4 M [1, 1, 1, 1] = 0 := by
  let P := smoothPoincareSteenrodManifold 4 M
  have h := P.sw_relations_dim4
  refine ⟨?_, ?_, ?_⟩
  · rw [swNumber_eq_evalTop_prod]; simpa [P] using h.1
  · rw [swNumber_eq_evalTop_prod]
    simpa [P, sq, mul_assoc] using h.2.1
  · rw [swNumber_eq_evalTop_prod, swNumber_eq_evalTop_prod, swNumber_eq_evalTop_prod,
      ← map_add, ← map_add]
    have hEq :
        ([4].map P.w).prod + ([2, 2].map P.w).prod + ([1, 1, 1, 1].map P.w).prod =
          P.w 4 + P.w 2 ^ 2 + P.w 1 ^ 4 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
    change P.evalTop (([4].map P.w).prod + ([2, 2].map P.w).prod + ([1, 1, 1, 1].map P.w).prod) = 0
    rw [hEq]
    exact h.2.2

/-- **Universal Dimension-5 Relations:** every closed `5`-manifold has all six degree-5
Stiefel–Whitney numbers other than `w₂ w₃` equal to `0`. -/
theorem closedManifold_sw_dim5 (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 5)) M] [CompactSpace M] :
    swNumber 5 M [5] = 0 ∧
    swNumber 5 M [1, 4] = 0 ∧
    swNumber 5 M [1, 1, 3] = 0 ∧
    swNumber 5 M [1, 2, 2] = 0 ∧
    swNumber 5 M [1, 1, 1, 2] = 0 ∧
    swNumber 5 M [1, 1, 1, 1, 1] = 0 := by
  let P := smoothPoincareSteenrodManifold 5 M
  have h := P.sw_relations_dim5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [swNumber_eq_evalTop_prod]; simpa [P] using h.1
  · rw [swNumber_eq_evalTop_prod]; simpa [P] using h.2.1
  · rw [swNumber_eq_evalTop_prod]; simpa [P, sq, mul_assoc] using h.2.2.1
  · rw [swNumber_eq_evalTop_prod]; simpa [P, sq, mul_assoc] using h.2.2.2.1
  · rw [swNumber_eq_evalTop_prod]
    have hEq : ([1, 1, 1, 2].map P.w).prod = P.w 1 ^ 3 * P.w 2 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
    change P.evalTop ([1, 1, 1, 2].map P.w).prod = 0
    rw [hEq]; exact h.2.2.2.2.1
  · rw [swNumber_eq_evalTop_prod]
    have hEq : ([1, 1, 1, 1, 1].map P.w).prod = P.w 1 ^ 5 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
    change P.evalTop ([1, 1, 1, 1, 1].map P.w).prod = 0
    rw [hEq]; exact h.2.2.2.2.2

/-! ### 4. Non-Vacuous Witnesses: `RealProjManifold 2`, `SmoothSphere n`, and `PUnit.{1}` -/

/-- Unconditional Stiefel–Whitney numbers of smooth `ℝℙ²`: `w₂[ℝℙ²] = 1` and `w₁²[ℝℙ²] = 1`. -/
theorem realProj2_swNumber_values :
    swNumber 2 (RealProjManifold 2) [2] = 1 ∧
    swNumber 2 (RealProjManifold 2) [1, 1] = 1 := by
  have heval : manifoldEval 2 (RealProjManifold 2) ≠ 0 :=
    manifoldEval_ne_zero 2 (RealProjManifold 2)
  exact rp2_swNumberOfDuality_values (manifoldEval 2 (RealProjManifold 2)) heval

/-- The degree-2 Stiefel–Whitney vector of `smoothPoincareSteenrodManifold 2 (RealProjManifold 2)`
equals `![1, 1]`. -/
theorem realProj2_smoothPoincareSteenrodManifold_swVector2 :
    swVector2 (smoothPoincareSteenrodManifold 2 (RealProjManifold 2)) = ![1, 1] := by
  have hvals := realProj2_swNumber_values
  ext i
  fin_cases i
  · have h2 := hvals.1
    rw [swNumber_eq_evalTop_prod] at h2
    simpa [swVector2] using h2
  · have h11 := hvals.2
    rw [swNumber_eq_evalTop_prod] at h11
    simpa [swVector2, sq] using h11

/-- Unconditional `PoincareSteenrodManifold n` instance for the smooth `n`-sphere `S^n`. -/
def smoothSphere_poincareSteenrodManifold (n : ℕ) : PoincareSteenrodManifold n :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  smoothPoincareSteenrodManifold n (SmoothSphere n)

/-- Non-vanishing fundamental-class evaluation on every smooth sphere `S^n`. -/
theorem smoothSphere_manifoldEval_ne_zero (n : ℕ) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    manifoldEval n (SmoothSphere n) ≠ 0 :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  manifoldEval_ne_zero n (SmoothSphere n)

/-- Concrete universal vanishing on `S¹` and `S³`. -/
theorem smoothSphere_sw_dim1_and_dim3 :
    (haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    swNumber 1 (SmoothSphere 1) [1] = 0) ∧
    (haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    swNumber 3 (SmoothSphere 3) [3] = 0 ∧
      swNumber 3 (SmoothSphere 3) [1, 2] = 0 ∧
      swNumber 3 (SmoothSphere 3) [1, 1, 1] = 0) := by
  refine ⟨?_, ?_⟩
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    exact closedManifold_sw_dim1 (SmoothSphere 1)
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    exact closedManifold_sw_dim3 (SmoothSphere 3)

/-- Canonical homeomorphism `PUnit.{1} ≃ₜ ℝ^0`. -/
def punitHomeomorphEuclideanZero : PUnit.{1} ≃ₜ EuclideanSpace ℝ (Fin 0) where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Canonical `0`-manifold charted space structure on `PUnit.{1}`. -/
instance instChartedSpacePUnitZero : ChartedSpace (EuclideanSpace ℝ (Fin 0)) PUnit.{1} where
  atlas := {punitHomeomorphEuclideanZero.toOpenPartialHomeomorph}
  chartAt _ := punitHomeomorphEuclideanZero.toOpenPartialHomeomorph
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

/-- Non-vacuous `0`-manifold witness: the empty Stiefel–Whitney number of `PUnit.{1}` equals `1`. -/
theorem punit_swNumber_nil : swNumber 0 PUnit.{1} [] = 1 := by
  have heval : manifoldEval 0 PUnit.{1} ≠ 0 := manifoldEval_ne_zero 0 PUnit.{1}
  have hne : ∃ x : (mod2SingularCohomology 0).obj (op (TopCat.of PUnit.{1})),
      manifoldEval 0 PUnit.{1} x ≠ 0 := by
    by_contra h
    push Not at h
    exact heval (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hne
  let e := mod2CohomologyPUnitZeroEquiv
  have hone_ne : SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2) ≠ 0 := by
    intro h0
    apply hx
    have hcup : SingularCohomology.cohomologyCast (TopCat.of PUnit.{1}) (ZMod 2) (Nat.add_zero 0)
        (SingularCohomology.cup x (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2))) = x :=
      SingularCohomology.cup_one_right x
    rw [← hcup, h0]
    simp [SingularCohomology.cup, singularKroneckerEval]
  have he1 : e (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2)) = 1 := by
    have hne' : e (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2)) ≠ 0 := fun h0 =>
      hone_ne (e.injective (h0.trans (map_zero e).symm))
    generalize hval : e (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2)) = c at hne' ⊢
    fin_cases c
    · exact (hne' rfl).elim
    · rfl
  have hx_eq : x = SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2) := by
    have hx_ne : e x ≠ 0 := fun h0 => by
      have hx0 : x = 0 := e.injective (h0.trans (map_zero e).symm)
      rw [hx0, map_zero] at hx; exact hx rfl
    have hex1 : e x = 1 := by
      generalize hval : e x = c at hx_ne ⊢
      fin_cases c
      · exact (hx_ne rfl).elim
      · rfl
    exact e.injective (hex1.trans he1.symm)
  rw [hx_eq] at hx
  have heval1 : manifoldEval 0 PUnit.{1}
      (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2)) = 1 := by
    generalize hval : manifoldEval 0 PUnit.{1}
      (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2)) = c at hx ⊢
    fin_cases c
    · exact (hx rfl).elim
    · rfl
  rw [swNumber, swNumberOfDuality, List.map_nil, List.prod_nil]
  change evalDegree (TopCat.of PUnit.{1}) 0 (manifoldEval 0 PUnit.{1})
    (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of PUnit.{1}))) 0
      (SingularCohomology.cohomologyOne (TopCat.of PUnit.{1}) (ZMod 2))) = 1
  rw [evalDegree_of_self]
  exact heval1

end

end SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
