/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismDisjointUnion
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.HomologyModelBridge
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.RP2WuComputation

/-!
# Model Bridge Between Simplicial and Mathlib Mod-2 Stiefel–Whitney Classes

Using the canonical equivalence `PoincareDuality.topCohomologyEquivSingular` from
`HomologyModelBridge` between the simplicial mod-2 cohomology model
`Mod2CapProduct.Cohomology (topSSet X) k` (used in `PontryaginBordismCore`) and Mathlib's
`SingularCohomology.mod2SingularCohomology k` (used in `SmoothWuAndStiefelWhitneyCore` and
`RP2WuComputation`), this module proves that both definitions of Wu classes, Stiefel–Whitney
classes, and Stiefel–Whitney numbers agree identically.

## Main Definitions and Theorems

1. **Unit and Steenrod-square compatibility for `PoincareDuality.topCohomologyEquivSingular`:**
   `topCohomologyEquivSingular_one` and `topCohomologyEquivSingular_ssetSq` (complementing
   `PoincareDuality.topCohomologyEquivSingular_cast` and
   `PoincareDuality.topCohomologyEquivSingular_cup`).
2. **Kronecker evaluation bridge (`evalOfTopHomology`):**
   transports `Mod2CapProduct.homologyKronecker (topSSet X) d · μ` to Mathlib's cohomology and
   proves `evalOfTopHomology_ne_zero` for every nonzero `μ ∈ H_d(X; 𝔽₂)`.
3. **Agreement of Wu classes, Stiefel–Whitney classes, and Stiefel–Whitney numbers:**
   `isWuClass_of_wuClassOfDuality`, `swOfWu_eq_swClassOfDuality`, and
   `swNumber_eq_swNumberOfDuality`.
4. **Pontryagin vanishing for `swNumberOfDuality`:**
   `subspaceSubcomplexIso`, `swNumberOfDuality_vanish_of_lefschetz`, and
   `swNumberOfDuality_vanish_of_lefschetz_subspace`.
5. **Non-vacuous sanity check on `RealProjManifold 2`:**
   `rp2_exists_ne_zero_topHomology`, `rp2_swNumber_eq_one`, and
   `rp2_boundaryConnect_eq_zero_of_lefschetz`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SWModelBridge

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginBordism
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
open scoped BigOperators

/-! ### 1. Unit and Steenrod-Square Compatibility for `topCohomologyEquivSingular` -/

private lemma topCohomologyEquivSingular_eq_ssetBridge (X : Type) [TopologicalSpace X] (k : ℕ) :
    PoincareDuality.topCohomologyEquivSingular X k =
      (SteenrodCupI.ssetCohomologyEquiv (topSSet X) k).trans
        (SteenrodSSetBridge.singularCohomologyEquiv (TopCat.of X) k) := by
  ext x
  exact Quotient.inductionOn' x fun _ => rfl

/-- `PoincareDuality.topCohomologyEquivSingular` sends `Mod2CapProduct.cohomologyOne` to
`SingularCohomology.cohomologyOne`. -/
theorem topCohomologyEquivSingular_one (X : Type) [TopologicalSpace X] :
    PoincareDuality.topCohomologyEquivSingular X 0 (Mod2CapProduct.cohomologyOne (topSSet X)) =
      SingularCohomology.cohomologyOne (TopCat.of X) (ZMod 2) := by
  rw [topCohomologyEquivSingular_eq_ssetBridge]
  rfl

/-- `PoincareDuality.topCohomologyEquivSingular` intertwines `ssetSq` with
`SteenrodSSetBridge.topSq`. -/
theorem topCohomologyEquivSingular_ssetSq (X : Type) [TopologicalSpace X] (n k : ℕ)
    (x : Mod2CapProduct.Cohomology (topSSet X) n) :
    PoincareDuality.topCohomologyEquivSingular X (n + k) (ssetSq (topSSet X) n k x) =
      topSq (TopCat.of X) n k (PoincareDuality.topCohomologyEquivSingular X n x) := by
  simp only [topCohomologyEquivSingular_eq_ssetBridge, LinearEquiv.trans_apply, ssetSq, topSq,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]

/-! ### 2. Kronecker Evaluation Bridge and Non-Vanishing on Nonzero Homology -/

/-- Degree-`d` evaluation functional on Mathlib's mod-2 singular cohomology induced by a
simplicial homology class `μ : Mod2CapProduct.Homology (topSSet X) d`. -/
noncomputable def evalOfTopHomology (X : Type) [TopologicalSpace X] (d : ℕ)
    (μ : Mod2CapProduct.Homology (topSSet X) d) :
    (mod2SingularCohomology d).obj (op (TopCat.of X)) →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.flip (Mod2CapProduct.homologyKronecker (topSSet X) d) μ).comp
    (topCohomologyEquivSingular X d).symm.toLinearMap

@[simp]
lemma evalOfTopHomology_apply (X : Type) [TopologicalSpace X] (d : ℕ)
    (μ : Mod2CapProduct.Homology (topSSet X) d)
    (x : (mod2SingularCohomology d).obj (op (TopCat.of X))) :
    evalOfTopHomology X d μ x =
      Mod2CapProduct.homologyKronecker (topSSet X) d
        ((topCohomologyEquivSingular X d).symm x) μ :=
  rfl

@[simp]
lemma evalOfTopHomology_equiv (X : Type) [TopologicalSpace X] (d : ℕ)
    (μ : Mod2CapProduct.Homology (topSSet X) d)
    (x : Mod2CapProduct.Cohomology (topSSet X) d) :
    evalOfTopHomology X d μ (topCohomologyEquivSingular X d x) =
      Mod2CapProduct.homologyKronecker (topSSet X) d x μ := by
  simp [evalOfTopHomology]

/-- Over `ZMod 2`, every nonzero simplicial homology class `μ ∈ H_n(S; 𝔽₂)` pairs nontrivially
with some cohomology class `x ∈ H^n(S; 𝔽₂)`. -/
theorem homologyKronecker_ne_zero_of_ne_zero (S : SSet.{0}) (n : ℕ)
    {μ : Mod2CapProduct.Homology S n} (hμ : μ ≠ 0) :
    ∃ x : Mod2CapProduct.Cohomology S n, Mod2CapProduct.homologyKronecker S n x μ ≠ 0 := by
  let B := Module.Basis.ofVectorSpace (ZMod 2) (Mod2CapProduct.Homology S n)
  have hne : B.repr μ ≠ 0 := fun h => hμ (B.repr.injective (h.trans (map_zero B.repr).symm))
  obtain ⟨i, hi⟩ : ∃ i, B.repr μ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  let φ : Mod2CapProduct.Homology S n →ₗ[ZMod 2] ZMod 2 := B.coord i
  let ψ₀ : cycles S n →ₗ[ZMod 2] ZMod 2 := φ.comp (homologyMk S n)
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (cycles S n)
  let ψ : Mod2Chain S n →ₗ[ZMod 2] ZMod 2 := ψ₀.comp (Submodule.projectionOnto (cycles S n) K hK)
  let α : Mod2Cochain S n := fun σ => ψ (simplexChain S σ)
  have hψ : ∀ w : Mod2Chain S n, kronecker S n α w = ψ w := fun w => by
    refine Finsupp.induction_linear w (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun τ r => ?_
    have hsingle : Finsupp.single τ r = r • simplexChain S τ := by
      simp [simplexChain, Finsupp.smul_single]
    rw [hsingle, map_smul, map_smul, kronecker_simplexChain, smul_eq_mul, mul_comm]
  have hα : α ∈ cocycles S n := by
    change Mod2CapProduct.coboundary S n α = 0
    funext τ
    rw [← kronecker_simplexChain S (n + 1) (Mod2CapProduct.coboundary S n α) τ,
      kronecker_coboundary, hψ]
    let b : cycles S n := ⟨boundary S n (simplexChain S τ), by
      cases n with
      | zero => trivial
      | succ k => exact boundary_boundary S k (simplexChain S τ)⟩
    have hb_mem : b ∈ boundaries S n := ⟨simplexChain S τ, rfl⟩
    change ψ₀ (Submodule.projectionOnto (cycles S n) K hK b.1) = 0
    rw [Submodule.projectionOnto_apply_of_mem_left hK b.2]
    change φ (homologyMk S n b) = 0
    rw [homologyMk, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (boundaries S n)).mpr hb_mem, map_zero]
  refine ⟨cohomologyMk S n ⟨α, hα⟩, ?_⟩
  refine Quotient.inductionOn' μ (fun z hz => ?_) hi
  change kronecker S n α z.1 ≠ 0
  rw [hψ]
  change ψ₀ (Submodule.projectionOnto (cycles S n) K hK z.1) ≠ 0
  rw [Submodule.projectionOnto_apply_of_mem_left hK z.2]
  exact hz

/-- Every nonzero top-degree homology class `μ ∈ H_d(X; 𝔽₂)` induces a nonzero evaluation
functional `evalOfTopHomology X d μ ≠ 0` on Mathlib's `mod2SingularCohomology d`. -/
theorem evalOfTopHomology_ne_zero (X : Type) [TopologicalSpace X] (d : ℕ)
    {μ : Mod2CapProduct.Homology (topSSet X) d} (hμ : μ ≠ 0) :
    evalOfTopHomology X d μ ≠ 0 := by
  intro hzero
  obtain ⟨x, hx⟩ := homologyKronecker_ne_zero_of_ne_zero (topSSet X) d hμ
  apply hx
  rw [← evalOfTopHomology_equiv X d μ x, hzero, LinearMap.zero_apply]

/-! ### 3. Agreement of Wu Classes, Stiefel–Whitney Classes, and Stiefel–Whitney Numbers -/

/-- The Wu family in `Mod2CapProduct.Cohomology (topSSet X)` obtained by transporting
`SmoothWuAndStiefelWhitneyCore.wuClassOfDuality` along `(topCohomologyEquivSingular X k).symm`. -/
noncomputable abbrev wuFamilyOfDuality (X : Type) [TopologicalSpace X] (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op (TopCat.of X)) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of X))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of X))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of X)),
        eval (SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (k : ℕ) : Mod2CapProduct.Cohomology (topSSet X) k :=
  (topCohomologyEquivSingular X k).symm (wuClassOfDuality (TopCat.of X) d eval hFin hPD k)

/-- The transported `wuClassOfDuality` satisfies `PontryaginBordism.IsWuClass` in every degree
`k ≤ d`. -/
theorem isWuClass_of_wuClassOfDuality (X : Type) [TopologicalSpace X] (d : ℕ)
    (μ : Mod2CapProduct.Homology (topSSet X) d)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of X))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of X))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of X)),
        evalOfTopHomology X d μ
          (SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : k ≤ d) :
    PontryaginBordism.IsWuClass (topSSet X) hk μ
      (wuFamilyOfDuality X d (evalOfTopHomology X d μ) hFin hPD k) := by
  intro y
  rw [← evalOfTopHomology_equiv X d μ, ← evalOfTopHomology_equiv X d μ,
    topCohomologyEquivSingular_cast, topCohomologyEquivSingular_cast,
    topCohomologyEquivSingular_cup, topCohomologyEquivSingular_ssetSq,
    LinearEquiv.apply_symm_apply]
  exact wuClassOfDuality_spec (TopCat.of X) d (evalOfTopHomology X d μ) hFin hPD hk
    (topCohomologyEquivSingular X (d - k) y)

/-- Above dimension `d`, `wuFamilyOfDuality` vanishes. -/
theorem wuFamilyOfDuality_eq_zero_of_gt (X : Type) [TopologicalSpace X] (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op (TopCat.of X)) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of X))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of X))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of X)),
        eval (SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    {k : ℕ} (hk : d < k) :
    wuFamilyOfDuality X d eval hFin hPD k = 0 := by
  simp only [wuFamilyOfDuality, wuClassOfDuality, dif_neg (Nat.not_le.mpr hk), map_zero]

/-- **Agreement of Stiefel–Whitney classes:** under `topCohomologyEquivSingular`, the simplicial
Stiefel–Whitney class `PontryaginBordism.swOfWu` equals Mathlib's `swClassOfDuality`. -/
theorem swOfWu_eq_swClassOfDuality (X : Type) [TopologicalSpace X] (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op (TopCat.of X)) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of X))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of X))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of X)),
        eval (SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (n : ℕ) :
    topCohomologyEquivSingular X n
        (PontryaginBordism.swOfWu (topSSet X) (wuFamilyOfDuality X d eval hFin hPD) n) =
      swClassOfDuality (TopCat.of X) d eval hFin hPD n := by
  unfold PontryaginBordism.swOfWu swClassOfDuality
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [topCohomologyEquivSingular_cast, topCohomologyEquivSingular_ssetSq,
    LinearEquiv.apply_symm_apply]

/-- Agreement of Stiefel–Whitney products inside `Mod2CohomologyRing (TopCat.of X)`. -/
theorem of_swProdOfWu_eq_prod_swClassOfDuality (X : Type) [TopologicalSpace X] (d : ℕ)
    (eval : (mod2SingularCohomology d).obj (op (TopCat.of X)) →ₗ[ZMod 2] ZMod 2)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of X))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of X))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of X)),
        eval (SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) (Nat.add_sub_of_le hk)
          (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) :
    DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of X))) I.sum
        (topCohomologyEquivSingular X I.sum
          (PontryaginBordism.swProdOfWu (topSSet X) (wuFamilyOfDuality X d eval hFin hPD) I)) =
      (I.map (fun i =>
        DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of X))) i
          (swClassOfDuality (TopCat.of X) d eval hFin hPD i))).prod := by
  induction I with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    change DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of X))) 0
      (topCohomologyEquivSingular X 0 (Mod2CapProduct.cohomologyOne (topSSet X))) = 1
    rw [topCohomologyEquivSingular_one]
    rfl
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    change DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of X))) (k + ks.sum)
      (topCohomologyEquivSingular X (k + ks.sum)
        (Mod2CapProduct.cup (topSSet X)
          (PontryaginBordism.swOfWu (topSSet X) (wuFamilyOfDuality X d eval hFin hPD) k)
          (PontryaginBordism.swProdOfWu (topSSet X) (wuFamilyOfDuality X d eval hFin hPD) ks))) = _
    rw [topCohomologyEquivSingular_cup, ← of_mul_of, swOfWu_eq_swClassOfDuality]

/-- **Agreement of Stiefel–Whitney numbers:** for every partition `I` of `d`, the simplicial
Stiefel–Whitney number `PontryaginBordism.swNumber` equals Mathlib's `swNumberOfDuality`. -/
theorem swNumber_eq_swNumberOfDuality (X : Type) [TopologicalSpace X] (d : ℕ)
    (μ : Mod2CapProduct.Homology (topSSet X) d)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of X))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of X))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of X)),
        evalOfTopHomology X d μ
          (SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) (hI : I.sum = d) :
    PontryaginBordism.swNumber (topSSet X)
        (wuFamilyOfDuality X d (evalOfTopHomology X d μ) hFin hPD) μ I hI =
      swNumberOfDuality (TopCat.of X) d (evalOfTopHomology X d μ) hFin hPD I := by
  rw [swNumberOfDuality, ← of_swProdOfWu_eq_prod_swClassOfDuality,
    ← of_cohomologyCast (TopCat.of X) hI, evalDegree_of_self,
    ← topCohomologyEquivSingular_cast, evalOfTopHomology_equiv]
  rfl

/-! ### 4. Pontryagin Vanishing in Mathlib's `swNumberOfDuality` Language -/

private lemma cohomologyMap_comp_apply {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
    (n : ℕ) (x : Mod2CapProduct.Cohomology S₃ n) :
    cohomologyMap (f ≫ g) n x = cohomologyMap f n (cohomologyMap g n x) :=
  Quotient.inductionOn' x fun _ => rfl

private lemma cohomologyMap_id_apply (S : SSet.{0}) (n : ℕ) (x : Mod2CapProduct.Cohomology S n) :
    cohomologyMap (𝟙 S) n x = x :=
  Quotient.inductionOn' x fun _ => rfl

/-- Canonical simplicial-set isomorphism identifying the singular simplicial set of a subspace
`↥B ⊆ W` with the subcomplex `subspaceSubcomplex W B ⊆ topSSet W`. -/
noncomputable def subspaceSubcomplexIso (W : Type) [TopologicalSpace W] (B : Set W) :
    topSSet (↥B) ≅ (subspaceSubcomplex W B : SSet.{0}) where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ =>
        ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m σ, by
          rintro _ ⟨t, rfl⟩
          exact (((TopCat.of (↥B)).toSSetObjEquiv m σ) t).2⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun σ =>
        ((TopCat.of (↥B)).toSSetObjEquiv m).symm
          ⟨fun t => ⟨((TopCat.of W).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
            ((TopCat.of W).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ f => by
        ext σ
        apply ((TopCat.of (↥B)).toSSetObjEquiv _).injective
        refine ContinuousMap.ext fun t => Subtype.ext ?_
        change (((TopCat.of W).toSSetObjEquiv _ ((topSSet W).map f σ.1)) t) =
          (((TopCat.of (↥B)).toSSetObjEquiv _
            (((TopCat.of (↥B)).toSSetObjEquiv _).symm
              ⟨fun s => ⟨((TopCat.of W).toSSetObjEquiv _ σ.1) s, σ.2 ⟨s, rfl⟩⟩,
                ((TopCat.of W).toSSetObjEquiv _ σ.1).continuous.subtype_mk _⟩))
            (stdSimplex.map f.unop.toOrderHom t)).1
        rw [Equiv.apply_symm_apply]
        rfl }
  hom_inv_id := by
    ext m σ
    apply ((TopCat.of (↥B)).toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun t => Subtype.ext ?_
    change (((TopCat.of (↥B)).toSSetObjEquiv m
      (((TopCat.of (↥B)).toSSetObjEquiv m).symm _)) t).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  inv_hom_id := by
    ext m σ
    apply Subtype.ext
    apply ((TopCat.of W).toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun t => ?_
    rfl

/-- **Pontryagin's Theorem in Mathlib's `swNumberOfDuality` language:** whenever
`e : topSSet X ≅ (A : SSet.{0})` identifies `μX` with `∂_* μW` for a pair `(S, A, μW)`
satisfying Lefschetz right-nondegeneracy, every Stiefel–Whitney number
`swNumberOfDuality (TopCat.of X) d (evalOfTopHomology X d μX) hFin hPD I` vanishes. -/
theorem swNumberOfDuality_vanish_of_lefschetz (X : Type) [TopologicalSpace X]
    (S : SSet.{0}) (A : S.Subcomplex) (e : topSSet X ≅ (A : SSet.{0}))
    (d : ℕ) (μX : Mod2CapProduct.Homology (topSSet X) d)
    (μW : Mod2CapProduct.RelHomology S A (d + 1))
    (hμ : Mod2CapProduct.homologyMap e.hom d μX = Mod2CapProduct.boundaryConnect S A d μW)
    (hLD : PontryaginBordism.LefschetzRightNondeg S A d μW)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of X))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of X))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of X)),
        evalOfTopHomology X d μX
          (SingularCohomology.cohomologyCast (TopCat.of X) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) (hI : I.sum = d) :
    swNumberOfDuality (TopCat.of X) d (evalOfTopHomology X d μX) hFin hPD I = 0 := by
  let vX := wuFamilyOfDuality X d (evalOfTopHomology X d μX) hFin hPD
  let vA : ∀ k, Mod2CapProduct.Cohomology (A : SSet.{0}) k := fun k => cohomologyMap e.inv k (vX k)
  have hret : ∀ k, cohomologyMap e.hom k (vA k) = vX k := fun k => by
    rw [← cohomologyMap_comp_apply, e.hom_inv_id, cohomologyMap_id_apply]
  have hWuA : ∀ (k : ℕ) (hk : k ≤ d),
      PontryaginBordism.IsWuClass (A : SSet.{0}) hk (boundaryConnect S A d μW) (vA k) := by
    intro k hk y
    rw [← hμ, homologyKronecker_homologyMap, homologyKronecker_homologyMap,
      cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cup, hret k, cohomologyMap_ssetSq]
    exact isWuClass_of_wuClassOfDuality X d μX hFin hPD hk (cohomologyMap e.hom (d - k) y)
  have hvanA : ∀ k, d < k → vA k = 0 := fun k hk => by
    simp only [vA, vX, wuFamilyOfDuality_eq_zero_of_gt X d _ hFin hPD hk, map_zero]
  rw [← swNumber_eq_swNumberOfDuality X d μX hFin hPD I hI]
  change homologyKronecker (topSSet X) d
      (Mod2CapProduct.cohomologyCast (topSSet X) hI (swProdOfWu (topSSet X) vX I)) μX = 0
  rw [← swProdOfWu_natural e.hom vX vA hret I, ← cohomologyMap_cast e.hom hI,
    ← homologyKronecker_homologyMap, hμ]
  exact pontryagin_swNumber_vanish_of_lefschetz S A d μW hLD vA hWuA hvanA I hI

/-- Specialization of `swNumberOfDuality_vanish_of_lefschetz` to a topological subspace
`B : Set W` via `subspaceSubcomplexIso W B`. -/
theorem swNumberOfDuality_vanish_of_lefschetz_subspace (W : Type) [TopologicalSpace W]
    (B : Set W) (d : ℕ)
    (μB : topHomology (↥B) d) (μW : topRelHomology W B (d + 1))
    (hμ : Mod2CapProduct.homologyMap (subspaceSubcomplexIso W B).hom d μB =
      Mod2CapProduct.boundaryConnect (topSSet W) (subspaceSubcomplex W B) d μW)
    (hLD : PontryaginBordism.LefschetzRightNondeg (topSSet W) (subspaceSubcomplex W B) d μW)
    (hFin : ∀ k, Module.Finite (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of ↥B))))
    (hPD : ∀ (k : ℕ) (hk : k ≤ d) (x : (mod2SingularCohomology k).obj (op (TopCat.of ↥B))),
      (∀ y : (mod2SingularCohomology (d - k)).obj (op (TopCat.of ↥B)),
        evalOfTopHomology (↥B) d μB
          (SingularCohomology.cohomologyCast (TopCat.of ↥B) (ZMod 2) (Nat.add_sub_of_le hk)
            (SingularCohomology.cup x y)) = 0) → x = 0)
    (I : List ℕ) (hI : I.sum = d) :
    swNumberOfDuality (TopCat.of ↥B) d (evalOfTopHomology (↥B) d μB) hFin hPD I = 0 :=
  swNumberOfDuality_vanish_of_lefschetz (↥B) (topSSet W) (subspaceSubcomplex W B)
    (subspaceSubcomplexIso W B) d μB μW hμ hLD hFin hPD I hI

/-! ### 5. Non-Vacuous Sanity Check on Smooth `ℝℙ²` -/

/-- `topHomology (RealProjManifold 2) 2` is nonzero, witnessing non-vacuity of all statements
quantified over nonzero `μ : topHomology (RealProjManifold 2) 2`. -/
theorem rp2_exists_ne_zero_topHomology :
    ∃ μ : topHomology (RealProjManifold 2) 2, μ ≠ 0 := by
  let x₂ : topCohomology (RealProjManifold 2) 2 :=
    (topCohomologyEquivSingular (RealProjManifold 2) 2).symm rp2ClassX2
  have hx₂ : x₂ ≠ 0 := fun h =>
    rp2ClassX2_ne_zero ((topCohomologyEquivSingular (RealProjManifold 2) 2).symm.injective
      (h.trans (map_zero _).symm))
  have hne : Mod2CapProduct.homologyKronecker (topSSet (RealProjManifold 2)) 2 x₂ ≠ 0 := fun h =>
    hx₂ (kronecker_injective (topSSet (RealProjManifold 2)) 2 (h.trans (map_zero _).symm))
  by_contra h
  push Not at h
  apply hne
  exact LinearMap.ext fun μ => by rw [h μ, map_zero, LinearMap.zero_apply]

/-- Non-vacuous sanity check linking `RP2WuComputation` directly to `PontryaginBordismCore`:
for every nonzero fundamental class `μ ∈ H_2(ℝℙ²; 𝔽₂)`, `evalOfTopHomology (RealProjManifold 2) 2 μ ≠ 0`
and the simplicial Stiefel–Whitney numbers satisfy `w_2[ℝℙ²] = 1` and `w_1²[ℝℙ²] = 1`. -/
theorem rp2_swNumber_eq_one (μ : topHomology (RealProjManifold 2) 2) (hμ : μ ≠ 0) :
    let eval := evalOfTopHomology (RealProjManifold 2) 2 μ
    let heval : eval ≠ 0 := evalOfTopHomology_ne_zero (RealProjManifold 2) 2 hμ
    let hPD := rp2_poincare_nondeg_of_eval eval heval
    let v := wuFamilyOfDuality (RealProjManifold 2) 2 eval rp2_finite_cohomology hPD
    eval ≠ 0 ∧
      PontryaginBordism.swNumber (topSSet (RealProjManifold 2)) v μ [2] rfl = 1 ∧
      PontryaginBordism.swNumber (topSSet (RealProjManifold 2)) v μ [1, 1] rfl = 1 := by
  intro eval heval hPD v
  have hvals := rp2_swNumberOfDuality_values eval heval
  refine ⟨heval, ?_, ?_⟩
  · rw [swNumber_eq_swNumberOfDuality (RealProjManifold 2) 2 μ rp2_finite_cohomology hPD [2] rfl]
    exact hvals.1
  · rw [swNumber_eq_swNumberOfDuality (RealProjManifold 2) 2 μ rp2_finite_cohomology hPD [1, 1] rfl]
    exact hvals.2

/-- Immediate non-bounding obstruction on `RealProjManifold 2`: no Lefschetz-dual pair
`(S, A, μW)` with `e : topSSet (RealProjManifold 2) ≅ (A : SSet.{0})` can satisfy
`boundaryConnect S A 2 μW ≠ 0`. -/
theorem rp2_boundaryConnect_eq_zero_of_lefschetz (S : SSet.{0}) (A : S.Subcomplex)
    (e : topSSet (RealProjManifold 2) ≅ (A : SSet.{0}))
    (μW : Mod2CapProduct.RelHomology S A 3)
    (hLD : PontryaginBordism.LefschetzRightNondeg S A 2 μW) :
    Mod2CapProduct.boundaryConnect S A 2 μW = 0 := by
  by_contra hne
  let μA : topHomology (RealProjManifold 2) 2 :=
    Mod2CapProduct.homologyMap e.inv 2 (Mod2CapProduct.boundaryConnect S A 2 μW)
  have hμ_map : Mod2CapProduct.homologyMap e.hom 2 μA =
      Mod2CapProduct.boundaryConnect S A 2 μW := by
    change Mod2CapProduct.homologyMap e.hom 2
        (Mod2CapProduct.homologyMap e.inv 2 (Mod2CapProduct.boundaryConnect S A 2 μW)) =
      Mod2CapProduct.boundaryConnect S A 2 μW
    refine Quotient.inductionOn' (Mod2CapProduct.boundaryConnect S A 2 μW) fun z => ?_
    change homologyMk (A : SSet.{0}) 2 _ = homologyMk (A : SSet.{0}) 2 z
    congr 1; apply Subtype.ext
    change chainMap e.hom 2 (chainMap e.inv 2 z.1) = z.1
    rw [← chainMap_comp, e.inv_hom_id, chainMap_id]
  have hμA : μA ≠ 0 := fun h0 => hne (by rw [← hμ_map, h0, map_zero])
  have heval : evalOfTopHomology (RealProjManifold 2) 2 μA ≠ 0 :=
    evalOfTopHomology_ne_zero (RealProjManifold 2) 2 hμA
  have hPD := rp2_poincare_nondeg_of_eval _ heval
  have h1 : swNumberOfDuality (TopCat.of (RealProjManifold 2)) 2
      (evalOfTopHomology (RealProjManifold 2) 2 μA) rp2_finite_cohomology hPD [2] = 1 :=
    (rp2_swNumberOfDuality_values _ heval).1
  have h0 : swNumberOfDuality (TopCat.of (RealProjManifold 2)) 2
      (evalOfTopHomology (RealProjManifold 2) 2 μA) rp2_finite_cohomology hPD [2] = 0 :=
    swNumberOfDuality_vanish_of_lefschetz (RealProjManifold 2) S A e 2 μA μW hμ_map hLD
      rp2_finite_cohomology hPD [2] rfl
  exact zero_ne_one (h0.symm.trans h1)

end SymmetryPhysics.Topology.GeometricBordism.SWModelBridge
