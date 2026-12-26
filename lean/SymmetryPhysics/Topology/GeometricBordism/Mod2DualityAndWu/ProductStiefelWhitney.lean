/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2Kunneth
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SmoothWuAndStiefelWhitney

/-!
# Product Formula for Wu and Stiefel–Whitney Classes of Compact Manifolds

Combines the mod-2 Künneth isomorphism and product fundamental-class theorem
(`Mod2Kunneth`) with unconditional closed-manifold Wu duality (`SmoothWuAndStiefelWhitney`)
and graded Steenrod squares (`Mod2CohomologyRing`) to prove the Whitney product formula
for products of compact Hausdorff manifolds `ProdManifold d₁ d₂ M₁ M₂`:

1. `manifoldEvalRing_prod_mul`: `⟨p₁^* u · p₂^* v, [M₁ × M₂]⟩ = ⟨u, [M₁]⟩ · ⟨v, [M₂]⟩`
   for all `u ∈ H^*(M₁; 𝔽₂)` and `v ∈ H^*(M₂; 𝔽₂)`.
2. `totalWu_prod`: `v(M₁ × M₂) = p₁^* v(M₁) · p₂^* v(M₂)`.
3. `totalSW_prod`: `w(M₁ × M₂) = p₁^* w(M₁) · p₂^* w(M₂)`.
4. `swClass_prod_ring`: degree-by-degree formula
   `w_k(M₁ × M₂) = ∑_{i=0}^k p₁^* w_i(M₁) · p₂^* w_{k-i}(M₂)`.
-/

noncomputable section

open CategoryTheory Opposite
open scoped BigOperators TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.ProductSW

open SymmetryPhysics.Topology.GeometricBordism.Kunneth
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.SWModelBridge

/-! ### 1. Ring Pullbacks, Total Wu/SW Classes, and Cross-Product Evaluation -/

/-- Shorthand for the `(d₁ + d₂)`-manifold structure on `M₁ × M₂` transported along `finAddCLE d₁ d₂`. -/
abbrev ProdManifold (d₁ d₂ : ℕ) (M₁ M₂ : Type) : Type :=
  ProdModelTransport (finAddCLE d₁ d₂) (M₁ × M₂)

/-- Ring-level pullback along the first projection `p₁ : ProdManifold d₁ d₂ M₁ M₂ → M₁`. -/
def prodPull1 (d₁ d₂ : ℕ) (M₁ M₂ : Type) [TopologicalSpace M₁] [TopologicalSpace M₂] :
    Mod2CohomologyRing (TopCat.of M₁) →ₐ[ZMod 2] Mod2CohomologyRing (TopCat.of (ProdManifold d₁ d₂ M₁ M₂)) :=
  pullbackAlgHom (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(ProdManifold d₁ d₂ M₁ M₂, M₁)))

/-- Ring-level pullback along the second projection `p₂ : ProdManifold d₁ d₂ M₁ M₂ → M₂`. -/
def prodPull2 (d₁ d₂ : ℕ) (M₁ M₂ : Type) [TopologicalSpace M₁] [TopologicalSpace M₂] :
    Mod2CohomologyRing (TopCat.of M₂) →ₐ[ZMod 2] Mod2CohomologyRing (TopCat.of (ProdManifold d₁ d₂ M₁ M₂)) :=
  pullbackAlgHom (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(ProdManifold d₁ d₂ M₁ M₂, M₂)))

/-- Top-degree fundamental-class evaluation lifted to `Mod2CohomologyRing (TopCat.of M)`. -/
def manifoldEvalRing (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    Mod2CohomologyRing (TopCat.of M) →ₗ[ZMod 2] ZMod 2 :=
  evalDegree (TopCat.of M) d (manifoldEval d M)

/-- Total Wu class `v(M) = ∑_{i=0}^d v_i(M) ∈ Mod2CohomologyRing (TopCat.of M)`. -/
def totalWu (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    Mod2CohomologyRing (TopCat.of M) :=
  ∑ i ∈ Finset.range (d + 1),
    DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of M))) i (wuClass d M i)

/-- Total Stiefel–Whitney class `w(M) = ∑_{i=0}^d w_i(M) ∈ Mod2CohomologyRing (TopCat.of M)`. -/
def totalSW (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    Mod2CohomologyRing (TopCat.of M) :=
  ∑ i ∈ Finset.range (d + 1),
    DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of M))) i (swClass d M i)

private lemma topCohomologyEquivSingular_eq_ssetBridge (X : Type) [TopologicalSpace X] (k : ℕ) :
    topCohomologyEquivSingular X k =
      (ssetCohomologyEquiv (topSSet X) k).trans (singularCohomologyEquiv (TopCat.of X) k) := by
  ext x; exact Quotient.inductionOn' x fun _ => rfl

private lemma topCohomologyEquivSingular_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (y : topCohomology Y k) :
    ((mod2SingularCohomology k).map (TopCat.ofHom f).op) (topCohomologyEquivSingular Y k y) =
      topCohomologyEquivSingular X k (Mod2CapProduct.cohomologyMap (topSSetMap f) k y) := by
  rw [topCohomologyEquivSingular_eq_ssetBridge, topCohomologyEquivSingular_eq_ssetBridge,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, singularCohomologyEquiv_map]
  congr 1; exact Quotient.inductionOn' y fun _ => rfl

private lemma prodPull_crossProd (d₁ d₂ : ℕ) {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {p q : ℕ} (a : topCohomology M₁ p) (b : topCohomology M₂ q) :
    prodPull1 d₁ d₂ M₁ M₂
        (DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of M₁))) p
          (topCohomologyEquivSingular M₁ p a)) *
      prodPull2 d₁ d₂ M₁ M₂
        (DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of M₂))) q
          (topCohomologyEquivSingular M₂ q b)) =
    DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (ProdManifold d₁ d₂ M₁ M₂)))) (p + q)
      (topCohomologyEquivSingular (ProdManifold d₁ d₂ M₁ M₂) (p + q) (crossProd a b)) := by
  rw [prodPull1, prodPull2, pullbackAlgHom_of, pullbackAlgHom_of, of_mul_of,
    topCohomologyEquivSingular_natural, topCohomologyEquivSingular_natural,
    ← topCohomologyEquivSingular_cup]; rfl

private lemma directSum_sum_apply {ι : Type*} {X : TopCat.{0}} (s : Finset ι)
    (f : ι → Mod2CohomologyRing X) (r : ℕ) : (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

private lemma sum_range_diag_eq_filter {M : Type*} [AddCommMonoid M] (D : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (k + 1), f i (k - i)) =
      ∑ p ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun p => p.1 + p.2 ≤ D), f p.1 p.2 := by
  rw [← Finset.sum_sigma (Finset.range (D + 1)) (fun k => Finset.range (k + 1)) (fun s : Σ _ : ℕ, ℕ => f s.2 (s.1 - s.2))]
  refine Finset.sum_bij' (fun s _ => (s.2, s.1 - s.2)) (fun p _ => ⟨p.1 + p.2, p.1⟩)
    (fun s hs => ?_) (fun p hp => ?_) (fun s hs => ?_) (fun p hp => ?_) (fun _ _ => rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hs; exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · simp only [Finset.mem_filter] at hp; exact Prod.ext rfl (by dsimp only; omega)

/-- Product evaluation law: `⟨p₁^* u · p₂^* v, [M₁ × M₂]⟩ = ⟨u, [M₁]⟩ · ⟨v, [M₂]⟩` for all
cohomology classes `u ∈ H^*(M₁; 𝔽₂)` and `v ∈ H^*(M₂; 𝔽₂)`. -/
theorem manifoldEvalRing_prod_mul (d₁ d₂ : ℕ)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁] [CompactSpace M₁]
    (M₂ : Type) [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂] [CompactSpace M₂]
    (u : Mod2CohomologyRing (TopCat.of M₁)) (v : Mod2CohomologyRing (TopCat.of M₂)) :
    manifoldEvalRing (d₁ + d₂) (ProdManifold d₁ d₂ M₁ M₂)
        (prodPull1 d₁ d₂ M₁ M₂ u * prodPull2 d₁ d₂ M₁ M₂ v) =
      manifoldEvalRing d₁ M₁ u * manifoldEvalRing d₂ M₂ v := by
  refine DirectSum.induction_on u (by simp) (fun p a => ?_)
    (fun x y hx hy => by simp only [map_add, add_mul, hx, hy])
  refine DirectSum.induction_on v (by simp) (fun q b => ?_)
    (fun x y hx hy => by simp only [map_add, mul_add, hx, hy])
  by_cases hpq : p = d₁ ∧ q = d₂
  · rcases hpq with ⟨rfl, rfl⟩
    obtain ⟨a', rfl⟩ := (topCohomologyEquivSingular M₁ p).surjective a
    obtain ⟨b', rfl⟩ := (topCohomologyEquivSingular M₂ q).surjective b
    rw [prodPull_crossProd, manifoldEvalRing, manifoldEvalRing, manifoldEvalRing,
      evalDegree_of_self, evalDegree_of_self, evalDegree_of_self,
      manifoldEval_eq_evalOfTopHomology (p + q) (ProdManifold p q M₁ M₂),
      manifoldEval_eq_evalOfTopHomology p M₁, manifoldEval_eq_evalOfTopHomology q M₂]
    have hL : evalOfTopHomology (ProdManifold p q M₁ M₂) (p + q)
          (globalFundClass (manifoldOrientationSystem (p + q) (ProdManifold p q M₁ M₂)))
          (topCohomologyEquivSingular (ProdManifold p q M₁ M₂) (p + q) (crossProd a' b')) =
        Mod2CapProduct.homologyKronecker (topSSet (M₁ × M₂)) (p + q) (crossProd a' b')
          (globalFundClass (manifoldOrientationSystem (p + q) (ProdManifold p q M₁ M₂))) :=
      evalOfTopHomology_equiv (ProdManifold p q M₁ M₂) (p + q)
        (globalFundClass (manifoldOrientationSystem (p + q) (ProdManifold p q M₁ M₂)))
        (crossProd a' b' : topCohomology (ProdManifold p q M₁ M₂) (p + q))
    rw [hL, evalOfTopHomology_equiv, evalOfTopHomology_equiv]
    exact prod_globalFundClass_crossProd M₁ M₂ a' b'
  · by_cases hsum : p + q = d₁ + d₂
    · have hgt : d₁ < p ∨ d₂ < q := by omega
      rcases hgt with hp | hq
      · have ha0 : a = 0 := @Subsingleton.elim _ (manifold_cohomology_vanish_gt d₁ M₁ p hp) a 0
        rw [ha0, map_zero, map_zero, zero_mul, map_zero, map_zero, zero_mul]
      · have hb0 : b = 0 := @Subsingleton.elim _ (manifold_cohomology_vanish_gt d₂ M₂ q hq) b 0
        rw [hb0, map_zero, map_zero, mul_zero, map_zero, map_zero, mul_zero]
    · rw [prodPull1, prodPull2, pullbackAlgHom_of, pullbackAlgHom_of, of_mul_of, manifoldEvalRing,
        evalDegree_eq_zero_of_ne _ hsum (of_mem_homog _ _ _)]
      by_cases hp : p = d₁
      · have hq : q ≠ d₂ := fun h => hpq ⟨hp, h⟩
        simp only [manifoldEvalRing]
        rw [evalDegree_eq_zero_of_ne _ hq (of_mem_homog _ _ _), mul_zero]
      · simp only [manifoldEvalRing]
        rw [evalDegree_eq_zero_of_ne _ hp (of_mem_homog _ _ _), zero_mul]

/-! ### 2. Ring-Level Wu Identity and Product Formulas for `v` and `w` -/

private lemma manifoldEvalRing_totalWu (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    (x : Mod2CohomologyRing (TopCat.of M)) :
    manifoldEvalRing d M (totalWu d M * x) =
      manifoldEvalRing d M (∑ i ∈ Finset.range (d + 1), ringSq (TopCat.of M) i x) := by
  refine DirectSum.induction_on x (by simp) (fun p a => ?_)
    (fun u v hu hv => by simp only [mul_add, map_add, Finset.sum_add_distrib, hu, hv])
  by_cases hp : p ≤ d
  · have hL : manifoldEvalRing d M (totalWu d M * DirectSum.of _ p a) =
        manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2)
          (by omega : (d - p) + p = d) (SingularCohomology.cup (wuClass d M (d - p)) a)) := by
      rw [totalWu, Finset.sum_mul, map_sum, Finset.sum_eq_single (d - p)
        (fun j _ hjp => by rw [of_mul_of, manifoldEvalRing]; exact evalDegree_eq_zero_of_ne _ (by omega) (of_mem_homog _ _ _))
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      rw [of_mul_of, ← of_cohomologyCast (TopCat.of M) (by omega : (d - p) + p = d),
        manifoldEvalRing, evalDegree_of_self]
    have hR : manifoldEvalRing d M (∑ i ∈ Finset.range (d + 1), ringSq (TopCat.of M) i (DirectSum.of _ p a)) =
        manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2)
          (by omega : p + (d - p) = d) (topSq (TopCat.of M) p (d - p) a)) := by
      rw [map_sum, Finset.sum_eq_single (d - p)
        (fun i _ hip => by rw [ringSq_of, manifoldEvalRing]; exact evalDegree_eq_zero_of_ne _ (by omega) (of_mem_homog _ _ _))
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      rw [ringSq_of, ← of_cohomologyCast (TopCat.of M) (by omega : p + (d - p) = d),
        manifoldEvalRing, evalDegree_of_self]
    rw [hL, hR]
    have hsub : d - (d - p) = p := Nat.sub_sub_self hp
    have hspec := wuClass_spec d M (Nat.sub_le d p)
      (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) hsub.symm a)
    have hEq : ∀ {r : ℕ} (hr : r = p) (b : (mod2SingularCohomology p).obj (op (TopCat.of M))),
        manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (by omega : (d - p) + r = d)
            (SingularCohomology.cup (wuClass d M (d - p)) (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) hr.symm b))) =
          manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (by omega : r + (d - p) = d)
            (topSq (TopCat.of M) r (d - p) (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) hr.symm b))) →
        manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (by omega : (d - p) + p = d)
            (SingularCohomology.cup (wuClass d M (d - p)) b)) =
          manifoldEval d M (SingularCohomology.cohomologyCast (TopCat.of M) (ZMod 2) (by omega : p + (d - p) = d)
            (topSq (TopCat.of M) p (d - p) b)) := by
      rintro _ rfl _ h; exact h
    exact hEq hsub a hspec
  · have ha0 : a = 0 := @Subsingleton.elim _ (manifold_cohomology_vanish_gt d M p (by omega)) a 0
    rw [ha0, map_zero, mul_zero, map_zero]; simp

/-- Total Stiefel–Whitney class equals total Steenrod square applied to the total Wu class. -/
theorem totalSW_eq_totalSq_totalWu (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    totalSW d M = ∑ i ∈ Finset.range (d + 1), ringSq (TopCat.of M) i (totalWu d M) := by
  let X := TopCat.of M
  have hR : ∑ i ∈ Finset.range (d + 1), ringSq X i (totalWu d M) =
      ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d),
        DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) (p.2 + p.1)
          (topSq X p.2 p.1 (wuClass d M p.2)) := by
    have hstep : ∀ i ∈ Finset.range (d + 1),
        ringSq X i (totalWu d M) =
        ∑ j ∈ Finset.range (d + 1),
          DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) (j + i) (topSq X j i (wuClass d M j)) :=
      fun i _ => by rw [totalWu, map_sum]; exact Finset.sum_congr rfl fun j _ => ringSq_of X i j _
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']; symm
    refine Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 ≤ d) _) fun p hp hnot => ?_
    simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
    rw [@Subsingleton.elim _ (manifold_cohomology_vanish_gt d M (p.2 + p.1) (by omega)) (topSq X p.2 p.1 _) 0, map_zero]
  have hL : totalSW d M = ∑ r ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (r + 1),
      DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) ((r - i) + i)
        (topSq X (r - i) i (wuClass d M (r - i))) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    change DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) r
      (∑ i : Fin (r + 1), SingularCohomology.cohomologyCast X (ZMod 2)
        (by have := i.isLt; omega : (r - i.val) + i.val = r)
        (topSq X (r - i.val) i.val (wuClass d M (r - i.val)))) = _
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => of_cohomologyCast X (by have := i.isLt; omega : (r - i.val) + i.val = r) _).trans ?_
    exact Fin.sum_univ_eq_sum_range (fun i => DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) ((r - i) + i)
      (topSq X (r - i) i (wuClass d M (r - i)))) (r + 1)
  rw [hR, hL]
  exact sum_range_diag_eq_filter d (fun i j => DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) (j + i)
    (topSq X j i (wuClass d M j)))

private lemma prodRing_totalSq_mul (d₁ d₂ : ℕ)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁] [CompactSpace M₁]
    (M₂ : Type) [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂] [CompactSpace M₂]
    (u : Mod2CohomologyRing (TopCat.of M₁)) (v : Mod2CohomologyRing (TopCat.of M₂)) :
    (∑ k ∈ Finset.range (d₁ + d₂ + 1), ringSq (TopCat.of (ProdManifold d₁ d₂ M₁ M₂)) k
        (prodPull1 d₁ d₂ M₁ M₂ u * prodPull2 d₁ d₂ M₁ M₂ v)) =
      prodPull1 d₁ d₂ M₁ M₂ (∑ i ∈ Finset.range (d₁ + 1), ringSq (TopCat.of M₁) i u) *
        prodPull2 d₁ d₂ M₁ M₂ (∑ j ∈ Finset.range (d₂ + 1), ringSq (TopCat.of M₂) j v) := by
  have hvan1 : ∀ i, d₁ < i → ringSq (TopCat.of M₁) i u = 0 := fun i hi => by
    refine DirectSum.induction_on u (map_zero _) (fun p a => ?_) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    rw [ringSq_of, @Subsingleton.elim _ (manifold_cohomology_vanish_gt d₁ M₁ (p + i) (by omega)) (topSq _ p i a) 0, map_zero]
  have hvan2 : ∀ j, d₂ < j → ringSq (TopCat.of M₂) j v = 0 := fun j hj => by
    refine DirectSum.induction_on v (map_zero _) (fun q b => ?_) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    rw [ringSq_of, @Subsingleton.elim _ (manifold_cohomology_vanish_gt d₂ M₂ (q + j) (by omega)) (topSq _ q j b) 0, map_zero]
  have hL : ∑ k ∈ Finset.range (d₁ + d₂ + 1), ringSq (TopCat.of (ProdManifold d₁ d₂ M₁ M₂)) k
        (prodPull1 d₁ d₂ M₁ M₂ u * prodPull2 d₁ d₂ M₁ M₂ v) =
      ∑ p ∈ (Finset.range (d₁ + d₂ + 1) ×ˢ Finset.range (d₁ + d₂ + 1)).filter (fun p => p.1 + p.2 ≤ d₁ + d₂),
        prodPull1 d₁ d₂ M₁ M₂ (ringSq (TopCat.of M₁) p.1 u) * prodPull2 d₁ d₂ M₁ M₂ (ringSq (TopCat.of M₂) p.2 v) := by
    have h1 : ∀ k ∈ Finset.range (d₁ + d₂ + 1),
        ringSq (TopCat.of (ProdManifold d₁ d₂ M₁ M₂)) k (prodPull1 d₁ d₂ M₁ M₂ u * prodPull2 d₁ d₂ M₁ M₂ v) =
        ∑ i ∈ Finset.range (k + 1),
          prodPull1 d₁ d₂ M₁ M₂ (ringSq (TopCat.of M₁) i u) * prodPull2 d₁ d₂ M₁ M₂ (ringSq (TopCat.of M₂) (k - i) v) := fun k _ => by
      rw [ringSq_cartan]
      exact Finset.sum_congr rfl fun i _ => by rw [prodPull1, prodPull2, ← pullbackAlgHom_ringSq, ← pullbackAlgHom_ringSq]
    rw [Finset.sum_congr rfl h1]
    exact sum_range_diag_eq_filter (d₁ + d₂) fun i j => prodPull1 d₁ d₂ M₁ M₂ (ringSq _ i u) * prodPull2 d₁ d₂ M₁ M₂ (ringSq _ j v)
  rw [hL, map_sum, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
  · simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · simp only [Finset.mem_product, Finset.mem_range] at hnot
    by_cases h1 : p.1 < d₁ + 1
    · rw [hvan2 p.2 (by omega), map_zero, mul_zero]
    · rw [hvan1 p.1 (by omega), map_zero, zero_mul]

/-- **Product Formula for Wu Classes:** `v(M₁ × M₂) = p₁^* v(M₁) · p₂^* v(M₂)`. -/
theorem totalWu_prod (d₁ d₂ : ℕ)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁] [CompactSpace M₁]
    (M₂ : Type) [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂] [CompactSpace M₂] :
    totalWu (d₁ + d₂) (ProdManifold d₁ d₂ M₁ M₂) =
      prodPull1 d₁ d₂ M₁ M₂ (totalWu d₁ M₁) * prodPull2 d₁ d₂ M₁ M₂ (totalWu d₂ M₂) := by
  let P := ProdManifold d₁ d₂ M₁ M₂
  let V := prodPull1 d₁ d₂ M₁ M₂ (totalWu d₁ M₁) * prodPull2 d₁ d₂ M₁ M₂ (totalWu d₂ M₂)
  have hV_sum : V = ∑ j ∈ Finset.range (d₁ + d₂ + 1),
      DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of P))) j (V j) := by
    ext r; rw [directSum_sum_apply]
    by_cases hr : r ≤ d₁ + d₂
    · rw [Finset.sum_eq_single r (fun j _ hjr => DirectSum.of_eq_of_ne _ _ _ hjr.symm)
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h), DirectSum.of_eq_same]
    · rw [Finset.sum_eq_zero (fun j hj => DirectSum.of_eq_of_ne _ _ _ (by rw [Finset.mem_range] at hj; omega))]
      exact @Subsingleton.elim _ (manifold_cohomology_vanish_gt (d₁ + d₂) P r (by omega)) _ 0
  have hV_wu : ∀ k, k ≤ d₁ + d₂ → V k = wuClass (d₁ + d₂) P k := fun k hk => by
    refine wuClass_unique (d₁ + d₂) P hk fun y => ?_
    let q := d₁ + d₂ - k
    have hWu_y : manifoldEvalRing (d₁ + d₂) P (V * DirectSum.of _ q y) =
        manifoldEvalRing (d₁ + d₂) P (∑ i ∈ Finset.range (d₁ + d₂ + 1), ringSq (TopCat.of P) i (DirectSum.of _ q y)) := by
      obtain ⟨y', hy'⟩ := (topCohomologyEquivSingular (M₁ × M₂) q).surjective y
      obtain ⟨t, ht⟩ := (kunnethEquiv d₁ M₁ M₂ q).surjective y'
      let fP : topCohomology (M₁ × M₂) q →ₗ[ZMod 2] Mod2CohomologyRing (TopCat.of P) :=
        { toFun := fun z => DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of P))) q
            (topCohomologyEquivSingular (M₁ × M₂) q z)
          map_add' := fun z₁ z₂ => by
            rw [map_add (topCohomologyEquivSingular (M₁ × M₂) q)]
            exact map_add (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of P))) q) _ _
          map_smul' := fun r z => by
            have hz : r = 0 ∨ r = 1 := by revert r; decide
            rcases hz with rfl | rfl
            · rw [zero_smul, map_zero (topCohomologyEquivSingular (M₁ × M₂) q), RingHom.id_apply, zero_smul]
              exact map_zero (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of P))) q)
            · rw [one_smul, RingHom.id_apply, one_smul] }
      let term : Fin (q + 1) → Mod2CohomologyRing (TopCat.of P) := fun j =>
        fP (Mod2CapProduct.cohomologyCast (topSSet (M₁ × M₂)) (by have := j.isLt; omega : j.val + (q - j.val) = q)
          (TensorProduct.lift (crossProd (X := M₁) (Y := M₂) (p := j.val) (q := q - j.val)) (t j)))
      have hy_eq : DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of P))) q y =
          ∑ j : Fin (q + 1), term j := by
        have h1 : y' = ∑ j : Fin (q + 1),
            Mod2CapProduct.cohomologyCast (topSSet (M₁ × M₂)) (by have := j.isLt; omega : j.val + (q - j.val) = q)
              (TensorProduct.lift (crossProd (X := M₁) (Y := M₂) (p := j.val) (q := q - j.val)) (t j)) := by
          rw [← ht, kunnethEquiv_apply, kunnethMap, LinearMap.coe_sum, Finset.sum_apply]; rfl
        calc DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of P))) q y
            = fP y' := by rw [← hy']; rfl
          _ = ∑ j : Fin (q + 1), term j := by rw [h1, map_sum]
      rw [hy_eq, Finset.mul_sum, map_sum]
      have hRsum : manifoldEvalRing (d₁ + d₂) P
            (∑ i ∈ Finset.range (d₁ + d₂ + 1), ringSq (TopCat.of P) i (∑ j : Fin (q + 1), term j)) =
          ∑ j : Fin (q + 1), manifoldEvalRing (d₁ + d₂) P
            (∑ i ∈ Finset.range (d₁ + d₂ + 1), ringSq (TopCat.of P) i (term j)) := by
        simp only [map_sum]; rw [Finset.sum_comm]
      rw [hRsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      refine TensorProduct.induction_on (t j) (by simp) (fun a b => ?_)
        (fun x₁ x₂ hx₁ hx₂ => by simp only [map_add, mul_add]; rw [Finset.sum_add_distrib, map_add, hx₁, hx₂])
      have hterm_eq : fP (Mod2CapProduct.cohomologyCast (topSSet (M₁ × M₂)) (by have := j.isLt; omega : j.val + (q - j.val) = q)
            (TensorProduct.lift (crossProd (X := M₁) (Y := M₂) (p := j.val) (q := q - j.val)) (a ⊗ₜ[ZMod 2] b))) =
          prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M₁))) j.val
              (topCohomologyEquivSingular M₁ j.val a)) *
            prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M₂))) (q - j.val)
              (topCohomologyEquivSingular M₂ (q - j.val) b)) := by
        change DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of P))) q
          (topCohomologyEquivSingular (M₁ × M₂) q _) = _
        rw [TensorProduct.lift.tmul, topCohomologyEquivSingular_cast]
        exact (of_cohomologyCast (TopCat.of P) (by have := j.isLt; omega) _).trans (prodPull_crossProd d₁ d₂ a b).symm
      rw [hterm_eq]
      let u := DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M₁))) j.val (topCohomologyEquivSingular M₁ j.val a)
      let v := DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M₂))) (q - j.val) (topCohomologyEquivSingular M₂ (q - j.val) b)
      have hrearr : V * (prodPull1 d₁ d₂ M₁ M₂ u * prodPull2 d₁ d₂ M₁ M₂ v) =
          prodPull1 d₁ d₂ M₁ M₂ (totalWu d₁ M₁ * u) * prodPull2 d₁ d₂ M₁ M₂ (totalWu d₂ M₂ * v) := by
        dsimp only [V]; rw [map_mul, map_mul]; ring
      rw [hrearr, manifoldEvalRing_prod_mul d₁ d₂, manifoldEvalRing_totalWu d₁ M₁ u, manifoldEvalRing_totalWu d₂ M₂ v,
        ← manifoldEvalRing_prod_mul d₁ d₂, ← prodRing_totalSq_mul d₁ d₂]
    have hL : manifoldEvalRing (d₁ + d₂) P (V * DirectSum.of _ q y) =
        manifoldEval (d₁ + d₂) P (SingularCohomology.cohomologyCast (TopCat.of P) (ZMod 2)
          (Nat.add_sub_of_le hk) (SingularCohomology.cup (V k) y)) := by
      conv_lhs => rw [hV_sum]
      rw [Finset.sum_mul, map_sum, Finset.sum_eq_single k
        (fun j _ hjk => by rw [of_mul_of, manifoldEvalRing]; exact evalDegree_eq_zero_of_ne _ (by omega) (of_mem_homog _ _ _))
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      rw [of_mul_of, ← of_cohomologyCast (TopCat.of P) (Nat.add_sub_of_le hk), manifoldEvalRing, evalDegree_of_self]
    have hR : manifoldEvalRing (d₁ + d₂) P (∑ i ∈ Finset.range (d₁ + d₂ + 1), ringSq (TopCat.of P) i (DirectSum.of _ q y)) =
        manifoldEval (d₁ + d₂) P (SingularCohomology.cohomologyCast (TopCat.of P) (ZMod 2)
          (Nat.sub_add_cancel hk) (topSq (TopCat.of P) q k y)) := by
      rw [map_sum, Finset.sum_eq_single k
        (fun i _ hik => by rw [ringSq_of, manifoldEvalRing]; exact evalDegree_eq_zero_of_ne _ (by omega) (of_mem_homog _ _ _))
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      rw [ringSq_of, ← of_cohomologyCast (TopCat.of P) (Nat.sub_add_cancel hk), manifoldEvalRing, evalDegree_of_self]
    rw [← hL, ← hR, hWu_y]
  show totalWu (d₁ + d₂) P = V
  rw [hV_sum, totalWu]
  exact Finset.sum_congr rfl fun j hj => by rw [hV_wu j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- **Whitney Product Formula for Total Stiefel–Whitney Classes:**
`w(M₁ × M₂) = p₁^* w(M₁) · p₂^* w(M₂)`. -/
theorem totalSW_prod (d₁ d₂ : ℕ)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁] [CompactSpace M₁]
    (M₂ : Type) [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂] [CompactSpace M₂] :
    totalSW (d₁ + d₂) (ProdManifold d₁ d₂ M₁ M₂) =
      prodPull1 d₁ d₂ M₁ M₂ (totalSW d₁ M₁) * prodPull2 d₁ d₂ M₁ M₂ (totalSW d₂ M₂) := by
  rw [totalSW_eq_totalSq_totalWu, totalWu_prod, prodRing_totalSq_mul,
    ← totalSW_eq_totalSq_totalWu, ← totalSW_eq_totalSq_totalWu]

/-- Degree-`k` Stiefel–Whitney class of a product manifold `M₁ × M₂`. -/
theorem swClass_prod_ring (d₁ d₂ : ℕ)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁] [CompactSpace M₁]
    (M₂ : Type) [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂] [CompactSpace M₂]
    (k : ℕ) :
    DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of (ProdManifold d₁ d₂ M₁ M₂)))) k
        (swClass (d₁ + d₂) (ProdManifold d₁ d₂ M₁ M₂) k) =
      ∑ i ∈ Finset.range (k + 1),
        prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M₁))) i (swClass d₁ M₁ i)) *
        prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M₂))) (k - i) (swClass d₂ M₂ (k - i))) := by
  let P := ProdManifold d₁ d₂ M₁ M₂
  have hcomp := congrArg (fun x : Mod2CohomologyRing (TopCat.of P) => x k) (totalSW_prod d₁ d₂ M₁ M₂)
  have hL : totalSW (d₁ + d₂) P k = swClass (d₁ + d₂) P k := by
    rw [totalSW, directSum_sum_apply]
    by_cases hk : k ≤ d₁ + d₂
    · rw [Finset.sum_eq_single k (fun j _ hjk => DirectSum.of_eq_of_ne _ _ _ hjk.symm)
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h), DirectSum.of_eq_same]
    · rw [Finset.sum_eq_zero (fun j hj => DirectSum.of_eq_of_ne _ _ _ (by rw [Finset.mem_range] at hj; omega))]
      exact (@Subsingleton.elim _ (manifold_cohomology_vanish_gt (d₁ + d₂) P k (by omega)) _ 0).symm
  have hR_eq : prodPull1 d₁ d₂ M₁ M₂ (totalSW d₁ M₁) * prodPull2 d₁ d₂ M₁ M₂ (totalSW d₂ M₂) =
      ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
        prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
        prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ j (swClass d₂ M₂ j)) := by
    simp only [totalSW, map_sum, Finset.sum_mul_sum]
  have hdeg : ∀ (a b : ℕ),
      (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ a (swClass d₁ M₁ a)) *
        prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ b (swClass d₂ M₂ b))) k =
      if a + b = k then
        (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ a (swClass d₁ M₁ a)) *
          prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ b (swClass d₂ M₂ b))) k
      else 0 := fun a b => by
    split_ifs with h
    · rfl
    · rw [prodPull1, prodPull2, pullbackAlgHom_of, pullbackAlgHom_of, of_mul_of,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  have hR_sum : (prodPull1 d₁ d₂ M₁ M₂ (totalSW d₁ M₁) * prodPull2 d₁ d₂ M₁ M₂ (totalSW d₂ M₂)) k =
      ∑ i ∈ Finset.range (k + 1),
        (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
          prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k := by
    rw [hR_eq, directSum_sum_apply]
    simp_rw [directSum_sum_apply]
    have hinner : ∀ i ∈ Finset.range (d₁ + 1),
        ∑ j ∈ Finset.range (d₂ + 1),
          (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
            prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ j (swClass d₂ M₂ j))) k =
        if i ≤ k ∧ k - i ≤ d₂ then
          (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
            prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k
        else 0 := fun i _ => by
      by_cases hi : i ≤ k ∧ k - i ≤ d₂
      · rw [if_pos hi, Finset.sum_eq_single (k - i)
          (fun j _ hji => by rw [hdeg i j, if_neg (by omega)])
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      · rw [if_neg hi, Finset.sum_eq_zero fun j hj => by rw [hdeg i j, if_neg (by rw [Finset.mem_range] at hj; omega)]]
    rw [Finset.sum_congr rfl hinner]
    have hkill : ∀ i, (d₁ < i ∨ d₂ < k - i) →
        (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
          prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k = 0 := fun i hi => by
      rcases hi with h1 | h2
      · rw [@Subsingleton.elim _ (manifold_cohomology_vanish_gt d₁ M₁ i h1) (swClass d₁ M₁ i) 0,
          map_zero, map_zero, zero_mul]; rfl
      · rw [@Subsingleton.elim _ (manifold_cohomology_vanish_gt d₂ M₂ (k - i) h2) (swClass d₂ M₂ (k - i)) 0,
          map_zero, map_zero, mul_zero]; rfl
    have hstep1 : ∑ i ∈ Finset.range (d₁ + 1), (if i ≤ k ∧ k - i ≤ d₂ then
            (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
              prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k else 0) =
        ∑ i ∈ Finset.range (min d₁ k + 1), (if i ≤ k ∧ k - i ≤ d₂ then
            (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
              prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k else 0) :=
      (Finset.sum_subset (Finset.range_mono (by omega : min d₁ k + 1 ≤ d₁ + 1)) fun i hi hnot => by
        rw [Finset.mem_range] at hi hnot; rw [if_neg (by omega)]).symm
    have hstep2 : ∑ i ∈ Finset.range (min d₁ k + 1), (if i ≤ k ∧ k - i ≤ d₂ then
            (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
              prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k else 0) =
        ∑ i ∈ Finset.range (min d₁ k + 1),
            (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
              prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi
        by_cases h2 : k - i ≤ d₂
        · rw [if_pos ⟨by omega, h2⟩]
        · rw [if_neg (by omega), hkill i (Or.inr (by omega))]
    have hstep3 : ∑ i ∈ Finset.range (min d₁ k + 1),
            (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
              prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k =
        ∑ i ∈ Finset.range (k + 1),
            (prodPull1 d₁ d₂ M₁ M₂ (DirectSum.of _ i (swClass d₁ M₁ i)) *
              prodPull2 d₁ d₂ M₁ M₂ (DirectSum.of _ (k - i) (swClass d₂ M₂ (k - i)))) k :=
      Finset.sum_subset (Finset.range_mono (by omega : min d₁ k + 1 ≤ k + 1)) fun i hi hnot => by
        rw [Finset.mem_range] at hi hnot; exact hkill i (Or.inl (by omega))
    exact hstep1.trans (hstep2.trans hstep3)
  rw [hL, hR_sum] at hcomp
  rw [hcomp, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [prodPull1, prodPull2, pullbackAlgHom_of, pullbackAlgHom_of, of_mul_of,
    ← of_cohomologyCast (TopCat.of P) (by omega : i + (k - i) = k), DirectSum.of_eq_same]

end SymmetryPhysics.Topology.GeometricBordism.ProductSW
