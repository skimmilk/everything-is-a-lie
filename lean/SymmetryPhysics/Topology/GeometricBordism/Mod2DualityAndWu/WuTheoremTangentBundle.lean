/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.DiagonalTubularNeighborhood
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SmoothWuAndStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ComplexProjCohomology
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Wu's Theorem for the Tangent Bundle of a Closed Smooth Manifold

Proves **Wu's Theorem (Milnor–Stasheff Theorem 11.14)** identifying the geometric tangent-bundle
Stiefel–Whitney classes `bundleSWClass d (TangentSpace (𝓡 d)) n` (defined via the Thom isomorphism
`Φ⁻¹(Sq^n U_{TM})`) with the Wu-formula Stiefel–Whitney classes `SmoothWuAndStiefelWhitney.swClass d M n`
(defined via `∑_{i=0}^n Sq^i v_{n-i}` from closed-manifold Poincaré duality):

1. **Poincaré-dual bases (`poincareDualBasis`):** finite dual bases `{b_p i}`, `{b*_p i}` of
   `H^p(M; 𝔽₂)` and `H^{d-p}(M; 𝔽₂)` with pairing `⟨b_p i ⌣ b*_p j, [M]⟩ = δ_{ij}`.
2. **Diagonal class Künneth expansion (`diagClass_eq_sum_dualBasis`):**
   `diagClass D = ∑_{p=0}^d ∑_i b_p i × b*_p i` in `H^d(M × M; 𝔽₂)`.
3. **Wu's Theorem (`wu_theorem_tangentBundle`):** for every closed smooth `d`-manifold `M` and
   every `n : ℕ`,
   `topCohomologyEquivSingular M n (bundleSWClass d (TangentSpace (𝓡 d)) n) = swClass d M n`.
4. **Non-vacuous sanity checks:**
   - Smooth `ℝℙ²`: `w_1(T ℝℙ²) = rp2ClassX`, `w_2(T ℝℙ²) = rp2ClassX2`, and `w_2(T ℝℙ²) ≠ 0`.
   - Smooth spheres `S^n`: `w_k(T S^n) = 0` for all `k > 0`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped Manifold ContDiff BigOperators TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.WuTheorem

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.SWModelBridge
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitneyCore
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Kunneth
open SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular
open SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Top-Cohomology Poincaré Duality, Wu Classes, and Dual Bases -/

private def cohomCastEquiv (M : Type) [TopologicalSpace M] {a b : ℕ} (h : a = b) :
    topCohomology M a ≃ₗ[ZMod 2] topCohomology M b := by subst h; exact LinearEquiv.refl (ZMod 2) _
private lemma cohomCastEquiv_apply (M : Type) [TopologicalSpace M] {a b : ℕ} (h : a = b) (x : topCohomology M a) :
    cohomCastEquiv M h x = Mod2CapProduct.cohomologyCast (topSSet M) h x := by subst h; rfl
private lemma ssetSq_cohomologyCast {S : SSet.{0}} {a b : ℕ} (h : a = b) (k : ℕ) (x : Mod2CapProduct.Cohomology S a) :
    ssetSq S b k (Mod2CapProduct.cohomologyCast S h x) =
      Mod2CapProduct.cohomologyCast S (congrArg (· + k) h) (ssetSq S a k x) := by subst h; rfl
private lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) : x + x = 0 := by
  have : ((1 : ZMod 2) + 1) • x = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  rwa [add_smul, one_smul] at this
private lemma zmod2_eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {x y : V} (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h; rwa [add_assoc, zmod2_add_self, add_zero, zero_add] at h1

section DualBasis

variable (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- Fundamental-class evaluation `x ↦ ⟨x, [M]⟩` on `topCohomology M d`. -/
def evalM : topCohomology M d →ₗ[ZMod 2] ZMod 2 where
  toFun x := Mod2CapProduct.homologyKronecker (topSSet M) d x
    (globalFundClass (manifoldOrientationSystem d M))
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

lemma evalM_eq_manifoldEval (x : topCohomology M d) :
    evalM d M x = manifoldEval d M (topCohomologyEquivSingular M d x) := by
  rw [manifoldEval_eq_evalOfTopHomology, evalOfTopHomology_apply, LinearEquiv.symm_apply_apply]; rfl

include d in
lemma topCohomology_finite (k : ℕ) : Module.Finite (ZMod 2) (topCohomology M k) :=
  letI := manifold_cohomology_finite_singular d M k
  Module.Finite.equiv (topCohomologyEquivSingular M k).symm

include d in
lemma topCohomology_vanish_gt {k : ℕ} (hk : d < k) : Subsingleton (topCohomology M k) :=
  letI := manifold_cohomology_vanish_gt d M k hk
  (topCohomologyEquivSingular M k).symm.toEquiv.subsingleton_congr.mp inferInstance

lemma evalM_poincare_nondeg {k : ℕ} (hk : k ≤ d) (x : topCohomology M k)
    (hx : ∀ y : topCohomology M (d - k),
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hk)
        (cup (topSSet M) x y)) = 0) : x = 0 := by
  apply (topCohomologyEquivSingular M k).injective
  rw [map_zero]
  refine manifold_poincare_nondeg d M k hk _ fun y => ?_
  have hy := hx ((topCohomologyEquivSingular M (d - k)).symm y)
  rw [evalM_eq_manifoldEval, topCohomologyEquivSingular_cast, topCohomologyEquivSingular_cup,
    LinearEquiv.apply_symm_apply] at hy
  exact hy

/-- Poincaré duality isomorphism `H^k(M; 𝔽₂) ≃ₗ[𝔽₂] Dual(H^{d - k}(M; 𝔽₂))` on `topCohomology`. -/
def topPoincareEquiv {k : ℕ} (hk : k ≤ d) :
    topCohomology M k ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (topCohomology M (d - k)) :=
  (topCohomologyEquivSingular M k).trans <|
    (poincareDualEquiv (TopCat.of M) d (manifoldEval d M)
      (manifold_cohomology_finite_singular d M) (manifold_poincare_nondeg d M) hk).trans
    (topCohomologyEquivSingular M (d - k)).dualMap

lemma topPoincareEquiv_apply {k : ℕ} (hk : k ≤ d)
    (x : topCohomology M k) (y : topCohomology M (d - k)) :
    topPoincareEquiv d M hk x y =
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hk)
        (cup (topSSet M) x y)) := by
  rw [evalM_eq_manifoldEval, topCohomologyEquivSingular_cast, topCohomologyEquivSingular_cup]; rfl

/-- The `k`-th Wu class transported to `topCohomology M k`. -/
def topWuClass (k : ℕ) : topCohomology M k :=
  (topCohomologyEquivSingular M k).symm (wuClass d M k)

lemma topWuClass_spec {k : ℕ} (hk : k ≤ d) (y : topCohomology M (d - k)) :
    evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hk)
        (cup (topSSet M) (topWuClass d M k) y)) =
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_add_cancel hk)
        (ssetSq (topSSet M) (d - k) k y)) := by
  rw [evalM_eq_manifoldEval, evalM_eq_manifoldEval, topCohomologyEquivSingular_cast,
    topCohomologyEquivSingular_cast, topCohomologyEquivSingular_cup,
    topCohomologyEquivSingular_ssetSq, topWuClass, LinearEquiv.apply_symm_apply]
  exact wuClass_spec d M hk (topCohomologyEquivSingular M (d - k) y)

lemma topSWClass_eq_sum (n : ℕ) :
    (topCohomologyEquivSingular M n).symm (swClass d M n) =
      ∑ i : Fin (n + 1),
        Mod2CapProduct.cohomologyCast (topSSet M) (by have := i.isLt; omega : (n - i.val) + i.val = n)
          (ssetSq (topSSet M) (n - i.val) i.val (topWuClass d M (n - i.val))) := by
  apply (topCohomologyEquivSingular M n).injective
  rw [LinearEquiv.apply_symm_apply, map_sum, swClass, swClassOfDuality]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [topCohomologyEquivSingular_cast, topCohomologyEquivSingular_ssetSq, topWuClass,
    LinearEquiv.apply_symm_apply]; rfl

include d in
/-- A finite basis of `H^p(M; 𝔽₂)` over `𝔽₂`. -/
def cohomBasis (p : ℕ) :
    Module.Basis (Fin (Module.finrank (ZMod 2) (topCohomology M p))) (ZMod 2) (topCohomology M p) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI := topCohomology_finite d M p
  Module.finBasis (ZMod 2) (topCohomology M p)

/-- The Poincaré-dual basis of `H^{d - p}(M; 𝔽₂)` dual to `cohomBasis d M p`. -/
def poincareDualBasis (p : Fin (d + 1)) :
    Module.Basis (Fin (Module.finrank (ZMod 2) (topCohomology M p.1))) (ZMod 2) (topCohomology M (d - p.1)) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI := topCohomology_finite d M p.1
  let e : Module.Dual (ZMod 2) (topCohomology M p.1) ≃ₗ[ZMod 2] topCohomology M (d - p.1) :=
    (cohomCastEquiv M (Nat.sub_sub_self (Nat.lt_succ_iff.mp p.2))).dualMap.trans
      (topPoincareEquiv d M (Nat.sub_le d p.1)).symm
  (cohomBasis d M p.1).dualBasis.map e

lemma poincareDualBasis_pair (p : Fin (d + 1))
    (i j : Fin (Module.finrank (ZMod 2) (topCohomology M p.1))) :
    evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
        (cup (topSSet M) (cohomBasis d M p.1 i) (poincareDualBasis d M p j))) =
      if i = j then 1 else 0 := by
  have hp : p.1 ≤ d := Nat.lt_succ_iff.mp p.2
  have hcomm : Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hp)
        (cup (topSSet M) (cohomBasis d M p.1 i) (poincareDualBasis d M p j)) =
      Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.sub_le d p.1))
        (cup (topSSet M) (poincareDualBasis d M p j)
          (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hp).symm (cohomBasis d M p.1 i))) := by
    rw [cup_cohomologyCast_right, cohomologyCast_trans_sset, ← cup_comm_sset, cohomologyCast_trans_sset]
  rw [hcomm, ← topPoincareEquiv_apply d M (Nat.sub_le d p.1)]
  change topPoincareEquiv d M (Nat.sub_le d p.1)
    ((topPoincareEquiv d M (Nat.sub_le d p.1)).symm
      (((cohomBasis d M p.1).dualBasis j).comp (cohomCastEquiv M (Nat.sub_sub_self hp)).toLinearMap))
    (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hp).symm (cohomBasis d M p.1 i)) = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    cohomCastEquiv_apply, cohomologyCast_trans_sset, cohomologyCast_rfl_sset]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (cohomBasis d M p.1).dualBasis_apply_self j i

/-- Dual-basis reconstruction: every `v ∈ H^{d - p}(M; 𝔽₂)` expands as
`∑ i, ⟨b_p i ⌣ v, [M]⟩ • b*_p i`. -/
lemma dualBasis_reconstruct (p : Fin (d + 1)) (v : topCohomology M (d - p.1)) :
    ∑ i, evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
        (cup (topSSet M) (cohomBasis d M p.1 i) v)) • poincareDualBasis d M p i = v := by
  have hp : p.1 ≤ d := Nat.lt_succ_iff.mp p.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply (topPoincareEquiv d M (Nat.sub_le d p.1)).injective
  let S := ∑ i, evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hp)
    (cup (topSSet M) (cohomBasis d M p.1 i) v)) • poincareDualBasis d M p i
  have hcast : (topPoincareEquiv d M (Nat.sub_le d p.1) S).comp (cohomCastEquiv M (Nat.sub_sub_self hp).symm).toLinearMap =
      (topPoincareEquiv d M (Nat.sub_le d p.1) v).comp (cohomCastEquiv M (Nat.sub_sub_self hp).symm).toLinearMap := by
    refine (cohomBasis d M p.1).ext fun j => ?_
    change topPoincareEquiv d M (Nat.sub_le d p.1) S (cohomCastEquiv M (Nat.sub_sub_self hp).symm (cohomBasis d M p.1 j)) =
      topPoincareEquiv d M (Nat.sub_le d p.1) v (cohomCastEquiv M (Nat.sub_sub_self hp).symm (cohomBasis d M p.1 j))
    have hterm : ∀ w : topCohomology M (d - p.1),
        topPoincareEquiv d M (Nat.sub_le d p.1) w (cohomCastEquiv M (Nat.sub_sub_self hp).symm (cohomBasis d M p.1 j)) =
        evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hp)
          (cup (topSSet M) (cohomBasis d M p.1 j) w)) := fun w => by
      rw [topPoincareEquiv_apply, cohomCastEquiv_apply, cup_cohomologyCast_right,
        cohomologyCast_trans_sset, ← cup_comm_sset, cohomologyCast_trans_sset]
    dsimp only [S]
    rw [map_sum, LinearMap.sum_apply, hterm v]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hterm, poincareDualBasis_pair,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine LinearMap.ext fun y => ?_
  have hy := LinearMap.congr_fun hcast (cohomCastEquiv M (Nat.sub_sub_self hp) y)
  have hinv : cohomCastEquiv M (Nat.sub_sub_self hp).symm (cohomCastEquiv M (Nat.sub_sub_self hp) y) = y := by
    rw [cohomCastEquiv_apply, cohomCastEquiv_apply, cohomologyCast_trans_sset, cohomologyCast_rfl_sset]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv] using hy

/-! ### 2. Product Evaluation and Künneth Expansion of the Diagonal Class -/

/-- Fundamental-class evaluation on `M × M` equipped with its product manifold structure. -/
def evalMM : topCohomology (M × M) (d + d) →ₗ[ZMod 2] ZMod 2 where
  toFun z := Mod2CapProduct.homologyKronecker (topSSet (M × M)) (d + d) z
    (globalFundClass (manifoldOrientationSystem (d + d) (ProdModelTransport (finAddCLE d d) (M × M))))
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

lemma evalMM_crossProd_eq {p q : ℕ} (hpq : p + q = d + d)
    (a : topCohomology M p) (b : topCohomology M q) :
    evalMM d M (Mod2CapProduct.cohomologyCast (topSSet (M × M)) hpq (crossProd a b)) =
      if h : p = d then
        evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) h a) *
          evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (by omega) b)
      else 0 := by
  by_cases hp : p = d
  · have hq : q = d := by omega
    revert hpq a b; rw [hp, hq]; intro _ a b
    simp only [↓reduceDIte, cohomologyCast_rfl_sset]
    exact prod_globalFundClass_crossProd M M a b
  · rw [dif_neg hp]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have := topCohomology_vanish_gt d M (k := q) (by omega)
      rw [Subsingleton.elim b 0, map_zero, map_zero, map_zero]
    · have := topCohomology_vanish_gt d M (k := p) hgt
      rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply, map_zero, map_zero]

/-- Product pairing of dual-basis cross products:
`⟨(b*_{p₀} i₀ × b_{p₀} j₀) ⌣ (b_p i × b*_p j), [M × M]⟩ = δ_{p,p₀} δ_{i,i₀} δ_{j,j₀}`. -/
private lemma evalMM_cup_dualBasis_crossProd (p₀ p : Fin (d + 1))
    (i₀ j₀ : Fin (Module.finrank (ZMod 2) (topCohomology M p₀.1)))
    (i j : Fin (Module.finrank (ZMod 2) (topCohomology M p.1))) :
    evalMM d M (cup (topSSet (M × M))
      (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p₀.2))
        (crossProd (poincareDualBasis d M p₀ i₀) (cohomBasis d M p₀.1 j₀)))
      (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
        (crossProd (cohomBasis d M p.1 i) (poincareDualBasis d M p j)))) =
      if h : p = p₀ then (if (h ▸ i) = i₀ then 1 else 0) * (if j₀ = (h ▸ j) then 1 else 0) else 0 := by
  rw [cup_cohomologyCast_left, cup_cohomologyCast_right, cohomologyCast_trans_sset]
  have hrew : Mod2CapProduct.cohomologyCast (topSSet (M × M))
      (by have := p₀.isLt; have := p.isLt; omega : ((d - p₀.1) + p₀.1) + (p.1 + (d - p.1)) = d + d)
      (cup (topSSet (M × M)) (crossProd (poincareDualBasis d M p₀ i₀) (cohomBasis d M p₀.1 j₀))
        (crossProd (cohomBasis d M p.1 i) (poincareDualBasis d M p j))) =
      Mod2CapProduct.cohomologyCast (topSSet (M × M))
        (by have := p₀.isLt; have := p.isLt; omega : ((d - p₀.1) + p.1) + (p₀.1 + (d - p.1)) = d + d)
        (crossProd (cup (topSSet M) (poincareDualBasis d M p₀ i₀) (cohomBasis d M p.1 i))
          (cup (topSSet M) (cohomBasis d M p₀.1 j₀) (poincareDualBasis d M p j))) := by
    rw [← crossProd_cup_crossProd, cohomologyCast_trans_sset]
  rw [hrew, evalMM_crossProd_eq]
  by_cases hp : p = p₀
  · subst hp
    rw [dif_pos rfl, dif_pos (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p.2))]
    have h1 : Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p.2))
          (cup (topSSet M) (poincareDualBasis d M p i₀) (cohomBasis d M p.1 i)) =
        Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
          (cup (topSSet M) (cohomBasis d M p.1 i) (poincareDualBasis d M p i₀)) := by
      rw [← cup_comm_sset, cohomologyCast_trans_sset]
    rw [h1, poincareDualBasis_pair d M p i i₀, poincareDualBasis_pair d M p j₀ j]
  · have hne : (d - p₀.1) + p.1 ≠ d := by have := p₀.isLt; have := p.isLt; intro h; exact hp (Fin.ext (by omega))
    rw [dif_neg hp, dif_neg hne]

/-- Product-manifold nondegeneracy on `H^d(M × M; 𝔽₂)` via the Künneth isomorphism and dual bases. -/
lemma evalMM_nondeg_deg_d (z : topCohomology (M × M) d)
    (hz : ∀ (p : Fin (d + 1)) (i j : Fin (Module.finrank (ZMod 2) (topCohomology M p.1))),
      evalMM d M (cup (topSSet (M × M))
        (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p.2))
          (crossProd (poincareDualBasis d M p i) (cohomBasis d M p.1 j))) z) = 0) :
    z = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, rfl⟩ := (kunnethEquiv d M M d).surjective z
  have hy : y = 0 := by
    funext p₀
    let B := fun p : Fin (d + 1) => (cohomBasis d M p.1).tensorProduct (poincareDualBasis d M p)
    have hcoeff : ∀ (i₀ j₀ : Fin (Module.finrank (ZMod 2) (topCohomology M p₀.1))),
        (B p₀).repr (y p₀) (i₀, j₀) = 0 := fun i₀ j₀ => by
      have h0 := hz p₀ i₀ j₀
      rw [kunnethEquiv_apply, kunnethMap_apply] at h0
      have hexp : ∀ p : Fin (d + 1),
          Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
            (TensorProduct.lift crossProd (y p)) =
          ∑ ij : Fin (Module.finrank (ZMod 2) (topCohomology M p.1)) ×
              Fin (Module.finrank (ZMod 2) (topCohomology M p.1)),
            (B p).repr (y p) ij •
              Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
                (crossProd (cohomBasis d M p.1 ij.1) (poincareDualBasis d M p ij.2)) := fun p => by
        conv_lhs => rw [← (B p).sum_repr (y p)]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
        rw [map_smul, map_smul, show B p (i, j) = cohomBasis d M p.1 i ⊗ₜ[ZMod 2] poincareDualBasis d M p j from
          Module.Basis.tensorProduct_apply _ _ i j, TensorProduct.lift.tmul]
      simp_rw [hexp, map_sum, map_smul, smul_eq_mul, evalMM_cup_dualBasis_crossProd] at h0
      rw [Finset.sum_eq_single p₀ (fun p _ hp => by simp [dif_neg hp]) (fun h => (h (Finset.mem_univ _)).elim)] at h0
      simp only [↓reduceDIte] at h0
      rw [Finset.sum_eq_single (i₀, j₀) (fun ij _ hij => by
          by_cases h1 : ij.1 = i₀
          · by_cases h2 : j₀ = ij.2
            · exact (hij (Prod.ext h1 h2.symm)).elim
            · simp [h2]
          · simp [h1]) (fun h => (h (Finset.mem_univ _)).elim)] at h0
      simpa using h0
    rw [← (B p₀).sum_repr (y p₀)]
    exact Finset.sum_eq_zero fun ⟨i₀, j₀⟩ _ => by rw [hcoeff i₀ j₀, zero_smul]
  rw [hy, map_zero]

/-- **Diagonal Class Künneth Expansion:** for any closed smooth `d`-manifold `M` and diagonal
tubular neighborhood `D`, `diagClass D = ∑_{p=0}^d ∑_i b_p i × b*_p i` in `H^d(M × M; 𝔽₂)`. -/
theorem diagClass_eq_sum_dualBasis [IsManifold (𝓡 d) ∞ M] (D : DiagTubularData d M) :
    diagClass D =
      ∑ p : Fin (d + 1), ∑ i,
        Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
          (crossProd (cohomBasis d M p.1 i) (poincareDualBasis d M p i)) := by
  let S_diag : topCohomology (M × M) d :=
    ∑ p : Fin (d + 1), ∑ i,
      Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
        (crossProd (cohomBasis d M p.1 i) (poincareDualBasis d M p i))
  change diagClass D = S_diag
  apply zmod2_eq_of_add_eq_zero
  refine evalMM_nondeg_deg_d d M (diagClass D + S_diag) fun p₀ i₀ j₀ => ?_
  rw [map_add, map_add]
  have h1 : evalMM d M (cup (topSSet (M × M))
      (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p₀.2))
        (crossProd (poincareDualBasis d M p₀ i₀) (cohomBasis d M p₀.1 j₀))) (diagClass D)) =
      if j₀ = i₀ then 1 else 0 := by
    have hp₀ : p₀.1 ≤ d := Nat.lt_succ_iff.mp p₀.2
    have hcp := diagClass_cup_crossProd_eval D (Nat.sub_le d p₀.1)
      (poincareDualBasis d M p₀ i₀) (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hp₀).symm (cohomBasis d M p₀.1 j₀))
    have hcc : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (a : topCohomology M (d - p₀.1)) (b : topCohomology M q₁),
        crossProd a (Mod2CapProduct.cohomologyCast (topSSet M) hq b) =
          Mod2CapProduct.cohomologyCast (topSSet (M × M)) (congrArg ((d - p₀.1) + ·) hq) (crossProd a b) := by
      rintro _ _ rfl _ _; rfl
    rw [hcc, cohomologyCast_trans_sset] at hcp
    refine hcp.trans ?_
    have hR : Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.sub_le d p₀.1))
          (cup (topSSet M) (poincareDualBasis d M p₀ i₀)
            (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hp₀).symm (cohomBasis d M p₀.1 j₀))) =
        Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hp₀)
          (cup (topSSet M) (cohomBasis d M p₀.1 j₀) (poincareDualBasis d M p₀ i₀)) := by
      rw [cup_cohomologyCast_right, cohomologyCast_trans_sset, ← cup_comm_sset, cohomologyCast_trans_sset]
    rw [hR]; exact poincareDualBasis_pair d M p₀ j₀ i₀
  have h2 : evalMM d M (cup (topSSet (M × M))
      (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.sub_add_cancel (Nat.lt_succ_iff.mp p₀.2))
        (crossProd (poincareDualBasis d M p₀ i₀) (cohomBasis d M p₀.1 j₀))) S_diag) =
      if j₀ = i₀ then 1 else 0 := by
    simp only [S_diag, map_sum, evalMM_cup_dualBasis_crossProd]
    rw [Finset.sum_eq_single p₀ (fun p _ hp => by simp [dif_neg hp]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  rw [h1, h2, zmod2_add_self]

end DualBasis

/-! ### 3. Wu's Theorem for the Tangent Bundle (Milnor–Stasheff Theorem 11.14) -/

private lemma crossProd_cohomologyCast_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a₁ a₂ q : ℕ} (ha : a₁ = a₂) (u : topCohomology X a₁) (v : topCohomology Y q) :
    crossProd (Mod2CapProduct.cohomologyCast (topSSet X) ha u) v =
      Mod2CapProduct.cohomologyCast (topSSet (X × Y)) (congrArg (· + q) ha) (crossProd u v) := by
  subst ha; rfl

private lemma evalMM_one_cross_sq_term
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {n : ℕ} (hn : n ≤ d) (x : topCohomology M (d - n))
    (p : Fin (d + 1)) (i : Fin (Module.finrank (ZMod 2) (topCohomology M p.1))) (r : Fin (n + 1)) :
    evalMM d M (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (by omega : (0 + (d - n)) + (d + n) = d + d)
      (cup (topSSet (M × M)) (crossProd (cohomologyOne (topSSet M)) x)
        (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (congrArg (· + n) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2)))
          (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (by have := r.isLt; omega)
            (crossProd (ssetSq (topSSet M) p.1 r.1 (cohomBasis d M p.1 i))
              (ssetSq (topSSet M) (d - p.1) (n - r.1) (poincareDualBasis d M p i))))))) =
    if h : p.1 + r.1 = d then
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) h (ssetSq (topSSet M) p.1 r.1 (cohomBasis d M p.1 i))) *
        evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (by have := p.isLt; have := r.isLt; omega)
          (cup (topSSet M) x (ssetSq (topSSet M) (d - p.1) (n - r.1) (poincareDualBasis d M p i))))
    else 0 := by
  rw [cup_cohomologyCast_right, cup_cohomologyCast_right, cohomologyCast_trans_sset, cohomologyCast_trans_sset]
  have hmul := crossProd_cup_crossProd (cohomologyOne (topSSet M)) x
    (ssetSq (topSSet M) p.1 r.1 (cohomBasis d M p.1 i)) (ssetSq (topSSet M) (d - p.1) (n - r.1) (poincareDualBasis d M p i))
  have h1 : Mod2CapProduct.cohomologyCast (topSSet (M × M))
      (by have := p.isLt; have := r.isLt; omega : (0 + (d - n)) + ((p.1 + r.1) + ((d - p.1) + (n - r.1))) = d + d)
      (cup (topSSet (M × M)) (crossProd (cohomologyOne (topSSet M)) x)
        (crossProd (ssetSq (topSSet M) p.1 r.1 (cohomBasis d M p.1 i))
          (ssetSq (topSSet M) (d - p.1) (n - r.1) (poincareDualBasis d M p i)))) =
      Mod2CapProduct.cohomologyCast (topSSet (M × M))
        (by have := p.isLt; have := r.isLt; omega : (p.1 + r.1) + ((d - n) + ((d - p.1) + (n - r.1))) = d + d)
        (crossProd (ssetSq (topSSet M) p.1 r.1 (cohomBasis d M p.1 i))
          (cup (topSSet M) x (ssetSq (topSSet M) (d - p.1) (n - r.1) (poincareDualBasis d M p i)))) := by
    have h3 := crossProd_cohomologyCast_left (Nat.zero_add (p.1 + r.1))
      (cup (topSSet M) (cohomologyOne (topSSet M)) (ssetSq (topSSet M) p.1 r.1 (cohomBasis d M p.1 i)))
      (cup (topSSet M) x (ssetSq (topSSet M) (d - p.1) (n - r.1) (poincareDualBasis d M p i)))
    rw [cup_one_left_sset] at h3; rw [h3, ← hmul, cohomologyCast_trans_sset, cohomologyCast_trans_sset]
  rw [h1, evalMM_crossProd_eq]

set_option maxHeartbeats 400000 in
private lemma evalMM_one_cross_sq_sum_dualBasis
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {n : ℕ} (hn : n ≤ d) (x : topCohomology M (d - n)) :
    evalMM d M
      (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (by omega : (0 + (d - n)) + (d + n) = d + d)
        (cup (topSSet (M × M)) (crossProd (cohomologyOne (topSSet M)) x)
          (ssetSq (topSSet (M × M)) d n
            (∑ p : Fin (d + 1), ∑ i,
              Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2))
                (crossProd (cohomBasis d M p.1 i) (poincareDualBasis d M p i)))))) =
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hn)
        (cup (topSSet M) ((topCohomologyEquivSingular M n).symm (swClass d M n)) x)) := by
  simp_rw [map_sum, ssetSq_cohomologyCast, ssetSq_crossProd_cartan, map_sum]
  refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
    evalMM_one_cross_sq_term d M hn x p i r).trans ?_
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  have hcollapse : ∀ r : Fin (n + 1),
      (∑ p : Fin (d + 1), ∑ i,
        if h : p.1 + r.1 = d then
          evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) h (ssetSq (topSSet M) p.1 r.1 (cohomBasis d M p.1 i))) *
            evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (by have := p.isLt; have := r.isLt; omega)
              (cup (topSSet M) x (ssetSq (topSSet M) (d - p.1) (n - r.1) (poincareDualBasis d M p i))))
        else 0) =
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (by have := r.isLt; omega : (r.1 + (n - r.1)) + (d - n) = d)
        (cup (topSSet M) (ssetSq (topSSet M) r.1 (n - r.1) (topWuClass d M r.1)) x)) := fun r => by
    have hr : r.1 ≤ d := by have := r.isLt; omega
    let p_r : Fin (d + 1) := ⟨d - r.1, by omega⟩
    rw [Finset.sum_eq_single p_r (fun p _ hp => Finset.sum_eq_zero fun i _ =>
        dif_neg fun h => hp (Fin.ext (by dsimp [p_r]; omega))) (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [p_r, Nat.sub_add_cancel hr, ↓reduceDIte]
    have hwu_term : ∀ i,
        evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_add_cancel hr)
          (ssetSq (topSSet M) (d - r.1) r.1 (cohomBasis d M (d - r.1) i))) =
        evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.sub_le d r.1))
          (cup (topSSet M) (cohomBasis d M (d - r.1) i)
            (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hr).symm (topWuClass d M r.1)))) := fun i => by
      rw [← topWuClass_spec d M hr, cup_cohomologyCast_right, cohomologyCast_trans_sset,
        ← cup_comm_sset, cohomologyCast_trans_sset]
    simp_rw [hwu_term]
    let L : topCohomology M (d - (d - r.1)) →ₗ[ZMod 2] ZMod 2 :=
      ((evalM d M).comp (Mod2CapProduct.cohomologyCast (topSSet M)
        (by have := r.isLt; omega : (d - n) + ((d - (d - r.1)) + (n - r.1)) = d)).toLinearMap).comp
        ((cup (topSSet M) x).comp (ssetSq (topSSet M) (d - (d - r.1)) (n - r.1)))
    have hlin : (∑ i, evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.sub_le d r.1))
          (cup (topSSet M) (cohomBasis d M (d - r.1) i)
            (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hr).symm (topWuClass d M r.1)))) *
          L (poincareDualBasis d M p_r i)) =
        L (∑ i, evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le (Nat.sub_le d r.1))
          (cup (topSSet M) (cohomBasis d M (d - r.1) i)
            (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hr).symm (topWuClass d M r.1)))) •
          poincareDualBasis d M p_r i) := by rw [map_sum]; simp only [map_smul, smul_eq_mul]
    change (∑ i, _ * L (poincareDualBasis d M p_r i)) = _
    rw [hlin, dualBasis_reconstruct d M p_r]
    change evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) _
      (cup (topSSet M) x (ssetSq (topSSet M) (d - (d - r.1)) (n - r.1)
        (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.sub_sub_self hr).symm (topWuClass d M r.1))))) = _
    rw [ssetSq_cohomologyCast, cup_cohomologyCast_right, cohomologyCast_trans_sset, ← cup_comm_sset, cohomologyCast_trans_sset]
  refine (Finset.sum_congr rfl fun r _ => hcollapse r).trans ?_
  rw [topSWClass_eq_sum d M n, map_sum, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_equiv (Fin.revPerm) (fun _ => by simp) fun r _ => ?_
  rw [cup_cohomologyCast_left, cohomologyCast_trans_sset]
  have hcongr : ∀ {a₁ a₂ b₁ b₂ : ℕ} (_ha : a₁ = a₂) (_hb : b₁ = b₂)
      (h1 : (a₁ + b₁) + (d - n) = d) (h2 : (a₂ + b₂) + (d - n) = d),
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) h1 (cup (topSSet M) (ssetSq (topSSet M) a₁ b₁ (topWuClass d M a₁)) x)) =
      evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) h2 (cup (topSSet M) (ssetSq (topSSet M) a₂ b₂ (topWuClass d M a₂)) x)) := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  exact hcongr (by simp [Fin.revPerm, Fin.rev]; omega) (by simp [Fin.revPerm, Fin.rev]) _ _

/-- **Wu's Theorem for the Tangent Bundle (Milnor–Stasheff Theorem 11.14):**
for every closed smooth `d`-manifold `M` and every `n : ℕ`, the geometric tangent-bundle
Stiefel–Whitney class `w_n(TM) = Φ⁻¹(Sq^n U_{TM})` agrees with the Poincaré-duality Wu-formula
Stiefel–Whitney class `swClass d M n = ∑_{i=0}^n Sq^i v_{n-i}(M)`. -/
theorem wu_theorem_tangentBundle
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) (∞ : WithTop ℕ∞) M] [BoundarylessManifold (𝓡 d) M] (n : ℕ) :
    PoincareDuality.topCohomologyEquivSingular M n
      (ThomCohomology.bundleSWClass d (TangentSpace (𝓡 d)) n) =
      SmoothWuAndStiefelWhitney.swClass d M n := by
  by_cases hn : n ≤ d
  · obtain ⟨D⟩ := exists_diagTubularData d M
    apply (topCohomologyEquivSingular M n).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply zmod2_eq_of_add_eq_zero
    refine evalM_poincare_nondeg d M hn _ fun x => ?_
    rw [map_add, LinearMap.add_apply, map_add, map_add]
    let E : ZMod 2 := evalMM d M
      (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (by omega : (0 + (d - n)) + (d + n) = d + d)
        (cup (topSSet (M × M)) (crossProd (cohomologyOne (topSSet M)) x)
          (ssetSq (topSSet (M × M)) d n (diagClass D))))
    have hWay1 : E = evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hn)
        (cup (topSSet M) (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n) x)) := by
      dsimp only [E]
      rw [ssetSq_diagClass D n, ← crossProd_one_right (Y := M) (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n)]
      have hassoc : Mod2CapProduct.cohomologyCast (topSSet (M × M)) (by omega : (0 + (d - n)) + (d + n) = d + d)
            (cup (topSSet (M × M)) (crossProd (cohomologyOne (topSSet M)) x)
              (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_comm n d)
                (cup (topSSet (M × M)) (crossProd (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n) (cohomologyOne (topSSet M)))
                  (diagClass D)))) =
          cup (topSSet (M × M))
            (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le hn)
              (crossProd (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n) x)) (diagClass D) := by
        rw [cup_cohomologyCast_right, cohomologyCast_trans_sset, ← cup_assoc_sset, cohomologyCast_trans_sset]
        have hmul := crossProd_cup_crossProd (cohomologyOne (topSSet M)) x
          (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n) (cohomologyOne (topSSet M))
        have hinner : Mod2CapProduct.cohomologyCast (topSSet (M × M)) (by omega : (0 + (d - n)) + (n + 0) = d)
              (cup (topSSet (M × M)) (crossProd (cohomologyOne (topSSet M)) x)
                (crossProd (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n) (cohomologyOne (topSSet M)))) =
            Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le hn)
              (crossProd (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n) x) := by
          have h2 := crossProd_cohomologyCast_left (Nat.zero_add n)
            (cup (topSSet M) (cohomologyOne (topSSet M)) (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) n)) x
          rw [cup_one_left_sset] at h2
          rw [cup_one_right_sset] at hmul
          rw [h2, ← hmul, cohomologyCast_trans_sset, cohomologyCast_trans_sset]
        rw [← hinner, cup_cohomologyCast_left]
      rw [hassoc]; exact diagClass_cup_crossProd_eval D hn _ x
    have hWay2 : E = evalM d M (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hn)
        (cup (topSSet M) ((topCohomologyEquivSingular M n).symm (swClass d M n)) x)) := by
      dsimp only [E]; rw [diagClass_eq_sum_dualBasis d M D]; exact evalMM_one_cross_sq_sum_dualBasis d M hn x
    rw [← hWay1, hWay2, zmod2_add_self]
  · have hgt : d < n := Nat.lt_of_not_ge hn
    rw [bundleSWClass_of_gt d (TangentSpace (𝓡 d) (M := M)) hgt, map_zero]
    have := manifold_cohomology_vanish_gt d M n hgt
    exact Subsingleton.elim _ _

/-! ### 4. Non-Vacuous Sanity Checks on `ℝℙ²` and `S^n` -/

/-- Sanity check on smooth `ℝℙ²`: Wu's theorem identifies the geometric tangent-bundle
Stiefel–Whitney classes `w_1(T ℝℙ²) = x` and `w_2(T ℝℙ²) = x² ≠ 0`. -/
theorem realProj2_bundleSWClass_values :
    PoincareDuality.topCohomologyEquivSingular (RealProjManifold 2) 1
        (ThomCohomology.bundleSWClass 2 (TangentSpace (𝓡 2)) 1) = rp2ClassX ∧
    PoincareDuality.topCohomologyEquivSingular (RealProjManifold 2) 2
        (ThomCohomology.bundleSWClass 2 (TangentSpace (𝓡 2)) 2) = rp2ClassX2 ∧
    ThomCohomology.bundleSWClass 2 (TangentSpace (𝓡 2) (M := RealProjManifold 2)) 2 ≠ 0 := by
  have heval := manifoldEval_ne_zero 2 (RealProjManifold 2)
  have hwu := rp2_wuClassOfDuality_values (manifoldEval 2 (RealProjManifold 2)) heval
  have hv1 : wuClass 2 (RealProjManifold 2) 1 = rp2ClassX := hwu.2.1
  have hv2 : wuClass 2 (RealProjManifold 2) 2 = 0 := hwu.2.2 2 (le_refl 2)
  have hw1 : swClass 2 (RealProjManifold 2) 1 = rp2ClassX := by
    rw [swClass, swClassOfDuality, Fin.sum_univ_two]
    change SingularCohomology.cohomologyCast rp2Top (ZMod 2) _ (topSq rp2Top 1 0 (wuClass 2 (RealProjManifold 2) 1)) +
      SingularCohomology.cohomologyCast rp2Top (ZMod 2) _ (topSq rp2Top 0 1 (wuClass 2 (RealProjManifold 2) 0)) = rp2ClassX
    rw [hv1, topSq_zero, topSq_of_gt rp2Top (by decide : 0 < 1), map_zero, add_zero]; rfl
  have hw2 : swClass 2 (RealProjManifold 2) 2 = rp2ClassX2 := by
    rw [swClass, swClassOfDuality, Fin.sum_univ_three]
    change SingularCohomology.cohomologyCast rp2Top (ZMod 2) _ (topSq rp2Top 2 0 (wuClass 2 (RealProjManifold 2) 2)) +
      SingularCohomology.cohomologyCast rp2Top (ZMod 2) _ (topSq rp2Top 1 1 (wuClass 2 (RealProjManifold 2) 1)) +
      SingularCohomology.cohomologyCast rp2Top (ZMod 2) _ (topSq rp2Top 0 2 (wuClass 2 (RealProjManifold 2) 0)) = rp2ClassX2
    rw [hv2, hv1, map_zero, map_zero, zero_add, topSq_of_gt rp2Top (by decide : 0 < 2), map_zero, add_zero, rp2_topSq_1_x]
  have h1 := (wu_theorem_tangentBundle 2 (RealProjManifold 2) 1).trans hw1
  have h2 := (wu_theorem_tangentBundle 2 (RealProjManifold 2) 2).trans hw2
  refine ⟨h1, h2, fun h0 => rp2ClassX2_ne_zero ?_⟩
  rw [← h2, h0, map_zero]

/-- Sanity check on smooth spheres `S^n`: all positive-degree tangent-bundle Stiefel–Whitney
classes vanish (`w_k(T S^n) = 0` for every `k > 0`). -/
theorem smoothSphere_bundleSWClass_eq_zero (n k : ℕ) (hk : 0 < k) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    ThomCohomology.bundleSWClass n (TangentSpace (𝓡 n) (M := SmoothSphere n)) k = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  by_cases hkn : k ≤ n
  · apply (PoincareDuality.topCohomologyEquivSingular (SmoothSphere n) k).injective
    rw [map_zero, wu_theorem_tangentBundle n (SmoothSphere n) k, swClass, swClassOfDuality]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : k - i.1 = 0
    · have hi : 0 < i.1 := by have := i.isLt; omega
      rw [topSq_of_gt (TopCat.of (SmoothSphere n)) (by omega : k - i.1 < i.1), map_zero]
    · by_cases hlt : k - i.1 < n
      · have := (PoincareDuality.topCohomologyEquivSingular (SmoothSphere n) (k - i.1)).toEquiv.subsingleton_congr.mp
          (ComplexProj.sphere_cohomology_lt_subsingleton n (k - i.1) (by omega) hlt)
        rw [Subsingleton.elim (wuClassOfDuality _ _ _ _ _ (k - i.1)) 0, map_zero, map_zero]
      · have h2 : n < 2 * (k - i.1) := by omega
        rw [wuClassOfDuality_of_two_mul_gt _ _ _ _ _ h2, map_zero, map_zero]
  · exact bundleSWClass_of_gt n (TangentSpace (𝓡 n) (M := SmoothSphere n)) (Nat.lt_of_not_ge hkn)

end SymmetryPhysics.Topology.GeometricBordism.WuTheorem
