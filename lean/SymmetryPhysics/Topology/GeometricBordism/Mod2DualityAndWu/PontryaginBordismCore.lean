/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodRelativeCoboundary

/-!
# Pontryagin's Theorem Core: Vanishing of Stiefel–Whitney Numbers on Boundaries

This module establishes the simplicial-pair algebraic-topological core of Pontryagin's theorem on
the vanishing of mod-2 Stiefel–Whitney numbers on boundaries, built directly on `Mod2CapProduct`
and `SteenrodRelativeCoboundary`:

1. **Simplicial pair adjointness, exactness, and mod-2 cup commutativity:**
   - `cup_comm`: graded commutativity of `Mod2CapProduct.cup`,
   - `relKronecker_coboundaryConnect`: `⟨δ^* x, z⟩_{S,A} = ⟨x, ∂_* z⟩_A`,
   - `coboundaryConnect_comp_cohomologyMap`: `δ^* (i^* a) = 0`,
   - `exists_cohomologyMap_of_coboundaryConnect_eq_zero`: `δ^* x = 0 → ∃ a, i^* a = x`.
2. **Pullback of Wu classes, Stiefel–Whitney classes, and Pontryagin vanishing:**
   - `wuClass_mem_range_pullback`: under Lefschetz right-nondegeneracy on `(S, A, μW)`, every Wu
     class `v_k ∈ H^k(A; 𝔽₂)` lies in `im(i^* : H^k(S; 𝔽₂) → H^k(A; 𝔽₂))`,
   - `swOfWu`, `swProdOfWu`, `swNumber`: Stiefel–Whitney classes and numbers built from a Wu family
     via Wu's formula `w_n = ∑_{i=0}^n Sq^i (v_{n-i})`,
   - `swOfWu_mem_range_pullback`, `swProdOfWu_mem_range_pullback`,
   - `pontryagin_swNumber_vanish_of_lefschetz`: every Stiefel–Whitney number of `(A, ∂_* μW)` vanishes.
3. **Non-vacuous sanity checks:** concrete verifications on `(Δ[2], ∂Δ[2])` and `(Δ[1], ∂Δ[1])`,
   discharging every hypothesis of `pontryagin_swNumber_vanish_of_lefschetz`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginBordism

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open scoped BigOperators

universe u

/-! ### 1. Simplicial Pair Adjointness, Exactness, and Mod-2 Cup Commutativity -/

@[simp] lemma cohomologyCast_rfl (S : SSet.{u}) {n : ℕ} (x : Cohomology S n) :
    cohomologyCast S rfl x = x := rfl

lemma cohomologyCast_trans (S : SSet.{u}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n)
    (x : Cohomology S k) :
    cohomologyCast S h₂ (cohomologyCast S h₁ x) = cohomologyCast S (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma cohomologyMap_cast {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {m n : ℕ} (h : m = n)
    (x : Cohomology S₂ m) :
    cohomologyMap f n (cohomologyCast S₂ h x) = cohomologyCast S₁ h (cohomologyMap f m x) := by
  subst h; rfl

lemma cohomologyMap_one {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) :
    cohomologyMap f 0 (cohomologyOne S₂) = cohomologyOne S₁ := rfl

lemma homologyKronecker_homologyMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ)
    (x : Cohomology S₂ n) (z : Homology S₁ n) :
    homologyKronecker S₂ n x (homologyMap f n z) =
      homologyKronecker S₁ n (cohomologyMap f n x) z :=
  Quotient.inductionOn' x fun α => Quotient.inductionOn' z fun c => kronecker_chainMap f n α.1 c.1

lemma relCohomologyCast_coboundaryConnect (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ} (h : m = n)
    (x : Cohomology (A : SSet.{u}) m) :
    relCohomologyCast S A (congrArg (· + 1) h) (coboundaryConnect S A m x) =
      coboundaryConnect S A n (cohomologyCast (A : SSet.{u}) h x) := by
  subst h; rfl

private lemma ssetCohomologyEquiv_cup (S : SSet.{u}) {p q : ℕ}
    (x : Cohomology S p) (y : Cohomology S q) :
    ssetCohomologyEquiv S (p + q) (cup S x y) =
      SteenrodSquares.cohomologyCup (ssetToFaceComplex S) p q
        (ssetCohomologyEquiv S p x) (ssetCohomologyEquiv S q y) := by
  refine Quotient.inductionOn' x fun α => Quotient.inductionOn' y fun β => ?_
  change SimplicialOrderFaces.cohomologyClass (cochainCup S α.1 β.1) _ =
    SimplicialOrderFaces.cohomologyClass (cupIAt (ssetToFaceComplex S) p q 0 (p + q) α.1 β.1) _
  simp only [cupIAt_zero_eq_cochainCup]

private lemma ssetCohomologyEquiv_cast (S : SSet.{u}) {m n : ℕ} (h : m = n)
    (x : Cohomology S m) :
    ssetCohomologyEquiv S n (cohomologyCast S h x) =
      SteenrodSquares.cohomologyCast h (ssetCohomologyEquiv S m x) := by
  subst h; rfl

/-- Graded commutativity of the mod-2 simplicial cup product on `Mod2CapProduct.Cohomology`. -/
theorem cup_comm (S : SSet.{u}) {p q : ℕ} (x : Cohomology S p) (y : Cohomology S q) :
    cup S x y = cohomologyCast S (Nat.add_comm q p) (cup S y x) := by
  apply (ssetCohomologyEquiv S (p + q)).injective
  rw [ssetCohomologyEquiv_cup, ssetCohomologyEquiv_cast, ssetCohomologyEquiv_cup]
  exact SteenrodSquares.cohomologyCup_comm (ssetToFaceComplex S) p q _ _

/-- Kronecker adjointness between the simplicial pair connecting homomorphisms `δ^*` and `∂_*`:
`⟨δ^* x, z⟩_{S,A} = ⟨x, ∂_* z⟩_A`. -/
theorem relKronecker_coboundaryConnect (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (x : Cohomology (A : SSet.{u}) n) (z : RelHomology S A (n + 1)) :
    relKronecker S A (n + 1) (coboundaryConnect S A n x) z =
      homologyKronecker (A : SSet.{u}) n x (boundaryConnect S A n z) := by
  refine Quotient.inductionOn' x fun α => Quotient.inductionOn' z fun c => ?_
  have hspec : chainMap A.ι n (Classical.choose c.2) = boundary S n c.1 := Classical.choose_spec c.2
  calc kronecker S (n + 1) (coboundary S n (extendZero S A n α.1)) c.1
      = kronecker S n (extendZero S A n α.1) (boundary S n c.1) := kronecker_coboundary ..
    _ = kronecker S n (extendZero S A n α.1) (chainMap A.ι n (Classical.choose c.2)) :=
        congrArg _ hspec.symm
    _ = kronecker (A : SSet.{u}) n α.1 (Classical.choose c.2) := by
        rw [kronecker_chainMap, cochainMap_extendZero]

/-- Composition of restriction and the cohomology connecting homomorphism vanishes:
`δ^* (i^* a) = 0`. -/
theorem coboundaryConnect_comp_cohomologyMap (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (a : Cohomology S n) :
    coboundaryConnect S A n (cohomologyMap A.ι n a) = 0 := by
  refine Quotient.inductionOn' a fun α => ?_
  have hrel : extendZero S A n (cochainMap A.ι n α.1) - α.1 ∈ relCochains S A n := by
    change cochainMap A.ι n (extendZero S A n (cochainMap A.ι n α.1) - α.1) = 0
    rw [map_sub, cochainMap_extendZero, sub_self]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hrel⟩, Subtype.ext ?_⟩
  change coboundary S n (extendZero S A n (cochainMap A.ι n α.1) - α.1) =
    coboundary S n (extendZero S A n (cochainMap A.ι n α.1))
  rw [map_sub, show coboundary S n α.1 = 0 from α.2, sub_zero]

/-- Exactness at `H^n(A; 𝔽₂)` in the simplicial pair cohomology sequence:
if `δ^* x = 0`, then `x = i^* a` for some `a ∈ H^n(S; 𝔽₂)`. -/
theorem exists_cohomologyMap_of_coboundaryConnect_eq_zero (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (x : Cohomology (A : SSet.{u}) n) (hx : coboundaryConnect S A n x = 0) :
    ∃ a : Cohomology S n, cohomologyMap A.ι n a = x := by
  refine Quotient.inductionOn' x (fun α hα => ?_) hx
  rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨r, hr⟩
  have hδ : coboundary S n r.1 = coboundary S n (extendZero S A n α.1) := congrArg Subtype.val hr
  have hcoc : extendZero S A n α.1 - r.1 ∈ cocycles S n := by
    change coboundary S n (extendZero S A n α.1 - r.1) = 0; rw [map_sub, hδ, sub_self]
  refine ⟨cohomologyMk S n ⟨extendZero S A n α.1 - r.1, hcoc⟩, ?_⟩
  change cohomologyMk (A : SSet.{u}) n _ = cohomologyMk (A : SSet.{u}) n α
  congr 1; refine Subtype.ext ?_
  change cochainMap A.ι n (extendZero S A n α.1 - r.1) = α.1
  rw [map_sub, cochainMap_extendZero, show cochainMap A.ι n r.1 = 0 from r.2, sub_zero]

/-! ### 2. Pullback of Wu Classes, Stiefel–Whitney Classes, and Pontryagin Vanishing -/

/-- Lefschetz right-nondegeneracy hypothesis for a pair `(S, A)` with relative fundamental class
`μW ∈ H_{d+1}(S, A; 𝔽₂)`. -/
abbrev LefschetzRightNondeg (S : SSet.{u}) (A : S.Subcomplex) (d : ℕ)
    (μW : RelHomology S A (d + 1)) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ d + 1) (z : RelCohomology S A j),
    (∀ a : Cohomology S (d + 1 - j),
      relKronecker S A (d + 1)
        (relCohomologyCast S A (Nat.sub_add_cancel hj) (cupRelRight S A a z)) μW = 0) →
    z = 0

/-- `v_k ∈ H^k(S; 𝔽₂)` satisfies the `k`-th Wu duality relation with respect to `μ ∈ H_d(S; 𝔽₂)`:
`⟨v_k ⌣ y, μ⟩ = ⟨Sq^k y, μ⟩` for all `y ∈ H^{d-k}(S; 𝔽₂)`. -/
abbrev IsWuClass (S : SSet.{u}) {d k : ℕ} (hk : k ≤ d) (μ : Homology S d)
    (v_k : Cohomology S k) : Prop :=
  ∀ y : Cohomology S (d - k),
    homologyKronecker S d (cohomologyCast S (Nat.add_sub_of_le hk) (cup S v_k y)) μ =
      homologyKronecker S d (cohomologyCast S (Nat.sub_add_cancel hk) (ssetSq S (d - k) k y)) μ

/-- **Pullback of Wu classes to the bounding space:** under Lefschetz right-nondegeneracy for
`(S, A, μW)`, every Wu class `v_k ∈ H^k(A; 𝔽₂)` with respect to `μA = ∂_* μW` lifts to
`H^k(S; 𝔽₂)`. -/
theorem wuClass_mem_range_pullback (S : SSet.{u}) (A : S.Subcomplex) (d : ℕ)
    (μW : RelHomology S A (d + 1)) (hLD : LefschetzRightNondeg S A d μW)
    {k : ℕ} (hk : k ≤ d) (v_k : Cohomology (A : SSet.{u}) k)
    (hWu : IsWuClass (A : SSet.{u}) hk (boundaryConnect S A d μW) v_k) :
    ∃ V_k : Cohomology S k, cohomologyMap A.ι k V_k = v_k := by
  refine exists_cohomologyMap_of_coboundaryConnect_eq_zero S A k v_k ?_
  refine hLD (k + 1) (Nat.succ_le_succ hk) (coboundaryConnect S A k v_k) fun a => ?_
  have hstep : ∀ (m : ℕ) (hm : m = d - k) (b : Cohomology S m) (hmd : m + (k + 1) = d + 1),
      relKronecker S A (d + 1)
        (relCohomologyCast S A hmd (cupRelRight S A b (coboundaryConnect S A k v_k))) μW = 0 := by
    rintro _ rfl b hmd
    have hcup := (coboundaryConnect_cup S A b v_k).symm
    calc relKronecker S A (d + 1)
          (relCohomologyCast S A hmd (cupRelRight S A b (coboundaryConnect S A k v_k))) μW
        = relKronecker S A (d + 1)
            (relCohomologyCast S A (congrArg (· + 1) (Nat.sub_add_cancel hk))
              (coboundaryConnect S A ((d - k) + k)
                (cup (A : SSet.{u}) (cohomologyMap A.ι (d - k) b) v_k))) μW := by rw [hcup]
      _ = relKronecker S A (d + 1)
            (coboundaryConnect S A d (cohomologyCast (A : SSet.{u}) (Nat.sub_add_cancel hk)
              (cup (A : SSet.{u}) (cohomologyMap A.ι (d - k) b) v_k))) μW := by
          rw [relCohomologyCast_coboundaryConnect]
      _ = homologyKronecker (A : SSet.{u}) d
            (cohomologyCast (A : SSet.{u}) (Nat.sub_add_cancel hk)
              (cup (A : SSet.{u}) (cohomologyMap A.ι (d - k) b) v_k))
            (boundaryConnect S A d μW) := relKronecker_coboundaryConnect S A d _ μW
      _ = homologyKronecker (A : SSet.{u}) d
            (cohomologyCast (A : SSet.{u}) (Nat.add_sub_of_le hk)
              (cup (A : SSet.{u}) v_k (cohomologyMap A.ι (d - k) b)))
            (boundaryConnect S A d μW) := by
          rw [cup_comm (A : SSet.{u}) (cohomologyMap A.ι (d - k) b) v_k, cohomologyCast_trans]
      _ = homologyKronecker (A : SSet.{u}) d
            (cohomologyCast (A : SSet.{u}) (Nat.sub_add_cancel hk)
              (ssetSq (A : SSet.{u}) (d - k) k (cohomologyMap A.ι (d - k) b)))
            (boundaryConnect S A d μW) := hWu (cohomologyMap A.ι (d - k) b)
      _ = homologyKronecker (A : SSet.{u}) d
            (cohomologyMap A.ι d (cohomologyCast S (Nat.sub_add_cancel hk) (ssetSq S (d - k) k b)))
            (boundaryConnect S A d μW) := by
          rw [← cohomologyMap_ssetSq A.ι (d - k) k b, ← cohomologyMap_cast A.ι]
      _ = relKronecker S A (d + 1)
            (coboundaryConnect S A d
              (cohomologyMap A.ι d
                (cohomologyCast S (Nat.sub_add_cancel hk) (ssetSq S (d - k) k b)))) μW :=
          (relKronecker_coboundaryConnect S A d _ μW).symm
      _ = 0 := by rw [coboundaryConnect_comp_cohomologyMap, map_zero, LinearMap.zero_apply]
  exact hstep (d + 1 - (k + 1)) (Nat.succ_sub_succ_eq_sub d k) a
    (Nat.sub_add_cancel (Nat.succ_le_succ hk))

/-- Stiefel–Whitney class `w_n := ∑_{i=0}^n Sq^i (v_{n-i}) ∈ H^n(S; 𝔽₂)` determined by a Wu
family `v` via Wu's formula. -/
def swOfWu (S : SSet.{u}) (v : ∀ k, Cohomology S k) (n : ℕ) : Cohomology S n :=
  ∑ i : Fin (n + 1),
    cohomologyCast S (Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt))
      (ssetSq S (n - i.1) i.1 (v (n - i.1)))

/-- Product of Stiefel–Whitney classes `w_{i_1} ⌣ ⋯ ⌣ w_{i_r} ∈ H^{∑ I}(S; 𝔽₂)` determined by a
Wu family `v`. -/
def swProdOfWu (S : SSet.{u}) (v : ∀ k, Cohomology S k) (I : List ℕ) : Cohomology S I.sum :=
  match I with
  | [] => cohomologyOne S
  | k :: ks => cup S (swOfWu S v k) (swProdOfWu S v ks)

/-- Mod-2 Stiefel–Whitney number `⟨w_{i_1} ⌣ ⋯ ⌣ w_{i_r}, μ⟩ ∈ 𝔽₂`. -/
noncomputable def swNumber (S : SSet.{u}) {d : ℕ} (v : ∀ k, Cohomology S k)
    (μ : Homology S d) (I : List ℕ) (hI : I.sum = d) : ZMod 2 :=
  homologyKronecker S d (cohomologyCast S hI (swProdOfWu S v I)) μ

lemma swOfWu_natural {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂)
    (v₁ : ∀ k, Cohomology S₁ k) (v₂ : ∀ k, Cohomology S₂ k)
    (hv : ∀ k, cohomologyMap f k (v₂ k) = v₁ k) (n : ℕ) :
    cohomologyMap f n (swOfWu S₂ v₂ n) = swOfWu S₁ v₁ n := by
  unfold swOfWu; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cohomologyMap_cast, cohomologyMap_ssetSq, hv]

lemma swProdOfWu_natural {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂)
    (v₁ : ∀ k, Cohomology S₁ k) (v₂ : ∀ k, Cohomology S₂ k)
    (hv : ∀ k, cohomologyMap f k (v₂ k) = v₁ k) (I : List ℕ) :
    cohomologyMap f I.sum (swProdOfWu S₂ v₂ I) = swProdOfWu S₁ v₁ I := by
  induction I with
  | nil => exact cohomologyMap_one f
  | cons k ks ih =>
    change cohomologyMap f (k + ks.sum) (cup S₂ (swOfWu S₂ v₂ k) (swProdOfWu S₂ v₂ ks)) =
      cup S₁ (swOfWu S₁ v₁ k) (swProdOfWu S₁ v₁ ks)
    rw [cohomologyMap_cup, swOfWu_natural f v₁ v₂ hv k, ih]

private lemma exists_wuFamily_lift (S : SSet.{u}) (A : S.Subcomplex) (d : ℕ)
    (μW : RelHomology S A (d + 1)) (hLD : LefschetzRightNondeg S A d μW)
    (v : ∀ k, Cohomology (A : SSet.{u}) k)
    (hWu : ∀ (k : ℕ) (hk : k ≤ d), IsWuClass (A : SSet.{u}) hk (boundaryConnect S A d μW) (v k))
    (hvan : ∀ k, d < k → v k = 0) :
    ∃ V : ∀ k, Cohomology S k, ∀ k, cohomologyMap A.ι k (V k) = v k := by
  have hall : ∀ k, ∃ V_k : Cohomology S k, cohomologyMap A.ι k V_k = v k := fun k => by
    by_cases hk : k ≤ d
    · exact wuClass_mem_range_pullback S A d μW hLD hk (v k) (hWu k hk)
    · exact ⟨0, by rw [map_zero, hvan k (Nat.lt_of_not_ge hk)]⟩
  exact ⟨fun k => Classical.choose (hall k), fun k => Classical.choose_spec (hall k)⟩

/-- Every Stiefel–Whitney class `w_n` of `A` lifts to `H^n(S; 𝔽₂)` under Lefschetz
right-nondegeneracy. -/
theorem swOfWu_mem_range_pullback (S : SSet.{u}) (A : S.Subcomplex) (d : ℕ)
    (μW : RelHomology S A (d + 1)) (hLD : LefschetzRightNondeg S A d μW)
    (v : ∀ k, Cohomology (A : SSet.{u}) k)
    (hWu : ∀ (k : ℕ) (hk : k ≤ d), IsWuClass (A : SSet.{u}) hk (boundaryConnect S A d μW) (v k))
    (hvan : ∀ k, d < k → v k = 0) (n : ℕ) :
    ∃ W_n : Cohomology S n, cohomologyMap A.ι n W_n = swOfWu (A : SSet.{u}) v n := by
  rcases exists_wuFamily_lift S A d μW hLD v hWu hvan with ⟨V, hV⟩
  exact ⟨swOfWu S V n, swOfWu_natural A.ι v V hV n⟩

/-- Every product of Stiefel–Whitney classes `w_{i_1} ⌣ ⋯ ⌣ w_{i_r}` of `A` lifts to `H^{∑ I}(S; 𝔽₂)`. -/
theorem swProdOfWu_mem_range_pullback (S : SSet.{u}) (A : S.Subcomplex) (d : ℕ)
    (μW : RelHomology S A (d + 1)) (hLD : LefschetzRightNondeg S A d μW)
    (v : ∀ k, Cohomology (A : SSet.{u}) k)
    (hWu : ∀ (k : ℕ) (hk : k ≤ d), IsWuClass (A : SSet.{u}) hk (boundaryConnect S A d μW) (v k))
    (hvan : ∀ k, d < k → v k = 0) (I : List ℕ) :
    ∃ W_I : Cohomology S I.sum, cohomologyMap A.ι I.sum W_I = swProdOfWu (A : SSet.{u}) v I := by
  rcases exists_wuFamily_lift S A d μW hLD v hWu hvan with ⟨V, hV⟩
  exact ⟨swProdOfWu S V I, swProdOfWu_natural A.ι v V hV I⟩

/-- **Pontryagin's Theorem (Algebraic-Topological Core):** if `(S, A, μW)` satisfies Lefschetz
right-nondegeneracy and `v` is a Wu family for `(A, ∂_* μW)` vanishing above degree `d`, then every
Stiefel–Whitney number of `A` vanishes. -/
theorem pontryagin_swNumber_vanish_of_lefschetz (S : SSet.{u}) (A : S.Subcomplex) (d : ℕ)
    (μW : RelHomology S A (d + 1)) (hLD : LefschetzRightNondeg S A d μW)
    (v : ∀ k, Cohomology (A : SSet.{u}) k)
    (hWu : ∀ (k : ℕ) (hk : k ≤ d), IsWuClass (A : SSet.{u}) hk (boundaryConnect S A d μW) (v k))
    (hvan : ∀ k, d < k → v k = 0) (I : List ℕ) (hI : I.sum = d) :
    homologyKronecker (A : SSet.{u}) d
      (cohomologyCast (A : SSet.{u}) hI (swProdOfWu (A : SSet.{u}) v I))
      (boundaryConnect S A d μW) = 0 := by
  rcases swProdOfWu_mem_range_pullback S A d μW hLD v hWu hvan I with ⟨W_I, hW⟩
  rw [← hW, ← cohomologyMap_cast A.ι hI W_I, ← relKronecker_coboundaryConnect,
    coboundaryConnect_comp_cohomologyMap, map_zero, LinearMap.zero_apply]

/-! ### 3. Concrete Non-Vacuous Sanity Checks -/

/-- Nonzero witness of `relKronecker_coboundaryConnect` and non-liftability on `(Δ[2], ∂Δ[2])`. -/
theorem stdSimplexTwo_pair_sanity :
    homologyKronecker (∂Δ[2] : SSet.{0}) 1 boundaryTwoEdge01Class
        (boundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 stdSimplexTwoFundClass) = 1 ∧
      ¬ ∃ a : Cohomology (Δ[2] : SSet.{0}) 1, cohomologyMap ∂Δ[2].ι 1 a = boundaryTwoEdge01Class := by
  have hpair : relKronecker (Δ[2] : SSet.{0}) ∂Δ[2] 2
      (coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class)
      stdSimplexTwoFundClass = 1 := by
    rw [stdSimplexTwo_relSq_coboundaryConnect_sanity.1]; exact stdSimplexTwo_relCap_sanity.1
  refine ⟨by rw [← relKronecker_coboundaryConnect]; exact hpair, ?_⟩
  rintro ⟨a, ha⟩
  have h0 : coboundaryConnect (Δ[2] : SSet.{0}) ∂Δ[2] 1 boundaryTwoEdge01Class = 0 := by
    rw [← ha]; exact coboundaryConnect_comp_cohomologyMap (Δ[2] : SSet.{0}) ∂Δ[2] 1 a
  rw [h0, map_zero, LinearMap.zero_apply] at hpair; exact absurd hpair (by decide)

/-- Fundamental 1-simplex of `Δ[1]`. -/
def stdSimplexOneTop : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objMk OrderHom.id

private lemma stdSimplexOne_boundary_mem :
    simplexChain (Δ[1] : SSet.{0}) stdSimplexOneTop ∈
      relCycles (Δ[1] : SSet.{0}) (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex) 1 := by
  change boundary (Δ[1] : SSet.{0}) 0 (simplexChain (Δ[1] : SSet.{0}) stdSimplexOneTop) ∈
    subcomplexChains (Δ[1] : SSet.{0}) ∂Δ[1] 0
  rw [simplexChain, boundary_single]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : (Δ[1] : SSet.{0}).δ i stdSimplexOneTop ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial
  exact ⟨Finsupp.single ⟨(Δ[1] : SSet.{0}).δ i stdSimplexOneTop, hmem⟩ 1,
    chainMap_single (S₁ := (∂Δ[1] : SSet.{0})) (S₂ := (Δ[1] : SSet.{0})) ∂Δ[1].ι 0
      ⟨(Δ[1] : SSet.{0}).δ i stdSimplexOneTop, hmem⟩ 1⟩

/-- Fundamental relative 1-homology class `μ₁ ∈ H_1(Δ[1], ∂Δ[1]; 𝔽₂)`. -/
noncomputable def stdSimplexOneFundClass :
    RelHomology (Δ[1] : SSet.{0}) (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex) 1 :=
  relHomologyMk (Δ[1] : SSet.{0}) ∂Δ[1] 1 ⟨simplexChain (Δ[1] : SSet.{0}) stdSimplexOneTop,
    stdSimplexOne_boundary_mem⟩

private lemma stdSimplexOne_oneSimplex_cases (σ : (Δ[1] : SSet.{0}) _⦋1⦌) :
    σ = stdSimplexOneTop ∨ σ ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
  let f : Fin 2 →o Fin 2 := SSet.stdSimplex.asOrderHom σ
  by_cases hsurj : Function.Surjective f
  · left
    have h01 : f 0 ≤ f 1 := f.monotone (by decide)
    have h0 : f 0 = 0 := by
      rcases hsurj 0 with ⟨i, hi⟩
      match i with
      | ⟨0, _⟩ => exact hi
      | ⟨1, _⟩ => exact le_antisymm (h01.trans (le_of_eq hi)) (Fin.zero_le _)
    have h1 : f 1 = 1 := by
      rcases hsurj 1 with ⟨i, hi⟩
      match i with
      | ⟨0, _⟩ => exact absurd (h0.symm.trans hi) (by decide)
      | ⟨1, _⟩ => exact hi
    apply SSet.stdSimplex.objEquiv.injective
    ext x; fin_cases x
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  · exact Or.inr hsurj

/-- Lefschetz right-nondegeneracy holds unconditionally for `(Δ[1], ∂Δ[1], μ₁)` (`d = 0`). -/
theorem stdSimplexOne_lefschetz_nondeg :
    LefschetzRightNondeg (Δ[1] : SSet.{0}) ∂Δ[1] 0 stdSimplexOneFundClass := by
  intro j hj z hz
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with rfl | rfl
  · refine Quotient.inductionOn' z fun α => ?_
    have h0 : α = 0 := Subtype.ext <| funext fun σ => by
      have hmem : σ ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
        rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial
      exact congrFun (show cochainMap ∂Δ[1].ι 0 α.1 = 0 from α.2.1) ⟨σ, hmem⟩
    rw [h0]; exact Submodule.Quotient.mk_zero _
  · refine Quotient.inductionOn' z (fun α hα => ?_) hz
    have htop : α.1 stdSimplexOneTop = 0 := by
      have h1 := hα (cohomologyOne (Δ[1] : SSet.{0}))
      change kronecker (Δ[1] : SSet.{0}) 1
        (cochainCast (Δ[1] : SSet.{0}) (Nat.zero_add 1)
          (cochainCup (Δ[1] : SSet.{0}) (cochainOne (Δ[1] : SSet.{0})) α.1))
        (simplexChain (Δ[1] : SSet.{0}) stdSimplexOneTop) = 0 at h1
      rwa [cochainCup_one_left, kronecker_simplexChain] at h1
    have h0 : α = 0 := Subtype.ext <| funext fun σ => by
      rcases stdSimplexOne_oneSimplex_cases σ with rfl | hmem
      · exact htop
      · exact congrFun (show cochainMap ∂Δ[1].ι 1 α.1 = 0 from α.2.1) ⟨σ, hmem⟩
    rw [h0]; exact Submodule.Quotient.mk_zero _

/-- Concrete non-vacuous application of `pontryagin_swNumber_vanish_of_lefschetz` on
`(Δ[1], ∂Δ[1])` (`d = 0`): every hypothesis holds, `v_0 = 1 ≠ 0`, and `⟨w_∅, [∂Δ[1]]⟩ = 0`. -/
theorem stdSimplexOne_pontryagin_sanity :
    let v : ∀ k, Cohomology (∂Δ[1] : SSet.{0}) k := fun k =>
      match k with
      | 0 => cohomologyOne (∂Δ[1] : SSet.{0})
      | _ + 1 => 0
    v 0 ≠ 0 ∧
      swNumber (∂Δ[1] : SSet.{0}) v
        (boundaryConnect (Δ[1] : SSet.{0}) ∂Δ[1] 0 stdSimplexOneFundClass) [] rfl = 0 := by
  intro v
  have hv0 : v 0 ≠ 0 := by
    intro h0
    let pt : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
      ⟨(Δ[1] : SSet.{0}).δ 1 stdSimplexOneTop,
        by rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
    have hval := congrArg (fun x =>
      homologyKronecker (∂Δ[1] : SSet.{0}) 0 x
        (homologyMk (∂Δ[1] : SSet.{0}) 0 ⟨simplexChain (∂Δ[1] : SSet.{0}) pt, trivial⟩)) h0
    rw [map_zero, LinearMap.zero_apply] at hval
    have h1 : homologyKronecker (∂Δ[1] : SSet.{0}) 0 (v 0)
        (homologyMk (∂Δ[1] : SSet.{0}) 0 ⟨simplexChain (∂Δ[1] : SSet.{0}) pt, trivial⟩) = 1 :=
      kronecker_simplexChain (∂Δ[1] : SSet.{0}) 0 (cochainOne (∂Δ[1] : SSet.{0})) pt
    exact absurd (h1.symm.trans hval) (by decide)
  refine ⟨hv0, pontryagin_swNumber_vanish_of_lefschetz (Δ[1] : SSet.{0}) ∂Δ[1] 0
    stdSimplexOneFundClass stdSimplexOne_lefschetz_nondeg v ?_ ?_ [] rfl⟩
  · intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk; subst hk0; intro y
    change homologyKronecker (∂Δ[1] : SSet.{0}) 0
        (cohomologyCast (∂Δ[1] : SSet.{0}) rfl (cup (∂Δ[1] : SSet.{0}) (cohomologyOne _) y)) _ =
      homologyKronecker (∂Δ[1] : SSet.{0}) 0
        (cohomologyCast (∂Δ[1] : SSet.{0}) rfl (ssetSq (∂Δ[1] : SSet.{0}) 0 0 y)) _
    rw [cup_one_left, ssetSq_zero, cohomologyCast_rfl]
  · intro k hk; cases k with | zero => omega | succ _ => rfl

end SymmetryPhysics.Topology.GeometricBordism.PontryaginBordism
