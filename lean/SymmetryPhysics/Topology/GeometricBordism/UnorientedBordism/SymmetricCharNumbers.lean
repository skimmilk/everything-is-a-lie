/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SymmetricPolynomials
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ProductStiefelWhitney
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PontryaginBordismInvariance
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.UnorientedBordismRing

/-!
# Symmetric Characteristic Numbers `s_I` on the Unoriented Bordism Ring `𝔑_*`

Combines the universal symmetric-polynomial identities (`SymmetricPolynomials`) with the
Whitney product formula (`ProductStiefelWhitney`) and Pontryagin bordism invariance
(`PontryaginBordismInvariance`) to construct Thom's symmetric characteristic numbers `s_I`
on closed manifolds and on the graded unoriented bordism ring `UnorientedBordismRing`:

1. `sNumber d M I` and `sNumber_eq_sum_swNumber`: explicit `𝔽₂`-linear combination of
   Wu-formula Stiefel–Whitney numbers `swNumber d M (partitionOfFinsupp f)`.
2. `sNumberHom d I hI : UnorientedBordismGroup d PUnit →+ ZMod 2` and
   `sNumberRingHom I : UnorientedBordismRing →+ ZMod 2`.
3. `sNumber_prod` and `sNumberRingHom_mul`: the coproduct law
   `s_I(a · b) = ∑_{J + K = I} s_J(a) · s_K(b)` for all `a, b : UnorientedBordismRing`.
4. `sNumberRingHom_prod_generators`: Thom–Milnor triangularity of `s_I` on products of
   positive-dimensional generators satisfying `s_k(g_k) = 1`.
-/

noncomputable section

open CategoryTheory Opposite DirectSum
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SymmetricChar

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.ProductSW
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge

/-! ### 1. Symmetric Characteristic Numbers `sNumber` and `sNumberHom` -/

/-- Convert an exponent vector `f : Fin d →₀ ℕ` into the partition list containing `i + 1`
repeated `f i` times. -/
def partitionOfFinsupp {d : ℕ} (f : Fin d →₀ ℕ) : List ℕ :=
  (List.finRange d).flatMap fun i => List.replicate (f i) (i.val + 1)

lemma partitionOfFinsupp_sum {d : ℕ} (f : Fin d →₀ ℕ) :
    (partitionOfFinsupp f).sum = weightedDeg f := by
  have hflat : ∀ (L : List (Fin d)),
      (L.flatMap fun i => List.replicate (f i) (i.val + 1)).sum = (L.map fun i => (i.val + 1) * f i).sum := fun L => by
    induction L with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih, mul_comm]
  rw [partitionOfFinsupp, hflat, weightedDeg, Fin.sum_univ_def]

/-- Degree-`k` Stiefel–Whitney class lifted to `Mod2CohomologyRing (TopCat.of M)`. -/
def swClassRing (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (k : ℕ) :
    Mod2CohomologyRing (TopCat.of M) :=
  DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M))) k (swClass d M k)

lemma swClassRing_zero (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    swClassRing d M 0 = 1 := by
  rw [swClassRing, ← smoothPoincareSteenrodManifold_w d M 0]
  exact (smoothPoincareSteenrodManifold d M).w_zero

lemma swRing_prod_eq_partition (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (f : Fin d →₀ ℕ) :
    f.prod (fun i k => swClassRing d M (i.val + 1) ^ k) =
      ((partitionOfFinsupp f).map (swClassRing d M)).prod := by
  have hflat : ∀ (L : List (Fin d)),
      ((L.flatMap fun i => List.replicate (f i) (i.val + 1)).map (swClassRing d M)).prod =
        (L.map fun i => swClassRing d M (i.val + 1) ^ f i).prod := fun L => by
    induction L with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]
  rw [partitionOfFinsupp, hflat, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_def]

/-- Symmetric characteristic number `s_I[M] ∈ 𝔽₂` of a compact Hausdorff `d`-manifold `M`,
obtained by evaluating `sPoly d I` on `(w_1(M), …, w_d(M))` and pairing with `[M]`. -/
def sNumber (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (I : Multiset ℕ) : ZMod 2 :=
  manifoldEvalRing d M
    (MvPolynomial.aeval (fun i : Fin d => swClassRing d M (i.val + 1)) (sPoly d I))

/-- Explicit expansion of `sNumber d M I` as a sum of Wu-formula Stiefel–Whitney numbers. -/
theorem sNumber_eq_sum_swNumber (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (I : Multiset ℕ) :
    sNumber d M I = ∑ f ∈ (sPoly d I).support, swNumber d M (partitionOfFinsupp f) := by
  conv_lhs => rw [sNumber, (sPoly d I).as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hc1 : MvPolynomial.coeff f (sPoly d I) = 1 := by
    have h0 := MvPolynomial.mem_support_iff.mp hf
    generalize MvPolynomial.coeff f (sPoly d I) = c at h0 ⊢; revert c h0; decide
  rw [MvPolynomial.aeval_monomial, hc1, map_one, one_mul, swRing_prod_eq_partition,
    swNumber, SmoothWuAndStiefelWhitneyCore.swNumberOfDuality]; rfl

/-- If `I.sum ≠ d`, then `sNumber d M I = 0`. -/
theorem sNumber_eq_zero_of_sum_ne (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] {I : Multiset ℕ} (hI : I.sum ≠ d) :
    sNumber d M I = 0 := by
  rw [sNumber_eq_sum_swNumber]
  refine Finset.sum_eq_zero fun f hf => ?_
  have hhom : ∀ (L : List ℕ),
      ∃ x, (L.map (swClassRing d M)).prod =
        DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M))) L.sum x := fun L => by
    induction L with
    | nil => exact ⟨SingularCohomology.cohomologyOne (TopCat.of M) (ZMod 2), rfl⟩
    | cons a L ih =>
      rcases ih with ⟨y, hy⟩
      refine ⟨SingularCohomology.cup (swClass d M a) y, ?_⟩
      change swClassRing d M a * (L.map (swClassRing d M)).prod =
        DirectSum.of (fun n => (mod2SingularCohomology n).obj (op (TopCat.of M))) (a + L.sum)
          (SingularCohomology.cup (swClass d M a) y)
      rw [hy, swClassRing, Mod2CohomologyRing.of_mul_of]
  obtain ⟨x, hx⟩ := hhom (partitionOfFinsupp f)
  have hdeg : (partitionOfFinsupp f).sum ≠ d := by
    rw [partitionOfFinsupp_sum, sPoly_weightedHomog d I f hf]; exact hI
  rw [swNumber, SmoothWuAndStiefelWhitneyCore.swNumberOfDuality]
  change evalDegree (TopCat.of M) d (manifoldEval d M) ((partitionOfFinsupp f).map (swClassRing d M)).prod = 0
  rw [hx]
  exact evalDegree_eq_zero_of_ne _ hdeg (of_mem_homog _ _ _)

/-- Bordism-invariant additive homomorphism `s_I : 𝔑_d(pt) →+ 𝔽₂` for `I.sum = d`. -/
def sNumberHom (d : ℕ) (I : Multiset ℕ) (hI : I.sum = d) :
    UnorientedBordismGroup d PUnit.{1} →+ ZMod 2 :=
  ∑ f ∈ (sPoly d I).support.attach,
    swNumberHom d (partitionOfFinsupp f.1)
      ((partitionOfFinsupp_sum f.1).trans ((sPoly_weightedHomog d I f.1 f.2).trans hI))

@[simp]
theorem sNumberHom_mk (d : ℕ) (I : Multiset ℕ) (hI : I.sum = d)
    (s : HausdorffSingularManifold.{0} PUnit.{1} ((⊤ : ℕ∞) : WithTop ℕ∞)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))) :
    sNumberHom d I hI (UnorientedBordismGroupK.mk s) = sNumber d s.M I := by
  rw [sNumberHom, AddMonoidHom.finsetSum_apply, sNumber_eq_sum_swNumber]
  simp only [swNumberHom_mk]
  exact Finset.sum_attach (sPoly d I).support (fun f => swNumber d s.M (partitionOfFinsupp f))

/-! ### 2. Product Formula for `sNumber` -/

private lemma aeval_comp_hom {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] {σ : Type*} (φ : S →ₐ[R] T) (f : σ → S) (q : MvPolynomial σ R) :
    φ (MvPolynomial.aeval f q) = MvPolynomial.aeval (fun i => φ (f i)) q :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (f := φ.comp (MvPolynomial.aeval f))
    (g := MvPolynomial.aeval (fun i => φ (f i))) fun i => by simp) q

/-- **Product Formula for Symmetric Characteristic Numbers:**
`s_I[M₁ × M₂] = ∑_{J + K = I} s_J[M₁] · s_K[M₂]`. -/
theorem sNumber_prod (d₁ d₂ : ℕ)
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁] [CompactSpace M₁]
    (M₂ : Type) [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂] [CompactSpace M₂]
    (I : Multiset ℕ) :
    sNumber (d₁ + d₂) (ProdManifold d₁ d₂ M₁ M₂) I =
      ∑ p ∈ multisetSplits I, sNumber d₁ M₁ p.1 * sNumber d₂ M₂ p.2 := by
  let P := ProdManifold d₁ d₂ M₁ M₂
  let ψ : MvPolynomial (Fin d₁ ⊕ Fin d₂) (ZMod 2) →ₐ[ZMod 2] Mod2CohomologyRing (TopCat.of P) :=
    MvPolynomial.aeval (Sum.elim
      (fun i : Fin d₁ => prodPull1 d₁ d₂ M₁ M₂ (swClassRing d₁ M₁ (i.val + 1)))
      (fun j : Fin d₂ => prodPull2 d₁ d₂ M₁ M₂ (swClassRing d₂ M₂ (j.val + 1))))
  let wProd : Fin (d₁ + d₂) → MvPolynomial (Fin d₁ ⊕ Fin d₂) (ZMod 2) := fun k =>
    ∑ a ∈ Finset.range (k.val + 2),
      (if a = 0 then 1 else if ha : a - 1 < d₁ then MvPolynomial.X (Sum.inl ⟨a - 1, ha⟩) else 0) *
      (if k.val + 1 - a = 0 then 1 else if hb : k.val + 1 - a - 1 < d₂ then MvPolynomial.X (Sum.inr ⟨k.val + 1 - a - 1, hb⟩) else 0)
  have hψ_w : ∀ k : Fin (d₁ + d₂), ψ (wProd k) = swClassRing (d₁ + d₂) P (k.val + 1) := fun k => by
    rw [swClassRing, swClass_prod_ring d₁ d₂ M₁ M₂ (k.val + 1), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]; congr 1
    · by_cases ha0 : a = 0
      · subst ha0; rw [if_pos rfl, map_one, ← swClassRing, swClassRing_zero, map_one]
      · rw [if_neg ha0]; split_ifs with ha
        · simp only [ψ, MvPolynomial.aeval_X, Sum.elim_inl]
          exact congrArg (fun r => prodPull1 d₁ d₂ M₁ M₂ (swClassRing d₁ M₁ r)) (by omega)
        · rw [map_zero, @Subsingleton.elim _ (manifold_cohomology_vanish_gt d₁ M₁ a (by omega)) (swClass d₁ M₁ a) 0,
            map_zero, map_zero]
    · by_cases hb0 : k.val + 1 - a = 0
      · rw [if_pos hb0, hb0, map_one, ← swClassRing, swClassRing_zero, map_one]
      · rw [if_neg hb0]; split_ifs with hb
        · simp only [ψ, MvPolynomial.aeval_X, Sum.elim_inr]
          exact congrArg (fun r => prodPull2 d₁ d₂ M₁ M₂ (swClassRing d₂ M₂ r)) (by omega)
        · rw [map_zero, @Subsingleton.elim _ (manifold_cohomology_vanish_gt d₂ M₂ (k.val + 1 - a) (by omega))
            (swClass d₂ M₂ (k.val + 1 - a)) 0, map_zero, map_zero]
  have hL : MvPolynomial.aeval (fun k : Fin (d₁ + d₂) => swClassRing (d₁ + d₂) P (k.val + 1)) (sPoly (d₁ + d₂) I) =
      ψ (MvPolynomial.aeval wProd (sPoly (d₁ + d₂) I)) := by
    rw [aeval_comp_hom]; simp_rw [hψ_w]
  have hR : ∀ p : Multiset ℕ × Multiset ℕ,
      ψ (MvPolynomial.rename Sum.inl (sPoly d₁ p.1) * MvPolynomial.rename Sum.inr (sPoly d₂ p.2)) =
        prodPull1 d₁ d₂ M₁ M₂ (MvPolynomial.aeval (fun i : Fin d₁ => swClassRing d₁ M₁ (i.val + 1)) (sPoly d₁ p.1)) *
        prodPull2 d₁ d₂ M₁ M₂ (MvPolynomial.aeval (fun j : Fin d₂ => swClassRing d₂ M₂ (j.val + 1)) (sPoly d₂ p.2)) := fun p => by
    rw [map_mul]; congr 1
    · exact AlgHom.congr_fun (MvPolynomial.algHom_ext
        (f := ψ.comp (MvPolynomial.rename Sum.inl))
        (g := (prodPull1 d₁ d₂ M₁ M₂).comp (MvPolynomial.aeval fun i : Fin d₁ => swClassRing d₁ M₁ (i.val + 1)))
        fun i => by simp [ψ]) (sPoly d₁ p.1)
    · exact AlgHom.congr_fun (MvPolynomial.algHom_ext
        (f := ψ.comp (MvPolynomial.rename Sum.inr))
        (g := (prodPull2 d₁ d₂ M₁ M₂).comp (MvPolynomial.aeval fun j : Fin d₂ => swClassRing d₂ M₂ (j.val + 1)))
        fun j => by simp [ψ]) (sPoly d₂ p.2)
  rw [sNumber, hL, sPoly_prod_identity d₁ d₂ I, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hR p, manifoldEvalRing_prod_mul d₁ d₂]; rfl

/-! ### 3. Ring Homomorphism `sNumberRingHom` and Thom–Milnor Triangularity -/

/-- Symmetric characteristic number `s_I : 𝔑_* →+ 𝔽₂` extended to the full unoriented bordism ring
by projecting onto degree `I.sum`. -/
def sNumberRingHom (I : Multiset ℕ) : UnorientedBordismRing →+ ZMod 2 :=
  (sNumberHom I.sum I rfl).comp
    (DirectSum.component (ZMod 2) ℕ (fun n => UnorientedBordismGroup n PUnit.{1}) I.sum).toAddMonoidHom

@[simp]
theorem sNumberRingHom_of_self (I : Multiset ℕ) (x : UnorientedBordismGroup I.sum PUnit.{1}) :
    sNumberRingHom I (DirectSum.of (fun n => UnorientedBordismGroup n PUnit.{1}) I.sum x) =
      sNumberHom I.sum I rfl x := by
  change sNumberHom I.sum I rfl
    ((DirectSum.of (fun n => UnorientedBordismGroup n PUnit.{1}) I.sum x) I.sum) = _
  rw [DirectSum.of_eq_same]

theorem sNumberRingHom_of_ne (I : Multiset ℕ) {n : ℕ} (hn : n ≠ I.sum)
    (x : UnorientedBordismGroup n PUnit.{1}) :
    sNumberRingHom I (DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) n x) = 0 := by
  change sNumberHom I.sum I rfl
    ((DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) n x) I.sum) = 0
  rw [DirectSum.of_eq_of_ne _ _ _ hn.symm, map_zero]

theorem sNumberRingHom_of_mk_eq (I : Multiset ℕ) {n : ℕ} (hn : n = I.sum)
    (s : HausdorffSingularManifold.{0} PUnit.{1} ((⊤ : ℕ∞) : WithTop ℕ∞)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))) :
    sNumberRingHom I (DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) n (UnorientedBordismGroupK.mk s)) =
      sNumber n s.M I := by
  subst hn; rw [sNumberRingHom_of_self, sNumberHom_mk]

/-- Evaluation of `s_I` on the multiplicative unit `1 = [pt] ∈ 𝔑_*`. -/
theorem sNumberRingHom_one {I : Multiset ℕ} (hpos : ∀ x ∈ I, 0 < x) :
    sNumberRingHom I 1 = if I = 0 then 1 else 0 := by
  by_cases h0 : I = 0
  · subst h0
    rw [if_pos rfl, unorientedBordismRing_one_eq,
      sNumberRingHom_of_mk_eq 0 (n := 0) rfl pointSingularManifold, sNumber, sPoly_zero 0, map_one]
    exact swNumberHom_point_eq_one
  · rw [if_neg h0, unorientedBordismRing_one_eq]
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h0
    have hsum : 0 < I.sum := lt_of_lt_of_le (hpos x hx) (Multiset.le_sum_of_mem hx)
    exact sNumberRingHom_of_ne I hsum.ne _

/-- **Multiplicative Coproduct Formula on `UnorientedBordismRing`:**
`s_I(a · b) = ∑_{J + K = I} s_J(a) · s_K(b)` for all `a, b ∈ 𝔑_*` and all `I : Multiset ℕ`. -/
theorem sNumberRingHom_mul (I : Multiset ℕ) (a b : UnorientedBordismRing) :
    sNumberRingHom I (a * b) =
      ∑ p ∈ multisetSplits I, sNumberRingHom p.1 a * sNumberRingHom p.2 b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    rw [add_mul, map_add, ha₁, ha₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [map_add, add_mul]
  | of d₁ x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ =>
      rw [mul_add, map_add, hb₁, hb₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [map_add, mul_add]
    | of d₂ y =>
      rw [of_mul_of]
      by_cases hsum : d₁ + d₂ = I.sum
      · refine Quotient.inductionOn₂' x y fun s t => ?_
        change sNumberRingHom I (DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) (d₁ + d₂)
            (bordismProd (UnorientedBordismGroupK.mk s) (UnorientedBordismGroupK.mk t))) =
          ∑ p ∈ multisetSplits I,
            sNumberRingHom p.1 (DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) d₁ (UnorientedBordismGroupK.mk s)) *
            sNumberRingHom p.2 (DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) d₂ (UnorientedBordismGroupK.mk t))
        have hL : sNumberRingHom I (DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) (d₁ + d₂)
            (bordismProd (UnorientedBordismGroupK.mk s) (UnorientedBordismGroupK.mk t))) =
            sNumber (d₁ + d₂) (ProdManifold d₁ d₂ s.M t.M) I :=
          sNumberRingHom_of_mk_eq I hsum (prodSingular (k := ((⊤ : ℕ∞) : WithTop ℕ∞)) (finAddCLE d₁ d₂) s t)
        rw [hL, sNumber_prod d₁ d₂ s.M t.M I]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hps : p.1.sum + p.2.sum = d₁ + d₂ := by
          rw [← Multiset.sum_add, (mem_multisetSplits I p).mp hp, hsum]
        by_cases h1 : d₁ = p.1.sum
        · have h2 : d₂ = p.2.sum := by omega
          rw [sNumberRingHom_of_mk_eq p.1 h1 s, sNumberRingHom_of_mk_eq p.2 h2 t]
        · rw [sNumberRingHom_of_ne p.1 h1, zero_mul,
            sNumber_eq_zero_of_sum_ne d₁ s.M (Ne.symm h1), zero_mul]
      · rw [sNumberRingHom_of_ne I hsum]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        have hps : p.1.sum + p.2.sum = I.sum := by
          rw [← Multiset.sum_add, (mem_multisetSplits I p).mp hp]
        by_cases h1 : d₁ = p.1.sum
        · rw [sNumberRingHom_of_ne p.2 (by omega), mul_zero]
        · rw [sNumberRingHom_of_ne p.1 h1, zero_mul]

/-- **Thom–Milnor Triangularity:** if `g : ℕ → 𝔑_*` assigns to each `k` satisfying `P k` a
homogeneous degree-`k` class (`k > 0`) with `s_{k}(g k) = 1`, then for any multiset `J` of indices
satisfying `P` and any multiset `I` of positive integers:
1. `s_I(∏_{k ∈ J} g k) = 0` whenever `I.card < J.card`, and
2. `s_I(∏_{k ∈ J} g k) = if I = J then 1 else 0` whenever `I.card = J.card`. -/
theorem sNumberRingHom_prod_generators (P : ℕ → Prop) (g : ℕ → UnorientedBordismRing)
    (hg : ∀ k, P k → 0 < k ∧ (∃ x : UnorientedBordismGroup k PUnit.{1},
        g k = DirectSum.of (fun n => UnorientedBordismGroup n PUnit.{1}) k x) ∧
      sNumberRingHom {k} (g k) = 1) :
    ∀ (J : Multiset ℕ), (∀ k ∈ J, P k) → ∀ (I : Multiset ℕ), (∀ x ∈ I, 0 < x) →
      (I.card < J.card → sNumberRingHom I (J.map g).prod = 0) ∧
      (I.card = J.card → sNumberRingHom I (J.map g).prod = if I = J then 1 else 0) := by
  intro J
  induction J using Multiset.induction_on with
  | empty =>
    intro _ I hpos
    refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun hcard => ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, sNumberRingHom_one hpos]
  | cons k J' ih =>
    intro hJ I hpos
    have hk : P k := hJ k (Multiset.mem_cons_self k J')
    have hJ' : ∀ j ∈ J', P j := fun j hj => hJ j (Multiset.mem_cons_of_mem hj)
    obtain ⟨hk_pos, ⟨xk, hgx⟩, hsk⟩ := hg k hk
    have hsplit : sNumberRingHom I ((k ::ₘ J').map g).prod =
        ∑ p ∈ multisetSplits I, sNumberRingHom p.1 (g k) * sNumberRingHom p.2 (J'.map g).prod := by
      rw [Multiset.map_cons, Multiset.prod_cons, sNumberRingHom_mul]
    have hpos_of_split : ∀ p ∈ multisetSplits I, (∀ x ∈ p.1, 0 < x) ∧ (∀ x ∈ p.2, 0 < x) := fun p hp =>
      ⟨fun x hx => hpos x ((mem_multisetSplits I p).mp hp ▸ Multiset.mem_add.mpr (Or.inl hx)),
       fun x hx => hpos x ((mem_multisetSplits I p).mp hp ▸ Multiset.mem_add.mpr (Or.inr hx))⟩
    have hzero_empty : sNumberRingHom 0 (g k) = 0 := by
      rw [hgx]; exact sNumberRingHom_of_ne 0 (by simp; omega) xk
    constructor
    · intro hlt
      rw [hsplit]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hcard_sum : p.1.card + p.2.card = I.card := by
        rw [← Multiset.card_add, (mem_multisetSplits I p).mp hp]
      by_cases hp1 : p.1 = 0
      · rw [hp1, hzero_empty, zero_mul]
      · have h1pos : 0 < p.1.card := Multiset.card_pos.mpr hp1
        have h2lt : p.2.card < J'.card := by rw [Multiset.card_cons] at hlt; omega
        rw [(ih hJ' p.2 (hpos_of_split p hp).2).1 h2lt, mul_zero]
    · intro heq
      rw [hsplit]
      have hterm : ∀ p ∈ multisetSplits I,
          sNumberRingHom p.1 (g k) * sNumberRingHom p.2 (J'.map g).prod =
            if p = ({k}, J') then 1 else 0 := fun p hp => by
        have hcard_sum : p.1.card + p.2.card = J'.card + 1 := by
          rw [← Multiset.card_add, (mem_multisetSplits I p).mp hp, heq, Multiset.card_cons]
        by_cases hp1_0 : p.1 = 0
        · rw [hp1_0, hzero_empty, zero_mul, if_neg (fun h => by
            have h1 := congrArg Prod.fst h; rw [hp1_0] at h1; exact Multiset.singleton_ne_zero k h1.symm)]
        · by_cases hp1_1 : p.1.card = 1
          · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hp1_1
            have hp2_card : p.2.card = J'.card := by omega
            rw [(ih hJ' p.2 (hpos_of_split p hp).2).2 hp2_card]
            by_cases ha_k : a = k
            · subst ha_k; rw [ha, hsk, one_mul]
              by_cases hp2 : p.2 = J'
              · rw [if_pos hp2, if_pos (Prod.ext ha hp2)]
              · rw [if_neg hp2, if_neg (fun h => hp2 (congrArg Prod.snd h))]
            · have hga : sNumberRingHom p.1 (g k) = 0 := by
                rw [ha, hgx]; exact sNumberRingHom_of_ne {a} (by simp; exact Ne.symm ha_k) xk
              rw [hga, zero_mul, if_neg (fun h => ha_k (by
                have h1 := congrArg Prod.fst h; rw [ha] at h1; exact Multiset.singleton_inj.mp h1))]
          · have h2lt : p.2.card < J'.card := by
              have h1pos : 0 < p.1.card := Multiset.card_pos.mpr hp1_0; omega
            rw [(ih hJ' p.2 (hpos_of_split p hp).2).1 h2lt, mul_zero, if_neg (fun h => hp1_1 (by
              rw [congrArg Prod.fst h]; simp))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : ({k}, J') ∈ multisetSplits I
      · rw [if_pos hmem, if_pos (by have h := (mem_multisetSplits I _).mp hmem; simpa [Multiset.singleton_add] using h.symm)]
      · rw [if_neg hmem, if_neg (fun h => hmem ((mem_multisetSplits I _).mpr (by simpa [Multiset.singleton_add] using h.symm)))]

end SymmetryPhysics.Topology.GeometricBordism.SymmetricChar
