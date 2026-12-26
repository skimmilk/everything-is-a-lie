/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.DoldCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SmoothWuAndStiefelWhitney

/-!
# Total Stiefel–Whitney Class of Dold Manifolds `P(m, n)`

Computes the Wu classes and total Stiefel–Whitney class of every smooth Dold manifold
`DoldManifold m n` unconditionally via the graded Steenrod-square ring automorphism
`totalSq : H^*(P(m, n); 𝔽₂) →+* H^*(P(m, n); 𝔽₂)` and Wu duality (`SmoothWuAndStiefelWhitney`):

1. **Ring-level generators and top evaluation:**
   - `doldRingC m n`, `doldRingD m n` in `Mod2CohomologyRing (TopCat.of (DoldManifold m n))`,
   - `doldRingC_pow_of_gt` (`c^{m+1} = 0`), `doldRingD_pow_of_gt` (`d^{n+1} = 0`),
   - `doldEvalTop_monomial`: `⟨c^a d^b, [P(m, n)]⟩ = 1` iff `a = m ∧ b = n`.
2. **Total Steenrod square automorphism and algebraic Wu proof:**
   - `doldTotalSq m n : Mod2CohomologyRing (TopCat.of (DoldManifold m n)) →+* _` satisfies
     `Sq(c) = c (1 + c)`, `Sq(d) = d (1 + c + d)`, and is surjective via nilpotency of `Sq - id`.
   - For `W := (1 + c)^m (1 + c + d)^{n+1}` and `V := Sq⁻¹(W)`, `⟨V · x, [P(m, n)]⟩ = ⟨Sq(x), [P(m, n)]⟩`.
3. **Total Stiefel–Whitney class formula:**
   - `totalSW_dold`:
     `∑ r ∈ Finset.range (m + 2 * n + 1), DirectSum.of _ r (swClass (m + 2 * n) (DoldManifold m n) r)`
     `= (1 + doldRingC m n) ^ m * (1 + doldRingC m n + doldRingD m n) ^ (n + 1)`.
   - `swClass_dold_eq_component`: degree-`r` component agreement for all `r : ℕ`.
   - Concrete sanity checks on `P(1, 1)` (`w₃[P(1, 1)] = 0`) and `P(1, 2)` (`w₂ w₃[P(1, 2)] = 1`).
-/

noncomputable section

open CategoryTheory Opposite
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.DoldSW

open SymmetryPhysics.Topology.GeometricBordism.Dold
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSSetBridge
open SymmetryPhysics.Topology.GeometricBordism.SWModelBridge
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Characteristic-2 Nilpotent Geometric Series and Central Binomial Parity -/

private lemma zmod2_add_self {R : Type*} [Ring R] [Module (ZMod 2) R] (x : R) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
private lemma directSum_finset_sum_apply {ι : Type*} {X : TopCat.{0}} (s : Finset ι)
    (f : ι → Mod2CohomologyRing X) (r : ℕ) : (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
private lemma choose_two_mul_zmod2 (k : ℕ) (hk : 0 < k) : (Nat.choose (2 * k) k : ZMod 2) = 0 := by
  have h1 : k * Nat.choose (2 * k) k = 2 * k * Nat.choose (2 * k - 1) (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * k - 1) (k - 1)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h; linarith
  rw [Nat.eq_of_mul_eq_mul_left hk (by linarith : k * Nat.choose (2 * k) k = k * (2 * Nat.choose (2 * k - 1) (k - 1))),
    Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
private lemma one_add_mul_geom {R : Type*} [CommRing R] [Module (ZMod 2) R]
    {x : R} {N : ℕ} (hx : x ^ (N + 1) = 0) : (1 + x) * (∑ i ∈ Finset.range (N + 1), x ^ i) = 1 := by
  rw [add_mul, one_mul, Finset.mul_sum,
    Finset.sum_congr rfl fun i _ => (pow_succ' x i).symm,
    Finset.sum_range_succ' (fun i => x ^ i) N, Finset.sum_range_succ (fun i => x ^ (i + 1)) N, hx, add_zero, pow_zero]
  calc (∑ k ∈ Finset.range N, x ^ (k + 1)) + 1 + ∑ k ∈ Finset.range N, x ^ (k + 1)
      = 1 + ((∑ k ∈ Finset.range N, x ^ (k + 1)) + ∑ k ∈ Finset.range N, x ^ (k + 1)) := by ring
    _ = 1 := by rw [zmod2_add_self, add_zero]

private lemma geom_pow_succ {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    {x : R} {N : ℕ} (hx : x ^ (N + 1) = 0) (k : ℕ) :
    (∑ i ∈ Finset.range (N + 1), x ^ i) ^ (k + 1) =
      ∑ i ∈ Finset.range (N + 1), (Nat.choose (k + i) i : ZMod 2) • x ^ i := by
  let S : R := ∑ i ∈ Finset.range (N + 1), x ^ i
  have hinv : (1 + x) * S = 1 := one_add_mul_geom hx
  induction k with
  | zero =>
    rw [pow_one]
    exact Finset.sum_congr rfl fun i _ => by rw [zero_add, Nat.choose_self, Nat.cast_one, one_smul]
  | succ k ih =>
    have hinj : ∀ a b : R, (1 + x) * a = (1 + x) * b → a = b := fun a b hab => by
      calc a = 1 * a := (one_mul a).symm
        _ = S * ((1 + x) * a) := by rw [← mul_assoc, mul_comm S, hinv]
        _ = S * ((1 + x) * b) := by rw [hab]
        _ = 1 * b := by rw [← mul_assoc, mul_comm S, hinv]
        _ = b := one_mul b
    apply hinj
    rw [show (1 + x) * S ^ (k + 2) = S ^ (k + 1) by rw [pow_succ', ← mul_assoc, hinv, one_mul],
      ih, add_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ i ∈ Finset.range (N + 1), x * ((Nat.choose (k + 1 + i) i : ZMod 2) • x ^ i) =
        ∑ i ∈ Finset.range (N + 1), (Nat.choose (k + 1 + i) i : ZMod 2) • x ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [Algebra.mul_smul_comm, ← pow_succ']
    rw [hshift, Finset.sum_range_succ' (fun i => (Nat.choose (k + 1 + i) i : ZMod 2) • x ^ i) N,
      Finset.sum_range_succ (fun i => (Nat.choose (k + 1 + i) i : ZMod 2) • x ^ (i + 1)) N,
      hx, smul_zero, add_zero, Finset.sum_range_succ' (fun i => (Nat.choose (k + i) i : ZMod 2) • x ^ i) N]
    simp only [add_zero]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul, ← Nat.cast_add]
      have hpas : Nat.choose (k + 1 + (j + 1)) (j + 1) = Nat.choose (k + 1 + j) j + Nat.choose (k + 1 + j) (j + 1) := by
        rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]; exact Nat.choose_succ_succ _ _
      have hmod : ((Nat.choose (k + 1 + (j + 1)) (j + 1) + Nat.choose (k + 1 + j) j : ℕ) : ZMod 2) =
          (Nat.choose (k + (j + 1)) (j + 1) : ZMod 2) := by
        rw [hpas, Nat.cast_add, Nat.cast_add, add_comm (Nat.choose (k + 1 + j) j : ZMod 2), add_assoc,
          zmod2_add_self, add_zero, show k + 1 + j = k + (j + 1) by omega]
      rw [hmod]
    · simp

/-! ### 2. Ring Generators and Top Evaluation on `DoldManifold m n` -/

/-- Degree-1 canonical generator `c ∈ Mod2CohomologyRing (TopCat.of (DoldManifold m n))`. -/
def doldRingC (m n : ℕ) : Mod2CohomologyRing (TopCat.of (DoldManifold m n)) :=
  DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) 1
    (topCohomologyEquivSingular (DoldManifold m n) 1 (doldC m n))
/-- Degree-2 canonical generator `d ∈ Mod2CohomologyRing (TopCat.of (DoldManifold m n))`. -/
def doldRingD (m n : ℕ) : Mod2CohomologyRing (TopCat.of (DoldManifold m n)) :=
  DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) 2
    (topCohomologyEquivSingular (DoldManifold m n) 2 (doldD m n))
theorem doldRingC_pow (m n a : ℕ) :
    doldRingC m n ^ a = DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) a
      (topCohomologyEquivSingular (DoldManifold m n) a (doldCPow m n a)) := by
  induction a with
  | zero => rw [pow_zero]; exact (congrArg (DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) 0)
      (topCohomologyEquivSingular_one (DoldManifold m n))).symm
  | succ a ih => rw [pow_succ, ih, doldRingC, of_mul_of, ← topCohomologyEquivSingular_cup]; rfl
theorem doldRingD_pow (m n b : ℕ) :
    doldRingD m n ^ b = DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) (2 * b)
      (topCohomologyEquivSingular (DoldManifold m n) (2 * b) (doldDPow m n b)) := by
  induction b with
  | zero => rw [pow_zero]; exact (congrArg (DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) 0)
      (topCohomologyEquivSingular_one (DoldManifold m n))).symm
  | succ b ih => rw [pow_succ, ih, doldRingD, of_mul_of, ← topCohomologyEquivSingular_cup]; rfl

theorem doldRingMonomial (m n a b : ℕ) :
    doldRingC m n ^ a * doldRingD m n ^ b =
      DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) (a + 2 * b)
        (topCohomologyEquivSingular (DoldManifold m n) (a + 2 * b) (doldMonomial m n a b)) := by
  rw [doldRingC_pow, doldRingD_pow, of_mul_of, ← topCohomologyEquivSingular_cup]; rfl
theorem doldRingC_pow_of_gt (m n : ℕ) {a : ℕ} (h : m < a) : doldRingC m n ^ a = 0 := by
  rw [doldRingC_pow, doldCPow_of_gt m n h, map_zero, map_zero]
theorem doldRingD_pow_of_gt (m n : ℕ) {b : ℕ} (h : n < b) : doldRingD m n ^ b = 0 := by
  rw [doldRingD_pow, doldDPow_of_gt m n h, map_zero, map_zero]
/-- Top-degree fundamental-class evaluation on `Mod2CohomologyRing (TopCat.of (DoldManifold m n))`. -/
def doldEvalTop (m n : ℕ) :
    Mod2CohomologyRing (TopCat.of (DoldManifold m n)) →ₗ[ZMod 2] ZMod 2 :=
  evalDegree (TopCat.of (DoldManifold m n)) (m + 2 * n) (manifoldEval (m + 2 * n) (DoldManifold m n))

theorem manifoldEval_doldTop (m n : ℕ) :
    manifoldEval (m + 2 * n) (DoldManifold m n)
      (topCohomologyEquivSingular (DoldManifold m n) (m + 2 * n) (doldMonomial m n m n)) = 1 := by
  have hne : manifoldEval (m + 2 * n) (DoldManifold m n) ≠ 0 := manifoldEval_ne_zero (m + 2 * n) (DoldManifold m n)
  have hval : manifoldEval (m + 2 * n) (DoldManifold m n)
      (topCohomologyEquivSingular (DoldManifold m n) (m + 2 * n) (doldMonomial m n m n)) ≠ 0 := by
    intro h0; apply hne; ext y
    let y' := (topCohomologyEquivSingular (DoldManifold m n) (m + 2 * n)).symm y
    let c := doldCohomology_top_equiv m n y'
    have hy' : y' = c • doldMonomial m n m n := ((doldCohomology_top_equiv m n).symm_apply_apply y').symm
    have hy : y = c • topCohomologyEquivSingular (DoldManifold m n) (m + 2 * n) (doldMonomial m n m n) := by
      calc y = topCohomologyEquivSingular (DoldManifold m n) (m + 2 * n) y' :=
              ((topCohomologyEquivSingular (DoldManifold m n) (m + 2 * n)).apply_symm_apply y).symm
        _ = _ := by rw [hy', map_smul]
    rw [hy, map_smul, h0, smul_zero, LinearMap.zero_apply]
  generalize hv : manifoldEval (m + 2 * n) (DoldManifold m n) _ = v at hval ⊢
  fin_cases v
  · exact (hval rfl).elim
  · rfl

/-- Evaluation of `doldEvalTop` on every monomial `c^a d^b` equals `1` iff `a = m ∧ b = n`. -/
theorem doldEvalTop_monomial (m n a b : ℕ) :
    doldEvalTop m n (doldRingC m n ^ a * doldRingD m n ^ b) =
      if a = m ∧ b = n then 1 else 0 := by
  by_cases hab : a = m ∧ b = n
  · rcases hab with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩, doldRingMonomial, doldEvalTop, evalDegree_of_self, manifoldEval_doldTop]
  · rw [if_neg hab]
    by_cases ha : m < a
    · rw [doldRingC_pow_of_gt m n ha, zero_mul, map_zero]
    · by_cases hb : n < b
      · rw [doldRingD_pow_of_gt m n hb, mul_zero, map_zero]
      · rw [doldRingMonomial, doldEvalTop]
        exact evalDegree_eq_zero_of_ne _ (by omega : a + 2 * b ≠ m + 2 * n) (of_mem_homog _ _ _)

private lemma doldRing_induction (m n : ℕ) (P : Mod2CohomologyRing (TopCat.of (DoldManifold m n)) → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : ZMod 2) x, P x → P (r • x))
    (hmon : ∀ a b, a ≤ m → b ≤ n → P (doldRingC m n ^ a * doldRingD m n ^ b)) :
    ∀ x, P x := fun x => by
  refine DirectSum.induction_on x h0 (fun k y => ?_) hadd
  let y' := (topCohomologyEquivSingular (DoldManifold m n) k).symm y
  have hy : y = topCohomologyEquivSingular (DoldManifold m n) k y' :=
    ((topCohomologyEquivSingular (DoldManifold m n) k).apply_symm_apply y).symm
  obtain ⟨coeff, hspan⟩ := doldCohomology_span m n k y'
  rw [hy, hspan, map_sum, map_sum]
  refine Finset.sum_induction _ P hadd h0 fun b hb => ?_
  by_cases hcond : 2 * b ≤ k ∧ k - 2 * b ≤ m
  · rw [dif_pos hcond, map_smul, ← DirectSum.lof_eq_of (R := ZMod 2), map_smul, DirectSum.lof_eq_of]
    refine hsmul _ _ ?_
    have hmon_eq : ∀ {a b r : ℕ} (h : a + 2 * b = r),
        DirectSum.of (fun i => (mod2SingularCohomology i).obj (op (TopCat.of (DoldManifold m n)))) r
          (topCohomologyEquivSingular (DoldManifold m n) r (topCohomologyCast h (doldMonomial m n a b))) =
          doldRingC m n ^ a * doldRingD m n ^ b := by rintro a b _ rfl; exact (doldRingMonomial m n a b).symm
    rw [hmon_eq]
    exact hmon (k - 2 * b) b hcond.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
  · rw [dif_neg hcond, map_zero, map_zero]; exact h0

/-! ### 3. Total Steenrod Square Ring Automorphism on `H^*(P(m, n); 𝔽₂)` -/

private lemma doldRing_homog_gt_zero (m n k : ℕ) (hk : m + 2 * n < k)
    (y : (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) : y = 0 := by
  have : Subsingleton ((mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) :=
    (topCohomologyEquivSingular (DoldManifold m n) k).toEquiv.subsingleton_congr.mp
      (doldCohomology_subsingleton_of_gt m n hk)
  exact Subsingleton.elim y 0

private lemma doldRingSq_mul_eq_zero_of_add_gt (m n i j : ℕ) (hij : m + 2 * n < i + j)
    (x y : Mod2CohomologyRing (TopCat.of (DoldManifold m n))) :
    ringSq (TopCat.of (DoldManifold m n)) i x * ringSq (TopCat.of (DoldManifold m n)) j y = 0 := by
  refine DirectSum.induction_on x (by rw [map_zero, zero_mul]) (fun p a => ?_)
    (fun u v hu hv => by rw [map_add, add_mul, hu, hv, add_zero])
  refine DirectSum.induction_on y (by rw [map_zero, mul_zero]) (fun q b => ?_)
    (fun u v hu hv => by rw [map_add, mul_add, hu, hv, add_zero])
  rw [ringSq_of, ringSq_of, of_mul_of,
    doldRing_homog_gt_zero m n ((p + i) + (q + j)) (by omega) (SingularCohomology.cup _ _), map_zero]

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

/-- Total Steenrod square `Sq = ∑_{i=0}^{m+2n} Sq^i` as a ring endomorphism of
`Mod2CohomologyRing (TopCat.of (DoldManifold m n))`. -/
def doldTotalSq (m n : ℕ) :
    Mod2CohomologyRing (TopCat.of (DoldManifold m n)) →+*
      Mod2CohomologyRing (TopCat.of (DoldManifold m n)) where
  toFun x := ∑ i ∈ Finset.range (m + 2 * n + 1), ringSq (TopCat.of (DoldManifold m n)) i x
  map_one' := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun i _ => ringSq_gt (Nat.zero_lt_succ i) (one_mem_homog _)),
      zero_add, ringSq_zero]
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib]
  map_mul' x y := by
    let D := m + 2 * n
    have hL : ∑ k ∈ Finset.range (D + 1), ringSq (TopCat.of (DoldManifold m n)) k (x * y) =
        ∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (k + 1),
          ringSq (TopCat.of (DoldManifold m n)) i x * ringSq (TopCat.of (DoldManifold m n)) (k - i) y :=
      Finset.sum_congr rfl fun k _ => ringSq_cartan _ k x y
    rw [hL, Finset.sum_mul_sum]
    have hR : ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
          ringSq (TopCat.of (DoldManifold m n)) i x * ringSq (TopCat.of (DoldManifold m n)) j y =
        ∑ p ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun p => p.1 + p.2 ≤ D),
          ringSq (TopCat.of (DoldManifold m n)) p.1 x * ringSq (TopCat.of (DoldManifold m n)) p.2 y := by
      rw [← Finset.sum_product']; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
      exact doldRingSq_mul_eq_zero_of_add_gt m n p.1 p.2 hnot x y
    rw [hR]
    exact sum_range_diag_eq_filter D (fun i j => ringSq _ i x * ringSq _ j y)

lemma doldTotalSq_apply_c (m n : ℕ) :
    doldTotalSq m n (doldRingC m n) = doldRingC m n * (1 + doldRingC m n) := by
  let D := m + 2 * n
  change ∑ i ∈ Finset.range (D + 1), ringSq (TopCat.of (DoldManifold m n)) i (doldRingC m n) = _
  by_cases hD : D = 0
  · have hc0 : doldRingC m n = 0 := by simpa [pow_one] using doldRingC_pow_of_gt m n (a := 1) (by omega)
    rw [hc0, zero_mul]; simp
  · rw [show D + 1 = (D - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range (D - 1), ringSq (TopCat.of (DoldManifold m n)) (i + 2) (doldRingC m n) = 0 :=
      Finset.sum_eq_zero fun i _ => ringSq_gt (by omega : 1 < i + 2) (of_mem_homog _ 1 _)
    have hsq1 : ringSq (TopCat.of (DoldManifold m n)) 1 (doldRingC m n) = doldRingC m n ^ 2 :=
      ringSq_self (show doldRingC m n ∈ homog _ 1 from of_mem_homog _ 1 _)
    rw [htail, zero_add, zero_add, ringSq_zero, hsq1]; ring

lemma doldTotalSq_apply_d (m n : ℕ) :
    doldTotalSq m n (doldRingD m n) = doldRingD m n * (1 + doldRingC m n + doldRingD m n) := by
  let D := m + 2 * n
  change ∑ i ∈ Finset.range (D + 1), ringSq (TopCat.of (DoldManifold m n)) i (doldRingD m n) = _
  by_cases hn : n = 0
  · subst hn
    have hd0 : doldRingD m 0 = 0 := by simpa [pow_one] using doldRingD_pow_of_gt m 0 (b := 1) (by omega)
    rw [hd0, zero_mul]; simp
  · rw [show D + 1 = (D - 2) + 3 by omega, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range (D - 2), ringSq (TopCat.of (DoldManifold m n)) (i + 3) (doldRingD m n) = 0 :=
      Finset.sum_eq_zero fun i _ => ringSq_gt (by omega : 2 < i + 3) (of_mem_homog _ 2 _)
    have hsq1 : ringSq (TopCat.of (DoldManifold m n)) 1 (doldRingD m n) = doldRingC m n * doldRingD m n := by
      rw [doldRingD, ringSq_of, ← topCohomologyEquivSingular_ssetSq, doldD_sq1]
      change DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) (1 + 2)
        (topCohomologyEquivSingular (DoldManifold m n) (1 + 2) (Mod2CapProduct.cup _ (doldC m n) (doldD m n))) = _
      rw [topCohomologyEquivSingular_cup, ← of_mul_of]; rfl
    have hsq2 : ringSq (TopCat.of (DoldManifold m n)) (1 + 1) (doldRingD m n) = doldRingD m n ^ 2 :=
      ringSq_self (show doldRingD m n ∈ homog _ 2 from of_mem_homog _ 2 _)
    rw [htail, zero_add, zero_add, ringSq_zero, hsq1, hsq2]; ring

private lemma doldTotalSq_surjective (m n : ℕ) : Function.Surjective (doldTotalSq m n) := by
  let X := TopCat.of (DoldManifold m n)
  let D := m + 2 * n
  let N : Mod2CohomologyRing X →ₗ[ZMod 2] Mod2CohomologyRing X := ∑ i ∈ Finset.range D, ringSq X (i + 1)
  have hT : ∀ x, doldTotalSq m n x = x + N x := fun x => by
    change ∑ i ∈ Finset.range (D + 1), ringSq X i x = _
    rw [Finset.sum_range_succ', ringSq_zero, add_comm]; simp only [N, LinearMap.coe_sum, Finset.sum_apply]
  have hN_deg : ∀ (t p : ℕ) (a : (mod2SingularCohomology p).obj (op X)) (j : ℕ),
      j < p + t → ((N ^ t) (DirectSum.of _ p a)) j = 0 := by
    intro t
    induction t with
    | zero => intro p a j hj; rw [pow_zero, Module.End.one_apply, DirectSum.of_eq_of_ne _ _ _ (by omega)]
    | succ t ih =>
      intro p a j hj
      rw [pow_succ, Module.End.mul_apply]
      have hNa : N (DirectSum.of _ p a) = ∑ i ∈ Finset.range D, DirectSum.of _ (p + (i + 1)) (topSq X p (i + 1) a) := by
        simp only [N, LinearMap.coe_sum, Finset.sum_apply, ringSq_of]
      rw [hNa, map_sum, directSum_finset_sum_apply]
      exact Finset.sum_eq_zero fun i _ => ih (p + (i + 1)) _ j (by omega)
  have hN_nil : ∀ x, (N ^ (D + 1)) x = 0 := fun x => by
    refine DirectSum.induction_on x (map_zero _) (fun p a => ?_) (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
    ext j
    by_cases hj : j ≤ D
    · exact hN_deg (D + 1) p a j (by omega)
    · exact doldRing_homog_gt_zero m n j (by omega) _
  intro w
  let invSum : Mod2CohomologyRing X →ₗ[ZMod 2] Mod2CohomologyRing X := ∑ t ∈ Finset.range (D + 1), N ^ t
  refine ⟨invSum w, ?_⟩; rw [hT]
  have hcomp : invSum w + N (invSum w) =
      (∑ t ∈ Finset.range (D + 1), (N ^ t) w) + ∑ t ∈ Finset.range (D + 1), (N ^ (t + 1)) w := by
    simp only [invSum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    congr 1; exact Finset.sum_congr rfl fun t _ => by rw [pow_succ', Module.End.mul_apply]
  rw [hcomp, Finset.sum_range_succ' (fun t => (N ^ t) w) D, Finset.sum_range_succ (fun t => (N ^ (t + 1)) w) D,
    hN_nil w, add_zero, pow_zero, Module.End.one_apply]
  calc (∑ k ∈ Finset.range D, (N ^ (k + 1)) w) + w + ∑ k ∈ Finset.range D, (N ^ (k + 1)) w
      = w + ((∑ k ∈ Finset.range D, (N ^ (k + 1)) w) + ∑ k ∈ Finset.range D, (N ^ (k + 1)) w) := by abel
    _ = w := by rw [zmod2_add_self, add_zero]

/-! ### 4. Algebraic Wu Identity and Total Stiefel–Whitney Class of `P(m, n)` -/

/-- Total Stiefel–Whitney class candidate `W_{m, n} = (1 + c)^m (1 + c + d)^{n + 1}` in
`Mod2CohomologyRing (TopCat.of (DoldManifold m n))`. -/
def doldTotalSWCandidate (m n : ℕ) : Mod2CohomologyRing (TopCat.of (DoldManifold m n)) :=
  (1 + doldRingC m n) ^ m * (1 + doldRingC m n + doldRingD m n) ^ (n + 1)

private lemma doldEvalTop_inv_totalSq (m n : ℕ) :
    ∃ W_inv : Mod2CohomologyRing (TopCat.of (DoldManifold m n)),
      doldTotalSWCandidate m n * W_inv = 1 ∧
      ∀ u, doldEvalTop m n (W_inv * doldTotalSq m n u) = doldEvalTop m n u := by
  let R := Mod2CohomologyRing (TopCat.of (DoldManifold m n))
  let c : R := doldRingC m n; let d : R := doldRingD m n
  have hc_nil : c ^ (m + 1) = 0 := doldRingC_pow_of_gt m n (Nat.lt_succ_self m)
  have hd_nil : d ^ (n + 1) = 0 := doldRingD_pow_of_gt m n (Nat.lt_succ_self n)
  let invC : R := ∑ i ∈ Finset.range (m + 1), c ^ i
  have hinvC : (1 + c) * invC = 1 := one_add_mul_geom hc_nil
  have hcd_nil : (invC * d) ^ (n + 1) = 0 := by rw [mul_pow, hd_nil, mul_zero]
  let invU : R := ∑ j ∈ Finset.range (n + 1), (invC * d) ^ j
  have hinvU : (1 + invC * d) * invU = 1 := one_add_mul_geom hcd_nil
  let invCD : R := invC * invU
  have hinvCD : (1 + c + d) * invCD = 1 := by
    have hfac : (1 + c) * (1 + invC * d) = 1 + c + d := by
      calc (1 + c) * (1 + invC * d) = (1 + c) + ((1 + c) * invC) * d := by ring
        _ = 1 + c + d := by rw [hinvC, one_mul]
    rw [← hfac]
    calc (1 + c) * (1 + invC * d) * (invC * invU) = ((1 + c) * invC) * ((1 + invC * d) * invU) := by ring
      _ = 1 := by rw [hinvC, hinvU, mul_one]
  let W_inv : R := invC ^ m * invCD ^ (n + 1)
  refine ⟨W_inv, ?_, ?_⟩
  · change ((1 + c) ^ m * (1 + c + d) ^ (n + 1)) * (invC ^ m * invCD ^ (n + 1)) = 1
    calc ((1 + c) ^ m * (1 + c + d) ^ (n + 1)) * (invC ^ m * invCD ^ (n + 1))
        = ((1 + c) ^ m * invC ^ m) * ((1 + c + d) ^ (n + 1) * invCD ^ (n + 1)) := by ring
      _ = ((1 + c) * invC) ^ m * ((1 + c + d) * invCD) ^ (n + 1) := by rw [← mul_pow, ← mul_pow]
      _ = 1 := by rw [hinvC, hinvCD, one_pow, one_pow, mul_one]
  · refine doldRing_induction m n _ (by rw [map_zero, mul_zero, map_zero])
      (fun x y hx hy => by rw [map_add, mul_add, map_add, map_add, hx, hy])
      (fun r x hx => by have hz : r = 0 ∨ r = 1 := by revert r; decide
                        rcases hz with rfl | rfl <;> simp [hx])
      (fun a b ha hb => ?_)
    have hsq_mon : doldTotalSq m n (c ^ a * d ^ b) = c ^ a * d ^ b * (1 + c) ^ a * (1 + c + d) ^ b := by
      rw [map_mul, map_pow, map_pow, doldTotalSq_apply_c, doldTotalSq_apply_d, mul_pow, mul_pow]; ring
    let p := m - a; let q := n - b
    have hcancel : W_inv * doldTotalSq m n (c ^ a * d ^ b) = c ^ a * d ^ b * invC ^ p * invCD ^ (q + 1) := by
      rw [hsq_mon]
      have h1 : invC ^ m * (1 + c) ^ a = invC ^ p := by
        rw [congrArg (invC ^ ·) (show m = p + a by omega), pow_add, mul_assoc, ← mul_pow, mul_comm invC, hinvC, one_pow, mul_one]
      have h2 : invCD ^ (n + 1) * (1 + c + d) ^ b = invCD ^ (q + 1) := by
        rw [congrArg (invCD ^ ·) (show n + 1 = (q + 1) + b by omega), pow_add, mul_assoc, ← mul_pow, mul_comm invCD, hinvCD, one_pow, mul_one]
      calc W_inv * (c ^ a * d ^ b * (1 + c) ^ a * (1 + c + d) ^ b)
          = c ^ a * d ^ b * (invC ^ m * (1 + c) ^ a) * (invCD ^ (n + 1) * (1 + c + d) ^ b) := by dsimp only [W_inv]; ring
        _ = c ^ a * d ^ b * invC ^ p * invCD ^ (q + 1) := by rw [h1, h2]
    rw [hcancel]
    have hinvCD_exp : invCD ^ (q + 1) =
        ∑ j ∈ Finset.range (n + 1), (Nat.choose (q + j) j : ZMod 2) • (invC ^ (q + 1 + j) * d ^ j) := by
      change (invC * invU) ^ (q + 1) = _
      rw [mul_pow, geom_pow_succ hcd_nil q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.mul_smul_comm, mul_pow, ← mul_assoc, ← pow_add]
    rw [hinvCD_exp, Finset.mul_sum, map_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        doldEvalTop m n (c ^ a * d ^ b * invC ^ p *
            ((Nat.choose (q + j) j : ZMod 2) • (invC ^ (q + 1 + j) * d ^ j))) =
          if j = q then (Nat.choose (q + j) j : ZMod 2) * (Nat.choose (p + q + j + p) p : ZMod 2) else 0 := fun j _ => by
      rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      have hrearr : c ^ a * d ^ b * invC ^ p * (invC ^ (q + 1 + j) * d ^ j) =
          c ^ a * d ^ (b + j) * invC ^ ((p + q + j) + 1) := by
        rw [pow_add d b j, show (p + q + j) + 1 = p + (q + 1 + j) by omega, pow_add invC]; ring
      rw [hrearr, geom_pow_succ hc_nil (p + q + j), Finset.mul_sum, map_sum]
      have hinner : ∀ i ∈ Finset.range (m + 1),
          doldEvalTop m n (c ^ a * d ^ (b + j) * ((Nat.choose (p + q + j + i) i : ZMod 2) • c ^ i)) =
            if a + i = m ∧ b + j = n then (Nat.choose (p + q + j + i) i : ZMod 2) else 0 := fun i _ => by
        rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul,
          show c ^ a * d ^ (b + j) * c ^ i = c ^ (a + i) * d ^ (b + j) by rw [pow_add]; ring,
          doldEvalTop_monomial]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hinner]
      by_cases hjq : j = q
      · rw [if_pos hjq, Finset.sum_eq_single p (fun i _ hip => if_neg (by omega))
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos ⟨by omega, by omega⟩]
      · rw [if_neg hjq, Finset.sum_eq_zero (fun i _ => if_neg (by omega)), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) q,
      if_pos (Finset.mem_range.mpr (by omega)), doldEvalTop_monomial]
    by_cases hq0 : q = 0
    · rw [hq0, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, add_zero]
      by_cases hp0 : p = 0
      · rw [hp0, if_pos ⟨by omega, by omega⟩]; rfl
      · rw [if_neg (by omega), show p + p = 2 * p by omega, choose_two_mul_zmod2 p (by omega)]
    · rw [if_neg (by omega), show q + q = 2 * q by omega, choose_two_mul_zmod2 q (by omega), zero_mul]

/-- **Total Stiefel–Whitney Class of `DoldManifold m n`:**
`w(P(m, n)) = (1 + c)^m (1 + c + d)^{n + 1}` in `Mod2CohomologyRing (TopCat.of (DoldManifold m n))`. -/
theorem totalSW_dold (m n : ℕ) :
    ∑ r ∈ Finset.range (m + 2 * n + 1),
      DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold m n)))) r
        (swClass (m + 2 * n) (DoldManifold m n) r) =
    (1 + doldRingC m n) ^ m * (1 + doldRingC m n + doldRingD m n) ^ (n + 1) := by
  let X := TopCat.of (DoldManifold m n); let D := m + 2 * n
  obtain ⟨W_inv, hW_inv, hEval⟩ := doldEvalTop_inv_totalSq m n
  obtain ⟨V, hV⟩ := doldTotalSq_surjective m n (doldTotalSWCandidate m n)
  have hWu_ring : ∀ x : Mod2CohomologyRing X, doldEvalTop m n (V * x) = doldEvalTop m n (doldTotalSq m n x) := fun x => by
    have h1 : doldTotalSq m n x = W_inv * doldTotalSq m n (V * x) := by
      rw [map_mul, hV, ← mul_assoc, mul_comm W_inv, hW_inv, one_mul]
    rw [h1, hEval]
  have hV_sum : V = ∑ j ∈ Finset.range (D + 1),
      DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) j (V j) := by
    ext r; rw [directSum_finset_sum_apply]
    by_cases hr : r ≤ D
    · rw [Finset.sum_eq_single r (fun j _ hjr => DirectSum.of_eq_of_ne _ _ _ hjr.symm)
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h), DirectSum.of_eq_same]
    · rw [Finset.sum_eq_zero (fun j hj => DirectSum.of_eq_of_ne _ _ _ (by rw [Finset.mem_range] at hj; omega))]
      exact doldRing_homog_gt_zero m n r (by omega) _
  have hV_wu : ∀ k, k ≤ D → V k = wuClass D (DoldManifold m n) k := fun k hk => by
    refine wuClass_unique D (DoldManifold m n) hk fun y => ?_
    have h := hWu_ring (DirectSum.of (fun j => (mod2SingularCohomology j).obj (op X)) (D - k) y)
    have hL : doldEvalTop m n (V * DirectSum.of (fun j => (mod2SingularCohomology j).obj (op X)) (D - k) y) =
        manifoldEval D (DoldManifold m n) (SingularCohomology.cohomologyCast X (ZMod 2)
          (Nat.add_sub_of_le hk) (SingularCohomology.cup (V k) y)) := by
      conv_lhs => rw [hV_sum]
      rw [Finset.sum_mul, map_sum, Finset.sum_eq_single k
        (fun j hj hjk => by rw [of_mul_of, doldEvalTop]; exact evalDegree_eq_zero_of_ne _ (by rw [Finset.mem_range] at hj; omega) (of_mem_homog _ _ _))
        (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
      rw [of_mul_of, ← of_cohomologyCast X (Nat.add_sub_of_le hk), doldEvalTop, evalDegree_of_self]
    have hR : doldEvalTop m n (doldTotalSq m n (DirectSum.of (fun j => (mod2SingularCohomology j).obj (op X)) (D - k) y)) =
        manifoldEval D (DoldManifold m n) (SingularCohomology.cohomologyCast X (ZMod 2)
          (Nat.sub_add_cancel hk) (topSq X (D - k) k y)) := by
      change doldEvalTop m n (∑ i ∈ Finset.range (D + 1), ringSq X i (DirectSum.of _ (D - k) y)) = _
      rw [map_sum, Finset.sum_eq_single k
        (fun i _ hik => by rw [ringSq_of, doldEvalTop]; exact evalDegree_eq_zero_of_ne _ (by omega) (of_mem_homog _ _ _))
        (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
      rw [ringSq_of, ← of_cohomologyCast X (Nat.sub_add_cancel hk), doldEvalTop, evalDegree_of_self]
    rw [← hL, ← hR, h]
  have hSW_eq : ∑ r ∈ Finset.range (D + 1),
      DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) r (swClass D (DoldManifold m n) r) =
      doldTotalSq m n V := by
    conv_rhs => rw [hV_sum]
    change _ = ∑ i ∈ Finset.range (D + 1), ringSq X i (∑ k ∈ Finset.range (D + 1), DirectSum.of _ k (V k))
    have hR : ∑ i ∈ Finset.range (D + 1), ringSq X i (∑ k ∈ Finset.range (D + 1), DirectSum.of _ k (V k)) =
        ∑ p ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun p => p.1 + p.2 ≤ D),
          DirectSum.of (fun j => (mod2SingularCohomology j).obj (op X)) (p.2 + p.1)
            (topSq X p.2 p.1 (wuClass D (DoldManifold m n) p.2)) := by
      simp only [map_sum, ringSq_of]; rw [← Finset.sum_product']; symm
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_).trans
        (Finset.sum_congr rfl fun p hp => ?_)
      · simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
        rw [doldRing_homog_gt_zero m n (p.2 + p.1) (by omega) (topSq X p.2 p.1 _), map_zero]
      · simp only [Finset.mem_product, Finset.mem_range] at hp
        rw [hV_wu p.2 (by omega)]
    rw [hR]
    have hL : ∑ r ∈ Finset.range (D + 1),
          DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) r (swClass D (DoldManifold m n) r) =
        ∑ r ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (r + 1),
          DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) ((r - i) + i)
            (topSq X (r - i) i (wuClass D (DoldManifold m n) (r - i))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      change DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) r
        (∑ i : Fin (r + 1), SingularCohomology.cohomologyCast X (ZMod 2)
          (by have := i.isLt; omega : (r - i.val) + i.val = r)
          (topSq X (r - i.val) i.val (wuClass D (DoldManifold m n) (r - i.val)))) = _
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ => of_cohomologyCast X (by have := i.isLt; omega : (r - i.val) + i.val = r) _).trans ?_
      exact Fin.sum_univ_eq_sum_range (fun i => DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) ((r - i) + i)
        (topSq X (r - i) i (wuClass D (DoldManifold m n) (r - i)))) (r + 1)
    rw [hL]
    exact sum_range_diag_eq_filter D (fun i j => DirectSum.of (fun k => (mod2SingularCohomology k).obj (op X)) (j + i)
      (topSq X j i (wuClass D (DoldManifold m n) j)))
  exact hSW_eq.trans hV

/-- Degree-`r` Stiefel–Whitney class of `DoldManifold m n` equals the degree-`r` component of
`(1 + c)^m (1 + c + d)^{n + 1}` for every `r : ℕ`. -/
theorem swClass_dold_eq_component (m n r : ℕ) :
    swClass (m + 2 * n) (DoldManifold m n) r =
      ((1 + doldRingC m n) ^ m * (1 + doldRingC m n + doldRingD m n) ^ (n + 1)) r := by
  rw [← totalSW_dold m n, directSum_finset_sum_apply]
  by_cases hr : r ≤ m + 2 * n
  · rw [Finset.sum_eq_single r (fun j _ hjr => DirectSum.of_eq_of_ne _ _ _ hjr.symm)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h), DirectSum.of_eq_same]
  · rw [Finset.sum_eq_zero (fun j hj => DirectSum.of_eq_of_ne _ _ _ (by rw [Finset.mem_range] at hj; omega))]
    exact doldRing_homog_gt_zero m n r (by omega) _

/-! ### 5. Concrete Sanity Checks on `P(1, 1)` and `P(1, 2)` -/

/-- Non-vacuous sanity checks on `P(1, 1)` (`w₃[P(1, 1)] = 0`) and `P(1, 2)` (`w₂ w₃[P(1, 2)] = 1`). -/
theorem dold_swNumber_sanity :
    swNumber (1 + 2 * 1) (DoldManifold 1 1) [3] = 0 ∧
    swNumber (1 + 2 * 2) (DoldManifold 1 2) [2, 3] = 1 := by
  refine ⟨?_, ?_⟩
  · have hW : (1 + doldRingC 1 1) ^ 1 * (1 + doldRingC 1 1 + doldRingD 1 1) ^ 2 = 1 + doldRingC 1 1 := by
      have hc2 : doldRingC 1 1 ^ 2 = 0 := doldRingC_pow_of_gt 1 1 (by omega)
      have hd2 : doldRingD 1 1 ^ 2 = 0 := doldRingD_pow_of_gt 1 1 (by omega)
      have hsq : (1 + doldRingC 1 1 + doldRingD 1 1) ^ 2 = 1 := by
        calc (1 + doldRingC 1 1 + doldRingD 1 1) ^ 2
            = 1 + doldRingC 1 1 ^ 2 + doldRingD 1 1 ^ 2 + (doldRingC 1 1 + doldRingC 1 1) +
                (doldRingD 1 1 + doldRingD 1 1) + (doldRingC 1 1 * doldRingD 1 1 + doldRingC 1 1 * doldRingD 1 1) := by ring
          _ = 1 := by rw [hc2, hd2, zmod2_add_self, zmod2_add_self, zmod2_add_self]; simp
      rw [pow_one, hsq, mul_one]
    have hw3 : swClass (1 + 2 * 1) (DoldManifold 1 1) 3 = 0 := by
      rw [swClass_dold_eq_component 1 1 3, hW, DirectSum.add_apply,
        show (1 : Mod2CohomologyRing (TopCat.of (DoldManifold 1 1))) =
          DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 1)))) 0 _ from rfl,
        doldRingC, DirectSum.of_eq_of_ne _ _ _ (by omega : (3 : ℕ) ≠ 0),
        DirectSum.of_eq_of_ne _ _ _ (by omega : (3 : ℕ) ≠ 1), add_zero]
    rw [swNumber, SmoothWuAndStiefelWhitneyCore.swNumberOfDuality]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change doldEvalTop 1 1 (DirectSum.of _ 3 (swClass (1 + 2 * 1) (DoldManifold 1 1) 3)) = 0
    rw [hw3, map_zero, map_zero]
  · have hW : (1 + doldRingC 1 2) ^ 1 * (1 + doldRingC 1 2 + doldRingD 1 2) ^ 3 =
        1 + doldRingD 1 2 + doldRingC 1 2 * doldRingD 1 2 + doldRingD 1 2 ^ 2 := by
      have hc2 : doldRingC 1 2 ^ 2 = 0 := doldRingC_pow_of_gt 1 2 (by omega)
      have hd3 : doldRingD 1 2 ^ 3 = 0 := doldRingD_pow_of_gt 1 2 (by omega)
      have hsq : (1 + doldRingC 1 2 + doldRingD 1 2) ^ 2 = 1 + doldRingD 1 2 ^ 2 := by
        calc (1 + doldRingC 1 2 + doldRingD 1 2) ^ 2
            = 1 + doldRingD 1 2 ^ 2 + doldRingC 1 2 ^ 2 + (doldRingC 1 2 + doldRingC 1 2) +
                (doldRingD 1 2 + doldRingD 1 2) + (doldRingC 1 2 * doldRingD 1 2 + doldRingC 1 2 * doldRingD 1 2) := by ring
          _ = 1 + doldRingD 1 2 ^ 2 := by rw [hc2, zmod2_add_self, zmod2_add_self, zmod2_add_self]; simp
      calc (1 + doldRingC 1 2) ^ 1 * (1 + doldRingC 1 2 + doldRingD 1 2) ^ 3
          = (1 + doldRingC 1 2) * (1 + doldRingC 1 2 + doldRingD 1 2) * (1 + doldRingC 1 2 + doldRingD 1 2) ^ 2 := by ring
        _ = (1 + doldRingD 1 2 + doldRingC 1 2 * doldRingD 1 2 + doldRingC 1 2 ^ 2 + (doldRingC 1 2 + doldRingC 1 2)) *
              (1 + doldRingD 1 2 ^ 2) := by rw [hsq]; ring
        _ = (1 + doldRingD 1 2 + doldRingC 1 2 * doldRingD 1 2) * (1 + doldRingD 1 2 ^ 2) := by rw [hc2, zmod2_add_self]; simp
        _ = 1 + doldRingD 1 2 + doldRingC 1 2 * doldRingD 1 2 + doldRingD 1 2 ^ 2 +
              doldRingD 1 2 ^ 3 + doldRingC 1 2 * doldRingD 1 2 ^ 3 := by ring
        _ = _ := by rw [hd3, mul_zero, add_zero, add_zero]
    have hcd : doldRingC 1 2 * doldRingD 1 2 = DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 2)))) 3
        (topCohomologyEquivSingular (DoldManifold 1 2) 3 (doldMonomial 1 2 1 1)) := by simpa [pow_one] using doldRingMonomial 1 2 1 1
    have hd2 : doldRingD 1 2 ^ 2 = DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 2)))) 4
        (topCohomologyEquivSingular (DoldManifold 1 2) 4 (doldDPow 1 2 2)) := doldRingD_pow 1 2 2
    have h1 : (1 : Mod2CohomologyRing (TopCat.of (DoldManifold 1 2))) = DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 2)))) 0
        (SingularCohomology.cohomologyOne (TopCat.of (DoldManifold 1 2)) (ZMod 2)) := rfl
    have hcomp2 : DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 2)))) 2
        (swClass (1 + 2 * 2) (DoldManifold 1 2) 2) = doldRingD 1 2 := by
      rw [swClass_dold_eq_component 1 2 2, hW, hcd, hd2, h1, doldRingD]
      simp only [DirectSum.add_apply, DirectSum.of_eq_of_ne _ _ _ (by omega : (2 : ℕ) ≠ 0),
        DirectSum.of_eq_of_ne _ _ _ (by omega : (2 : ℕ) ≠ 3), DirectSum.of_eq_of_ne _ _ _ (by omega : (2 : ℕ) ≠ 4),
        DirectSum.of_eq_same, zero_add, add_zero]
    have hcomp3 : DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 2)))) 3
        (swClass (1 + 2 * 2) (DoldManifold 1 2) 3) = doldRingC 1 2 * doldRingD 1 2 := by
      rw [swClass_dold_eq_component 1 2 3, hW, hcd, hd2, h1, doldRingD]
      simp only [DirectSum.add_apply, DirectSum.of_eq_of_ne _ _ _ (by omega : (3 : ℕ) ≠ 0),
        DirectSum.of_eq_of_ne _ _ _ (by omega : (3 : ℕ) ≠ 2), DirectSum.of_eq_of_ne _ _ _ (by omega : (3 : ℕ) ≠ 4),
        DirectSum.of_eq_same, zero_add, add_zero]
    rw [swNumber, SmoothWuAndStiefelWhitneyCore.swNumberOfDuality]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change doldEvalTop 1 2
      (DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 2)))) 2 (swClass (1 + 2 * 2) (DoldManifold 1 2) 2) *
       DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (DoldManifold 1 2)))) 3 (swClass (1 + 2 * 2) (DoldManifold 1 2) 3)) = 1
    rw [hcomp2, hcomp3, show doldRingD 1 2 * (doldRingC 1 2 * doldRingD 1 2) =
      doldRingC 1 2 ^ 1 * doldRingD 1 2 ^ 2 by ring, doldEvalTop_monomial]; simp

end SymmetryPhysics.Topology.GeometricBordism.DoldSW
