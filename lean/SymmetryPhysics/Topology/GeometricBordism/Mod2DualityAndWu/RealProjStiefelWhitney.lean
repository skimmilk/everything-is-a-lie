/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.SmoothWuAndStiefelWhitney

/-!
# Wu Classes and Stiefel–Whitney Classes of Real Projective Spaces `ℝℙ^N`

Determines the complete Steenrod square action, Wu classes, Wu-formula Stiefel–Whitney classes,
and Stiefel–Whitney numbers of smooth real projective space `RealProjManifold N` for every `N : ℕ`:

1. **General Steenrod squares on `H^*(ℝℙ^N; 𝔽₂)`:**
   `rpGenPow_sq` proves `Sq^k (x_N^t) = C(t, k) · x_N^{t + k}` for all `N, t, k : ℕ`.
2. **Wu classes:**
   `wuClass_realProj` proves `v_k(ℝℙ^N) = C(N - k, k) · x_N^k` and
   `manifoldEval_rpSingularGenPow` proves `⟨x_N^N, [ℝℙ^N]⟩ = 1`.
3. **Stiefel–Whitney classes and numbers:**
   Using the `𝔽₂[t]` polynomial identity
   `∑_{k=0}^N C(N - k, k) t^k (1 + t)^k = (1 + t)^{N + 1} + t^{N + 1}`,
   `swClass_realProj` proves `w_n(ℝℙ^N) = C(N + 1, n) · x_N^n` for `n ≤ N` (and `0` for `n > N`),
   and `swNumber_realProj` proves `w_I[ℝℙ^N] = ∏_{i ∈ I} C(N + 1, i)` for every partition `I` of `N`.
-/

noncomputable section

open CategoryTheory Opposite
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.RealProjSW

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

/-! ### 1. General Cup Powers and Steenrod Squares on `ℝℙ^N` -/

private lemma cup_rpGenPow_eq (N a b : ℕ) :
    cup (topSSet (RealProjManifold N)) (rpGenPow N a) (rpGenPow N b) = rpGenPow N (a + b) := by
  induction b with
  | zero =>
    rw [rpGenPow_zero]
    exact cup_one_right (topSSet (RealProjManifold N)) (rpGenPow N a)
  | succ b ih =>
    have hassoc := cup_assoc (topSSet (RealProjManifold N)) (rpGenPow N a) (rpGenPow N b) (rpGen N)
    rw [rpGenPow_succ, ← hassoc, ih]
    have hcast : ∀ {p q : ℕ} (h : p = q),
        Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h (rpGenPow N p) =
          rpGenPow N q := by
      rintro _ _ rfl; rfl
    exact hcast (Nat.add_assoc a b 1)

/-- General Steenrod square formula on `H^*(ℝℙ^N; 𝔽₂)`:
`Sq^k (x_N^t) = C(t, k) · x_N^{t + k}` for all `N, t, k : ℕ`. -/
theorem rpGenPow_sq (N t k : ℕ) :
    ssetSq (topSSet (RealProjManifold N)) t k (rpGenPow N t) =
      (Nat.choose t k : ZMod 2) • rpGenPow N (t + k) := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [rpGenPow_zero, ssetSq_zero, Nat.choose_zero_right, Nat.cast_one, one_smul]
    | succ m =>
      rw [rpGenPow_zero, ssetSq_of_gt _ (Nat.zero_lt_succ m), Nat.choose_zero_succ,
        Nat.cast_zero, zero_smul]
  | succ t ih =>
    cases k with
    | zero =>
      rw [ssetSq_zero, Nat.choose_zero_right, Nat.cast_one, one_smul]
    | succ m =>
      rw [rpGenPow_succ, ssetSq_cup_cartan]
      let f : Fin (m + 2) → topCohomology (RealProjManifold N) ((t + 1) + (m + 1)) := fun i =>
        Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N))
          (by have := i.isLt; omega : (t + i.val) + (1 + (m + 1 - i.val)) = (t + 1) + (m + 1))
          (cup (topSSet (RealProjManifold N))
            (ssetSq (topSSet (RealProjManifold N)) t i.val (rpGenPow N t))
            (ssetSq (topSSet (RealProjManifold N)) 1 (m + 1 - i.val) (rpGen N)))
      change ∑ i : Fin (m + 2), f i = _
      have hvan : ∀ i : Fin (m + 2), i.val < m → f i = 0 := fun i hi => by
        dsimp only [f]
        rw [ssetSq_of_gt _ (by omega : 1 < m + 1 - i.val), map_zero, map_zero]
      let i0 : Fin (m + 2) := ⟨m, by omega⟩
      let i1 : Fin (m + 2) := ⟨m + 1, by omega⟩
      have hsum : ∑ i : Fin (m + 2), f i = f i0 + f i1 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hzero : ∑ i : Fin m, f i.castSucc.castSucc = 0 :=
          Finset.sum_eq_zero fun i _ => hvan i.castSucc.castSucc i.isLt
        rw [hzero, zero_add]
        rfl
      have hcast_rp : ∀ {p q : ℕ} (h : p = q),
          Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h (rpGenPow N p) =
            rpGenPow N q := by
        rintro _ _ rfl; rfl
      have hcast_sq : ∀ {a p q : ℕ} (hpq : p = q) (h1 : a + (1 + p) = (t + 1) + (m + 1))
          (h2 : a + (1 + q) = (t + 1) + (m + 1)) (u : topCohomology (RealProjManifold N) a),
          Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h1
            (cup (topSSet (RealProjManifold N)) u (ssetSq (topSSet (RealProjManifold N)) 1 p (rpGen N))) =
          Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h2
            (cup (topSSet (RealProjManifold N)) u (ssetSq (topSSet (RealProjManifold N)) 1 q (rpGen N))) := by
        rintro _ _ _ rfl _ _ _; rfl
      have hf0 : f i0 = (Nat.choose t m : ZMod 2) • rpGenPow N ((t + 1) + (m + 1)) := by
        dsimp only [f, i0]
        rw [hcast_sq (a := t + m) (p := m + 1 - m) (q := 1) (by omega) _ (by omega), ih m, rpGen_sq1]
        simp only [LinearMap.smul_apply, map_smul]
        congr 1
        have h2 : cup (topSSet (RealProjManifold N)) (rpGen N) (rpGen N) = rpGenPow N 2 := by
          rw [rpGenPow_succ, rpGenPow_one]
        rw [h2, cup_rpGenPow_eq]
        exact hcast_rp (by omega : (t + m) + 2 = (t + 1) + (m + 1))
      have hf1 : f i1 = (Nat.choose t (m + 1) : ZMod 2) • rpGenPow N ((t + 1) + (m + 1)) := by
        dsimp only [f, i1]
        rw [hcast_sq (a := t + (m + 1)) (p := m + 1 - (m + 1)) (q := 0) (by omega) _ (by omega),
          ih (m + 1), ssetSq_zero]
        simp only [LinearMap.smul_apply, map_smul]
        congr 1
        change Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) _
          (rpGenPow N ((t + (m + 1)) + 1)) = _
        exact hcast_rp (by omega : (t + (m + 1)) + 1 = (t + 1) + (m + 1))
      rw [hsum, hf0, hf1, ← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]

/-! ### 2. Singular Cohomology Generator and Wu Classes of `ℝℙ^N` -/

/-- The `t`-th power of the canonical generator of `H^*(ℝℙ^N; 𝔽₂)` in Mathlib's singular
cohomology model. -/
def rpSingularGenPow (N t : ℕ) :
    (mod2SingularCohomology t).obj (op (TopCat.of (RealProjManifold N))) :=
  topCohomologyEquivSingular (RealProjManifold N) t (rpGenPow N t)

/-- Degree-1 canonical generator of `Mod2CohomologyRing (TopCat.of (RealProjManifold N))`. -/
def rpRingGen (N : ℕ) : Mod2CohomologyRing (TopCat.of (RealProjManifold N)) :=
  DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold N)))) 1
    (rpSingularGenPow N 1)

theorem rpSingularGenPow_zero (N : ℕ) :
    rpSingularGenPow N 0 = SingularCohomology.cohomologyOne (TopCat.of (RealProjManifold N)) (ZMod 2) :=
  topCohomologyEquivSingular_one (RealProjManifold N)

theorem rpSingularGenPow_cup (N a b : ℕ) :
    SingularCohomology.cup (rpSingularGenPow N a) (rpSingularGenPow N b) =
      rpSingularGenPow N (a + b) := by
  rw [rpSingularGenPow, rpSingularGenPow, ← topCohomologyEquivSingular_cup, cup_rpGenPow_eq]
  rfl

theorem rpSingularGenPow_topSq (N t k : ℕ) :
    topSq (TopCat.of (RealProjManifold N)) t k (rpSingularGenPow N t) =
      (Nat.choose t k : ZMod 2) • rpSingularGenPow N (t + k) := by
  rw [rpSingularGenPow, ← topCohomologyEquivSingular_ssetSq, rpGenPow_sq, map_smul]
  rfl

theorem rpSingularGenPow_cast (N : ℕ) {a b : ℕ} (h : a = b) :
    SingularCohomology.cohomologyCast (TopCat.of (RealProjManifold N)) (ZMod 2) h
      (rpSingularGenPow N a) = rpSingularGenPow N b := by
  subst h; rfl

theorem rpSingularGenPow_eq_smul (N t : ℕ) (ht : t ≤ N)
    (y : (mod2SingularCohomology t).obj (op (TopCat.of (RealProjManifold N)))) :
    ∃ c : ZMod 2, y = c • rpSingularGenPow N t := by
  let y' := (topCohomologyEquivSingular (RealProjManifold N) t).symm y
  let c := rpCohomologyEquivZMod2 N t ht y'
  refine ⟨c, ?_⟩
  have hy' : y' = c • rpGenPow N t :=
    ((rpCohomologyEquivZMod2 N t ht).symm_apply_apply y').symm
  calc y = topCohomologyEquivSingular (RealProjManifold N) t y' :=
        ((topCohomologyEquivSingular (RealProjManifold N) t).apply_symm_apply y).symm
    _ = c • rpSingularGenPow N t := by rw [hy', map_smul]; rfl

theorem rpRingGen_pow (N t : ℕ) :
    rpRingGen N ^ t =
      DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold N)))) t
        (rpSingularGenPow N t) := by
  induction t with
  | zero =>
    rw [pow_zero, rpSingularGenPow_zero]; rfl
  | succ t ih =>
    rw [pow_succ, ih, rpRingGen, of_mul_of, rpSingularGenPow_cup]

/-- Fundamental-class evaluation of the top class `x_N^N ∈ H^N(ℝℙ^N; 𝔽₂)` equals `1`. -/
theorem manifoldEval_rpSingularGenPow (N : ℕ) :
    manifoldEval N (RealProjManifold N) (rpSingularGenPow N N) = 1 := by
  have hne : manifoldEval N (RealProjManifold N) ≠ 0 := manifoldEval_ne_zero N (RealProjManifold N)
  have hval : manifoldEval N (RealProjManifold N) (rpSingularGenPow N N) ≠ 0 := by
    intro h0
    apply hne
    ext y
    obtain ⟨c, rfl⟩ := rpSingularGenPow_eq_smul N N le_rfl y
    rw [map_smul, h0, smul_zero, LinearMap.zero_apply]
  generalize hv : manifoldEval N (RealProjManifold N) (rpSingularGenPow N N) = v at hval ⊢
  fin_cases v
  · exact (hval rfl).elim
  · rfl

/-- Complete Wu classes of `ℝℙ^N`: `v_k(ℝℙ^N) = C(N - k, k) · x_N^k` for every `k : ℕ`. -/
theorem wuClass_realProj (N k : ℕ) :
    wuClass N (RealProjManifold N) k = (Nat.choose (N - k) k : ZMod 2) • rpSingularGenPow N k := by
  by_cases hk : k ≤ N
  · symm
    refine wuClass_unique N (RealProjManifold N) hk fun y => ?_
    obtain ⟨c, rfl⟩ := rpSingularGenPow_eq_smul N (N - k) (Nat.sub_le N k) y
    have hcup_smul :
        SingularCohomology.cup ((Nat.choose (N - k) k : ZMod 2) • rpSingularGenPow N k)
          (c • rpSingularGenPow N (N - k)) =
        (c * (Nat.choose (N - k) k : ZMod 2)) • rpSingularGenPow N (k + (N - k)) := by
      simp only [SingularCohomology.cup, map_smul, LinearMap.smul_apply, smul_smul]
      rw [mul_comm, ← rpSingularGenPow_cup]; rfl
    rw [hcup_smul, map_smul, rpSingularGenPow_cast N (Nat.add_sub_of_le hk), map_smul,
      map_smul, rpSingularGenPow_topSq, map_smul, map_smul, map_smul,
      rpSingularGenPow_cast N (Nat.sub_add_cancel hk), map_smul, smul_smul]
  · have hgt : N < k := Nat.lt_of_not_ge hk
    rw [wuClass_of_two_mul_gt N (RealProjManifold N) (by omega : N < 2 * k),
      Nat.sub_eq_zero_of_le hgt.le, Nat.choose_eq_zero_of_lt (by omega : 0 < k),
      Nat.cast_zero, zero_smul]

/-! ### 3. Polynomial Identity and Stiefel–Whitney Classes of `ℝℙ^N` -/

/-- Polynomial identity in `𝔽₂[X]`:
`∑_{k=0}^N C(N - k, k) · X^k · (1 + X)^k = (1 + X)^{N + 1} + X^{N + 1}`. -/
theorem wu_to_sw_poly_zmod2 (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      ((Nat.choose (N - k) k : ZMod 2) •
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ k : Polynomial (ZMod 2))) =
    (1 + Polynomial.X) ^ (N + 1) + Polynomial.X ^ (N + 1) := by
  let A : ℕ → Polynomial (ZMod 2) := fun m =>
    ∑ k ∈ Finset.range (m + 1),
      ((Nat.choose (m - k) k : ZMod 2) •
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ k : Polynomial (ZMod 2)))
  change A N = _
  have hrec : ∀ m : ℕ, A (m + 2) = A (m + 1) + Polynomial.X * (1 + Polynomial.X) * A m := fun m => by
    have hsplit : A (m + 2) =
        ((Nat.choose (m + 2) 0 : ZMod 2) • (1 : Polynomial (ZMod 2))) +
        ∑ j ∈ Finset.range (m + 2),
          ((Nat.choose (m + 2 - (j + 1)) (j + 1) : ZMod 2) •
            (Polynomial.X ^ (j + 1) * (1 + Polynomial.X) ^ (j + 1) : Polynomial (ZMod 2))) := by
      dsimp only [A]
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsplit1 : A (m + 1) =
        ((Nat.choose (m + 1) 0 : ZMod 2) • (1 : Polynomial (ZMod 2))) +
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose (m + 1 - (j + 1)) (j + 1) : ZMod 2) •
            (Polynomial.X ^ (j + 1) * (1 + Polynomial.X) ^ (j + 1) : Polynomial (ZMod 2))) := by
      dsimp only [A]
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have htop : (Nat.choose (m + 2 - (m + 1 + 1)) (m + 1 + 1) : ZMod 2) = 0 := by
      rw [Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero]
    rw [hsplit, Finset.sum_range_succ, htop, zero_smul, add_zero, hsplit1]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        (Nat.choose (m + 2 - (j + 1)) (j + 1) : ZMod 2) =
          (Nat.choose (m + 1 - (j + 1)) (j + 1) : ZMod 2) + (Nat.choose (m - j) j : ZMod 2) := by
      intro j hj
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 2 - (j + 1) = (m - j) + 1 by omega,
        show m + 1 - (j + 1) = m - j by omega,
        Nat.choose_succ_succ, Nat.cast_add, add_comm]
    calc ((Nat.choose (m + 2) 0 : ZMod 2) • (1 : Polynomial (ZMod 2))) +
            ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (m + 2 - (j + 1)) (j + 1) : ZMod 2) •
                (Polynomial.X ^ (j + 1) * (1 + Polynomial.X) ^ (j + 1) : Polynomial (ZMod 2)))
        = ((Nat.choose (m + 1) 0 : ZMod 2) • (1 : Polynomial (ZMod 2))) +
            ∑ j ∈ Finset.range (m + 1),
              (((Nat.choose (m + 1 - (j + 1)) (j + 1) : ZMod 2) + (Nat.choose (m - j) j : ZMod 2)) •
                (Polynomial.X ^ (j + 1) * (1 + Polynomial.X) ^ (j + 1) : Polynomial (ZMod 2))) := by
          simp only [Nat.choose_zero_right]
          congr 1
          exact Finset.sum_congr rfl fun j hj => by rw [hstep j hj]
      _ = (((Nat.choose (m + 1) 0 : ZMod 2) • (1 : Polynomial (ZMod 2))) +
            ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (m + 1 - (j + 1)) (j + 1) : ZMod 2) •
                (Polynomial.X ^ (j + 1) * (1 + Polynomial.X) ^ (j + 1) : Polynomial (ZMod 2)))) +
            ∑ j ∈ Finset.range (m + 1),
              ((Nat.choose (m - j) j : ZMod 2) •
                (Polynomial.X ^ (j + 1) * (1 + Polynomial.X) ^ (j + 1) : Polynomial (ZMod 2))) := by
          simp only [add_smul, Finset.sum_add_distrib, add_assoc]
      _ = _ := by
          congr 1
          dsimp only [A]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.mul_smul_comm]
          congr 1
          ring
  have hchar2 : ∀ p : Polynomial (ZMod 2), p + p = 0 := fun p => by
    ext n; simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
    exact CharTwo.add_self_eq_zero _
  induction N using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [A, Finset.sum_range_one, Nat.sub_zero, Nat.choose_zero_right, pow_zero,
        mul_one, Nat.cast_one, one_smul, zero_add, pow_one]
      rw [add_assoc, hchar2 Polynomial.X, add_zero]
    | 1 =>
      simp only [A, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_succ, pow_zero,
        mul_one, Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]
      have hsq : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ 2 = 1 + Polynomial.X ^ 2 := by
        rw [sq, mul_add, add_mul, one_mul, mul_one, add_mul, one_mul, ← sq, add_assoc,
          ← add_assoc Polynomial.X, hchar2 Polynomial.X, zero_add]
      rw [hsq, add_assoc, hchar2 (Polynomial.X ^ 2), add_zero]
    | m + 2 =>
      rw [hrec m, ih (m + 1) (by omega), ih m (by omega)]
      have h1 : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (m + 2) +
          Polynomial.X * (1 + Polynomial.X) * (1 + Polynomial.X) ^ (m + 1) =
          (1 + Polynomial.X) ^ (m + 3) := by ring
      have h2 : (Polynomial.X : Polynomial (ZMod 2)) ^ (m + 2) +
          Polynomial.X * (1 + Polynomial.X) * Polynomial.X ^ (m + 1) =
          Polynomial.X ^ (m + 3) := by
        calc (Polynomial.X : Polynomial (ZMod 2)) ^ (m + 2) +
                Polynomial.X * (1 + Polynomial.X) * Polynomial.X ^ (m + 1)
            = (Polynomial.X ^ (m + 2) + Polynomial.X ^ (m + 2)) + Polynomial.X ^ (m + 3) := by ring
          _ = Polynomial.X ^ (m + 3) := by rw [hchar2, zero_add]
      calc ((1 + Polynomial.X) ^ (m + 2) + Polynomial.X ^ (m + 2)) +
              Polynomial.X * (1 + Polynomial.X) * ((1 + Polynomial.X) ^ (m + 1) + Polynomial.X ^ (m + 1))
          = ((1 + Polynomial.X) ^ (m + 2) + Polynomial.X * (1 + Polynomial.X) * (1 + Polynomial.X) ^ (m + 1)) +
              (Polynomial.X ^ (m + 2) + Polynomial.X * (1 + Polynomial.X) * Polynomial.X ^ (m + 1)) := by ring
        _ = (1 + Polynomial.X) ^ (m + 3) + Polynomial.X ^ (m + 3) := by rw [h1, h2]

private lemma coeff_X_pow_mul_one_add_X_pow (k n : ℕ) :
    (Polynomial.X ^ k * (1 + Polynomial.X) ^ k : Polynomial (ZMod 2)).coeff n =
      if k ≤ n then (Nat.choose k (n - k) : ZMod 2) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [add_comm (1 : Polynomial (ZMod 2)), add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (Polynomial.X ^ j * 1 ^ (k - j) * (Nat.choose k j : Polynomial (ZMod 2))).coeff (n - k) =
          if j = n - k then (Nat.choose k j : ZMod 2) else 0 := fun j _ => by
      rw [one_pow, mul_one, mul_comm, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
      by_cases h : j = n - k <;> simp [h, eq_comm]
    rw [Finset.sum_congr rfl hterm]
    by_cases hle : n - k ≤ k
    · rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (n - k),
        if_pos (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (n - k),
        if_neg (by simp [Finset.mem_range]; omega),
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

/-- Binomial identity mod 2 linking the Wu formula to `w(ℝℙ^N) = (1 + x)^{N + 1}`:
`∑_{i=0}^n C(N - (n - i), n - i) · C(n - i, i) = C(N + 1, n)` in `ZMod 2` for all `n ≤ N`. -/
theorem wu_to_sw_choose_zmod2 (N n : ℕ) (hn : n ≤ N) :
    ∑ i : Fin (n + 1),
      ((Nat.choose (N - (n - i.val)) (n - i.val) * Nat.choose (n - i.val) i.val : ℕ) : ZMod 2) =
    (Nat.choose (N + 1) n : ZMod 2) := by
  have hpoly := congrArg (fun p : Polynomial (ZMod 2) => p.coeff n) (wu_to_sw_poly_zmod2 N)
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    if_neg (by omega : n ≠ N + 1), add_zero] at hpoly
  have hrhs : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (N + 1)).coeff n =
      (Nat.choose (N + 1) n : ZMod 2) := by
    have h := coeff_X_pow_mul_one_add_X_pow (N + 1) (n + (N + 1))
    rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, Polynomial.coeff_X_pow_mul] at h
    exact h
  rw [hrhs] at hpoly
  rw [← hpoly]
  have hlhs : ∑ k ∈ Finset.range (N + 1),
      ((Nat.choose (N - k) k : ZMod 2) •
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ k : Polynomial (ZMod 2))).coeff n =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose (N - k) k : ZMod 2) * (Nat.choose k (n - k) : ZMod 2)) := by
    rw [show Finset.range (N + 1) = Finset.range (n + 1) ∪ (Finset.range (N + 1) \ Finset.range (n + 1)) from
      (Finset.union_sdiff_of_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1))).symm,
      Finset.sum_union Finset.disjoint_sdiff]
    have htail : ∑ k ∈ Finset.range (N + 1) \ Finset.range (n + 1),
        ((Nat.choose (N - k) k : ZMod 2) •
          (Polynomial.X ^ k * (1 + Polynomial.X) ^ k : Polynomial (ZMod 2))).coeff n = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      rw [Polynomial.coeff_smul, coeff_X_pow_mul_one_add_X_pow, if_neg (by omega), smul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_smul, coeff_X_pow_mul_one_add_X_pow, if_pos hkn, smul_eq_mul]
  rw [hlhs]
  let e : Fin (n + 1) ≃ Fin (n + 1) := Fin.revPerm
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hi : (e i).val = n - i.val := by
    change n + 1 - (i.val + 1) = n - i.val; omega
  rw [hi, Nat.sub_sub_self (Nat.lt_succ_iff.mp i.isLt), Nat.cast_mul]

/-- Complete Wu-formula Stiefel–Whitney classes of `ℝℙ^N`:
`w_n(ℝℙ^N) = C(N + 1, n) · x_N^n` for every `n ≤ N`. -/
theorem swClass_realProj (N n : ℕ) (hn : n ≤ N) :
    swClass N (RealProjManifold N) n = (Nat.choose (N + 1) n : ZMod 2) • rpSingularGenPow N n := by
  change ∑ i : Fin (n + 1),
      SingularCohomology.cohomologyCast (TopCat.of (RealProjManifold N)) (ZMod 2)
        (by have := i.isLt; omega : (n - i.val) + i.val = n)
        (topSq (TopCat.of (RealProjManifold N)) (n - i.val) i.val
          (wuClass N (RealProjManifold N) (n - i.val))) = _
  have hterm : ∀ i : Fin (n + 1),
      SingularCohomology.cohomologyCast (TopCat.of (RealProjManifold N)) (ZMod 2)
        (by have := i.isLt; omega : (n - i.val) + i.val = n)
        (topSq (TopCat.of (RealProjManifold N)) (n - i.val) i.val
          (wuClass N (RealProjManifold N) (n - i.val))) =
      ((Nat.choose (N - (n - i.val)) (n - i.val) * Nat.choose (n - i.val) i.val : ℕ) : ZMod 2) •
        rpSingularGenPow N n := fun i => by
    rw [wuClass_realProj, map_smul, rpSingularGenPow_topSq, map_smul, map_smul,
      rpSingularGenPow_cast N (by have := i.isLt; omega), smul_smul, Nat.cast_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_smul, wu_to_sw_choose_zmod2 N n hn]

/-- Above dimension `N`, `w_n(ℝℙ^N) = 0`. -/
theorem swClass_realProj_of_gt (N n : ℕ) (hn : N < n) :
    swClass N (RealProjManifold N) n = 0 :=
  @Subsingleton.elim _ (manifold_cohomology_vanish_gt N (RealProjManifold N) n hn) _ 0

/-- Ring-level Stiefel–Whitney class formula in `Mod2CohomologyRing (TopCat.of (RealProjManifold N))`:
`w_n(ℝℙ^N) = C(N + 1, n) · x_N^n` for ALL `n : ℕ`. -/
theorem swClass_realProj_ring (N n : ℕ) :
    DirectSum.of (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold N)))) n
        (swClass N (RealProjManifold N) n) =
      (Nat.choose (N + 1) n : ZMod 2) • rpRingGen N ^ n := by
  by_cases hn : n ≤ N
  · rw [swClass_realProj N n hn, rpRingGen_pow, ← DirectSum.lof_eq_of (R := ZMod 2), map_smul,
      DirectSum.lof_eq_of]
  · have hgt : N < n := Nat.lt_of_not_ge hn
    have hsub : Subsingleton ((mod2SingularCohomology n).obj (op (TopCat.of (RealProjManifold N)))) :=
      manifold_cohomology_vanish_gt N (RealProjManifold N) n hgt
    rw [swClass_realProj_of_gt N n hgt, rpRingGen_pow,
      @Subsingleton.elim _ hsub (rpSingularGenPow N n) 0, map_zero, smul_zero]

/-- Complete Stiefel–Whitney numbers of `ℝℙ^N`: for every partition `I` of `N`,
`w_I[ℝℙ^N] = ∏_{i ∈ I} C(N + 1, i)` in `ZMod 2`. -/
theorem swNumber_realProj (N : ℕ) (I : List ℕ) (hI : I.sum = N) :
    swNumber N (RealProjManifold N) I =
      (I.map fun i => (Nat.choose (N + 1) i : ZMod 2)).prod := by
  have hprod : ∀ L : List ℕ,
      (L.map fun i => DirectSum.of
        (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold N)))) i
        (swClass N (RealProjManifold N) i)).prod =
      (L.map fun i => (Nat.choose (N + 1) i : ZMod 2)).prod • rpRingGen N ^ L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      rw [ih, swClass_realProj_ring, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  change evalDegree (TopCat.of (RealProjManifold N)) N (manifoldEval N (RealProjManifold N))
    (I.map fun i => DirectSum.of
      (fun k => (mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold N)))) i
      (swClass N (RealProjManifold N) i)).prod = _
  rw [hprod I, hI, rpRingGen_pow, map_smul, evalDegree_of_self, manifoldEval_rpSingularGenPow,
    smul_eq_mul, mul_one]

/-! ### 4. Concrete Sanity Checks on `ℝℙ²`, `ℝℙ³`, and `ℝℙ⁴` -/

/-- Concrete Stiefel–Whitney numbers of `ℝℙ²`, `ℝℙ³`, and `ℝℙ⁴`. -/
theorem realProj_swNumber_sanity :
    swNumber 2 (RealProjManifold 2) [2] = 1 ∧
    swNumber 2 (RealProjManifold 2) [1, 1] = 1 ∧
    swNumber 3 (RealProjManifold 3) [3] = 0 ∧
    swNumber 4 (RealProjManifold 4) [4] = 1 ∧
    swNumber 4 (RealProjManifold 4) [2, 2] = 0 ∧
    swNumber 4 (RealProjManifold 4) [1, 1, 1, 1] = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [swNumber_realProj 2 [2] rfl]; decide
  · rw [swNumber_realProj 2 [1, 1] rfl]; decide
  · rw [swNumber_realProj 3 [3] rfl]; decide
  · rw [swNumber_realProj 4 [4] rfl]; decide
  · rw [swNumber_realProj 4 [2, 2] rfl]; decide
  · rw [swNumber_realProj 4 [1, 1, 1, 1] rfl]; decide

end SymmetryPhysics.Topology.GeometricBordism.RealProjSW
