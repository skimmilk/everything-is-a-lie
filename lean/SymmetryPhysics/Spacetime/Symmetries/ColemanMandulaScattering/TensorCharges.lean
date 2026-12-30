/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.HomogeneousCharges
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Minkowski Laplacian and Traceless Symmetric Rank-`n` Tensor Charges

Proves that every Minkowski-harmonic (`□_p P = 0`) homogeneous polynomial of degree `n ≥ 2` and
every symmetric `η`-traceless rank-`n` (`n ≥ 2`) Lorentz tensor charge `T(p, …, p)` conserved in
boosted 2 → 2 elastic scattering in `3 + 1` dimensions vanishes identically:

1. **Momentum-Space d'Alembertian (`minkLaplacian`):** Exact formulas
   `□_p ((p²)^r) = 4 r (r + 1) (p²)^{r - 1}` and
   `□_p ((b · p)(p²)^r) = 4 r (r + 2) (b · p)(p²)^{r - 1}`.
2. **Minkowski-Harmonic Vanishing (`traceless_homogeneous_conserved_eq_zero`):** Combines
   `homogeneous_even_conserved_eq_trace_power` and `homogeneous_odd_conserved_eq_linear_trace_power`
   with `minkLaplacian P = 0` to force `P = 0`.
3. **Traceless Symmetric Tensor Charge Vanishing (`symmetric_traceless_tensor_charge_eq_zero`):**
   Proves `minkLaplacian (tensorPoly T) = 0` for symmetric `η`-traceless rank-`(n + 2)` tensors,
   yielding `tensorPoly T = 0` and `∀ p, tensorCharge T p = 0`.
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open MvPolynomial
open scoped BigOperators

noncomputable section

/-! ### Section 1: Momentum-Space Minkowski Laplacian `□_p` -/

/-- Minkowski wave operator (momentum-space d'Alembertian) `□_p = ∂₀² - ∂₁² - ∂₂² - ∂₃²`. -/
def minkLaplacian : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
  (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 0).toLinearMap -
    (MvPolynomial.pderiv 1).toLinearMap.comp (MvPolynomial.pderiv 1).toLinearMap -
    (MvPolynomial.pderiv 2).toLinearMap.comp (MvPolynomial.pderiv 2).toLinearMap -
    (MvPolynomial.pderiv 3).toLinearMap.comp (MvPolynomial.pderiv 3).toLinearMap

lemma minkLaplacian_apply (P : MvPolynomial (Fin 4) ℝ) :
    minkLaplacian P =
      ∑ α : Fin 4, MvPolynomial.C (etaSign α) * MvPolynomial.pderiv α (MvPolynomial.pderiv α P) := by
  simp only [minkLaplacian, LinearMap.sub_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, Fin.sum_univ_four, etaSign, ite_true, Fin.reduceEq, ite_false,
    map_one, map_neg, one_mul, neg_mul]
  ring

private lemma pderiv_mul (α : Fin 4) (f g : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.pderiv α (f * g) = f * MvPolynomial.pderiv α g + g * MvPolynomial.pderiv α f := by
  simp [Derivation.leibniz]

private lemma pderiv_C_mul (α : Fin 4) (c : ℝ) (f : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.pderiv α (MvPolynomial.C c * f) = MvPolynomial.C c * MvPolynomial.pderiv α f := by
  rw [pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]

private lemma pderiv_minkNormSqPoly (α : Fin 4) :
    MvPolynomial.pderiv α minkNormSqPoly = MvPolynomial.C (2 * etaSign α) * MvPolynomial.X α := by
  fin_cases α <;>
    simp [minkNormSqPoly, etaSign, MvPolynomial.pderiv_X, pow_two, map_ofNat] <;> ring

private lemma pderiv_minkDotPoly (b : Momentum) (α : Fin 4) :
    MvPolynomial.pderiv α (minkDotPoly b) = MvPolynomial.C (etaSign α * b α) := by
  fin_cases α <;> simp [minkDotPoly, etaSign, MvPolynomial.pderiv_X]

private lemma pderiv_pow_minkNormSq (α : Fin 4) (r : ℕ) :
    MvPolynomial.pderiv α (minkNormSqPoly ^ r) =
      MvPolynomial.C (2 * (r : ℝ) * etaSign α) * MvPolynomial.X α * minkNormSqPoly ^ (r - 1) := by
  cases r with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz_pow, smul_eq_mul, pderiv_minkNormSqPoly]
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one,
      map_natCast, map_ofNat]
    ring

/-- Exact d'Alembertian of `(p²)^r`: `□_p ((p²)^r) = 4 r (r + 1) (p²)^{r - 1}`. -/
theorem minkLaplacian_minkNormSqPoly_pow {r : ℕ} (hr : 1 ≤ r) :
    minkLaplacian (minkNormSqPoly ^ r) =
      MvPolynomial.C (4 * (r : ℝ) * ((r : ℝ) + 1)) * minkNormSqPoly ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [minkLaplacian_apply]
  have hterm (α : Fin 4) :
      MvPolynomial.C (etaSign α) *
          MvPolynomial.pderiv α (MvPolynomial.pderiv α (minkNormSqPoly ^ (k + 1))) =
        MvPolynomial.C (2 * ((k + 1 : ℕ) : ℝ)) * minkNormSqPoly ^ k +
          MvPolynomial.C (4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) * etaSign α) *
            MvPolynomial.X α ^ 2 * minkNormSqPoly ^ (k - 1) := by
    rw [pderiv_pow_minkNormSq, Nat.add_sub_cancel]
    have hsq_eta : etaSign α * etaSign α = 1 := by fin_cases α <;> simp [etaSign]
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, pderiv_C_mul, MvPolynomial.pderiv_X_self,
        Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
      rw [← map_mul]; congr 1
      rw [show etaSign α * (2 * ((0 + 1 : ℕ) : ℝ) * etaSign α) =
        2 * ((0 + 1 : ℕ) : ℝ) * (etaSign α * etaSign α) by ring, hsq_eta, mul_one]
    | succ j =>
      rw [pderiv_mul, pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one, pderiv_pow_minkNormSq]
      simp only [Nat.add_sub_cancel]
      have hmul : (MvPolynomial.C (etaSign α) : MvPolynomial (Fin 4) ℝ) *
            MvPolynomial.C (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α) =
          MvPolynomial.C (2 * ((j + 1 + 1 : ℕ) : ℝ)) := by
        rw [← map_mul]; congr 1
        rw [show etaSign α * (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α) =
          2 * ((j + 1 + 1 : ℕ) : ℝ) * (etaSign α * etaSign α) by ring, hsq_eta, mul_one]
      have hmul2 : (MvPolynomial.C (etaSign α) : MvPolynomial (Fin 4) ℝ) *
            (MvPolynomial.C (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α) *
              MvPolynomial.C (2 * ((j + 1 : ℕ) : ℝ) * etaSign α)) =
          MvPolynomial.C (4 * ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * etaSign α) := by
        rw [← map_mul, ← map_mul]; congr 1
        rw [show etaSign α * (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α *
            (2 * ((j + 1 : ℕ) : ℝ) * etaSign α)) =
          4 * ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * etaSign α *
            (etaSign α * etaSign α) by ring, hsq_eta, mul_one]
      calc MvPolynomial.C (etaSign α) *
            (MvPolynomial.C (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α) * MvPolynomial.X α *
              (MvPolynomial.C (2 * ((j + 1 : ℕ) : ℝ) * etaSign α) * MvPolynomial.X α *
                minkNormSqPoly ^ j) +
             minkNormSqPoly ^ (j + 1) * MvPolynomial.C (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α))
          = (MvPolynomial.C (etaSign α) * MvPolynomial.C (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α)) *
              minkNormSqPoly ^ (j + 1) +
            (MvPolynomial.C (etaSign α) *
              (MvPolynomial.C (2 * ((j + 1 + 1 : ℕ) : ℝ) * etaSign α) *
                MvPolynomial.C (2 * ((j + 1 : ℕ) : ℝ) * etaSign α))) *
              MvPolynomial.X α ^ 2 * minkNormSqPoly ^ j := by ring
        _ = _ := by rw [hmul, hmul2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [etaSign, ite_true, Fin.reduceEq, ite_false, mul_one, mul_neg, map_neg, neg_mul,
    Nat.add_sub_cancel]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero, neg_zero]
    push_cast; simp only [map_mul, map_add, map_one, map_ofNat]; ring
  | succ j =>
    have hpow : minkNormSqPoly ^ (j + 1) = minkNormSqPoly * minkNormSqPoly ^ j := by
      rw [pow_succ']
    have hsumX : MvPolynomial.C (4 * ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          MvPolynomial.X 0 ^ 2 * minkNormSqPoly ^ j +
        -(MvPolynomial.C (4 * ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          MvPolynomial.X 1 ^ 2 * minkNormSqPoly ^ j) +
        -(MvPolynomial.C (4 * ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          MvPolynomial.X 2 ^ 2 * minkNormSqPoly ^ j) +
        -(MvPolynomial.C (4 * ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          MvPolynomial.X 3 ^ 2 * minkNormSqPoly ^ j) =
        MvPolynomial.C (4 * ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          minkNormSqPoly ^ (j + 1) := by
      rw [hpow, minkNormSqPoly]; ring
    simp only [Nat.add_sub_cancel]
    rw [hsumX]
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_ofNat, map_natCast]
    ring

/-- Exact d'Alembertian of `(b · p) · (p²)^r`: `□_p ((b · p) (p²)^r) = 4 r (r + 2) (b · p) (p²)^{r - 1}`. -/
theorem minkLaplacian_minkDotPoly_mul_pow (b : Momentum) {r : ℕ} (hr : 1 ≤ r) :
    minkLaplacian (minkDotPoly b * minkNormSqPoly ^ r) =
      MvPolynomial.C (4 * (r : ℝ) * ((r : ℝ) + 2)) * minkDotPoly b * minkNormSqPoly ^ (r - 1) := by
  have hprod (α : Fin 4) :
      MvPolynomial.pderiv α (MvPolynomial.pderiv α (minkDotPoly b * minkNormSqPoly ^ r)) =
        2 * MvPolynomial.pderiv α (minkDotPoly b) * MvPolynomial.pderiv α (minkNormSqPoly ^ r) +
          minkDotPoly b * MvPolynomial.pderiv α (MvPolynomial.pderiv α (minkNormSqPoly ^ r)) := by
    have h0 : MvPolynomial.pderiv α (MvPolynomial.pderiv α (minkDotPoly b)) = 0 := by
      rw [pderiv_minkDotPoly, MvPolynomial.pderiv_C]
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, h0]
    ring
  rw [minkLaplacian_apply]
  simp_rw [hprod, mul_add]
  rw [Finset.sum_add_distrib]
  have h2 : ∑ α : Fin 4, MvPolynomial.C (etaSign α) *
      (minkDotPoly b * MvPolynomial.pderiv α (MvPolynomial.pderiv α (minkNormSqPoly ^ r))) =
      minkDotPoly b * minkLaplacian (minkNormSqPoly ^ r) := by
    rw [minkLaplacian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  have h1 : ∑ α : Fin 4, MvPolynomial.C (etaSign α) *
      (2 * MvPolynomial.pderiv α (minkDotPoly b) * MvPolynomial.pderiv α (minkNormSqPoly ^ r)) =
      MvPolynomial.C (4 * (r : ℝ)) * minkDotPoly b * minkNormSqPoly ^ (r - 1) := by
    simp_rw [pderiv_minkDotPoly, pderiv_pow_minkNormSq]
    rw [Fin.sum_univ_four]
    simp only [etaSign, ite_true, Fin.reduceEq, ite_false, one_mul, mul_one, neg_mul, mul_neg,
      map_one, map_neg, map_mul, map_ofNat, map_natCast, minkDotPoly]
    ring
  rw [h1, h2, minkLaplacian_minkNormSqPoly_pow hr]
  simp only [map_mul, map_add, map_one, map_ofNat, map_natCast]
  ring

/-- **Traceless Homogeneous Conserved Polynomials Vanish:** If `P` is homogeneous of degree `n ≥ 2`,
Minkowski-harmonic (`minkLaplacian P = 0`), and conserved on a nonempty open set of boosted 2 → 2
elastic scattering angles, then `P = 0` identically. -/
theorem traceless_homogeneous_conserved_eq_zero {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    {n : ℕ} (hn : 2 ≤ n) (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.IsHomogeneous n) (htrace : minkLaplacian P = 0)
    (hcons : ∀ (A : SL2C), ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P + MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P + MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P) :
    P = 0 := by
  rcases Nat.even_or_odd n with ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩
  · have hr : 1 ≤ r := by omega
    have hP' : P.IsHomogeneous (2 * r) := by rwa [show 2 * r = n by omega]
    obtain ⟨c, rfl⟩ := homogeneous_even_conserved_eq_trace_power hm hk hU hne hr P hP' hcons
    have hlap : minkLaplacian (MvPolynomial.C c * minkNormSqPoly ^ r) =
        MvPolynomial.C (c * (4 * (r : ℝ) * ((r : ℝ) + 1))) * minkNormSqPoly ^ (r - 1) := by
      have hsmul : MvPolynomial.C c * minkNormSqPoly ^ r = c • minkNormSqPoly ^ r := by
        rw [Algebra.smul_def]; rfl
      rw [hsmul, map_smul, minkLaplacian_minkNormSqPoly_pow hr, Algebra.smul_def, ← mul_assoc]
      change MvPolynomial.C c * MvPolynomial.C (4 * (r : ℝ) * ((r : ℝ) + 1)) * _ = _
      rw [← map_mul]
    rw [hlap] at htrace
    have hev := congr_arg (MvPolynomial.eval (![1, 0, 0, 0] : Momentum)) htrace
    simp only [map_mul, map_pow, MvPolynomial.eval_C, eval_minkNormSqPoly, map_zero,
      show minkNormSq ![1, 0, 0, 0] = 1 by simp [minkNormSq_eq], one_pow, mul_one] at hev
    have hcoeff : 4 * (r : ℝ) * ((r : ℝ) + 1) ≠ 0 := by
      have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      positivity
    have hc : c = 0 := (mul_eq_zero.mp hev).resolve_right hcoeff
    simp [hc]
  · have hr : 1 ≤ r := by omega
    have hP' : P.IsHomogeneous (2 * r + 1) := hr_eq ▸ hP
    obtain ⟨b, rfl⟩ := homogeneous_odd_conserved_eq_linear_trace_power hm hk hU hne hr P hP' hcons
    rw [minkLaplacian_minkDotPoly_mul_pow b hr] at htrace
    have hcoeff : 4 * (r : ℝ) * ((r : ℝ) + 2) ≠ 0 := by
      have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      positivity
    have hdot0 : ∀ p : Momentum, 0 < minkNormSq p → minkDot b p = 0 := by
      intro p hp
      have hev := congr_arg (MvPolynomial.eval p) htrace
      simp only [map_mul, map_pow, MvPolynomial.eval_C, eval_minkDotPoly, eval_minkNormSqPoly,
        map_zero] at hev
      have h1 := (mul_eq_zero.mp hev).resolve_right (pow_ne_zero _ hp.ne')
      exact (mul_eq_zero.mp h1).resolve_left hcoeff
    have hb0 : b 0 = 0 := by
      have h := hdot0 ![1, 0, 0, 0] (by rw [minkNormSq_eq]; simp)
      simpa [minkDot] using h
    have hb1 : b 1 = 0 := by
      have h := hdot0 ![2, 1, 0, 0] (by
        rw [minkNormSq_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num)
      simp [minkDot, hb0] at h; exact h
    have hb2 : b 2 = 0 := by
      have h := hdot0 ![2, 0, 1, 0] (by
        rw [minkNormSq_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num)
      simp [minkDot, hb0] at h; exact h
    have hb3 : b 3 = 0 := by
      have h := hdot0 ![2, 0, 0, 1] (by
        rw [minkNormSq_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num)
      simp [minkDot, hb0] at h; exact h
    have hb : b = 0 := by ext i; fin_cases i <;> assumption
    simp [hb, minkDotPoly]

/-! ### Section 2: Symmetric `η`-Traceless Rank-`n` Tensor Charges -/

/-- Polynomial `T(p, …, p) = ∑_μ T(μ) ∏_i X_{μ_i}` associated to a rank-`n` tensor `T`. -/
def tensorPoly {n : ℕ} (T : (Fin n → Fin 4) → ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ μ : Fin n → Fin 4, MvPolynomial.C (T μ) * ∏ i : Fin n, MvPolynomial.X (μ i)

/-- Real-valued momentum charge `p ↦ T(p, …, p)` associated to a rank-`n` tensor `T`. -/
def tensorCharge {n : ℕ} (T : (Fin n → Fin 4) → ℝ) (p : Momentum) : ℝ :=
  ∑ μ : Fin n → Fin 4, T μ * ∏ i : Fin n, p (μ i)

/-- Symmetry of a rank-`n` tensor under arbitrary index permutations. -/
def IsSymmetricTensor {n : ℕ} (T : (Fin n → Fin 4) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (μ : Fin n → Fin 4), T (μ ∘ σ) = T μ

/-- Minkowski `η`-tracelessness of a rank-`(n + 2)` tensor in its first two indices. -/
def IsEtaTraceless {n : ℕ} (T : (Fin (n + 2) → Fin 4) → ℝ) : Prop :=
  ∀ ν : Fin n → Fin 4, ∑ α : Fin 4, etaSign α * T (Fin.cons α (Fin.cons α ν)) = 0

lemma eval_tensorPoly {n : ℕ} (T : (Fin n → Fin 4) → ℝ) (p : Momentum) :
    MvPolynomial.eval p (tensorPoly T) = tensorCharge T p := by
  simp [tensorPoly, tensorCharge, map_sum, map_prod]

lemma isHomogeneous_tensorPoly {n : ℕ} (T : (Fin n → Fin 4) → ℝ) :
    (tensorPoly T).IsHomogeneous n := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ _ => ?_
  have hprod : (∏ i : Fin n, (MvPolynomial.X (μ i) : MvPolynomial (Fin 4) ℝ)).IsHomogeneous n := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
        (fun i => (MvPolynomial.X (μ i) : MvPolynomial (Fin 4) ℝ)) (fun _ => 1)
        (fun i _ => MvPolynomial.isHomogeneous_X ℝ (μ i))
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (T μ)).mul hprod

private lemma pderiv_finset_prod {ι : Type*} [DecidableEq ι] (α : Fin 4) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.pderiv α (∏ i ∈ s, f i) =
      ∑ i ∈ s, MvPolynomial.pderiv α (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, add_comm, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

private lemma pderiv_twice_prod_X {n : ℕ} (α : Fin 4) (μ : Fin n → Fin 4) :
    MvPolynomial.pderiv α (MvPolynomial.pderiv α (∏ i : Fin n, (MvPolynomial.X (μ i) : MvPolynomial (Fin 4) ℝ))) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        if μ i = α ∧ μ j = α then ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.X (μ k) else 0 := by
  rw [pderiv_finset_prod, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases hi : μ i = α
  · rw [if_pos hi, one_mul, pderiv_finset_prod]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hj : μ j = α
    · simp [hi, hj]
    · simp [hi, hj]
  · rw [if_neg hi, zero_mul, map_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => by simp [hi]

/-- Every symmetric `η`-traceless rank-`(n + 2)` tensor defines a Minkowski-harmonic polynomial. -/
theorem minkLaplacian_tensorPoly_eq_zero {n : ℕ} (T : (Fin (n + 2) → Fin 4) → ℝ)
    (hsym : IsSymmetricTensor T) (htrace : IsEtaTraceless T) :
    minkLaplacian (tensorPoly T) = 0 := by
  rw [minkLaplacian_apply]
  have h1 : ∀ α : Fin 4,
      MvPolynomial.C (etaSign α) * MvPolynomial.pderiv α (MvPolynomial.pderiv α (tensorPoly T)) =
        ∑ i : Fin (n + 2), ∑ j ∈ Finset.univ.erase i,
          ∑ μ : Fin (n + 2) → Fin 4,
            if μ i = α ∧ μ j = α then
              MvPolynomial.C (etaSign α * T μ) *
                ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.X (μ k)
            else 0 := by
    intro α
    rw [tensorPoly, map_sum, map_sum, Finset.mul_sum]
    have hinner (μ : Fin (n + 2) → Fin 4) :
        MvPolynomial.C (etaSign α) *
          MvPolynomial.pderiv α (MvPolynomial.pderiv α (MvPolynomial.C (T μ) * ∏ i : Fin (n + 2), MvPolynomial.X (μ i))) =
          ∑ i : Fin (n + 2), ∑ j ∈ Finset.univ.erase i,
            if μ i = α ∧ μ j = α then
              MvPolynomial.C (etaSign α * T μ) *
                ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.X (μ k)
            else 0 := by
      rw [pderiv_C_mul, pderiv_C_mul, pderiv_twice_prod_X, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [map_mul]; ring
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  let σ₁ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i
  let j' : Fin (n + 2) := σ₁.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    have := congr_arg σ₁ h
    simp [j', σ₁] at this
    exact hij this
  let σ₂ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 1 j'
  let e : Equiv.Perm (Fin (n + 2)) := σ₂.trans σ₁
  have he0 : e 0 = i := by
    dsimp [e, σ₂, σ₁]
    rw [Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj'0.symm, Equiv.swap_apply_left]
  have he1 : e 1 = j := by
    dsimp [e, σ₂, σ₁]
    rw [Equiv.swap_apply_left]
    exact σ₁.apply_symm_apply j
  let reindex : (Fin (n + 2) → Fin 4) ≃ (Fin (n + 2) → Fin 4) :=
    Equiv.arrowCongr e (Equiv.refl (Fin 4))
  have hpair : ∀ α : Fin 4,
      ∑ μ : Fin (n + 2) → Fin 4,
        (if μ i = α ∧ μ j = α then
          MvPolynomial.C (etaSign α * T μ) *
            ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.X (μ k)
         else 0) =
      ∑ ν : Fin n → Fin 4,
        MvPolynomial.C (etaSign α * T (Fin.cons α (Fin.cons α ν))) *
          ∏ k : Fin n, MvPolynomial.X (ν k) := by
    intro α
    rw [← Equiv.sum_comp reindex]
    have hreindex (μ : Fin (n + 2) → Fin 4) :
        (if reindex μ i = α ∧ reindex μ j = α then
          MvPolynomial.C (etaSign α * T (reindex μ)) *
            ∏ k ∈ (Finset.univ.erase i).erase j, MvPolynomial.X (reindex μ k)
         else 0) =
        if μ 0 = α ∧ μ 1 = α then
          MvPolynomial.C (etaSign α * T μ) *
            ∏ k : Fin n, MvPolynomial.X (μ k.succ.succ)
        else 0 := by
      have hi_eq : reindex μ i = μ 0 := by
        simp [reindex, Equiv.arrowCongr_apply, ← he0]
      have hj_eq : reindex μ j = μ 1 := by
        simp [reindex, Equiv.arrowCongr_apply, ← he1]
      have hT_eq : T (reindex μ) = T μ := hsym e.symm μ
      have hprod_eq : ∏ k ∈ (Finset.univ.erase i).erase j,
            (MvPolynomial.X (reindex μ k) : MvPolynomial (Fin 4) ℝ) =
          ∏ k : Fin n, (MvPolynomial.X (μ k.succ.succ) : MvPolynomial (Fin 4) ℝ) := by
        have hstep1 : ∏ k ∈ (Finset.univ.erase i).erase j,
              (MvPolynomial.X (reindex μ k) : MvPolynomial (Fin 4) ℝ) =
            ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 2))).erase 1,
              (MvPolynomial.X (μ k) : MvPolynomial (Fin 4) ℝ) := by
          refine Finset.prod_nbij (fun k => e.symm k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
            exact Finset.mem_erase.mpr ⟨fun h => hk.1 (by rw [← he1, ← h, e.apply_symm_apply]),
              Finset.mem_erase.mpr ⟨fun h => hk.2 (by rw [← he0, ← h, e.apply_symm_apply]),
                Finset.mem_univ _⟩⟩
          · intro a _ b _ hab; exact e.symm.injective hab
          · intro k hk
            refine ⟨e k, ?_, e.symm_apply_apply k⟩
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
            exact ⟨fun h => hk.1 (e.injective (h.trans he1.symm)),
                   fun h => hk.2 (e.injective (h.trans he0.symm))⟩
          · intro k _; rfl
        have hstep2 : ∏ k : Fin n, (MvPolynomial.X (μ k.succ.succ) : MvPolynomial (Fin 4) ℝ) =
            ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 2))).erase 1,
              (MvPolynomial.X (μ k) : MvPolynomial (Fin 4) ℝ) := by
          refine Finset.prod_nbij (fun k : Fin n => k.succ.succ) ?_ ?_ ?_ ?_
          · intro k _
            exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
              Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
          · intro a _ b _ hab; exact Fin.succ_injective _ (Fin.succ_injective _ hab)
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
            refine Fin.cases (fun h => absurd rfl h.2) (fun k' =>
              Fin.cases (fun h => absurd rfl h.1) (fun k'' _ => ⟨k'', Finset.mem_univ _, rfl⟩) k') k hk
          · intro k _; rfl
        exact hstep1.trans hstep2.symm
      rw [hi_eq, hj_eq, hT_eq, hprod_eq]
    simp_rw [hreindex]
    let split : (Fin 4 × Fin 4 × (Fin n → Fin 4)) ≃ (Fin (n + 2) → Fin 4) :=
      { toFun := fun ⟨a, b, ν⟩ => Fin.cons a (Fin.cons b ν)
        invFun := fun μ => (μ 0, μ 1, fun k => μ k.succ.succ)
        left_inv := fun ⟨a, b, ν⟩ => by simp
        right_inv := fun μ => by
          ext k
          refine Fin.cases rfl (fun k' => Fin.cases rfl (fun k'' => rfl) k') k }
    rw [← Equiv.sum_comp split]
    simp only [Fintype.sum_prod_type, split, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_eq_single α _ (by simp)]
    · rw [Finset.sum_eq_single α _ (by simp)]
      · refine Finset.sum_congr rfl fun ν _ => by simp
      · intro b _ hb; refine Finset.sum_eq_zero fun ν _ => by simp [hb]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun ν _ => by simp [ha]
  simp_rw [hpair]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [← Finset.sum_mul, ← map_sum, htrace ν, map_zero, zero_mul]

/-- **Headline Tensor-Charge Vanishing Theorem:** Every symmetric `η`-traceless rank-`n`
(`n ≥ 2`) Lorentz tensor charge `T(p, …, p)` conserved on a nonempty open set of boosted 2 → 2
elastic scattering angles vanishes identically (`tensorPoly T = 0` and `∀ p, tensorCharge T p = 0`). -/
theorem symmetric_traceless_tensor_charge_eq_zero {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    {n : ℕ} (T : (Fin (n + 2) → Fin 4) → ℝ)
    (hsym : IsSymmetricTensor T) (htrace : IsEtaTraceless T)
    (hcons : ∀ (A : SL2C), ∀ u ∈ U,
      tensorCharge T (sl2Act A (cmIn₁ m k)) + tensorCharge T (sl2Act A (cmIn₂ m k)) =
      tensorCharge T (sl2Act A (cmOut₁ m k u.1)) + tensorCharge T (sl2Act A (cmOut₂ m k u.1))) :
    tensorPoly T = 0 ∧ ∀ p : Momentum, tensorCharge T p = 0 := by
  have hP0 : tensorPoly T = 0 :=
    traceless_homogeneous_conserved_eq_zero hm hk hU hne (by omega : 2 ≤ n + 2)
      (tensorPoly T) (isHomogeneous_tensorPoly T) (minkLaplacian_tensorPoly_eq_zero T hsym htrace)
      (fun A u hu => by simpa [eval_tensorPoly] using hcons A u hu)
  exact ⟨hP0, fun p => by rw [← eval_tensorPoly, hP0, map_zero]⟩

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
