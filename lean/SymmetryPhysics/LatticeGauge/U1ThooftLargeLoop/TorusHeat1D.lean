/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.RW1DKernel

/-!
# 1D Torus Heat Kernel `torusHeat1D`: Wrapping & Semigroup Identity

Defines the symmetric 1D torus distance `torusDist1D M z` and the 1D torus heat kernel
`torusHeat1D M t z` on `ZMod M`, proving its exact Poisson-wrapping identity and semigroup
convolution law:

1. `torusDist1D_le_half`, `torusDist1D_neg`, `torusDist1D_add_le`: triangle inequality and symmetry.
2. `torusHeat1D_eq_cexp`: exact complex exponential representation on `ZMod M`.
3. `torusHeat1D_eq_tsum_rw1D`: `torusHeat1D M t z = ∑'_{n : ℤ, (n : ZMod M) = z} rw1D t n ≥ 0`,
   implying `rw1D t n ≤ torusHeat1D M t (n : ZMod M)` and `torusHeat1D M t z ≤ torusHeat1D M t 0 ≤ 1`.
4. `torusHeat1D_semigroup`: `torusHeat1D M (s + t) z = ∑ w : ZMod M, torusHeat1D M s w * torusHeat1D M t (z - w)`.
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

noncomputable section

/-- Symmetric 1D torus distance `d_M(z) = min z.val (M - z.val) ∈ [0, M / 2]`. -/
def torusDist1D (M : ℕ) [NeZero M] (z : ZMod M) : ℕ := min z.val (M - z.val)

lemma torusDist1D_le_half (M : ℕ) [NeZero M] (z : ZMod M) : 2 * torusDist1D M z ≤ M := by
  unfold torusDist1D; have := z.val_lt; omega

lemma torusDist1D_zero (M : ℕ) [NeZero M] : torusDist1D M 0 = 0 := by simp [torusDist1D]

lemma torusDist1D_neg (M : ℕ) [NeZero M] (z : ZMod M) : torusDist1D M (-z) = torusDist1D M z := by
  unfold torusDist1D
  by_cases hz : z = 0
  · subst hz; simp
  · have hvLt : z.val < M := z.val_lt
    have hvPos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero _).mp h)
    have hNeg : (-z).val = M - z.val := by
      have h1 : (-z) = ((M - z.val : ℕ) : ZMod M) := by
        have hC : ((M - z.val + z.val : ℕ) : ZMod M) = 0 := by rw [Nat.sub_add_cancel hvLt.le, ZMod.natCast_self]
        push_cast at hC; rw [ZMod.natCast_zmod_val] at hC; linear_combination -hC
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    rw [hNeg, Nat.sub_sub_self hvLt.le, min_comm]

lemma torusDist1D_add_le (M : ℕ) [NeZero M] (a b : ZMod M) :
    torusDist1D M (a + b) ≤ torusDist1D M a + torusDist1D M b := by
  unfold torusDist1D
  have ha := a.val_lt; have hb := b.val_lt
  rw [ZMod.val_add a b]
  by_cases h : a.val + b.val < M
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hlt : a.val + b.val - M < M := by omega
    rw [show (a.val + b.val) % M = a.val + b.val - M by
      rw [← Nat.mod_eq_of_lt hlt, ← Nat.add_mod_right (a.val + b.val - M) M, Nat.sub_add_cancel (by omega)]]
    omega

/-- 1D torus heat kernel on `ZMod M`:
`p_t(z) = (1 / M) ∑_{q ∈ ZMod M} e^{-4t sin²(π q / M)} cos(2π q z / M)`. -/
def torusHeat1D (M : ℕ) [NeZero M] (t : ℝ) (z : ZMod M) : ℝ :=
  (1 / (M : ℝ)) * ∑ q : ZMod M,
    Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) *
      Real.cos (2 * Real.pi * ((q.val * z.val : ℕ) : ℝ) / (M : ℝ))

private lemma cexp_zmod_congr (M : ℕ) [NeZero M] {a b : ℤ} (h : (a : ZMod M) = (b : ZMod M)) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (M : ℂ)) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b M).mp h).symm
  have hrC : (a : ℂ) = (b : ℂ) + (M : ℂ) * (r : ℂ) := by
    have : a = b + (M : ℤ) * r := by linarith
    exact_mod_cast this
  rw [hrC, show 2 * (Real.pi : ℂ) * Complex.I * ((b : ℂ) + (M : ℂ) * (r : ℂ)) / (M : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / (M : ℂ) + (r : ℂ) * (2 * Real.pi * Complex.I) by
    field_simp [hM0], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- 1D finite character orthogonality on `ZMod M`. -/
lemma sum_zmod_cexp (M : ℕ) [NeZero M] (k : ZMod M) :
    (∑ q : ZMod M, Complex.exp (2 * Real.pi * Complex.I * ((q.val * k.val : ℕ) : ℂ) / (M : ℂ))) =
      if k = 0 then (M : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [ZMod.card]
  · rw [if_neg hk]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (M : ℂ))
    have hωNe1 : ω ≠ 1 := by
      intro h1
      have hRe := congrArg Complex.re h1
      have hArg : 2 * Real.pi * Complex.I * (k.val : ℂ) / (M : ℂ) =
          ((2 * Real.pi * (k.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      dsimp only [ω] at hRe; rw [hArg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hRe
      have hMP : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
      have hv : 0 < k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero _).mp h)
      have hPos : 0 < Real.pi * (k.val : ℝ) / (M : ℝ) := by positivity
      have hLt : Real.pi * (k.val : ℝ) / (M : ℝ) < Real.pi := by
        have : (k.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr k.val_lt
        rw [div_lt_iff₀ hMP]; nlinarith [Real.pi_pos]
      have hSin0 : (Real.sin (Real.pi * (k.val : ℝ) / (M : ℝ))) ^ 2 = 0 := by
        have h2 := Real.cos_two_mul' (Real.pi * (k.val : ℝ) / (M : ℝ))
        have hSC := Real.sin_sq_add_cos_sq (Real.pi * (k.val : ℝ) / (M : ℝ))
        rw [show 2 * (Real.pi * (k.val : ℝ) / (M : ℝ)) = 2 * Real.pi * (k.val : ℝ) / (M : ℝ) by ring] at h2
        linarith
      have hSinPos : 0 < Real.sin (Real.pi * (k.val : ℝ) / (M : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi hPos hLt
      nlinarith
    have hShift : ω * (∑ q : ZMod M, Complex.exp (2 * Real.pi * Complex.I * ((q.val * k.val : ℕ) : ℂ) / (M : ℂ))) =
        ∑ q : ZMod M, Complex.exp (2 * Real.pi * Complex.I * ((q.val * k.val : ℕ) : ℂ) / (M : ℂ)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ fun q => ?_
      dsimp only [ω]; rw [← Complex.exp_add]
      have hL : 2 * Real.pi * Complex.I * (k.val : ℂ) / (M : ℂ) +
          2 * Real.pi * Complex.I * ((q.val * k.val : ℕ) : ℂ) / (M : ℂ) =
          2 * Real.pi * Complex.I * ((((k.val : ℤ) + (q.val : ℤ) * (k.val : ℤ)) : ℤ) : ℂ) / (M : ℂ) := by
        push_cast; ring
      have hR : 2 * Real.pi * Complex.I * ((((Equiv.addRight (1 : ZMod M) q).val * k.val : ℕ) : ℂ)) / (M : ℂ) =
          2 * Real.pi * Complex.I * (((((q + 1).val : ℤ) * (k.val : ℤ)) : ℤ) : ℂ) / (M : ℂ) := by
        push_cast; rfl
      rw [hL, hR]
      exact cexp_zmod_congr M (by push_cast; simp; ring)
    exact mul_left_cancel₀ (sub_ne_zero.mpr hωNe1) (by linear_combination hShift)

/-- Exact complex exponential form of `torusHeat1D M t z` (both `+` and `-` phase signs). -/
lemma torusHeat1D_eq_cexp (M : ℕ) [NeZero M] (t : ℝ) (z : ZMod M) :
    (torusHeat1D M t z : ℂ) =
      (1 / (M : ℂ)) * ∑ q : ZMod M,
        (Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)) ∧
    (torusHeat1D M t z : ℂ) =
      (1 / (M : ℂ)) * ∑ q : ZMod M,
        (Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ))) := by
  let cF (q : ZMod M) : ℂ := (Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) : ℂ)
  have hNeg : ∀ q : ZMod M, cF (-q) * Complex.exp (2 * Real.pi * Complex.I * (((-q).val * z.val : ℕ) : ℂ) / (M : ℂ)) =
      cF q * Complex.exp (-(2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ))) := fun q => by
    congr 1
    · dsimp only [cF]; congr 2; congr 1
      by_cases hq : q = 0
      · subst hq; simp
      · have hvLt : q.val < M := q.val_lt
        have hvPos : 0 < q.val := Nat.pos_of_ne_zero fun h => hq ((ZMod.val_eq_zero _).mp h)
        have hNq : (-q).val = M - q.val := by
          have h1 : (-q) = ((M - q.val : ℕ) : ZMod M) := by
            have hC' : ((M - q.val + q.val : ℕ) : ZMod M) = 0 := by rw [Nat.sub_add_cancel hvLt.le, ZMod.natCast_self]
            push_cast at hC'; rw [ZMod.natCast_zmod_val] at hC'; linear_combination -hC'
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        rw [hNq, Nat.cast_sub hvLt.le, mul_sub, sub_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M)),
          Real.sin_pi_sub]
    · have hL : 2 * Real.pi * Complex.I * (((-q).val * z.val : ℕ) : ℂ) / (M : ℂ) =
          2 * Real.pi * Complex.I * (((((-q).val : ℤ) * (z.val : ℤ)) : ℤ) : ℂ) / (M : ℂ) := by push_cast; rfl
      have hR : -(2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)) =
          2 * Real.pi * Complex.I * (((-((q.val : ℤ) * (z.val : ℤ))) : ℤ) : ℂ) / (M : ℂ) := by push_cast; ring
      rw [hL, hR]
      exact cexp_zmod_congr M (by push_cast; simp)
  have hSymm : (∑ q : ZMod M, cF q * Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ))) =
      ∑ q : ZMod M, cF q * Complex.exp (-(2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ))) := by
    rw [← Fintype.sum_equiv (Equiv.neg (ZMod M))
      (fun q => cF (-q) * Complex.exp (2 * Real.pi * Complex.I * (((-q).val * z.val : ℕ) : ℂ) / (M : ℂ)))
      (fun q => cF q * Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)))
      (fun q => rfl)]
    exact Finset.sum_congr rfl fun q _ => hNeg q
  have hAvg : (∑ q : ZMod M, cF q * Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ))) =
      ∑ q : ZMod M, cF q * (Real.cos (2 * Real.pi * ((q.val * z.val : ℕ) : ℝ) / (M : ℝ)) : ℂ) := by
    refine mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ?_
    calc 2 * _ = (∑ q : ZMod M, cF q * Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ))) +
          (∑ q : ZMod M, cF q * Complex.exp (-(2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)))) := by
            rw [← hSymm]; ring
      _ = ∑ q : ZMod M, cF q * (Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)) +
          Complex.exp (-(2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)))) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Complex.ofReal_cos, Complex.cos]
          have hA : 2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ) =
              ((2 * Real.pi * ((q.val * z.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hA, show -(((2 * Real.pi * ((q.val * z.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
            -(((2 * Real.pi * ((q.val * z.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I by ring]
          ring
  have h1 : (torusHeat1D M t z : ℂ) = (1 / (M : ℂ)) * ∑ q : ZMod M, cF q *
      Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)) := by
    rw [hAvg]; unfold torusHeat1D
    simp only [cF, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.ofReal_sum]
  exact ⟨h1, h1.trans (by rw [hSymm])⟩

/-- Exact Poisson-wrapping identity: `torusHeat1D M t z = ∑'_{n : ℤ, (n : ZMod M) = z} rw1D t n`. -/
theorem torusHeat1D_eq_tsum_rw1D (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 ≤ t) (z : ZMod M) :
    torusHeat1D M t z = ∑' n : { n : ℤ // (n : ZMod M) = z }, rw1D t n.1 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hExpand : (torusHeat1D M t z : ℂ) =
      ∑' n : ℤ, if (n : ZMod M) = z then (rw1D t n : ℂ) else 0 := by
    rw [(torusHeat1D_eq_cexp M t z).2]
    have hEachQ : ∀ q : ZMod M,
        (Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ))) =
        ∑' n : ℤ, (rw1D t n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((q.val : ℂ) * ((n : ℂ) - (z.val : ℂ))) / (M : ℂ)) := fun q => by
      have hT := tsum_rw1D_mul_cexp ht (2 * Real.pi * (q.val : ℝ) / (M : ℝ))
      rw [show 2 * Real.pi * (q.val : ℝ) / (M : ℝ) / 2 = Real.pi * (q.val : ℝ) / (M : ℝ) by ring] at hT
      rw [← hT, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hEachQ]
    have hSumN : ∀ q : ZMod M, Summable (fun n : ℤ => (rw1D t n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((q.val : ℂ) * ((n : ℂ) - (z.val : ℂ))) / (M : ℂ))) := fun q =>
      Summable.of_norm ((summable_rw1D ht).congr fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rw1D_nonneg ht n),
          show 2 * Real.pi * Complex.I * ((q.val : ℂ) * ((n : ℂ) - (z.val : ℂ))) / (M : ℂ) =
            ((2 * Real.pi * ((q.val : ℝ) * ((n : ℝ) - (z.val : ℝ))) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [← Summable.tsum_finsetSum (fun q _ => hSumN q), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (M : ℂ)), mul_assoc]
    have hChar : (∑ q : ZMod M, Complex.exp (2 * Real.pi * Complex.I * ((q.val : ℂ) * ((n : ℂ) - (z.val : ℂ))) / (M : ℂ))) =
        if (n : ZMod M) = z then (M : ℂ) else 0 := by
      let k : ZMod M := (n : ZMod M) - z
      have hTermEq : ∀ q : ZMod M,
          Complex.exp (2 * Real.pi * Complex.I * ((q.val : ℂ) * ((n : ℂ) - (z.val : ℂ))) / (M : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((q.val * k.val : ℕ) : ℂ) / (M : ℂ)) := fun q => by
        have hL : 2 * Real.pi * Complex.I * ((q.val : ℂ) * ((n : ℂ) - (z.val : ℂ))) / (M : ℂ) =
            2 * Real.pi * Complex.I * ((((q.val : ℤ) * (n - (z.val : ℤ))) : ℤ) : ℂ) / (M : ℂ) := by push_cast; rfl
        have hR : 2 * Real.pi * Complex.I * ((q.val * k.val : ℕ) : ℂ) / (M : ℂ) =
            2 * Real.pi * Complex.I * ((((q.val : ℤ) * (k.val : ℤ)) : ℤ) : ℂ) / (M : ℂ) := by push_cast; rfl
        rw [hL, hR]
        exact cexp_zmod_congr M (by push_cast; simp [k])
      simp_rw [hTermEq, sum_zmod_cexp M k]
      have hIff : k = 0 ↔ (n : ZMod M) = z := sub_eq_zero
      by_cases h : (n : ZMod M) = z
      · rw [if_pos (hIff.mpr h), if_pos h]
      · rw [if_neg (mt hIff.mp h), if_neg h]
    rw [hChar]
    by_cases h : (n : ZMod M) = z
    · rw [if_pos h, if_pos h, one_div_mul_cancel hM0, mul_one]
    · rw [if_neg h, if_neg h, mul_zero, mul_zero]
  have hRe := congrArg Complex.re hExpand
  have hInd : (∑' n : ℤ, if (n : ZMod M) = z then (rw1D t n : ℂ) else 0) =
      ((∑' n : { n : ℤ // (n : ZMod M) = z }, rw1D t n.1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    have hSub : (∑' a : { n : ℤ // (n : ZMod M) = z }, (rw1D t a.1 : ℂ)) =
        ∑' n : ℤ, ({ n : ℤ | (n : ZMod M) = z } : Set ℤ).indicator (fun n => (rw1D t n : ℂ)) n :=
      tsum_subtype { n : ℤ | (n : ZMod M) = z } (fun n => (rw1D t n : ℂ))
    rw [hSub]
    exact tsum_congr fun n => by simp [Set.indicator]
  rw [hInd, Complex.ofReal_re, Complex.ofReal_re] at hRe
  exact hRe

lemma torusHeat1D_nonneg (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 ≤ t) (z : ZMod M) :
    0 ≤ torusHeat1D M t z := by
  rw [torusHeat1D_eq_tsum_rw1D M ht z]
  exact tsum_nonneg fun n => rw1D_nonneg ht n.1

lemma rw1D_le_torusHeat1D (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    rw1D t n ≤ torusHeat1D M t (n : ZMod M) := by
  rw [torusHeat1D_eq_tsum_rw1D M ht (n : ZMod M)]
  have hSum : Summable (fun m : { m : ℤ // (m : ZMod M) = (n : ZMod M) } => rw1D t m.1) :=
    (summable_rw1D ht).comp_injective Subtype.val_injective
  exact hSum.le_tsum ⟨n, rfl⟩ fun _ _ => rw1D_nonneg ht _

lemma torusHeat1D_le_zero (M : ℕ) [NeZero M] (t : ℝ) (z : ZMod M) :
    torusHeat1D M t z ≤ torusHeat1D M t 0 := by
  unfold torusHeat1D
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
  simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

lemma torusHeat1D_zero_le_one (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 ≤ t) :
    torusHeat1D M t 0 ≤ 1 := by
  unfold torusHeat1D
  have hSum : (∑ q : ZMod M, Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) *
      Real.cos (2 * Real.pi * ((q.val * (0 : ZMod M).val : ℕ) : ℝ) / (M : ℝ))) ≤ (M : ℝ) := by
    calc _ ≤ ∑ _q : ZMod M, (1 : ℝ) := Finset.sum_le_sum fun q _ => by
            simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one]
            exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ)))])
      _ = (M : ℝ) := by simp [ZMod.card]
  have hMP : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [one_div_mul_eq_div, div_le_one hMP]; exact hSum

/-- Exact 1D torus heat-kernel semigroup identity:
`p_{s + t}(z) = ∑_{w : ZMod M} p_s(w) * p_t(z - w)`. -/
theorem torusHeat1D_semigroup (M : ℕ) [NeZero M] (s t : ℝ) (z : ZMod M) :
    torusHeat1D M (s + t) z = ∑ w : ZMod M, torusHeat1D M s w * torusHeat1D M t (z - w) := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let cF (u : ℝ) (q : ZMod M) : ℂ :=
    (Real.exp (-4 * u * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) : ℂ)
  have hEqC : (torusHeat1D M (s + t) z : ℂ) =
      ∑ w : ZMod M, (torusHeat1D M s w : ℂ) * (torusHeat1D M t (z - w) : ℂ) := by
    simp_rw [(torusHeat1D_eq_cexp M _ _).1]
    have hTerm : ∀ w q₁ q₂ : ZMod M,
        Complex.exp (2 * Real.pi * Complex.I * ((q₁.val * w.val : ℕ) : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((q₂.val * (z - w).val : ℕ) : ℂ) / (M : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((q₂.val * z.val : ℕ) : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((w.val * (q₁ - q₂).val : ℕ) : ℂ) / (M : ℂ)) := fun w q₁ q₂ => by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hL : 2 * Real.pi * Complex.I * ((q₁.val * w.val : ℕ) : ℂ) / (M : ℂ) +
          2 * Real.pi * Complex.I * ((q₂.val * (z - w).val : ℕ) : ℂ) / (M : ℂ) =
          2 * Real.pi * Complex.I * ((((q₁.val : ℤ) * w.val + q₂.val * (z - w).val) : ℤ) : ℂ) / (M : ℂ) := by
        push_cast; ring
      have hR : 2 * Real.pi * Complex.I * ((q₂.val * z.val : ℕ) : ℂ) / (M : ℂ) +
          2 * Real.pi * Complex.I * ((w.val * (q₁ - q₂).val : ℕ) : ℂ) / (M : ℂ) =
          2 * Real.pi * Complex.I * ((((q₂.val : ℤ) * z.val + w.val * (q₁ - q₂).val) : ℤ) : ℂ) / (M : ℂ) := by
        push_cast; ring
      rw [hL, hR]
      exact cexp_zmod_congr M (by push_cast; simp only [ZMod.natCast_zmod_val]; ring)
    have hRHS : (∑ w : ZMod M, ((1 / (M : ℂ)) * ∑ q₁ : ZMod M, cF s q₁ *
          Complex.exp (2 * Real.pi * Complex.I * ((q₁.val * w.val : ℕ) : ℂ) / (M : ℂ))) *
        ((1 / (M : ℂ)) * ∑ q₂ : ZMod M, cF t q₂ *
          Complex.exp (2 * Real.pi * Complex.I * ((q₂.val * (z - w).val : ℕ) : ℂ) / (M : ℂ)))) =
        (1 / (M : ℂ) ^ 2) * ∑ q₁ : ZMod M, ∑ q₂ : ZMod M, cF s q₁ * cF t q₂ *
          Complex.exp (2 * Real.pi * Complex.I * ((q₂.val * z.val : ℕ) : ℂ) / (M : ℂ)) *
          ∑ w : ZMod M, Complex.exp (2 * Real.pi * Complex.I * ((w.val * (q₁ - q₂).val : ℕ) : ℂ) / (M : ℂ)) := by
      have h1 : (∑ w : ZMod M, ((1 / (M : ℂ)) * ∑ q₁ : ZMod M, cF s q₁ *
            Complex.exp (2 * Real.pi * Complex.I * ((q₁.val * w.val : ℕ) : ℂ) / (M : ℂ))) *
          ((1 / (M : ℂ)) * ∑ q₂ : ZMod M, cF t q₂ *
            Complex.exp (2 * Real.pi * Complex.I * ((q₂.val * (z - w).val : ℕ) : ℂ) / (M : ℂ)))) =
          (1 / (M : ℂ) ^ 2) * ∑ w : ZMod M, ∑ q₁ : ZMod M, ∑ q₂ : ZMod M,
            cF s q₁ * cF t q₂ * Complex.exp (2 * Real.pi * Complex.I * ((q₂.val * z.val : ℕ) : ℂ) / (M : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((w.val * (q₁ - q₂).val : ℕ) : ℂ) / (M : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_mul_mul_comm, ← sq, one_div_pow]
        congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [mul_mul_mul_comm, hTerm w q₁ q₂]; ring
      rw [h1]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.mul_sum]
    change (1 / (M : ℂ)) * ∑ q : ZMod M, cF (s + t) q *
        Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)) = _
    rw [hRHS]; simp_rw [sum_zmod_cexp M]
    have hCollapse : (∑ q₁ : ZMod M, ∑ q₂ : ZMod M, cF s q₁ * cF t q₂ *
          Complex.exp (2 * Real.pi * Complex.I * ((q₂.val * z.val : ℕ) : ℂ) / (M : ℂ)) *
          if q₁ - q₂ = 0 then (M : ℂ) else 0) =
        (M : ℂ) * ∑ q : ZMod M, cF (s + t) q *
          Complex.exp (2 * Real.pi * Complex.I * ((q.val * z.val : ℕ) : ℂ) / (M : ℂ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_eq_single q₁ (fun q₂ _ hne => by rw [if_neg (sub_ne_zero.mpr hne.symm), mul_zero])
        (fun h => absurd (Finset.mem_univ q₁) h), sub_self, if_pos rfl]
      have hMul : cF s q₁ * cF t q₁ = cF (s + t) q₁ := by
        dsimp only [cF]; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      rw [hMul]; ring
    rw [hCollapse]; field_simp [hM0]
  have hRe := congrArg Complex.re hEqC
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re] at hRe
  exact hRe

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
