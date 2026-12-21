/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaTransition

/-!
# Poisson-Smoothed Empirical Circle Densities and Pointwise GWW Upper Bound

Establishes the upper-bound bridge between finite-`N` eigenangle tuples `α : Fin N → ℝ`
and the Gross–Witten–Wadia continuum variational problem:

1. **Vandermonde sine-product identities (`norm_sq_uNWeylDenom_eq_prod_lt`,
   `log_norm_sq_uNWeylDenom_eq_two_mul_sum_lt`, `log_norm_sq_uNWeylDenom_eq_sum_erase`):**
   relates `‖uNWeylDenom N α‖²` directly to `logSineKernel (α_i - α_j)`.
2. **Poisson-smoothed empirical density (`empPoissonDensity r α`):**
   for `0 ≤ r < 1`, proves the exact Fourier expansion `hasSum_poissonKernel`, admissibility
   `empPoissonDensity_admissible`, exact mode damping `fourierModes_empPoissonDensity`, and
   exact logarithmic energy `logEnergy_empPoissonDensity`.
3. **Uniform pointwise upper bound (`discrete_gww_le_freeEnergy`):**
   combines `logEnergy_empPoissonDensity`, `abelLogKernel (r²) t ≥ logSineKernel t + log r`,
   and `gww_variational_free_energy_eq` to bound `exp((2 N / λ) ∑ cos α_i) · |Δ(α)|²`
   uniformly in `α : Fin N → ℝ` for every `λ > 0` and `0 < r < 1`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Lie
open scoped BigOperators Real

noncomputable section

/-! ### Section 1: Vandermonde Norm Identities -/

/-- Norm of the difference of two points on the unit circle. -/
lemma norm_cexp_sub_cexp (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ =
      |2 * Real.sin ((a - b) / 2)| := by
  have hsq : ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 =
      |2 * Real.sin ((a - b) / 2)| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h1 := Real.sin_sq_add_cos_sq a
    have h2 := Real.sin_sq_add_cos_sq b
    have hcos_sub := Real.cos_sub a b
    have hcos_dbl : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have h := Real.cos_two_mul' ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at h
      linarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
    nlinarith
  have h1 : 0 ≤ ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ := norm_nonneg _
  have h2 : 0 ≤ |2 * Real.sin ((a - b) / 2)| := abs_nonneg _
  nlinarith

/-- Squared norm of the `U(N)` Weyl denominator in terms of pairwise sine distances. -/
lemma norm_sq_uNWeylDenom_eq_prod_lt (N : ℕ) (α : Fin N → ℝ) :
    ‖uNWeylDenom N α‖ ^ 2 =
      (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), |2 * Real.sin ((α i - α j) / 2)|) ^ 2 := by
  unfold uNWeylDenom
  rw [norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod]
  exact Finset.prod_congr rfl fun j _ => norm_cexp_sub_cexp (α i) (α j)

lemma log_norm_sq_uNWeylDenom_eq_two_mul_sum_lt {N : ℕ} {α : Fin N → ℝ}
    (hne : ∀ i j : Fin N, i < j → Real.sin ((α i - α j) / 2) ≠ 0) :
    Real.log (‖uNWeylDenom N α‖ ^ 2) =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), logSineKernel (α i - α j) := by
  rw [norm_sq_uNWeylDenom_eq_prod_lt, Real.log_pow, Nat.cast_ofNat]
  congr 1
  rw [Real.log_prod fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    abs_ne_zero.mpr (mul_ne_zero two_ne_zero (hne i j (Finset.mem_filter.mp hj).2))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_prod fun j hj =>
    abs_ne_zero.mpr (mul_ne_zero two_ne_zero (hne i j (Finset.mem_filter.mp hj).2))]
  rfl

lemma log_norm_sq_uNWeylDenom_eq_sum_erase {N : ℕ} {α : Fin N → ℝ}
    (hne : ∀ i j : Fin N, i ≠ j → Real.sin ((α i - α j) / 2) ≠ 0) :
    Real.log (‖uNWeylDenom N α‖ ^ 2) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, logSineKernel (α i - α j) := by
  rw [log_norm_sq_uNWeylDenom_eq_two_mul_sum_lt fun i j hij => hne i j hij.ne]
  have hsymm : ∀ a b : ℝ, logSineKernel (b - a) = logSineKernel (a - b) := fun a b => by
    simp only [logSineKernel]
    rw [show (b - a) / 2 = -((a - b) / 2) by ring, Real.sin_neg, mul_neg, abs_neg]
  have hsplit : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, logSineKernel (α i - α j)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), logSineKernel (α i - α j)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), logSineKernel (α i - α j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2)]
    congr 1; ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
    exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => by rcases h with h | h; exact h.ne'; exact h.ne⟩
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), logSineKernel (α i - α j)) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), logSineKernel (α i - α j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hsymm]
  rw [hsplit, hswap]; ring

/-! ### Section 2: Poisson Kernel and Smoothed Empirical Density -/

/-- Normalized Poisson kernel on `[-π, π]` for `0 ≤ r < 1`. -/
def poissonKernel (r t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2))

/-- Poisson-smoothed empirical probability density of `N` angles `α : Fin N → ℝ`. -/
def empPoissonDensity (r : ℝ) {N : ℕ} (α : Fin N → ℝ) (θ : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, poissonKernel r (θ - α i)

lemma continuous_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (poissonKernel r) := by
  unfold poissonKernel
  refine continuous_const.mul (continuous_const.div ?_ fun t =>
    (one_sub_two_mul_cos_add_sq_pos hr0 hr1 t).ne')
  exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const

lemma poissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 ≤ poissonKernel r t := by
  unfold poissonKernel
  have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h2 : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := one_sub_two_mul_cos_add_sq_pos hr0 hr1 t
  have hpi : 0 < 2 * Real.pi := by positivity
  positivity

/-- Exact Fourier cosine expansion of the Poisson kernel for `0 ≤ r < 1`. -/
lemma hasSum_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasSum (fun k : ℕ => if k = 0 then 1 / (2 * Real.pi)
        else (1 / Real.pi) * r ^ k * Real.cos ((k : ℝ) * t))
      (poissonKernel r t) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hgeom : HasSum (fun k : ℕ => z ^ k) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
  have h2 : HasSum (fun k : ℕ => if k = 0 then (1 : ℂ) else 2 * z ^ k) (2 * (1 - z)⁻¹ - 1) := by
    have hmul := (hgeom.mul_left (2 : ℂ)).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
    refine hmul.congr_fun fun k => ?_
    by_cases hk : k = 0
    · subst hk; simp; ring
    · simp [hk]
  have hre := (h2.map Complex.reCLM Complex.reCLM.continuous).mul_left (1 / (2 * Real.pi))
  have hden_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h, norm_one] at hz; exact lt_irrefl 1 hz
  have hnorm_sq : ‖1 - z‖ ^ 2 = 1 - 2 * r * Real.cos t + r ^ 2 := by
    have hre_z : z.re = r * Real.cos t := by simp [z, Complex.exp_ofReal_mul_I_re]
    have him_z : z.im = r * Real.sin t := by simp [z, Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre_z, him_z]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hval : (1 / (2 * Real.pi)) * Complex.reCLM (2 * (1 - z)⁻¹ - 1) = poissonKernel r t := by
    change (1 / (2 * Real.pi)) * (2 * (1 - z)⁻¹ - 1).re = poissonKernel r t
    have hdiv : 2 * (1 - z)⁻¹ - 1 = (1 + z) * (starRingEnd ℂ (1 - z)) / ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : (1 - z) * (starRingEnd ℂ (1 - z)) = ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hnsq_ne : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_ne))
      rw [eq_div_iff hnsq_ne, ← hconj]
      field_simp [hden_ne]; ring
    rw [hdiv, Complex.div_ofReal_re, hnorm_sq]
    have hnum : ((1 + z) * (starRingEnd ℂ (1 - z))).re = 1 - r ^ 2 := by
      have hre_z : z.re = r * Real.cos t := by simp [z, Complex.exp_ofReal_mul_I_re]
      have him_z : z.im = r * Real.sin t := by simp [z, Complex.exp_ofReal_mul_I_im]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, hre_z, him_z]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hnum]; rfl
  rw [hval] at hre
  refine hre.congr_fun fun k => Eq.symm ?_
  change (1 / (2 * Real.pi)) * (if k = 0 then (1 : ℂ) else 2 * z ^ k).re = _
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hzpow : (z ^ k).re = r ^ k * Real.cos ((k : ℝ) * t) := by
      have h1 : z ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        simp only [z, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [show (2 * z ^ k).re = 2 * (z ^ k).re by simp, hzpow]; ring

private lemma integral_sin_int_mul' {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in -Real.pi..Real.pi, Real.sin ((m : ℝ) * θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => -(Real.cos ((m : ℝ) * t) / (m : ℝ))) (Real.sin ((m : ℝ) * θ)) θ := fun θ _ => by
    have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) θ := by simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    exact ((((Real.hasDerivAt_cos _).comp θ h1).div_const (m : ℝ)).neg).congr_deriv
      (by rw [neg_mul, neg_div, neg_neg, mul_div_cancel_right₀ _ hmR])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun θ : ℝ => Real.sin ((m : ℝ) * θ)).intervalIntegrable _ _),
    mul_neg, Real.cos_neg, sub_self]

private lemma integral_cos_mul_cos_sub (n k : ℕ) (a : ℝ) :
    (∫ θ in -Real.pi..Real.pi, Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * (θ - a))) =
      if k = n then (if n = 0 then 2 * Real.pi else Real.pi * Real.cos ((n : ℝ) * a)) else 0 := by
  have hrew : ∀ θ : ℝ, Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * (θ - a)) =
      (1 / 2 : ℝ) * (Real.cos (((n : ℤ) + (k : ℤ) : ℤ) * θ + (-(k : ℝ) * a)) +
        Real.cos (((n : ℤ) - (k : ℤ) : ℤ) * θ + ((k : ℝ) * a))) := fun θ => by
    have h1 : (((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ + (-(k : ℝ) * a) = (n : ℝ) * θ + (k : ℝ) * (θ - a) := by
      push_cast; ring
    have h2 : (((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ + ((k : ℝ) * a) = (n : ℝ) * θ - (k : ℝ) * (θ - a) := by
      push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) + (k : ℤ) : ℤ) * θ + (-(k : ℝ) * a))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) - (k : ℤ) : ℤ) * θ + ((k : ℝ) * a))).intervalIntegrable _ _)]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_add,
      intervalIntegral.integral_const, smul_eq_mul]
    by_cases hk0 : k = 0
    · subst hk0; simp; ring
    · rw [integral_cos_int_mul_add (m := (k : ℤ) + (k : ℤ)) (by omega), if_neg hk0]; ring
  · rw [if_neg hkn, integral_cos_int_mul_add (m := (n : ℤ) + (k : ℤ)) (by omega),
      integral_cos_int_mul_add (m := (n : ℤ) - (k : ℤ)) (by omega)]; ring

private lemma integral_sin_mul_cos_sub (n k : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    (∫ θ in -Real.pi..Real.pi, Real.sin ((n : ℝ) * θ) * Real.cos ((k : ℝ) * (θ - a))) =
      if k = n then Real.pi * Real.sin ((n : ℝ) * a) else 0 := by
  have hrew : ∀ θ : ℝ, Real.sin ((n : ℝ) * θ) * Real.cos ((k : ℝ) * (θ - a)) =
      (1 / 2 : ℝ) * (Real.sin (((n : ℤ) + (k : ℤ) : ℤ) * θ) * Real.cos ((k : ℝ) * a) -
        Real.cos (((n : ℤ) + (k : ℤ) : ℤ) * θ + 0) * Real.sin ((k : ℝ) * a) +
        Real.sin (((n : ℤ) - (k : ℤ) : ℤ) * θ) * Real.cos ((k : ℝ) * a) +
        Real.cos (((n : ℤ) - (k : ℤ) : ℤ) * θ + 0) * Real.sin ((k : ℝ) * a)) := fun θ => by
    have h1 : (((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ = (n : ℝ) * θ + (k : ℝ) * θ := by push_cast; ring
    have h2 : (((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ = (n : ℝ) * θ - (k : ℝ) * θ := by push_cast; ring
    rw [add_zero, add_zero, h1, h2, mul_sub, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hrew]
  have hi1 : IntervalIntegrable (fun θ : ℝ => Real.sin (((n : ℤ) + (k : ℤ) : ℤ) * θ) * Real.cos ((k : ℝ) * a)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => Real.cos (((n : ℤ) + (k : ℤ) : ℤ) * θ + 0) * Real.sin ((k : ℝ) * a)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => Real.sin (((n : ℤ) - (k : ℤ) : ℤ) * θ) * Real.cos ((k : ℝ) * a)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => _).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun θ : ℝ => Real.cos (((n : ℤ) - (k : ℤ) : ℤ) * θ + 0) * Real.sin ((k : ℝ) * a)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => _).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hi1.sub hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_sin_int_mul' (m := (n : ℤ) + (k : ℤ)) (by omega),
    integral_cos_int_mul_add (m := (n : ℤ) + (k : ℤ)) (by omega)]
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.sin_zero,
      add_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [if_neg hkn, integral_sin_int_mul' (m := (n : ℤ) - (k : ℤ)) (by omega),
      integral_cos_int_mul_add (m := (n : ℤ) - (k : ℤ)) (by omega)]; ring

private lemma integral_trig_mul_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (a : ℝ) (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_le : ∀ θ, |g θ| ≤ 1) :
    (∫ θ in -Real.pi..Real.pi, g θ * poissonKernel r (θ - a)) =
      ∑' k : ℕ, ∫ θ in -Real.pi..Real.pi,
        g θ * (if k = 0 then 1 / (2 * Real.pi) else (1 / Real.pi) * r ^ k * Real.cos ((k : ℝ) * (θ - a))) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℕ → ℝ → ℝ := fun k θ =>
    g θ * (if k = 0 then 1 / (2 * Real.pi) else (1 / Real.pi) * r ^ k * Real.cos ((k : ℝ) * (θ - a)))
  have hpt : ∀ θ, g θ * poissonKernel r (θ - a) = ∑' k : ℕ, F k θ := fun θ => by
    rw [← (hasSum_poissonKernel hr0 hr1 (θ - a)).tsum_eq, ← tsum_mul_left]
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioc (-Real.pi) Real.pi)) := fun k => by
    have hcont : Continuous (F k) := by
      dsimp only [F]; split_ifs
      · exact hg_cont.mul continuous_const
      · exact hg_cont.mul (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.sub continuous_const))))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_norm : Summable (fun k : ℕ => ∫ θ in Ioc (-Real.pi) Real.pi, ‖F k θ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_right 2)
    calc ∫ θ in Ioc (-Real.pi) Real.pi, ‖F k θ‖
        ≤ ∫ _ in Ioc (-Real.pi) Real.pi, (1 / Real.pi) * r ^ k := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_of_all _ fun θ => ?_)
          dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
          by_cases hk : k = 0
          · subst hk; simp only [↓reduceIte, pow_zero, mul_one]
            have h1 : |1 / (2 * Real.pi)| ≤ 1 / Real.pi := by
              rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
              exact one_div_le_one_div_of_le Real.pi_pos (by linarith [Real.pi_pos])
            exact (mul_le_mul (hg_le θ) h1 (abs_nonneg _) zero_le_one).trans (by linarith)
          · simp only [hk, ↓reduceIte]
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
              abs_of_nonneg (pow_nonneg hr0 k)]
            have h1 : 1 / Real.pi * r ^ k * |Real.cos ((k : ℝ) * (θ - a))| ≤ 1 / Real.pi * r ^ k :=
              mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            exact (mul_le_mul (hg_le θ) h1 (by positivity) zero_le_one).trans (by linarith)
      _ = r ^ k * 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]
          field_simp [Real.pi_ne_zero]; ring
  simp_rw [hpt, intervalIntegral.integral_of_le hpi]
  exact (hasSum_integral_of_summable_integral_norm hF_int hF_norm).tsum_eq.symm

lemma integral_poissonKernel_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℝ) :
    ∫ θ in -Real.pi..Real.pi, poissonKernel r (θ - a) = 1 := by
  have h := integral_trig_mul_poissonKernel hr0 hr1 a (fun _ => 1) continuous_const fun _ => by simp
  simp only [one_mul] at h
  rw [h, tsum_eq_single 0]
  · simp only [↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [Real.pi_ne_zero]; ring
  · intro k hk
    simp only [hk, ↓reduceIte, intervalIntegral.integral_const_mul]
    have hc := integral_cos_mul_cos_sub 0 k a
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, hk, ↓reduceIte] at hc
    rw [hc, mul_zero]

lemma fourierCosMode_poissonKernel_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fourierCosMode (fun θ => poissonKernel r (θ - a)) n = r ^ n * Real.cos ((n : ℝ) * a) := by
  unfold fourierCosMode
  rw [integral_trig_mul_poissonKernel hr0 hr1 a (fun θ => Real.cos ((n : ℝ) * θ))
    (by fun_prop) fun _ => Real.abs_cos_le_one _, tsum_eq_single n]
  · have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hrew : (fun θ : ℝ => Real.cos ((n : ℝ) * θ) * (1 / Real.pi * r ^ n * Real.cos ((n : ℝ) * (θ - a)))) =
        fun θ => (1 / Real.pi * r ^ n) * (Real.cos ((n : ℝ) * θ) * Real.cos ((n : ℝ) * (θ - a))) := funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_mul_cos_sub, if_pos rfl, if_neg hn0]
    field_simp [Real.pi_ne_zero]
  · intro k hkn
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, intervalIntegral.integral_mul_const]
      have h0 := integral_cos_mul_cos_sub n 0 a
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, show (0 : ℕ) ≠ n by omega, ↓reduceIte] at h0
      rw [h0, zero_mul]
    · simp only [hk0, ↓reduceIte]
      have hrew : (fun θ : ℝ => Real.cos ((n : ℝ) * θ) * (1 / Real.pi * r ^ k * Real.cos ((k : ℝ) * (θ - a)))) =
          fun θ => (1 / Real.pi * r ^ k) * (Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * (θ - a))) := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_cos_mul_cos_sub, if_neg hkn, mul_zero]

lemma fourierSinMode_poissonKernel_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fourierSinMode (fun θ => poissonKernel r (θ - a)) n = r ^ n * Real.sin ((n : ℝ) * a) := by
  unfold fourierSinMode
  rw [integral_trig_mul_poissonKernel hr0 hr1 a (fun θ => Real.sin ((n : ℝ) * θ))
    (by fun_prop) fun _ => Real.abs_sin_le_one _, tsum_eq_single n]
  · have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hrew : (fun θ : ℝ => Real.sin ((n : ℝ) * θ) * (1 / Real.pi * r ^ n * Real.cos ((n : ℝ) * (θ - a)))) =
        fun θ => (1 / Real.pi * r ^ n) * (Real.sin ((n : ℝ) * θ) * Real.cos ((n : ℝ) * (θ - a))) := funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_sin_mul_cos_sub n n hn a, if_pos rfl]
    field_simp [Real.pi_ne_zero]
  · intro k hkn
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, intervalIntegral.integral_mul_const]
      have h0 := integral_sin_mul_cos_sub n 0 hn a
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, show (0 : ℕ) ≠ n by omega, ↓reduceIte] at h0
      rw [h0, zero_mul]
    · simp only [hk0, ↓reduceIte]
      have hrew : (fun θ : ℝ => Real.sin ((n : ℝ) * θ) * (1 / Real.pi * r ^ k * Real.cos ((k : ℝ) * (θ - a)))) =
          fun θ => (1 / Real.pi * r ^ k) * (Real.sin ((n : ℝ) * θ) * Real.cos ((k : ℝ) * (θ - a))) := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_sin_mul_cos_sub n k hn a, if_neg hkn, mul_zero]

lemma empPoissonDensity_admissible {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (α : Fin N → ℝ) : GWWAdmissibleDensity (empPoissonDensity r α) := by
  have hcont : Continuous (empPoissonDensity r α) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_poissonKernel hr0 hr1).comp (continuous_id.sub continuous_const))
  refine ⟨BoundedOnCircle.of_continuousOn hcont.continuousOn, fun θ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => poissonKernel_nonneg hr0 hr1 _), ?_⟩
  unfold empPoissonDensity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun i θ => poissonKernel r (θ - α i)) fun i _ =>
      ((continuous_poissonKernel hr0 hr1).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _]
  simp_rw [integral_poissonKernel_sub hr0 hr1]
  simp [Finset.sum_const, show (N : ℝ) ≠ 0 by positivity]

lemma fourierModes_empPoissonDensity {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (α : Fin N → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fourierCosMode (empPoissonDensity r α) n = r ^ n * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos ((n : ℝ) * α i)) ∧
    fourierSinMode (empPoissonDensity r α) n = r ^ n * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.sin ((n : ℝ) * α i)) := by
  constructor
  · unfold fourierCosMode empPoissonDensity
    have hrew : (fun θ : ℝ => Real.cos ((n : ℝ) * θ) * ((1 / (N : ℝ)) * ∑ i : Fin N, poissonKernel r (θ - α i))) =
        fun θ => (1 / (N : ℝ)) * ∑ i : Fin N, Real.cos ((n : ℝ) * θ) * poissonKernel r (θ - α i) :=
      funext fun θ => by rw [mul_left_comm, Finset.mul_sum]
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (f := fun i θ => Real.cos ((n : ℝ) * θ) * poissonKernel r (θ - α i)) fun i _ =>
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          ((continuous_poissonKernel hr0 hr1).comp (continuous_id.sub continuous_const))).intervalIntegrable _ _]
    simp_rw [show ∀ i : Fin N, (∫ θ in -Real.pi..Real.pi, Real.cos ((n : ℝ) * θ) * poissonKernel r (θ - α i)) =
        r ^ n * Real.cos ((n : ℝ) * α i) from fun i => fourierCosMode_poissonKernel_sub hr0 hr1 (α i) hn,
      ← Finset.mul_sum]; ring
  · unfold fourierSinMode empPoissonDensity
    have hrew : (fun θ : ℝ => Real.sin ((n : ℝ) * θ) * ((1 / (N : ℝ)) * ∑ i : Fin N, poissonKernel r (θ - α i))) =
        fun θ => (1 / (N : ℝ)) * ∑ i : Fin N, Real.sin ((n : ℝ) * θ) * poissonKernel r (θ - α i) :=
      funext fun θ => by rw [mul_left_comm, Finset.mul_sum]
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (f := fun i θ => Real.sin ((n : ℝ) * θ) * poissonKernel r (θ - α i)) fun i _ =>
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          ((continuous_poissonKernel hr0 hr1).comp (continuous_id.sub continuous_const))).intervalIntegrable _ _]
    simp_rw [show ∀ i : Fin N, (∫ θ in -Real.pi..Real.pi, Real.sin ((n : ℝ) * θ) * poissonKernel r (θ - α i)) =
        r ^ n * Real.sin ((n : ℝ) * α i) from fun i => fourierSinMode_poissonKernel_sub hr0 hr1 (α i) hn,
      ← Finset.mul_sum]; ring

/-- Exact logarithmic energy of the Poisson-smoothed empirical density. -/
lemma logEnergy_empPoissonDensity {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (α : Fin N → ℝ) :
    logEnergy (empPoissonDensity r α) =
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, abelLogKernel (r ^ 2) (α i - α j) := by
  have hadm := empPoissonDensity_admissible hN hr0 hr1 α
  rw [logEnergy_eq_neg_tsum hadm.boundedOnCircle]
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hterm : ∀ k : ℕ,
      -((fourierCosMode (empPoissonDensity r α) (k + 1) ^ 2 +
          fourierSinMode (empPoissonDensity r α) (k + 1) ^ 2) / (k + 1 : ℝ)) =
        (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          -((r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (α i - α j)) := by
    intro k
    have hm := fourierModes_empPoissonDensity hr0 hr1 α (n := k + 1) (by omega)
    rw [hm.1, hm.2]
    have htrig : (∑ i : Fin N, Real.cos (((k + 1 : ℕ) : ℝ) * α i)) ^ 2 +
        (∑ i : Fin N, Real.sin (((k + 1 : ℕ) : ℝ) * α i)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, Real.cos (((k + 1 : ℕ) : ℝ) * (α i - α j)) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, Real.cos_sub]
    have hpow : (r ^ (k + 1)) ^ 2 = (r ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hpull : (∑ i : Fin N, ∑ j : Fin N,
        -((r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (α i - α j))) =
        -((r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) *
          ∑ i : Fin N, ∑ j : Fin N, Real.cos (((k + 1 : ℕ) : ℝ) * (α i - α j)) := by
      simp_rw [← Finset.mul_sum]
    rw [hpull, ← htrig]
    have hrew : (r ^ (k + 1) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (((k + 1 : ℕ) : ℝ) * α i))) ^ 2 +
        (r ^ (k + 1) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.sin (((k + 1 : ℕ) : ℝ) * α i))) ^ 2 =
        (r ^ (k + 1)) ^ 2 * (1 / (N : ℝ) ^ 2) *
          ((∑ i : Fin N, Real.cos (((k + 1 : ℕ) : ℝ) * α i)) ^ 2 +
           (∑ i : Fin N, Real.sin (((k + 1 : ℕ) : ℝ) * α i)) ^ 2) := by ring
    rw [hrew, hpow]; ring
  rw [← tsum_neg]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hs_pair : ∀ i j : Fin N, Summable (fun k : ℕ =>
      -((r ^ 2) ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (α i - α j))) :=
    fun i j => (hasSum_abelLogKernel hr2_0 hr2_1 (α i - α j)).summable
  rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hs_pair i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun j _ => hs_pair i j]
  exact Finset.sum_congr rfl fun j _ => (hasSum_abelLogKernel hr2_0 hr2_1 (α i - α j)).tsum_eq

/-! ### Section 3: Uniform Pointwise Upper Bound -/

/-- **Uniform Pointwise Upper Bound for the `U(N)` Single-Plaquette Integrand:**
    for every `N ≥ 1`, `λ > 0`, `0 < r < 1`, and ANY eigenangle tuple `α : Fin N → ℝ`,
    `exp((2 N / λ) ∑ cos α_i) · |Δ(α)|² ≤ exp(N² (F_GWW(λ) + (2/λ)(1 - r) - log r - log(1 - r²)/N))`. -/
theorem discrete_gww_le_freeEnergy {N : ℕ} (hN : 1 ≤ N) {lam r : ℝ}
    (hlam : 0 < lam) (hr0 : 0 < r) (hr1 : r < 1) (α : Fin N → ℝ) :
    Real.exp ((2 * (N : ℝ) / lam) * ∑ i : Fin N, Real.cos (α i)) * ‖uNWeylDenom N α‖ ^ 2 ≤
      Real.exp ((N : ℝ) ^ 2 *
        (gwwFreeEnergy lam + (2 / lam) * (1 - r) - Real.log r - Real.log (1 - r ^ 2) / (N : ℝ))) := by
  by_cases hden : ‖uNWeylDenom N α‖ ^ 2 = 0
  · rw [hden, mul_zero]; exact (Real.exp_pos _).le
  have hden_pos : 0 < ‖uNWeylDenom N α‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hden)
  have hne : ∀ i j : Fin N, i ≠ j → Real.sin ((α i - α j) / 2) ≠ 0 := by
    intro i j hij hsin
    apply hden
    rw [norm_sq_uNWeylDenom_eq_prod_lt]
    have hzero : ∏ a : Fin N, ∏ b ∈ Finset.univ.filter (a < ·), |2 * Real.sin ((α a - α b) / 2)| = 0 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (by simp [hsin])
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) ?_
        rw [show (α j - α i) / 2 = -((α i - α j) / 2) by ring, Real.sin_neg, hsin]; simp
    rw [hzero, zero_pow two_ne_zero]
  rw [← Real.exp_log hden_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let ρ := empPoissonDensity r α
  have hadm := empPoissonDensity_admissible hN hr0.le hr1 α
  obtain ⟨_, _, _, _, hmax⟩ := gww_variational_free_energy_eq hlam
  have hopt : gwwEnergy lam ρ ≤ gwwFreeEnergy lam := (hmax ρ hadm).1
  have hcos_mode : fourierCosMode ρ 1 = r * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i)) := by
    simpa using (fourierModes_empPoissonDensity hr0.le hr1 α (n := 1) le_rfl).1
  have hcos_gap : (2 / lam) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i)) ≤
      (2 / lam) * fourierCosMode ρ 1 + (2 / lam) * (1 - r) := by
    rw [hcos_mode]
    have havg : (1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i) ≤ 1 := by
      calc (1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i)
          ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Real.cos_le_one _) (by positivity)
        _ = 1 := by simp [Finset.sum_const, hNpos.ne']
    have h1 : 0 ≤ (2 / lam) * (1 - r) := by positivity
    nlinarith
  have habel_ge : ∀ t : ℝ, Real.sin (t / 2) ≠ 0 → logSineKernel t ≤ abelLogKernel (r ^ 2) t - Real.log r := by
    intro t ht
    have hsin_pos : 0 < |2 * Real.sin (t / 2)| := abs_pos.mpr (mul_ne_zero two_ne_zero ht)
    have hinner : r ^ 2 * |2 * Real.sin (t / 2)| ^ 2 ≤ 1 - 2 * r ^ 2 * Real.cos t + (r ^ 2) ^ 2 := by
      rw [one_sub_two_mul_cos_add_sq, sq_abs]
      nlinarith [sq_nonneg (1 - r ^ 2)]
    have hlog := Real.log_le_log (mul_pos (sq_pos_of_pos hr0) (sq_pos_of_pos hsin_pos)) hinner
    rw [Real.log_mul (sq_pos_of_pos hr0).ne' (sq_pos_of_pos hsin_pos).ne', Real.log_pow, Real.log_pow] at hlog
    rw [abelLogKernel, logSineKernel]; push_cast at hlog; linarith
  have hdiag : abelLogKernel (r ^ 2) 0 = Real.log (1 - r ^ 2) := by
    rw [abelLogKernel, Real.cos_zero, show 1 - 2 * r ^ 2 * 1 + (r ^ 2) ^ 2 = (1 - r ^ 2) ^ 2 by ring,
      Real.log_pow]; push_cast; ring
  have hlog_split : (∑ i : Fin N, ∑ j : Fin N, abelLogKernel (r ^ 2) (α i - α j)) =
      (N : ℝ) * Real.log (1 - r ^ 2) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, abelLogKernel (r ^ 2) (α i - α j) := by
    have h1 : ∀ i : Fin N, (∑ j : Fin N, abelLogKernel (r ^ 2) (α i - α j)) =
        Real.log (1 - r ^ 2) + ∑ j ∈ Finset.univ.erase i, abelLogKernel (r ^ 2) (α i - α j) := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, hdiag]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog_ub : (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2) ≤
      logEnergy ρ - Real.log r - Real.log (1 - r ^ 2) / (N : ℝ) := by
    rw [log_norm_sq_uNWeylDenom_eq_sum_erase hne, logEnergy_empPoissonDensity hN hr0.le hr1 α, hlog_split]
    have hsum_le : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, logSineKernel (α i - α j)) ≤
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, abelLogKernel (r ^ 2) (α i - α j)) +
          ((N * (N - 1) : ℕ) : ℝ) * (-Real.log r) := by
      have hcard : (∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (-Real.log r)) =
          ((N * (N - 1) : ℕ) : ℝ) * (-Real.log r) := by
        simp [Finset.sum_const, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [← hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      linarith [habel_ge (α i - α j) (hne i j (Finset.ne_of_mem_erase hj).symm)]
    have hlogr_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1.le)
    have hNN : ((N * (N - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr this
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)
    have hterm_r : (1 / (N : ℝ) ^ 2) * (((N * (N - 1) : ℕ) : ℝ) * (-Real.log r)) ≤ -Real.log r := by
      calc (1 / (N : ℝ) ^ 2) * (((N * (N - 1) : ℕ) : ℝ) * (-Real.log r))
          ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * (-Real.log r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNN hlogr_nn) (by positivity)
        _ = -Real.log r := by field_simp [hNpos.ne']
    have hdiag_div : (1 / (N : ℝ) ^ 2) * ((N : ℝ) * Real.log (1 - r ^ 2)) = Real.log (1 - r ^ 2) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [mul_add] at hmul ⊢
    linarith
  have hcomb : (2 / lam) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i)) +
      (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2) ≤
      gwwFreeEnergy lam + (2 / lam) * (1 - r) - Real.log r - Real.log (1 - r ^ 2) / (N : ℝ) := by
    unfold gwwEnergy at hopt; linarith
  have hN2 := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (N : ℝ))
  have hlhs : (N : ℝ) ^ 2 * ((2 / lam) * ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (α i)) +
      (1 / (N : ℝ) ^ 2) * Real.log (‖uNWeylDenom N α‖ ^ 2)) =
      (2 * (N : ℝ) / lam) * ∑ i : Fin N, Real.cos (α i) + Real.log (‖uNWeylDenom N α‖ ^ 2) := by
    field_simp [hNpos.ne']
  linarith

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
