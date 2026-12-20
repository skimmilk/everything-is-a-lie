/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DGaussianFreeField
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Probabilists' Hermite Polynomials, Wick Ordering, and Exact Gaussian Mehler Orthogonality

Defines probabilists' Hermite polynomials `probHermite` and their square-root-free Wick-ordered
polynomials `wickPoly n v t = v^{n/2} H_n(t / √v)`, establishes Gaussian integration by parts
(Stein's lemma) for 1D centered Gaussians and finite linear combinations of GFF Fourier modes, and
proves exact all-orders Wick orthogonality across UV cutoffs `N₁ ≤ N₂`:

1. **Hermite and Wick polynomials:** `probHermite`, `wickPoly`, scaling relation
   `wickPoly_eq_probHermite`, explicit formulas for `n = 0, 1, 2, 3, 4`, polynomial realization
   `wickPolynomial`, and the Appell derivative identity `W_{n+1}' = (n + 1) W_n`.
2. **1D Gaussian Stein / moment recurrence:** proves
   `∫ x, x^(n+1) ∂gaussianReal 0 v = n * v * ∫ x, x^(n-1) ∂gaussianReal 0 v` for every `v ≠ 0`
   via the Fundamental Theorem of Calculus on `(-∞, +∞)`.
3. **Bivariate Stein's lemma and exact Wick orthogonality:** proves
   `E[wickPoly n vX X * wickPoly k vY Y] = δ_{nk} n! c^n` for any finite GFF mode linear
   combinations `(X, Y)`, and specializes to
   `E[:φ_{N₁}^n(x): :φ_{N₂}^k(y):] = δ_{nk} n! (gffCov m N₁ x y)^n` for all `N₁ ≤ N₂`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Probabilists' Hermite Polynomials and Square-Root-Free Wick Polynomials -/

/-- Probabilists' Hermite polynomials `H_n(t)` satisfying `H_{n+2}(t) = t H_{n+1}(t) - (n+1) H_n(t)`. -/
def probHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t => t * probHermite (n + 1) t - ((n + 1 : ℕ) : ℝ) * probHermite n t

/-- Variance-parameterized Wick polynomial `W_n(v, t) = v^{n/2} H_n(t / √v)` defined purely
polynomially in `(v, t)` with no square roots. -/
def wickPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, t => t
  | n + 2, v, t => t * wickPoly (n + 1) v t - ((n + 1 : ℕ) : ℝ) * v * wickPoly n v t

theorem wickPoly_zero (v t : ℝ) : wickPoly 0 v t = 1 := rfl
theorem wickPoly_one (v t : ℝ) : wickPoly 1 v t = t := rfl
theorem wickPoly_two (v t : ℝ) : wickPoly 2 v t = t ^ 2 - v := by simp [wickPoly]; ring
theorem wickPoly_three (v t : ℝ) : wickPoly 3 v t = t ^ 3 - 3 * v * t := by simp [wickPoly]; ring
theorem wickPoly_four (v t : ℝ) : wickPoly 4 v t = t ^ 4 - 6 * v * t ^ 2 + 3 * v ^ 2 := by
  simp [wickPoly]; ring

/-- Exact scaling relation `wickPoly n v t = (√v)^n * probHermite n (t / √v)` for `v > 0`. -/
theorem wickPoly_eq_probHermite (n : ℕ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    wickPoly n v t = (Real.sqrt v) ^ n * probHermite n (t / Real.sqrt v) := by
  have hs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [wickPoly, probHermite]
    | 1 => simp [wickPoly, probHermite, mul_div_cancel₀ _ hs]
    | k + 2 =>
      rw [wickPoly, probHermite, ih (k + 1) (by omega), ih k (by omega)]
      have h1 : (Real.sqrt v) ^ (k + 2) * ((t / Real.sqrt v) * probHermite (k + 1) (t / Real.sqrt v)) =
          t * ((Real.sqrt v) ^ (k + 1) * probHermite (k + 1) (t / Real.sqrt v)) := by
        rw [pow_succ, mul_assoc]
        linear_combination (Real.sqrt v) ^ (k + 1) * probHermite (k + 1) (t / Real.sqrt v) * mul_div_cancel₀ t hs
      have h2 : (Real.sqrt v) ^ (k + 2) * (((k + 1 : ℕ) : ℝ) * probHermite k (t / Real.sqrt v)) =
          ((k + 1 : ℕ) : ℝ) * v * ((Real.sqrt v) ^ k * probHermite k (t / Real.sqrt v)) := by
        rw [pow_succ, pow_succ]
        linear_combination ((k + 1 : ℕ) : ℝ) * (Real.sqrt v) ^ k * probHermite k (t / Real.sqrt v) * hsq
      rw [mul_sub, h1, h2]

/-- Algebraic `Polynomial ℝ` representation of `t ↦ wickPoly n v t`. -/
def wickPolynomial : ℕ → ℝ → Polynomial ℝ
  | 0, _ => 1
  | 1, _ => Polynomial.X
  | n + 2, v =>
      Polynomial.X * wickPolynomial (n + 1) v -
        Polynomial.C (((n + 1 : ℕ) : ℝ) * v) * wickPolynomial n v

theorem eval_wickPolynomial (n : ℕ) (v t : ℝ) :
    (wickPolynomial n v).eval t = wickPoly n v t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [wickPolynomial, wickPoly]
    | 1 => simp [wickPolynomial, wickPoly]
    | k + 2 =>
      simp only [wickPolynomial, wickPoly, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, ih (k + 1) (by omega), ih k (by omega)]

/-- Appell derivative identity: `∂_t W_{n+1}(v, t) = (n + 1) W_n(v, t)`. -/
theorem derivative_wickPolynomial (n : ℕ) (v : ℝ) :
    (wickPolynomial (n + 1) v).derivative = Polynomial.C ((n + 1 : ℕ) : ℝ) * wickPolynomial n v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [wickPolynomial]
    | 1 =>
      simp only [wickPolynomial, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, Polynomial.derivative_C, zero_mul, Polynomial.derivative_one,
        mul_zero, add_zero, one_mul, sub_zero, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    | k + 2 =>
      conv_lhs => rw [wickPolynomial]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, zero_mul, zero_add, one_mul]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hW : wickPolynomial (k + 2) v =
          Polynomial.X * wickPolynomial (k + 1) v -
            Polynomial.C (((k + 1 : ℕ) : ℝ) * v) * wickPolynomial k v := rfl
      rw [hW]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_mul, map_ofNat]
      ring

theorem continuous_wickPoly (n : ℕ) (v : ℝ) : Continuous (wickPoly n v) := by
  have heq : wickPoly n v = fun t => (wickPolynomial n v).eval t :=
    funext fun t => (eval_wickPolynomial n v t).symm
  rw [heq]; exact (wickPolynomial n v).continuous

/-- Explicit polynomial growth bound `|wickPoly n v t| ≤ C * (1 + |t|)^n`. -/
theorem wickPoly_bound (n : ℕ) (v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |wickPoly n v t| ≤ C * (1 + |t|) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨1, by positivity, fun t => by simp [wickPoly]⟩
    | 1 => exact ⟨1, by positivity, fun t => by simp [wickPoly]⟩
    | k + 2 =>
      obtain ⟨C₁, hC₁, hb₁⟩ := ih (k + 1) (by omega)
      obtain ⟨C₀, hC₀, hb₀⟩ := ih k (by omega)
      refine ⟨C₁ + ((k + 1 : ℕ) : ℝ) * |v| * C₀, by positivity, fun t => ?_⟩
      have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      have h1 : |t * wickPoly (k + 1) v t| ≤ C₁ * (1 + |t|) ^ (k + 2) := by
        rw [abs_mul, pow_succ]
        nlinarith [hb₁ t, abs_nonneg t, abs_nonneg (wickPoly (k + 1) v t), pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|) (k + 1)]
      have h2 : |((k + 1 : ℕ) : ℝ) * v * wickPoly k v t| ≤ (((k + 1 : ℕ) : ℝ) * |v| * C₀) * (1 + |t|) ^ (k + 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have hkn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * |v| := by positivity
        nlinarith [hb₀ t, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega : k ≤ k + 2)) hC₀]
      exact (abs_sub _ _).trans (by linarith)

/-! ### 2. 1D Gaussian Moment Recurrence (Stein's Lemma for `gaussianReal 0 v`) -/

private lemma integral_gaussianReal_eq_integral_pdf {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal 0 v = ∫ x, gaussianPDFReal 0 v x * f x := by
  rw [gaussianReal_of_var_ne_zero 0 hv,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x)]

private lemma hasDerivAt_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have harg : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * (v : ℝ)))
      (-(2 * (x - 0) ^ (2 - 1) * 1) / (2 * (v : ℝ))) x :=
    ((((hasDerivAt_id x).sub_const 0).pow 2).neg).div_const (2 * (v : ℝ))
  refine ((harg.exp).const_mul ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)).congr_deriv ?_
  unfold gaussianPDFReal; field_simp [hvpos.ne']; ring

private lemma tendsto_pow_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ (k + 1) * gaussianPDFReal 0 v x) atTop (nhds 0) ∧
    Tendsto (fun x : ℝ => x ^ (k + 1) * gaussianPDFReal 0 v x) atBot (nhds 0) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set c : ℝ := (2 * (v : ℝ))⁻¹
  have hc : 0 < c := by positivity
  set C : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (((k + 2).factorial : ℝ) / c ^ (k + 2))
  have hbound : ∀ x : ℝ, 1 ≤ |x| → ‖x ^ (k + 1) * gaussianPDFReal 0 v x‖ ≤ C / x ^ 2 := fun x hx => by
    have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
    have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hxpos)
    have hpow_le : |x| ^ (k + 1) ≤ (x ^ 2) ^ (k + 1) :=
      pow_le_pow_left₀ hxpos.le (by nlinarith [sq_abs x]) (k + 1)
    have hexp_inv : Real.exp (-(c * x ^ 2)) ≤ ((k + 2).factorial : ℝ) / (c * x ^ 2) ^ (k + 2) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 2).factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) (k + 2))]
    have hpdf : gaussianPDFReal 0 v x = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(c * x ^ 2)) := by
      unfold gaussianPDFReal; congr 2; simp only [c, sub_zero]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x), hpdf]
    exact (mul_le_mul hpow_le (mul_le_mul_of_nonneg_left hexp_inv (by positivity))
      (by positivity) (by positivity)).trans_eq (by
        simp only [C, mul_pow, pow_succ]; field_simp [abs_pos.mp hxpos, hc.ne'])
  have hsq_top : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hsq_bot : Tendsto (fun x : ℝ => x ^ 2) atBot atTop :=
    (hsq_top.comp tendsto_neg_atBot_atTop).congr fun x => by simp
  refine ⟨squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; exact hbound x (by rwa [abs_of_nonneg (by linarith)]))
      (by simpa using (tendsto_const_nhds (x := C)).div_atTop hsq_top),
    squeeze_zero_norm' (by filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx; exact hbound x (by rw [abs_of_nonpos (by linarith)]; linarith))
      (by simpa using (tendsto_const_nhds (x := C)).div_atTop hsq_bot)⟩

private lemma integrable_pow_gaussianReal (v : ℝ≥0) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 v) := by
  cases m with
  | zero => simp
  | succ k =>
    simpa [pow_succ] using ((memLp_id_gaussianReal' (μ := 0) (v := v) (k + 1 : ℕ) (by simp)).integrable_norm_pow
      (by positivity)).mono' ((measurable_id.pow_const (k + 1)).aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp [Real.norm_eq_abs])

/-- **1D Gaussian Stein / moment recurrence:** for `v ≠ 0` and every `m : ℕ`,
`∫ x, x^(m+1) ∂gaussianReal 0 v = m * v * ∫ x, x^(m-1) ∂gaussianReal 0 v`. -/
theorem integral_gaussianReal_pow_succ {v : ℝ≥0} (hv : v ≠ 0) (m : ℕ) :
    ∫ x, x ^ (m + 1) ∂gaussianReal 0 v = (m : ℝ) * (v : ℝ) * ∫ x, x ^ (m - 1) ∂gaussianReal 0 v := by
  cases m with
  | zero => simp [integral_id_gaussianReal]
  | succ k =>
    have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hint : ∀ n : ℕ, Integrable (fun x : ℝ => gaussianPDFReal 0 v x * x ^ n) volume := fun n => by
      have h := integrable_pow_gaussianReal v n
      rw [gaussianReal_of_var_ne_zero 0 hv] at h
      have hnn : gaussianPDF 0 v = fun x => ((Real.toNNReal (gaussianPDFReal 0 v x) : ℝ≥0) : ℝ≥0∞) := by
        ext x; simp [gaussianPDF, ENNReal.ofReal]
      rw [hnn, integrable_withDensity_iff_integrable_smul
        ((measurable_gaussianPDFReal 0 v).real_toNNReal)] at h
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 v x)]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t => t ^ (k + 1) * gaussianPDFReal 0 v t)
        (((k + 1 : ℕ) : ℝ) * (gaussianPDFReal 0 v x * x ^ k) -
          (v : ℝ)⁻¹ * (gaussianPDFReal 0 v x * x ^ (k + 2))) x := fun x =>
      ((by simpa using hasDerivAt_pow (k + 1) x : HasDerivAt (fun t : ℝ => t ^ (k + 1)) _ x).mul
        (hasDerivAt_gaussianPDFReal hv x)).congr_deriv (by rw [pow_succ]; push_cast; ring)
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
      (((hint k).const_mul ((k + 1 : ℕ) : ℝ)).sub ((hint (k + 2)).const_mul (v : ℝ)⁻¹))
      (tendsto_pow_mul_gaussianPDFReal_zero hv k).2
      (tendsto_pow_mul_gaussianPDFReal_zero hv k).1
    rw [sub_self, integral_sub ((hint k).const_mul _) ((hint (k + 2)).const_mul _),
      integral_const_mul, integral_const_mul, sub_eq_zero] at hftc
    rw [integral_gaussianReal_eq_integral_pdf hv, integral_gaussianReal_eq_integral_pdf hv]
    have hmul := congrArg ((v : ℝ) * ·) hftc.symm
    simp only [← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul] at hmul
    simpa [Nat.succ_sub_one, mul_comm, mul_left_comm, mul_assoc] using hmul

theorem integral_gff_eval_pow_succ (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) (n : ℕ) :
    ∫ ω, (ω k) ^ (n + 1) ∂gffMeasure m hm =
      (n : ℝ) * (gffEig m k)⁻¹ * ∫ ω, (ω k) ^ (n - 1) ∂gffMeasure m hm := by
  have hmap : ∀ r : ℕ, ∫ ω, (ω k) ^ r ∂gffMeasure m hm = ∫ x, x ^ r ∂gaussianReal 0 (gffModeVar m hm k) := fun r => by
    have h := integral_map (μ := gffMeasure m hm) (φ := fun ω : GFFSample => ω k)
      (measurable_pi_apply k).aemeasurable ((by fun_prop : Continuous fun x : ℝ => x ^ r).aestronglyMeasurable)
    rw [gffMeasure_map_eval] at h; exact h.symm
  rw [hmap (n + 1), hmap (n - 1), integral_gaussianReal_pow_succ (gffModeVar_pos hm k).ne']; rfl

/-! ### 3. Bivariate Stein's Lemma and Exact All-Orders Wick Orthogonality -/

/-- Finite linear combination of GFF Fourier modes `∑_{k ∈ S} a_k ω_k`. -/
def linMode (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) (ω : GFFSample) : ℝ := ∑ k ∈ S, a k * ω k

theorem measurable_linMode (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ) : Measurable (linMode S a) :=
  Finset.measurable_sum S fun k _ => measurable_const.mul (measurable_pi_apply k)

theorem memLp_linMode (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (linMode S a) p (gffMeasure m hm) :=
  (memLp_finsetSum' S fun k _ => (memLp_gff_eval m hm k p hp).const_mul (a k)).ae_eq
    (Eventually.of_forall fun ω => by simp [linMode, Finset.sum_apply])

theorem memLp_mul_of_all {μ : Measure GFFSample} {f g : GFFSample → ℝ}
    (hf : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ) (hg : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp g p μ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun ω => f ω * g ω) p μ := by
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [← two_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  exact (hg (2 * p) h2p).mul' (hf (2 * p) h2p)

theorem memLp_pow_of_memLp_all {μ : Measure GFFSample} [IsFiniteMeasure μ] {f : GFFSample → ℝ}
    (hf : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ) (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω => (f ω) ^ n) p μ := by
  induction n generalizing p with
  | zero => simpa using (memLp_const (1 : ℝ) (μ := μ) (p := p))
  | succ k ih => simpa [pow_succ] using memLp_mul_of_all (fun q hq => ih q hq) hf p hp

theorem integrable_eval_linMode_mul_eval (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    (a b : ℤ × ℤ → ℝ) (P Q : Polynomial ℝ) :
    Integrable (fun ω => P.eval (linMode S a ω) * Q.eval (linMode S b ω)) (gffMeasure m hm) := by
  refine Polynomial.induction_on' P (fun _ _ h₁ h₂ =>
      (h₁.add h₂).congr (Eventually.of_forall fun _ => by simp [Polynomial.eval_add, add_mul]))
    (fun n r => Polynomial.induction_on' Q (fun _ _ h₁ h₂ =>
      (h₁.add h₂).congr (Eventually.of_forall fun _ => by simp [Polynomial.eval_add, mul_add])) fun k s => ?_)
  rw [show (fun ω => (Polynomial.monomial n r).eval (linMode S a ω) * (Polynomial.monomial k s).eval (linMode S b ω)) =
      fun ω => (r * s) * ((linMode S a ω) ^ n * (linMode S b ω) ^ k) from funext fun _ => by
        simp [Polynomial.eval_monomial]; ring]
  exact ((memLp_pow_of_memLp_all (memLp_linMode m hm S a) n 2 (by simp)).integrable_mul
    (memLp_pow_of_memLp_all (memLp_linMode m hm S b) k 2 (by simp))).const_mul (r * s)

private lemma integrable_linMode_mul_eval_mul_eval (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    (a b : ℤ × ℤ → ℝ) (P Q : Polynomial ℝ) :
    Integrable (fun ω => linMode S a ω * (P.eval (linMode S a ω) * Q.eval (linMode S b ω))) (gffMeasure m hm) :=
  (integrable_eval_linMode_mul_eval m hm S a b (Polynomial.X * P) Q).congr
    (Eventually.of_forall fun _ => by simp [Polynomial.eval_mul, Polynomial.eval_X, mul_assoc])

private lemma indepFun_eval_linMode_erase (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    (k : ℤ × ℤ) (a b : ℤ × ℤ → ℝ) (r s : ℕ) :
    IndepFun (fun ω : GFFSample => ω k)
      (fun ω : GFFSample => (linMode (S.erase k) a ω) ^ r * (linMode (S.erase k) b ω) ^ s)
      (gffMeasure m hm) := by
  have hind := (gff_iIndepFun m hm).indepFun_finset ({k} : Finset (ℤ × ℤ)) (S.erase k)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k S)) (fun j => measurable_pi_apply j)
  let φ₂ : (↥(S.erase k) → ℝ) → ℝ := fun f =>
    (∑ j : S.erase k, a j.1 * f j) ^ r * (∑ j : S.erase k, b j.1 * f j) ^ s
  have hφ₂ : Measurable φ₂ :=
    ((Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)).pow_const r).mul
    ((Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)).pow_const s)
  have hcomp := hind.comp (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩) hφ₂
  have h1 : ((fun f : ↥({k} : Finset (ℤ × ℤ)) → ℝ => f ⟨k, Finset.mem_singleton_self k⟩) ∘
      fun (ω : GFFSample) (j : ↥({k} : Finset (ℤ × ℤ))) => ω j.1) = fun ω => ω k := rfl
  have h2 : (φ₂ ∘ fun (ω : GFFSample) (j : ↥(S.erase k)) => ω j.1) =
      fun ω => (linMode (S.erase k) a ω) ^ r * (linMode (S.erase k) b ω) ^ s := funext fun ω => by
    dsimp [φ₂, linMode]; rw [Finset.sum_attach (S.erase k) (fun x => a x * ω x),
      Finset.sum_attach (S.erase k) (fun x => b x * ω x)]
  rwa [h1, h2] at hcomp

private lemma choose_succ_mul (n k : ℕ) : (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero => cases k with | zero => simp | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1); have h2 := ih k
      rw [Nat.choose_succ_succ (n + 1) (k + 1), add_mul, h1,
        show (n + 1).choose (k + 1) * (k + 1 + 1) = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) by ring,
        h2, Nat.choose_succ_succ n k]; ring

private lemma integral_eval_mul_linMode_pow (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    {k : ℤ × ℤ} (hk : k ∈ S) (a b : ℤ × ℤ → ℝ) (p q : ℕ) :
    ∫ ω, ω k * ((linMode S a ω) ^ p * (linMode S b ω) ^ q) ∂gffMeasure m hm =
      (gffEig m k)⁻¹ *
        ((p : ℝ) * a k * ∫ ω, (linMode S a ω) ^ (p - 1) * (linMode S b ω) ^ q ∂gffMeasure m hm +
         (q : ℝ) * b k * ∫ ω, (linMode S a ω) ^ p * (linMode S b ω) ^ (q - 1) ∂gffMeasure m hm) := by
  let X' : GFFSample → ℝ := linMode (S.erase k) a
  let Y' : GFFSample → ℝ := linMode (S.erase k) b
  have hX : ∀ ω, linMode S a ω = a k * ω k + X' ω := fun ω =>
    (Finset.add_sum_erase S (fun j => a j * ω j) hk).symm
  have hY : ∀ ω, linMode S b ω = b k * ω k + Y' ω := fun ω =>
    (Finset.add_sum_erase S (fun j => b j * ω j) hk).symm
  have hterm_int : ∀ d r s : ℕ,
      Integrable (fun ω => (ω k) ^ d * (X' ω ^ r * Y' ω ^ s)) (gffMeasure m hm) := fun d r s =>
    (memLp_pow_of_memLp_all (memLp_gff_eval m hm k) d 2 (by simp)).integrable_mul
      (memLp_mul_of_all (memLp_pow_of_memLp_all (memLp_linMode m hm (S.erase k) a) r)
        (memLp_pow_of_memLp_all (memLp_linMode m hm (S.erase k) b) s) 2 (by simp))
  have hfact : ∀ d r s : ℕ,
      ∫ ω, (ω k) ^ d * (X' ω ^ r * Y' ω ^ s) ∂gffMeasure m hm =
        (∫ ω, (ω k) ^ d ∂gffMeasure m hm) * ∫ ω, X' ω ^ r * Y' ω ^ s ∂gffMeasure m hm := fun d r s =>
    ((indepFun_eval_linMode_erase m hm S k a b r s).comp
      (measurable_id.pow_const d) measurable_id).integral_fun_mul_eq_mul_integral
      ((measurable_pi_apply k).pow_const d).aestronglyMeasurable
      (((measurable_linMode _ _).pow_const r).mul ((measurable_linMode _ _).pow_const s)).aestronglyMeasurable
  have hexpand : ∀ δ p' q' : ℕ,
      ∫ ω, (ω k) ^ δ * ((linMode S a ω) ^ p' * (linMode S b ω) ^ q') ∂gffMeasure m hm =
        ∑ i ∈ Finset.range (p' + 1), ∑ j ∈ Finset.range (q' + 1),
          ((p'.choose i : ℝ) * (q'.choose j : ℝ) * a k ^ i * b k ^ j) *
            ((∫ ω, (ω k) ^ (i + j + δ) ∂gffMeasure m hm) *
              ∫ ω, X' ω ^ (p' - i) * Y' ω ^ (q' - j) ∂gffMeasure m hm) := fun δ p' q' => by
    have hfn : (fun ω => (ω k) ^ δ * ((linMode S a ω) ^ p' * (linMode S b ω) ^ q')) =
        fun ω => ∑ i ∈ Finset.range (p' + 1), ∑ j ∈ Finset.range (q' + 1),
          ((p'.choose i : ℝ) * (q'.choose j : ℝ) * a k ^ i * b k ^ j) *
            ((ω k) ^ (i + j + δ) * (X' ω ^ (p' - i) * Y' ω ^ (q' - j))) := by
      ext ω; rw [hX, hY, add_pow, add_pow, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    rw [hfn, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hterm_int _ _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hterm_int _ _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hfact]
  have hLHS : ∫ ω, ω k * ((linMode S a ω) ^ p * (linMode S b ω) ^ q) ∂gffMeasure m hm =
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        ((p.choose i : ℝ) * (q.choose j : ℝ) * a k ^ i * b k ^ j) *
          (((i + j : ℕ) : ℝ) * (gffEig m k)⁻¹ * (∫ ω, (ω k) ^ (i + j - 1) ∂gffMeasure m hm) *
            ∫ ω, X' ω ^ (p - i) * Y' ω ^ (q - j) ∂gffMeasure m hm) := by
    simpa [pow_one, integral_gff_eval_pow_succ] using hexpand 1 p q
  have hsum1 : ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
      ((p.choose i : ℝ) * (q.choose j : ℝ) * a k ^ i * b k ^ j) * ((i : ℝ) *
        (∫ ω, (ω k) ^ (i + j - 1) ∂gffMeasure m hm) * ∫ ω, X' ω ^ (p - i) * Y' ω ^ (q - j) ∂gffMeasure m hm) =
      (p : ℝ) * a k * ∫ ω, (linMode S a ω) ^ (p - 1) * (linMode S b ω) ^ q ∂gffMeasure m hm := by
    cases p with
    | zero => simp
    | succ p' =>
      have he0 := hexpand 0 p' q; simp only [pow_zero, one_mul, add_zero] at he0
      rw [Nat.succ_sub_one, Finset.sum_range_succ', he0, Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hch : (((p' + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) = ((p' + 1 : ℕ) : ℝ) * (p'.choose i : ℝ) := by
        exact_mod_cast choose_succ_mul p' i
      rw [show i + 1 + j - 1 = i + j by omega, show p' + 1 - (i + 1) = p' - i by omega, pow_succ]
      linear_combination (q.choose j : ℝ) * a k ^ i * a k * b k ^ j *
        ((∫ ω, (ω k) ^ (i + j) ∂gffMeasure m hm) * ∫ ω, X' ω ^ (p' - i) * Y' ω ^ (q - j) ∂gffMeasure m hm) * hch
  have hsum2 : ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
      ((p.choose i : ℝ) * (q.choose j : ℝ) * a k ^ i * b k ^ j) * ((j : ℝ) *
        (∫ ω, (ω k) ^ (i + j - 1) ∂gffMeasure m hm) * ∫ ω, X' ω ^ (p - i) * Y' ω ^ (q - j) ∂gffMeasure m hm) =
      (q : ℝ) * b k * ∫ ω, (linMode S a ω) ^ p * (linMode S b ω) ^ (q - 1) ∂gffMeasure m hm := by
    cases q with
    | zero => simp
    | succ q' =>
      have he0 := hexpand 0 p q'; simp only [pow_zero, one_mul, add_zero] at he0
      rw [Nat.succ_sub_one, he0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hch : (((q' + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) = ((q' + 1 : ℕ) : ℝ) * (q'.choose j : ℝ) := by
        exact_mod_cast choose_succ_mul q' j
      rw [show i + (j + 1) - 1 = i + j by omega, show q' + 1 - (j + 1) = q' - j by omega, pow_succ]
      linear_combination (p.choose i : ℝ) * a k ^ i * b k ^ j * b k *
        ((∫ ω, (ω k) ^ (i + j) ∂gffMeasure m hm) * ∫ ω, X' ω ^ (p - i) * Y' ω ^ (q' - j) ∂gffMeasure m hm) * hch
  rw [hLHS, ← hsum1, ← hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- **Bivariate Gaussian Stein's lemma** for any polynomials `P, Q : Polynomial ℝ` evaluated on
finite GFF mode linear combinations `(linMode S a, linMode S b)`. -/
theorem integral_linMode_stein (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    (a b : ℤ × ℤ → ℝ) (P Q : Polynomial ℝ) :
    ∫ ω, linMode S a ω * (P.eval (linMode S a ω) * Q.eval (linMode S b ω)) ∂gffMeasure m hm =
      (∑ k ∈ S, (a k) ^ 2 * (gffEig m k)⁻¹) *
        (∫ ω, P.derivative.eval (linMode S a ω) * Q.eval (linMode S b ω) ∂gffMeasure m hm) +
      (∑ k ∈ S, a k * b k * (gffEig m k)⁻¹) *
        (∫ ω, P.eval (linMode S a ω) * Q.derivative.eval (linMode S b ω) ∂gffMeasure m hm) := by
  have hmono : ∀ p q : ℕ,
      ∫ ω, linMode S a ω * ((linMode S a ω) ^ p * (linMode S b ω) ^ q) ∂gffMeasure m hm =
        (∑ k ∈ S, (a k) ^ 2 * (gffEig m k)⁻¹) * ((p : ℝ) *
          ∫ ω, (linMode S a ω) ^ (p - 1) * (linMode S b ω) ^ q ∂gffMeasure m hm) +
        (∑ k ∈ S, a k * b k * (gffEig m k)⁻¹) * ((q : ℝ) *
          ∫ ω, (linMode S a ω) ^ p * (linMode S b ω) ^ (q - 1) ∂gffMeasure m hm) := by
    intro p q
    have hrew : (fun ω => linMode S a ω * ((linMode S a ω) ^ p * (linMode S b ω) ^ q)) =
        fun ω => ∑ k ∈ S, a k * (ω k * ((linMode S a ω) ^ p * (linMode S b ω) ^ q)) := by
      ext ω; unfold linMode; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hint_k : ∀ k ∈ S, Integrable
        (fun ω => a k * (ω k * ((linMode S a ω) ^ p * (linMode S b ω) ^ q))) (gffMeasure m hm) :=
      fun k _ => (((memLp_gff_eval m hm k 2 (by simp)).integrable_mul
        (memLp_mul_of_all (memLp_pow_of_memLp_all (memLp_linMode m hm S a) p)
          (memLp_pow_of_memLp_all (memLp_linMode m hm S b) q) 2 (by simp))).const_mul (a k)).congr
        (Eventually.of_forall fun _ => rfl)
    rw [hrew, integral_finsetSum _ hint_k]
    have hsum : ∑ k ∈ S, ∫ ω, a k * (ω k * ((linMode S a ω) ^ p * (linMode S b ω) ^ q)) ∂gffMeasure m hm =
        ∑ k ∈ S, ((a k) ^ 2 * (gffEig m k)⁻¹ * ((p : ℝ) *
          ∫ ω, (linMode S a ω) ^ (p - 1) * (linMode S b ω) ^ q ∂gffMeasure m hm) +
          a k * b k * (gffEig m k)⁻¹ * ((q : ℝ) *
          ∫ ω, (linMode S a ω) ^ p * (linMode S b ω) ^ (q - 1) ∂gffMeasure m hm)) :=
      Finset.sum_congr rfl fun k hk => by
        rw [integral_const_mul, integral_eval_mul_linMode_pow m hm S hk a b p q]; ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  refine Polynomial.induction_on' P ?_ (fun p r => Polynomial.induction_on' Q ?_ ?_)
  · intro p₁ p₂ h₁ h₂
    simp_rw [Polynomial.eval_add, Polynomial.derivative_add, Polynomial.eval_add, add_mul, mul_add]
    rw [integral_add (integrable_linMode_mul_eval_mul_eval m hm S a b p₁ Q)
        (integrable_linMode_mul_eval_mul_eval m hm S a b p₂ Q), h₁, h₂,
      integral_add (integrable_eval_linMode_mul_eval m hm S a b p₁.derivative Q)
        (integrable_eval_linMode_mul_eval m hm S a b p₂.derivative Q),
      integral_add (integrable_eval_linMode_mul_eval m hm S a b p₁ Q.derivative)
        (integrable_eval_linMode_mul_eval m hm S a b p₂ Q.derivative)]; ring
  · intro q₁ q₂ h₁ h₂
    simp_rw [Polynomial.eval_add, Polynomial.derivative_add, Polynomial.eval_add, mul_add]
    rw [integral_add (integrable_linMode_mul_eval_mul_eval m hm S a b _ q₁)
        (integrable_linMode_mul_eval_mul_eval m hm S a b _ q₂), h₁, h₂,
      integral_add (integrable_eval_linMode_mul_eval m hm S a b _ q₁)
        (integrable_eval_linMode_mul_eval m hm S a b _ q₂),
      integral_add (integrable_eval_linMode_mul_eval m hm S a b _ q₁.derivative)
        (integrable_eval_linMode_mul_eval m hm S a b _ q₂.derivative)]; ring
  · intro q s
    simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    rw [show (fun ω => linMode S a ω * (r * linMode S a ω ^ p * (s * linMode S b ω ^ q))) =
          fun ω => (r * s) * (linMode S a ω * (linMode S a ω ^ p * linMode S b ω ^ q)) from funext fun _ => by ring,
      show (fun ω => r * ↑p * linMode S a ω ^ (p - 1) * (s * linMode S b ω ^ q)) =
          fun ω => (r * s * ↑p) * (linMode S a ω ^ (p - 1) * linMode S b ω ^ q) from funext fun _ => by ring,
      show (fun ω => r * linMode S a ω ^ p * (s * ↑q * linMode S b ω ^ (q - 1))) =
          fun ω => (r * s * ↑q) * (linMode S a ω ^ p * linMode S b ω ^ (q - 1)) from funext fun _ => by ring,
      integral_const_mul, integral_const_mul, integral_const_mul, hmono p q]; ring

private lemma integral_wickPoly_succ_mul (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    (a b : ℤ × ℤ → ℝ) (vY : ℝ) (r l : ℕ) :
    ∫ ω, wickPoly (r + 1) (∑ j ∈ S, (a j) ^ 2 * (gffEig m j)⁻¹) (linMode S a ω) *
        wickPoly l vY (linMode S b ω) ∂gffMeasure m hm =
      match l with
      | 0 => 0
      | l' + 1 =>
        (∑ j ∈ S, a j * b j * (gffEig m j)⁻¹) * ((l' + 1 : ℕ) : ℝ) *
          ∫ ω, wickPoly r (∑ j ∈ S, (a j) ^ 2 * (gffEig m j)⁻¹) (linMode S a ω) *
            wickPoly l' vY (linMode S b ω) ∂gffMeasure m hm := by
  set vX : ℝ := ∑ j ∈ S, (a j) ^ 2 * (gffEig m j)⁻¹
  set c : ℝ := ∑ j ∈ S, a j * b j * (gffEig m j)⁻¹
  have hst := integral_linMode_stein m hm S a b (wickPolynomial r vX) (wickPolynomial l vY)
  have hrec : ∫ ω, wickPoly (r + 1) vX (linMode S a ω) * wickPoly l vY (linMode S b ω) ∂gffMeasure m hm =
      c * ∫ ω, (wickPolynomial r vX).eval (linMode S a ω) *
        (wickPolynomial l vY).derivative.eval (linMode S b ω) ∂gffMeasure m hm := by
    cases r with
    | zero =>
      have h0 : (wickPolynomial 0 vX).derivative = 0 := by simp [wickPolynomial]
      simp only [h0, Polynomial.eval_zero, zero_mul, integral_zero, mul_zero, zero_add] at hst
      simpa [wickPoly_one, wickPolynomial, Polynomial.eval_one, one_mul, eval_wickPolynomial] using hst
    | succ r' =>
      rw [show (fun ω => wickPoly (r' + 2) vX (linMode S a ω) * wickPoly l vY (linMode S b ω)) =
          fun ω => linMode S a ω * ((wickPolynomial (r' + 1) vX).eval (linMode S a ω) *
            (wickPolynomial l vY).eval (linMode S b ω)) - (((r' + 1 : ℕ) : ℝ) * vX) *
            ((wickPolynomial r' vX).eval (linMode S a ω) * (wickPolynomial l vY).eval (linMode S b ω)) from
          funext fun _ => by simp only [wickPoly, eval_wickPolynomial]; ring,
        integral_sub (integrable_linMode_mul_eval_mul_eval m hm S a b _ _)
          ((integrable_eval_linMode_mul_eval m hm S a b _ _).const_mul _),
        hst, integral_const_mul, derivative_wickPolynomial,
        show (fun ω => (Polynomial.C ((r' + 1 : ℕ) : ℝ) * wickPolynomial r' vX).eval (linMode S a ω) *
          (wickPolynomial l vY).eval (linMode S b ω)) = fun ω => ((r' + 1 : ℕ) : ℝ) *
            ((wickPolynomial r' vX).eval (linMode S a ω) * (wickPolynomial l vY).eval (linMode S b ω)) from
          funext fun _ => by simp [Polynomial.eval_mul]; ring,
        integral_const_mul]; ring
  rw [hrec]
  cases l with
  | zero => simp [wickPolynomial]
  | succ l' =>
    rw [derivative_wickPolynomial,
      show (fun ω => (wickPolynomial r vX).eval (linMode S a ω) *
        (Polynomial.C ((l' + 1 : ℕ) : ℝ) * wickPolynomial l' vY).eval (linMode S b ω)) =
        fun ω => ((l' + 1 : ℕ) : ℝ) * (wickPoly r vX (linMode S a ω) * wickPoly l' vY (linMode S b ω)) from
        funext fun _ => by simp [Polynomial.eval_mul, eval_wickPolynomial]; ring,
      integral_const_mul]; ring

/-- **Exact Gaussian Mehler / Wick orthogonality identity** for arbitrary finite GFF mode linear
combinations `(X, Y)` and all orders `n, k : ℕ`. -/
theorem integral_wickPoly_linMode_mul (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ))
    (a b : ℤ × ℤ → ℝ) (n k : ℕ) :
    ∫ ω, wickPoly n (∑ j ∈ S, (a j) ^ 2 * (gffEig m j)⁻¹) (linMode S a ω) *
        wickPoly k (∑ j ∈ S, (b j) ^ 2 * (gffEig m j)⁻¹) (linMode S b ω) ∂gffMeasure m hm =
      if n = k then (n.factorial : ℝ) * (∑ j ∈ S, a j * b j * (gffEig m j)⁻¹) ^ n else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [wickPoly]
    | succ k' =>
      rw [show (∫ ω, wickPoly 0 (∑ j ∈ S, (a j) ^ 2 * (gffEig m j)⁻¹) (linMode S a ω) *
            wickPoly (k' + 1) (∑ j ∈ S, (b j) ^ 2 * (gffEig m j)⁻¹) (linMode S b ω) ∂gffMeasure m hm) =
          ∫ ω, wickPoly (k' + 1) (∑ j ∈ S, (b j) ^ 2 * (gffEig m j)⁻¹) (linMode S b ω) *
            wickPoly 0 (∑ j ∈ S, (a j) ^ 2 * (gffEig m j)⁻¹) (linMode S a ω) ∂gffMeasure m hm from
        integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _),
        integral_wickPoly_succ_mul m hm S b a _ k' 0]; simp
  | succ n' ih =>
    rw [integral_wickPoly_succ_mul m hm S a b _ n' k]
    cases k with
    | zero => simp
    | succ k' =>
      dsimp only; rw [ih k']
      by_cases hnk : n' = k'
      · subst hnk; simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
      · simp [hnk]

/-- **Exact cross-cutoff Wick orthogonality for the 2D massive GFF:**
for all `N₁ ≤ N₂`, `n, k : ℕ`, and `x, y ∈ ℝ²`,
`E[wickPoly n (gffVar m N₁) (gffCutoff N₁ ω x) * wickPoly k (gffVar m N₂) (gffCutoff N₂ ω y)] = δ_{nk} n! (gffCov m N₁ x y)^n`. -/
theorem integral_wickPoly_gffCutoff_mul (m : ℝ) (hm : 0 < m) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (n k : ℕ) (x y : ℝ × ℝ) :
    ∫ ω, wickPoly n (gffVar m N₁) (gffCutoff N₁ ω x) *
        wickPoly k (gffVar m N₂) (gffCutoff N₂ ω y) ∂gffMeasure m hm =
      if n = k then (n.factorial : ℝ) * (gffCov m N₁ x y) ^ n else 0 := by
  let a : ℤ × ℤ → ℝ := fun j => if j ∈ box2D N₁ then fourierBasis2D j x else 0
  let b : ℤ × ℤ → ℝ := fun j => fourierBasis2D j y
  have hX : ∀ ω, linMode (box2D N₂) a ω = gffCutoff N₁ ω x := fun ω => by
    unfold linMode gffCutoff
    rw [Finset.sum_congr rfl fun j _ => (by by_cases hj : j ∈ box2D N₁ <;> simp [a, hj, mul_comm] :
        a j * ω j = if j ∈ box2D N₁ then ω j * fourierBasis2D j x else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (box2D_mono hN)]
  have hY : ∀ ω, linMode (box2D N₂) b ω = gffCutoff N₂ ω y := fun ω =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hvX : ∑ j ∈ box2D N₂, (a j) ^ 2 * (gffEig m j)⁻¹ = gffVar m N₁ := by
    rw [Finset.sum_congr rfl fun j _ => (by by_cases hj : j ∈ box2D N₁ <;> simp [a, hj]; ring :
        (a j) ^ 2 * (gffEig m j)⁻¹ = if j ∈ box2D N₁ then (gffEig m j)⁻¹ * (fourierBasis2D j x * fourierBasis2D j x) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (box2D_mono hN),
      sum_box2D_fourierBasis2D_mul, gffCov_self]
  have hvY : ∑ j ∈ box2D N₂, (b j) ^ 2 * (gffEig m j)⁻¹ = gffVar m N₂ := by
    rw [Finset.sum_congr rfl fun j _ => (by simp [b]; ring :
        (b j) ^ 2 * (gffEig m j)⁻¹ = (gffEig m j)⁻¹ * (fourierBasis2D j y * fourierBasis2D j y)),
      sum_box2D_fourierBasis2D_mul, gffCov_self]
  have hc : ∑ j ∈ box2D N₂, a j * b j * (gffEig m j)⁻¹ = gffCov m N₁ x y := by
    rw [Finset.sum_congr rfl fun j _ => (by by_cases hj : j ∈ box2D N₁ <;> simp [a, b, hj]; ring :
        a j * b j * (gffEig m j)⁻¹ = if j ∈ box2D N₁ then (gffEig m j)⁻¹ * (fourierBasis2D j x * fourierBasis2D j y) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (box2D_mono hN),
      sum_box2D_fourierBasis2D_mul]
  have hmain := integral_wickPoly_linMode_mul m hm (box2D N₂) a b n k
  simp_rw [hX, hY, hvX, hvY, hc] at hmain; exact hmain

end

end EverythingIsALie.Bridge.Phi42D
