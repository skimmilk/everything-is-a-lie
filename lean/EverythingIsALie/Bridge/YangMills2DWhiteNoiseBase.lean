/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# 2D Gaussian White-Noise Probability Space, Sharp Sobolev Regularity, and `ℓ²` Isometry

Constructs the infinite-dimensional probability space of real 2D Gaussian white noise indexed by
Fourier modes `ℤ × ℤ`, establishes its exact negative-order Sobolev regularity threshold
`H^{-s}(T²)` at `s = 1`, and extends the distributional white-noise pairing isometrically to
`ℓ²(ℤ × ℤ, ℝ)` with exact covariance and characteristic functional:

1. **White-noise probability space:** `WhiteNoiseSample := (ℤ × ℤ) → ℝ` equipped with the
   countable product probability measure `whiteNoiseMeasure := Measure.infinitePi (fun _ => gaussianReal 0 1)`,
   independent standard Gaussian coordinate laws (`mean = 0`, `variance = 1`, exact characteristic
   function `exp (-t² / 2)`), and orthogonality of distinct modes.
2. **Sharp Sobolev regularity `H^{-s}(T²)` iff `s > 1`:** using `modeWeight k = 1 + k₁² + k₂²` and
   `sobolevNegNormSq s ω = ∑' k, ENNReal.ofReal ((modeWeight k) ^ (-s) * (ω k) ^ 2)`, proves
   summability of `(modeWeight k) ^ (-s)` for all `s > 1`, Tonelli expectation
   `∫⁻ ω, sobolevNegNormSq s ω ∂whiteNoiseMeasure = ENNReal.ofReal (∑' k, (modeWeight k) ^ (-s)) < ⊤`,
   almost-sure membership `whiteNoise_in_sobolev_ae` for every `s > 1`, and sharpness at `s = 1`
   (`not_summable_modeWeight_inv` and `lintegral_sobolevNegNormSq_one_eq_top`).
3. **White-noise pairing, `L²` isometry, and characteristic functional:** proves the exact Gaussian
   characteristic function and `L²` inner product on finitely supported mode vectors `wnPairingFin`,
   constructs the isometric extension `wnPairing : lp (fun _ : ℤ × ℤ => ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseMeasure`
   via `OrthogonalFamily.linearIsometry`, and establishes the exact covariance and characteristic
   functional `∫ ω, exp (i q ⟨F, f⟩) = exp (-q² ‖f‖² / 2)` for all `f ∈ ℓ²(ℤ × ℤ, ℝ)`.
-/

namespace EverythingIsALie.Bridge.YangMills2DWhiteNoise

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Exact 2D Gaussian White-Noise Probability Space on Fourier Modes -/

/-- Sample space of real 2D Gaussian white noise in Fourier-mode coordinates `ℤ × ℤ → ℝ`. -/
abbrev WhiteNoiseSample := (ℤ × ℤ) → ℝ

/-- The `ℓ²(ℤ × ℤ, ℝ)` space of real Fourier coefficient sequences for 2D test functions. -/
abbrev WhiteNoiseCoeff := lp (fun _ : ℤ × ℤ => ℝ) 2

/-- Countable product probability measure of i.i.d. standard normal Fourier modes `N(0, 1)`. -/
def whiteNoiseMeasure : Measure WhiteNoiseSample :=
  Measure.infinitePi (fun _ : ℤ × ℤ => gaussianReal 0 1)

instance instIsProbabilityMeasure_whiteNoiseMeasure : IsProbabilityMeasure whiteNoiseMeasure := by
  unfold whiteNoiseMeasure; infer_instance

/-- Each Fourier mode evaluation `ω ↦ ω k` pushes `whiteNoiseMeasure` forward to `N(0, 1)`. -/
theorem whiteNoiseMeasure_map_eval (k : ℤ × ℤ) :
    whiteNoiseMeasure.map (fun ω => ω k) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℤ × ℤ => gaussianReal 0 1) k

/-- All Fourier mode coordinates are mutually independent under `whiteNoiseMeasure`. -/
theorem whiteNoise_iIndepFun :
    iIndepFun (fun (k : ℤ × ℤ) (ω : WhiteNoiseSample) => ω k) whiteNoiseMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℤ × ℤ => gaussianReal 0 1)
    (X := fun (_ : ℤ × ℤ) (x : ℝ) => x) (fun _ => measurable_id)

/-- Distinct Fourier modes `k ≠ m` are independent under `whiteNoiseMeasure`. -/
theorem whiteNoise_indepFun {k m : ℤ × ℤ} (hkm : k ≠ m) :
    IndepFun (fun ω : WhiteNoiseSample => ω k) (fun ω : WhiteNoiseSample => ω m)
      whiteNoiseMeasure :=
  whiteNoise_iIndepFun.indepFun hkm

/-- Every Fourier mode coordinate belongs to `L^p(whiteNoiseMeasure)` for every finite `p < ∞`. -/
theorem memLp_whiteNoise_eval (k : ℤ × ℤ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : WhiteNoiseSample => ω k) p whiteNoiseMeasure := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply k).aemeasurable).mp ?_
  rw [whiteNoiseMeasure_map_eval]; exact memLp_id_gaussianReal' p hp

/-- Every Fourier mode coordinate is integrable under `whiteNoiseMeasure`. -/
theorem integrable_whiteNoise_eval (k : ℤ × ℤ) :
    Integrable (fun ω : WhiteNoiseSample => ω k) whiteNoiseMeasure :=
  memLp_one_iff_integrable.mp (memLp_whiteNoise_eval k 1 (by simp))

/-- Every Fourier mode has mean zero: `E[ω k] = 0`. -/
theorem integral_whiteNoise_eval (k : ℤ × ℤ) : ∫ ω, ω k ∂whiteNoiseMeasure = 0 := by
  have h := integral_map (μ := whiteNoiseMeasure) (φ := fun ω : WhiteNoiseSample => ω k)
    (measurable_pi_apply k).aemeasurable (aestronglyMeasurable_id (μ := whiteNoiseMeasure.map _))
  rw [whiteNoiseMeasure_map_eval] at h
  simpa using h.symm.trans integral_id_gaussianReal

/-- Every Fourier mode has unit variance: `Var[ω k] = 1`. -/
theorem variance_whiteNoise_eval (k : ℤ × ℤ) :
    variance (fun ω : WhiteNoiseSample => ω k) whiteNoiseMeasure = 1 := by
  rw [← variance_id_map (measurable_pi_apply k).aemeasurable, whiteNoiseMeasure_map_eval,
    variance_id_gaussianReal]; simp

/-- Every Fourier mode has unit second moment: `E[(ω k)²] = 1`. -/
theorem integral_whiteNoise_eval_sq (k : ℤ × ℤ) : ∫ ω, (ω k) ^ 2 ∂whiteNoiseMeasure = 1 := by
  have hvar := variance_whiteNoise_eval k
  rw [variance_eq_integral (measurable_pi_apply k).aemeasurable, integral_whiteNoise_eval] at hvar
  simpa using hvar

/-- Lebesgue integral of `(ω k)²` equals `1 : ℝ≥0∞`. -/
theorem lintegral_whiteNoise_eval_sq (k : ℤ × ℤ) :
    ∫⁻ ω, ENNReal.ofReal ((ω k) ^ 2) ∂whiteNoiseMeasure = 1 := by
  have hint : Integrable (fun ω : WhiteNoiseSample => (ω k) ^ 2) whiteNoiseMeasure :=
    (memLp_whiteNoise_eval k 2 (by simp)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg (ω k)),
    integral_whiteNoise_eval_sq, ENNReal.ofReal_one]

/-- Distinct Fourier modes are orthogonal in `L²(whiteNoiseMeasure)`: `E[ω k * ω m] = 0`. -/
theorem integral_whiteNoise_eval_mul {k m : ℤ × ℤ} (hkm : k ≠ m) :
    ∫ ω, ω k * ω m ∂whiteNoiseMeasure = 0 := by
  rw [(whiteNoise_indepFun hkm).integral_fun_mul_eq_mul_integral
    (measurable_pi_apply k).aestronglyMeasurable (measurable_pi_apply m).aestronglyMeasurable,
    integral_whiteNoise_eval, integral_whiteNoise_eval, mul_zero]

/-- Exact characteristic function of a single Fourier mode:
`E[exp(i t ω k)] = exp(-(t² / 2))`. -/
theorem integral_whiteNoise_exp_eval (k : ℤ × ℤ) (t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (ω k : ℂ)) ∂whiteNoiseMeasure =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have hcont : Continuous (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by fun_prop
  have hmap := integral_map (μ := whiteNoiseMeasure) (φ := fun ω : WhiteNoiseSample => ω k)
    (measurable_pi_apply k).aemeasurable hcont.aestronglyMeasurable
  rw [whiteNoiseMeasure_map_eval] at hmap
  have hcf := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at hcf
  have heq : (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
      fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := funext fun x => by congr 1; ring
  rw [← hmap, heq, hcf]; congr 1; simp [sub_eq_add_neg]

/-! ### 2. Exact Negative-Order Sobolev Regularity `H^{-s}(T²)` Threshold at `s = 1` -/

/-- Elliptic Laplacian eigenvalue weight `1 + k₁² + k₂²` on Fourier mode `k = (k₁, k₂) ∈ ℤ × ℤ`. -/
def modeWeight (k : ℤ × ℤ) : ℝ := 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

theorem one_le_modeWeight (k : ℤ × ℤ) : 1 ≤ modeWeight k := by
  unfold modeWeight; nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]

theorem modeWeight_pos (k : ℤ × ℤ) : 0 < modeWeight k :=
  lt_of_lt_of_le zero_lt_one (one_le_modeWeight k)

theorem modeWeight_rpow_nonneg (k : ℤ × ℤ) (r : ℝ) : 0 ≤ (modeWeight k) ^ r :=
  Real.rpow_nonneg (modeWeight_pos k).le r

/-- Squared negative-order Sobolev norm `‖ω‖²_{H^{-s}(T²)} = ∑' k, (1 + k₁² + k₂²)^{-s} (ω k)²`
valued in `ℝ≥0∞`. -/
def sobolevNegNormSq (s : ℝ) (ω : WhiteNoiseSample) : ℝ≥0∞ :=
  ∑' k : ℤ × ℤ, ENNReal.ofReal ((modeWeight k) ^ (-s) * (ω k) ^ 2)

private lemma summable_one_add_int_sq_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun a : ℤ => (1 + (a : ℝ) ^ 2) ^ (-s / 2)) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2) ^ (-s / 2)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (f := fun n : ℕ =>
        if n = 0 then (1 : ℝ) else ((n : ℝ) ^ s)⁻¹) ?_ ?_
    · intro n
      by_cases hn : n = 0
      · subst hn; simp
      · rw [if_neg hn]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hbase : (n : ℝ) ^ (2 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
        have hle := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos 2) hbase
          (by linarith : -s / 2 ≤ 0)
        rw [← Real.rpow_mul hn_pos.le, show (2 : ℝ) * (-s / 2) = -s by ring,
          Real.rpow_neg hn_pos.le] at hle
        exact hle
    · refine (Real.summable_nat_rpow_inv.mpr hs).congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      exact (Set.finite_singleton (0 : ℕ)).subset fun n hn => by
        rw [Set.mem_singleton_iff]; by_contra h0; exact hn (by simp [h0])
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n => by simp⟩

/-- Exact 2D elliptic summability for every `s > 1`: `∑' k : ℤ × ℤ, (1 + k₁² + k₂²)^{-s} < ∞`. -/
theorem summable_modeWeight_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℤ × ℤ => (modeWeight k) ^ (-s)) := by
  have h1d := summable_one_add_int_sq_rpow hs
  have hprod : Summable (fun k : ℤ × ℤ =>
      (1 + (k.1 : ℝ) ^ 2) ^ (-s / 2) * (1 + (k.2 : ℝ) ^ 2) ^ (-s / 2)) :=
    h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun k => modeWeight_rpow_nonneg k (-s)) (fun k => ?_) hprod
  have h1 : 0 < 1 + (k.1 : ℝ) ^ 2 := by positivity
  have h2 : 0 < 1 + (k.2 : ℝ) ^ 2 := by positivity
  have hsq : (1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2) ≤ (modeWeight k) ^ 2 := by
    unfold modeWeight
    nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have hle := Real.rpow_le_rpow_of_nonpos (mul_pos h1 h2) hsq (by linarith : -s / 2 ≤ 0)
  rw [Real.mul_rpow h1.le h2.le] at hle
  have hlhs : ((modeWeight k) ^ 2) ^ (-s / 2) = (modeWeight k) ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (modeWeight_pos k).le]
    congr 1; norm_num; ring
  rwa [hlhs] at hle

/-- Sharp divergence at the critical threshold `s = 1`:
`∑' k : ℤ × ℤ, (1 + k₁² + k₂²)⁻¹` diverges. -/
theorem not_summable_modeWeight_inv :
    ¬ Summable (fun k : ℤ × ℤ => (modeWeight k) ^ (-1 : ℝ)) := by
  intro hsum
  have hnonneg : ∀ k : ℤ × ℤ, 0 ≤ (modeWeight k) ^ (-1 : ℝ) := fun k => modeWeight_rpow_nonneg k (-1)
  have hbound : ∀ N : ℕ, (1 / 3 : ℝ) * (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ≤
      ∑' k : ℤ × ℤ, (modeWeight k) ^ (-1 : ℝ) := by
    intro N
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc 1 N).biUnion (fun n => (Finset.range n).image (fun j : ℕ => ((n : ℤ), (j : ℤ))))
    have hle_tsum : ∑ k ∈ S, (modeWeight k) ^ (-1 : ℝ) ≤
        ∑' k : ℤ × ℤ, (modeWeight k) ^ (-1 : ℝ) :=
      hsum.sum_le_tsum S (fun k _ => hnonneg k)
    refine le_trans ?_ hle_tsum
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ)
        (fun n => (Finset.range n).image (fun j : ℕ => ((n : ℤ), (j : ℤ)))) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
      exact hab (Int.ofNat.inj (Prod.mk.inj hEq).1).symm
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
    rw [Finset.sum_image (by intro a _ b _ hEq; exact Int.ofNat.inj (Prod.mk.inj hEq).2)]
    have hterm : ∀ j ∈ Finset.range n,
        (3 * (n : ℝ) ^ 2)⁻¹ ≤ (modeWeight ((n : ℤ), (j : ℤ))) ^ (-1 : ℝ) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hmw : modeWeight ((n : ℤ), (j : ℤ)) ≤ 3 * (n : ℝ) ^ 2 := by
        unfold modeWeight
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        simp only [Int.cast_natCast]
        nlinarith [sq_nonneg ((n : ℝ) - (j : ℝ)), sq_nonneg ((n : ℝ) - 1)]
      rw [Real.rpow_neg_one]
      exact inv_anti₀ (modeWeight_pos _) hmw
    calc
      (1 / 3 : ℝ) * (n : ℝ)⁻¹ = ∑ _j ∈ Finset.range n, (3 * (n : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      _ ≤ ∑ j ∈ Finset.range n, (modeWeight ((n : ℤ), (j : ℤ))) ^ (-1 : ℝ) :=
        Finset.sum_le_sum hterm
  have hharm : ¬ Summable (fun n : ℕ => (n : ℝ)⁻¹) := Real.not_summable_natCast_inv
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (n : ℝ)⁻¹) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by positivity)).mp hharm).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend) (3 * (∑' k : ℤ × ℤ, (modeWeight k) ^ (-1 : ℝ)) + 1)
    |>.exists
  have hsplit : ∑ n ∈ Finset.range (N + 1), (n : ℝ)⁻¹ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext m; simp
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), hIco]
    simp
  have hb := hbound N
  rw [← hsplit] at hb
  linarith

/-- Exact Tonelli identity for the expected squared Sobolev norm at any order `s : ℝ`:
`E[‖ω‖²_{H^{-s}(T²)}] = ∑' k, (1 + k₁² + k₂²)^{-s}`. -/
theorem lintegral_sobolevNegNormSq (s : ℝ) :
    ∫⁻ ω, sobolevNegNormSq s ω ∂whiteNoiseMeasure =
      ∑' k : ℤ × ℤ, ENNReal.ofReal ((modeWeight k) ^ (-s)) := by
  unfold sobolevNegNormSq
  rw [lintegral_tsum (f := fun k (ω : WhiteNoiseSample) =>
    ENNReal.ofReal ((modeWeight k) ^ (-s) * (ω k) ^ 2)) (fun k =>
    ((measurable_const.mul ((measurable_pi_apply k).pow_const 2)).ennreal_ofReal).aemeasurable)]
  congr 1
  ext k
  have hrew : (fun ω : WhiteNoiseSample => ENNReal.ofReal ((modeWeight k) ^ (-s) * (ω k) ^ 2)) =
      fun ω => ENNReal.ofReal ((modeWeight k) ^ (-s)) * ENNReal.ofReal ((ω k) ^ 2) :=
    funext fun ω => ENNReal.ofReal_mul (modeWeight_rpow_nonneg k (-s))
  rw [hrew, lintegral_const_mul _ (((measurable_pi_apply k).pow_const 2).ennreal_ofReal),
    lintegral_whiteNoise_eval_sq, mul_one]

/-- For every `s > 1`, the expected `H^{-s}(T²)` norm squared is finite and equals
`ENNReal.ofReal (∑' k, (modeWeight k) ^ (-s))`. -/
theorem lintegral_sobolevNegNormSq_eq_ofReal {s : ℝ} (hs : 1 < s) :
    ∫⁻ ω, sobolevNegNormSq s ω ∂whiteNoiseMeasure =
      ENNReal.ofReal (∑' k : ℤ × ℤ, (modeWeight k) ^ (-s)) := by
  rw [lintegral_sobolevNegNormSq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => modeWeight_rpow_nonneg k (-s))
      (summable_modeWeight_rpow hs)]

/-- For every `s > 1`, `E[‖ω‖²_{H^{-s}(T²)}] < ⊤`. -/
theorem lintegral_sobolevNegNormSq_lt_top {s : ℝ} (hs : 1 < s) :
    ∫⁻ ω, sobolevNegNormSq s ω ∂whiteNoiseMeasure < ⊤ := by
  rw [lintegral_sobolevNegNormSq_eq_ofReal hs]
  exact ENNReal.ofReal_lt_top

/-- **Almost-sure Sobolev regularity of 2D Gaussian white noise (`F ∈ H^{-s}(T²)` a.s. for `s > 1`):**
for every `s > 1`, `sobolevNegNormSq s ω < ⊤` for `whiteNoiseMeasure`-almost every sample `ω`. -/
theorem whiteNoise_in_sobolev_ae {s : ℝ} (hs : 1 < s) :
    ∀ᵐ ω ∂whiteNoiseMeasure, sobolevNegNormSq s ω < ⊤ :=
  ae_lt_top (Measurable.tsum fun k =>
    (measurable_const.mul ((measurable_pi_apply k).pow_const 2)).ennreal_ofReal)
    (lintegral_sobolevNegNormSq_lt_top hs).ne

/-- **Sharpness at `s = 1`:** the expected `H^{-1}(T²)` squared norm of 2D white noise diverges
to `⊤`. -/
theorem lintegral_sobolevNegNormSq_one_eq_top :
    ∫⁻ ω, sobolevNegNormSq 1 ω ∂whiteNoiseMeasure = ⊤ := by
  rw [lintegral_sobolevNegNormSq]
  by_contra hne
  have hlt : (∑' k : ℤ × ℤ, ENNReal.ofReal ((modeWeight k) ^ (-1 : ℝ))) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hsum : Summable (fun k : ℤ × ℤ => (ENNReal.ofReal ((modeWeight k) ^ (-1 : ℝ))).toReal) :=
    ENNReal.summable_toReal hlt.ne
  exact not_summable_modeWeight_inv (hsum.congr fun k =>
    ENNReal.toReal_ofReal (modeWeight_rpow_nonneg k (-1)))

/-! ### 3. Distributional Curvature Pairing, `L²` Isometry, and Characteristic Functional -/

/-- Pairing of a 2D white-noise sample `ω` with a finitely supported Fourier mode vector `c`. -/
def wnPairingFin (c : (ℤ × ℤ) →₀ ℝ) (ω : WhiteNoiseSample) : ℝ :=
  ∑ k ∈ c.support, c k * ω k

theorem measurable_wnPairingFin (c : (ℤ × ℤ) →₀ ℝ) : Measurable (wnPairingFin c) := by
  unfold wnPairingFin
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)

/-- Exact finite-support characteristic function for any `S : Finset (ℤ × ℤ)` and coefficient map
`c : ℤ × ℤ → ℝ`. -/
theorem integral_exp_finset_sum_whiteNoise (S : Finset (ℤ × ℤ)) (c : (ℤ × ℤ) → ℝ) (q : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (q : ℂ) * ((∑ k ∈ S, c k * ω k : ℝ) : ℂ)) ∂whiteNoiseMeasure =
      Complex.exp (-((q : ℂ) ^ 2 / 2) * ((∑ k ∈ S, (c k) ^ 2 : ℝ) : ℂ)) := by
  have hrew : (fun ω : WhiteNoiseSample =>
      Complex.exp (Complex.I * (q : ℂ) * ((∑ k ∈ S, c k * ω k : ℝ) : ℂ))) =
      fun ω => ∏ k : S, Complex.exp (Complex.I * ((q * c k.1 : ℝ) : ℂ) * (ω k.1 : ℂ)) := by
    ext ω
    rw [← Complex.exp_sum, Finset.univ_eq_attach, Finset.sum_attach S
      (fun k => Complex.I * ((q * c k : ℝ) : ℂ) * (ω k : ℂ))]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hrew]
  have hind : iIndepFun (fun (k : S) (ω : WhiteNoiseSample) => ω k.1) whiteNoiseMeasure :=
    whiteNoise_iIndepFun.precomp Subtype.val_injective
  have hprod := hind.integral_fun_prod_comp
    (f := fun (k : S) (x : ℝ) => Complex.exp (Complex.I * ((q * c k.1 : ℝ) : ℂ) * (x : ℂ)))
    (fun k => (measurable_pi_apply k.1).aemeasurable)
    (fun k => (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (Complex.I * ((q * c k.1 : ℝ) : ℂ) * (x : ℂ))).aestronglyMeasurable)
  rw [hprod]
  have hfac : ∀ k : S,
      ∫ ω, Complex.exp (Complex.I * ((q * c k.1 : ℝ) : ℂ) * (ω k.1 : ℂ)) ∂whiteNoiseMeasure =
        Complex.exp (-(((q * c k.1 : ℝ) : ℂ) ^ 2 / 2)) :=
    fun k => integral_whiteNoise_exp_eval k.1 (q * c k.1)
  simp_rw [hfac]
  rw [← Complex.exp_sum, Finset.univ_eq_attach, Finset.sum_attach S
    (fun k => -(((q * c k : ℝ) : ℂ) ^ 2 / 2))]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Exact Gaussian characteristic function of the finite-support white-noise pairing `wnPairingFin`. -/
theorem integral_exp_wnPairingFin (c : (ℤ × ℤ) →₀ ℝ) (q : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (q : ℂ) * (wnPairingFin c ω : ℂ)) ∂whiteNoiseMeasure =
      Complex.exp (-((q : ℂ) ^ 2 / 2) * ((∑ k ∈ c.support, (c k) ^ 2 : ℝ) : ℂ)) :=
  integral_exp_finset_sum_whiteNoise c.support c q

/-- Exact `L²` covariance isometry on finitely supported Fourier test vectors:
`E[wnPairingFin c₁ * wnPairingFin c₂] = ∑ k ∈ c₁.support ∩ c₂.support, c₁ k * c₂ k`. -/
theorem integral_wnPairingFin_mul (c₁ c₂ : (ℤ × ℤ) →₀ ℝ) :
    ∫ ω, wnPairingFin c₁ ω * wnPairingFin c₂ ω ∂whiteNoiseMeasure =
      ∑ k ∈ c₁.support ∩ c₂.support, c₁ k * c₂ k := by
  have hint : ∀ k m : ℤ × ℤ,
      Integrable (fun ω : WhiteNoiseSample => (c₁ k * ω k) * (c₂ m * ω m)) whiteNoiseMeasure := by
    intro k m
    exact ((memLp_whiteNoise_eval k 2 (by simp)).const_mul (c₁ k)).integrable_mul
      ((memLp_whiteNoise_eval m 2 (by simp)).const_mul (c₂ m))
  have hrew : (fun ω : WhiteNoiseSample => wnPairingFin c₁ ω * wnPairingFin c₂ ω) =
      fun ω => ∑ k ∈ c₁.support, ∑ m ∈ c₂.support, (c₁ k * ω k) * (c₂ m * ω m) := by
    ext ω
    unfold wnPairingFin
    rw [Finset.sum_mul_sum]
  rw [hrew, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ => hint k m]
  have hinner : ∀ k ∈ c₁.support,
      ∫ ω, ∑ m ∈ c₂.support, (c₁ k * ω k) * (c₂ m * ω m) ∂whiteNoiseMeasure =
        if k ∈ c₂.support then c₁ k * c₂ k else 0 := by
    intro k _
    rw [integral_finsetSum _ fun m _ => hint k m]
    have hterm : ∀ m ∈ c₂.support,
        ∫ ω, (c₁ k * ω k) * (c₂ m * ω m) ∂whiteNoiseMeasure =
          if m = k then c₁ k * c₂ k else 0 := by
      intro m _
      have hfactor : (fun ω : WhiteNoiseSample => (c₁ k * ω k) * (c₂ m * ω m)) =
          fun ω => (c₁ k * c₂ m) * (ω k * ω m) := funext fun ω => by ring
      rw [hfactor, integral_const_mul]
      by_cases hmk : m = k
      · subst hmk
        rw [if_pos rfl]
        simpa [pow_two] using congrArg ((c₁ m * c₂ m) * ·) (integral_whiteNoise_eval_sq m)
      · rw [if_neg hmk, integral_whiteNoise_eval_mul (Ne.symm hmk), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- The `L²(whiteNoiseMeasure)` equivalence class of the `k`-th Fourier mode coordinate `ω ↦ ω k`. -/
def coordLp (k : ℤ × ℤ) : Lp ℝ 2 whiteNoiseMeasure :=
  (memLp_whiteNoise_eval k 2 (by simp)).toLp (fun ω => ω k)

theorem coordLp_coeFn (k : ℤ × ℤ) :
    (coordLp k : WhiteNoiseSample → ℝ) =ᵐ[whiteNoiseMeasure] fun ω => ω k :=
  MemLp.coeFn_toLp (memLp_whiteNoise_eval k 2 (by simp))

theorem inner_coordLp (k m : ℤ × ℤ) :
    inner ℝ (coordLp k) (coordLp m) = if k = m then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun ω : WhiteNoiseSample => inner ℝ (coordLp k ω) (coordLp m ω)) =ᵐ[whiteNoiseMeasure]
      fun ω => ω k * ω m := by
    filter_upwards [coordLp_coeFn k, coordLp_coeFn m] with ω hk hm
    rw [hk, hm, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  by_cases hkm : k = m
  · subst hkm
    rw [if_pos rfl]
    simpa [pow_two] using integral_whiteNoise_eval_sq k
  · rw [if_neg hkm, integral_whiteNoise_eval_mul hkm]

theorem norm_coordLp (k : ℤ × ℤ) : ‖coordLp k‖ = 1 := by
  have hsq : ‖coordLp k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_coordLp, if_pos rfl]
  nlinarith [norm_nonneg (coordLp k)]

/-- Linear isometry embedding the `k`-th scalar mode coefficient into `L²(whiteNoiseMeasure)`. -/
def coordModeLI (k : ℤ × ℤ) : ℝ →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseMeasure where
  toLinearMap := LinearMap.toSpanSingleton ℝ (Lp ℝ 2 whiteNoiseMeasure) (coordLp k)
  norm_map' x := by
    simp [LinearMap.toSpanSingleton_apply, norm_smul, norm_coordLp]

theorem coordModeLI_apply (k : ℤ × ℤ) (x : ℝ) : coordModeLI k x = x • coordLp k := rfl

theorem orthogonalFamily_coordModeLI :
    OrthogonalFamily ℝ (fun _ : ℤ × ℤ => ℝ) coordModeLI := by
  intro k m hkm x y
  simp [coordModeLI_apply, inner_smul_left, inner_smul_right, inner_coordLp, hkm]

/-- Isometric white-noise pairing `wnPairing : ℓ²(ℤ × ℤ, ℝ) →ₗᵢ[ℝ] L²(whiteNoiseMeasure)`.
For every `f ∈ ℓ²(ℤ × ℤ, ℝ)`, `wnPairing f = ∑' k, f k • coordLp k` in `L²(whiteNoiseMeasure)`. -/
def wnPairing : WhiteNoiseCoeff →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseMeasure :=
  orthogonalFamily_coordModeLI.linearIsometry

theorem wnPairing_hasSum (f : WhiteNoiseCoeff) :
    HasSum (fun k : ℤ × ℤ => f k • coordLp k) (wnPairing f) :=
  orthogonalFamily_coordModeLI.hasSum_linearIsometry f

theorem wnPairing_single (k : ℤ × ℤ) (x : ℝ) :
    wnPairing (lp.single 2 k x) = x • coordLp k :=
  orthogonalFamily_coordModeLI.linearIsometry_apply_single (i := k) x

/-- Exact `L²` inner product / covariance of the white-noise pairing for arbitrary `f, g ∈ ℓ²`:
`E[wnPairing f * wnPairing g] = ⟪f, g⟫_{ℓ²}`. -/
theorem integral_wnPairing_mul (f g : WhiteNoiseCoeff) :
    ∫ ω, (wnPairing f ω) * (wnPairing g ω) ∂whiteNoiseMeasure = inner ℝ f g := by
  have h := wnPairing.inner_map_map f g
  rw [L2.inner_def] at h
  simpa [RCLike.inner_apply, mul_comm] using h

/-- Pointwise Lipschitz bound for `x ↦ exp(i q x)` on `ℝ`. -/
private lemma norm_exp_I_mul_sub_le (q a b : ℝ) :
    ‖Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) -
      Complex.exp (Complex.I * (q : ℂ) * (b : ℂ))‖ ≤ |q| * |a - b| := by
  have hfac : Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) -
      Complex.exp (Complex.I * (q : ℂ) * (b : ℂ)) =
      Complex.exp (Complex.I * ((q * b : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((q * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hfac, Complex.norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hsin : |Real.sin (q * (a - b) / 2)| ≤ |q * (a - b) / 2| := Real.abs_sin_le_abs
  calc
    2 * |Real.sin (q * (a - b) / 2)| ≤ 2 * |q * (a - b) / 2| := by linarith
    _ = |q| * |a - b| := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      ring

private lemma integrable_exp_I_mul_Lp (X : Lp ℝ 2 whiteNoiseMeasure) (q : ℝ) :
    Integrable (fun ω => Complex.exp (Complex.I * (q : ℂ) * (X ω : ℂ))) whiteNoiseMeasure := by
  have hmeas : AEStronglyMeasurable
      (fun ω => Complex.exp (Complex.I * (q : ℂ) * (X ω : ℂ))) whiteNoiseMeasure :=
    (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable X)
  refine Integrable.of_bound hmeas 1 (Eventually.of_forall fun ω => ?_)
  rw [show Complex.I * (q : ℂ) * (X ω : ℂ) = Complex.I * ((q * X ω : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

/-- Global `|q|`-Lipschitz bound for the characteristic functional `X ↦ E[exp(i q X)]` on
`L²(whiteNoiseMeasure)`. -/
theorem norm_integral_exp_sub_le (X Y : Lp ℝ 2 whiteNoiseMeasure) (q : ℝ) :
    ‖(∫ ω, Complex.exp (Complex.I * (q : ℂ) * (X ω : ℂ)) ∂whiteNoiseMeasure) -
      (∫ ω, Complex.exp (Complex.I * (q : ℂ) * (Y ω : ℂ)) ∂whiteNoiseMeasure)‖ ≤
        |q| * ‖X - Y‖ := by
  rw [← integral_sub (integrable_exp_I_mul_Lp X q) (integrable_exp_I_mul_Lp Y q)]
  have hXY_int : Integrable (fun ω => |q| * ‖(X - Y : Lp ℝ 2 whiteNoiseMeasure) ω‖)
      whiteNoiseMeasure :=
    (((Lp.memLp (X - Y)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl).norm.const_mul |q|
  have hle_int : ‖∫ ω, (Complex.exp (Complex.I * (q : ℂ) * (X ω : ℂ)) -
      Complex.exp (Complex.I * (q : ℂ) * (Y ω : ℂ))) ∂whiteNoiseMeasure‖ ≤
      ∫ ω, |q| * ‖(X - Y : Lp ℝ 2 whiteNoiseMeasure) ω‖ ∂whiteNoiseMeasure := by
    refine le_trans (norm_integral_le_integral_norm _) (integral_mono_ae
      ((integrable_exp_I_mul_Lp X q).sub (integrable_exp_I_mul_Lp Y q)).norm hXY_int ?_)
    filter_upwards [Lp.coeFn_sub X Y] with ω hsub
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs]; exact norm_exp_I_mul_sub_le q (X ω) (Y ω)
  refine le_trans hle_int ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
  have htoReal : (eLpNorm (X - Y : Lp ℝ 2 whiteNoiseMeasure) 1 whiteNoiseMeasure).toReal ≤ ‖X - Y‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp (X - Y)).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable _))
  have hL1 : ∫ ω, ‖(X - Y : Lp ℝ 2 whiteNoiseMeasure) ω‖ ∂whiteNoiseMeasure =
      (eLpNorm (X - Y : Lp ℝ 2 whiteNoiseMeasure) 1 whiteNoiseMeasure).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      (((Lp.memLp (X - Y)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rwa [hL1]

private lemma coeFn_finset_sum_coordLp (S : Finset (ℤ × ℤ)) (c : (ℤ × ℤ) → ℝ) :
    ((∑ k ∈ S, c k • coordLp k : Lp ℝ 2 whiteNoiseMeasure) : WhiteNoiseSample → ℝ)
      =ᵐ[whiteNoiseMeasure] fun ω => ∑ k ∈ S, c k * ω k := by
  classical
  induction S using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 whiteNoiseMeasure] with ω _; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • coordLp a) (∑ k ∈ s, c k • coordLp k),
      Lp.coeFn_smul (c a) (coordLp a), coordLp_coeFn a, ih] with ω hadd hsmul hca hs
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hca, hs, Finset.sum_insert ha]

/-- Embedding of a finitely supported Fourier coefficient vector `c : (ℤ × ℤ) →₀ ℝ` into `ℓ²`. -/
def finsuppToWhiteNoiseCoeff (c : (ℤ × ℤ) →₀ ℝ) : WhiteNoiseCoeff :=
  ∑ k ∈ c.support, lp.single 2 k (c k)

/-- The `L²` isometric pairing `wnPairing` agrees a.e. with `wnPairingFin` on finitely supported
Fourier test vectors. -/
theorem wnPairing_finsupp_ae (c : (ℤ × ℤ) →₀ ℝ) :
    (wnPairing (finsuppToWhiteNoiseCoeff c) : WhiteNoiseSample → ℝ) =ᵐ[whiteNoiseMeasure]
      wnPairingFin c := by
  unfold finsuppToWhiteNoiseCoeff wnPairingFin; rw [map_sum]; simp_rw [wnPairing_single]
  exact coeFn_finset_sum_coordLp c.support (fun k => c k)

/-- **Exact Gaussian characteristic functional of 2D white noise on all of `ℓ²(ℤ × ℤ, ℝ)`:**
for every `f : WhiteNoiseCoeff` and `q : ℝ`,
`E[exp(i q wnPairing f)] = exp(-(q² / 2) ‖f‖²)`. -/
theorem integral_exp_wnPairing (f : WhiteNoiseCoeff) (q : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (q : ℂ) * (wnPairing f ω : ℂ)) ∂whiteNoiseMeasure =
      Complex.exp (-((q : ℂ) ^ 2 / 2) * ((‖f‖ ^ 2 : ℝ) : ℂ)) := by
  let X : Finset (ℤ × ℤ) → Lp ℝ 2 whiteNoiseMeasure := fun S => ∑ k ∈ S, f k • coordLp k
  have hX_tend : Tendsto X atTop (nhds (wnPairing f)) := wnPairing_hasSum f
  have hLHS : Tendsto
      (fun S : Finset (ℤ × ℤ) =>
        ∫ ω, Complex.exp (Complex.I * (q : ℂ) * ((X S) ω : ℂ)) ∂whiteNoiseMeasure)
      atTop (nhds (∫ ω, Complex.exp (Complex.I * (q : ℂ) * (wnPairing f ω : ℂ))
        ∂whiteNoiseMeasure)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnorm : Tendsto (fun S => |q| * ‖X S - wnPairing f‖) atTop (nhds (|q| * 0)) :=
      (tendsto_const_nhds.mul ((tendsto_iff_norm_sub_tendsto_zero.mp hX_tend)))
    rw [mul_zero] at hnorm
    filter_upwards [(tendsto_order.mp hnorm).2 ε hε] with S hS
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_integral_exp_sub_le (X S) (wnPairing f) q) hS
  have hval : ∀ S : Finset (ℤ × ℤ),
      ∫ ω, Complex.exp (Complex.I * (q : ℂ) * ((X S) ω : ℂ)) ∂whiteNoiseMeasure =
        Complex.exp (-((q : ℂ) ^ 2 / 2) * ((∑ k ∈ S, (f k) ^ 2 : ℝ) : ℂ)) := fun S => by
    have hae : (fun ω => Complex.exp (Complex.I * (q : ℂ) * ((X S) ω : ℂ))) =ᵐ[whiteNoiseMeasure]
        fun ω => Complex.exp (Complex.I * (q : ℂ) * ((∑ k ∈ S, f k * ω k : ℝ) : ℂ)) := by
      filter_upwards [coeFn_finset_sum_coordLp S (fun k => f k)] with ω hω; rw [hω]
    rw [integral_congr_ae hae, integral_exp_finset_sum_whiteNoise]
  have hsum_sq : HasSum (fun k : ℤ × ℤ => (f k) ^ 2) (‖f‖ ^ 2) := by
    simpa [RCLike.inner_apply, pow_two, real_inner_self_eq_norm_sq] using lp.hasSum_inner (𝕜 := ℝ) f f
  have hRHS : Tendsto
      (fun S : Finset (ℤ × ℤ) => Complex.exp (-((q : ℂ) ^ 2 / 2) * ((∑ k ∈ S, (f k) ^ 2 : ℝ) : ℂ)))
      atTop (nhds (Complex.exp (-((q : ℂ) ^ 2 / 2) * ((‖f‖ ^ 2 : ℝ) : ℂ)))) :=
    ((by fun_prop : Continuous fun r : ℝ =>
      Complex.exp (-((q : ℂ) ^ 2 / 2) * (r : ℂ))).tendsto (‖f‖ ^ 2)).comp hsum_sq
  simp_rw [hval] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end

end EverythingIsALie.Bridge.YangMills2DWhiteNoise
