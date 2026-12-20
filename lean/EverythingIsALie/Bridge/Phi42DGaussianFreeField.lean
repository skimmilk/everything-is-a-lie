/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DWhiteNoiseBase
import EverythingIsALie.Bridge.Phi42DFourierBasis
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# 2D Massive Euclidean Gaussian Free Field on the 2-Torus `T²`

Constructs the massive Euclidean Gaussian Free Field (GFF) on `T² = [0, 1]²` with mass `m > 0`
as a countable product Gaussian probability measure on real Fourier modes, proves its sharp
negative-order Sobolev regularity threshold at `s = 0`, and establishes the exact translation-invariant
2-point covariance and logarithmic UV variance growth of the mode-cutoff field:

1. **Massive GFF probability space (`gffMeasure`):** constructs
   `Measure.infinitePi (fun k => gaussianReal 0 (gffModeVar m hm k))` with mode variance
   `(gffEig m k)⁻¹`, proving `IsProbabilityMeasure`, exact mode marginals, zero mean, exact
   variance, and orthogonality of distinct modes.
2. **Sharp Sobolev regularity (`H^{-s}(T²)` iff `s > 0`):** proves almost-sure membership
   `gffSobolevNegNormSq s ω < ⊤` for every `s > 0` and sharp divergence
   `∫⁻ ω, gffSobolevNegNormSq 0 ω ∂gffMeasure m hm = ⊤` at `s = 0`.
3. **UV-cutoff field, constant pointwise variance, and logarithmic growth:** defines `gffCutoff N`
   over the symmetric box `box2D N = [-N, N]²`, proves the exact translation-invariant covariance
   `gffCov m N x y`, `x`-independent pointwise variance `gffVar m N = ∑_{k ∈ box2D N} (gffEig m k)⁻¹`,
   and explicit upper and lower logarithmic UV bounds `Θ(log(N + 1))`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology
open EverythingIsALie.Bridge.YangMills2DWhiteNoise

noncomputable section

/-! ### 1. Massive 2D GFF Probability Measure via `Measure.infinitePi` -/

/-- Sample space of real Fourier-mode coordinates `ℤ × ℤ → ℝ` for the 2D massive GFF. -/
abbrev GFFSample := (ℤ × ℤ) → ℝ

theorem gffEig_ge_modeWeight (m : ℝ) (k : ℤ × ℤ) :
    min (m ^ 2) ((2 * Real.pi) ^ 2) * modeWeight k ≤ gffEig m k := by
  unfold gffEig modeWeight
  have h1 : min (m ^ 2) ((2 * Real.pi) ^ 2) ≤ m ^ 2 := min_le_left _ _
  have h2 : min (m ^ 2) ((2 * Real.pi) ^ 2) ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
  nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]

theorem gffEig_le_modeWeight (m : ℝ) (k : ℤ × ℤ) :
    gffEig m k ≤ max (m ^ 2) ((2 * Real.pi) ^ 2) * modeWeight k := by
  unfold gffEig modeWeight
  have h1 : m ^ 2 ≤ max (m ^ 2) ((2 * Real.pi) ^ 2) := le_max_left _ _
  have h2 : (2 * Real.pi) ^ 2 ≤ max (m ^ 2) ((2 * Real.pi) ^ 2) := le_max_right _ _
  nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]

theorem gffEig_inv_le_modeWeight {m : ℝ} (hm : 0 < m) (k : ℤ × ℤ) :
    (gffEig m k)⁻¹ ≤ (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹ * (modeWeight k)⁻¹ := by
  have hc : 0 < min (m ^ 2) ((2 * Real.pi) ^ 2) := lt_min (sq_pos_of_pos hm) (by positivity)
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos hc (modeWeight_pos k)) (gffEig_ge_modeWeight m k)

theorem gffEig_inv_ge_modeWeight {m : ℝ} (hm : 0 < m) (k : ℤ × ℤ) :
    (max (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹ * (modeWeight k)⁻¹ ≤ (gffEig m k)⁻¹ := by
  rw [← mul_inv]
  exact inv_anti₀ (gffEig_pos hm k) (gffEig_le_modeWeight m k)

/-- Nonnegative mode variance `(gffEig m k)⁻¹ : ℝ≥0` of Fourier mode `k`. -/
def gffModeVar (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) : ℝ≥0 :=
  ⟨(gffEig m k)⁻¹, inv_nonneg.mpr (gffEig_pos hm k).le⟩

theorem gffModeVar_pos {m : ℝ} (hm : 0 < m) (k : ℤ × ℤ) : 0 < gffModeVar m hm k :=
  NNReal.coe_pos.mp (inv_pos.mpr (gffEig_pos hm k))

/-- Countable product probability measure of the massive 2D Euclidean GFF with covariance
`(-Δ + m²)⁻¹` on `T²`: independent centered real Gaussians with variance `(gffEig m k)⁻¹`. -/
def gffMeasure (m : ℝ) (hm : 0 < m) : Measure GFFSample :=
  Measure.infinitePi (fun k : ℤ × ℤ => gaussianReal 0 (gffModeVar m hm k))

instance instIsProbabilityMeasure_gffMeasure (m : ℝ) (hm : 0 < m) :
    IsProbabilityMeasure (gffMeasure m hm) := by
  unfold gffMeasure; infer_instance

theorem gffMeasure_map_eval (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) :
    (gffMeasure m hm).map (fun ω => ω k) = gaussianReal 0 (gffModeVar m hm k) :=
  Measure.infinitePi_map_eval (fun j : ℤ × ℤ => gaussianReal 0 (gffModeVar m hm j)) k

theorem gff_iIndepFun (m : ℝ) (hm : 0 < m) :
    iIndepFun (fun (k : ℤ × ℤ) (ω : GFFSample) => ω k) (gffMeasure m hm) :=
  iIndepFun_infinitePi (P := fun k : ℤ × ℤ => gaussianReal 0 (gffModeVar m hm k))
    (X := fun (_ : ℤ × ℤ) (x : ℝ) => x) (fun _ => measurable_id)

theorem gff_indepFun (m : ℝ) (hm : 0 < m) {k l : ℤ × ℤ} (hkl : k ≠ l) :
    IndepFun (fun ω : GFFSample => ω k) (fun ω : GFFSample => ω l) (gffMeasure m hm) :=
  (gff_iIndepFun m hm).indepFun hkl

theorem memLp_gff_eval (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : GFFSample => ω k) p (gffMeasure m hm) := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply k).aemeasurable).mp ?_
  rw [gffMeasure_map_eval]; exact memLp_id_gaussianReal' p hp

theorem integrable_gff_eval (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) :
    Integrable (fun ω : GFFSample => ω k) (gffMeasure m hm) :=
  memLp_one_iff_integrable.mp (memLp_gff_eval m hm k 1 (by simp))

theorem integral_gff_eval (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) :
    ∫ ω, ω k ∂gffMeasure m hm = 0 := by
  have h := integral_map (μ := gffMeasure m hm) (φ := fun ω : GFFSample => ω k)
    (measurable_pi_apply k).aemeasurable (aestronglyMeasurable_id (μ := (gffMeasure m hm).map _))
  rw [gffMeasure_map_eval] at h
  simpa using h.symm.trans integral_id_gaussianReal

theorem integral_gff_eval_sq (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) :
    ∫ ω, (ω k) ^ 2 ∂gffMeasure m hm = (gffEig m k)⁻¹ := by
  have hvar : variance (fun ω : GFFSample => ω k) (gffMeasure m hm) = (gffEig m k)⁻¹ := by
    rw [← variance_id_map (measurable_pi_apply k).aemeasurable, gffMeasure_map_eval,
      variance_id_gaussianReal]
    rfl
  rw [variance_eq_integral (measurable_pi_apply k).aemeasurable, integral_gff_eval] at hvar
  simpa using hvar

theorem lintegral_gff_eval_sq (m : ℝ) (hm : 0 < m) (k : ℤ × ℤ) :
    ∫⁻ ω, ENNReal.ofReal ((ω k) ^ 2) ∂gffMeasure m hm = ENNReal.ofReal ((gffEig m k)⁻¹) := by
  have hint : Integrable (fun ω : GFFSample => (ω k) ^ 2) (gffMeasure m hm) :=
    (memLp_gff_eval m hm k 2 (by simp)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg (ω k)),
    integral_gff_eval_sq]

theorem integral_gff_eval_mul (m : ℝ) (hm : 0 < m) {k l : ℤ × ℤ} (hkl : k ≠ l) :
    ∫ ω, ω k * ω l ∂gffMeasure m hm = 0 := by
  rw [(gff_indepFun m hm hkl).integral_fun_mul_eq_mul_integral
    (measurable_pi_apply k).aestronglyMeasurable (measurable_pi_apply l).aestronglyMeasurable,
    integral_gff_eval, integral_gff_eval, mul_zero]

/-! ### 2. Sharp Sobolev Regularity on `T²`: `φ ∈ H^{-s}(T²)` a.s. iff `s > 0` -/

/-- Squared negative-order Sobolev norm `‖ω‖²_{H^{-s}(T²)} = ∑' k, (1 + k₁² + k₂²)^{-s} (ω k)²`
valued in `ℝ≥0∞`. -/
def gffSobolevNegNormSq (s : ℝ) (ω : GFFSample) : ℝ≥0∞ :=
  ∑' k : ℤ × ℤ, ENNReal.ofReal ((modeWeight k) ^ (-s) * (ω k) ^ 2)

theorem lintegral_gffSobolevNegNormSq (m : ℝ) (hm : 0 < m) (s : ℝ) :
    ∫⁻ ω, gffSobolevNegNormSq s ω ∂gffMeasure m hm =
      ∑' k : ℤ × ℤ, ENNReal.ofReal ((modeWeight k) ^ (-s) * (gffEig m k)⁻¹) := by
  unfold gffSobolevNegNormSq
  rw [lintegral_tsum (f := fun k (ω : GFFSample) =>
    ENNReal.ofReal ((modeWeight k) ^ (-s) * (ω k) ^ 2)) (fun k =>
    ((measurable_const.mul ((measurable_pi_apply k).pow_const 2)).ennreal_ofReal).aemeasurable)]
  congr 1; ext k
  have hrew : (fun ω : GFFSample => ENNReal.ofReal ((modeWeight k) ^ (-s) * (ω k) ^ 2)) =
      fun ω => ENNReal.ofReal ((modeWeight k) ^ (-s)) * ENNReal.ofReal ((ω k) ^ 2) :=
    funext fun ω => ENNReal.ofReal_mul (modeWeight_rpow_nonneg k (-s))
  rw [hrew, lintegral_const_mul _ (((measurable_pi_apply k).pow_const 2).ennreal_ofReal),
    lintegral_gff_eval_sq, ← ENNReal.ofReal_mul (modeWeight_rpow_nonneg k (-s))]

theorem summable_modeWeight_rpow_mul_gffEig_inv (m : ℝ) (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℤ × ℤ => (modeWeight k) ^ (-s) * (gffEig m k)⁻¹) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (modeWeight_rpow_nonneg k (-s)) (inv_nonneg.mpr (gffEig_pos hm k).le))
    (fun k => ?_)
    ((summable_modeWeight_rpow (by linarith : 1 < 1 + s)).mul_left
      (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹)
  calc
    (modeWeight k) ^ (-s) * (gffEig m k)⁻¹
      ≤ (modeWeight k) ^ (-s) * ((min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹ * (modeWeight k)⁻¹) :=
        mul_le_mul_of_nonneg_left (gffEig_inv_le_modeWeight hm k) (modeWeight_rpow_nonneg k (-s))
    _ = (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹ * ((modeWeight k) ^ (-s) * (modeWeight k) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]; ring
    _ = (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹ * (modeWeight k) ^ (-(1 + s)) := by
        rw [← Real.rpow_add (modeWeight_pos k)]; congr 2; ring

theorem lintegral_gffSobolevNegNormSq_lt_top (m : ℝ) (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    ∫⁻ ω, gffSobolevNegNormSq s ω ∂gffMeasure m hm < ⊤ := by
  rw [lintegral_gffSobolevNegNormSq,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (modeWeight_rpow_nonneg k (-s)) (inv_nonneg.mpr (gffEig_pos hm k).le))
      (summable_modeWeight_rpow_mul_gffEig_inv m hm hs)]
  exact ENNReal.ofReal_lt_top

/-- **Almost-sure Sobolev regularity of the 2D massive GFF (`φ ∈ H^{-s}(T²)` a.s. for every `s > 0`).** -/
theorem gff_in_sobolev_ae (m : ℝ) (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂gffMeasure m hm, gffSobolevNegNormSq s ω < ⊤ :=
  ae_lt_top (Measurable.tsum fun k =>
    (measurable_const.mul ((measurable_pi_apply k).pow_const 2)).ennreal_ofReal)
    (lintegral_gffSobolevNegNormSq_lt_top m hm hs).ne

theorem not_summable_gffEig_inv (m : ℝ) (hm : 0 < m) :
    ¬ Summable (fun k : ℤ × ℤ => (gffEig m k)⁻¹) := by
  intro hsum
  have hc : 0 < max (m ^ 2) ((2 * Real.pi) ^ 2) := lt_max_of_lt_left (sq_pos_of_pos hm)
  refine not_summable_modeWeight_inv ?_
  refine Summable.of_nonneg_of_le (fun k => modeWeight_rpow_nonneg k (-1)) (fun k => ?_)
    (hsum.mul_left (max (m ^ 2) ((2 * Real.pi) ^ 2)))
  have hge := gffEig_inv_ge_modeWeight hm k
  rw [Real.rpow_neg_one]
  have := mul_le_mul_of_nonneg_left hge hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

/-- **Sharpness at `s = 0` (`φ ∉ L²(T²)`):** the expected `L²(T²)` squared norm diverges to `⊤`. -/
theorem lintegral_gffSobolevNegNormSq_zero_eq_top (m : ℝ) (hm : 0 < m) :
    ∫⁻ ω, gffSobolevNegNormSq 0 ω ∂gffMeasure m hm = ⊤ := by
  rw [lintegral_gffSobolevNegNormSq]
  by_contra hne
  have hsum := ENNReal.summable_toReal hne
  refine not_summable_gffEig_inv m hm (hsum.congr fun k => ?_)
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (gffEig_pos hm k).le)]

/-! ### 3. UV-Cutoff Field, Constant Pointwise Variance, 2-Point Covariance, and `Θ(log N)` Growth -/

/-- Symmetric square UV-cutoff Fourier box `[-N, N]² ⊆ ℤ × ℤ`. -/
def box2D (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem box2D_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) : box2D N₁ ⊆ box2D N₂ := by
  intro k hk
  simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢
  omega

theorem neg_mem_box2D {N : ℕ} {k : ℤ × ℤ} (hk : k ∈ box2D N) : -k ∈ box2D N := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hk ⊢
  omega

theorem zero_mem_box2D (N : ℕ) : ((0, 0) : ℤ × ℤ) ∈ box2D N := by
  simp [box2D]

/-- UV-cutoff 2D GFF field `φ_N(ω, x) = ∑_{k ∈ [-N, N]²} ω_k e_k(x)`. -/
def gffCutoff (N : ℕ) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D N, ω k * fourierBasis2D k x

/-- Exact spatially-constant UV-cutoff variance `c_N = ∑_{k ∈ [-N, N]²} (gffEig m k)⁻¹`. -/
def gffVar (m : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ box2D N, (gffEig m k)⁻¹

/-- Exact translation-invariant UV-cutoff 2-point covariance `C_N(x, y)`. -/
def gffCov (m : ℝ) (N : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D N,
    (gffEig m k)⁻¹ * Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))

theorem gffVar_pos {m : ℝ} (hm : 0 < m) (N : ℕ) : 0 < gffVar m N :=
  Finset.sum_pos (fun k _ => inv_pos.mpr (gffEig_pos hm k)) ⟨(0, 0), zero_mem_box2D N⟩

theorem gffCov_self (m : ℝ) (N : ℕ) (x : ℝ × ℝ) : gffCov m N x x = gffVar m N := by
  simp [gffCov, gffVar]

private lemma sum_box2D_neg_eq (N : ℕ) (f : ℤ × ℤ → ℝ) :
    ∑ k ∈ box2D N, f (-k) = ∑ k ∈ box2D N, f k :=
  Finset.sum_nbij (fun k => -k) (fun _ hk => neg_mem_box2D hk)
    (fun _ _ _ _ h => neg_inj.mp h)
    (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) (fun _ _ => rfl)

/-- Pointwise Fourier pairing identity over the symmetric box `box2D N`:
`∑_{k ∈ box2D N} (gffEig m k)⁻¹ e_k(x) e_k(y) = gffCov m N x y`. -/
theorem sum_box2D_fourierBasis2D_mul (m : ℝ) (N : ℕ) (x y : ℝ × ℝ) :
    ∑ k ∈ box2D N, (gffEig m k)⁻¹ * (fourierBasis2D k x * fourierBasis2D k y) =
      gffCov m N x y := by
  have h2 :
      2 * (∑ k ∈ box2D N, (gffEig m k)⁻¹ * (fourierBasis2D k x * fourierBasis2D k y)) =
        2 * gffCov m N x y := by
    unfold gffCov
    rw [two_mul, two_mul]
    conv_lhs => rhs; rw [← sum_box2D_neg_eq N]
    conv_rhs => rhs; rw [← sum_box2D_neg_eq N]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gffEig_neg, ← mul_add, ← mul_add, fourierBasis2D_pair_mul]
  linarith

/-- **Exact translation-invariant 2-point covariance across cutoffs `N₁ ≤ N₂`:**
`E[φ_{N₁}(x) φ_{N₂}(y)] = gffCov m N₁ x y`. -/
theorem integral_gffCutoff_mul (m : ℝ) (hm : 0 < m) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (x y : ℝ × ℝ) :
    ∫ ω, gffCutoff N₁ ω x * gffCutoff N₂ ω y ∂gffMeasure m hm = gffCov m N₁ x y := by
  have hint : ∀ k l : ℤ × ℤ,
      Integrable (fun ω : GFFSample => (ω k * fourierBasis2D k x) * (ω l * fourierBasis2D l y))
        (gffMeasure m hm) := fun k l =>
    ((memLp_gff_eval m hm k 2 (by simp)).mul_const (fourierBasis2D k x)).integrable_mul
      ((memLp_gff_eval m hm l 2 (by simp)).mul_const (fourierBasis2D l y))
  have hrew : (fun ω : GFFSample => gffCutoff N₁ ω x * gffCutoff N₂ ω y) =
      fun ω => ∑ k ∈ box2D N₁, ∑ l ∈ box2D N₂,
        (ω k * fourierBasis2D k x) * (ω l * fourierBasis2D l y) := by
    ext ω; unfold gffCutoff; rw [Finset.sum_mul_sum]
  rw [hrew, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  have hinner : ∀ k ∈ box2D N₁,
      ∫ ω, ∑ l ∈ box2D N₂, (ω k * fourierBasis2D k x) * (ω l * fourierBasis2D l y)
        ∂gffMeasure m hm = (gffEig m k)⁻¹ * (fourierBasis2D k x * fourierBasis2D k y) := by
    intro k hk
    rw [integral_finsetSum _ fun l _ => hint k l]
    have hterm : ∀ l ∈ box2D N₂,
        ∫ ω, (ω k * fourierBasis2D k x) * (ω l * fourierBasis2D l y) ∂gffMeasure m hm =
          if l = k then (gffEig m k)⁻¹ * (fourierBasis2D k x * fourierBasis2D k y) else 0 := by
      intro l _
      have hfac : (fun ω : GFFSample => (ω k * fourierBasis2D k x) * (ω l * fourierBasis2D l y)) =
          fun ω => (fourierBasis2D k x * fourierBasis2D l y) * (ω k * ω l) :=
        funext fun ω => by ring
      rw [hfac, integral_const_mul]
      by_cases hlk : l = k
      · subst hlk
        rw [if_pos rfl, show (fun ω : GFFSample => ω l * ω l) = fun ω => (ω l) ^ 2 from
          funext fun ω => (sq (ω l)).symm, integral_gff_eval_sq]
        ring
      · rw [if_neg hlk, integral_gff_eval_mul m hm (Ne.symm hlk), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (box2D_mono hN hk)]
  rw [Finset.sum_congr rfl hinner, sum_box2D_fourierBasis2D_mul]

/-- **Exact spatially-constant pointwise UV-cutoff variance:**
`E[φ_N(x)²] = gffVar m N`, independent of `x ∈ T²`. -/
theorem integral_gffCutoff_sq (m : ℝ) (hm : 0 < m) (N : ℕ) (x : ℝ × ℝ) :
    ∫ ω, (gffCutoff N ω x) ^ 2 ∂gffMeasure m hm = gffVar m N := by
  simpa [sq, gffCov_self] using integral_gffCutoff_mul m hm le_rfl x x

private lemma card_box2D (N : ℕ) : (box2D N).card = (2 * N + 1) ^ 2 := by
  have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [box2D, Finset.card_product, Int.card_Icc, h1, sq]

private lemma card_box2D_sdiff (r : ℕ) : (box2D (r + 1) \ box2D r).card = 8 * (r + 1) := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (box2D_mono (Nat.le_succ r)),
    card_box2D, card_box2D]
  have h1 : (2 * (r + 1) + 1) ^ 2 = (2 * r + 1) ^ 2 + 8 * (r + 1) := by ring
  omega

private lemma harmonic_le_one_add_log (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ ≤ 1 + Real.log (N + 1 : ℝ) := by
  have hmain : ∀ n : ℕ, 1 ≤ n → ∑ r ∈ Finset.Icc 1 n, (r : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have hk1 : 1 ≤ k + 1 := by omega
        have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hstep : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
          have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hb : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
          rw [Real.log_div hb.ne' ha.ne', inv_div] at hlog
          have hsub : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ)⁻¹ := by
            field_simp [hb.ne']; push_cast; ring
          linarith
        linarith [ih hk1]
  rcases N with _ | k
  · simp
  · calc
      ∑ r ∈ Finset.Icc 1 (k + 1), (r : ℝ)⁻¹ ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) := hmain _ (by omega)
      _ ≤ 1 + Real.log ((k + 1 : ℕ) + 1 : ℝ) := by gcongr; linarith

private lemma log_le_harmonic (N : ℕ) :
    Real.log (N + 1 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ha : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hb : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hlog
    have hsub : (k + 2 : ℝ) / (k + 1 : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      field_simp [ha.ne']; push_cast; ring
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast]; linarith

/-- **Exact logarithmic UV upper bound:**
`gffVar m N ≤ m⁻² + (2 / π²) * (1 + log (N + 1))` for all `N : ℕ`. -/
theorem gffVar_le_log (m : ℝ) (_hm : 0 < m) (N : ℕ) :
    gffVar m N ≤ (m ^ 2)⁻¹ + (2 / Real.pi ^ 2) * (1 + Real.log (N + 1 : ℝ)) := by
  have hshell : ∀ r : ℕ,
      gffVar m (r + 1) - gffVar m r ≤ (2 / Real.pi ^ 2) * ((r + 1 : ℕ) : ℝ)⁻¹ := by
    intro r
    unfold gffVar
    rw [← Finset.sum_sdiff (box2D_mono (Nat.le_succ r)), add_sub_cancel_right]
    have hterm : ∀ k ∈ box2D (r + 1) \ box2D r,
        (gffEig m k)⁻¹ ≤ ((2 * Real.pi) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk
      have hsq : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        have hcases : k.1 ≤ -((r + 1 : ℕ) : ℤ) ∨ ((r + 1 : ℕ) : ℤ) ≤ k.1 ∨
            k.2 ≤ -((r + 1 : ℕ) : ℤ) ∨ ((r + 1 : ℕ) : ℤ) ≤ k.2 := by omega
        rcases hcases with h | h | h | h
        · have hr : (k.1 : ℝ) ≤ -((r + 1 : ℕ) : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.2 : ℝ)]
        · have hr : ((r + 1 : ℕ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.2 : ℝ)]
        · have hr : (k.2 : ℝ) ≤ -((r + 1 : ℕ) : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.1 : ℝ)]
        · have hr : ((r + 1 : ℕ) : ℝ) ≤ (k.2 : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.1 : ℝ)]
      have heig : (2 * Real.pi) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 ≤ gffEig m k := by
        unfold gffEig; nlinarith [sq_nonneg m, sq_nonneg (2 * Real.pi)]
      exact inv_anti₀ (by positivity) heig
    calc
      ∑ k ∈ box2D (r + 1) \ box2D r, (gffEig m k)⁻¹
        ≤ ∑ _k ∈ box2D (r + 1) \ box2D r, ((2 * Real.pi) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (8 * (r + 1 : ℕ) : ℝ) * ((2 * Real.pi) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, card_box2D_sdiff, nsmul_eq_mul]; push_cast; ring
      _ = (2 / Real.pi ^ 2) * ((r + 1 : ℕ) : ℝ)⁻¹ := by
          have hrpos : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hrpos, hpi]; norm_num
  have htel : gffVar m N ≤ (m ^ 2)⁻¹ + (2 / Real.pi ^ 2) * ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := by
    induction N with
    | zero =>
      have hbox0 : box2D 0 = {(0, 0)} := by ext ⟨a, b⟩; simp [box2D]
      simp [gffVar, hbox0, gffEig]
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      linarith [ih, hshell k]
  calc
    gffVar m N ≤ (m ^ 2)⁻¹ + (2 / Real.pi ^ 2) * ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := htel
    _ ≤ (m ^ 2)⁻¹ + (2 / Real.pi ^ 2) * (1 + Real.log (N + 1 : ℝ)) := by
        gcongr; exact harmonic_le_one_add_log N

/-- **Exact logarithmic UV lower bound:**
`(8 / (2 (2π)² + m²)) * log (N + 1) ≤ gffVar m N` for all `N : ℕ`. -/
theorem gffVar_ge_log (m : ℝ) (hm : 0 < m) (N : ℕ) :
    (8 / (2 * (2 * Real.pi) ^ 2 + m ^ 2)) * Real.log (N + 1 : ℝ) ≤ gffVar m N := by
  have hshell : ∀ r : ℕ,
      (8 / (2 * (2 * Real.pi) ^ 2 + m ^ 2)) * ((r + 1 : ℕ) : ℝ)⁻¹ ≤
        gffVar m (r + 1) - gffVar m r := by
    intro r
    unfold gffVar
    rw [← Finset.sum_sdiff (box2D_mono (Nat.le_succ r)), add_sub_cancel_right]
    have hterm : ∀ k ∈ box2D (r + 1) \ box2D r,
        ((2 * (2 * Real.pi) ^ 2 + m ^ 2) * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (gffEig m k)⁻¹ := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk
      have h1 : |(k.1 : ℝ)| ≤ ((r + 1 : ℕ) : ℝ) := by
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      have h2 : |(k.2 : ℝ)| ≤ ((r + 1 : ℕ) : ℝ) := by
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      have h1sq : (k.1 : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (k.1 : ℝ), sq_abs (k.1 : ℝ)]
      have h2sq : (k.2 : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (k.2 : ℝ), sq_abs (k.2 : ℝ)]
      have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        nlinarith
      have heig : gffEig m k ≤ (2 * (2 * Real.pi) ^ 2 + m ^ 2) * ((r + 1 : ℕ) : ℝ) ^ 2 := by
        unfold gffEig; nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg m]
      exact inv_anti₀ (gffEig_pos hm k) heig
    calc
      (8 / (2 * (2 * Real.pi) ^ 2 + m ^ 2)) * ((r + 1 : ℕ) : ℝ)⁻¹
        = (8 * (r + 1 : ℕ) : ℝ) * ((2 * (2 * Real.pi) ^ 2 + m ^ 2) * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          have hrpos : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hden : (2 * (2 * Real.pi) ^ 2 + m ^ 2) ≠ 0 := by positivity
          field_simp [hrpos, hden]
      _ = ∑ _k ∈ box2D (r + 1) \ box2D r,
            ((2 * (2 * Real.pi) ^ 2 + m ^ 2) * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, card_box2D_sdiff, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ k ∈ box2D (r + 1) \ box2D r, (gffEig m k)⁻¹ := Finset.sum_le_sum hterm
  have htel : (8 / (2 * (2 * Real.pi) ^ 2 + m ^ 2)) * ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ ≤
      gffVar m N := by
    induction N with
    | zero => simp [(gffVar_pos hm 0).le]
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      linarith [ih, hshell k]
  calc
    (8 / (2 * (2 * Real.pi) ^ 2 + m ^ 2)) * Real.log (N + 1 : ℝ)
      ≤ (8 / (2 * (2 * Real.pi) ^ 2 + m ^ 2)) * ∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹ := by
        gcongr; exact log_le_harmonic N
    _ ≤ gffVar m N := htel

end

end EverythingIsALie.Bridge.Phi42D
