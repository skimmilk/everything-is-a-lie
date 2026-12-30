/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterStein
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Covariance Interpolation Fundamental Theorem of Calculus

Proves `gaussianMeasureOfCov_interp_ftc`: for ANY real PSD covariance matrices `C₀, C₁` on a
finite type `ι` (including degenerate/singular matrices) and any `F ∈ C²` with polynomially bounded
`F`, `∂_i F`, and `∂_i ∂_j F`,

`∫ F ∂μ_{C₁} - ∫ F ∂μ_{C₀} = ∫ t in 0..1, (1/2) * ∑ i, ∑ j, (C₁ i j - C₀ i j) * ∫ ∂_i ∂_j F ∂μ_{C(t)}`,

via the coupling `Z(t) = √(1 - t) • X + √t • Y` (`X ~ μ_{C₀}`, `Y ~ μ_{C₁}` independent) and
`gaussianMeasureOfCov_stein_ibp`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Clamping map `[0, 1]` ensuring `interpCov` is PSD for every `t : ℝ`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _
theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem clamp01_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_right ht1, max_eq_right ht0]

/-- Linearly interpolated PSD covariance matrix `(1 - t) C₀ + t C₁` (clamped to `[0, 1]`). -/
def interpCov {ι : Type*} (C₀ C₁ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (1 - clamp01 t) • C₀ + clamp01 t • C₁

theorem interpCov_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₀ C₁ : Matrix ι ι ℝ} (h₀ : C₀.PosSemidef) (h₁ : C₁.PosSemidef) (t : ℝ) :
    (interpCov C₀ C₁ t).PosSemidef :=
  (h₀.smul (sub_nonneg.mpr (clamp01_le_one t))).add (h₁.smul (clamp01_nonneg t))

theorem interpCov_zero {ι : Type*} (C₀ C₁ : Matrix ι ι ℝ) : interpCov C₀ C₁ 0 = C₀ := by
  simp [interpCov, clamp01]

theorem interpCov_one {ι : Type*} (C₀ C₁ : Matrix ι ι ℝ) : interpCov C₀ C₁ 1 = C₁ := by
  simp [interpCov, clamp01]

private lemma integrable_polyWeight_sum_pow_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₀ C₁ : Matrix ι ι ℝ} (h₀ : C₀.PosSemidef) (h₁ : C₁.PosSemidef) (d : ℕ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (polyWeight p.1 + polyWeight p.2) ^ d)
      ((gaussianMeasureOfCov C₀ h₀).prod (gaussianMeasureOfCov C₁ h₁)) := by
  have h1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => polyWeight p.1 ^ d)
      ((gaussianMeasureOfCov C₀ h₀).prod (gaussianMeasureOfCov C₁ h₁)) :=
    (integrable_polyWeight_pow_gaussianMeasureOfCov C₀ h₀ d).comp_fst _
  have h2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => polyWeight p.2 ^ d)
      ((gaussianMeasureOfCov C₀ h₀).prod (gaussianMeasureOfCov C₁ h₁)) :=
    (integrable_polyWeight_pow_gaussianMeasureOfCov C₁ h₁ d).comp_snd _
  refine ((h1.add h2).const_mul ((2 : ℝ) ^ d)).mono'
    ((continuous_polyWeight.comp continuous_fst |>.add (continuous_polyWeight.comp continuous_snd)).pow d).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hw1 := (polyWeight_pos p.1).le
  have hw2 := (polyWeight_pos p.2).le
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) d)]
  have hml := le_max_left (polyWeight p.1) (polyWeight p.2)
  have hmr := le_max_right (polyWeight p.1) (polyWeight p.2)
  have hle : (polyWeight p.1 + polyWeight p.2) ^ d ≤ (2 * max (polyWeight p.1) (polyWeight p.2)) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith) d
  rw [mul_pow] at hle
  have hm : (max (polyWeight p.1) (polyWeight p.2)) ^ d ≤ polyWeight p.1 ^ d + polyWeight p.2 ^ d := by
    rcases le_total (polyWeight p.1) (polyWeight p.2) with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hw1 d]
    · rw [max_eq_left h]; linarith [pow_nonneg hw2 d]
  exact hle.trans (mul_le_mul_of_nonneg_left hm (by positivity))

private lemma continuous_interp_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₀ C₁ : Matrix ι ι ℝ} (h₀ : C₀.PosSemidef) (h₁ : C₁.PosSemidef)
    {G : (ι → ℝ) → ℝ} (hGc : Continuous G) (hGb : HasPolyBound G) :
    Continuous (fun t : ℝ => ∫ φ, G φ ∂gaussianMeasureOfCov (interpCov C₀ C₁ t) (interpCov_posSemidef h₀ h₁ t)) := by
  let μ := (gaussianMeasureOfCov C₀ h₀).prod (gaussianMeasureOfCov C₁ h₁)
  have hrep : (fun t : ℝ => ∫ φ, G φ ∂gaussianMeasureOfCov (interpCov C₀ C₁ t) (interpCov_posSemidef h₀ h₁ t)) =
      fun t : ℝ => ∫ p, G (Real.sqrt (1 - clamp01 t) • p.1 + Real.sqrt (clamp01 t) • p.2) ∂μ := funext fun t => by
    have hlc := gaussianMeasureOfCov_linComb h₀ h₁ (Real.sqrt (1 - clamp01 t)) (Real.sqrt (clamp01 t))
    have hcov : (Real.sqrt (1 - clamp01 t)) ^ 2 • C₀ + (Real.sqrt (clamp01 t)) ^ 2 • C₁ = interpCov C₀ C₁ t := by
      rw [Real.sq_sqrt (sub_nonneg.mpr (clamp01_le_one t)), Real.sq_sqrt (clamp01_nonneg t)]; rfl
    have hpsd := (h₀.smul (sq_nonneg (Real.sqrt (1 - clamp01 t)))).add (h₁.smul (sq_nonneg (Real.sqrt (clamp01 t))))
    rw [← gaussianMeasureOfCov_congr hpsd (interpCov_posSemidef h₀ h₁ t) hcov, ← hlc,
      integral_map (by fun_prop : Continuous _).measurable.aemeasurable hGc.aestronglyMeasurable]
  rw [hrep]
  rcases hGb with ⟨K, hK, d, hbd⟩
  have hcont_lin : ∀ t : ℝ, Continuous (fun p : (ι → ℝ) × (ι → ℝ) =>
      Real.sqrt (1 - clamp01 t) • p.1 + Real.sqrt (clamp01 t) • p.2) := fun t => by fun_prop
  refine MeasureTheory.continuous_of_dominated
    (bound := fun p : (ι → ℝ) × (ι → ℝ) => K * (polyWeight p.1 + polyWeight p.2) ^ d)
    (fun t => (hGc.comp (hcont_lin t)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun p => ?_)
    ((integrable_polyWeight_sum_pow_prod h₀ h₁ d).const_mul K)
    (Eventually.of_forall fun p => hGc.comp (by
      have hc1 : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
      exact ((Real.continuous_sqrt.comp (continuous_const.sub hc1)).smul continuous_const).add
        ((Real.continuous_sqrt.comp hc1).smul continuous_const)))
  rw [Real.norm_eq_abs]
  have hpw := polyWeight_linComb_le (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (by linarith [clamp01_nonneg t] : 1 - clamp01 t ≤ 1))
    (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (clamp01_le_one t)) p.1 p.2
  exact (hbd _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (polyWeight_pos _).le hpw d) hK)

private lemma interp_prod_stein_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₀ C₁ : Matrix ι ι ℝ} (h₀ : C₀.PosSemidef) (h₁ : C₁.PosSemidef)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF1b : ∀ i : ι, HasPolyBound (coordDeriv i F))
    (hF2b : ∀ i j : ι, HasPolyBound (coordDeriv i (coordDeriv j F)))
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1) :
    let a : ℝ := Real.sqrt (1 - t₀)
    let b : ℝ := Real.sqrt t₀
    ∫ p : (ι → ℝ) × (ι → ℝ),
        (∑ i : ι, (-(2 * a)⁻¹ * p.1 i + (2 * b)⁻¹ * p.2 i) * coordDeriv i F (a • p.1 + b • p.2))
        ∂((gaussianMeasureOfCov C₀ h₀).prod (gaussianMeasureOfCov C₁ h₁)) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (C₁ i j - C₀ i j) *
        ∫ φ, coordDeriv i (coordDeriv j F) φ
          ∂gaussianMeasureOfCov (interpCov C₀ C₁ t₀) (interpCov_posSemidef h₀ h₁ t₀) := by
  intro a b
  let μ := (gaussianMeasureOfCov C₀ h₀).prod (gaussianMeasureOfCov C₁ h₁)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr ht₀0
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hb1 : b ≤ 1 := Real.sqrt_le_one.mpr ht₀1.le
  have hcl0 : clamp01 t₀ = t₀ := clamp01_eq_self ht₀0.le ht₀1.le
  have hcov : a ^ 2 • C₀ + b ^ 2 • C₁ = interpCov C₀ C₁ t₀ := by
    dsimp only [a, b, interpCov]; rw [hcl0, Real.sq_sqrt (by linarith), Real.sq_sqrt ht₀0.le]
  have hlin_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => a • p.1 + b • p.2) := by fun_prop
  have hI_term1 : ∀ i : ι, Integrable (fun p : (ι → ℝ) × (ι → ℝ) => p.1 i * coordDeriv i F (a • p.1 + b • p.2)) μ := fun i => by
    rcases hF1b i with ⟨Ki, hKi, di, hKibd⟩
    refine ((integrable_polyWeight_sum_pow_prod h₀ h₁ (di + 1)).const_mul Ki).mono'
      (((continuous_apply i).comp continuous_fst).mul
        ((contDiff_coordDeriv (n := 1) hF i).continuous.comp hlin_cont)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have hpw := polyWeight_linComb_le ha_pos.le ha1 hb_pos.le hb1 p.1 p.2
    have h1 : |p.1 i| ≤ polyWeight p.1 + polyWeight p.2 := by
      have hle : |p.1 i| ≤ ∑ k : ι, |p.1 k| :=
        Finset.single_le_sum (f := fun k => |p.1 k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      have hnn : 0 ≤ ∑ k : ι, |p.2 k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      unfold polyWeight; linarith
    have hsum_nn : 0 ≤ polyWeight p.1 + polyWeight p.2 := by linarith [polyWeight_pos p.1, polyWeight_pos p.2]
    rw [Real.norm_eq_abs, abs_mul, pow_succ]
    calc |p.1 i| * |coordDeriv i F (a • p.1 + b • p.2)|
        ≤ (polyWeight p.1 + polyWeight p.2) * (Ki * (polyWeight p.1 + polyWeight p.2) ^ di) :=
          mul_le_mul h1 ((hKibd _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (polyWeight_pos _).le hpw di) hKi)) (abs_nonneg _) hsum_nn
      _ = Ki * ((polyWeight p.1 + polyWeight p.2) ^ di * (polyWeight p.1 + polyWeight p.2)) := by ring
  have hI_term2 : ∀ i : ι, Integrable (fun p : (ι → ℝ) × (ι → ℝ) => p.2 i * coordDeriv i F (a • p.1 + b • p.2)) μ := fun i => by
    rcases hF1b i with ⟨Ki, hKi, di, hKibd⟩
    refine ((integrable_polyWeight_sum_pow_prod h₀ h₁ (di + 1)).const_mul Ki).mono'
      (((continuous_apply i).comp continuous_snd).mul
        ((contDiff_coordDeriv (n := 1) hF i).continuous.comp hlin_cont)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have hpw := polyWeight_linComb_le ha_pos.le ha1 hb_pos.le hb1 p.1 p.2
    have h1 : |p.2 i| ≤ polyWeight p.1 + polyWeight p.2 := by
      have hle : |p.2 i| ≤ ∑ k : ι, |p.2 k| :=
        Finset.single_le_sum (f := fun k => |p.2 k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      have hnn : 0 ≤ ∑ k : ι, |p.1 k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      unfold polyWeight; linarith
    have hsum_nn : 0 ≤ polyWeight p.1 + polyWeight p.2 := by linarith [polyWeight_pos p.1, polyWeight_pos p.2]
    rw [Real.norm_eq_abs, abs_mul, pow_succ]
    calc |p.2 i| * |coordDeriv i F (a • p.1 + b • p.2)|
        ≤ (polyWeight p.1 + polyWeight p.2) * (Ki * (polyWeight p.1 + polyWeight p.2) ^ di) :=
          mul_le_mul h1 ((hKibd _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (polyWeight_pos _).le hpw di) hKi)) (abs_nonneg _) hsum_nn
      _ = Ki * ((polyWeight p.1 + polyWeight p.2) ^ di * (polyWeight p.1 + polyWeight p.2)) := by ring
  have hpsd_ab : (a ^ 2 • C₀ + b ^ 2 • C₁).PosSemidef :=
    (h₀.smul (sq_nonneg a)).add (h₁.smul (sq_nonneg b))
  have hI_2nd : ∀ i j : ι, Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      coordDeriv j (coordDeriv i F) (a • p.1 + b • p.2)) μ := fun i j => by
    have hlc := gaussianMeasureOfCov_linComb h₀ h₁ a b
    have h2c : Continuous (coordDeriv j (coordDeriv i F)) :=
      (contDiff_coordDeriv (n := 0) (contDiff_coordDeriv (n := 1) hF i) j).continuous
    have hI := (hF2b j i).integrable h2c (interpCov C₀ C₁ t₀) (interpCov_posSemidef h₀ h₁ t₀)
    rw [← gaussianMeasureOfCov_congr hpsd_ab (interpCov_posSemidef h₀ h₁ t₀) hcov, ← hlc,
      integrable_map_measure h2c.aestronglyMeasurable hlin_cont.measurable.aemeasurable] at hI
    exact hI
  have hpush_2nd : ∀ i j : ι,
      ∫ p, coordDeriv j (coordDeriv i F) (a • p.1 + b • p.2) ∂μ =
        ∫ φ, coordDeriv j (coordDeriv i F) φ
          ∂gaussianMeasureOfCov (interpCov C₀ C₁ t₀) (interpCov_posSemidef h₀ h₁ t₀) := fun i j => by
    have hlc := gaussianMeasureOfCov_linComb h₀ h₁ a b
    have h2c : Continuous (coordDeriv j (coordDeriv i F)) :=
      (contDiff_coordDeriv (n := 0) (contDiff_coordDeriv (n := 1) hF i) j).continuous
    rw [← gaussianMeasureOfCov_congr hpsd_ab (interpCov_posSemidef h₀ h₁ t₀) hcov, ← hlc,
      integral_map hlin_cont.measurable.aemeasurable h2c.aestronglyMeasurable]
  have hE1 : ∀ i : ι, ∫ p, p.1 i * coordDeriv i F (a • p.1 + b • p.2) ∂μ =
      a * ∑ j : ι, C₀ i j * ∫ φ, coordDeriv j (coordDeriv i F) φ
        ∂gaussianMeasureOfCov (interpCov C₀ C₁ t₀) (interpCov_posSemidef h₀ h₁ t₀) := fun i => by
    rw [integral_prod_symm _ (hI_term1 i)]
    have hslice : ∀ y : ι → ℝ, ∫ x, x i * coordDeriv i F (a • x + b • y) ∂gaussianMeasureOfCov C₀ h₀ =
        ∑ j : ι, (a * C₀ i j) * ∫ x, coordDeriv j (coordDeriv i F) (a • x + b • y) ∂gaussianMeasureOfCov C₀ h₀ := fun y => by
      have hF1 : ContDiff ℝ 1 (coordDeriv i F) := contDiff_coordDeriv (n := 1) hF i
      have hcomp : ContDiff ℝ 1 (fun x : ι → ℝ => coordDeriv i F (a • x + b • y)) :=
        hF1.comp (by fun_prop : ContDiff ℝ 1 fun x : ι → ℝ => a • x + b • y)
      have hder_eq : ∀ j : ι, coordDeriv j (fun x : ι → ℝ => coordDeriv i F (a • x + b • y)) =
          fun x => a * coordDeriv j (coordDeriv i F) (a • x + b • y) := fun j =>
        funext fun x => coordDeriv_comp_smul_add (hF1.differentiable (by decide)) a (b • y) j x
      rw [gaussianMeasureOfCov_stein_ibp C₀ h₀ hcomp ((hF1b i).comp_smul_add a (b • y))
        (fun j => by rw [hder_eq j]; exact ((hF2b j i).comp_smul_add a (b • y)).const_mul a) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hder_eq j, integral_const_mul]; ring
    simp_rw [hslice]
    rw [integral_finsetSum Finset.univ fun j _ =>
      ((hI_2nd i j).integral_prod_right).const_mul (a * C₀ i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← integral_prod_symm _ (hI_2nd i j), hpush_2nd i j]; ring
  have hE2 : ∀ i : ι, ∫ p, p.2 i * coordDeriv i F (a • p.1 + b • p.2) ∂μ =
      b * ∑ j : ι, C₁ i j * ∫ φ, coordDeriv j (coordDeriv i F) φ
        ∂gaussianMeasureOfCov (interpCov C₀ C₁ t₀) (interpCov_posSemidef h₀ h₁ t₀) := fun i => by
    rw [integral_prod _ (hI_term2 i)]
    have hslice : ∀ x : ι → ℝ, ∫ y, y i * coordDeriv i F (a • x + b • y) ∂gaussianMeasureOfCov C₁ h₁ =
        ∑ j : ι, (b * C₁ i j) * ∫ y, coordDeriv j (coordDeriv i F) (a • x + b • y) ∂gaussianMeasureOfCov C₁ h₁ := fun x => by
      have hF1 : ContDiff ℝ 1 (coordDeriv i F) := contDiff_coordDeriv (n := 1) hF i
      have hcomp : ContDiff ℝ 1 (fun y : ι → ℝ => coordDeriv i F (b • y + a • x)) :=
        hF1.comp (by fun_prop : ContDiff ℝ 1 fun y : ι → ℝ => b • y + a • x)
      have hder_eq : ∀ j : ι, coordDeriv j (fun y : ι → ℝ => coordDeriv i F (b • y + a • x)) =
          fun y => b * coordDeriv j (coordDeriv i F) (b • y + a • x) := fun j =>
        funext fun y => coordDeriv_comp_smul_add (hF1.differentiable (by decide)) b (a • x) j y
      have hEqL : ∫ y, y i * coordDeriv i F (a • x + b • y) ∂gaussianMeasureOfCov C₁ h₁ =
          ∫ y, y i * coordDeriv i F (b • y + a • x) ∂gaussianMeasureOfCov C₁ h₁ :=
        integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [add_comm])
      rw [hEqL, gaussianMeasureOfCov_stein_ibp C₁ h₁ hcomp ((hF1b i).comp_smul_add b (a • x))
        (fun j => by rw [hder_eq j]; exact ((hF2b j i).comp_smul_add b (a • x)).const_mul b) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hder_eq j, integral_const_mul]
      have hEqInt : ∫ y, coordDeriv j (coordDeriv i F) (b • y + a • x) ∂gaussianMeasureOfCov C₁ h₁ =
          ∫ y, coordDeriv j (coordDeriv i F) (a • x + b • y) ∂gaussianMeasureOfCov C₁ h₁ :=
        integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [add_comm])
      rw [hEqInt]; ring
    simp_rw [hslice]
    rw [integral_finsetSum Finset.univ fun j _ =>
      ((hI_2nd i j).integral_prod_left).const_mul (b * C₁ i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← integral_prod _ (hI_2nd i j), hpush_2nd i j]; ring
  have hrew : (fun p : (ι → ℝ) × (ι → ℝ) =>
      ∑ i : ι, (-(2 * a)⁻¹ * p.1 i + (2 * b)⁻¹ * p.2 i) * coordDeriv i F (a • p.1 + b • p.2)) =
      fun p => ∑ i : ι, ((-(2 * a)⁻¹) * (p.1 i * coordDeriv i F (a • p.1 + b • p.2)) +
        ((2 * b)⁻¹) * (p.2 i * coordDeriv i F (a • p.1 + b • p.2))) := funext fun p =>
    Finset.sum_congr rfl fun i _ => by ring
  change ∫ p, (∑ i : ι, (-(2 * a)⁻¹ * p.1 i + (2 * b)⁻¹ * p.2 i) * coordDeriv i F (a • p.1 + b • p.2)) ∂μ = _
  rw [hrew, integral_finsetSum (f := fun i (p : (ι → ℝ) × (ι → ℝ)) =>
      (-(2 * a)⁻¹) * (p.1 i * coordDeriv i F (a • p.1 + b • p.2)) +
        ((2 * b)⁻¹) * (p.2 i * coordDeriv i F (a • p.1 + b • p.2))) Finset.univ fun i _ =>
    ((hI_term1 i).const_mul (-(2 * a)⁻¹)).add ((hI_term2 i).const_mul ((2 * b)⁻¹))]
  have hsum_i : ∀ i : ι,
      ∫ p, ((-(2 * a)⁻¹) * (p.1 i * coordDeriv i F (a • p.1 + b • p.2)) +
          ((2 * b)⁻¹) * (p.2 i * coordDeriv i F (a • p.1 + b • p.2))) ∂μ =
        (1 / 2 : ℝ) * ∑ j : ι, (C₁ i j - C₀ i j) *
          ∫ φ, coordDeriv j (coordDeriv i F) φ
            ∂gaussianMeasureOfCov (interpCov C₀ C₁ t₀) (interpCov_posSemidef h₀ h₁ t₀) := fun i => by
    rw [integral_add (f := fun (p : (ι → ℝ) × (ι → ℝ)) => -(2 * a)⁻¹ * (p.1 i * coordDeriv i F (a • p.1 + b • p.2)))
        (g := fun (p : (ι → ℝ) × (ι → ℝ)) => (2 * b)⁻¹ * (p.2 i * coordDeriv i F (a • p.1 + b • p.2)))
        ((hI_term1 i).const_mul _) ((hI_term2 i).const_mul _),
      integral_const_mul, integral_const_mul, hE1 i, hE2 i]
    have ha_c : -(2 * a)⁻¹ * a = -(1 / 2 : ℝ) := by field_simp [ha_pos.ne']
    have hb_c : (2 * b)⁻¹ * b = (1 / 2 : ℝ) := by field_simp [hb_pos.ne']
    rw [← mul_assoc, ha_c, ← mul_assoc, hb_c, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsum_i, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  have hC0_sym : ∀ i j, C₀ j i = C₀ i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h₀.isHermitian.eq i) j
  have hC1_sym : ∀ i j, C₁ j i = C₁ i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h₁.isHermitian.eq i) j
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hC0_sym, hC1_sym]

/-- **Gaussian Covariance Interpolation FTC (`gaussianMeasureOfCov_interp_ftc`):**
for ANY PSD matrices `C₀, C₁` on `ι` and ANY `F ∈ C²` with polynomially bounded `F`, `∂_i F`,
and `∂_i ∂_j F`:
`∫ F ∂μ_{C₁} - ∫ F ∂μ_{C₀} = ∫ t in 0..1, (1/2) * ∑ i, ∑ j, (C₁ i j - C₀ i j) * ∫ ∂_i ∂_j F ∂μ_{C(t)}`. -/
theorem gaussianMeasureOfCov_interp_ftc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₀ C₁ : Matrix ι ι ℝ} (h₀ : C₀.PosSemidef) (h₁ : C₁.PosSemidef)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (hFb : HasPolyBound F)
    (hF1b : ∀ i : ι, HasPolyBound (coordDeriv i F))
    (hF2b : ∀ i j : ι, HasPolyBound (coordDeriv i (coordDeriv j F))) :
    ∫ φ, F φ ∂gaussianMeasureOfCov C₁ h₁ - ∫ φ, F φ ∂gaussianMeasureOfCov C₀ h₀ =
      ∫ t in (0 : ℝ)..(1 : ℝ), (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (C₁ i j - C₀ i j) *
        ∫ φ, coordDeriv i (coordDeriv j F) φ
          ∂gaussianMeasureOfCov (interpCov C₀ C₁ t) (interpCov_posSemidef h₀ h₁ t) := by
  let g : ℝ → ℝ := fun t =>
    ∫ φ, F φ ∂gaussianMeasureOfCov (interpCov C₀ C₁ t) (interpCov_posSemidef h₀ h₁ t)
  let g' : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (C₁ i j - C₀ i j) *
    ∫ φ, coordDeriv i (coordDeriv j F) φ
      ∂gaussianMeasureOfCov (interpCov C₀ C₁ t) (interpCov_posSemidef h₀ h₁ t)
  have hg_cont : Continuous g := continuous_interp_expect h₀ h₁ hF.continuous hFb
  have hg'_cont : Continuous g' := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => continuous_const.mul ?_)
    have h2c : Continuous (coordDeriv i (coordDeriv j F)) :=
      (contDiff_coordDeriv (n := 0) (contDiff_coordDeriv (n := 1) hF j) i).continuous
    exact continuous_interp_expect h₀ h₁ h2c (hF2b i j)
  have hg_deriv : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t₀) t₀ := by
    intro t₀ ⟨ht₀0, ht₀1⟩
    let μ := (gaussianMeasureOfCov C₀ h₀).prod (gaussianMeasureOfCov C₁ h₁)
    let δ : ℝ := min (t₀ / 2) ((1 - t₀) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    let s : Set ℝ := Metric.ball t₀ δ
    have hs_mem : s ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
    have hs_sub : ∀ t ∈ s, δ ≤ t ∧ t ≤ 1 - δ := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h1 : |t - t₀| < t₀ / 2 := lt_of_lt_of_le ht (min_le_left _ _)
      have h2 : |t - t₀| < (1 - t₀) / 2 := lt_of_lt_of_le ht (min_le_right _ _)
      rw [abs_lt] at h1 h2
      constructor
      · exact le_trans (min_le_left _ _) (by linarith)
      · have : δ ≤ (1 - t₀) / 2 := min_le_right _ _; linarith
    let Z : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) :=
      fun t p => Real.sqrt (1 - clamp01 t) • p.1 + Real.sqrt (clamp01 t) • p.2
    let H : ℝ → (ι → ℝ) × (ι → ℝ) → ℝ := fun t p => F (Z t p)
    let H' : ℝ → (ι → ℝ) × (ι → ℝ) → ℝ := fun t p =>
      ∑ i : ι, (-(2 * Real.sqrt (1 - t))⁻¹ * p.1 i + (2 * Real.sqrt t)⁻¹ * p.2 i) *
        coordDeriv i F (Z t p)
    have hZ_cont : ∀ t : ℝ, Continuous (Z t) := fun t => by unfold Z; fun_prop
    have hg_eq : g = fun t => ∫ p, H t p ∂μ := funext fun t => by
      have hlc := gaussianMeasureOfCov_linComb h₀ h₁ (Real.sqrt (1 - clamp01 t)) (Real.sqrt (clamp01 t))
      have hcov : (Real.sqrt (1 - clamp01 t)) ^ 2 • C₀ + (Real.sqrt (clamp01 t)) ^ 2 • C₁ = interpCov C₀ C₁ t := by
        rw [Real.sq_sqrt (sub_nonneg.mpr (clamp01_le_one t)), Real.sq_sqrt (clamp01_nonneg t)]; rfl
      have hpsd := (h₀.smul (sq_nonneg (Real.sqrt (1 - clamp01 t)))).add (h₁.smul (sq_nonneg (Real.sqrt (clamp01 t))))
      dsimp only [g, H, Z]
      rw [← gaussianMeasureOfCov_congr hpsd (interpCov_posSemidef h₀ h₁ t) hcov, ← hlc,
        integral_map (hZ_cont t).measurable.aemeasurable hF.continuous.aestronglyMeasurable]
    have h1_unif : ∃ K ≥ 0, ∃ d : ℕ, ∀ i : ι, ∀ φ : ι → ℝ, |coordDeriv i F φ| ≤ K * polyWeight φ ^ d := by
      choose Ci hCi di hbdi using hF1b
      let K : ℝ := ∑ i : ι, Ci i
      let d : ℕ := Finset.univ.sup di
      refine ⟨K, Finset.sum_nonneg fun i _ => hCi i, d, fun i φ => (hbdi i φ).trans ?_⟩
      exact mul_le_mul (Finset.single_le_sum (fun j _ => hCi j) (Finset.mem_univ i))
        (pow_le_pow_right₀ (one_le_polyWeight φ) (Finset.le_sup (Finset.mem_univ i)))
        (pow_nonneg (polyWeight_pos φ).le _) (Finset.sum_nonneg fun j _ => hCi j)
    rcases h1_unif with ⟨K, hK, d, hKbd⟩
    let Mδ : ℝ := (2 * Real.sqrt δ)⁻¹
    have hMδ : 0 ≤ Mδ := by positivity
    let bound : (ι → ℝ) × (ι → ℝ) → ℝ := fun p =>
      Mδ * K * (polyWeight p.1 + polyWeight p.2) ^ (d + 1)
    have hbound_int : Integrable bound μ :=
      (integrable_polyWeight_sum_pow_prod h₀ h₁ (d + 1)).const_mul (Mδ * K)
    have hdiff_pt : ∀ p : (ι → ℝ) × (ι → ℝ), ∀ t ∈ s, HasDerivAt (H · p) (H' t p) t := fun p t ht => by
      obtain ⟨htl, htr⟩ := hs_sub t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ htl
      have h1mt_pos : 0 < 1 - t := by linarith
      have hcl : ∀ᶠ u in 𝓝 t, clamp01 u = u := by
        have hopen : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht_pos (by linarith)
        filter_upwards [hopen] with u hu
        exact clamp01_eq_self hu.1.le hu.2.le
      have hZ_eq : ∀ᶠ u in 𝓝 t, Z u p = Real.sqrt (1 - u) • p.1 + Real.sqrt u • p.2 :=
        hcl.mono fun u hu => by simp [Z, hu]
      have hd1 : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u)) (-(2 * Real.sqrt (1 - t))⁻¹) t := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
          rw [zero_sub] at h1; exact h1
        exact ((Real.hasDerivAt_sqrt h1mt_pos.ne').comp t hsub).congr_deriv (by ring)
      have hd2 : HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t :=
        (Real.hasDerivAt_sqrt ht_pos.ne').congr_deriv (by ring)
      have hZd : HasDerivAt (fun u => Z u p) ((-(2 * Real.sqrt (1 - t))⁻¹) • p.1 + ((2 * Real.sqrt t)⁻¹) • p.2) t :=
        ((hd1.smul_const p.1).add (hd2.smul_const p.2)).congr_of_eventuallyEq hZ_eq
      have hFd := (hF.differentiable (by decide) (Z t p)).hasFDerivAt.comp_hasDerivAt t hZd
      refine hFd.congr_deriv ?_
      rw [fderiv_apply_eq_sum_coordDeriv]
      exact Finset.sum_congr rfl fun i _ => rfl
    have hbd_pt : ∀ p : (ι → ℝ) × (ι → ℝ), ∀ t ∈ s, ‖H' t p‖ ≤ bound p := fun p t ht => by
      obtain ⟨htl, htr⟩ := hs_sub t ht
      have hsq1 : Real.sqrt δ ≤ Real.sqrt (1 - t) := Real.sqrt_le_sqrt (by linarith)
      have hsq2 : Real.sqrt δ ≤ Real.sqrt t := Real.sqrt_le_sqrt htl
      have hinv1 : (2 * Real.sqrt (1 - t))⁻¹ ≤ Mδ := inv_anti₀ (by positivity) (by linarith)
      have hinv2 : (2 * Real.sqrt t)⁻¹ ≤ Mδ := inv_anti₀ (by positivity) (by linarith)
      have hpw := polyWeight_linComb_le (Real.sqrt_nonneg _)
        (Real.sqrt_le_one.mpr (by linarith [clamp01_nonneg t] : 1 - clamp01 t ≤ 1))
        (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (clamp01_le_one t)) p.1 p.2
      have hsum_nn : 0 ≤ polyWeight p.1 + polyWeight p.2 := by linarith [polyWeight_pos p.1, polyWeight_pos p.2]
      rw [Real.norm_eq_abs]
      calc |H' t p| ≤ ∑ i : ι, |(-(2 * Real.sqrt (1 - t))⁻¹ * p.1 i + (2 * Real.sqrt t)⁻¹ * p.2 i) * coordDeriv i F (Z t p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, (Mδ * (|p.1 i| + |p.2 i|)) * (K * (polyWeight p.1 + polyWeight p.2) ^ d) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            refine mul_le_mul ?_ ((hKbd i _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (polyWeight_pos _).le hpw d) hK)) (abs_nonneg _)
              (mul_nonneg hMδ (add_nonneg (abs_nonneg _) (abs_nonneg _)))
            calc |-(2 * Real.sqrt (1 - t))⁻¹ * p.1 i + (2 * Real.sqrt t)⁻¹ * p.2 i|
                ≤ |-(2 * Real.sqrt (1 - t))⁻¹ * p.1 i| + |(2 * Real.sqrt t)⁻¹ * p.2 i| := abs_add_le _ _
              _ = (2 * Real.sqrt (1 - t))⁻¹ * |p.1 i| + (2 * Real.sqrt t)⁻¹ * |p.2 i| := by
                  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.sqrt (1 - t))⁻¹),
                    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.sqrt t)⁻¹)]
              _ ≤ Mδ * |p.1 i| + Mδ * |p.2 i| :=
                  add_le_add (mul_le_mul_of_nonneg_right hinv1 (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right hinv2 (abs_nonneg _))
              _ = Mδ * (|p.1 i| + |p.2 i|) := by ring
        _ = Mδ * (∑ i : ι, |p.1 i| + ∑ i : ι, |p.2 i|) * (K * (polyWeight p.1 + polyWeight p.2) ^ d) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ Mδ * (polyWeight p.1 + polyWeight p.2) * (K * (polyWeight p.1 + polyWeight p.2) ^ d) := by
            have hle : ∑ i : ι, |p.1 i| + ∑ i : ι, |p.2 i| ≤ polyWeight p.1 + polyWeight p.2 := by
              unfold polyWeight; linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hMδ)
              (mul_nonneg hK (pow_nonneg hsum_nn d))
        _ = bound p := by dsimp only [bound]; rw [pow_succ]; ring
    have hH_int : Integrable (H t₀) μ := by
      have hlc := gaussianMeasureOfCov_linComb h₀ h₁ (Real.sqrt (1 - clamp01 t₀)) (Real.sqrt (clamp01 t₀))
      have hcov : (Real.sqrt (1 - clamp01 t₀)) ^ 2 • C₀ + (Real.sqrt (clamp01 t₀)) ^ 2 • C₁ = interpCov C₀ C₁ t₀ := by
        rw [Real.sq_sqrt (sub_nonneg.mpr (clamp01_le_one t₀)), Real.sq_sqrt (clamp01_nonneg t₀)]; rfl
      have hpsd := (h₀.smul (sq_nonneg (Real.sqrt (1 - clamp01 t₀)))).add (h₁.smul (sq_nonneg (Real.sqrt (clamp01 t₀))))
      have hI := hFb.integrable hF.continuous (interpCov C₀ C₁ t₀) (interpCov_posSemidef h₀ h₁ t₀)
      rw [← gaussianMeasureOfCov_congr hpsd (interpCov_posSemidef h₀ h₁ t₀) hcov, ← hlc,
        integrable_map_measure hF.continuous.aestronglyMeasurable (hZ_cont t₀).measurable.aemeasurable] at hI
      exact hI
    have hH'_meas : AEStronglyMeasurable (H' t₀) μ :=
      (continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
          (continuous_const.mul ((continuous_apply i).comp continuous_snd))).mul
          ((contDiff_coordDeriv (n := 1) hF i).continuous.comp (hZ_cont t₀))).aestronglyMeasurable
    have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
      (Eventually.of_forall fun t => (hF.continuous.comp (hZ_cont t)).aestronglyMeasurable)
      hH_int hH'_meas (Eventually.of_forall fun p t ht => hbd_pt p t ht) hbound_int
      (Eventually.of_forall fun p t ht => hdiff_pt p t ht)).2
    rw [hg_eq]
    refine hder.congr_deriv ?_
    have hcl0 : clamp01 t₀ = t₀ := clamp01_eq_self ht₀0.le ht₀1.le
    have hH'_eq : H' t₀ = fun p => ∑ i : ι,
        (-(2 * Real.sqrt (1 - t₀))⁻¹ * p.1 i + (2 * Real.sqrt t₀)⁻¹ * p.2 i) *
          coordDeriv i F (Real.sqrt (1 - t₀) • p.1 + Real.sqrt t₀ • p.2) := funext fun p => by
      simp [H', Z, hcl0]
    rw [hH'_eq]
    exact interp_prod_stein_eval h₀ h₁ hF hF1b hF2b ht₀0 ht₀1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn hg_deriv hg'_cont.continuousOn.intervalIntegrable
  have hg0 : g 0 = ∫ φ, F φ ∂gaussianMeasureOfCov C₀ h₀ := by
    dsimp only [g]; rw [gaussianMeasureOfCov_congr _ h₀ (interpCov_zero C₀ C₁)]
  have hg1 : g 1 = ∫ φ, F φ ∂gaussianMeasureOfCov C₁ h₁ := by
    dsimp only [g]; rw [gaussianMeasureOfCov_congr _ h₁ (interpCov_one C₀ C₁)]
  rw [hg1, hg0] at hftc
  exact hftc.symm

end

end SymmetryPhysics.QFT2D.Phi42D
