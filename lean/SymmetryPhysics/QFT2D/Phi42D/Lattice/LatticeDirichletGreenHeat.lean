/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 1D Lattice Heat Kernel and Sharp Logarithmic / Power-Law Green Bounds

Establishes the continuous-time 1D lattice heat kernel `latticeHeat1D`, its exact Fubini
representation of `freeLatticeGreen`, uniform `L^∞` / Gaussian / two-IBP spatial decay bounds,
and sharp logarithmic and `r^{-1/8}` bounds on `freeLatticeGreen` and `latticeWickShift`:

1. `freeLatticeGreen_eq_integral_heat1D`: `G_{δ,ℝ²}(z) = ∫_0^∞ e^{-m² t} K_{δ,t}(z₁) K_{δ,t}(z₂) dt`.
2. `abs_latticeHeat1D_le_inv`, `abs_latticeHeat1D_le_inv_sqrt`, `abs_latticeHeat1D_le_ibp`.
3. `freeLatticeGreen_zero_le_log`, `freeLatticeGreen_le_log`, `freeLatticeGreen_floor_le_rpow`,
   and `latticeWickShift_le_log_dist` (`0 ≤ δG_{δ,Ω}(x) ≤ C_m (1 + |log dist(δx, ∂Ω)|)`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. 1D Lattice Heat Kernel and Uniform Bounds -/

/-- 1D continuous-time lattice heat kernel at spacing `δ` and time `t`. -/
def latticeHeat1D (δ t : ℝ) (z : ℤ) : ℝ :=
  (2 * Real.pi * δ)⁻¹ * ∫ k in (-Real.pi)..Real.pi,
    Real.cos ((z : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2)

/-- Explicit Gaussian constant `√π / 4` for `|latticeHeat1D δ t z| ≤ c / √t`. -/
def heatGaussConst : ℝ := Real.sqrt Real.pi / 4
/-- Explicit two-IBP spatial decay constant `(π² + 1) √(π/2)` for `|(δ z)² latticeHeat1D δ t z| ≤ c √t`. -/
def heatIbpConst : ℝ := (Real.pi ^ 2 + 1) * Real.sqrt (Real.pi / 2)
theorem heatGaussConst_pos : 0 < heatGaussConst := by unfold heatGaussConst; positivity
theorem heatIbpConst_pos : 0 < heatIbpConst := by unfold heatIbpConst; positivity

theorem sin_sq_half_ge_jordan {k : ℝ} (hk : k ∈ Set.Icc (-Real.pi) Real.pi) :
    (k / Real.pi) ^ 2 ≤ Real.sin (k / 2) ^ 2 := by
  have hj := Real.mul_le_sin (abs_nonneg (k / 2)) (abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩)
  have hsin : Real.sin |k / 2| = |Real.sin (k / 2)| := by
    rcases le_or_gt 0 (k / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hk.2]))]
    · have hpos_s : 0 ≤ Real.sin (-(k / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hk.1])
      rw [Real.sin_neg, neg_nonneg] at hpos_s
      rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos hpos_s]
  rw [hsin] at hj
  have hnn : 0 ≤ 2 / Real.pi * |k / 2| := by positivity
  have hsq := sq_le_sq' (by linarith [abs_nonneg (Real.sin (k / 2))]) hj
  rw [sq_abs] at hsq
  have hlhs : (2 / Real.pi * |k / 2|) ^ 2 = (k / Real.pi) ^ 2 := by rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero]
  linarith

/-- Exact heat-kernel integral representation of `freeLatticeGreen`. -/
theorem freeLatticeGreen_eq_integral_heat1D {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) :
    freeLatticeGreen δ m z =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let I : Set ℝ := Set.Ioc (-Real.pi) Real.pi
  let μI : Measure (ℝ × ℝ) := (volume.restrict I).prod (volume.restrict I)
  have hI1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hsin0 : ∀ (t : ℝ) (n : ℤ), ∫ k in (-Real.pi)..Real.pi,
      Real.sin ((n : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2) = 0 := fun t n => by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (f := fun k => Real.sin ((n : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2))
    simp only [neg_neg] at hcomp
    have hodd : (fun k => Real.sin ((n : ℝ) * -k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (-k / 2) ^ 2)) =
        fun k => -(Real.sin ((n : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2)) := funext fun k => by
      rw [mul_neg, Real.sin_neg, neg_div, Real.sin_neg, neg_sq]; ring
    rw [hodd, intervalIntegral.integral_neg] at hcomp; linarith
  have hprod_t : ∀ t : ℝ, latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2 =
      (2 * Real.pi * δ)⁻¹ ^ 2 * ∫ k₁ in I, ∫ k₂ in I,
        Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) * Real.exp (-t * δ⁻¹ ^ 2 * latticeDisp (k₁, k₂)) := fun t => by
    unfold latticeHeat1D
    rw [show ((2 * Real.pi * δ)⁻¹ * ∫ k₁ in (-Real.pi)..Real.pi,
          Real.cos ((z.1 : ℝ) * k₁) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₁ / 2) ^ 2)) *
        ((2 * Real.pi * δ)⁻¹ * ∫ k₂ in (-Real.pi)..Real.pi,
          Real.cos ((z.2 : ℝ) * k₂) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₂ / 2) ^ 2)) =
        (2 * Real.pi * δ)⁻¹ ^ 2 * ((∫ k₁ in (-Real.pi)..Real.pi,
          Real.cos ((z.1 : ℝ) * k₁) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₁ / 2) ^ 2)) *
          (∫ k₂ in (-Real.pi)..Real.pi,
          Real.cos ((z.2 : ℝ) * k₂) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₂ / 2) ^ 2))) by ring]
    congr 1; simp_rw [I, ← intervalIntegral.integral_of_le hle]
    have hrew : ∀ k₁ : ℝ, ∫ k₂ in (-Real.pi)..Real.pi,
          Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) * Real.exp (-t * δ⁻¹ ^ 2 * latticeDisp (k₁, k₂)) =
        (Real.cos ((z.1 : ℝ) * k₁) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₁ / 2) ^ 2)) *
          (∫ k₂ in (-Real.pi)..Real.pi, Real.cos ((z.2 : ℝ) * k₂) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₂ / 2) ^ 2)) -
        (Real.sin ((z.1 : ℝ) * k₁) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₁ / 2) ^ 2)) *
          (∫ k₂ in (-Real.pi)..Real.pi, Real.sin ((z.2 : ℝ) * k₂) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₂ / 2) ^ 2)) := fun k₁ => by
      have hf : (fun k₂ => Real.cos ((z.1 : ℝ) * k₁ + (z.2 : ℝ) * k₂) * Real.exp (-t * δ⁻¹ ^ 2 * latticeDisp (k₁, k₂))) =
          fun k₂ => (Real.cos ((z.1 : ℝ) * k₁) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₁ / 2) ^ 2)) *
              (Real.cos ((z.2 : ℝ) * k₂) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₂ / 2) ^ 2)) -
            (Real.sin ((z.1 : ℝ) * k₁) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₁ / 2) ^ 2)) *
              (Real.sin ((z.2 : ℝ) * k₂) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₂ / 2) ^ 2)) := funext fun k₂ => by
        rw [Real.cos_add]; unfold latticeDisp
        rw [show Real.exp (-t * δ⁻¹ ^ 2 * (4 * (Real.sin (k₁ / 2) ^ 2 + Real.sin (k₂ / 2) ^ 2))) =
            Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₁ / 2) ^ 2) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k₂ / 2) ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring
      rw [hf, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [hrew, hsin0 t z.2, mul_zero, sub_zero, intervalIntegral.integral_mul_const]
  let F : ℝ → ℝ × ℝ → ℝ := fun t k =>
    Real.exp (-(m ^ 2) * t) * (Real.cos ((z.1 : ℝ) * k.1 + (z.2 : ℝ) * k.2) * Real.exp (-t * δ⁻¹ ^ 2 * latticeDisp k))
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi (0 : ℝ))).prod μI) := by
    have hI2 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μI :=
      (hI1.mul_prod hI1).congr (Eventually.of_forall fun _ => mul_one 1)
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).mul_prod hI2).mono'
      (by dsimp [Function.uncurry, F]; unfold latticeDisp; fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
    have ht0 : 0 < p.1 := hp
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, F]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_one]
    have he : Real.exp (-p.1 * δ⁻¹ ^ 2 * latticeDisp p.2) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [latticeDisp_nonneg p.2, mul_pos ht0 (sq_pos_of_pos (inv_pos.mpr hδ))])
    exact mul_le_of_le_one_right (Real.exp_pos _).le ((mul_le_mul (Real.abs_cos_le_one _) he (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1))
  have hrhs : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2) =
      (2 * Real.pi * δ)⁻¹ ^ 2 * ∫ t in Set.Ioi (0 : ℝ), ∫ k : ℝ × ℝ, F t k ∂μI := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [mul_assoc, hprod_t t, ← mul_assoc, mul_comm (Real.exp (-(m ^ 2) * t)), mul_assoc]; congr 1
    rw [← integral_const_mul, MeasureTheory.integral_prod (fun k : ℝ × ℝ => F t k)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun k₁ _ => ?_; rw [← integral_const_mul]
    · have hI2 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μI :=
        (hI1.mul_prod hI1).congr (Eventually.of_forall fun _ => mul_one 1)
      refine (hI2.const_mul (Real.exp (-(m ^ 2) * t) * Real.exp (|t| * δ⁻¹ ^ 2 * 8))).mono'
        (by dsimp [F]; unfold latticeDisp; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
      rw [Real.norm_eq_abs]; dsimp [F]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_one]
      have hsq1 : ∀ u : ℝ, Real.sin u ^ 2 ≤ 1 := fun u => by nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
      have hd8 : latticeDisp k ≤ 8 := by unfold latticeDisp; linarith [hsq1 (k.1 / 2), hsq1 (k.2 / 2)]
      have he : Real.exp (-t * δ⁻¹ ^ 2 * latticeDisp k) ≤ Real.exp (|t| * δ⁻¹ ^ 2 * 8) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -t * δ⁻¹ ^ 2 * latticeDisp k ≤ |t| * δ⁻¹ ^ 2 * latticeDisp k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_abs t) (sq_nonneg δ⁻¹)) (latticeDisp_nonneg k)
        have h2 : |t| * δ⁻¹ ^ 2 * latticeDisp k ≤ |t| * δ⁻¹ ^ 2 * 8 :=
          mul_le_mul_of_nonneg_left hd8 (mul_nonneg (abs_nonneg t) (sq_nonneg δ⁻¹))
        linarith
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (Real.abs_cos_le_one _) he (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)) (Real.exp_pos _).le
  rw [hrhs, integral_integral_swap hF_int]
  have hinner : ∀ k : ℝ × ℝ, ∫ t in Set.Ioi (0 : ℝ), F t k =
      δ ^ 2 * (Real.cos ((z.1 : ℝ) * k.1 + (z.2 : ℝ) * k.2) / (latticeDisp k + δ ^ 2 * m ^ 2)) := fun k => by
    have ha : 0 < m ^ 2 + δ⁻¹ ^ 2 * latticeDisp k :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (mul_nonneg (by positivity) (latticeDisp_nonneg k))
    have hrew : (fun t => F t k) = fun t => Real.cos ((z.1 : ℝ) * k.1 + (z.2 : ℝ) * k.2) *
        Real.exp (-(m ^ 2 + δ⁻¹ ^ 2 * latticeDisp k) * t) := funext fun t => by
      dsimp [F]; rw [show Real.exp (-(m ^ 2) * t) * (Real.cos ((z.1 : ℝ) * k.1 + (z.2 : ℝ) * k.2) *
          Real.exp (-t * δ⁻¹ ^ 2 * latticeDisp k)) = Real.cos ((z.1 : ℝ) * k.1 + (z.2 : ℝ) * k.2) *
          (Real.exp (-(m ^ 2) * t) * Real.exp (-t * δ⁻¹ ^ 2 * latticeDisp k)) by ring, ← Real.exp_add]; congr 2; ring
    rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul ha 0, mul_zero, Real.exp_zero, one_mul]
    have hden : δ ^ 2 * (m ^ 2 + δ⁻¹ ^ 2 * latticeDisp k) = latticeDisp k + δ ^ 2 * m ^ 2 := by field_simp [hδ.ne']; ring
    rw [div_eq_mul_inv, ← hden, mul_inv]; field_simp [hδ.ne']
  simp_rw [hinner, integral_const_mul]
  have hint_res : Integrable (fun k : ℝ × ℝ => Real.cos ((z.1 : ℝ) * k.1 + (z.2 : ℝ) * k.2) / (latticeDisp k + δ ^ 2 * m ^ 2)) μI := by
    have hI2 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μI :=
      (hI1.mul_prod hI1).congr (Eventually.of_forall fun _ => mul_one 1)
    refine (hI2.const_mul ((δ ^ 2 * m ^ 2)⁻¹)).mono'
      ((by fun_prop : Continuous _).div (by unfold latticeDisp; fun_prop)
        fun k => (add_pos_of_nonneg_of_pos (latticeDisp_nonneg k) (by positivity)).ne').aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    have hpos : 0 < latticeDisp k + δ ^ 2 * m ^ 2 := add_pos_of_nonneg_of_pos (latticeDisp_nonneg k) (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, mul_one]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hpos.le).trans
      (by rw [one_div]; exact inv_anti₀ (by positivity : 0 < δ ^ 2 * m ^ 2) (by linarith [latticeDisp_nonneg k]))
  rw [MeasureTheory.integral_prod _ hint_res]; simp_rw [I, ← intervalIntegral.integral_of_le hle]
  unfold freeLatticeGreen; field_simp [hδ.ne', Real.pi_ne_zero]

/-- Uniform UV bound `|latticeHeat1D δ t z| ≤ δ⁻¹`. -/
theorem abs_latticeHeat1D_le_inv {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (z : ℤ) :
    |latticeHeat1D δ t z| ≤ δ⁻¹ := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold latticeHeat1D; rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi * δ)⁻¹)]
  have h1 : |∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2)| ≤ 2 * Real.pi :=
    (intervalIntegral.abs_integral_le_integral_abs hle).trans
      ((intervalIntegral.integral_mono_on hle ((by fun_prop : Continuous _).abs.intervalIntegrable _ _)
        intervalIntegrable_const fun k _ => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hnn : 0 ≤ 4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2 := by positivity
          have he : Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact (mul_le_mul (Real.abs_cos_le_one _) he (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero, hδ.ne'])

/-- Uniform Gaussian bound `|latticeHeat1D δ t z| ≤ heatGaussConst / √t`. -/
theorem abs_latticeHeat1D_le_inv_sqrt {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (z : ℤ) :
    |latticeHeat1D δ t z| ≤ heatGaussConst / Real.sqrt t := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let a : ℝ := (4 / Real.pi ^ 2) * t * δ⁻¹ ^ 2
  have ha : 0 < a := by positivity
  unfold latticeHeat1D; rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi * δ)⁻¹)]
  have h1 : |∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2)| ≤
      Real.sqrt (Real.pi / a) := by
    calc |∫ k in (-Real.pi)..Real.pi, _|
        ≤ ∫ k in (-Real.pi)..Real.pi, |Real.cos ((z : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ k in (-Real.pi)..Real.pi, Real.exp (-a * k ^ 2) :=
          intervalIntegral.integral_mono_on hle ((by fun_prop : Continuous _).abs.intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) fun k hk => by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans (Real.exp_le_exp.mpr ?_)
            have hmul := mul_le_mul_of_nonneg_left (sin_sq_half_ge_jordan hk) (by positivity : 0 ≤ 4 * t * δ⁻¹ ^ 2)
            rw [div_pow] at hmul
            have heq : a * k ^ 2 = 4 * t * δ⁻¹ ^ 2 * (k ^ 2 / Real.pi ^ 2) := by dsimp [a]; ring
            linarith
      _ = ∫ k in Set.Ioc (-Real.pi) Real.pi, Real.exp (-a * k ^ 2) := intervalIntegral.integral_of_le hle
      _ ≤ ∫ k : ℝ, Real.exp (-a * k ^ 2) :=
          setIntegral_le_integral (integrable_exp_neg_mul_sq ha) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ = Real.sqrt (Real.pi / a) := integral_gaussian a
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  have hsq : Real.sqrt (Real.pi / a) = (Real.pi * δ / 2) * (Real.sqrt Real.pi / Real.sqrt t) := by
    rw [show Real.pi / a = (Real.pi * δ / 2) ^ 2 * (Real.pi / t) by dsimp [a]; field_simp [Real.pi_ne_zero, ht.ne', hδ.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div Real.pi_pos.le]
  rw [hsq]; unfold heatGaussConst; field_simp [Real.pi_ne_zero, hδ.ne', (Real.sqrt_pos.mpr ht).ne']; ring

/-- Two-IBP spatial decay bound `|(δ * z)² * latticeHeat1D δ t z| ≤ heatIbpConst * √t`. -/
theorem abs_latticeHeat1D_le_ibp {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (z : ℤ) :
    |(δ * (z : ℝ)) ^ 2 * latticeHeat1D δ t z| ≤ heatIbpConst * Real.sqrt t := by
  by_cases hz : z = 0
  · subst hz; simp only [Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, abs_zero]
    exact mul_nonneg heatIbpConst_pos.le (Real.sqrt_nonneg _)
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let c : ℝ := 2 * t * δ⁻¹ ^ 2
  let E : ℝ → ℝ := fun k => Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2)
  let E' : ℝ → ℝ := fun k => -(c * Real.sin k) * E k
  let E'' : ℝ → ℝ := fun k => ((c * Real.sin k) ^ 2 - c * Real.cos k) * E k
  have hE1 : ∀ k, HasDerivAt E (E' k) k := fun k => by
    have hsin : HasDerivAt (fun s => Real.sin (s / 2)) (Real.cos (k / 2) * (1 / 2)) k := by
      have hd : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) k := (hasDerivAt_id k).div_const 2
      simpa using hd.sin
    have harg : HasDerivAt (fun s => -4 * t * δ⁻¹ ^ 2 * Real.sin (s / 2) ^ 2) (-(c * Real.sin k)) k :=
      ((hsin.pow 2).const_mul (-4 * t * δ⁻¹ ^ 2)).congr_deriv (by
        have hds := Real.sin_two_mul (k / 2); rw [show 2 * (k / 2) = k by ring] at hds; dsimp [c]; linear_combination 2 * t * δ⁻¹ ^ 2 * hds)
    exact (harg.exp).congr_deriv (by dsimp [E, E']; ring)
  have hE2 : ∀ k, HasDerivAt E' (E'' k) k := fun k =>
    (((Real.hasDerivAt_sin k).const_mul c).neg.mul (hE1 k)).congr_deriv (by dsimp [E', E'']; ring)
  have hibp1 : (z : ℝ) * ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * E k =
      -∫ k in (-Real.pi)..Real.pi, Real.sin ((z : ℝ) * k) * E' k := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
      (u := fun k => Real.sin ((z : ℝ) * k)) (u' := fun k => (z : ℝ) * Real.cos ((z : ℝ) * k)) (v := E) (v' := E')
      (fun k _ => by
        have hd : HasDerivAt (fun s : ℝ => (z : ℝ) * s) (z : ℝ) k := by simpa using (hasDerivAt_id k).const_mul (z : ℝ)
        simpa [mul_comm] using hd.sin)
      (fun k _ => hE1 k) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by dsimp [E', E]; fun_prop : Continuous _).intervalIntegrable _ _)
    have hsp : Real.sin ((z : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi z
    rw [hsp, mul_neg, Real.sin_neg, hsp, neg_zero, zero_mul, zero_mul, sub_self, zero_sub] at h1
    have hpull : ∫ k in (-Real.pi)..Real.pi, (z : ℝ) * Real.cos ((z : ℝ) * k) * E k =
        (z : ℝ) * ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * E k := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun k _ => by ring
    linarith
  have hibp2 : (z : ℝ) * ∫ k in (-Real.pi)..Real.pi, Real.sin ((z : ℝ) * k) * E' k =
      ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * E'' k := by
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
      (u := fun k => -Real.cos ((z : ℝ) * k)) (u' := fun k => (z : ℝ) * Real.sin ((z : ℝ) * k)) (v := E') (v' := E'')
      (fun k _ => by
        have hd : HasDerivAt (fun s : ℝ => (z : ℝ) * s) (z : ℝ) k := by simpa using (hasDerivAt_id k).const_mul (z : ℝ)
        simpa [neg_neg, mul_comm] using hd.cos.fun_neg)
      (fun k _ => hE2 k) ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by dsimp [E'', E]; fun_prop : Continuous _).intervalIntegrable _ _)
    rw [show E' Real.pi = 0 by simp [E', Real.sin_pi], show E' (-Real.pi) = 0 by simp [E', Real.sin_neg, Real.sin_pi],
      mul_zero, mul_zero, sub_self, zero_sub] at h2
    have hpull : ∫ k in (-Real.pi)..Real.pi, (z : ℝ) * Real.sin ((z : ℝ) * k) * E' k =
        (z : ℝ) * ∫ k in (-Real.pi)..Real.pi, Real.sin ((z : ℝ) * k) * E' k := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun k _ => by ring
    have hneg : ∫ k in (-Real.pi)..Real.pi, -Real.cos ((z : ℝ) * k) * E'' k =
        -∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * E'' k := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun k _ => by ring
    linarith
  have hid : (δ * (z : ℝ)) ^ 2 * latticeHeat1D δ t z =
      -((2 * Real.pi * δ)⁻¹ * ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * (δ ^ 2 * E'' k)) := by
    unfold latticeHeat1D
    have hsq : (z : ℝ) ^ 2 * ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * E k =
        -∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * E'' k := by rw [sq, mul_assoc, hibp1, mul_neg, hibp2]
    have hpull : ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * (δ ^ 2 * E'' k) =
        δ ^ 2 * ∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * E'' k := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun k _ => by ring
    rw [hpull, mul_pow]; linear_combination δ ^ 2 * (2 * Real.pi * δ)⁻¹ * hsq
  let b : ℝ := (2 / Real.pi ^ 2) * t * δ⁻¹ ^ 2
  have hb : 0 < b := by positivity
  rw [hid, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi * δ)⁻¹)]
  have hint_bd : |∫ k in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * k) * (δ ^ 2 * E'' k)| ≤
      (2 * Real.pi ^ 2 + 2) * t * Real.sqrt (Real.pi / b) := by
    calc |∫ k in (-Real.pi)..Real.pi, _|
        ≤ ∫ k in (-Real.pi)..Real.pi, |Real.cos ((z : ℝ) * k) * (δ ^ 2 * E'' k)| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ k in (-Real.pi)..Real.pi, ((2 * Real.pi ^ 2 + 2) * t * Real.exp (-b * k ^ 2)) :=
          intervalIntegral.integral_mono_on hle ((by dsimp [E'', E]; fun_prop : Continuous _).abs.intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) fun k hk => by
            rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
            have hE_le : E k ≤ Real.exp (-(2 * b * k ^ 2)) := by
              dsimp [E]; refine Real.exp_le_exp.mpr ?_
              have hmul := mul_le_mul_of_nonneg_left (sin_sq_half_ge_jordan hk) (by positivity : 0 ≤ 4 * t * δ⁻¹ ^ 2)
              rw [div_pow] at hmul
              have heq : 2 * b * k ^ 2 = 4 * t * δ⁻¹ ^ 2 * (k ^ 2 / Real.pi ^ 2) := by dsimp [b]; ring
              linarith
            have hsin_k : Real.sin k ^ 2 ≤ k ^ 2 := by
              have h2 := sq_le_sq' (by linarith [abs_nonneg (Real.sin k), abs_nonneg k]) (Real.abs_sin_le_abs (x := k))
              rwa [sq_abs, sq_abs] at h2
            have hpoly : |δ ^ 2 * ((c * Real.sin k) ^ 2 - c * Real.cos k)| ≤ 4 * t ^ 2 * δ⁻¹ ^ 2 * k ^ 2 + 2 * t := by
              rw [abs_mul, abs_of_pos (sq_pos_of_pos hδ)]
              have htri := abs_sub ((c * Real.sin k) ^ 2) (c * Real.cos k)
              have hc2 : |(c * Real.sin k) ^ 2| ≤ c ^ 2 * k ^ 2 := by
                rw [abs_of_nonneg (sq_nonneg _), mul_pow]; exact mul_le_mul_of_nonneg_left hsin_k (sq_nonneg c)
              have hc1 : |c * Real.cos k| ≤ c := by
                rw [abs_mul, abs_of_pos (by positivity : 0 < c)]; exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one k)
              have hsum : δ ^ 2 * (c ^ 2 * k ^ 2 + c) = 4 * t ^ 2 * δ⁻¹ ^ 2 * k ^ 2 + 2 * t := by dsimp [c]; field_simp [hδ.ne']; ring
              nlinarith [sq_pos_of_pos hδ]
            have hu : (2 * b * k ^ 2) * Real.exp (-(2 * b * k ^ 2)) ≤ 2 * Real.exp (-b * k ^ 2) := by
              have h1 : b * k ^ 2 ≤ Real.exp (b * k ^ 2) := by linarith [Real.add_one_le_exp (b * k ^ 2)]
              rw [show Real.exp (-(2 * b * k ^ 2)) = Real.exp (-b * k ^ 2) * (Real.exp (b * k ^ 2))⁻¹ by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
              have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.exp (-b * k ^ 2) * (Real.exp (b * k ^ 2))⁻¹)
              have h4 : 2 * Real.exp (-b * k ^ 2) * (Real.exp (b * k ^ 2))⁻¹ * Real.exp (b * k ^ 2) = 2 * Real.exp (-b * k ^ 2) := by
                rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
              linarith
            have hcoef : 4 * t ^ 2 * δ⁻¹ ^ 2 * k ^ 2 = Real.pi ^ 2 * t * (2 * b * k ^ 2) := by dsimp [b]; field_simp [Real.pi_ne_zero]; ring
            have he2 : Real.exp (-(2 * b * k ^ 2)) ≤ Real.exp (-b * k ^ 2) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb.le (sq_nonneg k)])
            calc |δ ^ 2 * E'' k| = |δ ^ 2 * ((c * Real.sin k) ^ 2 - c * Real.cos k)| * E k := by dsimp [E'']; rw [← mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
              _ ≤ (4 * t ^ 2 * δ⁻¹ ^ 2 * k ^ 2 + 2 * t) * Real.exp (-(2 * b * k ^ 2)) := mul_le_mul hpoly hE_le (Real.exp_pos _).le (by positivity)
              _ = Real.pi ^ 2 * t * ((2 * b * k ^ 2) * Real.exp (-(2 * b * k ^ 2))) + 2 * t * Real.exp (-(2 * b * k ^ 2)) := by rw [hcoef]; ring
              _ ≤ Real.pi ^ 2 * t * (2 * Real.exp (-b * k ^ 2)) + 2 * t * Real.exp (-b * k ^ 2) := by nlinarith [mul_pos (sq_pos_of_pos Real.pi_pos) ht]
              _ = (2 * Real.pi ^ 2 + 2) * t * Real.exp (-b * k ^ 2) := by ring
      _ = (2 * Real.pi ^ 2 + 2) * t * ∫ k in Set.Ioc (-Real.pi) Real.pi, Real.exp (-b * k ^ 2) := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle]
      _ ≤ (2 * Real.pi ^ 2 + 2) * t * ∫ k : ℝ, Real.exp (-b * k ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_exp_neg_mul_sq hb) (Eventually.of_forall fun _ => (Real.exp_pos _).le)) (by positivity)
      _ = (2 * Real.pi ^ 2 + 2) * t * Real.sqrt (Real.pi / b) := by rw [integral_gaussian b]
  refine (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq ?_
  have hsq : Real.sqrt (Real.pi / b) = Real.pi * δ * Real.sqrt (Real.pi / 2) / Real.sqrt t := by
    rw [show Real.pi / b = (Real.pi * δ) ^ 2 * (Real.pi / 2) / t by dsimp [b]; field_simp [Real.pi_ne_zero, ht.ne', hδ.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsq]; unfold heatIbpConst
  have hts : t / Real.sqrt t = Real.sqrt t := by rw [div_eq_iff (Real.sqrt_pos.mpr ht).ne', Real.mul_self_sqrt ht.le]
  calc (2 * Real.pi * δ)⁻¹ * ((2 * Real.pi ^ 2 + 2) * t * (Real.pi * δ * Real.sqrt (Real.pi / 2) / Real.sqrt t))
      = (2 * Real.pi * δ)⁻¹ * (2 * Real.pi * δ) * ((Real.pi ^ 2 + 1) * Real.sqrt (Real.pi / 2) * (t / Real.sqrt t)) := by ring
    _ = (Real.pi ^ 2 + 1) * Real.sqrt (Real.pi / 2) * Real.sqrt t := by rw [inv_mul_cancel₀ (by positivity), one_mul, hts]

/-! ### 2. Sharp Logarithmic and `r^{-1/8}` Bounds on `freeLatticeGreen` and `latticeWickShift` -/

private lemma integral_Ioi_inv_exp_le {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => t⁻¹ * Real.exp (-(m ^ 2) * t)) (Set.Ioi a) volume ∧
      ∫ t in Set.Ioi a, t⁻¹ * Real.exp (-(m ^ 2) * t) ≤ max 0 (-Real.log a) + (m ^ 2)⁻¹ := by
  have hint : IntegrableOn (fun t : ℝ => t⁻¹ * Real.exp (-(m ^ 2) * t)) (Set.Ioi a) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) a).const_mul a⁻¹).mono'
      ((measurable_id.inv).mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (lt_trans ha ht).le) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (le_of_lt ht)) (Real.exp_pos _).le
  refine ⟨hint, ?_⟩
  by_cases ha1 : 1 ≤ a
  · calc ∫ t in Set.Ioi a, t⁻¹ * Real.exp (-(m ^ 2) * t)
        ≤ ∫ t in Set.Ioi a, Real.exp (-(m ^ 2) * t) :=
          setIntegral_mono_on hint (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) a) measurableSet_Ioi fun t ht =>
            mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (ha1.trans (le_of_lt ht)))
      _ = Real.exp (-(m ^ 2) * a) * (m ^ 2)⁻¹ := integral_Ioi_exp_neg_mul (sq_pos_of_pos hm) a
      _ ≤ 1 * (m ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m])) (by positivity)
      _ ≤ max 0 (-Real.log a) + (m ^ 2)⁻¹ := by linarith [le_max_left (0 : ℝ) (-Real.log a)]
  · push Not at ha1
    have hunion : Set.Ioc a 1 ∪ Set.Ioi 1 = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi ha1.le
    have h1 : IntegrableOn (fun t : ℝ => t⁻¹ * Real.exp (-(m ^ 2) * t)) (Set.Ioc a 1) volume := hint.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun t : ℝ => t⁻¹ * Real.exp (-(m ^ 2) * t)) (Set.Ioi 1) volume := hint.mono_set (Set.Ioi_subset_Ioi ha1.le)
    rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
    have hi1 : ∫ t in Set.Ioc a 1, t⁻¹ * Real.exp (-(m ^ 2) * t) ≤ -Real.log a := by
      have hinv_int : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a 1 :=
        intervalIntegral.intervalIntegrable_inv (fun t ht => by rw [Set.uIcc_of_le ha1.le] at ht; linarith [ht.1]) (by fun_prop)
      calc ∫ t in Set.Ioc a 1, t⁻¹ * Real.exp (-(m ^ 2) * t)
          ≤ ∫ t in Set.Ioc a 1, t⁻¹ := setIntegral_mono_on h1 hinv_int.1 measurableSet_Ioc fun t ht =>
            mul_le_of_le_one_right (inv_nonneg.mpr (lt_trans ha ht.1).le) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m, lt_trans ha ht.1]))
        _ = ∫ t in a..1, t⁻¹ := (intervalIntegral.integral_of_le ha1.le).symm
        _ = Real.log (1 / a) := integral_inv_of_pos ha zero_lt_one
        _ = -Real.log a := by rw [one_div, Real.log_inv]
    have hi2 : ∫ t in Set.Ioi (1 : ℝ), t⁻¹ * Real.exp (-(m ^ 2) * t) ≤ (m ^ 2)⁻¹ := by
      calc ∫ t in Set.Ioi (1 : ℝ), t⁻¹ * Real.exp (-(m ^ 2) * t)
          ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(m ^ 2) * t) :=
            setIntegral_mono_on h2 (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 1) measurableSet_Ioi fun t ht =>
              mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ (le_of_lt ht))
        _ = Real.exp (-(m ^ 2) * 1) * (m ^ 2)⁻¹ := integral_Ioi_exp_neg_mul (sq_pos_of_pos hm) 1
        _ ≤ (m ^ 2)⁻¹ := by nlinarith [Real.exp_le_one_iff.mpr (show -(m ^ 2) * 1 ≤ 0 by nlinarith [sq_nonneg m]), show (0 : ℝ) ≤ (m ^ 2)⁻¹ by positivity]
    linarith [le_max_right (0 : ℝ) (-Real.log a)]

/-- Explicit logarithmic constant for `freeLatticeGreen` and `latticeWickShift` at mass `m > 0`. -/
def freeGreenLogConst (m : ℝ) : ℝ :=
  max (2 * heatGaussConst * heatIbpConst + 1 + heatGaussConst ^ 2 * (m ^ 2)⁻¹) (2 * heatGaussConst ^ 2)

theorem freeGreenLogConst_pos (m : ℝ) : 0 < freeGreenLogConst m :=
  lt_of_lt_of_le (by have := heatGaussConst_pos; positivity) (le_max_right _ _)

theorem integrableOn_latticeHeatProd {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2)
      (Set.Ioi 0) volume := by
  have hc1 : ∀ n : ℤ, Continuous (fun t : ℝ => latticeHeat1D δ t n) := fun n =>
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t k => Real.cos ((n : ℝ) * k) * Real.exp (-4 * t * δ⁻¹ ^ 2 * Real.sin (k / 2) ^ 2)) (by fun_prop) (-Real.pi) Real.pi)
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0).const_mul (δ⁻¹ ^ 2)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hc1 z.1)).mul (hc1 z.2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, mul_comm (Real.exp _)]
  have h12 : |latticeHeat1D δ t z.1| * |latticeHeat1D δ t z.2| ≤ δ⁻¹ ^ 2 := by
    rw [sq]; exact mul_le_mul (abs_latticeHeat1D_le_inv hδ (le_of_lt ht) z.1) (abs_latticeHeat1D_le_inv hδ (le_of_lt ht) z.2) (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le

private lemma max_zero_neg_log_sq (r : ℝ) : max 0 (-Real.log (r ^ 2)) = 2 * max 0 (-Real.log r) := by
  rw [Real.log_pow]; push_cast
  rcases le_or_gt 0 (-Real.log r) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h.le, max_eq_left (by linarith)]; ring

/-- **Diagonal UV Logarithmic Bound:** `G_{δ,ℝ²}(0) ≤ freeGreenLogConst m * (1 + max 0 (-log δ))`. -/
theorem freeLatticeGreen_zero_le_log {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) :
    freeLatticeGreen δ m (0 : ℤ × ℤ) ≤ freeGreenLogConst m * (1 + max 0 (-Real.log δ)) := by
  rw [freeLatticeGreen_eq_integral_heat1D hδ hm 0]; simp only [Prod.fst_zero, Prod.snd_zero]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t 0 * latticeHeat1D δ t 0) (Set.Ioi 0) volume :=
    integrableOn_latticeHeatProd hδ hm 0
  have hunion : Set.Ioc (0 : ℝ) (δ ^ 2) ∪ Set.Ioi (δ ^ 2) = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (sq_nonneg δ)
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi (sq_nonneg δ)))]
  have hi1 : ∫ t in Set.Ioc (0 : ℝ) (δ ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t 0 * latticeHeat1D δ t 0 ≤ 1 := by
    calc ∫ t in Set.Ioc (0 : ℝ) (δ ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t 0 * latticeHeat1D δ t 0
        ≤ ∫ _t in Set.Ioc (0 : ℝ) (δ ^ 2), (δ⁻¹ ^ 2) :=
          setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc fun t ht => by
            have he : Real.exp (-(m ^ 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m, ht.1])
            have hsq : latticeHeat1D δ t 0 * latticeHeat1D δ t 0 ≤ δ⁻¹ ^ 2 := by
              rw [← sq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (latticeHeat1D δ t 0), inv_pos.mpr hδ]) (abs_latticeHeat1D_le_inv hδ ht.1.le 0)
            rw [mul_assoc]; exact (mul_le_mul he hsq (mul_self_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = 1 := by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (sq_nonneg δ), smul_eq_mul]; field_simp [hδ.ne']
  have hinv := integral_Ioi_inv_exp_le (sq_pos_of_pos hδ) hm
  have hi2 : ∫ t in Set.Ioi (δ ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t 0 * latticeHeat1D δ t 0 ≤
      heatGaussConst ^ 2 * (2 * max 0 (-Real.log δ) + (m ^ 2)⁻¹) := by
    rw [← max_zero_neg_log_sq δ]
    calc ∫ t in Set.Ioi (δ ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t 0 * latticeHeat1D δ t 0
        ≤ ∫ t in Set.Ioi (δ ^ 2), heatGaussConst ^ 2 * (t⁻¹ * Real.exp (-(m ^ 2) * t)) :=
          setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi (sq_nonneg δ))) (hinv.1.const_mul _) measurableSet_Ioi fun t ht => by
            have ht0 : 0 < t := lt_trans (sq_pos_of_pos hδ) ht
            have hle := sq_le_sq' (by linarith [abs_nonneg (latticeHeat1D δ t 0), div_pos heatGaussConst_pos (Real.sqrt_pos.mpr ht0)]) (abs_latticeHeat1D_le_inv_sqrt hδ ht0 0)
            rw [sq_abs, div_pow, Real.sq_sqrt ht0.le, div_eq_mul_inv] at hle
            have := mul_le_mul_of_nonneg_left (show latticeHeat1D δ t 0 * latticeHeat1D δ t 0 ≤ heatGaussConst ^ 2 * t⁻¹ by linarith) (Real.exp_pos (-(m ^ 2) * t)).le; linarith
      _ = heatGaussConst ^ 2 * ∫ t in Set.Ioi (δ ^ 2), t⁻¹ * Real.exp (-(m ^ 2) * t) := integral_const_mul _ _
      _ ≤ heatGaussConst ^ 2 * (max 0 (-Real.log (δ ^ 2)) + (m ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv.2 (sq_nonneg _)
  have hc1 : 1 + heatGaussConst ^ 2 * (m ^ 2)⁻¹ ≤ freeGreenLogConst m :=
    le_trans (by have := heatGaussConst_pos; have := heatIbpConst_pos; nlinarith) (le_max_left _ _)
  have hc2 : 2 * heatGaussConst ^ 2 ≤ freeGreenLogConst m := le_max_right _ _
  nlinarith [le_max_left (0 : ℝ) (-Real.log δ)]

/-- **Off-Diagonal Logarithmic Bound:** for all `δ > 0`, `m > 0`, and `z ≠ 0`,
`G_{δ,ℝ²}(z) ≤ freeGreenLogConst m * (1 + max 0 (-log (euclidNorm2D (δ • z))))`. -/
theorem freeLatticeGreen_le_log {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) {z : ℤ × ℤ} (hz : z ≠ 0) :
    freeLatticeGreen δ m z ≤ freeGreenLogConst m * (1 + max 0 (-Real.log (euclidNorm2D (latticeScale δ z)))) := by
  let d : ℝ := euclidNorm2D (latticeScale δ z)
  have hd_pos : 0 < d := (euclidNorm2D_pos_iff _).mpr fun h0 => hz (Prod.ext
    (Int.cast_eq_zero.mp ((mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hδ.ne'))
    (Int.cast_eq_zero.mp ((mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hδ.ne')))
  have hprod_le : ∀ {t : ℝ}, 0 < t → |latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2| ≤ 2 * heatGaussConst * heatIbpConst / d ^ 2 := fun {t} ht => by
    have hpair : ∀ a b : ℤ, d ^ 2 / 2 ≤ (δ * (a : ℝ)) ^ 2 → |latticeHeat1D δ t a| * |latticeHeat1D δ t b| ≤ 2 * heatGaussConst * heatIbpConst / d ^ 2 := fun a b hge => by
      have h1 := abs_latticeHeat1D_le_ibp hδ ht a; rw [abs_mul, abs_of_pos (by linarith [sq_pos_of_pos hd_pos])] at h1
      have h1' : |latticeHeat1D δ t a| ≤ 2 * heatIbpConst * Real.sqrt t / d ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hd_pos)]; nlinarith [abs_nonneg (latticeHeat1D δ t a)]
      exact (mul_le_mul h1' (abs_latticeHeat1D_le_inv_sqrt hδ ht b) (abs_nonneg _) (by have := heatIbpConst_pos; positivity)).trans_eq
        (by field_simp [(Real.sqrt_pos.mpr ht).ne', hd_pos.ne'])
    have hd_sq : d ^ 2 = (δ * (z.1 : ℝ)) ^ 2 + (δ * (z.2 : ℝ)) ^ 2 := euclidNorm2D_sq (latticeScale δ z)
    rw [abs_mul]
    rcases le_total ((δ * (z.2 : ℝ)) ^ 2) ((δ * (z.1 : ℝ)) ^ 2) with h | h
    · exact hpair z.1 z.2 (by linarith)
    · rw [mul_comm]; exact hpair z.2 z.1 (by linarith)
  rw [freeLatticeGreen_eq_integral_heat1D hδ hm z]
  have hint := integrableOn_latticeHeatProd hδ hm z
  have hunion : Set.Ioc (0 : ℝ) (d ^ 2) ∪ Set.Ioi (d ^ 2) = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (sq_nonneg d)
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi (sq_nonneg d)))]
  have hi1 : ∫ t in Set.Ioc (0 : ℝ) (d ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2 ≤ 2 * heatGaussConst * heatIbpConst := by
    calc ∫ t in Set.Ioc (0 : ℝ) (d ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2
        ≤ ∫ _t in Set.Ioc (0 : ℝ) (d ^ 2), (2 * heatGaussConst * heatIbpConst / d ^ 2) :=
          setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc fun t ht => by
            rw [mul_assoc]; have he : Real.exp (-(m ^ 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m, ht.1])
            exact (le_abs_self _).trans (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact (mul_le_mul he (hprod_le ht.1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      _ = 2 * heatGaussConst * heatIbpConst := by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (sq_nonneg d), smul_eq_mul]; field_simp [hd_pos.ne']
  have hinv := integral_Ioi_inv_exp_le (sq_pos_of_pos hd_pos) hm
  have hi2 : ∫ t in Set.Ioi (d ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2 ≤
      heatGaussConst ^ 2 * (2 * max 0 (-Real.log d) + (m ^ 2)⁻¹) := by
    rw [← max_zero_neg_log_sq d]
    calc ∫ t in Set.Ioi (d ^ 2), Real.exp (-(m ^ 2) * t) * latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2
        ≤ ∫ t in Set.Ioi (d ^ 2), heatGaussConst ^ 2 * (t⁻¹ * Real.exp (-(m ^ 2) * t)) :=
          setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi (sq_nonneg d))) (hinv.1.const_mul _) measurableSet_Ioi fun t ht => by
            have ht0 : 0 < t := lt_trans (sq_pos_of_pos hd_pos) ht
            have h12 := mul_le_mul (abs_latticeHeat1D_le_inv_sqrt hδ ht0 z.1) (abs_latticeHeat1D_le_inv_sqrt hδ ht0 z.2) (abs_nonneg _) (by have := heatGaussConst_pos; positivity)
            rw [← abs_mul, div_mul_div_comm, ← sq, Real.mul_self_sqrt ht0.le, div_eq_mul_inv] at h12
            have hle := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h12) (Real.exp_pos (-(m ^ 2) * t)).le; linarith
      _ = heatGaussConst ^ 2 * ∫ t in Set.Ioi (d ^ 2), t⁻¹ * Real.exp (-(m ^ 2) * t) := integral_const_mul _ _
      _ ≤ heatGaussConst ^ 2 * (max 0 (-Real.log (d ^ 2)) + (m ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv.2 (sq_nonneg _)
  have hc1 : 2 * heatGaussConst * heatIbpConst + heatGaussConst ^ 2 * (m ^ 2)⁻¹ ≤ freeGreenLogConst m := le_trans (by linarith) (le_max_left _ _)
  have hc2 : 2 * heatGaussConst ^ 2 ≤ freeGreenLogConst m := le_max_right _ _
  nlinarith [le_max_left (0 : ℝ) (-Real.log d)]

/-- Elementary bound `max 0 (-log r) ≤ 8 * r ^ (-1/8)` for all `r > 0`. -/
theorem max_zero_neg_log_le_rpow {r : ℝ} (hr : 0 < r) : max 0 (-Real.log r) ≤ 8 * r ^ (-(1 : ℝ) / 8) := by
  refine max_le (by positivity) ?_
  have h1 : Real.log ((r⁻¹) ^ ((1 : ℝ) / 8)) ≤ (r⁻¹) ^ ((1 : ℝ) / 8) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hr) _)).trans (by linarith)
  rw [Real.log_rpow (inv_pos.mpr hr), Real.log_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h1
  rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring]; linarith

/-- **Discrete Wick Shift Logarithmic Bound (`0 ≤ δG_{δ,Ω}(x) ≤ C_m (1 + |log d|)`):**
whenever `x ∈ Λ_δ(Ω)` and every point outside `Ω` lies at Euclidean distance `≥ d > 0` from `δ • x`. -/
theorem latticeWickShift_le_log_dist {δ m d : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hd : 0 < d)
    {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω) {x : ℤ × ℤ} (hx : x ∈ latticeSites δ Ω)
    (hdist : ∀ p : ℝ × ℝ, p ∉ Ω → d ≤ euclidNorm2D (p.1 - (latticeScale δ x).1, p.2 - (latticeScale δ x).2)) :
    latticeWickShift δ m (latticeSites δ Ω) x ≤ freeGreenLogConst m * (1 + max 0 (-Real.log d)) ∧
      latticeWickShift δ m (latticeSites δ Ω) x ≤ freeGreenLogConst m * (1 + |Real.log d|) := by
  have h1 : latticeWickShift δ m (latticeSites δ Ω) x ≤ freeGreenLogConst m * (1 + max 0 (-Real.log d)) := by
    refine latticeWickShift_le_of_boundary hδ hm (latticeSites δ Ω) hx
      (mul_nonneg (freeGreenLogConst_pos m).le (by linarith [le_max_left (0 : ℝ) (-Real.log d)])) fun z hz => ?_
    have hz_out : latticeScale δ z ∉ Ω := mt (mem_latticeSites hδ hΩ).mpr (mem_latticeBoundary_iff.mp hz).1
    have hzx : z - x ≠ 0 := fun h0 => (mem_latticeBoundary_iff.mp hz).1 ((sub_eq_zero.mp h0) ▸ hx)
    have hsc : latticeScale δ (z - x) = ((latticeScale δ z).1 - (latticeScale δ x).1, (latticeScale δ z).2 - (latticeScale δ x).2) := by
      ext <;> simp [latticeScale, mul_sub]
    refine (freeLatticeGreen_le_log hδ hm hzx).trans (mul_le_mul_of_nonneg_left ?_ (freeGreenLogConst_pos m).le)
    have hlog := Real.log_le_log hd (hsc ▸ hdist _ hz_out)
    have hmax : max 0 (-Real.log (euclidNorm2D (latticeScale δ (z - x)))) ≤ max 0 (-Real.log d) :=
      max_le_max_left 0 (neg_le_neg hlog)
    linarith
  have hmax_abs : max 0 (-Real.log d) ≤ |Real.log d| := max_le (abs_nonneg _) (neg_le_abs _)
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (by linarith) (freeGreenLogConst_pos m).le)⟩

theorem euclidNorm2D_add_le (a b : ℝ × ℝ) : euclidNorm2D (a.1 + b.1, a.2 + b.2) ≤ euclidNorm2D a + euclidNorm2D b := by
  unfold euclidNorm2D; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : a.1 * b.1 + a.2 * b.2 ≤ Real.sqrt (a.1 ^ 2 + a.2 ^ 2) * Real.sqrt (b.1 ^ 2 + b.2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)])
  nlinarith [Real.sq_sqrt (show 0 ≤ a.1 ^ 2 + a.2 ^ 2 by positivity), Real.sq_sqrt (show 0 ≤ b.1 ^ 2 + b.2 ^ 2 by positivity)]

/-- Uniform `r^{-1/8}` dominating bound for floor-discretized `G_{δ,ℝ²}(⌊x/δ⌋ - ⌊y/δ⌋)`. -/
theorem freeLatticeGreen_floor_le_rpow {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    freeLatticeGreen δ m (latticeFloor δ x - latticeFloor δ y) ≤
      (16 * freeGreenLogConst m) * (1 + (euclidNorm2D (x.1 - y.1, x.2 - y.2)) ^ (-(1 : ℝ) / 8)) := by
  let d : ℝ := euclidNorm2D (x.1 - y.1, x.2 - y.2)
  have hd_pos : 0 < d := (euclidNorm2D_pos_iff _).mpr fun h0 => hxy (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h0)) (sub_eq_zero.mp (congrArg Prod.snd h0)))
  have hc_pos := freeGreenLogConst_pos m
  have hrpow_div : ∀ {c : ℝ}, 0 < c → c ≤ 2 ^ (8 : ℕ) → (d / c) ^ (-(1 : ℝ) / 8) ≤ 2 * d ^ (-(1 : ℝ) / 8) := fun {c} hc hle => by
    rw [Real.div_rpow hd_pos.le hc.le, div_eq_mul_inv, show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hc.le, inv_inv, mul_comm]
    have hc2 : c ^ ((1 : ℝ) / 8) ≤ 2 := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 8), ← Real.rpow_mul hc.le]
      norm_num; exact hle.trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hd_pos.le _)
  by_cases hsmall : d ≤ 4 * Real.sqrt 2 * δ
  · have hδ_ge : d / (4 * Real.sqrt 2) ≤ δ := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h4le : 4 * Real.sqrt 2 ≤ 2 ^ (8 : ℕ) := by
      have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; norm_num; linarith
    have hrpow : δ ^ (-(1 : ℝ) / 8) ≤ 2 * d ^ (-(1 : ℝ) / 8) := by
      have h1 : δ ^ (-(1 : ℝ) / 8) ≤ (d / (4 * Real.sqrt 2)) ^ (-(1 : ℝ) / 8) := by
        rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hδ.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hδ_ge (by norm_num))
      exact h1.trans (hrpow_div (by positivity) h4le)
    calc freeLatticeGreen δ m (latticeFloor δ x - latticeFloor δ y)
        ≤ freeLatticeGreen δ m 0 := freeLatticeGreen_le_zero hδ hm _
      _ ≤ freeGreenLogConst m * (1 + max 0 (-Real.log δ)) := freeLatticeGreen_zero_le_log hδ hm
      _ ≤ freeGreenLogConst m * (1 + 8 * δ ^ (-(1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left (by linarith [max_zero_neg_log_le_rpow hδ]) hc_pos.le
      _ ≤ freeGreenLogConst m * (1 + 16 * d ^ (-(1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ ≤ (16 * freeGreenLogConst m) * (1 + d ^ (-(1 : ℝ) / 8)) := by nlinarith [Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 8)]
  · push Not at hsmall
    have hlow : d / 2 ≤ euclidNorm2D (latticeScale δ (latticeFloor δ x - latticeFloor δ y)) := by
      let fx := latticeScale δ (latticeFloor δ x); let fy := latticeScale δ (latticeFloor δ y)
      have h1 := euclidNorm2D_add_le (fx.1 - fy.1, fx.2 - fy.2) ((x.1 - fx.1) + (fy.1 - y.1), (x.2 - fx.2) + (fy.2 - y.2))
      have h2 := euclidNorm2D_add_le (x.1 - fx.1, x.2 - fx.2) (fy.1 - y.1, fy.2 - y.2)
      have hneg : euclidNorm2D (fy.1 - y.1, fy.2 - y.2) = euclidNorm2D (y.1 - fy.1, y.2 - fy.2) := by unfold euclidNorm2D; congr 1; ring
      have hsc : latticeScale δ (latticeFloor δ x - latticeFloor δ y) = (fx.1 - fy.1, fx.2 - fy.2) := by ext <;> simp [fx, fy, latticeScale, mul_sub]
      have hfx := euclidNorm2D_sub_latticeScale_floor_le hδ x
      have hfy := euclidNorm2D_sub_latticeScale_floor_le hδ y
      have hdec : euclidNorm2D ((fx.1 - fy.1) + ((x.1 - fx.1) + (fy.1 - y.1)), (fx.2 - fy.2) + ((x.2 - fx.2) + (fy.2 - y.2))) = d := by
        dsimp [d, euclidNorm2D]; congr 1; ring
      rw [hsc]; linarith
    have hne : latticeFloor δ x - latticeFloor δ y ≠ 0 := fun h0 => by
      rw [h0] at hlow
      have hzero : euclidNorm2D (latticeScale δ (0 : ℤ × ℤ)) = 0 := by simp [latticeScale, euclidNorm2D]
      linarith
    have hrpow : (d / 2) ^ (-(1 : ℝ) / 8) ≤ 2 * d ^ (-(1 : ℝ) / 8) := hrpow_div (by norm_num) (by norm_num)
    have hlog_le : max 0 (-Real.log (euclidNorm2D (latticeScale δ (latticeFloor δ x - latticeFloor δ y)))) ≤ max 0 (-Real.log (d / 2)) :=
      max_le_max_left 0 (neg_le_neg (Real.log_le_log (half_pos hd_pos) hlow))
    calc freeLatticeGreen δ m (latticeFloor δ x - latticeFloor δ y)
        ≤ freeGreenLogConst m * (1 + max 0 (-Real.log (d / 2))) :=
          (freeLatticeGreen_le_log hδ hm hne).trans (mul_le_mul_of_nonneg_left (by linarith) hc_pos.le)
      _ ≤ freeGreenLogConst m * (1 + 8 * (d / 2) ^ (-(1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (by linarith [max_zero_neg_log_le_rpow (half_pos hd_pos)]) hc_pos.le
      _ ≤ freeGreenLogConst m * (1 + 16 * d ^ (-(1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ ≤ (16 * freeGreenLogConst m) * (1 + d ^ (-(1 : ℝ) / 8)) := by nlinarith [Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 8)]

end

end SymmetryPhysics.QFT2D.Phi42D
