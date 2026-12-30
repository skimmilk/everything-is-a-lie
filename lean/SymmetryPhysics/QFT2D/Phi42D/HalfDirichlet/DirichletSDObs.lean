/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletSDProj

/-!
# Continuum Half-Dirichlet `φ⁴₂` Observables, Integrability, and UV-Limit Helpers

Defines the continuum Half-Dirichlet `φ⁴₂` Wick observables on `dirSquare 0 (0, 0) L`, proves
all-order `dirHDMeasure` integrability, and supplies the shared UV-limit lemmas
`tendsto_exp_mul_phiPow_L2q` and `tendsto_hdCubic_cutoff_L2` used to pass
`dirHD_cutoff_stein_summed` to `K → ∞`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Continuum Half-Dirichlet Observables and Integrability -/

theorem dirPullback_shift_L2 {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L) (f : TestFnR2) :
    Measurable (fun x => dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L f x) ∧
    IntegrableOn (fun x => dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L f x) unitSquare volume ∧
    IntegrableOn (fun x => (dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L f x) ^ 2) unitSquare volume := by
  have hδ := dirWickShiftUnit_integrableOn_sq (mul_pos hL hm)
  refine ⟨hδ.1.mul (measurable_dirPullback 0 (0, 0) L f),
    (integrableOn_cont_mul_L1 (continuous_dirPullback 0 (0, 0) L f) hδ.2.1).congr_fun
      (fun _ _ => by dsimp only; ring) measurableSet_unitSquare,
    (integrableOn_cont_mul_L1 (q := fun x => (dirPullback 0 (0, 0) L f x) ^ 2)
      ((continuous_dirPullback 0 (0, 0) L f).pow 2) hδ.2.2).congr_fun
      (fun _ _ => by dsimp only; ring) measurableSet_unitSquare⟩

/-- Continuum smeared quadratic Dirichlet Wick power `:φ_D²:(f)` on `dirSquare 0 (0, 0) L`. -/
def quadDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) : GFFSample → ℝ :=
  fun ω => L ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 2)
    (measurable_dirPullback 0 (0, 0) L f) (integrableOn_dirPullback 0 (0, 0) L f).1
    (integrableOn_dirPullback 0 (0, 0) L f).2 ω

/-- Continuum smeared cubic Dirichlet Wick power `:φ_D³:(f)` on `dirSquare 0 (0, 0) L`. -/
def cubicDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) : GFFSample → ℝ :=
  fun ω => L ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3)
    (measurable_dirPullback 0 (0, 0) L f) (integrableOn_dirPullback 0 (0, 0) L f).1
    (integrableOn_dirPullback 0 (0, 0) L f).2 ω

/-- Continuum Half-Dirichlet Wick-shift linear observable `φ_D(δC_L · f)` on `dirSquare 0 (0, 0) L`. -/
def shiftLinDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) : GFFSample → ℝ :=
  fun ω => L ^ 2 * dirWickLimitRep (L * m) (mul_pos hL hm) (by omega : 1 ≤ 1)
    (dirPullback_shift_L2 hm hL f).1 (dirPullback_shift_L2 hm hL f).2.1 (dirPullback_shift_L2 hm hL f).2.2 ω

/-- Half-Dirichlet free-Wick-ordered quadratic observable `:φ²:(f) = :φ_D²:(f) - L² ∫ f(y) δC_L(y) dy`. -/
def hdQuadDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) : GFFSample → ℝ :=
  fun ω => quadDirSquare m hm L hL f ω -
    L ^ 2 * ∫ x in unitSquare, dirWickShiftUnit (L * m) x * dirPullback 0 (0, 0) L f x

/-- Half-Dirichlet free-Wick-ordered cubic observable `:φ³:(f) = :φ_D³:(f) - 3 φ_D(δC_L · f)`. -/
def hdCubicDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) : GFFSample → ℝ :=
  fun ω => cubicDirSquare m hm L hL f ω - 3 * shiftLinDirSquare m hm L hL f ω

theorem measurable_quadDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    Measurable (quadDirSquare m hm L hL f) :=
  measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _)

theorem measurable_cubicDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    Measurable (cubicDirSquare m hm L hL f) :=
  measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _)

theorem measurable_shiftLinDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    Measurable (shiftLinDirSquare m hm L hL f) :=
  measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _)

theorem measurable_hdQuadDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    Measurable (hdQuadDirSquare m hm L hL f) :=
  (measurable_quadDirSquare m hm L hL f).sub measurable_const

theorem measurable_hdCubicDirSquare (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    Measurable (hdCubicDirSquare m hm L hL f) :=
  (measurable_cubicDirSquare m hm L hL f).sub (measurable_const.mul (measurable_shiftLinDirSquare m hm L hL f))

/-- Any measurable function in `L²(gffMeasure (2 L m))` is integrable under `dirHDMeasure`. -/
theorem integrable_dirHDMeasure_of_gff_sq {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) {F : GFFSample → ℝ} (hF_m : Measurable F)
    (hF_sq : Integrable (fun ω => (F ω) ^ 2) (gffMeasure (2 * (L * m)) (by positivity))) :
    Integrable F (dirHDMeasure m hm L hL lam hlam) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hne0 : ENNReal.ofReal (dirHDPartition m hm L hL lam)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (dirHDPartition_pos m hm L hL hlam))).ne'
  have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm)))
  rw [dirHDMeasure, integrable_smul_measure hne0 ENNReal.ofReal_ne_top,
    integrable_withDensity_iff hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hE_sq : Integrable (fun ω => (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) ^ 2)
      (gffMeasure (2 * (L * m)) (by positivity)) :=
    (integrable_exp_neg_dirHDActionUnit (L * m) hLm (α := 2 * (L ^ 2 * lam)) (by positivity)).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  exact (integrable_mul_of_sq' hF_m
    (Real.continuous_exp.measurable.comp ((measurable_dirHDActionUnit (L * m) hLm).const_mul (-(L ^ 2 * lam))))
    hF_sq hE_sq).congr (Eventually.of_forall fun ω => by
      dsimp only [Pi.mul_apply, Function.comp_apply]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le])

/-- Any measurable function with finite `2 * max r 1`-th GFF moment has integrable `r`-th power under `dirHDMeasure`. -/
theorem integrable_dirHDMeasure_pow_of_gff {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) {F : GFFSample → ℝ} (hF_m : Measurable F) (r : ℕ)
    (hF_hi : Integrable (fun ω => (F ω) ^ (2 * max r 1)) (gffMeasure (2 * (L * m)) (by positivity))) :
    Integrable (fun ω => (F ω) ^ r) (dirHDMeasure m hm L hL lam hlam) := by
  refine integrable_dirHDMeasure_of_gff_sq hm hL hlam (hF_m.pow_const r) ?_
  refine (hF_hi.add (integrable_const (1 : ℝ))).mono' ((hF_m.pow_const r).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]; dsimp only [Pi.add_apply]
  rcases le_or_gt |F ω| 1 with h1 | h1
  · have hle : (F ω) ^ (r * 2) ≤ 1 := by
      rw [show r * 2 = 2 * r by omega, pow_mul, ← sq_abs, ← pow_mul]
      exact pow_le_one₀ (abs_nonneg _) h1
    linarith [show 0 ≤ (F ω) ^ (2 * max r 1) by rw [pow_mul]; positivity]
  · have hle : (F ω) ^ (r * 2) ≤ (F ω) ^ (2 * max r 1) := by
      rw [show r * 2 = 2 * r by omega, pow_mul, pow_mul, ← sq_abs, ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ h1.le (by omega)
    linarith

theorem integrable_dirHDMeasure_pow_phiDirSquare {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ r) (dirHDMeasure m hm L hL lam hlam) := by
  refine integrable_dirHDMeasure_pow_of_gff hm hL hlam (measurable_phiDirSquare m hm 0 (0, 0) L hL f) r ?_
  have h1 := (tendsto_dirWick_pow2q (L * m) (mul_pos hL hm) (by omega : 1 ≤ 1) (max r 1) (le_max_right r 1)
    (measurable_dirPullback 0 (0, 0) L f) (integrableOn_dirPullback 0 (0, 0) L f).1 (integrableOn_dirPullback 0 (0, 0) L f).2
    (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
  exact (h1.const_mul ((L ^ 2) ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by
    dsimp only [phiDirSquare, phiDirUnit]; rw [mul_pow])

theorem integrable_dirHDMeasure_pow_quadDirSquare {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (quadDirSquare m hm L hL f ω) ^ r) (dirHDMeasure m hm L hL lam hlam) := by
  refine integrable_dirHDMeasure_pow_of_gff hm hL hlam (measurable_quadDirSquare m hm L hL f) r ?_
  have h1 := (tendsto_dirWick_pow2q (L * m) (mul_pos hL hm) (by omega : 1 ≤ 2) (max r 1) (le_max_right r 1)
    (measurable_dirPullback 0 (0, 0) L f) (integrableOn_dirPullback 0 (0, 0) L f).1 (integrableOn_dirPullback 0 (0, 0) L f).2
    (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
  exact (h1.const_mul ((L ^ 2) ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by
    dsimp only [quadDirSquare]; rw [mul_pow])

theorem integrable_dirHDMeasure_pow_cubicDirSquare {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (cubicDirSquare m hm L hL f ω) ^ r) (dirHDMeasure m hm L hL lam hlam) := by
  refine integrable_dirHDMeasure_pow_of_gff hm hL hlam (measurable_cubicDirSquare m hm L hL f) r ?_
  have h1 := (tendsto_dirWick_pow2q (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3) (max r 1) (le_max_right r 1)
    (measurable_dirPullback 0 (0, 0) L f) (integrableOn_dirPullback 0 (0, 0) L f).1 (integrableOn_dirPullback 0 (0, 0) L f).2
    (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
  exact (h1.const_mul ((L ^ 2) ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by
    dsimp only [cubicDirSquare]; rw [mul_pow])

theorem integrable_dirHDMeasure_pow_shiftLinDirSquare {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (shiftLinDirSquare m hm L hL f ω) ^ r) (dirHDMeasure m hm L hL lam hlam) := by
  refine integrable_dirHDMeasure_pow_of_gff hm hL hlam (measurable_shiftLinDirSquare m hm L hL f) r ?_
  have h1 := (tendsto_dirWick_pow2q (L * m) (mul_pos hL hm) (by omega : 1 ≤ 1) (max r 1) (le_max_right r 1)
    (dirPullback_shift_L2 hm hL f).1 (dirPullback_shift_L2 hm hL f).2.1 (dirPullback_shift_L2 hm hL f).2.2
    (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
  exact (h1.const_mul ((L ^ 2) ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by
    dsimp only [shiftLinDirSquare]; rw [mul_pow])

theorem integrable_dirHDMeasure_pow_hdQuadDirSquare {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (hdQuadDirSquare m hm L hL f ω) ^ r) (dirHDMeasure m hm L hL lam hlam) := by
  refine integrable_dirHDMeasure_pow_of_gff hm hL hlam (measurable_hdQuadDirSquare m hm L hL f) r ?_
  have hq := (tendsto_dirWick_pow2q (L * m) (mul_pos hL hm) (by omega : 1 ≤ 2) (max r 1) (le_max_right r 1)
    (measurable_dirPullback 0 (0, 0) L f) (integrableOn_dirPullback 0 (0, 0) L f).1 (integrableOn_dirPullback 0 (0, 0) L f).2
    (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
  have hQ_hi : Integrable (fun ω => (quadDirSquare m hm L hL f ω) ^ (2 * max r 1)) (gffMeasure (2 * (L * m)) (by positivity)) :=
    (hq.const_mul ((L ^ 2) ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by dsimp only [quadDirSquare]; rw [mul_pow])
  exact integrable_sub_pow_even (max r 1) (measurable_quadDirSquare m hm L hL f) measurable_const hQ_hi (integrable_const _)

theorem integrable_dirHDMeasure_pow_hdCubicDirSquare {m : ℝ} (hm : 0 < m) {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : TestFnR2) (r : ℕ) :
    Integrable (fun ω => (hdCubicDirSquare m hm L hL f ω) ^ r) (dirHDMeasure m hm L hL lam hlam) := by
  refine integrable_dirHDMeasure_pow_of_gff hm hL hlam (measurable_hdCubicDirSquare m hm L hL f) r ?_
  have hc := (tendsto_dirWick_pow2q (L * m) (mul_pos hL hm) (by omega : 1 ≤ 3) (max r 1) (le_max_right r 1)
    (measurable_dirPullback 0 (0, 0) L f) (integrableOn_dirPullback 0 (0, 0) L f).1 (integrableOn_dirPullback 0 (0, 0) L f).2
    (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
  have hs := (tendsto_dirWick_pow2q (L * m) (mul_pos hL hm) (by omega : 1 ≤ 1) (max r 1) (le_max_right r 1)
    (dirPullback_shift_L2 hm hL f).1 (dirPullback_shift_L2 hm hL f).2.1 (dirPullback_shift_L2 hm hL f).2.2
    (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1
  have hC_hi : Integrable (fun ω => (cubicDirSquare m hm L hL f ω) ^ (2 * max r 1)) (gffMeasure (2 * (L * m)) (by positivity)) :=
    (hc.const_mul ((L ^ 2) ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by dsimp only [cubicDirSquare]; rw [mul_pow])
  have hS_hi : Integrable (fun ω => (3 * shiftLinDirSquare m hm L hL f ω) ^ (2 * max r 1)) (gffMeasure (2 * (L * m)) (by positivity)) :=
    (hs.const_mul ((3 * L ^ 2) ^ (2 * max r 1))).congr (Eventually.of_forall fun ω => by
      dsimp only [shiftLinDirSquare]; rw [← mul_assoc, mul_pow (3 * L ^ 2)])
  exact integrable_sub_pow_even (max r 1) (measurable_cubicDirSquare m hm L hL f)
    (measurable_const.mul (measurable_shiftLinDirSquare m hm L hL f)) hC_hi hS_hi

/-! ### 2. Shared UV-Limit Helpers for Passing `dirHD_cutoff_stein_summed` to `K → ∞` -/

theorem dirWick_const_mul (m : ℝ) (K d : ℕ) (c : ℝ) (f : ℝ × ℝ → ℝ) (ω : GFFSample) :
    dirWick m K d (fun x => c * f x) ω = c * dirWick m K d f ω := by
  unfold dirWick; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by ring

theorem tendsto_exp_mul_phiPow_L2q {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 ≤ lam) (h : TestFnR2) (r q : ℕ) (hq : 1 ≤ q) :
    let mL := L * m
    let hmL : 0 < mL := mul_pos hL hm
    let μ := gffMeasure (2 * mL) (by positivity)
    let E_K := fun K ω => Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff mL K ω)
    let E₀ := fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit mL hmL ω)
    let LLh := fun x => L ^ 2 * dirPullback 0 (0, 0) L h x
    let Φ₀ := phiDirSquare m hm 0 (0, 0) L hL h
    Integrable (fun ω => (E₀ ω * (Φ₀ ω) ^ r) ^ (2 * q)) μ ∧
    (∀ K, Integrable (fun ω => (E_K K ω * (dirWick mL K 1 LLh ω) ^ r) ^ (2 * q)) μ) ∧
    Tendsto (fun K => ∫ ω, (E_K K ω * (dirWick mL K 1 LLh ω) ^ r - E₀ ω * (Φ₀ ω) ^ r) ^ (2 * q) ∂μ) atTop (nhds 0) := by
  intro mL hmL μ E_K E₀ LLh Φ₀
  have hα : 0 ≤ L ^ 2 * lam := mul_nonneg (sq_nonneg L) hlam
  have hLLh_int : IntegrableOn LLh unitSquare volume := (integrableOn_dirPullback 0 (0, 0) L h).1.const_mul (L ^ 2)
  have hEm : ∀ K, Measurable (E_K K) := fun K =>
    Real.continuous_exp.measurable.comp ((measurable_dirHDActionCutoff mL hmL K).const_mul (-(L ^ 2 * lam)))
  have hE0m : Measurable E₀ :=
    Real.continuous_exp.measurable.comp ((measurable_dirHDActionUnit mL hmL).const_mul (-(L ^ 2 * lam)))
  have hE4q : ∀ K, Integrable (fun ω => (E_K K ω) ^ (4 * q)) μ := fun K =>
    (integrable_exp_neg_dirHDActionCutoff_uniform mL hmL K (α := 4 * (q : ℝ) * (L ^ 2 * lam)) (by positivity)).1.congr
      (Eventually.of_forall fun ω => by dsimp only [E_K]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hE04q : Integrable (fun ω => (E₀ ω) ^ (4 * q)) μ :=
    (integrable_exp_neg_dirHDActionUnit mL hmL (α := 4 * (q : ℝ) * (L ^ 2 * lam)) (by positivity)).1.congr
      (Eventually.of_forall fun ω => by dsimp only [E₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hElim : Tendsto (fun K => ∫ ω, (E_K K ω - E₀ ω) ^ (4 * q) ∂μ) atTop (nhds 0) := by
    have h1 := tendsto_dirHDActionCutoff_exp_pow2q mL hmL hα (2 * q) (by omega)
    exact h1.congr fun K => integral_congr_ae (Eventually.of_forall fun ω => by
      dsimp only [E_K, E₀]; congr 1; omega)
  have hP := tendsto_dirWick_one_pow_pow2q mL hmL (measurable_dirPullback 0 (0, 0) L h)
    (integrableOn_dirPullback 0 (0, 0) L h).1 (integrableOn_dirPullback 0 (0, 0) L h).2 r (2 * q) (by omega)
  have hB_eq : ∀ K ω, (dirWick mL K 1 LLh ω) ^ r = (L ^ 2) ^ r * (dirWick mL K 1 (dirPullback 0 (0, 0) L h) ω) ^ r := fun K ω => by
    dsimp only [LLh]; rw [dirWick_const_mul, mul_pow]
  have hB0_eq : ∀ ω, (Φ₀ ω) ^ r = (L ^ 2) ^ r * (phiDirUnit mL hmL (measurable_dirPullback 0 (0, 0) L h)
      (integrableOn_dirPullback 0 (0, 0) L h).1 (integrableOn_dirPullback 0 (0, 0) L h).2 ω) ^ r := fun ω => by
    dsimp only [Φ₀, phiDirSquare]; rw [mul_pow]
  have hB4q : ∀ K, Integrable (fun ω => ((dirWick mL K 1 LLh ω) ^ r) ^ (4 * q)) μ := fun K =>
    memLp_one_iff_integrable.mp ((memLp_pow_of_memLp_all (memLp_dirWick mL hmL K 1 hLLh_int) (r * (4 * q)) 1 (by simp)).ae_eq
      (Eventually.of_forall fun ω => by dsimp only; rw [pow_mul]))
  have hB04q : Integrable (fun ω => ((Φ₀ ω) ^ r) ^ (4 * q)) μ :=
    (hP.1.const_mul (((L ^ 2) ^ r) ^ (4 * q))).congr (Eventually.of_forall fun ω => by
      dsimp only; rw [hB0_eq, mul_pow, show 2 * (2 * q) = 4 * q by omega])
  have hBlim : Tendsto (fun K => ∫ ω, ((dirWick mL K 1 LLh ω) ^ r - (Φ₀ ω) ^ r) ^ (4 * q) ∂μ) atTop (nhds 0) := by
    have hsc : Tendsto (fun K => (((L ^ 2) ^ r) ^ (4 * q)) * ∫ ω, ((dirWick mL K 1 (dirPullback 0 (0, 0) L h) ω) ^ r -
        (phiDirUnit mL hmL (measurable_dirPullback 0 (0, 0) L h) (integrableOn_dirPullback 0 (0, 0) L h).1
          (integrableOn_dirPullback 0 (0, 0) L h).2 ω) ^ r) ^ (2 * (2 * q)) ∂μ) atTop (nhds 0) := by
      simpa only [mul_zero] using hP.2.const_mul (((L ^ 2) ^ r) ^ (4 * q))
    refine hsc.congr fun K => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [hB_eq, hB0_eq, ← mul_sub, mul_pow, show 2 * (2 * q) = 4 * q by omega]
  have hint0 : Integrable (fun ω => (E₀ ω * (Φ₀ ω) ^ r) ^ (2 * q)) μ :=
    (integrable_mul_of_sq' (hE0m.pow_const (2 * q)) (((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const r).pow_const (2 * q))
      (hE04q.congr (Eventually.of_forall fun ω => by dsimp only; rw [show 4 * q = (2 * q) * 2 by omega, pow_mul]))
      (hB04q.congr (Eventually.of_forall fun ω => by dsimp only; rw [show 4 * q = (2 * q) * 2 by omega, pow_mul]))).congr
      (Eventually.of_forall fun ω => by dsimp only; rw [mul_pow])
  have hintK : ∀ K, Integrable (fun ω => (E_K K ω * (dirWick mL K 1 LLh ω) ^ r) ^ (2 * q)) μ := fun K =>
    (integrable_mul_of_sq' ((hEm K).pow_const (2 * q))
      (((measurable_dirWick_posBox2D mL K 1 hLLh_int).pow_const r).pow_const (2 * q))
      ((hE4q K).congr (Eventually.of_forall fun ω => by dsimp only; rw [show 4 * q = (2 * q) * 2 by omega, pow_mul]))
      ((hB4q K).congr (Eventually.of_forall fun ω => by dsimp only; rw [show 4 * q = (2 * q) * 2 by omega, pow_mul]))).congr
      (Eventually.of_forall fun ω => by dsimp only; rw [mul_pow])
  refine ⟨hint0, hintK, tendsto_L2q_mul_of_L4q (μ := μ) q hEm hE0m
    (fun K => (measurable_dirWick_posBox2D mL K 1 hLLh_int).pow_const r)
    ((measurable_phiDirSquare m hm 0 (0, 0) L hL h).pow_const r) hE4q hE04q hB4q hB04q hElim hBlim⟩

theorem tendsto_hdCubic_cutoff_L2 {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) (g : TestFnR2) (hg : g.SupportedIn R) :
    let mL := L * m
    let u := dirPullback 0 (0, 0) L g
    let D_K := fun K ω => L ^ 2 * (dirWick mL K 3 (dirPartialSum K u) ω -
        3 * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) ω)
    Tendsto (fun K => ∫ ω, (D_K K ω - hdCubicDirSquare m hm L hL g ω) ^ 2
      ∂gffMeasure (2 * mL) (by positivity)) atTop (nhds 0) := by
  intro mL u D_K
  have hmL : 0 < mL := mul_pos hL hm
  let μ := gffMeasure (2 * mL) (by positivity)
  have h1i : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h1s : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h3 := tendsto_dirWick_mul_partialSum_L2 hL R hLR hm (by omega : 1 ≤ 3) measurable_const h1i h1s g hg
  have hδ := dirWickShiftUnit_integrableOn_sq hmL
  have h1 := tendsto_dirWick_mul_partialSum_L2 hL R hLR hm (by omega : 1 ≤ 1) hδ.1 hδ.2.1 hδ.2.2 g hg
  have h3' : Tendsto (fun K => ∫ ω, (dirWick mL K 3 (dirPartialSum K u) ω -
      dirWickLimitRep mL hmL (by omega : 1 ≤ 3) (measurable_dirPullback 0 (0, 0) L g)
        (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2 ω) ^ 2 ∂μ) atTop (nhds 0) := by
    have hrep_eq : ∀ {g₁ g₂ : ℝ × ℝ → ℝ} (he : g₁ = g₂) (hm₁ : Measurable g₁) (hi₁ : IntegrableOn g₁ unitSquare volume)
        (hs₁ : IntegrableOn (fun x => (g₁ x) ^ 2) unitSquare volume) (hm₂ : Measurable g₂)
        (hi₂ : IntegrableOn g₂ unitSquare volume) (hs₂ : IntegrableOn (fun x => (g₂ x) ^ 2) unitSquare volume),
        dirWickLimitRep mL hmL (by omega : 1 ≤ 3) hm₁ hi₁ hs₁ = dirWickLimitRep mL hmL (by omega : 1 ≤ 3) hm₂ hi₂ hs₂ := by
      intro g₁ g₂ he; subst he; intros; rfl
    have heq : (fun x => (1 : ℝ) * u x) = dirPullback 0 (0, 0) L g := funext fun _ => one_mul _
    refine h3.congr fun K => integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [show (fun x => (1 : ℝ) * dirPartialSum K u x) = dirPartialSum K u from funext fun _ => one_mul _,
      hrep_eq heq _ _ _ (measurable_dirPullback 0 (0, 0) L g) (integrableOn_dirPullback 0 (0, 0) L g).1
        (integrableOn_dirPullback 0 (0, 0) L g).2]
  have hbd : ∀ K, ∫ ω, (D_K K ω - hdCubicDirSquare m hm L hL g ω) ^ 2 ∂μ ≤
      (2 * L ^ 4) * ∫ ω, (dirWick mL K 3 (dirPartialSum K u) ω -
        dirWickLimitRep mL hmL (by omega : 1 ≤ 3) (measurable_dirPullback 0 (0, 0) L g)
          (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2 ω) ^ 2 ∂μ +
      (18 * L ^ 4) * ∫ ω, (dirWick mL K 1 (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) ω -
        dirWickLimitRep mL hmL (by omega : 1 ≤ 1) (dirPullback_shift_L2 hm hL g).1
          (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2 ω) ^ 2 ∂μ := fun K => by
    have hPu_int : IntegrableOn (dirPartialSum K u) unitSquare volume :=
      (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hδPu_int : IntegrableOn (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
        (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)) hδ.2.1).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    have hi3 : Integrable (fun ω => (dirWick mL K 3 (dirPartialSum K u) ω -
        dirWickLimitRep mL hmL (by omega : 1 ≤ 3) (measurable_dirPullback 0 (0, 0) L g)
          (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2 ω) ^ 2) μ := by
      simpa only [mul_one] using integrable_sub_pow_even 1 (measurable_dirWick_posBox2D mL K 3 hPu_int)
        (measurable_dirWickLimitRep _ _ _ _ _ _)
        (memLp_dirWick mL hmL K 3 hPu_int 2 (by simp)).integrable_sq
        (by simpa only [mul_one] using (tendsto_dirWick_pow2q mL hmL (by omega : 1 ≤ 3) 1 le_rfl (measurable_dirPullback 0 (0, 0) L g)
          (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2
          (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1)
    have hi1 : Integrable (fun ω => (dirWick mL K 1 (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) ω -
        dirWickLimitRep mL hmL (by omega : 1 ≤ 1) (dirPullback_shift_L2 hm hL g).1
          (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2 ω) ^ 2) μ := by
      simpa only [mul_one] using integrable_sub_pow_even 1 (measurable_dirWick_posBox2D mL K 1 hδPu_int)
        (measurable_dirWickLimitRep _ _ _ _ _ _)
        (memLp_dirWick mL hmL K 1 hδPu_int 2 (by simp)).integrable_sq
        (by simpa only [mul_one] using (tendsto_dirWick_pow2q mL hmL (by omega : 1 ≤ 1) 1 le_rfl (dirPullback_shift_L2 hm hL g).1
          (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2
          (measurable_dirWickLimitRep _ _ _ _ _ _) (dirWickLimitRep_ae_eq _ _ _ _ _ _)).1)
    have hpt : ∀ ω, (D_K K ω - hdCubicDirSquare m hm L hL g ω) ^ 2 ≤
        (2 * L ^ 4) * (dirWick mL K 3 (dirPartialSum K u) ω -
          dirWickLimitRep mL hmL (by omega : 1 ≤ 3) (measurable_dirPullback 0 (0, 0) L g)
            (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2 ω) ^ 2 +
        (18 * L ^ 4) * (dirWick mL K 1 (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) ω -
          dirWickLimitRep mL hmL (by omega : 1 ≤ 1) (dirPullback_shift_L2 hm hL g).1
            (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2 ω) ^ 2 := fun ω => by
      set a := dirWick mL K 3 (dirPartialSum K u) ω -
          dirWickLimitRep mL hmL (by omega : 1 ≤ 3) (measurable_dirPullback 0 (0, 0) L g)
            (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2 ω
      set b := dirWick mL K 1 (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) ω -
          dirWickLimitRep mL hmL (by omega : 1 ≤ 1) (dirPullback_shift_L2 hm hL g).1
            (dirPullback_shift_L2 hm hL g).2.1 (dirPullback_shift_L2 hm hL g).2.2 ω
      have hrew : D_K K ω - hdCubicDirSquare m hm L hL g ω = L ^ 2 * (a - 3 * b) := by
        dsimp only [D_K, hdCubicDirSquare, cubicDirSquare, shiftLinDirSquare, a, b]; ring
      rw [hrew, mul_pow]; nlinarith [sq_nonneg (a + 3 * b), pow_nonneg hL.le 4]
    have hi3' := hi3.const_mul (2 * L ^ 4)
    have hi1' := hi1.const_mul (18 * L ^ 4)
    have hD_m : Measurable (D_K K) :=
      ((measurable_dirWick_posBox2D mL K 3 hPu_int).sub
        ((measurable_dirWick_posBox2D mL K 1 hδPu_int).const_mul 3)).const_mul (L ^ 2)
    have hlhs : Integrable (fun ω => (D_K K ω - hdCubicDirSquare m hm L hL g ω) ^ 2) μ :=
      (hi3'.add hi1').mono' ((hD_m.sub (measurable_hdCubicDirSquare m hm L hL g)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; exact hpt ω)
    have hmono := integral_mono hlhs (hi3'.add hi1') fun ω => by dsimp only [Pi.add_apply]; exact hpt ω
    have hadd := integral_add hi3' hi1'
    simp only [Pi.add_apply, integral_const_mul] at hadd hmono
    linarith
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
  simpa only [mul_zero, add_zero] using (h3'.const_mul (2 * L ^ 4)).add (h1.const_mul (18 * L ^ 4))

end

end SymmetryPhysics.QFT2D.Phi42D
