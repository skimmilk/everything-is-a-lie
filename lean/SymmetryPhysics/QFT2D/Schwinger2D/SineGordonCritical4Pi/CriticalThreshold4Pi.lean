/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.HeatCutoffMonotonicity

/-!
# Sharp `β² = 4π` `L²` Threshold Dichotomy for the 2D Sine–Gordon Interaction on `T²`

Establishes the exact sharp breakdown of unrenormalized `L²(gffMeasure m hm)` regularity for the
Wick-ordered sine–Gordon interaction `∫_{T²} :cos(β Φ + θ): dx` on the unit square torus `T²` at
the massive Schwinger / free-fermion critical point `β = colemanBeta = 2√π` (`β² = 4π`):

1. **Exact `-(1/(2π)) log d` lower bound on `unitGreenHeat` (`unitGreenHeat_ge_log_lower`,
   `integral_exp_four_pi_unitGreenHeat_ge_log`):** proves the matching logarithmic lower bound on
   the periodic heat-kernel Green's function and deduces the explicit `Ω(-log δ)` lower bound for
   `∫_{T² × T²} exp(4π unitGreenHeat m δ x y) dx dy`.
2. **Sharp `Ω(log N)` breakdown at `β² = 4π` (`critical_4pi_modeCutoff_log_lower`,
   `tendsto_critical_4pi_modeCutoff_L2_atTop`, `tendsto_critical_4pi_heatAction_norm_sq_atTop`,
   `sineGordon_L2_threshold_dichotomy_4pi`):** proves that for every `m > 0` and `θ ∈ ℝ`,
   `c₁(m) log N - c₂(m) ≤ 𝔼[(∫_{T²} :cos(2√π Φ_N + θ): dx)²]` for all `N ≥ 5`, showing that the
   subcritical `β² < 4π` unrenormalized `L²` construction in `SchwingerSineGordonUV` is sharp.

**Scope note:** The `log N` second-moment divergence proves that the unrenormalized vacuum energy
diverges at `β² = 4π`, ruling out unrenormalized `L²` convergence. It does not construct a
continuum non-Gaussian probability measure on distributions `𝒮'(T²)` at `β² = 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-! ### 1. Sharp `-(1 / (2π)) log d` Lower Bound on `unitGreenHeat` & `Ω(-log δ)` Integral -/

private lemma heatKernel1D_ge_zero_mode {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (4 * t)) ≤ heatKernel1D t u := by
  unfold heatKernel1D
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  simpa using Summable.le_tsum (summable_exp_neg_sub_sq ht u) (0 : ℤ)
    (fun _ _ => (Real.exp_pos _).le)

private lemma integrableOn_heatIntegrand_Ioi_pos {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (x y : ℝ × ℝ) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2))
      (Set.Ioi δ) volume := by
  have hdom : IntegrableOn (fun t : ℝ => ((2 * Real.pi * δ)⁻¹ + 8) * Real.exp (-(m ^ 2) * t))
      (Set.Ioi δ) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) δ).const_mul _
  refine hdom.mono' ?_ ?_
  · have hm_f : Measurable (fun t : ℝ =>
        Real.exp (-(m ^ 2) * t) *
          (if 0 < t then heatKernel1D t (x.1 - y.1) else 0) *
          (if 0 < t then heatKernel1D t (x.2 - y.2) else 0)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (measurable_heatKernel1D_pos.comp (measurable_id.prodMk measurable_const))).mul
        (measurable_heatKernel1D_pos.comp (measurable_id.prodMk measurable_const))
    refine hm_f.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hδ ht; simp [ht0]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hδ ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (heatKernel1D_nonneg t _)) (heatKernel1D_nonneg t _))]
    have hK : ∀ u : ℝ, heatKernel1D t u ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ * (1 + Real.sqrt (16 * Real.pi * t)) := fun u => by
      unfold heatKernel1D
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hm1 := heatSum1D_le ht0 (L := 1) le_rfl u
      simp only [Nat.cast_one, one_mul] at hm1
      have he1 : Real.exp (-torusDist1D u ^ 2 / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      linarith
    have hsq2 : (1 + Real.sqrt (16 * Real.pi * t)) ^ 2 ≤ 2 * (1 + 16 * Real.pi * t) := by
      have hr : Real.sqrt (16 * Real.pi * t) ^ 2 = 16 * Real.pi * t := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (1 - Real.sqrt (16 * Real.pi * t))]
    have hinv_le : (4 * Real.pi * t)⁻¹ * (2 * (1 + 16 * Real.pi * t)) ≤ (2 * Real.pi * δ)⁻¹ + 8 := by
      have h1 : (4 * Real.pi * t)⁻¹ * (2 * (1 + 16 * Real.pi * t)) = (2 * Real.pi * t)⁻¹ + 8 := by
        field_simp [Real.pi_ne_zero, ht0.ne']; ring
      rw [h1]
      have h2 : (2 * Real.pi * t)⁻¹ ≤ (2 * Real.pi * δ)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos, ht.out])
      linarith
    have hprod : heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2) ≤ (2 * Real.pi * δ)⁻¹ + 8 := by
      have hm := mul_le_mul (hK (x.1 - y.1)) (hK (x.2 - y.2)) (heatKernel1D_nonneg t _) (by positivity)
      have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)
          ≤ ((Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹) *
            (1 + Real.sqrt (16 * Real.pi * t)) ^ 2 := by linarith [hm, sq (1 + Real.sqrt (16 * Real.pi * t))]
        _ = (4 * Real.pi * t)⁻¹ * (1 + Real.sqrt (16 * Real.pi * t)) ^ 2 := by rw [hsq]
        _ ≤ (4 * Real.pi * t)⁻¹ * (2 * (1 + 16 * Real.pi * t)) :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
        _ ≤ (2 * Real.pi * δ)⁻¹ + 8 := hinv_le
    have := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-(m ^ 2) * t)).le
    linarith [mul_assoc (Real.exp (-(m ^ 2) * t)) (heatKernel1D t (x.1 - y.1)) (heatKernel1D t (x.2 - y.2))]

/-- **Sharp Logarithmic Lower Bound on `unitGreenHeat m δ x y`:**
for every `m > 0`, `δ > 0`, and `x, y : ℝ²` with `d² = (x₁ - y₁)² + (x₂ - y₂)²` satisfying
`δ < d² ≤ 1`,
`-(1 / (4π)) log(d²) - (m² + 1/4) / (4π) ≤ unitGreenHeat m δ x y`. -/
theorem unitGreenHeat_ge_log_lower {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) {x y : ℝ × ℝ}
    (hgt : δ < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)
    (hle : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ 1) :
    -(1 / (4 * Real.pi)) * Real.log ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) -
        (m ^ 2 + 1 / 4) / (4 * Real.pi) ≤
      unitGreenHeat m δ x y := by
  set r2 : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2
  have hr2_pos : 0 < r2 := lt_trans hδ hgt
  let g : ℝ → ℝ := fun t =>
    Real.exp (-(m ^ 2) * t) * heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)
  let h : ℝ → ℝ := fun t =>
    (4 * Real.pi)⁻¹ * t⁻¹ - (m ^ 2 / (4 * Real.pi)) - (r2 / (16 * Real.pi)) * (t ^ 2)⁻¹
  have hg_int : IntegrableOn g (Set.Ioi δ) volume := integrableOn_heatIntegrand_Ioi_pos hm hδ x y
  have hsub : Set.Ioc r2 1 ⊆ Set.Ioi δ := fun t ht => lt_trans hgt ht.1
  have hpt : ∀ t ∈ Set.Ioc r2 1, h t ≤ g t := fun t ht => by
    have ht0 : 0 < t := lt_trans hr2_pos ht.1
    have hK1 := heatKernel1D_ge_zero_mode ht0 (x.1 - y.1)
    have hK2 := heatKernel1D_ge_zero_mode ht0 (x.2 - y.2)
    have hprod := mul_le_mul hK1 hK2 (by positivity) (heatKernel1D_nonneg t _)
    have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp_comb : Real.exp (-(m ^ 2) * t) *
        (Real.exp (-(x.1 - y.1) ^ 2 / (4 * t)) * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t))) =
        Real.exp (-(m ^ 2 * t + r2 / (4 * t))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [r2]; ring
    have hlin : 1 - (m ^ 2 * t + r2 / (4 * t)) ≤ Real.exp (-(m ^ 2 * t + r2 / (4 * t))) := by
      linarith [Real.add_one_le_exp (-(m ^ 2 * t + r2 / (4 * t)))]
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ (4 * Real.pi * t)⁻¹)
    have hmul_eq : (4 * Real.pi * t)⁻¹ * (1 - (m ^ 2 * t + r2 / (4 * t))) = h t := by
      dsimp [h]; field_simp [Real.pi_ne_zero, ht0.ne']; ring
    have hg_ge : (4 * Real.pi * t)⁻¹ * Real.exp (-(m ^ 2 * t + r2 / (4 * t))) ≤ g t := by
      calc (4 * Real.pi * t)⁻¹ * Real.exp (-(m ^ 2 * t + r2 / (4 * t)))
          = Real.exp (-(m ^ 2) * t) *
            (((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(x.1 - y.1) ^ 2 / (4 * t))) *
             ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(x.2 - y.2) ^ 2 / (4 * t)))) := by
            rw [← hexp_comb, ← hsq]; ring
        _ ≤ Real.exp (-(m ^ 2) * t) * (heatKernel1D t (x.1 - y.1) * heatKernel1D t (x.2 - y.2)) :=
            mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
        _ = g t := by dsimp [g]; ring
    linarith
  have hi_inv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume r2 1 :=
    intervalIntegral.intervalIntegrable_inv (fun t ht => by
      rw [Set.uIcc_of_le hle] at ht; exact (lt_of_lt_of_le hr2_pos ht.1).ne') continuousOn_id
  have hi_sq : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume r2 1 :=
    (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht => by
      rw [Set.uIcc_of_le hle] at ht; exact pow_ne_zero 2 (lt_of_lt_of_le hr2_pos ht.1).ne').intervalIntegrable
  have hh_int : IntervalIntegrable h volume r2 1 :=
    ((hi_inv.const_mul _).sub intervalIntegrable_const).sub (hi_sq.const_mul _)
  have hint_sq : ∫ t in r2..1, (t ^ 2)⁻¹ = r2⁻¹ - 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -t⁻¹) (f' := fun t : ℝ => (t ^ 2)⁻¹) (a := r2) (b := 1)
      (fun t ht => by
        rw [Set.uIcc_of_le hle] at ht
        have htne : t ≠ 0 := (lt_of_lt_of_le hr2_pos ht.1).ne'
        simpa [Pi.neg_def, neg_neg] using (hasDerivAt_inv htne).neg) hi_sq
    rw [hftc]; simp; ring
  have hh_val : ∫ t in Set.Ioc r2 1, h t =
      -(1 / (4 * Real.pi)) * Real.log r2 - (m ^ 2 / (4 * Real.pi)) * (1 - r2) -
        (1 - r2) / (16 * Real.pi) := by
    rw [← intervalIntegral.integral_of_le hle]
    dsimp [h]
    rw [intervalIntegral.integral_sub ((hi_inv.const_mul _).sub intervalIntegrable_const)
          (hi_sq.const_mul _),
      intervalIntegral.integral_sub (hi_inv.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_inv_of_pos hr2_pos zero_lt_one, hint_sq,
      one_div, Real.log_inv, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hr2_pos.ne']
  have hmono1 : ∫ t in Set.Ioc r2 1, h t ≤ ∫ t in Set.Ioc r2 1, g t :=
    setIntegral_mono_on hh_int.1 (hg_int.mono_set hsub) measurableSet_Ioc hpt
  have hmono2 : ∫ t in Set.Ioc r2 1, g t ≤ ∫ t in Set.Ioi δ, g t :=
    setIntegral_mono_set hg_int (Eventually.of_forall fun t =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg t _)) (heatKernel1D_nonneg t _))
      (Eventually.of_forall hsub)
  have hrem : -(1 / (4 * Real.pi)) * Real.log r2 - (m ^ 2 + 1 / 4) / (4 * Real.pi) ≤
      ∫ t in Set.Ioc r2 1, h t := by
    rw [hh_val]
    have h1 : 1 - r2 ≤ 1 := by linarith
    have hc : 0 ≤ m ^ 2 / (4 * Real.pi) + 1 / (16 * Real.pi) := by positivity
    have h2 : (m ^ 2 / (4 * Real.pi) + 1 / (16 * Real.pi)) * (1 - r2) ≤
        (m ^ 2 / (4 * Real.pi) + 1 / (16 * Real.pi)) * 1 := mul_le_mul_of_nonneg_left h1 hc
    have h3 : (m ^ 2 / (4 * Real.pi)) * (1 - r2) + (1 - r2) / (16 * Real.pi) =
        (m ^ 2 / (4 * Real.pi) + 1 / (16 * Real.pi)) * (1 - r2) := by ring
    have h4 : (m ^ 2 / (4 * Real.pi) + 1 / (16 * Real.pi)) * 1 = (m ^ 2 + 1 / 4) / (4 * Real.pi) := by ring
    linarith
  change _ ≤ ∫ t in Set.Ioi δ, g t
  exact hrem.trans (hmono1.trans hmono2)

private lemma integral_y2_exp_four_pi_unitGreenHeat_ge {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) {x : ℝ × ℝ} (hx2 : x.2 ∈ Set.Icc (0 : ℝ) (1 / 2))
    {y₁ : ℝ} (hy₁_gt : Real.sqrt δ < y₁ - x.1) (hy₁_le : y₁ - x.1 ≤ 1 / 4) :
    Real.exp (-(m ^ 2 + 1 / 4)) * (2 * (y₁ - x.1))⁻¹ ≤
      ∫ y₂ in (0 : ℝ)..1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) := by
  set v₁ : ℝ := y₁ - x.1
  have hs_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hv₁_pos : 0 < v₁ := lt_trans hs_pos hy₁_gt
  have hcont_g : Continuous (fun y₂ : ℝ => unitGreenHeat m δ x (y₁, y₂)) := by
    have h1 : Continuous (fun y₂ : ℝ => (x, (y₁, y₂))) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def] using (continuous_unitGreenHeat hm hδ).comp h1
  have hcont_y2 : Continuous (fun y₂ : ℝ => Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂))) :=
    Real.continuous_exp.comp (continuous_const.mul hcont_g)
  have hint_01 : IntegrableOn (fun y₂ : ℝ => Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)))
      (Set.Ioc 0 1) volume := (hcont_y2.intervalIntegrable 0 1).1
  have hsub_y2 : Set.Ioc x.2 (x.2 + v₁) ⊆ Set.Ioc (0 : ℝ) 1 := fun y₂ hy₂ =>
    ⟨lt_of_le_of_lt hx2.1 hy₂.1, by linarith [hy₂.2, hx2.2]⟩
  have hpt_y2 : ∀ y₂ ∈ Set.Ioc x.2 (x.2 + v₁),
      Real.exp (-(m ^ 2 + 1 / 4)) * (2 * v₁ ^ 2)⁻¹ ≤
        Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) := fun y₂ hy₂ => by
    set r2 : ℝ := (x.1 - y₁) ^ 2 + (x.2 - y₂) ^ 2
    have hδ_lt_v1sq : δ < v₁ ^ 2 := by
      have := mul_self_lt_mul_self hs_pos.le hy₁_gt
      rwa [Real.mul_self_sqrt hδ.le, ← sq] at this
    have hr2_gt : δ < r2 := by
      have hsq : (x.1 - y₁) ^ 2 = v₁ ^ 2 := by dsimp [v₁]; ring
      dsimp [r2]; linarith [sq_nonneg (x.2 - y₂)]
    have hr2_le2 : r2 ≤ 2 * v₁ ^ 2 := by
      have h2 : |x.2 - y₂| ≤ v₁ := by rw [abs_le]; constructor <;> linarith [hy₂.1, hy₂.2]
      have h2sq : (x.2 - y₂) ^ 2 ≤ v₁ ^ 2 := by nlinarith [sq_abs (x.2 - y₂), abs_nonneg (x.2 - y₂)]
      have hsq : (x.1 - y₁) ^ 2 = v₁ ^ 2 := by dsimp [v₁]; ring
      dsimp [r2]; linarith
    have hr2_le1 : r2 ≤ 1 := by nlinarith
    have hr2_pos : 0 < r2 := lt_trans hδ hr2_gt
    have hgl := unitGreenHeat_ge_log_lower hm hδ (x := x) (y := (y₁, y₂)) hr2_gt hr2_le1
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgl (by positivity : (0 : ℝ) ≤ 4 * Real.pi))
    have hrhs_eq : Real.exp (4 * Real.pi * (-(1 / (4 * Real.pi)) * Real.log r2 - (m ^ 2 + 1 / 4) / (4 * Real.pi))) =
        Real.exp (-(m ^ 2 + 1 / 4)) * r2⁻¹ := by
      have harg : 4 * Real.pi * (-(1 / (4 * Real.pi)) * Real.log r2 - (m ^ 2 + 1 / 4) / (4 * Real.pi)) =
          -(m ^ 2 + 1 / 4) + (-Real.log r2) := by field_simp [Real.pi_ne_zero]; ring
      rw [harg, Real.exp_add, Real.exp_neg (Real.log r2), Real.exp_log hr2_pos]
    rw [hrhs_eq] at hexp_le
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hr2_pos hr2_le2) (Real.exp_pos _).le).trans hexp_le
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h1 : Real.exp (-(m ^ 2 + 1 / 4)) * (2 * v₁)⁻¹ =
      ∫ _y₂ in Set.Ioc x.2 (x.2 + v₁), (Real.exp (-(m ^ 2 + 1 / 4)) * (2 * v₁ ^ 2)⁻¹) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    field_simp [hv₁_pos.ne']; ring
  have h2 : ∫ _y₂ in Set.Ioc x.2 (x.2 + v₁), (Real.exp (-(m ^ 2 + 1 / 4)) * (2 * v₁ ^ 2)⁻¹) ≤
      ∫ y₂ in Set.Ioc x.2 (x.2 + v₁), Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint_01.mono_set hsub_y2) measurableSet_Ioc hpt_y2
  have h3 : ∫ y₂ in Set.Ioc x.2 (x.2 + v₁), Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) ≤
      ∫ y₂ in Set.Ioc 0 1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) :=
    setIntegral_mono_set hint_01
      (Eventually.of_forall fun y₂ => (Real.exp_pos (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂))).le)
      (Eventually.of_forall hsub_y2)
  exact h1.trans_le (h2.trans h3)

private lemma integral_y_exp_four_pi_unitGreenHeat_ge {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδ16 : δ < 1 / 16) {x : ℝ × ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :
    (1 / 4) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4) ≤
      ∫ y in unitSquare, Real.exp (4 * Real.pi * unitGreenHeat m δ x y) := by
  set s : ℝ := Real.sqrt δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ
  have hs_lt : s < 1 / 4 := by
    have h1 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h1 ▸ Real.sqrt_lt_sqrt hδ.le hδ16
  have hcont_g : Continuous (fun y : ℝ × ℝ => unitGreenHeat m δ x y) := by
    have h1 : Continuous (fun y : ℝ × ℝ => (x, y)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def] using (continuous_unitGreenHeat hm hδ).comp h1
  have hcont_y : Continuous (fun y : ℝ × ℝ => Real.exp (4 * Real.pi * unitGreenHeat m δ x y)) :=
    Real.continuous_exp.comp (continuous_const.mul hcont_g)
  have hint_y : IntegrableOn (fun y : ℝ × ℝ => Real.exp (4 * Real.pi * unitGreenHeat m δ x y))
      unitSquare volume :=
    hcont_y.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint_y]
  have hint_y_prod : Integrable (fun y : ℝ × ℝ => Real.exp (4 * Real.pi * unitGreenHeat m δ x y))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_y
  have hint_y1 : IntegrableOn (fun y₁ : ℝ =>
      ∫ y₂ in (0 : ℝ)..1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂))) (Set.Ioc 0 1) volume := by
    have h1 : IntegrableOn (fun y₁ : ℝ => ∫ y₂ in Set.Icc (0 : ℝ) 1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)))
        (Set.Icc (0 : ℝ) 1) volume := hint_y_prod.integral_prod_left
    have hrew : (fun y₁ : ℝ => ∫ y₂ in Set.Icc (0 : ℝ) 1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂))) =
        fun y₁ => ∫ y₂ in (0 : ℝ)..1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) := funext fun y₁ => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h2 : IntegrableOn (fun y₁ : ℝ => ∫ y₂ in (0 : ℝ)..1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)))
        (Set.Icc (0 : ℝ) 1) volume := hrew ▸ h1
    exact h2.mono_set Set.Ioc_subset_Icc_self
  have hsub_y1 : Set.Ioc (x.1 + s) (x.1 + 1 / 4) ⊆ Set.Ioc (0 : ℝ) 1 := fun y₁ hy₁ =>
    ⟨by linarith [hx.1.1, hs_pos, hy₁.1], by linarith [hx.1.2, hy₁.2]⟩
  have hinv_int : IntervalIntegrable (fun y₁ : ℝ => Real.exp (-(m ^ 2 + 1 / 4)) * (2 * (y₁ - x.1))⁻¹)
      volume (x.1 + s) (x.1 + 1 / 4) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) ?_)
    intro y₁ hy₁; rw [Set.uIcc_of_le (by linarith)] at hy₁; linarith [hy₁.1, hs_pos]
  have hinv_val : ∫ y₁ in Set.Ioc (x.1 + s) (x.1 + 1 / 4),
      Real.exp (-(m ^ 2 + 1 / 4)) * (2 * (y₁ - x.1))⁻¹ =
      (1 / 4) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4) := by
    rw [← intervalIntegral.integral_of_le (by linarith : x.1 + s ≤ x.1 + 1 / 4),
      intervalIntegral.integral_const_mul]
    have hrew : (fun y₁ : ℝ => (2 * (y₁ - x.1))⁻¹) = fun y₁ => (2 : ℝ)⁻¹ * (y₁ - x.1)⁻¹ :=
      funext fun y₁ => mul_inv 2 (y₁ - x.1)
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) x.1,
      show x.1 + s - x.1 = s by ring, show x.1 + 1 / 4 - x.1 = 1 / 4 by ring,
      integral_inv_of_pos hs_pos (by norm_num : (0 : ℝ) < 1 / 4),
      Real.log_div (by norm_num) hs_pos.ne', one_div, Real.log_inv, Real.log_sqrt hδ.le]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h2 : ∫ y₁ in Set.Ioc (x.1 + s) (x.1 + 1 / 4),
        Real.exp (-(m ^ 2 + 1 / 4)) * (2 * (y₁ - x.1))⁻¹ ≤
      ∫ y₁ in Set.Ioc (x.1 + s) (x.1 + 1 / 4),
        ∫ y₂ in (0 : ℝ)..1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) :=
    setIntegral_mono_on hinv_int.1 (hint_y1.mono_set hsub_y1) measurableSet_Ioc fun y₁ hy₁ =>
      integral_y2_exp_four_pi_unitGreenHeat_ge hm hδ hx.2 (by linarith [hy₁.1]) (by linarith [hy₁.2])
  have h3 : ∫ y₁ in Set.Ioc (x.1 + s) (x.1 + 1 / 4),
        ∫ y₂ in (0 : ℝ)..1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) ≤
      ∫ y₁ in Set.Ioc 0 1,
        ∫ y₂ in (0 : ℝ)..1, Real.exp (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂)) :=
    setIntegral_mono_set hint_y1
      (Eventually.of_forall fun y₁ =>
        intervalIntegral.integral_nonneg zero_le_one fun y₂ _ =>
          (Real.exp_pos (4 * Real.pi * unitGreenHeat m δ x (y₁, y₂))).le)
      (Eventually.of_forall hsub_y1)
  exact hinv_val.symm.trans_le (h2.trans h3)

/-- **Explicit `Ω(-log δ)` Lower Bound on `∫_{T² × T²} exp(4π unitGreenHeat m δ x y) dx dy`:**
for every `m > 0` and `0 < δ < 1 / 16`,
`(1 / 16) * exp(-(m² + 1/4)) * (-log δ - 2 log 4) ≤ ∫_{T² × T²} exp(4π unitGreenHeat m δ x y)`. -/
theorem integral_exp_four_pi_unitGreenHeat_ge_log {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδ16 : δ < 1 / 16) :
    (1 / 16) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4) ≤
      ∫ p in unitSquare ×ˢ unitSquare, Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2) := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_unitGreenHeat hm hδ))
  have hint : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2))
      (unitSquare ×ˢ unitSquare) volume :=
    hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2))
      ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint
  have houter_int : IntegrableOn (fun x : ℝ × ℝ =>
      ∫ y in unitSquare, Real.exp (4 * Real.pi * unitGreenHeat m δ x y)) unitSquare volume :=
    hint_prod.integral_prod_left
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hhalf_sub : Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2) ⊆ unitSquare := fun x hx =>
    ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
  have hvol_half : volume (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 4) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc (1 / 16) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4)
      = (1 / 4) * ((1 / 4) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4)) := by ring
    _ = ∫ _x in Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2),
          ((1 / 4) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4)) := by
        rw [setIntegral_const, Measure.real_def, hvol_half, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    _ ≤ ∫ x in Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2),
          ∫ y in unitSquare, Real.exp (4 * Real.pi * unitGreenHeat m δ x y) :=
        setIntegral_mono_on (integrableOn_const (by rw [hvol_half]; exact ENNReal.ofReal_ne_top))
          (houter_int.mono_set hhalf_sub) (measurableSet_Icc.prod measurableSet_Icc)
          fun x hx => integral_y_exp_four_pi_unitGreenHeat_ge hm hδ hδ16 hx
    _ ≤ ∫ x in unitSquare, ∫ y in unitSquare, Real.exp (4 * Real.pi * unitGreenHeat m δ x y) :=
        setIntegral_mono_set houter_int (Eventually.of_forall fun _ =>
          setIntegral_nonneg measurableSet_unitSquare fun _ _ => (Real.exp_pos _).le)
          (Eventually.of_forall hhalf_sub)

/-! ### 2. Sharp `β² = 4π` `L²` Divergence & Threshold Dichotomy Theorem -/

/-- Explicit positive coefficient in the `β² = 4π` logarithmic lower bound for mode-cutoff `L²`. -/
def criticalLogCoeff (m : ℝ) : ℝ :=
  (1 / 16) * Real.exp (-(m ^ 2 + 1 / 4 + 4 / Real.pi ^ 3))

/-- Explicit additive offset in the `β² = 4π` logarithmic lower bound for mode-cutoff `L²`. -/
def criticalLogOffset (m : ℝ) : ℝ :=
  criticalLogCoeff m * Real.log 4 + (1 / 2) * Real.exp (4 / Real.pi ^ 3)

theorem criticalLogCoeff_pos (m : ℝ) : 0 < criticalLogCoeff m := by
  unfold criticalLogCoeff; positivity

/-- **Sharp `Ω(log N)` Lower Bound at `β² = 4π` (Mode-Cutoff Second Moment):**
for every `m > 0`, every vacuum angle `θ ∈ ℝ`, and every `N ≥ 5`,
`criticalLogCoeff m * Real.log N - criticalLogOffset m ≤ 𝔼[(∫_{T²} :cos(2√π Φ_N + θ): dx)²]`. -/
theorem critical_4pi_modeCutoff_log_lower {m : ℝ} (hm : 0 < m) (θ : ℝ) {N : ℕ} (hN : 5 ≤ N) :
    criticalLogCoeff m * Real.log (N : ℝ) - criticalLogOffset m ≤
      ∫ ω, (sineGordonActionCutoff m N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm := by
  set δ : ℝ := ((N : ℝ) ^ 2)⁻¹
  have hN1 : 1 ≤ N := by omega
  have hδ : 0 < δ := by positivity
  have hδ16 : δ < 1 / 16 := by
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsq : (16 : ℝ) < (N : ℝ) ^ 2 := by nlinarith
    dsimp [δ]; rw [one_div]; exact inv_strictAnti₀ (by norm_num) hsq
  have hanti : ∫ ω, (sineGordonHeatCutoff m δ N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm ≤
      ∫ ω, (sineGordonActionCutoff m N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm := by
    have h := integral_sineGordonHeatCutoff_sq_anti_delta hm hδ.le N colemanBeta θ
    simpa [sineGordonHeatCutoff_zero_eq] using h
  have hexact : ∫ ω, (sineGordonHeatCutoff m δ N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm =
      (1 / 2) * ∫ p in unitSquare ×ˢ unitSquare,
        (Real.exp (4 * Real.pi * heatCov m δ N p.1 p.2) +
          Real.cos (2 * θ) * Real.exp (-(4 * Real.pi * heatCov m δ N p.1 p.2))) := by
    have hsq : (fun ω => (sineGordonHeatCutoff m δ N colemanBeta θ ω) ^ 2) =
        fun ω => sineGordonHeatCutoff m δ N colemanBeta θ ω * sineGordonHeatCutoff m δ N colemanBeta θ ω :=
      funext fun ω => sq _
    rw [hsq, integral_sineGordonHeatCutoff_mul hm δ δ le_rfl colemanBeta θ,
      show (δ + δ) / 2 = δ by ring, colemanBeta_sq]
  have hpt_lower : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      Real.exp (-(4 / Real.pi ^ 3)) * Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2) -
        Real.exp (4 / Real.pi ^ 3) ≤
      Real.exp (4 * Real.pi * heatCov m δ N p.1 p.2) +
        Real.cos (2 * θ) * Real.exp (-(4 * Real.pi * heatCov m δ N p.1 p.2)) := fun p => by
    have htail := abs_unitGreenHeat_sub_heatCov_le hm hN1 p.1 p.2
    have hcov_ge : unitGreenHeat m δ p.1 p.2 - 1 / Real.pi ^ 4 ≤ heatCov m δ N p.1 p.2 := by
      linarith [(abs_le.mp htail).2]
    have hpi4 : 4 * Real.pi * (1 / Real.pi ^ 4) = 4 / Real.pi ^ 3 := by
      field_simp [Real.pi_ne_zero]
    have hpos_term : Real.exp (-(4 / Real.pi ^ 3)) * Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2) ≤
        Real.exp (4 * Real.pi * heatCov m δ N p.1 p.2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hcov_ge (by positivity : (0 : ℝ) ≤ 4 * Real.pi)])
    have hneg_ge : -(1 / Real.pi ^ 4) ≤ heatCov m δ N p.1 p.2 := by
      linarith [unitGreenHeat_nonneg m δ p.1 p.2]
    have hexp_neg : Real.exp (-(4 * Real.pi * heatCov m δ N p.1 p.2)) ≤ Real.exp (4 / Real.pi ^ 3) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hneg_ge (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
      linarith
    have hcos_term : -Real.exp (4 / Real.pi ^ 3) ≤
        Real.cos (2 * θ) * Real.exp (-(4 * Real.pi * heatCov m δ N p.1 p.2)) := by
      have hc := (abs_le.mp (Real.abs_cos_le_one (2 * θ))).1
      have h1 := mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(4 * Real.pi * heatCov m δ N p.1 p.2))).le
      linarith
    linarith
  have hcomp : IsCompact (unitSquare ×ˢ unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hcont_cov : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => heatCov m δ N p.1 p.2) :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul ((continuous_fourierBasis2D k).comp continuous_fst)).mul
        ((continuous_fourierBasis2D k).comp continuous_snd))
  have hint_g : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.exp (-(4 / Real.pi ^ 3)) * Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2))
      (unitSquare ×ˢ unitSquare) volume :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_unitGreenHeat hm hδ)))).continuousOn.integrableOn_compact hcomp
  have hvol : volume (unitSquare ×ˢ unitSquare) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, mul_one]
  have hint_c : IntegrableOn (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (4 / Real.pi ^ 3))
      (unitSquare ×ˢ unitSquare) volume :=
    integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)
  have hint_rhs : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.exp (4 * Real.pi * heatCov m δ N p.1 p.2) +
        Real.cos (2 * θ) * Real.exp (-(4 * Real.pi * heatCov m δ N p.1 p.2)))
      (unitSquare ×ˢ unitSquare) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul hcont_cov)).add
      (continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul hcont_cov).neg)))).continuousOn.integrableOn_compact hcomp
  have hint_mono := setIntegral_mono_on (hint_g.sub hint_c) hint_rhs
    (measurableSet_unitSquare.prod measurableSet_unitSquare) fun p _ => hpt_lower p
  dsimp only [Pi.sub_apply] at hint_mono
  have hint_split : ∫ p in unitSquare ×ˢ unitSquare,
      (Real.exp (-(4 / Real.pi ^ 3)) * Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2) -
        Real.exp (4 / Real.pi ^ 3)) =
      Real.exp (-(4 / Real.pi ^ 3)) *
        (∫ p in unitSquare ×ˢ unitSquare, Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2)) -
      Real.exp (4 / Real.pi ^ 3) := by
    rw [integral_sub hint_g hint_c, integral_const_mul, setIntegral_const, Measure.real_def, hvol]
    simp
  have hgreen := integral_exp_four_pi_unitGreenHeat_ge_log hm hδ hδ16
  have hlogδ : -Real.log δ = 2 * Real.log (N : ℝ) := by
    dsimp [δ]; rw [Real.log_inv, neg_neg, Real.log_pow, Nat.cast_ofNat]
  rw [hlogδ] at hgreen
  have hexp_comb : Real.exp (-(4 / Real.pi ^ 3)) * Real.exp (-(m ^ 2 + 1 / 4)) =
      Real.exp (-(m ^ 2 + 1 / 4 + 4 / Real.pi ^ 3)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hgreen (Real.exp_pos (-(4 / Real.pi ^ 3))).le
  have hlhs_simp : (1 / 2) * (Real.exp (-(4 / Real.pi ^ 3)) *
      ((1 / 16) * Real.exp (-(m ^ 2 + 1 / 4)) * (2 * Real.log (N : ℝ) - 2 * Real.log 4)) -
      Real.exp (4 / Real.pi ^ 3)) =
      criticalLogCoeff m * Real.log (N : ℝ) - criticalLogOffset m := by
    unfold criticalLogOffset criticalLogCoeff
    calc (1 / 2) * (Real.exp (-(4 / Real.pi ^ 3)) *
          ((1 / 16) * Real.exp (-(m ^ 2 + 1 / 4)) * (2 * Real.log (N : ℝ) - 2 * Real.log 4)) -
          Real.exp (4 / Real.pi ^ 3))
        = (1 / 16) * (Real.exp (-(4 / Real.pi ^ 3)) * Real.exp (-(m ^ 2 + 1 / 4))) *
          (Real.log (N : ℝ) - Real.log 4) - (1 / 2) * Real.exp (4 / Real.pi ^ 3) := by ring
      _ = _ := by rw [hexp_comb]; ring
  linarith [hanti, hexact, hint_mono, hint_split, hmul, hlhs_simp]

/-- **Sharp `L²` Divergence of Mode-Cutoff Sine–Gordon at `β² = 4π` as `N → ∞`.** -/
theorem tendsto_critical_4pi_modeCutoff_L2_atTop {m : ℝ} (hm : 0 < m) (θ : ℝ) :
    Tendsto (fun N : ℕ => ∫ ω, (sineGordonActionCutoff m N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm)
      atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => criticalLogCoeff m * Real.log (N : ℝ) - criticalLogOffset m)
      atTop atTop := by
    have h1 := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (criticalLogCoeff_pos m)).atTop_add (tendsto_const_nhds (x := -criticalLogOffset m))
    simpa [sub_eq_add_neg] using h1
  exact tendsto_atTop_mono' atTop
    (eventually_ge_atTop 5 |>.mono fun N hN => critical_4pi_modeCutoff_log_lower hm θ hN) hlog

/-- **Sharp `L²` Divergence of Heat-Kernel Regularized Sine–Gordon at `β² = 4π` as `δ → 0⁺`.** -/
theorem tendsto_critical_4pi_heatAction_norm_sq_atTop {m : ℝ} (hm : 0 < m) (θ : ℝ) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then ‖sineGordonHeatAction m hm δ hδ colemanBeta θ‖ ^ 2 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlow : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 32) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4) - 1 / 2 ≤
        if hδ : 0 < δ then ‖sineGordonHeatAction m hm δ hδ colemanBeta θ‖ ^ 2 else 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with δ hδ
    rw [dif_pos hδ.1, ← real_inner_self_eq_norm_sq,
      inner_sineGordonHeatAction hm hδ.1 hδ.1 colemanBeta θ,
      show (δ + δ) / 2 = δ by ring]
    unfold sineGordonHeatKernelInt
    rw [colemanBeta_sq]
    have hcomp : IsCompact (unitSquare ×ˢ unitSquare) :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    have hvol : volume (unitSquare ×ˢ unitSquare) = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, mul_one]
    have hp : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2))
        (unitSquare ×ˢ unitSquare) volume :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_unitGreenHeat hm hδ.1))).continuousOn.integrableOn_compact hcomp
    have hn : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.cos (2 * θ) * Real.exp (-(4 * Real.pi * unitGreenHeat m δ p.1 p.2)))
        (unitSquare ×ˢ unitSquare) volume :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_unitGreenHeat hm hδ.1)).neg))).continuousOn.integrableOn_compact hcomp
    rw [integral_add hp hn]
    have hneg_ge : (-1 : ℝ) ≤ ∫ p in unitSquare ×ˢ unitSquare,
        Real.cos (2 * θ) * Real.exp (-(4 * Real.pi * unitGreenHeat m δ p.1 p.2)) := by
      calc (-1 : ℝ) = ∫ _p in unitSquare ×ˢ unitSquare, (-1 : ℝ) := by
            rw [setIntegral_const, Measure.real_def, hvol]; simp
        _ ≤ _ := setIntegral_mono_on (integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)) hn
            (measurableSet_unitSquare.prod measurableSet_unitSquare) fun p _ => by
            have he : Real.exp (-(4 * Real.pi * unitGreenHeat m δ p.1 p.2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (unitGreenHeat_nonneg m δ p.1 p.2)))
            have hc := (abs_le.mp (Real.abs_cos_le_one (2 * θ))).1
            nlinarith [Real.exp_pos (-(4 * Real.pi * unitGreenHeat m δ p.1 p.2))]
    linarith [integral_exp_four_pi_unitGreenHeat_ge_log hm hδ.1 hδ.2]
  have hlim : Tendsto (fun δ : ℝ =>
      (1 / 32) * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4) - 1 / 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hneglog : Tendsto (fun δ : ℝ => -Real.log δ) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h1 := (hneglog.atTop_add (tendsto_const_nhds (x := -(2 * Real.log 4)))).const_mul_atTop
      (by positivity : 0 < (1 / 32 : ℝ) * Real.exp (-(m ^ 2 + 1 / 4)))
    simpa [sub_eq_add_neg] using h1.atTop_add (tendsto_const_nhds (x := -(1 / 2 : ℝ)))
  exact tendsto_atTop_mono' _ hlow hlim

/-- **Headline Exact `β² = 4π` `L²` Threshold Dichotomy Theorem on `T²`:**
for every `m > 0` and every vacuum angle `θ ∈ ℝ`:
1. (**Subcritical `β² < 4π`:**) the mode-cutoff second moments are uniformly bounded by the
   finite continuum limit `sineGordonHeatKernelInt m 0 β θ` for all `N : ℕ`.
2. (**Critical `β² = 4π`:**) at `β = colemanBeta = 2√π`, the unrenormalized mode-cutoff second
   moments diverge logarithmically (`c₁(m) log N - c₂(m) ≤ 𝔼[V_N²] → +∞`), and the heat-kernel
   `L²` norms diverge logarithmically as `δ → 0⁺`. -/
theorem sineGordon_L2_threshold_dichotomy_4pi {m : ℝ} (hm : 0 < m) (θ : ℝ) :
    (∀ β : ℝ, β ^ 2 < 4 * Real.pi → ∀ N : ℕ,
      ∫ ω, (sineGordonActionCutoff m N β θ ω) ^ 2 ∂gffMeasure m hm ≤
        sineGordonHeatKernelInt m 0 β θ) ∧
    (∀ N : ℕ, 5 ≤ N →
      criticalLogCoeff m * Real.log (N : ℝ) - criticalLogOffset m ≤
        ∫ ω, (sineGordonActionCutoff m N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm) ∧
    Tendsto (fun N : ℕ => ∫ ω, (sineGordonActionCutoff m N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm)
      atTop atTop ∧
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then ‖sineGordonHeatAction m hm δ hδ colemanBeta θ‖ ^ 2 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  ⟨fun _ hβ N => integral_sineGordonActionCutoff_sq_le_subcritical hm hβ θ N,
   fun _ hN => critical_4pi_modeCutoff_log_lower hm θ hN,
   tendsto_critical_4pi_modeCutoff_L2_atTop hm θ,
   tendsto_critical_4pi_heatAction_norm_sq_atTop hm θ⟩

/-- Non-vacuity witness at `m = 1, θ = 0`: verifies positivity of `criticalLogCoeff 1`,
subcritical uniform bound at `β = 1`, and critical `β² = 4π` divergence. -/
theorem critical_threshold_4pi_nonvacuity_check :
    0 < criticalLogCoeff 1 ∧
    (∀ N : ℕ, ∫ ω, (sineGordonActionCutoff 1 N 1 0 ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
      sineGordonHeatKernelInt 1 0 1 0) ∧
    Tendsto (fun N : ℕ => ∫ ω, (sineGordonActionCutoff 1 N colemanBeta 0 ω) ^ 2
      ∂gffMeasure 1 zero_lt_one) atTop atTop :=
  ⟨criticalLogCoeff_pos 1,
   fun N => integral_sineGordonActionCutoff_sq_le_subcritical zero_lt_one
     (by linarith [Real.two_le_pi]) 0 N,
   tendsto_critical_4pi_modeCutoff_L2_atTop zero_lt_one 0⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
