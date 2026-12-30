/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.TorusHeatKernelProps

/-!
# Exact Heat-Semigroup Convolution and Subcritical Integrability of `G₀^{T²}`

Establishes the analytic comparison and heat-kernel convolution bridge for the continuum massless
torus Green's function `torusMasslessGreen 1 1`:

1. **Subcritical exponential & `L¹` integrability (`torusMasslessGreen_le_unitGreenHeat_add`,
   `integrableOn_exp_beta_sq_torusMasslessGreen`, `integrableOn_torusMasslessGreen`):**
   bounds `torusMasslessGreen 1 1 (x - y)` above by `unitGreenHeat 1 0 x y + C`, deducing
   `L¹(T² × T²)` integrability of `exp(β² torusMasslessGreen 1 1 (x - y))` for every `β² < 4π`
   and of `torusMasslessGreen 1 1 (x - y)`.
2. **Exact heat-semigroup convolution (`integral_torusMasslessGreen_heatConv`):** proves for every
   `δ > 0` and `x, y ∈ ℝ²` that
   `∫_{T² × T²} G₀^{T²}(u - v) K_{δ/2}(x - u) K_{δ/2}(y - v) du dv = torusMasslessGreenHeat δ x y`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

private def heatTailSum : ℝ := ∑' k : ℤ × ℤ, Real.exp (-lapEigRect 1 1 k)

private lemma heatTailSum_pos : 0 < heatTailSum := by
  unfold heatTailSum
  exact lt_of_lt_of_le (Real.exp_pos _)
    (Summable.le_tsum ((summable_exp_neg_lapEigRect_one zero_lt_one).congr fun _ => by simp) (0, 0)
      (fun _ _ => (Real.exp_pos _).le))

private lemma torusHeatKernel_one_sub_one_abs_le {t : ℝ} (ht : 1 ≤ t) (d : ℝ × ℝ) :
    |torusHeatKernel 1 1 d t - 1| ≤ Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * heatTailSum := by
  have ht0 : 0 < t := by linarith
  rw [torusHeatKernel_one_sub_one_eq_tsum d ht0, ← Real.norm_eq_abs, heatTailSum, ← tsum_mul_left]
  have hdom : Summable (fun k : ℤ × ℤ => Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * Real.exp (-lapEigRect 1 1 k)) :=
    ((summable_exp_neg_lapEigRect_one zero_lt_one).congr fun _ => by simp).mul_left _
  have hpt : ∀ k : ℤ × ℤ,
      ‖if k = (0, 0) then (0 : ℝ) else
        Real.exp (-lapEigRect 1 1 k * t) * Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 + (k.2 : ℝ) * d.2))‖ ≤
      Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * Real.exp (-lapEigRect 1 1 k) := fun k => by
    split_ifs with hk
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [lapEigRect_one_ge hk])
  have hf_sum := hdom.of_norm_bounded hpt
  exact (norm_tsum_le_tsum_norm hf_sum.norm).trans (Summable.tsum_le_tsum hpt hf_sum.norm hdom)

private lemma integral_Ioi_heatTail_abs_le {a : ℝ} (ha : 1 ≤ a) (d : ℝ × ℝ)
    (hint : IntegrableOn (fun t : ℝ => torusHeatKernel 1 1 d t - 1) (Set.Ioi a) volume) :
    |∫ t in Set.Ioi a, (torusHeatKernel 1 1 d t - 1)| ≤ (4 * Real.pi ^ 2)⁻¹ * heatTailSum := by
  have hrew : (fun t : ℝ => Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * heatTailSum) =
      fun t => (Real.exp (4 * Real.pi ^ 2) * heatTailSum) * Real.exp (-(4 * Real.pi ^ 2) * t) := funext fun t => by
    rw [show Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) =
        Real.exp (4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t) by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * heatTailSum) (Set.Ioi 1) volume := by
    rw [hrew]; exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 1).const_mul _
  have heval : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * heatTailSum =
      (4 * Real.pi ^ 2)⁻¹ * heatTailSum := by
    rw [hrew, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 1]
    have hc : Real.exp (4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * 1) = 1 := by rw [← Real.exp_add]; simp
    have hneg : -Real.exp (-(4 * Real.pi ^ 2) * 1) / -(4 * Real.pi ^ 2) =
        Real.exp (-(4 * Real.pi ^ 2) * 1) * (4 * Real.pi ^ 2)⁻¹ := by ring
    rw [hneg]; linear_combination (heatTailSum * (4 * Real.pi ^ 2)⁻¹) * hc
  calc |∫ t in Set.Ioi a, (torusHeatKernel 1 1 d t - 1)|
      ≤ ∫ t in Set.Ioi a, |torusHeatKernel 1 1 d t - 1| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t : ℝ => torusHeatKernel 1 1 d t - 1)
    _ ≤ ∫ t in Set.Ioi a, Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * heatTailSum :=
        setIntegral_mono_on hint.abs (hdom.mono_set fun _ ht => lt_of_le_of_lt ha ht) measurableSet_Ioi
          fun t ht => torusHeatKernel_one_sub_one_abs_le (le_trans ha (le_of_lt ht)) d
    _ ≤ ∫ t in Set.Ioi 1, Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * heatTailSum :=
        setIntegral_mono_set hdom (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le heatTailSum_pos.le)
          (Eventually.of_forall fun _ ht => lt_of_le_of_lt ha ht)
    _ = (4 * Real.pi ^ 2)⁻¹ * heatTailSum := heval

/-- Explicit uniform constant bounding `torusMasslessGreen 1 1 (x - y) - unitGreenHeat 1 0 x y`. -/
def masslessVsMassiveConst : ℝ :=
  (4 * Real.pi)⁻¹ * (1 + Real.sqrt (16 * Real.pi)) ^ 2 + (4 * Real.pi ^ 2)⁻¹ * heatTailSum

lemma masslessVsMassiveConst_pos : 0 < masslessVsMassiveConst := by
  unfold masslessVsMassiveConst; have := heatTailSum_pos; positivity

private lemma t_mul_torusHeatKernel_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (d : ℝ × ℝ) :
    t * torusHeatKernel 1 1 d t ≤ (4 * Real.pi)⁻¹ * (1 + Real.sqrt (16 * Real.pi)) ^ 2 := by
  have hK : ∀ u : ℝ, Phi42D.heatKernel1D t u ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ * (1 + Real.sqrt (16 * Real.pi)) := fun u => by
    unfold Phi42D.heatKernel1D
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hm := heatSum1D_le ht0 (L := 1) le_rfl u; simp only [Nat.cast_one, one_mul] at hm
    have he1 : Real.exp (-torusDist1D u ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    linarith [Real.sqrt_le_sqrt (show 16 * Real.pi * t ≤ 16 * Real.pi by nlinarith [Real.pi_pos])]
  rw [show torusHeatKernel 1 1 d t = Phi42D.heatKernel1D t d.1 * Phi42D.heatKernel1D t d.2 by
    have h := torusHeatKernel_one_eq_phi4_mul d (0, 0) ht0
    rwa [show d - (0, 0) = d by ext <;> simp, sub_zero, sub_zero] at h]
  have hp := mul_le_mul (hK d.1) (hK d.2) (heatKernel1D_nonneg t _) (by positivity)
  have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc t * (Phi42D.heatKernel1D t d.1 * Phi42D.heatKernel1D t d.2)
      ≤ t * (((Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹) *
          (1 + Real.sqrt (16 * Real.pi)) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hp, sq (1 + Real.sqrt (16 * Real.pi))]) ht0.le
    _ = (t * (4 * Real.pi * t)⁻¹) * (1 + Real.sqrt (16 * Real.pi)) ^ 2 := by rw [hsq]; ring
    _ = (4 * Real.pi)⁻¹ * (1 + Real.sqrt (16 * Real.pi)) ^ 2 := by congr 1; field_simp [Real.pi_ne_zero, ht0.ne']

private lemma torusMasslessGreen_one_eq_heat_integral {d : ℝ × ℝ} (hd : NotInTorusLattice 1 1 d) :
    IntegrableOn (fun t : ℝ => torusHeatKernel 1 1 d t - 1) (Set.Ioi (0 : ℝ)) volume ∧
    torusMasslessGreen 1 1 d = ∫ t in Set.Ioi (0 : ℝ), (torusHeatKernel 1 1 d t - 1) := by
  simpa only [mul_one, div_one] using torusMasslessGreen_eq_heat_integral zero_lt_one zero_lt_one hd

/-- Uniform upper bound `torusMasslessGreen 1 1 (x - y) ≤ unitGreenHeat 1 0 x y + masslessVsMassiveConst`. -/
theorem torusMasslessGreen_le_unitGreenHeat_add {x y : ℝ × ℝ}
    (hd : NotInTorusLattice 1 1 (x - y)) :
    torusMasslessGreen 1 1 (x - y) ≤ unitGreenHeat 1 0 x y + masslessVsMassiveConst := by
  have hpair := torusMasslessGreen_one_eq_heat_integral hd
  have hd_pos : 0 < physTorusDist 1 x y := by
    unfold physTorusDist; rw [Nat.cast_one, one_mul]
    by_contra h0; push Not at h0
    have hnn : 0 ≤ torusDist1D (x.1 - y.1) ^ 2 + torusDist1D (x.2 - y.2) ^ 2 := by positivity
    have hle0 : torusDist1D (x.1 - y.1) ^ 2 + torusDist1D (x.2 - y.2) ^ 2 ≤ 0 := by
      have hsr := Real.sqrt_nonneg (torusDist1D (x.1 - y.1) ^ 2 + torusDist1D (x.2 - y.2) ^ 2)
      have hsq' := Real.sq_sqrt hnn
      nlinarith
    have hsq : torusDist1D (x.1 - y.1) ^ 2 + torusDist1D (x.2 - y.2) ^ 2 = 0 := le_antisymm hle0 hnn
    have h1 : torusDist1D (x.1 - y.1) = 0 := by nlinarith [sq_nonneg (torusDist1D (x.1 - y.1)), sq_nonneg (torusDist1D (x.2 - y.2))]
    have h2 : torusDist1D (x.2 - y.2) = 0 := by nlinarith [sq_nonneg (torusDist1D (x.1 - y.1)), sq_nonneg (torusDist1D (x.2 - y.2))]
    unfold torusDist1D at h1 h2
    exact hd (-round (x.1 - y.1), -round (x.2 - y.2)) (Prod.ext
      (by simp only [Prod.fst_sub, Int.cast_neg, mul_one]; linarith [abs_eq_zero.mp h1])
      (by simp only [Prod.snd_sub, Int.cast_neg, mul_one]; linarith [abs_eq_zero.mp h2]))
  rw [hpair.2]
  have hint_01 : IntegrableOn (fun t : ℝ => torusHeatKernel 1 1 (x - y) t - 1) (Set.Ioc 0 1) volume :=
    hpair.1.mono_set (fun _ ht => ht.1)
  have hint_1i : IntegrableOn (fun t : ℝ => torusHeatKernel 1 1 (x - y) t - 1) (Set.Ioi 1) volume :=
    hpair.1.mono_set (fun _ (ht : _ ∈ Set.Ioi (1 : ℝ)) => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_01 hint_1i]
  have hmass_int := integrableOn_heatIntegrand_Ioi_zero zero_lt_one hd_pos
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) 1, (torusHeatKernel 1 1 (x - y) t - 1) ≤
      unitGreenHeat 1 0 x y + (4 * Real.pi)⁻¹ * (1 + Real.sqrt (16 * Real.pi)) ^ 2 := by
    have hI01 : ∫ t in Set.Ioc (0 : ℝ) 1, (torusHeatKernel 1 1 (x - y) t - 1) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-(1 : ℝ) ^ 2 * t) * Phi42D.heatKernel1D t (x.1 - y.1) *
          Phi42D.heatKernel1D t (x.2 - y.2) + (4 * Real.pi)⁻¹ * (1 + Real.sqrt (16 * Real.pi)) ^ 2) := by
      refine setIntegral_mono_on hint_01 ((hmass_int.mono_set fun _ ht => ht.1).add (integrableOn_const (by simp)))
        measurableSet_Ioc fun t ht => ?_
      have hdiff := mul_le_mul_of_nonneg_right (show 1 - Real.exp (-t) ≤ t by linarith [Real.add_one_le_exp (-t)])
        (torusHeatKernel_nonneg zero_lt_one zero_lt_one (x - y) ht.1)
      have hbd := t_mul_torusHeatKernel_le ht.1 ht.2 (x - y)
      rw [torusHeatKernel_one_eq_phi4_mul x y ht.1] at hdiff hbd ⊢
      simp only [one_pow, neg_mul, one_mul, mul_assoc]; linarith
    have hadd : ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp (-(1 : ℝ) ^ 2 * t) * Phi42D.heatKernel1D t (x.1 - y.1) *
          Phi42D.heatKernel1D t (x.2 - y.2) + (4 * Real.pi)⁻¹ * (1 + Real.sqrt (16 * Real.pi)) ^ 2) =
        (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-(1 : ℝ) ^ 2 * t) * Phi42D.heatKernel1D t (x.1 - y.1) *
          Phi42D.heatKernel1D t (x.2 - y.2)) + (4 * Real.pi)⁻¹ * (1 + Real.sqrt (16 * Real.pi)) ^ 2 := by
      rw [integral_add (hmass_int.mono_set fun _ ht => ht.1) (integrableOn_const (by simp)),
        setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    have hmono : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-(1 : ℝ) ^ 2 * t) * Phi42D.heatKernel1D t (x.1 - y.1) *
          Phi42D.heatKernel1D t (x.2 - y.2) ≤ unitGreenHeat 1 0 x y :=
      setIntegral_mono_set hmass_int
        (Eventually.of_forall fun t => mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel1D_nonneg t _))
          (heatKernel1D_nonneg t _)) (Eventually.of_forall fun _ ht => ht.1)
    exact hI01.trans (hadd.le.trans (by gcongr))
  have hpart2 := (le_abs_self _).trans (integral_Ioi_heatTail_abs_le le_rfl (x - y) hint_1i)
  unfold masslessVsMassiveConst; linarith

lemma ae_notInTorusLattice_unitSquare :
    ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(volume.restrict (unitSquare ×ˢ unitSquare)),
      NotInTorusLattice 1 1 (p.1 - p.2) := by
  filter_upwards [ae_physTorusDist_one_pos] with p hp k hk
  have h1 : p.1.1 - p.2.1 = -(k.1 : ℝ) := by
    have := congrArg Prod.fst hk; simp only [Prod.fst_sub, mul_one] at this; linarith
  have h2 : p.1.2 - p.2.2 = -(k.2 : ℝ) := by
    have := congrArg Prod.snd hk; simp only [Prod.snd_sub, mul_one] at this; linarith
  have htd1 : torusDist1D (p.1.1 - p.2.1) = 0 := by
    unfold torusDist1D; rw [h1, show (-(k.1 : ℝ)) = ((-k.1 : ℤ) : ℝ) by push_cast; ring, round_intCast]; simp
  have htd2 : torusDist1D (p.1.2 - p.2.2) = 0 := by
    unfold torusDist1D; rw [h2, show (-(k.2 : ℝ)) = ((-k.2 : ℤ) : ℝ) by push_cast; ring, round_intCast]; simp
  unfold physTorusDist at hp; rw [htd1, htd2] at hp; simp at hp

lemma measurable_torusMasslessGreen_one :
    Measurable (fun d : ℝ × ℝ => torusMasslessGreen 1 1 d) := by
  unfold torusMasslessGreen detFlat
  refine measurable_const.mul (Real.measurable_log.comp ?_)
  have hcont : Continuous (fun d : ℝ × ℝ =>
      Real.exp (-2 * Real.pi * (1 / 1 : ℝ) * (0 + d.2 / 1) ^ 2) *
        ‖jacobiTheta1Rect (1 / 1) (((0 + d.1 / 1 : ℝ) : ℂ) +
          Complex.I * ((1 / 1 : ℝ) : ℂ) * ((0 + d.2 / 1 : ℝ) : ℂ)) /
          (dedekindEtaRect (1 / 1) : ℂ)‖ ^ 2) := by
    have hth : Continuous (fun d : ℝ × ℝ =>
        jacobiTheta1Rect (1 / 1) (((0 + d.1 / 1 : ℝ) : ℂ) +
          Complex.I * ((1 / 1 : ℝ) : ℂ) * ((0 + d.2 / 1 : ℝ) : ℂ))) :=
      (continuous_jacobiTheta1Rect (by norm_num : (0 : ℝ) < 1 / 1)).comp (by fun_prop)
    have hexp : Continuous (fun d : ℝ × ℝ => Real.exp (-2 * Real.pi * (1 / 1 : ℝ) * (0 + d.2 / 1) ^ 2)) := by
      fun_prop
    exact hexp.mul (((hth.div_const _).norm).pow 2)
  exact hcont.measurable

/-- Subcritical exponential integrability `exp(β² G₀^{T²}(x - y)) ∈ L¹(T² × T²)` for `β² < 4π`. -/
theorem integrableOn_exp_beta_sq_torusMasslessGreen {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 - p.2)))
      (unitSquare ×ˢ unitSquare) volume := by
  refine ((integrableOn_exp_beta_sq_unitGreenHeat zero_lt_one hβ).const_mul
    (Real.exp (β ^ 2 * masslessVsMassiveConst))).mono'
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_torusMasslessGreen_one.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable ?_
  filter_upwards [ae_notInTorusLattice_unitSquare] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [torusMasslessGreen_le_unitGreenHeat_add hp, sq_nonneg β])

private lemma torusMasslessGreenHeat_lower_bound {ε : ℝ} (hε : 0 ≤ ε) {d : ℝ × ℝ}
    (hd : NotInTorusLattice 1 1 d) :
    -(1 + (4 * Real.pi ^ 2)⁻¹ * heatTailSum) ≤ torusMasslessGreenHeat ε d (0, 0) := by
  have hpair := torusMasslessGreen_one_eq_heat_integral hd
  unfold torusMasslessGreenHeat; rw [show d - (0, 0) = d by ext <;> simp]
  by_cases hε1 : ε ≤ 1
  · have h01 := hpair.1.mono_set (fun _ (ht : _ ∈ Set.Ioc ε 1) => Set.mem_Ioi.mpr (lt_of_le_of_lt hε ht.1))
    have h1i := hpair.1.mono_set (fun _ (ht : _ ∈ Set.Ioi (1 : ℝ)) => Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)))
    rw [← Set.Ioc_union_Ioi_eq_Ioi hε1,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h01 h1i]
    have hp1 : -(1 : ℝ) ≤ ∫ t in Set.Ioc ε 1, (torusHeatKernel 1 1 d t - 1) := by
      have h1 : -(1 - ε) = ∫ _t in Set.Ioc ε 1, (-(1 : ℝ)) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      have hge := setIntegral_mono_on (integrableOn_const (C := -(1 : ℝ)) (by simp)) h01 measurableSet_Ioc fun t ht => by
        linarith [torusHeatKernel_nonneg zero_lt_one zero_lt_one d (lt_of_le_of_lt hε ht.1)]
      linarith
    have hp2 := (abs_le.mp (integral_Ioi_heatTail_abs_le le_rfl d h1i)).1
    linarith
  · push Not at hε1
    have h1 := (abs_le.mp (integral_Ioi_heatTail_abs_le hε1.le d
      (hpair.1.mono_set fun _ (ht : _ ∈ Set.Ioi ε) => lt_trans (lt_trans zero_lt_one hε1) ht))).1
    linarith

/-- `L¹(T² × T²)` integrability of `torusMasslessGreen 1 1 (p.1 - p.2)`. -/
theorem integrableOn_torusMasslessGreen :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => torusMasslessGreen 1 1 (p.1 - p.2))
      (unitSquare ×ˢ unitSquare) volume := by
  let C_lo : ℝ := 1 + (4 * Real.pi ^ 2)⁻¹ * heatTailSum
  have hβ1 : (1 : ℝ) ^ 2 < 4 * Real.pi := by linarith [Real.two_le_pi]
  refine ((integrableOn_exp_beta_sq_torusMasslessGreen hβ1).add
    (integrableOn_const (C := C_lo) (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp))).mono'
    (measurable_torusMasslessGreen_one.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable ?_
  filter_upwards [ae_notInTorusLattice_unitSquare] with p hp
  rw [Real.norm_eq_abs, Pi.add_apply]
  have hlo : -C_lo ≤ torusMasslessGreen 1 1 (p.1 - p.2) := by
    have := torusMasslessGreenHeat_lower_bound le_rfl hp
    unfold torusMasslessGreenHeat at this
    rw [show p.1 - p.2 - (0, 0) = p.1 - p.2 by ext <;> simp, ← (torusMasslessGreen_one_eq_heat_integral hp).2] at this
    exact this
  have hup : torusMasslessGreen 1 1 (p.1 - p.2) ≤ Real.exp ((1 : ℝ) ^ 2 * torusMasslessGreen 1 1 (p.1 - p.2)) := by
    simp only [one_pow, one_mul]; linarith [Real.add_one_le_exp (torusMasslessGreen 1 1 (p.1 - p.2))]
  have hC_nn : 0 ≤ C_lo := by dsimp [C_lo]; have := heatTailSum_pos; positivity
  exact abs_le.mpr ⟨by linarith [Real.exp_pos ((1 : ℝ) ^ 2 * torusMasslessGreen 1 1 (p.1 - p.2))], by linarith⟩

/-- **Exact Heat-Semigroup Convolution Identity on `T²`:**
for every `δ > 0` and `x, y ∈ ℝ²`,
`∫_{T² × T²} G₀^{T²}(u - v) K_{δ/2}(x - u) K_{δ/2}(y - v) du dv = torusMasslessGreenHeat δ x y`. -/
theorem integral_torusMasslessGreen_heatConv {δ : ℝ} (hδ : 0 < δ) (x y : ℝ × ℝ) :
    ∫ p in unitSquare ×ˢ unitSquare,
      torusMasslessGreen 1 1 (p.1 - p.2) *
        (torusHeatKernel 1 1 (x - p.1) (δ / 2) * torusHeatKernel 1 1 (y - p.2) (δ / 2)) =
      torusMasslessGreenHeat δ x y := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hK_bd : ∀ z : ℝ × ℝ, torusHeatKernel 1 1 z (δ / 2) ≤ ∑' k : ℤ × ℤ, Real.exp (-lapEigRect 1 1 k * (δ / 2)) := fun z => by
    unfold torusHeatKernel; simp only [mul_one, div_one, one_mul]
    exact Summable.tsum_le_tsum (fun k => mul_le_of_le_one_right (Real.exp_pos _).le ((le_abs_self _).trans (Real.abs_cos_le_one _)))
      ((summable_torusHeatKernel_one_terms z hδ2).congr fun _ => by simp) (summable_exp_neg_lapEigRect_one hδ2)
  set M_K : ℝ := (∑' k : ℤ × ℤ, Real.exp (-lapEigRect 1 1 k * (δ / 2))) ^ 2
  let W : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    torusHeatKernel 1 1 (x - p.1) (δ / 2) * torusHeatKernel 1 1 (y - p.2) (δ / 2)
  have hW_cont : Continuous W :=
    ((continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_fst)).mul
      ((continuous_torusHeatKernel_one hδ2).comp (continuous_const.sub continuous_snd))
  have hW_nn : ∀ p, 0 ≤ W p := fun p =>
    mul_nonneg (torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2) (torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
  have hW_le : ∀ p, W p ≤ M_K := fun p => by
    dsimp [W, M_K]; rw [sq]
    exact mul_le_mul (hK_bd _) (hK_bd _) (torusHeatKernel_nonneg zero_lt_one zero_lt_one _ hδ2)
      (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have htrunc : ∀ ε : ℝ, 0 < ε →
      ∫ p in unitSquare ×ˢ unitSquare, torusMasslessGreenHeat ε p.1 p.2 * W p =
        torusMasslessGreenHeat (ε + δ) x y := fun ε hε => by
    let a : ℤ × ℤ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun k p =>
      (if k = (0, 0) then (0 : ℝ) else
        Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (p.1.1 - p.2.1) + (k.2 : ℝ) * (p.1.2 - p.2.2)))) * W p
    simp_rw [show ∀ p : (ℝ × ℝ) × (ℝ × ℝ), torusMasslessGreenHeat ε p.1 p.2 * W p = ∑' k : ℤ × ℤ, a k p from
      fun p => by rw [torusMasslessGreenHeat_eq_tsum hε p.1 p.2, ← tsum_mul_right]]
    have ha_lint : ∀ k : ℤ × ℤ, ∫⁻ p in unitSquare ×ˢ unitSquare, ‖a k p‖ₑ ≤
        ENNReal.ofReal (M_K * (if k = (0, 0) then 0 else Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹)) := fun k => by
      calc ∫⁻ p in unitSquare ×ˢ unitSquare, ‖a k p‖ₑ
          ≤ ∫⁻ _p in unitSquare ×ˢ unitSquare,
              ENNReal.ofReal (M_K * (if k = (0, 0) then 0 else Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹)) := by
            refine lintegral_mono fun p => ?_; rw [Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_; dsimp [a]; split_ifs with hk
            · simp
            · have hw_nn := mul_nonneg (Real.exp_pos (-ε * lapEigRect 1 1 k)).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le)
              rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn p), abs_of_nonneg hw_nn]
              have hc := Real.abs_cos_le_one (2 * Real.pi * ((k.1 : ℝ) * (p.1.1 - p.2.1) + (k.2 : ℝ) * (p.1.2 - p.2.2)))
              have h1 : Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
                  |Real.cos (2 * Real.pi * ((k.1 : ℝ) * (p.1.1 - p.2.1) + (k.2 : ℝ) * (p.1.2 - p.2.2)))| ≤
                  Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ :=
                mul_le_of_le_one_right hw_nn hc
              linarith [mul_le_mul h1 (hW_le p) (hW_nn p) hw_nn]
        _ = _ := by rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, mul_one, mul_one]
    have hne_top : (∑' k : ℤ × ℤ, ∫⁻ p in unitSquare ×ˢ unitSquare, ‖a k p‖ₑ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum ha_lint)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
          by_cases hk : k = (0, 0)
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le)))
        ((summable_masslessHeat_weight hε).mul_left M_K)]
      exact ENNReal.ofReal_ne_top
    have ha_meas : ∀ k : ℤ × ℤ, AEStronglyMeasurable (a k) (volume.restrict (unitSquare ×ˢ unitSquare)) := fun k => by
      dsimp [a]; by_cases hk : k = (0, 0)
      · simp [hk, aestronglyMeasurable_const]
      · simp only [hk, ↓reduceIte]; exact ((by fun_prop : Continuous _).mul hW_cont).aestronglyMeasurable
    rw [integral_tsum ha_meas hne_top,
      torusMasslessGreenHeat_eq_tsum (by linarith : 0 < ε + δ) x y]
    refine tsum_congr fun k => ?_; dsimp [a]; split_ifs with hk
    · simp
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod _ (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact ((by fun_prop : Continuous _).mul hW_cont).continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))]
      have hinner : ∀ u : ℝ × ℝ,
          ∫ v in unitSquare, Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
              Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - v.1) + (k.2 : ℝ) * (u.2 - v.2))) *
              (torusHeatKernel 1 1 (x - u) (δ / 2) * torusHeatKernel 1 1 (y - v) (δ / 2)) =
            (Real.exp (-(ε + δ / 2) * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹) *
              (Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2))) *
                torusHeatKernel 1 1 (x - u) (δ / 2)) := fun u => by
        have hpull : (fun v : ℝ × ℝ => Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
              Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - v.1) + (k.2 : ℝ) * (u.2 - v.2))) *
              (torusHeatKernel 1 1 (x - u) (δ / 2) * torusHeatKernel 1 1 (y - v) (δ / 2))) =
            fun v => (Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ * torusHeatKernel 1 1 (x - u) (δ / 2)) *
              (Real.cos (2 * Real.pi * ((k.1 : ℝ) * (v.1 - u.1) + (k.2 : ℝ) * (v.2 - u.2))) *
                torusHeatKernel 1 1 (y - v) (δ / 2)) := funext fun v => by
          rw [show Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - v.1) + (k.2 : ℝ) * (u.2 - v.2))) =
            Real.cos (2 * Real.pi * ((k.1 : ℝ) * (v.1 - u.1) + (k.2 : ℝ) * (v.2 - u.2))) by
              rw [show 2 * Real.pi * ((k.1 : ℝ) * (u.1 - v.1) + (k.2 : ℝ) * (u.2 - v.2)) =
                -(2 * Real.pi * ((k.1 : ℝ) * (v.1 - u.1) + (k.2 : ℝ) * (v.2 - u.2))) by ring, Real.cos_neg]]; ring
        rw [hpull, integral_const_mul, integral_cos_mul_torusHeatKernel_one k y u hδ2,
          show Real.cos (2 * Real.pi * ((k.1 : ℝ) * (y.1 - u.1) + (k.2 : ℝ) * (y.2 - u.2))) =
            Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2))) by
              rw [show 2 * Real.pi * ((k.1 : ℝ) * (y.1 - u.1) + (k.2 : ℝ) * (y.2 - u.2)) =
                -(2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2))) by ring, Real.cos_neg]]
        have hexp : Real.exp (-ε * lapEigRect 1 1 k) * Real.exp (-lapEigRect 1 1 k * (δ / 2)) =
            Real.exp (-(ε + δ / 2) * lapEigRect 1 1 k) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination ((lapEigRect 1 1 k)⁻¹ * torusHeatKernel 1 1 (x - u) (δ / 2) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u.1 - y.1) + (k.2 : ℝ) * (u.2 - y.2)))) * hexp
      simp_rw [W, hinner]; rw [integral_const_mul, integral_cos_mul_torusHeatKernel_one k x y hδ2]
      have hexp : Real.exp (-(ε + δ / 2) * lapEigRect 1 1 k) * Real.exp (-lapEigRect 1 1 k * (δ / 2)) =
          Real.exp (-(ε + δ) * lapEigRect 1 1 k) := by rw [← Real.exp_add]; congr 1; ring
      linear_combination ((lapEigRect 1 1 k)⁻¹ *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))) * hexp
  have hrhs_lim : Tendsto (fun ε : ℝ => torusMasslessGreenHeat (ε + δ) x y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (torusMasslessGreenHeat δ x y)) := by
    have hcont : ContinuousOn (fun s : ℝ => ∑' k : ℤ × ℤ, if k = (0, 0) then (0 : ℝ) else
        Real.exp (-s * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)))) (Set.Ici δ) :=
      continuousOn_tsum (fun k => by
          by_cases hk : k = (0, 0)
          · simp only [hk, ↓reduceIte]; exact continuousOn_const
          · simp only [hk, ↓reduceIte]; exact (by fun_prop : Continuous _).continuousOn)
        (summable_masslessHeat_weight hδ) fun k s hs => by
          by_cases hk : k = (0, 0)
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            have hpos := lapEigRect_one_pos hk
            have hw := mul_nonneg (Real.exp_pos (-s * lapEigRect 1 1 k)).le (inv_nonneg.mpr hpos.le)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
            exact (mul_le_of_le_one_right hw (Real.abs_cos_le_one _)).trans
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hs])) (inv_nonneg.mpr hpos.le))
    have hadd_t : Tendsto (fun ε : ℝ => ε + δ) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin δ (Set.Ici δ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h : Tendsto (fun ε : ℝ => ε + δ) (nhds (0 : ℝ)) (nhds (0 + δ)) :=
            Filter.tendsto_id.add tendsto_const_nhds
          rw [zero_add] at h
          exact h.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => show δ ≤ ε + δ by linarith)
    have hlim := (hcont δ (Set.mem_Ici.mpr le_rfl)).tendsto.comp hadd_t
    rw [torusMasslessGreenHeat_eq_tsum hδ x y]
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) =>
      (torusMasslessGreenHeat_eq_tsum (by linarith : 0 < ε + δ) x y).symm)
  let C_lo : ℝ := 1 + (4 * Real.pi ^ 2)⁻¹ * heatTailSum
  let dom : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    M_K * (Real.exp ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2) + masslessVsMassiveConst + C_lo)
  have hβ1 : (1 : ℝ) ^ 2 < 4 * Real.pi := by linarith [Real.two_le_pi]
  have hdom_int : IntegrableOn dom (unitSquare ×ˢ unitSquare) volume :=
    (((integrableOn_exp_beta_sq_unitGreenHeat zero_lt_one hβ1).add
      (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp))).add
      (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; simp))).const_mul M_K
  have hlhs_lim : Tendsto (fun ε : ℝ => ∫ p in unitSquare ×ˢ unitSquare, torusMasslessGreenHeat ε p.1 p.2 * W p)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ p in unitSquare ×ˢ unitSquare, torusMasslessGreen 1 1 (p.1 - p.2) * W p)) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_
      have hcont_G : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => torusMasslessGreenHeat ε p.1 p.2) := by
        rw [show (fun p : (ℝ × ℝ) × (ℝ × ℝ) => torusMasslessGreenHeat ε p.1 p.2) = fun p => ∑' k : ℤ × ℤ,
            if k = (0, 0) then (0 : ℝ) else Real.exp (-ε * lapEigRect 1 1 k) * (lapEigRect 1 1 k)⁻¹ *
              Real.cos (2 * Real.pi * ((k.1 : ℝ) * (p.1.1 - p.2.1) + (k.2 : ℝ) * (p.1.2 - p.2.2))) from
          funext fun p => torusMasslessGreenHeat_eq_tsum hε p.1 p.2]
        refine continuous_tsum (fun k => by
            by_cases hk : k = (0, 0)
            · simp only [hk, ↓reduceIte]; exact continuous_const
            · simp only [hk, ↓reduceIte]; fun_prop)
          (summable_masslessHeat_weight hε) fun k p => ?_
        by_cases hk : k = (0, 0)
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hw := mul_nonneg (Real.exp_pos (-ε * lapEigRect 1 1 k)).le (inv_nonneg.mpr (lapEigRect_one_pos hk).le)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]; exact mul_le_of_le_one_right hw (Real.abs_cos_le_one _)
      exact (hcont_G.mul hW_cont).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_
      filter_upwards [ae_notInTorusLattice_unitSquare] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn p)]
      have hpair := torusMasslessGreen_one_eq_heat_integral hp
      have hG_lo : -C_lo ≤ torusMasslessGreenHeat ε p.1 p.2 := by
        have h := torusMasslessGreenHeat_lower_bound hε.le hp
        unfold torusMasslessGreenHeat at h ⊢
        rwa [show p.1 - p.2 - (0, 0) = p.1 - p.2 by ext <;> simp] at h
      have hG_up : torusMasslessGreenHeat ε p.1 p.2 ≤
          Real.exp ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2) + masslessVsMassiveConst + C_lo := by
        have hC_ge1 : (1 : ℝ) ≤ C_lo := by
          dsimp [C_lo]
          have hpos : 0 ≤ (4 * Real.pi ^ 2)⁻¹ * heatTailSum :=
            mul_nonneg (by positivity) heatTailSum_pos.le
          linarith
        by_cases hε1 : ε ≤ 1
        · have hdiff : torusMasslessGreen 1 1 (p.1 - p.2) - torusMasslessGreenHeat ε p.1 p.2 =
              ∫ t in Set.Ioc (0 : ℝ) ε, (torusHeatKernel 1 1 (p.1 - p.2) t - 1) := by
            rw [hpair.2]; unfold torusMasslessGreenHeat
            rw [← Set.Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
              (hpair.1.mono_set fun _ ht => ht.1) (hpair.1.mono_set fun _ ht => lt_trans hε ht)]; ring
          have hge : -(ε : ℝ) ≤ ∫ t in Set.Ioc (0 : ℝ) ε, (torusHeatKernel 1 1 (p.1 - p.2) t - 1) := by
            have h1 : -(ε : ℝ) = ∫ _t in Set.Ioc (0 : ℝ) ε, (-(1 : ℝ)) := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hε.le, smul_eq_mul]; ring
            rw [h1]; exact setIntegral_mono_on (integrableOn_const (by simp)) (hpair.1.mono_set fun _ ht => ht.1)
              measurableSet_Ioc fun t ht => by linarith [torusHeatKernel_nonneg zero_lt_one zero_lt_one (p.1 - p.2) ht.1]
          have hup1 := torusMasslessGreen_le_unitGreenHeat_add hp
          have hup2 : unitGreenHeat 1 0 p.1 p.2 ≤ Real.exp ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2) := by
            simp only [one_pow, one_mul]; linarith [Real.add_one_le_exp (unitGreenHeat 1 0 p.1 p.2)]
          linarith
        · push Not at hε1
          have htail := (le_abs_self _).trans (integral_Ioi_heatTail_abs_le hε1.le (p.1 - p.2)
            (hpair.1.mono_set fun _ ht => lt_trans (lt_trans zero_lt_one hε1) ht))
          have hpos_e := Real.exp_pos ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2)
          have hpos_m := masslessVsMassiveConst_pos
          refine htail.trans ?_
          dsimp only [C_lo]
          rw [← add_assoc]
          exact le_add_of_nonneg_left (by positivity)
      have habs : |torusMasslessGreenHeat ε p.1 p.2| ≤
          Real.exp ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2) + masslessVsMassiveConst + C_lo :=
        abs_le.mpr ⟨by linarith [Real.exp_pos ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2), masslessVsMassiveConst_pos], hG_up⟩
      calc |torusMasslessGreenHeat ε p.1 p.2| * W p
          ≤ (Real.exp ((1 : ℝ) ^ 2 * unitGreenHeat 1 0 p.1 p.2) + masslessVsMassiveConst + C_lo) * M_K :=
            mul_le_mul habs (hW_le p) (hW_nn p) (by linarith [abs_nonneg (torusMasslessGreenHeat ε p.1 p.2)])
        _ = dom p := by dsimp [dom]; ring
    · filter_upwards [ae_notInTorusLattice_unitSquare] with p hp
      have hpair := torusMasslessGreen_one_eq_heat_integral hp
      let g : ℝ → ℝ := fun t => torusHeatKernel 1 1 (p.1 - p.2) t - 1
      have hpt : Tendsto (fun ε : ℝ => torusMasslessGreenHeat ε p.1 p.2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (torusMasslessGreen 1 1 (p.1 - p.2))) := by
        rw [hpair.2]
        have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            torusMasslessGreenHeat ε p.1 p.2 = ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi ε).indicator g t :=
          eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => by
            unfold torusMasslessGreenHeat
            rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hε.le]
        refine (tendsto_congr' hev).mpr ?_
        refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖)
          (eventually_nhdsWithin_of_forall fun _ _ => hpair.1.aestronglyMeasurable.indicator measurableSet_Ioi)
          (eventually_nhdsWithin_of_forall fun ε _ => Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioi ε
            · rw [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
          hpair.1.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
        exact (Set.indicator_of_mem hε.2 g).symm
      exact hpt.mul_const (W p)
  exact tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => (htrunc ε hε).symm))

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
