/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletSD
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.UnconditionalPhi4R2SO2
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.UniformMoments

/-!
# Exponential Interior Decay of the Half-Dirichlet Wick Shift and Comparison Bounds

Proves:
1. **Exponential interior decay (`dirWickShiftUnit_interior_exp_le`):**
   for every `m > 0`, `L ≥ 1`, and `y ∈ [1/4, 3/4]²`,
   `0 ≤ dirWickShiftUnit (L * m) y ≤ dirShiftExpConst m * Real.exp (-(L * m) / 4)`.
2. **Interior continuity (`continuousOn_dirWickShiftUnit_interior`):**
   `dirWickShiftUnit m` is continuous on `(1/8, 7/8)²`.
3. **Finite-volume Half-Dirichlet comparison inequalities (`dirHDSchwinger_le_torusSchwinger`,
   `dirHDSchwinger_mono_test`):**
   for `lam > 0` and nonnegative `f : Fin n → TestFnR2`, `dirHDSchwinger` is monotone in `f` and
   dominated by `torusSchwinger` on every enclosing dyadic torus `T²_{2^k}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Exponential Interior Decay and Continuity of `dirWickShiftUnit` -/

/-- Explicit mass-dependent prefactor in the interior exponential decay bound for `dirWickShiftUnit`. -/
def dirShiftExpConst (m : ℝ) : ℝ := 68 / (Real.pi * m ^ 2)

theorem dirShiftExpConst_pos {m : ℝ} (hm : 0 < m) : 0 < dirShiftExpConst m := by
  unfold dirShiftExpConst; positivity

private lemma dirShift_integrand_bound_box {m L t : ℝ} (_hm : 0 < m) (hL : 1 ≤ L) (ht : 0 < t)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {y : ℝ × ℝ} (hy1 : δ ≤ y.1) (hy1' : y.1 ≤ 1 - δ) (hy2 : δ ≤ y.2) (hy2' : y.2 ≤ 1 - δ) :
    0 ≤ Real.exp (-((L * m) ^ 2) * t) *
        ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2) ∧
    Real.exp (-((L * m) ^ 2) * t) *
        ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2) ≤
      Real.exp (-(L * m) * δ) *
        (((2 / δ ^ 2 + 2) / Real.pi) * Real.exp (-(m ^ 2 / 2) * t)) := by
  have hy_open : y.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ y.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h1 := dirHeatKernel1D_diag_bounds ht hy_open.1
  have h2 := dirHeatKernel1D_diag_bounds ht hy_open.2
  have hn1 := dirHeatKernel1D_diag_nonneg ht y.1
  have hn2 := dirHeatKernel1D_diag_nonneg ht y.2
  have hsq : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hsqrt_nn : 0 ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hdiff_nn : 0 ≤ (4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2 := by
    rw [← hsq]; nlinarith [mul_le_mul h1.1 h2.1 hn2 hsqrt_nn]
  refine ⟨mul_nonneg (Real.exp_pos _).le hdiff_nn, ?_⟩
  have hsplit : (4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2 ≤
      (4 * Real.pi * t)⁻¹ * (Real.exp (-(y.1 ^ 2) / t) + Real.exp (-((1 - y.1) ^ 2) / t) +
        Real.exp (-(y.2 ^ 2) / t) + Real.exp (-((1 - y.2) ^ 2) / t) +
        4 * ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t)) := by
    have hid : (4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2 =
        (Real.sqrt (4 * Real.pi * t))⁻¹ * ((Real.sqrt (4 * Real.pi * t))⁻¹ - dirHeatKernel1D t y.1 y.1) +
        dirHeatKernel1D t y.1 y.1 * ((Real.sqrt (4 * Real.pi * t))⁻¹ - dirHeatKernel1D t y.2 y.2) := by
      rw [← hsq]; ring
    have ha := mul_le_mul_of_nonneg_left h1.2 hsqrt_nn
    have hb := (mul_le_mul_of_nonneg_left h2.2 hn1).trans (mul_le_mul_of_nonneg_right h1.1
      (mul_nonneg hsqrt_nn (by positivity)))
    rw [← mul_assoc, hsq] at ha hb; linarith
  have h4exp : Real.exp (-(y.1 ^ 2) / t) + Real.exp (-((1 - y.1) ^ 2) / t) +
      Real.exp (-(y.2 ^ 2) / t) + Real.exp (-((1 - y.2) ^ 2) / t) ≤ 4 * Real.exp (-(δ ^ 2) / t) := by
    have ha : Real.exp (-(y.1 ^ 2) / t) ≤ Real.exp (-(δ ^ 2) / t) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hδ.le hy1 2)) ht.le)
    have hb : Real.exp (-((1 - y.1) ^ 2) / t) ≤ Real.exp (-(δ ^ 2) / t) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hδ.le (by linarith) 2)) ht.le)
    have hc : Real.exp (-(y.2 ^ 2) / t) ≤ Real.exp (-(δ ^ 2) / t) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hδ.le hy2 2)) ht.le)
    have hd : Real.exp (-((1 - y.2) ^ 2) / t) ≤ Real.exp (-(δ ^ 2) / t) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hδ.le (by linarith) 2)) ht.le)
    linarith
  have hgeom : ∑' k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) ≤ 2 * t * Real.exp (-(δ ^ 2) / t) := by
    let r : ℝ := Real.exp (-(1 / (2 * t)))
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [show (0 : ℝ) < 1 / (2 * t) by positivity])
    have hsum_r : Summable (fun k : ℕ => Real.exp (-(δ ^ 2) / t) * (r * r ^ k)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_left _
    have hterm_le : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t) ≤
        Real.exp (-(δ ^ 2) / t) * (r * r ^ k) := fun k => by
      have hpow : r * r ^ k = Real.exp (-((k + 1 : ℝ) / (2 * t))) := by
        dsimp only [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hpow, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk : δ ^ 2 + (k + 1 : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; nlinarith
      rw [show -(δ ^ 2) / t + -((k + 1 : ℝ) / (2 * t)) = -(δ ^ 2 + (k + 1 : ℝ) / 2) / t by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg hk) ht.le
    have hsum_lhs : Summable (fun k : ℕ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) / t)) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm_le hsum_r
    have hle1 := hsum_lhs.tsum_le_tsum hterm_le hsum_r
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1] at hle1
    have hr_bd : r * (1 - r)⁻¹ ≤ 2 * t := by
      have h1 : 1 + 1 / (2 * t) ≤ Real.exp (1 / (2 * t)) := by linarith [Real.add_one_le_exp (1 / (2 * t))]
      have h2 : r * Real.exp (1 / (2 * t)) = 1 := by dsimp only [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : r / (2 * t) ≤ 1 - r := by
        have hm := mul_le_mul_of_nonneg_left h1 hr0.le
        rw [h2, mul_add, mul_one, mul_one_div] at hm; linarith
      rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hr1)]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * t)
      have h5 : 2 * t * (r / (2 * t)) = r := by field_simp [ht.ne']
      linarith
    exact hle1.trans (by nlinarith [Real.exp_pos (-(δ ^ 2) / t)])
  have hbr : (4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2 ≤
      (4 * Real.pi * t)⁻¹ * (4 * (1 + 2 * t) * Real.exp (-(δ ^ 2) / t)) :=
    hsplit.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hamgm : (L * m) * δ ≤ (1 / 2) * ((L * m) ^ 2 * t + δ ^ 2 / t) := by
    have hsq0 : 0 ≤ (L * m * Real.sqrt t - δ / Real.sqrt t) ^ 2 := sq_nonneg _
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hexp : (L * m * Real.sqrt t - δ / Real.sqrt t) ^ 2 = (L * m) ^ 2 * t - 2 * ((L * m) * δ) + δ ^ 2 / t := by
      rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt ht.le]; field_simp [hst]
    linarith
  have hexp_split : Real.exp (-((L * m) ^ 2) * t) * Real.exp (-(δ ^ 2) / t) ≤
      Real.exp (-(L * m) * δ) * (Real.exp (-(m ^ 2 / 2) * t) * Real.exp (-(δ ^ 2 / 2) / t)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hLm2 : m ^ 2 ≤ (L * m) ^ 2 := by
      rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L ^ 2 by nlinarith) (sq_nonneg m)
    have hhalf : (m ^ 2 / 2) * t ≤ ((L * m) ^ 2 / 2) * t := by nlinarith
    have hδt : -(δ ^ 2 / 2) / t = -(1 / 2) * (δ ^ 2 / t) := by ring
    have hneg : -δ ^ 2 / t = -(δ ^ 2 / t) := by ring
    linarith
  have ht_exp : t⁻¹ * Real.exp (-(δ ^ 2 / 2) / t) ≤ 2 / δ ^ 2 := by
    have h1 : (δ ^ 2 / 2) / t ≤ Real.exp ((δ ^ 2 / 2) / t) := by linarith [Real.add_one_le_exp ((δ ^ 2 / 2) / t)]
    have h2 : Real.exp (-(δ ^ 2 / 2) / t) = (Real.exp ((δ ^ 2 / 2) / t))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [h2, ← mul_inv, inv_le_comm₀ (mul_pos ht (Real.exp_pos _)) (by positivity)]
    have h3 : (2 / δ ^ 2)⁻¹ = δ ^ 2 / 2 := by field_simp [hδ.ne']
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h1 ht.le
    have h5 : t * ((δ ^ 2 / 2) / t) = δ ^ 2 / 2 := by field_simp [ht.ne']
    linarith
  have h1_exp : Real.exp (-(δ ^ 2 / 2) / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hcomb : (4 * Real.pi * t)⁻¹ * (4 * (1 + 2 * t)) * Real.exp (-(δ ^ 2 / 2) / t) ≤ (2 / δ ^ 2 + 2) / Real.pi := by
    have heq : (4 * Real.pi * t)⁻¹ * (4 * (1 + 2 * t)) * Real.exp (-(δ ^ 2 / 2) / t) =
        (t⁻¹ * Real.exp (-(δ ^ 2 / 2) / t) + 2 * Real.exp (-(δ ^ 2 / 2) / t)) / Real.pi := by
      field_simp [Real.pi_ne_zero, ht.ne']
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
  calc Real.exp (-((L * m) ^ 2) * t) * ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2)
      ≤ Real.exp (-((L * m) ^ 2) * t) * ((4 * Real.pi * t)⁻¹ * (4 * (1 + 2 * t) * Real.exp (-(δ ^ 2) / t))) :=
        mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
    _ = ((4 * Real.pi * t)⁻¹ * (4 * (1 + 2 * t))) * (Real.exp (-((L * m) ^ 2) * t) * Real.exp (-(δ ^ 2) / t)) := by ring
    _ ≤ ((4 * Real.pi * t)⁻¹ * (4 * (1 + 2 * t))) *
          (Real.exp (-(L * m) * δ) * (Real.exp (-(m ^ 2 / 2) * t) * Real.exp (-(δ ^ 2 / 2) / t))) :=
        mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = Real.exp (-(L * m) * δ) *
          (((4 * Real.pi * t)⁻¹ * (4 * (1 + 2 * t)) * Real.exp (-(δ ^ 2 / 2) / t)) * Real.exp (-(m ^ 2 / 2) * t)) := by ring
    _ ≤ Real.exp (-(L * m) * δ) * (((2 / δ ^ 2 + 2) / Real.pi) * Real.exp (-(m ^ 2 / 2) * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le) (Real.exp_pos _).le

private lemma integrableOn_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi (0 : ℝ)) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  exact ⟨integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0, by
    simpa [div_eq_mul_inv, neg_neg] using integral_exp_mul_Ioi (by linarith : -a < 0) 0⟩

/-- **Exponential interior decay of the Half-Dirichlet Wick shift:**
for every `m > 0`, `L ≥ 1`, and `y ∈ [1/4, 3/4]²`,
`0 ≤ dirWickShiftUnit (L * m) y ≤ (68 / (π m²)) * exp(-(L * m) / 4)`. -/
theorem dirWickShiftUnit_interior_exp_le {m L : ℝ} (hm : 0 < m) (hL : 1 ≤ L)
    {y : ℝ × ℝ} (hy : y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    0 ≤ dirWickShiftUnit (L * m) y ∧
      dirWickShiftUnit (L * m) y ≤ dirShiftExpConst m * Real.exp (-(L * m) / 4) := by
  have h1 := fun (t : ℝ) (ht : 0 < t) => dirShift_integrand_bound_box hm hL ht (δ := 1 / 4) (by norm_num) (by norm_num)
    hy.1.1 (by linarith [hy.1.2]) hy.2.1 (by linarith [hy.2.2])
  have hdom := integrableOn_exp_neg_Ioi (a := m ^ 2 / 2) (by positivity)
  have hdom_int : IntegrableOn (fun t : ℝ => Real.exp (-(L * m) * (1 / 4)) *
      (((2 / (1 / 4 : ℝ) ^ 2 + 2) / Real.pi) * Real.exp (-(m ^ 2 / 2) * t))) (Set.Ioi (0 : ℝ)) volume :=
    (hdom.1.const_mul _).const_mul _
  have hK_aem : ∀ u : ℝ, AEStronglyMeasurable (fun t : ℝ => dirHeatKernel1D t u u) (volume.restrict (Set.Ioi (0 : ℝ))) := fun u => by
    have hm_pos : Measurable (fun t : ℝ => (1 / 2 : ℝ) *
        ((if 0 < t / 4 then heatKernel1D (t / 4) ((u - u) / 2) else 0) -
         (if 0 < t / 4 then heatKernel1D (t / 4) ((u + u) / 2) else 0))) :=
      measurable_const.mul
        ((measurable_heatKernel1D_pos.comp ((measurable_id.div_const 4).prodMk measurable_const)).sub
         (measurable_heatKernel1D_pos.comp ((measurable_id.div_const 4).prodMk measurable_const)))
    refine hm_pos.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht4 : 0 < t / 4 := by linarith [Set.mem_Ioi.mp ht]
    simp [dirHeatKernel1D, ht4]
  have hm_int : AEStronglyMeasurable (fun t : ℝ => Real.exp (-((L * m) ^ 2) * t) *
      ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
      (((measurable_const.mul measurable_id).inv).aestronglyMeasurable.sub ((hK_aem y.1).mul (hK_aem y.2)))
  have hf_int : IntegrableOn (fun t : ℝ => Real.exp (-((L * m) ^ 2) * t) *
      ((4 * Real.pi * t)⁻¹ - dirHeatKernel1D t y.1 y.1 * dirHeatKernel1D t y.2 y.2)) (Set.Ioi (0 : ℝ)) volume :=
    hdom_int.mono' hm_int ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h1 t ht).1]; exact (h1 t ht).2)
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun t ht => (h1 t ht).1, ?_⟩
  unfold dirWickShiftUnit
  refine (setIntegral_mono_on hf_int hdom_int measurableSet_Ioi fun t ht => (h1 t ht).2).trans_eq ?_
  rw [integral_const_mul, integral_const_mul, hdom.2]
  unfold dirShiftExpConst; field_simp [Real.pi_ne_zero, hm.ne']; ring

/-- Continuity of `dirWickShiftUnit m` on the interior square `(1/8, 7/8)²`. -/
theorem continuousOn_dirWickShiftUnit_interior {m : ℝ} (hm : 0 < m) :
    ContinuousOn (dirWickShiftUnit m) (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Ioo (1 / 8 : ℝ) (7 / 8)) := by
  let B : ℝ → ℝ := fun t => Real.exp (-m * (1 / 8)) * (((2 / (1 / 8 : ℝ) ^ 2 + 2) / Real.pi) * Real.exp (-(m ^ 2 / 2) * t))
  have hB_int : IntegrableOn B (Set.Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_neg_Ioi (a := m ^ 2 / 2) (by positivity)).1.const_mul _).const_mul _
  have hK_cont : ∀ t : ℝ, 0 < t → Continuous (fun u : ℝ => dirHeatKernel1D t u u) := fun t ht => by
    have hrew : (fun u : ℝ => dirHeatKernel1D t u u) =
        fun u => ∑' n : ℕ, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n u :=
      funext fun u => dirHeatKernel1D_eq_tsum_sin ht u u
    rw [hrew]
    refine continuous_tsum (fun n => (continuous_const.mul (continuous_sin1D n)).mul (continuous_sin1D n))
      (u := fun n : ℕ => 2 * Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)) ?_ fun n u => ?_
    · have h1 : Summable (fun n : ℕ => 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ n) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith [show 0 < Real.pi ^ 2 * t by positivity]))).mul_left 2
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h1
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | k
        · simp
        · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; push_cast; nlinarith
      have hpt : (0 : ℝ) ≤ Real.pi ^ 2 * t := by positivity
      nlinarith
    · rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have hs : |sin1D n u| ≤ Real.sqrt 2 := abs_sin1D_le n u
      have hsq : |sin1D n u| * |sin1D n u| ≤ 2 := by
        calc |sin1D n u| * |sin1D n u| ≤ Real.sqrt 2 * Real.sqrt 2 :=
              mul_le_mul hs hs (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith [Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)]
  have hK_aem : ∀ u : ℝ, AEStronglyMeasurable (fun t : ℝ => dirHeatKernel1D t u u) (volume.restrict (Set.Ioi (0 : ℝ))) := fun u => by
    have hm_pos : Measurable (fun t : ℝ => (1 / 2 : ℝ) *
        ((if 0 < t / 4 then heatKernel1D (t / 4) ((u - u) / 2) else 0) -
         (if 0 < t / 4 then heatKernel1D (t / 4) ((u + u) / 2) else 0))) :=
      measurable_const.mul
        ((measurable_heatKernel1D_pos.comp ((measurable_id.div_const 4).prodMk measurable_const)).sub
         (measurable_heatKernel1D_pos.comp ((measurable_id.div_const 4).prodMk measurable_const)))
    refine hm_pos.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht4 : 0 < t / 4 := by linarith [Set.mem_Ioi.mp ht]
    simp [dirHeatKernel1D, ht4]
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine continuous_of_dominated (bound := B) (fun y => ?_) (fun y => ?_) hB_int ?_
  · exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
      (((measurable_const.mul measurable_id).inv).aestronglyMeasurable.sub ((hK_aem y.1.1).mul (hK_aem y.1.2)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hb := dirShift_integrand_bound_box hm (L := 1) le_rfl ht (δ := 1 / 8) (by norm_num) (by norm_num)
      y.2.1.1.le (by linarith [y.2.1.2]) y.2.2.1.le (by linarith [y.2.2.2])
    simp only [one_mul] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact continuous_const.mul (continuous_const.sub
      (((hK_cont t ht).comp (continuous_fst.comp continuous_subtype_val)).mul
        ((hK_cont t ht).comp (continuous_snd.comp continuous_subtype_val))))

/-! ### 2. Finite-Volume Half-Dirichlet Comparison and Monotonicity -/

/-- **Finite-Volume Half-Dirichlet ≤ Torus Comparison (`dirHDSchwinger_le_torusSchwinger`):**
for `m > 0`, `lam > 0`, `L > 0`, nonnegative `f : Fin n → TestFnR2` supported in `R`, and any
enclosing dyadic torus `2 ^ k` (`4 * R + 2 ≤ 2 ^ k` and `L < 2 ^ k / 2`),
`dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL n f ≤ torusSchwinger k hm hlam n f`. -/
theorem dirHDSchwinger_le_torusSchwinger {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ} (hL : 0 < L) {R k n : ℕ} (hk : 4 * R + 2 ≤ 2 ^ k) (hLk : L < ((2 ^ k : ℕ) : ℝ) / 2)
    (f : Fin n → TestFnR2) (hf_nn : ∀ j x, 0 ≤ (f j).toFun x) (hf_supp : ∀ j, (f j).SupportedIn R) :
    dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL n f ≤ torusSchwinger k hm hlam n f := by
  set L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hLT : 0 < L_T := by positivity
  let t : ℝ × ℝ := (L_T / 4, L_T / 4)
  let f' : Fin n → TestFnR2 := fun j => (f j).euclidAct 0 t
  have hf'_nn : ∀ j x, 0 ≤ (f' j).toFun x := fun j x => hf_nn j _
  have hf'_sub : ∀ j x, x ∉ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2) → (f' j).toFun x = 0 := fun j x hx => by
    have hR_lt : (R : ℝ) < L_T / 4 := by
      have h1 : 4 * (R : ℝ) + 2 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk
      linarith
    simp only [f', TestFnR2.euclidAct_toFun, neg_zero, rot2D_zero, t]
    apply hf_supp j; by_contra hnot; push Not at hnot
    exact hx ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hΩ'_sub : dirSquare (0 + 0) (euclidIsom 0 t (0, 0)) L ⊆
      Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2) := by
    rw [← euclidIsom_image_dirSquare]; rintro _ ⟨x, hx, rfl⟩
    simp only [dirSquare, euclidIsom, rot2D_zero, Set.mem_image, Set.mem_prod, Set.mem_Ioo, t] at hx ⊢
    obtain ⟨w, hw, hwx⟩ := hx
    have hx1 : x.1 = w.1 := by have := congrArg Prod.fst hwx; simpa using this.symm
    have hx2 : x.2 = w.2 := by have := congrArg Prod.snd hwx; simpa using this.symm
    rw [hx1, hx2]; exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  let N : ℕ → ℕ := fun r => 2 * (r + 2)
  have hN4 : ∀ r, 4 ≤ N r := fun r => by dsimp only [N]; omega
  have hN1 : ∀ r, 1 ≤ N r := fun r => by dsimp only [N]; omega
  have hNeven : ∀ r, N r % 2 = 0 := fun r => by dsimp only [N]; omega
  have hNtop : Tendsto N atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun r hr => by dsimp only [N]; omega⟩
  have hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNtop)
  have hlim_HD := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t (0, 0)) hL hlam.le hΩ'_sub hN4 hNeven hδ0 n f'
  have hlim_T := tendsto_latTorusSchwinger_torusSchwinger k hm hlam hN1 hNtop n f' hf'_sub
  have hstep : ∀ r : ℕ,
      let δ := latSpacing L_T (N r)
      let Ωq := latQuarterSites L_T (N r) (dirSquare (0 + 0) (euclidIsom 0 t (0, 0)) L)
      let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
      latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) ≤
        latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam 0 Finset.univ
          (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) := fun r => by
    dsimp only; have hN2 : 2 ≤ N r := by dsimp only [N]; omega
    let δ := latSpacing L_T (N r)
    let Ωq := latQuarterSites L_T (N r) (dirSquare (0 + 0) (euclidIsom 0 t (0, 0)) L)
    let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
    let g₂ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))
    let g₁ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x => if x ∈ Ωq then g₂ j x else 0
    have hΔc_le : Δc ≤ 0 := sub_nonpos.mpr (freeLatticeGreen_zero_le_latFullVar hLT hm (hN1 r))
    have heq_g1 : latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq g₂ =
        latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq g₁ := by
      unfold latHDSchwinger
      refine integral_congr_ae (Eventually.of_forall fun φ => Finset.prod_congr rfl fun j _ => ?_)
      congr 1; exact Finset.sum_congr rfl fun i _ => by simp [g₁, i.2]
    have h1 := latHDSchwinger_mono_volume_and_test hLT hm hN2 hlam Δc (Finset.subset_univ Ωq) (f₁ := g₁) (f₂ := g₂)
      (fun j x => by by_cases h : x ∈ Ωq <;> simp [g₁, g₂, h, hf'_nn])
      (fun j x => by by_cases h : x ∈ Ωq <;> simp [g₁, g₂, h, hf'_nn])
      (fun j x hx => by simp [g₁, hx]) (fun _ _ hx => absurd (Finset.mem_univ _) hx)
    have h2 := latHDSchwinger_mono_shift hLT hm hN2 hlam hΔc_le Finset.univ (f := g₂)
      (fun j x => hf'_nn j _) (fun _ _ hx => absurd (Finset.mem_univ _) hx)
    exact heq_g1.le.trans (h1.trans h2)
  have hle_torus : dirHDSchwinger m hm lam hlam.le (0 + 0) (euclidIsom 0 t (0, 0)) L hL n f' ≤
      torusSchwinger k hm hlam n f' :=
    le_of_tendsto_of_tendsto hlim_HD hlim_T (Eventually.of_forall hstep)
  rw [← dirHDSchwinger_euclidAct m hm lam hlam.le 0 0 t (0, 0) L hL n f]
  exact hle_torus.trans_eq (torusSchwinger_translate_quarter hk hm hlam f hf_supp)

/-- **Test-function monotonicity of `dirHDSchwinger` (`lam > 0`):**
if `0 ≤ f₁ j x ≤ f₂ j x` everywhere, then `dirHDSchwinger ... f₁ ≤ dirHDSchwinger ... f₂`. -/
theorem dirHDSchwinger_mono_test {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {L : ℝ} (hL : 0 < L) {n : ℕ} (f₁ f₂ : Fin n → TestFnR2)
    (h1_nn : ∀ j x, 0 ≤ (f₁ j).toFun x) (hle : ∀ j x, (f₁ j).toFun x ≤ (f₂ j).toFun x) :
    dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL n f₁ ≤
      dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL n f₂ := by
  let L_T : ℝ := 4 * (L + 1)
  have hLT : 0 < L_T := by dsimp only [L_T]; positivity
  let t : ℝ × ℝ := (L_T / 4, L_T / 4)
  let f₁' : Fin n → TestFnR2 := fun j => (f₁ j).euclidAct 0 t
  let f₂' : Fin n → TestFnR2 := fun j => (f₂ j).euclidAct 0 t
  have hΩ'_sub : dirSquare (0 + 0) (euclidIsom 0 t (0, 0)) L ⊆
      Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2) := by
    rw [← euclidIsom_image_dirSquare]; rintro _ ⟨x, hx, rfl⟩
    simp only [dirSquare, euclidIsom, rot2D_zero, Set.mem_image, Set.mem_prod, Set.mem_Ioo, t, L_T] at hx ⊢
    obtain ⟨w, hw, hwx⟩ := hx
    have hx1 : x.1 = w.1 := by have := congrArg Prod.fst hwx; simpa using this.symm
    have hx2 : x.2 = w.2 := by have := congrArg Prod.snd hwx; simpa using this.symm
    rw [hx1, hx2]; exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  let N : ℕ → ℕ := fun r => 2 * (r + 2)
  have hN4 : ∀ r, 4 ≤ N r := fun r => by dsimp only [N]; omega
  have hN1 : ∀ r, 1 ≤ N r := fun r => by dsimp only [N]; omega
  have hNeven : ∀ r, N r % 2 = 0 := fun r => by dsimp only [N]; omega
  have hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun r hr => by dsimp only [N]; omega⟩))
  have hlim1 := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t (0, 0)) hL hlam.le hΩ'_sub hN4 hNeven hδ0 n f₁'
  have hlim2 := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t (0, 0)) hL hlam.le hΩ'_sub hN4 hNeven hδ0 n f₂'
  rw [← dirHDSchwinger_euclidAct m hm lam hlam.le 0 0 t (0, 0) L hL n f₁,
    ← dirHDSchwinger_euclidAct m hm lam hlam.le 0 0 t (0, 0) L hL n f₂]
  refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun r => ?_)
  dsimp only
  let δ := latSpacing L_T (N r)
  let Ωq := latQuarterSites L_T (N r) (dirSquare (0 + 0) (euclidIsom 0 t (0, 0)) L)
  let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
  let g₁ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x => if x ∈ Ωq then (f₁' j).toFun (latticeScale δ (finToInt2D x)) else 0
  let g₂ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x => if x ∈ Ωq then (f₂' j).toFun (latticeScale δ (finToInt2D x)) else 0
  have heq1 : latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq (fun j x => (f₁' j).toFun (latticeScale δ (finToInt2D x))) =
      latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq g₁ := by
    unfold latHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun φ => Finset.prod_congr rfl fun j _ => ?_)
    congr 1; exact Finset.sum_congr rfl fun i _ => by simp [g₁, i.2]
  have heq2 : latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq (fun j x => (f₂' j).toFun (latticeScale δ (finToInt2D x))) =
      latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq g₂ := by
    unfold latHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun φ => Finset.prod_congr rfl fun j _ => ?_)
    congr 1; exact Finset.sum_congr rfl fun i _ => by simp [g₂, i.2]
  rw [heq1, heq2]
  exact latHDSchwinger_mono_volume_and_test hLT hm (by have := hN4 r; omega) hlam Δc (Finset.Subset.refl Ωq)
    (fun j x => by by_cases h : x ∈ Ωq <;> simp [g₁, h, f₁', h1_nn])
    (fun j x => by by_cases h : x ∈ Ωq <;> simp [g₁, g₂, h, f₁', f₂', hle])
    (fun j x hx => by simp [g₁, hx]) (fun j x hx => by simp [g₂, hx])

/-- Volume-uniform `L⁴` moment bound on `T²_{2^k}` (`k ≥ 3`) for any nonnegative, reflection-symmetric
test function supported in `[1/4, 3/4]²`. -/
theorem torus_scaled_phi4_moment_le {k : ℕ} (hk3 : 3 ≤ k) {m lam B α ε : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hB : 0 ≤ B) (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {f : TestFnR2} (hf_nn : ∀ x, 0 ≤ f.toFun x)
    (hf_supp : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → f.toFun x = 0)
    (hf_sym1 : ∀ x, f.toFun (1 - x.1, x.2) = f.toFun x) (hf_sym2 : ∀ x, f.toFun (x.1, 1 - x.2) = f.toFun x)
    (hf_int : ∫ x : ℝ × ℝ, f.toFun x = α) (hf_bd : ∀ x, f.toFun x ≤ α * (B / ε ^ 2)) :
    ∫ ω, (phiTorusFn k hm f ω) ^ 4 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
      Real.sqrt (neuExpBound m (2 * lam) 0) * α ^ 4 *
        (8 * (diagBumpConst m B + farCellSumConst m)) ^ 2 * ε ^ (-(1 : ℝ) / 3) := by
  let L : ℕ := 2 ^ k; let cL : ℝ := (L : ℝ) ^ 2; let mL : ℝ := torusMass L m
  have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  let μ := torusMeasure L (pow2_ge_one k) m hm lam hlam.le
  have hpr := unitCellEmbed_props (k := k) (by omega) hf_supp hf_sym1 hf_sym2
  let u : ℝ × ℝ → ℝ := fun y => α⁻¹ * unitCellEmbed L f.toFun y
  have hu_m : Measurable u := hpr.1.const_mul α⁻¹
  have hu_nn : ∀ y, 0 ≤ u y := fun y => mul_nonneg (inv_nonneg.mpr hα.le) (by
    unfold unitCellEmbed; by_cases hy : y ∈ unitSquare
    · rw [Set.indicator_of_mem hy]; exact hf_nn _
    · rw [Set.indicator_of_notMem hy])
  have hu_bd : ∀ y ∈ unitSquare, u y ≤ B / ε ^ 2 := fun y hy => by
    dsimp only [u]; unfold unitCellEmbed; rw [Set.indicator_of_mem hy]
    exact (mul_le_mul_of_nonneg_left (hf_bd _) (inv_nonneg.mpr hα.le)).trans_eq (inv_mul_cancel_left₀ hα.ne' _)
  have hu_abd : ∀ y ∈ unitSquare, |u y| ≤ B / ε ^ 2 := fun y hy => by rw [abs_of_nonneg (hu_nn y)]; exact hu_bd y hy
  have h_emb_int : ∫ y in unitSquare, cL * unitCellEmbed L f.toFun y = ∫ x : ℝ × ℝ, f.toFun x := by
    have hL6 : 2 * 2 + 2 ≤ L := by have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3; omega
    have hf2 : f.SupportedIn 2 := fun x hx => hf_supp x fun hm' => by
      simp only [Set.mem_prod, Set.mem_Icc] at hm'; simp only [Nat.cast_ofNat] at hx
      rcases hx with h | h | h | h <;> linarith [hm'.1.1, hm'.1.2, hm'.2.1, hm'.2.2]
    have h1 := integral_torusEmbed_mul_eq_l2Inner L 2 hL6 f (TestFnR2.smoothBumpR2 1) hf2 (TestFnR2.smoothBumpR2_supportedIn 1)
    have hmul : ∀ x : ℝ × ℝ, f.toFun x * (TestFnR2.smoothBumpR2 1).toFun x = f.toFun x := fun x => by
      by_cases hx : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)
      · simp only [Set.mem_prod, Set.mem_Icc] at hx
        rw [TestFnR2.smoothBumpR2_eq_one 1 (by simp only [Nat.cast_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
          (by simp only [Nat.cast_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩), mul_one]
      · rw [hf_supp x hx, zero_mul]
    have hL_eq : ∫ y in unitSquare, cL * unitCellEmbed L f.toFun y =
        cL * ∫ y in unitSquare, torusEmbed L f.toFun y * torusEmbed L (TestFnR2.smoothBumpR2 1).toFun y := by
      rw [integral_const_mul]; congr 1
      exact setIntegral_congr_fun measurableSet_unitSquare fun y hy => by simp [unitCellEmbed, hy, ← torusEmbed_mul, hmul]
    rw [hL_eq, h1]; unfold TestFnR2.l2Inner; exact integral_congr_ae (Eventually.of_forall hmul)
  have hu_int : ∫ y in unitSquare, cL * u y = 1 := by
    rw [show (fun y => cL * u y) = fun y => α⁻¹ * (cL * unitCellEmbed L f.toFun y) from funext fun _ => by dsimp [u]; ring,
      integral_const_mul, h_emb_int, hf_int, inv_mul_cancel₀ hα.ne']
  let W : Fin L → Fin L → GFFSample → ℝ := fun i j =>
    wickLimitRep mL hmL le_rfl (measurable_chessTile k hu_m i j) (div_nonneg hB (sq_nonneg ε))
      (fun y _ => abs_chessTile_le k (div_nonneg hB (sq_nonneg ε)) hu_abd i j y)
  have hGFF := gff_prod_chessTile_wick_le k hm hB hε0 hε1 (d₀ := 1) (p := 2) le_rfl (by omega) (by omega) hu_m hu_nn
    (fun y hy => by dsimp [u]; rw [hpr.2.2.1 y hy, mul_zero]) hu_int hu_bd
    (fun y a b c d => by dsimp [u]; rw [hpr.2.2.2.2.2.1 y a b c d]) (fun y a b c d => by dsimp [u]; rw [hpr.2.2.2.2.2.2 y a b c d])
    W (fun i j => measurable_wickLimitRep _ _ _ _ _ _) (fun i j => wickLimitRep_ae_eq _ _ _ _ _ _)
  let S : ℝ := (4 * 2 : ℕ) * (diagBumpConst m B + farCellSumConst m) * ε ^ (-(1 : ℝ) / 6)
  have hS_nn : 0 ≤ S := by have := diagBumpConst_pos hm hB; have := farCellSumConst_pos hm; dsimp [S]; positivity
  have hcb := (chessboard_wick_moment_integrable_and_le k hm hlam (n := 1) (p := 2) le_rfl (by omega) (by omega)
    cL hu_m (div_nonneg hB (sq_nonneg ε)) hu_abd
    (fun y hy h1 => by dsimp [u]; rw [hpr.2.2.2.1 y hy h1, mul_zero])
    (fun y hy h2 => by dsimp [u]; rw [hpr.2.2.2.2.1 y hy h2, mul_zero])
    W (fun i j => measurable_wickLimitRep _ _ _ _ _ _) (fun i j => wickLimitRep_ae_eq _ _ _ _ _ _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg 1) hS_nn) _) hGFF).2
  have hF_ae : phiTorusFn k hm f =ᵐ[torusGFFMeasure L Nat.one_le_two_pow m hm]
      fun ω => cL * (wickSmearedLimit mL hmL le_rfl (measurable_torusEmbed L f.measurable) f.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y) : GFFSample → ℝ) ω := by
    have h1 := phiSmeared_ae_eq mL hmL ((measurable_torusEmbed L f.measurable).const_mul cL)
      (mul_nonneg (sq_nonneg _) f.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (sq_nonneg _))
    have h12 := wickSmearedLimit_ae_eq_of_ae_test hmL le_rfl
      ((measurable_torusEmbed L f.measurable).const_mul cL) ((measurable_torusEmbed L f.measurable).const_mul cL)
      (mul_nonneg (sq_nonneg _) f.supNorm_nonneg) (mul_nonneg (abs_nonneg cL) f.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (sq_nonneg _))
      (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_nonneg cL))
      (Eventually.of_forall fun _ => rfl)
    have h2 : (wickSmearedLimit mL hmL le_rfl ((measurable_torusEmbed L f.measurable).const_mul cL) (mul_nonneg (abs_nonneg cL) f.supNorm_nonneg)
        (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_nonneg cL)) : GFFSample → ℝ) =ᵐ[gffMeasure mL hmL]
        fun ω => cL * (wickSmearedLimit mL hmL le_rfl (measurable_torusEmbed L f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y) : GFFSample → ℝ) ω := by
      rw [wickSmearedLimit_const_mul hmL le_rfl cL (measurable_torusEmbed L f.measurable) f.supNorm_nonneg (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y)]
      exact (Lp.coeFn_smul cL (wickSmearedLimit mL hmL le_rfl (measurable_torusEmbed L f.measurable) f.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y))).mono fun _ ha => by rw [Pi.smul_apply, smul_eq_mul] at ha; exact ha
    filter_upwards [h1, h2] with ω a1 a2; change phiSmeared mL hmL _ _ _ ω = _; rw [a1, h12, a2]
  have hF_eq : phiTorusFn k hm f =ᵐ[μ] fun ω => α * (cL * W ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ ω) := by
    refine ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le ?_
    have h1 := wickSmearedLimit_chessTile_zero_zero k hmL le_rfl hu_m (div_nonneg hB (sq_nonneg ε)) hu_abd
      (fun y hy h1 => by dsimp [u]; rw [hpr.2.2.2.1 y hy h1, mul_zero]) (fun y hy h2 => by dsimp [u]; rw [hpr.2.2.2.2.1 y hy h2, mul_zero])
    have h2 : (wickSmearedLimit mL hmL le_rfl (hpr.1.const_mul α⁻¹) (mul_nonneg (abs_nonneg α⁻¹) f.supNorm_nonneg)
        (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpr.2.1 y) (abs_nonneg α⁻¹)) : GFFSample → ℝ) =ᵐ[gffMeasure mL hmL]
        fun ω => α⁻¹ * (wickSmearedLimit mL hmL le_rfl hpr.1 f.supNorm_nonneg (fun y _ => hpr.2.1 y) : GFFSample → ℝ) ω := by
      rw [wickSmearedLimit_const_mul hmL le_rfl α⁻¹ hpr.1 f.supNorm_nonneg (fun y _ => hpr.2.1 y)]
      exact (Lp.coeFn_smul α⁻¹ (wickSmearedLimit mL hmL le_rfl hpr.1 f.supNorm_nonneg (fun y _ => hpr.2.1 y))).mono
        fun _ ha => by rw [Pi.smul_apply, smul_eq_mul] at ha; exact ha
    have h3 := wickSmearedLimit_ae_eq_of_ae_test hmL le_rfl hu_m (hpr.1.const_mul α⁻¹) (div_nonneg hB (sq_nonneg ε))
      (mul_nonneg (abs_nonneg α⁻¹) f.supNorm_nonneg) hu_abd
      (fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpr.2.1 y) (abs_nonneg α⁻¹)) (Eventually.of_forall fun _ => rfl)
    have h4 := wickSmearedLimit_ae_eq_of_ae_test hmL le_rfl hpr.1 (measurable_torusEmbed L f.measurable) f.supNorm_nonneg f.supNorm_nonneg
      (fun y _ => hpr.2.1 y) (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y)
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by rw [unitCellEmbed, Set.indicator_of_mem hy])
    filter_upwards [hF_ae, wickLimitRep_ae_eq mL hmL le_rfl (measurable_chessTile k hu_m ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩)
      (div_nonneg hB (sq_nonneg ε)) (fun y _ => abs_chessTile_le k (div_nonneg hB (sq_nonneg ε)) hu_abd ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ y),
      h2] with ω hf hw he2
    dsimp only [W]; rw [hf, hw, h1, h3, he2, h4]; field_simp [hα.ne']
  have hint_eq : ∫ ω, (phiTorusFn k hm f ω) ^ 4 ∂μ = α ^ 4 * ∫ ω, (cL * W ⟨0, pow2_ge_one k⟩ ⟨0, pow2_ge_one k⟩ ω) ^ 4 ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (hF_eq.mono fun ω hω => by dsimp only; rw [hω, mul_pow])
  rw [hint_eq]
  refine (mul_le_mul_of_nonneg_left hcb (pow_nonneg hα.le 4)).trans_eq ?_
  rw [Real.sqrt_mul (neuExpBound_pos m (2 * lam) 0).le]
  simp only [Nat.cast_one, one_mul]
  rw [show S ^ (2 * 2 * 1) = (S ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg S)]
  have hS_sq : S ^ 2 = (8 * (diagBumpConst m B + farCellSumConst m)) ^ 2 * ε ^ (-(1 : ℝ) / 3) := by
    dsimp only [S]; rw [mul_pow, ← Real.rpow_natCast (ε ^ (-(1 : ℝ) / 6)) 2, ← Real.rpow_mul hε0.le]; norm_num
  rw [hS_sq]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
