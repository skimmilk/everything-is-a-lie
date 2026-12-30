/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfMeasure

/-!
# Continuum Dirichlet Eigenfunction Action and Heat-Kernel Bounds

Establishes the spectral properties of the continuum Dirichlet Green kernel `dirGreenKernelUnit m`
on `[0, 1]²`:

1. **Orthonormality and Eigenfunction Action (`integral_sin2D_mul_sin2D`,
   `integral_dirHeatKernel1D_mul_sin1D`, `integral_dirGreenKernelUnit_mul_sin2D`,
   `integral_dirGreenKernelUnit_mul_sin2D_sin2D`):**
   proves that `sin2D k` is an orthonormal eigenbasis of `dirGreenKernelUnit m` with eigenvalue
   `(dirEig m k)⁻¹`.
2. **Heat-Kernel Integrability and Summability Helpers (`measurable_dirGreenKernelUnit`,
   `integrableOn_dirGreenKernelUnit_integrand`, `summable_dirEig_inv_exp`,
   `summable_dirEig_inv_sq`):**
   supplies the pointwise integrability and eigenmode summability needed for `L²` and `L⁴`
   convergence of `dirCov m K → dirGreenKernelUnit m`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Orthonormality of `sin2D` and Eigenfunction Action -/

private lemma integral_Icc_sin1D_mul_sin1D (a b : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, sin1D a t * sin1D b t = if a = b ∧ a ≠ 0 then 1 else 0 := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases ha : a = 0
  · subst ha; simp [sin1D]
  by_cases hb : b = 0
  · subst hb; simp [sin1D, ha]
  simpa [ha, hb] using integral_sin1D_mul_sin1D a b

/-- Exact `L²([0, 1]²)` orthonormality of the 2D Dirichlet sine basis `sin2D`. -/
theorem integral_sin2D_mul_sin2D (a b : ℕ × ℕ) :
    ∫ x in unitSquare, sin2D a x * sin2D b x =
      if a = b ∧ a.1 ≠ 0 ∧ a.2 ≠ 0 then 1 else 0 := by
  have hrew : (fun x : ℝ × ℝ => sin2D a x * sin2D b x) =
      fun x => (sin1D a.1 x.1 * sin1D b.1 x.1) * (sin1D a.2 x.2 * sin1D b.2 x.2) :=
    funext fun x => by unfold sin2D; ring
  rw [hrew, unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := fun t => sin1D a.1 t * sin1D b.1 t) (g := fun s => sin1D a.2 s * sin1D b.2 s),
    integral_Icc_sin1D_mul_sin1D, integral_Icc_sin1D_mul_sin1D]
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  split_ifs <;> (simp_all; try omega)

theorem summable_exp_neg_pi_sq_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)) :=
  ((summable_exp_neg_mode_sq (show 0 < t / 4 by positivity)).comp_injective Int.ofNat_injective).congr
    fun n => by dsimp; congr 1; push_cast; ring

theorem summable_dirEig_inv_exp {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    Summable (fun k : ℕ × ℕ => (dirEig m k)⁻¹ * Real.exp (-(dirEig m k) * ε)) := by
  have h1d := summable_exp_neg_pi_sq_nat hε
  refine ((h1d.mul_of_nonneg h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left (m ^ 2)⁻¹).of_nonneg_of_le
    (fun k => mul_nonneg (inv_nonneg.mpr (dirEig_pos hm k).le) (Real.exp_pos _).le) fun k => ?_
  have he : m ^ 2 ≤ dirEig m k := by unfold dirEig neuEig; nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ), sq_nonneg Real.pi]
  have hexp : Real.exp (-(dirEig m k) * ε) ≤ Real.exp (-(Real.pi ^ 2 * (k.1 : ℝ) ^ 2) * ε) * Real.exp (-(Real.pi ^ 2 * (k.2 : ℝ) ^ 2) * ε) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold dirEig neuEig; nlinarith [sq_nonneg m]
  exact mul_le_mul (inv_anti₀ (sq_pos_of_pos hm) he) hexp (Real.exp_pos _).le (by positivity)

theorem summable_dirEig_inv_sq {m : ℝ} (hm : 0 < m) :
    Summable (fun k : ℕ × ℕ => (dirEig m k)⁻¹ ^ 2) := by
  have h1 : Summable (fun k : ℕ => (Real.pi ^ 2 * (k : ℝ) ^ 2 + m ^ 2 / 2)⁻¹) := by
    have hp := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((hp.mul_left (Real.pi ^ 2)⁻¹).add (summable_of_ne_finset_zero (s := {0}) (f := fun n => if n = 0 then (m ^ 2 / 2)⁻¹ else 0)
        fun n hn => by simp [Finset.mem_singleton.not.mp hn]))
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte, add_zero]
      rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hm]
  refine (h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  rw [sq, ← mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  unfold dirEig neuEig
  set A : ℝ := Real.pi ^ 2 * (k.1 : ℝ) ^ 2 + m ^ 2 / 2
  set B : ℝ := Real.pi ^ 2 * (k.2 : ℝ) ^ 2 + m ^ 2 / 2
  have hAB : Real.pi ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) + m ^ 2 = A + B := by dsimp [A, B]; ring
  rw [hAB]; nlinarith [sq_nonneg (A - B), show 0 ≤ A by dsimp [A]; positivity, show 0 ≤ B by dsimp [B]; positivity]

/-- Exact eigenfunction action of `dirHeatKernel1D t` on `sin1D k`. -/
theorem integral_dirHeatKernel1D_mul_sin1D {t : ℝ} (ht : 0 < t) (k : ℕ) (u : ℝ) :
    ∫ v in Set.Icc (0 : ℝ) 1, dirHeatKernel1D t u v * sin1D k v =
      Real.exp (-(Real.pi ^ 2 * (k : ℝ) ^ 2) * t) * sin1D k u := by
  let f : ℕ → ℝ → ℝ := fun n v => (Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u) * (sin1D n v * sin1D k v)
  have hpt : ∀ v : ℝ, dirHeatKernel1D t u v * sin1D k v = ∑' n : ℕ, f n v := fun v => by
    rw [dirHeatKernel1D_eq_tsum_sin ht u v, ← tsum_mul_right]; exact tsum_congr fun n => by dsimp [f]; ring
  simp_rw [hpt]
  have hsum_ne_top : ∑' n : ℕ, ∫⁻ v in Set.Icc (0 : ℝ) 1, ‖f n v‖ₑ ≠ ∞ := by
    have hbd : ∀ n : ℕ, ∫⁻ v in Set.Icc (0 : ℝ) 1, ‖f n v‖ₑ ≤
        ENNReal.ofReal (4 * Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)) := fun n => by
      calc _ ≤ ∫⁻ _v in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (4 * Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)) :=
            lintegral_mono fun v => by
              rw [Real.enorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [f]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hs2 : Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 ≤ 4 := by
                rw [Real.mul_self_sqrt (by norm_num)]
                have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; linarith
              have hprod : |sin1D n u| * (|sin1D n v| * |sin1D k v|) ≤ 4 :=
                (mul_le_mul (abs_sin1D_le n u) (mul_le_mul (abs_sin1D_le n v) (abs_sin1D_le k v) (abs_nonneg _)
                  (Real.sqrt_nonneg 2)) (by positivity) (Real.sqrt_nonneg 2)).trans (by linarith)
              nlinarith [Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)]
        _ = ENNReal.ofReal (4 * Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)) := by
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((summable_exp_neg_pi_sq_nat ht).mul_left 4)]
    exact ENNReal.ofReal_lt_top
  rw [integral_tsum (f := f) (fun n => (continuous_const.mul ((continuous_sin1D n).mul (continuous_sin1D k))).aestronglyMeasurable)
    hsum_ne_top]
  have hterm : ∀ n : ℕ, ∫ v in Set.Icc (0 : ℝ) 1, f n v =
      (Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u) * (if n = k ∧ n ≠ 0 then 1 else 0) := fun n => by
    dsimp only [f]; rw [integral_const_mul, integral_Icc_sin1D_mul_sin1D]
  simp_rw [hterm]
  rw [tsum_eq_single k (fun n hn => by simp [hn])]
  by_cases hk : k = 0
  · subst hk; simp [sin1D]
  · simp [hk]

private lemma integral_Icc_heatKernel1D_eq_one {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∫ w in Set.Icc a (a + 1), heatKernel1D s w = 1 := by
  let f : ℤ → ℝ → ℝ := fun n w => Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * s) * Real.cos (2 * Real.pi * (n : ℝ) * w)
  have hpt : ∀ w, heatKernel1D s w = ∑' n : ℤ, f n w := fun w => (heatKernel1D_eq_tsum_cos hs w).symm
  simp_rw [hpt]
  have hsum_ne_top : ∑' n : ℤ, ∫⁻ w in Set.Icc a (a + 1), ‖f n w‖ₑ ≠ ∞ := by
    have hbd : ∀ n : ℤ, ∫⁻ w in Set.Icc a (a + 1), ‖f n w‖ₑ ≤
        ENNReal.ofReal (Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * s)) := fun n => by
      calc _ ≤ ∫⁻ _w in Set.Icc a (a + 1), ENNReal.ofReal (Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * s)) :=
            lintegral_mono fun w => by
              rw [Real.enorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [f]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
        _ = ENNReal.ofReal (Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * s)) := by
            rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_exp_neg_mode_sq hs)]
    exact ENNReal.ofReal_lt_top
  rw [integral_tsum (f := f) (fun n => (by fun_prop : Continuous (f n)).aestronglyMeasurable) hsum_ne_top, tsum_eq_single (0 : ℤ)]
  · dsimp only [f]; simp [Measure.real_def]
  · intro n hn; dsimp only [f]
    rw [integral_const_mul, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith)]
    have hc : 2 * Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hd : ∀ w ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun x => Real.sin (2 * Real.pi * (n : ℝ) * x) / (2 * Real.pi * (n : ℝ)))
          (Real.cos (2 * Real.pi * (n : ℝ) * w)) w := fun w _ => by
      have h1 := ((Real.hasDerivAt_sin (2 * Real.pi * (n : ℝ) * w)).comp w
        ((hasDerivAt_id w).const_mul (2 * Real.pi * (n : ℝ)))).div_const (2 * Real.pi * (n : ℝ))
      simpa [Function.comp_def, mul_one, mul_div_cancel_right₀ _ hc] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hper : Real.sin (2 * Real.pi * (n : ℝ) * (a + 1)) = Real.sin (2 * Real.pi * (n : ℝ) * a) := by
      rw [mul_add, mul_one, show 2 * Real.pi * (n : ℝ) = (n : ℤ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
    rw [hper, sub_self, mul_zero]

private lemma continuous_heatKernel1D {s : ℝ} (hs : 0 < s) : Continuous (heatKernel1D s) := by
  have heq : heatKernel1D s = fun w =>
      ∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * s) * Real.cos (2 * Real.pi * (n : ℝ) * w) :=
    funext fun w => (heatKernel1D_eq_tsum_cos hs w).symm
  rw [heq]
  exact continuous_tsum (fun n => by fun_prop) (summable_exp_neg_mode_sq hs) fun n w => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integral_Icc_abs_dirHeatKernel1D_le {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∫ v in Set.Icc (0 : ℝ) 1, |dirHeatKernel1D t u v| ≤ 2 := by
  have ht4 : 0 < t / 4 := by positivity
  have hcont_h : Continuous (heatKernel1D (t / 4)) := continuous_heatKernel1D ht4
  have h1 : IntegrableOn (fun v => heatKernel1D (t / 4) ((u - v) / 2)) (Set.Icc 0 1) volume :=
    (hcont_h.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun v => heatKernel1D (t / 4) ((u + v) / 2)) (Set.Icc 0 1) volume :=
    (hcont_h.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc
  have hI1 : ∫ v in Set.Icc (0 : ℝ) 1, heatKernel1D (t / 4) ((u - v) / 2) ≤ 2 := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_add (f := heatKernel1D (t / 4)) (a := (0 : ℝ)) (b := 1)
      (c := -(1 / 2 : ℝ)) (d := u / 2) (by norm_num)
    have hrew : (fun v => heatKernel1D (t / 4) ((u - v) / 2)) =
        fun v => heatKernel1D (t / 4) (-(1 / 2 : ℝ) * v + u / 2) := funext fun v => by congr 1; ring
    rw [hrew, hcomp, show (-(1 / 2 : ℝ))⁻¹ = -2 by norm_num, smul_eq_mul, mul_zero, zero_add, mul_one,
      intervalIntegral.integral_symm, neg_mul, mul_neg, neg_neg, show -(1 / 2 : ℝ) + u / 2 = u / 2 - 1 / 2 by ring,
      intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
    have hle := setIntegral_mono_set (μ := volume)
      (hcont_h.continuousOn.integrableOn_compact (K := Set.Icc (u / 2 - 1) (u / 2 - 1 + 1)) isCompact_Icc)
      (Eventually.of_forall fun w => heatKernel1D_nonneg (t / 4) w)
      (LE.le.eventuallyLE (fun x (hx : x ∈ Set.Icc (u / 2 - 1 / 2) (u / 2)) =>
        show x ∈ Set.Icc (u / 2 - 1) (u / 2 - 1 + 1) from ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    rw [integral_Icc_heatKernel1D_eq_one ht4 (u / 2 - 1)] at hle; linarith
  have hI2 : ∫ v in Set.Icc (0 : ℝ) 1, heatKernel1D (t / 4) ((u + v) / 2) ≤ 2 := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_add (f := heatKernel1D (t / 4)) (a := (0 : ℝ)) (b := 1)
      (c := (1 / 2 : ℝ)) (d := u / 2) (by norm_num)
    have hrew : (fun v => heatKernel1D (t / 4) ((u + v) / 2)) =
        fun v => heatKernel1D (t / 4) ((1 / 2 : ℝ) * v + u / 2) := funext fun v => by congr 1; ring
    rw [hrew, hcomp, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, smul_eq_mul, mul_zero, zero_add, mul_one,
      intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
    have hle := setIntegral_mono_set (μ := volume)
      (hcont_h.continuousOn.integrableOn_compact (K := Set.Icc (u / 2) (u / 2 + 1)) isCompact_Icc)
      (Eventually.of_forall fun w => heatKernel1D_nonneg (t / 4) w)
      (LE.le.eventuallyLE (fun x (hx : x ∈ Set.Icc (u / 2) (1 / 2 + u / 2)) =>
        show x ∈ Set.Icc (u / 2) (u / 2 + 1) from ⟨hx.1, by linarith [hx.2]⟩))
    rw [integral_Icc_heatKernel1D_eq_one ht4 (u / 2)] at hle; linarith
  have habs_int : IntegrableOn (fun v => |dirHeatKernel1D t u v|) (Set.Icc 0 1) volume :=
    (((hcont_h.comp (by fun_prop)).sub (hcont_h.comp (by fun_prop))).const_mul (1 / 2)).abs.continuousOn.integrableOn_compact isCompact_Icc
  calc ∫ v in Set.Icc (0 : ℝ) 1, |dirHeatKernel1D t u v|
      ≤ ∫ v in Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) * (heatKernel1D (t / 4) ((u - v) / 2) + heatKernel1D (t / 4) ((u + v) / 2)) :=
        setIntegral_mono_on habs_int ((h1.add h2).const_mul (1 / 2)) measurableSet_Icc fun v _ => by
          unfold dirHeatKernel1D
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) (by norm_num)
          rw [abs_of_nonneg (heatKernel1D_nonneg _ _), abs_of_nonneg (heatKernel1D_nonneg _ _)]
    _ = (1 / 2 : ℝ) * ((∫ v in Set.Icc (0 : ℝ) 1, heatKernel1D (t / 4) ((u - v) / 2)) +
          ∫ v in Set.Icc (0 : ℝ) 1, heatKernel1D (t / 4) ((u + v) / 2)) := by rw [integral_const_mul, integral_add h1 h2]
    _ ≤ 2 := by linarith

theorem measurable_dirHeatKernel1D_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ => dirHeatKernel1D p.1 p.2.1 p.2.2) := by
  have hm_h : Measurable (fun q : ℝ × ℝ => heatKernel1D q.1 q.2) := by
    unfold heatKernel1D
    exact ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_fst)).inv).mul
      (Measurable.tsum fun n : ℤ => Real.continuous_exp.measurable.comp
        ((((measurable_const.sub measurable_snd).pow_const 2).neg).div (measurable_const.mul measurable_fst)))
  unfold dirHeatKernel1D
  exact measurable_const.mul ((hm_h.comp ((measurable_fst.div_const 4).prodMk
    (((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).div_const 2))).sub
    (hm_h.comp ((measurable_fst.div_const 4).prodMk
    (((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)).div_const 2))))

theorem measurable_dirGreenKernelUnit (m : ℝ) :
    Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2) := by
  unfold dirGreenKernelUnit
  exact ((((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
    (measurable_dirHeatKernel1D_uncurry.comp (measurable_snd.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))))).mul
    (measurable_dirHeatKernel1D_uncurry.comp (measurable_snd.prodMk ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).stronglyMeasurable.integral_prod_right'.measurable)

/-- Exact eigenfunction action of `dirGreenKernelUnit m` on `sin2D k`. -/
theorem integral_dirGreenKernelUnit_mul_sin2D {m : ℝ} (hm : 0 < m) (k : ℕ × ℕ) (x : ℝ × ℝ) :
    ∫ y in unitSquare, dirGreenKernelUnit m x y * sin2D k y = (dirEig m k)⁻¹ * sin2D k x := by
  let νt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let νy : Measure (ℝ × ℝ) := volume.restrict unitSquare
  let H : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    Real.exp (-(m ^ 2) * p.1) * dirHeatKernel1D p.1 x.1 p.2.1 * dirHeatKernel1D p.1 x.2 p.2.2 * sin2D k p.2
  have hH_meas : Measurable H :=
    ((((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_dirHeatKernel1D_uncurry.comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_fst.comp measurable_snd))))).mul
      (measurable_dirHeatKernel1D_uncurry.comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_snd.comp measurable_snd))))).mul
      ((continuous_sin2D k).measurable.comp measurable_snd))
  have hH_int : Integrable H (νt.prod νy) := by
    rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
    have hinner : ∀ t > (0 : ℝ), Integrable (fun y => H (t, y)) νy ∧
        ∫ y, ‖H (t, y)‖ ∂νy ≤ 8 * Real.exp (-(m ^ 2) * t) := fun t ht => by
      have hch : Continuous (heatKernel1D (t / 4)) := continuous_heatKernel1D (by positivity)
      have hdh : ∀ u : ℝ, Continuous (fun v : ℝ => dirHeatKernel1D t u v) := fun u => by
        unfold dirHeatKernel1D; exact continuous_const.mul ((hch.comp (by fun_prop)).sub (hch.comp (by fun_prop)))
      have hcont_y : Continuous (fun y : ℝ × ℝ => H (t, y)) := by
        dsimp only [H]
        exact ((continuous_const.mul ((hdh x.1).comp continuous_fst)).mul ((hdh x.2).comp continuous_snd)).mul (continuous_sin2D k)
      have habs_int : Integrable (fun y : ℝ × ℝ => |dirHeatKernel1D t x.1 y.1| * |dirHeatKernel1D t x.2 y.2|) νy :=
        (((hdh x.1).abs.comp continuous_fst).mul ((hdh x.2).abs.comp continuous_snd)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      refine ⟨hcont_y.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc), ?_⟩
      calc ∫ y, ‖H (t, y)‖ ∂νy
          ≤ ∫ y, (2 * Real.exp (-(m ^ 2) * t)) * (|dirHeatKernel1D t x.1 y.1| * |dirHeatKernel1D t x.2 y.2|) ∂νy :=
            integral_mono (hcont_y.norm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
              (habs_int.const_mul _) fun y => by
              dsimp only [H]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hs := abs_sin2D_le k y
              have hnn : 0 ≤ Real.exp (-(m ^ 2) * t) * |dirHeatKernel1D t x.1 y.1| * |dirHeatKernel1D t x.2 y.2| :=
                mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg _)
              have hmul := mul_le_mul_of_nonneg_left hs hnn
              linarith
        _ = (2 * Real.exp (-(m ^ 2) * t)) * ((∫ v in Set.Icc (0 : ℝ) 1, |dirHeatKernel1D t x.1 v|) *
              ∫ w in Set.Icc (0 : ℝ) 1, |dirHeatKernel1D t x.2 w|) := by
            rw [integral_const_mul, show νy = volume.restrict unitSquare from rfl, unitSquare, Measure.volume_eq_prod,
              ← Measure.prod_restrict, integral_prod_mul (f := fun v => |dirHeatKernel1D t x.1 v|)
                (g := fun w => |dirHeatKernel1D t x.2 w|)]
        _ ≤ (2 * Real.exp (-(m ^ 2) * t)) * (2 * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (integral_Icc_abs_dirHeatKernel1D_le ht x.1)
              (integral_Icc_abs_dirHeatKernel1D_le ht x.2) (integral_nonneg fun _ => abs_nonneg _) zero_le_two)
              (by positivity)
        _ = 8 * Real.exp (-(m ^ 2) * t) := by ring
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hinner t ht).1, ?_⟩
    exact ((integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 0).const_mul 8).mono'
      hH_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact (hinner t ht).2)
  have hrew : ∫ y in unitSquare, dirGreenKernelUnit m x y * sin2D k y = ∫ y, ∫ t, H (t, y) ∂νt ∂νy :=
    integral_congr_ae (Eventually.of_forall fun y => by unfold dirGreenKernelUnit; dsimp only [H, νt]; rw [← integral_mul_const])
  rw [hrew, integral_integral_swap (f := fun y t => H (t, y)) hH_int.swap]
  have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ y in unitSquare, H (t, y) = Real.exp (-(dirEig m k) * t) * sin2D k x := fun t ht => by
    have hfactor : (fun y : ℝ × ℝ => H (t, y)) = fun y => Real.exp (-(m ^ 2) * t) *
        ((dirHeatKernel1D t x.1 y.1 * sin1D k.1 y.1) * (dirHeatKernel1D t x.2 y.2 * sin1D k.2 y.2)) :=
      funext fun y => by dsimp only [H]; unfold sin2D; ring
    rw [hfactor, integral_const_mul, unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun v => dirHeatKernel1D t x.1 v * sin1D k.1 v)
        (g := fun w => dirHeatKernel1D t x.2 w * sin1D k.2 w),
      integral_dirHeatKernel1D_mul_sin1D ht k.1 x.1, integral_dirHeatKernel1D_mul_sin1D ht k.2 x.2]
    unfold dirEig neuEig sin2D
    rw [show Real.exp (-(m ^ 2) * t) * (Real.exp (-(Real.pi ^ 2 * (k.1 : ℝ) ^ 2) * t) * sin1D k.1 x.1 *
        (Real.exp (-(Real.pi ^ 2 * (k.2 : ℝ) ^ 2) * t) * sin1D k.2 x.2)) =
      (Real.exp (-(m ^ 2) * t) * Real.exp (-(Real.pi ^ 2 * (k.1 : ℝ) ^ 2) * t) *
        Real.exp (-(Real.pi ^ 2 * (k.2 : ℝ) ^ 2) * t)) * (sin1D k.1 x.1 * sin1D k.2 x.2) by ring,
      ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_t, integral_mul_const,
    integral_exp_mul_Ioi (by linarith [dirEig_pos hm k] : -(dirEig m k) < 0) 0]
  simp [div_eq_mul_inv]

/-- Exact diagonal matrix elements of `dirGreenKernelUnit m` in the `sin2D` basis. -/
theorem integral_dirGreenKernelUnit_mul_sin2D_sin2D {m : ℝ} (hm : 0 < m) (k l : ℕ × ℕ) :
    ∫ x in unitSquare, ∫ y in unitSquare, dirGreenKernelUnit m x y * sin2D k x * sin2D l y =
      if k = l ∧ k.1 ≠ 0 ∧ k.2 ≠ 0 then (dirEig m k)⁻¹ else 0 := by
  have hinner : ∀ x : ℝ × ℝ, ∫ y in unitSquare, dirGreenKernelUnit m x y * sin2D k x * sin2D l y =
      (dirEig m l)⁻¹ * (sin2D k x * sin2D l x) := fun x => by
    rw [show (fun y => dirGreenKernelUnit m x y * sin2D k x * sin2D l y) =
        fun y => sin2D k x * (dirGreenKernelUnit m x y * sin2D l y) from funext fun _ => by ring,
      integral_const_mul, integral_dirGreenKernelUnit_mul_sin2D hm l x]; ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_sin2D_mul_sin2D]
  split_ifs with h
  · rw [h.1, mul_one]
  · rw [mul_zero]

/-! ### 2. Off-Diagonal Heat-Kernel Integrability on `(0, ∞)` -/

private lemma abs_dirHeatKernel1D_le_inv_sqrt {t : ℝ} (ht : 0 < t)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    |dirHeatKernel1D t u v| ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := by
  rw [dirHeatKernel1D_eq_tsum_sin ht u v]
  have hs_diag : ∀ w : ℝ, Summable (fun n : ℕ => Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n w * sin1D n w) := fun w =>
    ((summable_exp_neg_pi_sq_nat ht).mul_left 2).of_nonneg_of_le
      (fun n => by rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)) fun n => by
        have h1 : sin1D n w * sin1D n w ≤ 2 := by
          rw [← sq, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sin1D_le n w) 2).trans_eq (Real.sq_sqrt (by norm_num))
        nlinarith [Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)]
  have hs_uv : Summable (fun n : ℕ => ‖Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v‖) :=
    (((hs_diag u).add (hs_diag v)).mul_left (1 / 2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [sq_nonneg (|sin1D n u| - |sin1D n v|), sq_abs (sin1D n u), sq_abs (sin1D n v),
        Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)]
  calc |∑' n : ℕ, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v|
      ≤ ∑' n : ℕ, ‖Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v‖ := norm_tsum_le_tsum_norm hs_uv
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n u +
          Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n v * sin1D n v) :=
        hs_uv.tsum_le_tsum (fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          nlinarith [sq_nonneg (|sin1D n u| - |sin1D n v|), sq_abs (sin1D n u), sq_abs (sin1D n v),
            Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t)]) (((hs_diag u).add (hs_diag v)).mul_left (1 / 2))
    _ = (1 / 2 : ℝ) * (dirHeatKernel1D t u u + dirHeatKernel1D t v v) := by
        rw [tsum_mul_left, (hs_diag u).tsum_add (hs_diag v), ← dirHeatKernel1D_eq_tsum_sin ht u u,
          ← dirHeatKernel1D_eq_tsum_sin ht v v]
    _ ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := by linarith [(dirHeatKernel1D_diag_bounds ht hu).1, (dirHeatKernel1D_diag_bounds ht hv).1]

private lemma heatKernel1D_le_of_dist_int {w d : ℝ} (hd : 0 < d) (hw : ∀ n : ℤ, d ≤ |(n : ℝ) - w|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s > 0, (s ≤ 1 → heatKernel1D s w ≤ C * Real.sqrt s) ∧ (1 ≤ s → heatKernel1D s w ≤ C) := by
  have hs1 : Summable (fun n : ℤ => Real.exp (-((n : ℝ) - w) ^ 2 / 8)) := by
    simpa [show (4 : ℝ) * 2 = 8 by norm_num] using summable_exp_neg_sub_sq (show (0 : ℝ) < 2 by norm_num) w
  have hs2 : Summable (fun n : ℤ => Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * 1)) := summable_exp_neg_mode_sq zero_lt_one
  let C₁ : ℝ := (Real.sqrt (4 * Real.pi))⁻¹ * (8 / d ^ 2) * ∑' n : ℤ, Real.exp (-((n : ℝ) - w) ^ 2 / 8)
  let C₂ : ℝ := ∑' n : ℤ, Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * 1)
  refine ⟨max C₁ C₂, le_trans (by positivity) (le_max_left _ _), fun s hs => ⟨fun hs1_le => ?_, fun h1s => ?_⟩⟩
  · unfold heatKernel1D
    have hsum_le : ∑' n : ℤ, Real.exp (-((n : ℝ) - w) ^ 2 / (4 * s)) ≤
        Real.exp (-(d ^ 2) / (8 * s)) * ∑' n : ℤ, Real.exp (-((n : ℝ) - w) ^ 2 / 8) := by
      rw [← tsum_mul_left]
      exact (summable_exp_neg_sub_sq hs w).tsum_le_tsum (fun n => by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hn : d ^ 2 ≤ ((n : ℝ) - w) ^ 2 := by rw [← sq_abs ((n : ℝ) - w)]; exact pow_le_pow_left₀ hd.le (hw n) 2
        have h1 : d ^ 2 / (8 * s) ≤ ((n : ℝ) - w) ^ 2 / (8 * s) := div_le_div_of_nonneg_right hn (by positivity)
        have h2 : ((n : ℝ) - w) ^ 2 / 8 ≤ ((n : ℝ) - w) ^ 2 / (8 * s) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
        have h3 : ((n : ℝ) - w) ^ 2 / (8 * s) + ((n : ℝ) - w) ^ 2 / (8 * s) = ((n : ℝ) - w) ^ 2 / (4 * s) := by ring
        rw [neg_div, neg_div, neg_div]; linarith) (hs1.mul_left _)
    have hexp_le : Real.exp (-(d ^ 2) / (8 * s)) ≤ 8 * s / d ^ 2 := by
      rw [show -(d ^ 2) / (8 * s) = -(d ^ 2 / (8 * s)) by ring, Real.exp_neg]
      exact (inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (d ^ 2 / (8 * s))])).trans_eq (inv_div _ _)
    have hcancel : (Real.sqrt s)⁻¹ * s = Real.sqrt s := by
      have hmul : Real.sqrt s * ((Real.sqrt s)⁻¹ * s) = Real.sqrt s * Real.sqrt s := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne', one_mul, Real.mul_self_sqrt hs.le]
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr hs).ne' hmul
    calc (Real.sqrt (4 * Real.pi * s))⁻¹ * ∑' n : ℤ, Real.exp (-((n : ℝ) - w) ^ 2 / (4 * s))
        ≤ (Real.sqrt (4 * Real.pi * s))⁻¹ * ((8 * s / d ^ 2) * ∑' n : ℤ, Real.exp (-((n : ℝ) - w) ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_right hexp_le
            (tsum_nonneg fun _ => (Real.exp_pos _).le))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = C₁ * Real.sqrt s := by
          rw [Real.sqrt_mul (by positivity) s, mul_inv]; dsimp only [C₁]
          have : (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt s)⁻¹ * (8 * s / d ^ 2 * ∑' n : ℤ, Real.exp (-((n : ℝ) - w) ^ 2 / 8)) =
              (Real.sqrt (4 * Real.pi))⁻¹ * (8 / d ^ 2) * (∑' n : ℤ, Real.exp (-((n : ℝ) - w) ^ 2 / 8)) * ((Real.sqrt s)⁻¹ * s) := by ring
          rw [this, hcancel]
      _ ≤ max C₁ C₂ * Real.sqrt s := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg s)
  · rw [← heatKernel1D_eq_tsum_cos hs w]
    refine (((summable_exp_neg_mode_sq hs).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).tsum_le_tsum (fun n => by
        calc Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * s) * Real.cos (2 * Real.pi * (n : ℝ) * w)
            ≤ Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * s) * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
          _ ≤ Real.exp (-(2 * Real.pi * (n : ℝ)) ^ 2 * 1) := by
              rw [mul_one]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ))]) ) hs2).trans (le_max_right _ _)

private lemma dirHeatKernel1D_bound_ne {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (huv : u ≠ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0, (t ≤ 4 → |dirHeatKernel1D t u v| ≤ C * Real.sqrt t) ∧
      (4 ≤ t → |dirHeatKernel1D t u v| ≤ C) := by
  have hd1 : 0 < min (|u - v| / 2) (1 / 2) := lt_min (by positivity [abs_pos.mpr (sub_ne_zero.mpr huv)]) (by norm_num)
  have hw1 : ∀ n : ℤ, min (|u - v| / 2) (1 / 2) ≤ |(n : ℝ) - (u - v) / 2| := fun n => by
    by_cases hn : n = 0
    · subst hn; simp only [Int.cast_zero, zero_sub, abs_neg, abs_div, Nat.abs_ofNat]; exact min_le_left _ _
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hlt : |(u - v) / 2| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), abs_lt]
        exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      exact (min_le_right _ _).trans (by linarith [abs_sub_abs_le_abs_sub (n : ℝ) ((u - v) / 2)])
  have hd2 : 0 < min ((u + v) / 2) (1 - (u + v) / 2) := lt_min (by linarith [hu.1, hv.1]) (by linarith [hu.2, hv.2])
  have hw2 : ∀ n : ℤ, min ((u + v) / 2) (1 - (u + v) / 2) ≤ |(n : ℝ) - (u + v) / 2| := fun n => by
    rcases le_or_gt n 0 with hn | hn
    · have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith [hu.1, hv.1])]; exact (min_le_left _ _).trans (by linarith)
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith [hu.2, hv.2])]; exact (min_le_right _ _).trans (by linarith)
  obtain ⟨C₁, hC₁, h1⟩ := heatKernel1D_le_of_dist_int hd1 hw1
  obtain ⟨C₂, hC₂, h2⟩ := heatKernel1D_le_of_dist_int hd2 hw2
  have htri : ∀ t > 0, |dirHeatKernel1D t u v| ≤ (1 / 2 : ℝ) * (heatKernel1D (t / 4) ((u - v) / 2) + heatKernel1D (t / 4) ((u + v) / 2)) :=
    fun t _ => by
      unfold dirHeatKernel1D; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) (by norm_num)
      rw [abs_of_nonneg (heatKernel1D_nonneg _ _), abs_of_nonneg (heatKernel1D_nonneg _ _)]
  refine ⟨C₁ + C₂, by linarith, fun t ht => ⟨fun ht4 => ?_, fun h4t => ?_⟩⟩
  · have hsq : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
      rw [Real.sqrt_div ht.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h1' := (h1 (t / 4) (by positivity)).1 (by linarith)
    have h2' := (h2 (t / 4) (by positivity)).1 (by linarith)
    rw [hsq] at h1' h2'
    nlinarith [htri t ht, Real.sqrt_nonneg t, hC₁, hC₂]
  · linarith [htri t ht, (h1 (t / 4) (by positivity)).2 (by linarith), (h2 (t / 4) (by positivity)).2 (by linarith)]

private lemma dirHeatKernel2D_bound_ne {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : u₁ ≠ v₁) :
    ∃ K : ℝ, ∀ t > 0, |dirHeatKernel1D t u₁ v₁| * |dirHeatKernel1D t u₂ v₂| ≤ K := by
  obtain ⟨C, hC, hCbd⟩ := dirHeatKernel1D_bound_ne hu₁ hv₁ hne
  refine ⟨C * (Real.sqrt (4 * Real.pi))⁻¹, fun t ht => ?_⟩
  have hb2 := abs_dirHeatKernel1D_le_inv_sqrt ht hu₂ hv₂
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi) t, mul_inv] at hb2
  rcases le_total t 4 with ht4 | h4t
  · calc |dirHeatKernel1D t u₁ v₁| * |dirHeatKernel1D t u₂ v₂|
        ≤ (C * Real.sqrt t) * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹) :=
          mul_le_mul ((hCbd t ht).1 ht4) hb2 (abs_nonneg _) (by positivity)
      _ = C * (Real.sqrt (4 * Real.pi))⁻¹ := by field_simp [(Real.sqrt_pos.mpr ht).ne']
  · have hinv_le : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith))
    calc |dirHeatKernel1D t u₁ v₁| * |dirHeatKernel1D t u₂ v₂|
        ≤ C * ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹) := mul_le_mul ((hCbd t ht).2 h4t) hb2 (abs_nonneg _) hC
      _ ≤ C * ((Real.sqrt (4 * Real.pi))⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (Real.sqrt_nonneg _))) hC
      _ = C * (Real.sqrt (4 * Real.pi))⁻¹ := by ring

theorem integrableOn_dirGreenKernelUnit_integrand {m : ℝ} (hm : 0 < m)
    {x y : ℝ × ℝ} (hx : x ∈ unitOpenSquare) (hy : y ∈ unitOpenSquare) (hxy : x ≠ y) :
    IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2)
      (Set.Ioi 0) volume := by
  have hbd_prod : ∃ K : ℝ, ∀ t > 0, |dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2| ≤ K := by
    by_cases h1 : x.1 ≠ y.1
    · obtain ⟨K, hK⟩ := dirHeatKernel2D_bound_ne hx.1 hy.1 hx.2 hy.2 h1
      exact ⟨K, fun t ht => by rw [abs_mul]; exact hK t ht⟩
    · have h1eq : x.1 = y.1 := not_ne_iff.mp h1
      have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1eq h2)
      obtain ⟨K, hK⟩ := dirHeatKernel2D_bound_ne hx.2 hy.2 hx.1 hy.1 h2
      exact ⟨K, fun t ht => by rw [abs_mul, mul_comm]; exact hK t ht⟩
  obtain ⟨K, hK⟩ := hbd_prod
  have hm1 : Measurable (fun t : ℝ => dirHeatKernel1D t x.1 y.1) :=
    measurable_dirHeatKernel1D_uncurry.comp (measurable_id.prodMk (measurable_const (a := (x.1, y.1))))
  have hm2 : Measurable (fun t : ℝ => dirHeatKernel1D t x.2 y.2) :=
    measurable_dirHeatKernel1D_uncurry.comp (measurable_id.prodMk (measurable_const (a := (x.2, y.2))))
  have hmeas : Measurable (fun t : ℝ => Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul hm1).mul hm2
  refine ((integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 0).const_mul K).mono'
    hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK t ht) (Real.exp_pos _).le)

end

end SymmetryPhysics.QFT2D.Phi42D
