/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonKernelPD

/-!
# Frullani Heat-Kernel Decomposition of Smoothed 2D Massless Coulomb Potential

Proves the exact heat-kernel decomposition of the Gaussian-smoothed 2D massless Coulomb potential
`smoothMasslessGreen2D δ x y = ∫_{ℝ²} gauss2D δ w · masslessGreen2D (x - w) y dw` for every
`δ ∈ (0, 1]` and `x, y ∈ ℝ²`:

1. **Frullani Identity (`frullani_integral_exp`, `masslessGreen2D_eq_heat_integral`):** proves
   `∫_{u > 0} (e^{-a u} - e^{-b u}) / u du = log(b / a)` via Tonelli and deduces the exact
   heat-integral representation `masslessGreen2D z 0 = ∫_{s > 0} (gauss2D s z - refHeat s) ds`.
2. **Exact Smoothed Decomposition (`smoothMasslessGreen2D_eq_heat_decomp`):** applies Fubini and
   the 2D Gaussian convolution semigroup (`integral_gauss2D_mul_sub`) to prove that for all
   `0 < δ ≤ 1` and all `x, y ∈ ℝ²`,
   `smoothMasslessGreen2D δ x y = ∫_{t ∈ (δ, 1]} gauss2D t (x - y) dt +
     ∫_{t > 1} (gauss2D t (x - y) - refHeat t) dt - sgRefConst0`,
   with exact cancellation of `δ`-dependence in the constant reference term `sgRefConst0`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Reference radial heat-kernel density `refHeat t = (4π t)⁻¹ exp(-1 / (4 t))`. -/
def refHeat (t : ℝ) : ℝ :=
  (4 * Real.pi * t)⁻¹ * Real.exp (-(1 : ℝ) / (4 * t))

/-- Reference constant `sgRefConst0 = ∫_{t ∈ (0, 1]} (4π t)⁻¹ exp(-1 / (4 t)) dt`. -/
def sgRefConst0 : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, refHeat t

/-- Heat-kernel smoothed 2D massless Coulomb potential `(gauss2D δ * masslessGreen2D)(x, y)`. -/
def smoothMasslessGreen2D (δ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∫ w : ℝ × ℝ, gauss2D δ w * masslessGreen2D (x - w) y

theorem refHeat_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ refHeat t := by unfold refHeat; positivity
theorem refHeat_le_inv {t : ℝ} (ht : 0 < t) : refHeat t ≤ (4 * Real.pi * t)⁻¹ := by
  unfold refHeat
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))

theorem sgRefConst0_nonneg : 0 ≤ sgRefConst0 :=
  setIntegral_nonneg measurableSet_Ioc fun _ ht => refHeat_nonneg ht.1

private lemma one_sub_exp_neg_div_le (a b : ℝ) : 1 - Real.exp (-a / b) ≤ a / b := by
  rw [show -a / b = -(a / b) by ring]; linarith [Real.add_one_le_exp (-(a / b))]

private lemma integrableOn_comp_add_left_set {f : ℝ → ℝ} {A B : Set ℝ} {δ : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hpre : (fun s => δ + s) ⁻¹' B = A)
    (hf : IntegrableOn f B volume) :
    IntegrableOn (fun s => f (δ + s)) A volume := by
  rw [← integrable_indicator_iff hA]
  have hind : A.indicator (fun s => f (δ + s)) = fun s => B.indicator f (δ + s) := by
    ext s; by_cases hs : s ∈ A
    · have hB' : δ + s ∈ B := by rwa [← hpre] at hs
      simp [hs, hB']
    · have hB' : δ + s ∉ B := by rwa [← hpre] at hs
      simp [hs, hB']
  rw [hind]
  exact ((integrable_indicator_iff hB).mpr hf).comp_add_left δ

private lemma setIntegral_comp_add_left_set {f : ℝ → ℝ} {A B : Set ℝ} {δ : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hpre : (fun s => δ + s) ⁻¹' B = A) :
    ∫ s in A, f (δ + s) = ∫ t in B, f t := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  have hind : A.indicator (fun s => f (δ + s)) = fun s => B.indicator f (δ + s) := by
    ext s; by_cases hs : s ∈ A
    · have hB' : δ + s ∈ B := by rwa [← hpre] at hs
      simp [hs, hB']
    · have hB' : δ + s ∉ B := by rwa [← hpre] at hs
      simp [hs, hB']
  rw [hind]; exact integral_add_left_eq_self (B.indicator f) δ

private lemma abs_gauss2D_sub_refHeat_le {t : ℝ} (ht : 0 < t) (v : ℝ × ℝ) :
    |gauss2D t v - refHeat t| ≤ (v.1 ^ 2 + v.2 ^ 2 + 1) / (16 * Real.pi) * (t ^ 2)⁻¹ := by
  rw [gauss2D_eq ht, refHeat, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi * t)⁻¹)]
  have h1 : 0 ≤ 1 - Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / (4 * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]) (by positivity)))
  have h2 := one_sub_exp_neg_div_le (v.1 ^ 2 + v.2 ^ 2) (4 * t)
  have h3 : 0 ≤ 1 - Real.exp (-(1 : ℝ) / (4 * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have h4 := one_sub_exp_neg_div_le 1 (4 * t)
  have hdiff : |Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / (4 * t)) - Real.exp (-(1 : ℝ) / (4 * t))| ≤
      (v.1 ^ 2 + v.2 ^ 2 + 1) / (4 * t) := by
    rw [abs_le, add_div]; constructor <;> linarith
  calc (4 * Real.pi * t)⁻¹ * |Real.exp (-(v.1 ^ 2 + v.2 ^ 2) / (4 * t)) - Real.exp (-(1 : ℝ) / (4 * t))|
      ≤ (4 * Real.pi * t)⁻¹ * ((v.1 ^ 2 + v.2 ^ 2 + 1) / (4 * t)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (v.1 ^ 2 + v.2 ^ 2 + 1) / (16 * Real.pi) * (t ^ 2)⁻¹ := by
        field_simp [ht.ne', Real.pi_ne_zero]; ring

private lemma integrableOn_refHeat_Ioc : IntegrableOn refHeat (Set.Ioc (0 : ℝ) 1) volume := by
  refine (integrableOn_const (C := Real.pi⁻¹) (by simp)).mono'
    (by unfold refHeat; fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (refHeat_nonneg ht0), refHeat]
  have hexp : Real.exp (-(1 : ℝ) / (4 * t)) ≤ 4 * t := by
    rw [show -(1 : ℝ) / (4 * t) = -((4 * t)⁻¹) by ring, Real.exp_neg]
    have hle : (4 * t)⁻¹ ≤ Real.exp (4 * t)⁻¹ := by linarith [Real.add_one_le_exp (4 * t)⁻¹]
    simpa using inv_anti₀ (by positivity : (0 : ℝ) < (4 * t)⁻¹) hle
  calc (4 * Real.pi * t)⁻¹ * Real.exp (-(1 : ℝ) / (4 * t))
      ≤ (4 * Real.pi * t)⁻¹ * (4 * t) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.pi⁻¹ := by field_simp [ht0.ne', Real.pi_ne_zero]

private lemma integrableOn_refHeat_Ioc_pos {a b : ℝ} (ha : 0 < a) :
    IntegrableOn refHeat (Set.Ioc a b) volume := by
  refine (integrableOn_const (C := (4 * Real.pi * a)⁻¹) (by simp)).mono'
    (by unfold refHeat; fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have ht0 : 0 < t := lt_trans ha ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (refHeat_nonneg ht0)]
  exact (refHeat_le_inv ht0).trans (inv_anti₀ (by positivity) (by nlinarith [ht.1, Real.pi_pos]))

private lemma integrableOn_gauss2D_Ioc_pos {a b : ℝ} (ha : 0 < a) (z : ℝ × ℝ) :
    IntegrableOn (fun t : ℝ => gauss2D t z) (Set.Ioc a b) volume := by
  refine (integrableOn_const (C := (4 * Real.pi * a)⁻¹) (by simp)).mono'
    (by unfold gauss2D gauss1D; fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  have ht0 : 0 < t := lt_trans ha ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (gauss2D_nonneg _ _)]
  exact (gauss2D_le_inv ht0 z).trans (inv_anti₀ (by positivity) (by nlinarith [ht.1, Real.pi_pos]))

theorem integrableOn_gauss2D_sub_refHeat_Ioi (z : ℝ × ℝ) :
    IntegrableOn (fun t : ℝ => gauss2D t z - refHeat t) (Set.Ioi (1 : ℝ)) volume := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
    ((z.1 ^ 2 + z.2 ^ 2 + 1) / (16 * Real.pi))).mono'
    (by unfold gauss2D gauss1D refHeat; fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [Real.norm_eq_abs, show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
  exact abs_gauss2D_sub_refHeat_le ht0 z

/-! ### 1. Frullani Identity & Heat Representation of `masslessGreen2D` -/

/-- Elementary Frullani identity `∫_{u > 0} (e^{-a u} - e^{-b u}) / u du = log (b / a)`. -/
theorem frullani_integral_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / u = Real.log (b / a) := by
  have hle : ∀ {p q : ℝ}, 0 < p → p ≤ q →
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-p * u) - Real.exp (-q * u)) / u = Real.log (q / p) := by
    intro p q hp hpq
    have hpt : ∀ u > (0 : ℝ), (Real.exp (-p * u) - Real.exp (-q * u)) / u =
        ∫ r in Set.Ioc p q, Real.exp (-r * u) := fun u hu => by
      rw [← intervalIntegral.integral_of_le hpq]
      have hd : ∀ r ∈ Set.uIcc p q,
          HasDerivAt (fun s => -(Real.exp (-s * u) / u)) (Real.exp (-r * u)) r := fun r _ => by
        have h1 : HasDerivAt (fun s => -s * u) (-u) r := by
          simpa using ((hasDerivAt_id r).neg).mul_const u
        exact ((h1.exp.div_const u).neg).congr_deriv (by field_simp [hu.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn.intervalIntegrable]
      ring
    have hnn_int : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioc p q, ENNReal.ofReal (Real.exp (-r * u)) =
        ENNReal.ofReal (Real.log (q / p)) := by
      have hm : Measurable (Function.uncurry fun (u r : ℝ) => ENNReal.ofReal (Real.exp (-r * u))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_snd.neg).mul measurable_fst))
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hinner : ∀ r ∈ Set.Ioc p q,
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r * u)) = ENNReal.ofReal r⁻¹ := fun r hr => by
        have hr0 : 0 < r := lt_of_lt_of_le hp hr.1.le
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr0) 0)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le),
          integral_Ioi_exp_neg_mul hr0 0, mul_zero, Real.exp_zero, one_mul]
      rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
      have hinv_int : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioc p q) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
        exact ContinuousOn.intervalIntegrable fun r hr =>
          (continuousAt_inv₀ (ne_of_gt (lt_of_lt_of_le hp (by rw [Set.uIcc_of_le hpq] at hr; exact hr.1)))).continuousWithinAt
      rw [← ofReal_integral_eq_lintegral_ofReal hinv_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => inv_nonneg.mpr (lt_of_lt_of_le hp hr.1.le).le),
        ← intervalIntegral.integral_of_le hpq, integral_inv_of_pos hp (lt_of_lt_of_le hp hpq)]
    have hf_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ (Real.exp (-p * u) - Real.exp (-q * u)) / u := fun u hu =>
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hu.out]))) hu.out.le
    have hl_eq : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (-p * u) - Real.exp (-q * u)) / u) =
        ENNReal.ofReal (Real.log (q / p)) := by
      rw [← hnn_int]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hint_r : IntegrableOn (fun r : ℝ => Real.exp (-r * u)) (Set.Ioc p q) volume :=
        ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      rw [hpt u hu, ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    have hf_int : IntegrableOn (fun u : ℝ => (Real.exp (-p * u) - Real.exp (-q * u)) / u)
        (Set.Ioi 0) volume := by
      refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
      have hne : ∫⁻ u in Set.Ioi (0 : ℝ), ‖(Real.exp (-p * u) - Real.exp (-q * u)) / u‖ₑ =
          ENNReal.ofReal (Real.log (q / p)) := by
        rw [← hl_eq]; exact setLIntegral_congr_fun measurableSet_Ioi fun u hu => Real.enorm_eq_ofReal (hf_nn u hu)
      rw [HasFiniteIntegral, hne]; exact ENNReal.ofReal_lt_top
    have hof := ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)
    rw [hl_eq] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hf_nn)
      (Real.log_nonneg ((one_le_div hp).mpr hpq))).mp hof
  rcases le_total a b with hab | hba
  · exact hle ha hab
  · have h := hle hb hba
    rw [show (fun u : ℝ => (Real.exp (-a * u) - Real.exp (-b * u)) / u) =
      fun u => -((Real.exp (-b * u) - Real.exp (-a * u)) / u) from funext fun u => by ring,
      integral_neg, h, ← Real.log_inv, inv_div]

/-- Exact heat-integral representation of `masslessGreen2D`: for `z ≠ 0`,
`masslessGreen2D z 0 = ∫_{s > 0} (gauss2D s z - refHeat s) ds`. -/
theorem masslessGreen2D_eq_heat_integral {z : ℝ × ℝ} (hz : z ≠ 0) :
    masslessGreen2D z 0 = ∫ s in Set.Ioi (0 : ℝ), (gauss2D s z - refHeat s) := by
  have hr2 : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_contra h; push Not at h
    have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    exact hz (Prod.ext (by simp [h1]) (by simp [h2]))
  have hnorm_sq : ‖zOfPt z - zOfPt 0‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    simp only [zOfPt, Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, mul_zero, add_zero, sub_zero,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]; ring
  have hfrul := frullani_integral_exp (a := (z.1 ^ 2 + z.2 ^ 2) / 4) (b := 1 / 4) (by positivity) (by positivity)
  have hlog : (4 * Real.pi)⁻¹ * Real.log ((1 / 4) / ((z.1 ^ 2 + z.2 ^ 2) / 4)) = masslessGreen2D z 0 := by
    unfold masslessGreen2D
    rw [show (1 / 4 : ℝ) / ((z.1 ^ 2 + z.2 ^ 2) / 4) = (‖zOfPt z - zOfPt 0‖ ^ 2)⁻¹ by
      rw [hnorm_sq]; field_simp, Real.log_inv, Real.log_pow]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [← hlog, ← hfrul, ← integral_const_mul]
  let φ : ℝ → ℝ := fun s => s⁻¹
  have hbij : Set.BijOn φ (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    ⟨fun s hs => Set.mem_Ioi.mpr (inv_pos.mpr hs), fun _ _ _ _ h => inv_injective h,
      fun u hu => ⟨u⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr hu), inv_inv u⟩⟩
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-(s ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) s := fun s hs =>
    (hasDerivAt_inv (ne_of_gt hs)).hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hbij.injOn
    (fun u => (4 * Real.pi)⁻¹ * ((Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / 4) * u) - Real.exp (-(1 / 4) * u)) / u))
  rw [hbij.image_eq] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), gauss2D_eq hs0, refHeat]
  dsimp [φ]
  rw [show -((z.1 ^ 2 + z.2 ^ 2) / 4) * s⁻¹ = -(z.1 ^ 2 + z.2 ^ 2) / (4 * s) by ring,
    show -(1 / 4 : ℝ) * s⁻¹ = -(1 : ℝ) / (4 * s) by ring]
  field_simp [hs0.ne', Real.pi_ne_zero]

/-! ### 2. Exact Heat Decomposition of `smoothMasslessGreen2D` -/

private lemma integrable_gauss2D_mul_sq_add_one {δ : ℝ} (hδ : 0 < δ) (z : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ => gauss2D δ w * (((z - w).1 ^ 2 + (z - w).2 ^ 2 + 1) / (16 * Real.pi))) volume := by
  have he2 : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-(4 * δ)⁻¹ * u ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (8 * δ)⁻¹)).const_mul (8 * δ)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hle : u ^ 2 * Real.exp (-(8 * δ)⁻¹ * u ^ 2) ≤ 8 * δ := by
      have h1 : (8 * δ)⁻¹ * u ^ 2 ≤ Real.exp ((8 * δ)⁻¹ * u ^ 2) := by linarith [Real.add_one_le_exp ((8 * δ)⁻¹ * u ^ 2)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(8 * δ)⁻¹ * u ^ 2)).le
      rw [← Real.exp_add, show (8 * δ)⁻¹ * u ^ 2 + -(8 * δ)⁻¹ * u ^ 2 = 0 by ring, Real.exp_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * δ)
      field_simp [hδ.ne'] at h3 ⊢; linarith
    calc u ^ 2 * Real.exp (-(4 * δ)⁻¹ * u ^ 2)
        = (u ^ 2 * Real.exp (-(8 * δ)⁻¹ * u ^ 2)) * Real.exp (-(8 * δ)⁻¹ * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (8 * δ) * Real.exp (-(8 * δ)⁻¹ * u ^ 2) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have h1d_sq : ∀ c : ℝ, Integrable (fun u : ℝ => gauss1D δ u * (c - u) ^ 2) volume := fun c => by
    have hdom : Integrable (fun u : ℝ => (Real.sqrt (4 * Real.pi * δ))⁻¹ *
        (2 * c ^ 2 * Real.exp (-(4 * δ)⁻¹ * u ^ 2) + 2 * (u ^ 2 * Real.exp (-(4 * δ)⁻¹ * u ^ 2)))) volume :=
      (((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (4 * δ)⁻¹)).const_mul (2 * c ^ 2)).add
        (he2.const_mul 2)).const_mul (Real.sqrt (4 * Real.pi * δ))⁻¹
    refine hdom.mono' (by unfold gauss1D; fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss1D_nonneg _ _) (sq_nonneg _)), gauss1D,
      show -u ^ 2 / (4 * δ) = -(4 * δ)⁻¹ * u ^ 2 by ring]
    have hsq : (c - u) ^ 2 ≤ 2 * c ^ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (c + u)]
    have hle := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(4 * δ)⁻¹ * u ^ 2)).le
    have hle2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.sqrt_nonneg (4 * Real.pi * δ)))
    linarith
  have hint1 : Integrable (fun w : ℝ × ℝ => gauss2D δ w * (z.1 - w.1) ^ 2) volume := by
    rw [Measure.volume_eq_prod]
    exact ((h1d_sq z.1).mul_prod (integrable_gauss1D hδ)).congr
      (Eventually.of_forall fun w => by unfold gauss2D; ring)
  have hint2 : Integrable (fun w : ℝ × ℝ => gauss2D δ w * (z.2 - w.2) ^ 2) volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_gauss1D hδ).mul_prod (h1d_sq z.2)).congr
      (Eventually.of_forall fun w => by unfold gauss2D; ring)
  exact (((hint1.add hint2).add (integrable_gauss2D hδ)).div_const (16 * Real.pi)).congr
    (Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; simp only [Prod.fst_sub, Prod.snd_sub]; ring)

private lemma integral_Ioi_refHeat_shift_sub {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in Set.Ioi (1 : ℝ), (refHeat (δ + s) - refHeat s) = -∫ t in Set.Ioc 1 (1 + δ), refHeat t := by
  have hf_diff : IntegrableOn (fun s => refHeat (δ + s) - refHeat s) (Set.Ioi (1 : ℝ)) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      ((δ + 1) / (4 * Real.pi))).mono' (by unfold refHeat; fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hsd : 0 < δ + s := by linarith
    rw [Real.norm_eq_abs, show s ^ (-2 : ℝ) = (s ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]]
    have ha : |(4 * Real.pi * (δ + s))⁻¹ - (4 * Real.pi * s)⁻¹| ≤ δ / (4 * Real.pi * s ^ 2) := by
      have heq : (4 * Real.pi * s)⁻¹ - (4 * Real.pi * (δ + s))⁻¹ = δ / (4 * Real.pi * s * (δ + s)) := by
        field_simp [hs0.ne', hsd.ne', Real.pi_ne_zero]; ring
      rw [abs_sub_comm, abs_of_nonneg (by rw [heq]; positivity), heq]
      exact div_le_div_of_nonneg_left hδ.le (by positivity)
        (by have hle : 4 * Real.pi * s * s ≤ 4 * Real.pi * s * (δ + s) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith [show 4 * Real.pi * s ^ 2 = 4 * Real.pi * s * s by ring])
    have he1 : 0 ≤ 1 - Real.exp (-(1 : ℝ) / (4 * s)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
    have he2 := one_sub_exp_neg_div_le 1 (4 * s)
    have he3 : 0 ≤ 1 - Real.exp (-(1 : ℝ) / (4 * (δ + s))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
    have he4 : 1 - Real.exp (-(1 : ℝ) / (4 * (δ + s))) ≤ 1 / (4 * s) :=
      (one_sub_exp_neg_div_le 1 (4 * (δ + s))).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
    have hc : (4 * Real.pi * (δ + s))⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * (δ + s)))) ≤ (16 * Real.pi * s ^ 2)⁻¹ := by
      calc (4 * Real.pi * (δ + s))⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * (δ + s))))
          ≤ (4 * Real.pi * s)⁻¹ * (1 / (4 * s)) :=
            mul_le_mul (inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])) he4 he3 (by positivity)
        _ = (16 * Real.pi * s ^ 2)⁻¹ := by field_simp [hs0.ne', Real.pi_ne_zero]; ring
    have hd : (4 * Real.pi * s)⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * s))) ≤ (16 * Real.pi * s ^ 2)⁻¹ := by
      calc (4 * Real.pi * s)⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * s)))
          ≤ (4 * Real.pi * s)⁻¹ * (1 / (4 * s)) := mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = (16 * Real.pi * s ^ 2)⁻¹ := by field_simp [hs0.ne', Real.pi_ne_zero]; ring
    have htri : |refHeat (δ + s) - refHeat s| ≤ δ / (4 * Real.pi * s ^ 2) + 2 * (16 * Real.pi * s ^ 2)⁻¹ := by
      have hdecomp : refHeat (δ + s) - refHeat s =
          ((4 * Real.pi * (δ + s))⁻¹ - (4 * Real.pi * s)⁻¹) -
          (4 * Real.pi * (δ + s))⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * (δ + s)))) +
          (4 * Real.pi * s)⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * s))) := by unfold refHeat; ring
      rw [hdecomp, abs_le]
      have hnn1 : 0 ≤ (4 * Real.pi * (δ + s))⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * (δ + s)))) := mul_nonneg (by positivity) he3
      have hnn2 : 0 ≤ (4 * Real.pi * s)⁻¹ * (1 - Real.exp (-(1 : ℝ) / (4 * s))) := mul_nonneg (by positivity) he1
      constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
    refine htri.trans ?_
    have hrew1 : δ / (4 * Real.pi * s ^ 2) + 2 * (16 * Real.pi * s ^ 2)⁻¹ = (δ + 1 / 2) / (4 * Real.pi) * (s ^ 2)⁻¹ := by
      field_simp [hs0.ne', Real.pi_ne_zero]; ring
    rw [hrew1]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  have hlim1 : Tendsto (fun R : ℝ => ∫ s in Set.Ioc 1 R, (refHeat (δ + s) - refHeat s)) atTop
      (nhds (∫ s in Set.Ioi (1 : ℝ), (refHeat (δ + s) - refHeat s))) :=
    (intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hf_diff tendsto_id).congr'
      (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => intervalIntegral.integral_of_le hR)
  have htail : Tendsto (fun R : ℝ => ∫ t in Set.Ioc R (R + δ), refHeat t) atTop (nhds 0) := by
    refine squeeze_zero_norm' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR => ?_)
      (by simpa using (tendsto_inv_atTop_zero.const_mul (δ / (4 * Real.pi))))
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht => refHeat_nonneg (lt_trans hR ht.1))]
    calc ∫ t in Set.Ioc R (R + δ), refHeat t
        ≤ ∫ _t in Set.Ioc R (R + δ), (4 * Real.pi * R)⁻¹ :=
          setIntegral_mono_on (integrableOn_refHeat_Ioc_pos hR) (integrableOn_const (by simp)) measurableSet_Ioc
            fun t ht => (refHeat_le_inv (lt_trans hR ht.1)).trans (inv_anti₀ (by positivity) (by nlinarith [ht.1, Real.pi_pos]))
      _ = δ / (4 * Real.pi) * R⁻¹ := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          field_simp [hR.ne', Real.pi_ne_zero]; ring
  have hlim2 : Tendsto (fun R : ℝ => ∫ s in Set.Ioc 1 R, (refHeat (δ + s) - refHeat s)) atTop
      (nhds (-∫ t in Set.Ioc 1 (1 + δ), refHeat t)) := by
    have hsub : Tendsto (fun R : ℝ => (∫ t in Set.Ioc R (R + δ), refHeat t) - ∫ t in Set.Ioc 1 (1 + δ), refHeat t)
        atTop (nhds (-∫ t in Set.Ioc 1 (1 + δ), refHeat t)) := by
      simpa using htail.sub_const (∫ t in Set.Ioc 1 (1 + δ), refHeat t)
    refine hsub.congr' (eventually_ge_atTop (1 + δ) |>.mono fun R hR => ?_)
    have hpre : (fun s => δ + s) ⁻¹' Set.Ioc (1 + δ) (R + δ) = Set.Ioc 1 R := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    dsimp only
    rw [integral_sub (integrableOn_comp_add_left_set measurableSet_Ioc measurableSet_Ioc hpre
        (integrableOn_refHeat_Ioc_pos (by linarith))) (integrableOn_refHeat_Ioc_pos zero_lt_one),
      setIntegral_comp_add_left_set (f := refHeat) measurableSet_Ioc measurableSet_Ioc hpre,
      ← Set.Ioc_union_Ioc_eq_Ioc hR (by linarith : R ≤ R + δ),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_refHeat_Ioc_pos (by linarith)) (integrableOn_refHeat_Ioc_pos (by linarith)),
      ← Set.Ioc_union_Ioc_eq_Ioc (by linarith : (1 : ℝ) ≤ 1 + δ) hR,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_refHeat_Ioc_pos zero_lt_one) (integrableOn_refHeat_Ioc_pos (by linarith))]
    ring
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Exact Heat-Kernel Decomposition of `(gauss2D δ * masslessGreen2D)(x, y)` for `δ ∈ (0, 1]`:**
`smoothMasslessGreen2D δ x y = ∫_{t ∈ (δ, 1]} gauss2D t (x - y) dt +
  ∫_{t > 1} (gauss2D t (x - y) - refHeat t) dt - sgRefConst0`. -/
theorem smoothMasslessGreen2D_eq_heat_decomp {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : ℝ × ℝ) :
    smoothMasslessGreen2D δ x y =
      (∫ t in Set.Ioc δ 1, gauss2D t (x - y)) +
      (∫ t in Set.Ioi (1 : ℝ), (gauss2D t (x - y) - refHeat t)) -
      sgRefConst0 := by
  let z := x - y
  have hae_ne : ∀ᵐ w : ℝ × ℝ ∂volume, z - w ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun w hw => by simp only [Set.mem_ofPred_eq, not_not, sub_eq_zero] at hw; exact hw.symm)
      (measure_singleton z)
  have hpt : ∀ᵐ w : ℝ × ℝ ∂volume,
      gauss2D δ w * masslessGreen2D (x - w) y =
        gauss2D δ w * (∫ s in Set.Ioc (0 : ℝ) 1, (gauss2D s (z - w) - refHeat s)) +
        gauss2D δ w * (∫ s in Set.Ioi (1 : ℝ), (gauss2D s (z - w) - refHeat s)) := by
    filter_upwards [hae_ne] with w hw
    have hshift : masslessGreen2D (x - w) y = masslessGreen2D (z - w) 0 := by
      unfold masslessGreen2D zOfPt; congr 3; simp [z]; ring
    rw [hshift, masslessGreen2D_eq_heat_integral hw, ← mul_add]
    congr 1
    have hr2 : 0 < (z - w).1 ^ 2 + (z - w).2 ^ 2 := by
      by_contra h; push Not at h
      have h1 : (z - w).1 = 0 := by nlinarith [sq_nonneg (z - w).1, sq_nonneg (z - w).2]
      have h2 : (z - w).2 = 0 := by nlinarith [sq_nonneg (z - w).1, sq_nonneg (z - w).2]
      exact hw (Prod.ext h1 h2)
    have hg1 : IntegrableOn (fun s => gauss2D s (z - w)) (Set.Ioc (0 : ℝ) 1) volume := by
      refine (integrableOn_const (C := (Real.pi * ((z - w).1 ^ 2 + (z - w).2 ^ 2))⁻¹) (by simp)).mono'
        (by unfold gauss2D gauss1D; fun_prop : Measurable _).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
      have hs0 : 0 < s := hs.1
      rw [gauss2D_eq hs0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp : Real.exp (-((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s)) ≤
          (4 * s) / ((z - w).1 ^ 2 + (z - w).2 ^ 2) := by
        rw [show -((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s) = -(((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s)) by ring,
          Real.exp_neg]
        have hle : ((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s) ≤ Real.exp (((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s)) := by
          linarith [Real.add_one_le_exp (((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s))]
        simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < ((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s)) hle
      calc (4 * Real.pi * s)⁻¹ * Real.exp (-((z - w).1 ^ 2 + (z - w).2 ^ 2) / (4 * s))
          ≤ (4 * Real.pi * s)⁻¹ * ((4 * s) / ((z - w).1 ^ 2 + (z - w).2 ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.pi * ((z - w).1 ^ 2 + (z - w).2 ^ 2))⁻¹ := by field_simp [hs0.ne', hr2.ne', Real.pi_ne_zero]
    have hsub1 : IntegrableOn (fun s => gauss2D s (z - w) - refHeat s) (Set.Ioc (0 : ℝ) 1) volume :=
      hg1.sub integrableOn_refHeat_Ioc
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hsub1 (integrableOn_gauss2D_sub_refHeat_Ioi (z - w))]
  have hFub1_g : Integrable (Function.uncurry fun (w : ℝ × ℝ) (s : ℝ) => gauss2D δ w * gauss2D s (z - w))
      (volume.prod (volume.restrict (Set.Ioc 0 1))) := by
    have hm : Measurable (Function.uncurry fun (w : ℝ × ℝ) (s : ℝ) => gauss2D δ w * gauss2D s (z - w)) := by
      unfold Function.uncurry gauss2D gauss1D; fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable, lintegral_lintegral_swap hm.enorm.aemeasurable]
    have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ∫⁻ w : ℝ × ℝ, ‖Function.uncurry (fun w s => gauss2D δ w * gauss2D s (z - w)) (w, s)‖ₑ =
          ENNReal.ofReal (gauss2D (δ + s) z) := fun s hs => by
      have hpos : ∀ w, 0 ≤ gauss2D δ w * gauss2D s (z - w) := fun w => mul_nonneg (gauss2D_nonneg _ _) (gauss2D_nonneg _ _)
      rw [← integral_gauss2D_mul_sub hδ hs.1 z,
        ofReal_integral_eq_lintegral_ofReal (integrable_gauss2D_mul_sub hδ hs.1 z) (Eventually.of_forall hpos)]
      exact lintegral_congr fun w => Real.enorm_eq_ofReal (hpos w)
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
    calc ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (gauss2D (δ + s) z)
        ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (4 * Real.pi * δ)⁻¹ :=
          setLIntegral_mono' measurableSet_Ioc fun s hs => ENNReal.ofReal_le_ofReal
            ((gauss2D_le_inv (by linarith [hs.1]) z).trans (inv_anti₀ (by positivity) (by nlinarith [hs.1, Real.pi_pos])))
      _ < ⊤ := by simp
  have hFub1_r : Integrable (Function.uncurry fun (w : ℝ × ℝ) (s : ℝ) => gauss2D δ w * refHeat s)
      (volume.prod (volume.restrict (Set.Ioc 0 1))) :=
    (integrable_gauss2D hδ).mul_prod integrableOn_refHeat_Ioc
  have hFub2 : Integrable (Function.uncurry fun (w : ℝ × ℝ) (s : ℝ) => gauss2D δ w * (gauss2D s (z - w) - refHeat s))
      (volume.prod (volume.restrict (Set.Ioi 1))) := by
    have hm : Measurable (Function.uncurry fun (w : ℝ × ℝ) (s : ℝ) => gauss2D δ w * (gauss2D s (z - w) - refHeat s)) := by
      unfold Function.uncurry gauss2D gauss1D refHeat; fun_prop
    refine ((integrable_gauss2D_mul_sq_add_one hδ z).mul_prod
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)).mono' hm.aestronglyMeasurable ?_
    have hmp : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂(volume.prod (volume.restrict (Set.Ioi 1))), p.2 ∈ Set.Ioi (1 : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)]
      exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
    filter_upwards [hmp] with ⟨w, s⟩ hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    change |gauss2D δ w * (gauss2D s (z - w) - refHeat s)| ≤
      gauss2D δ w * (((z - w).1 ^ 2 + (z - w).2 ^ 2 + 1) / (16 * Real.pi)) * s ^ (-2 : ℝ)
    rw [abs_mul, abs_of_nonneg (gauss2D_nonneg _ _), show s ^ (-2 : ℝ) = (s ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast], mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_gauss2D_sub_refHeat_le hs0 (z - w)) (gauss2D_nonneg _ _)
  have heval_w : ∀ {s : ℝ}, 0 < s →
      ∫ w : ℝ × ℝ, gauss2D δ w * (gauss2D s (z - w) - refHeat s) = gauss2D (δ + s) z - refHeat s := fun {s} hs => by
    rw [show (fun w => gauss2D δ w * (gauss2D s (z - w) - refHeat s)) =
        fun w => gauss2D δ w * gauss2D s (z - w) - gauss2D δ w * refHeat s from funext fun _ => mul_sub _ _ _,
      integral_sub (integrable_gauss2D_mul_sub hδ hs z) ((integrable_gauss2D hδ).mul_const _),
      integral_gauss2D_mul_sub hδ hs z, integral_mul_const, integral_gauss2D hδ, one_mul]
  have heq_fub : smoothMasslessGreen2D δ x y =
      (∫ s in Set.Ioc (0 : ℝ) 1, (gauss2D (δ + s) z - refHeat s)) +
      (∫ s in Set.Ioi (1 : ℝ), (gauss2D (δ + s) z - refHeat s)) := by
    unfold smoothMasslessGreen2D
    rw [integral_congr_ae hpt]
    have hF1 : Integrable (Function.uncurry fun (w : ℝ × ℝ) (s : ℝ) => gauss2D δ w * (gauss2D s (z - w) - refHeat s))
        (volume.prod (volume.restrict (Set.Ioc 0 1))) :=
      (hFub1_g.sub hFub1_r).congr (Eventually.of_forall fun p => by simp [Function.uncurry, mul_sub])
    rw [integral_add
        (hF1.integral_prod_left.congr (Eventually.of_forall fun w => by simp [Function.uncurry, ← integral_const_mul]))
        (hFub2.integral_prod_left.congr (Eventually.of_forall fun w => by simp [Function.uncurry, ← integral_const_mul]))]
    congr 1
    · rw [integral_congr_ae (Eventually.of_forall fun w => (integral_const_mul _ _).symm),
        integral_integral_swap hF1]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => heval_w hs.1
    · rw [integral_congr_ae (Eventually.of_forall fun w => (integral_const_mul _ _).symm),
        integral_integral_swap hFub2]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs => heval_w (lt_trans zero_lt_one hs)
  rw [heq_fub]
  have hpre01 : (fun s => δ + s) ⁻¹' Set.Ioc δ (1 + δ) = Set.Ioc 0 1 := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hpre1 : (fun s => δ + s) ⁻¹' Set.Ioi (1 + δ) = Set.Ioi (1 : ℝ) := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  have hpart1 : ∫ s in Set.Ioc (0 : ℝ) 1, (gauss2D (δ + s) z - refHeat s) =
      (∫ t in Set.Ioc δ 1, gauss2D t z) + (∫ t in Set.Ioc 1 (1 + δ), gauss2D t z) - sgRefConst0 := by
    rw [integral_sub (integrableOn_comp_add_left_set measurableSet_Ioc measurableSet_Ioc hpre01
        (integrableOn_gauss2D_Ioc_pos hδ z)) integrableOn_refHeat_Ioc,
      setIntegral_comp_add_left_set (f := fun t => gauss2D t z) measurableSet_Ioc measurableSet_Ioc hpre01,
      ← Set.Ioc_union_Ioc_eq_Ioc hδ1 (by linarith : (1 : ℝ) ≤ 1 + δ),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_gauss2D_Ioc_pos hδ z) (integrableOn_gauss2D_Ioc_pos zero_lt_one z)]; rfl
  have hint_sh : IntegrableOn (fun s => gauss2D (δ + s) z - refHeat (δ + s)) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_comp_add_left_set measurableSet_Ioi measurableSet_Ioi hpre1
      ((integrableOn_gauss2D_sub_refHeat_Ioi z).mono_set (fun t ht => lt_trans (by linarith : (1 : ℝ) < 1 + δ) ht))
  have hint_fd : IntegrableOn (fun s => refHeat (δ + s) - refHeat s) (Set.Ioi (1 : ℝ)) volume := by
    have h1 := (hFub2.integral_prod_right).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      heval_w (lt_trans zero_lt_one hs))
    exact (h1.sub hint_sh).congr (Eventually.of_forall fun s => by dsimp only [Pi.sub_apply]; ring)
  have hpart2 : ∫ s in Set.Ioi (1 : ℝ), (gauss2D (δ + s) z - refHeat s) =
      (∫ t in Set.Ioi (1 : ℝ), (gauss2D t z - refHeat t)) - ∫ t in Set.Ioc 1 (1 + δ), gauss2D t z := by
    rw [show (fun s => gauss2D (δ + s) z - refHeat s) =
        fun s => (gauss2D (δ + s) z - refHeat (δ + s)) + (refHeat (δ + s) - refHeat s) from funext fun _ => by ring,
      integral_add hint_sh hint_fd,
      setIntegral_comp_add_left_set (f := fun t => gauss2D t z - refHeat t) measurableSet_Ioi measurableSet_Ioi hpre1,
      integral_Ioi_refHeat_shift_sub hδ]
    have hsplit_t : ∫ t in Set.Ioi (1 : ℝ), (gauss2D t z - refHeat t) =
        (∫ t in Set.Ioc 1 (1 + δ), (gauss2D t z - refHeat t)) + ∫ t in Set.Ioi (1 + δ), (gauss2D t z - refHeat t) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (1 : ℝ) ≤ 1 + δ),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_gauss2D_sub_refHeat_Ioi z).mono_set (fun t ht => ht.1))
          ((integrableOn_gauss2D_sub_refHeat_Ioi z).mono_set (fun t ht => lt_trans (by linarith : (1 : ℝ) < 1 + δ) ht))]
    rw [hsplit_t, integral_sub (integrableOn_gauss2D_Ioc_pos zero_lt_one z)
      (integrableOn_refHeat_Ioc_pos zero_lt_one)]; ring
  rw [hpart1, hpart2]; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
