/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanFourier

/-!
# Normalized Scaled Radial Disk Bumps and Forward-Cone Positivity of `euclidLF`

Normalizes `radialDiskTestFnR2` to unit integral, defines rescaled radial disk mollifiers
`scaledRadialDisk ε hε : DiskTestFnR2 ε`, and proves via complex `SO(2, ℂ)` continuation that the
Euclidean Laplace–Fourier transform `euclidLF f.fn z` of any normalized nonnegative radial disk
bump is real, `SO⁺(1, 1)`-boost invariant, and `≥ 1` everywhere on the closed forward light cone
`{z : ℂ | |z.im| ≤ z.re}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. Normalized Scaled Radial Disk Bumps -/

theorem radialDiskTestFnR2_integral_pos : 0 < ∫ x : ℝ × ℝ, radialDiskTestFnR2.fn.toFun x := by
  rw [integral_pos_iff_support_of_nonneg radialDiskTestFnR2_nonneg radialDiskTestFnR2.fn.integrable]
  exact (radialDiskTestFnR2.fn.continuous.isOpen_support).measure_pos volume
    ⟨(0, 0), by simp [radialDiskTestFnR2_at_zero]⟩

/-- Unit-integral smooth radial nonnegative disk bump supported in `euclidOpenDisk 1`. -/
def normRadialDisk : DiskTestFnR2 1 where
  fn := (∫ x : ℝ × ℝ, radialDiskTestFnR2.fn.toFun x)⁻¹ • radialDiskTestFnR2.fn
  diskSupp := fun x hx => by simp [radialDiskTestFnR2.diskSupp x hx]

theorem normRadialDisk_nonneg (x : ℝ × ℝ) : 0 ≤ normRadialDisk.fn.toFun x :=
  mul_nonneg (inv_nonneg.mpr radialDiskTestFnR2_integral_pos.le) (radialDiskTestFnR2_nonneg x)

theorem normRadialDisk_integral : ∫ x : ℝ × ℝ, normRadialDisk.fn.toFun x = 1 := by
  change ∫ x : ℝ × ℝ, (∫ y : ℝ × ℝ, radialDiskTestFnR2.fn.toFun y)⁻¹ * radialDiskTestFnR2.fn.toFun x = 1
  rw [integral_const_mul, inv_mul_cancel₀ radialDiskTestFnR2_integral_pos.ne']

theorem normRadialDisk_rotate (θ : ℝ) : normRadialDisk.rotate θ = normRadialDisk := by
  ext x
  have h := congr_arg (fun d : DiskTestFnR2 1 => d.fn.toFun x) (radialDiskTestFnR2_rotate θ)
  simp only [DiskTestFnR2.rotate, normRadialDisk, TestFnR2.rotate_toFun, TestFnR2.smul_toFun] at h ⊢
  rw [h]

/-- Scaled unit-integral smooth radial disk bump supported in `euclidOpenDisk ε` (`ε > 0`). -/
def scaledRadialDisk (ε : ℝ) (hε : 0 < ε) : DiskTestFnR2 ε where
  fn :=
    { toFun := fun x => (ε ^ 2)⁻¹ * normRadialDisk.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2)
      contDiff := contDiff_const.mul (normRadialDisk.fn.contDiff.comp
        ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
      hasCompactSupport := by
        let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
          { toFun := fun x => (ε⁻¹ * x.1, ε⁻¹ * x.2)
            invFun := fun x => (ε * x.1, ε * x.2)
            left_inv := fun x => by ext <;> simp [mul_inv_cancel_left₀ hε.ne']
            right_inv := fun x => by ext <;> simp [inv_mul_cancel_left₀ hε.ne']
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        exact (normRadialDisk.fn.hasCompactSupport.comp_homeomorph e).mul_left }
  diskSupp := fun x hx => by
    have h0 : normRadialDisk.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2) = 0 := by
      refine normRadialDisk.diskSupp _ fun hmem => hx ?_
      change (ε⁻¹ * x.1) ^ 2 + (ε⁻¹ * x.2) ^ 2 < 1 ^ 2 at hmem
      change x.1 ^ 2 + x.2 ^ 2 < ε ^ 2
      have hmul : ε ^ 2 * ((ε⁻¹ * x.1) ^ 2 + (ε⁻¹ * x.2) ^ 2) < ε ^ 2 * 1 ^ 2 :=
        mul_lt_mul_of_pos_left hmem (sq_pos_of_pos hε)
      have hrew : ε ^ 2 * ((ε⁻¹ * x.1) ^ 2 + (ε⁻¹ * x.2) ^ 2) = x.1 ^ 2 + x.2 ^ 2 := by
        field_simp [hε.ne']
      linarith
    simp [h0]

theorem scaledRadialDisk_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    0 ≤ (scaledRadialDisk ε hε).fn.toFun x :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (normRadialDisk_nonneg _)

theorem scaledRadialDisk_rotate {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    (scaledRadialDisk ε hε).rotate θ = scaledRadialDisk ε hε := by
  ext x
  have h := congr_arg (fun d : DiskTestFnR2 1 => d.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2)) (normRadialDisk_rotate θ)
  simp only [DiskTestFnR2.rotate, scaledRadialDisk, TestFnR2.rotate_toFun] at h ⊢
  congr 1; rw [← h]; congr 1; ext <;> simp [rot2D] <;> ring

theorem scaledRadialDisk_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ × ℝ, (scaledRadialDisk ε hε).fn.toFun x = 1 := by
  change ∫ x : ℝ × ℝ, (ε ^ 2)⁻¹ * normRadialDisk.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2) = 1
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod (fun x : ℝ × ℝ => normRadialDisk.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2))
      (by
        have hi := (scaledRadialDisk ε hε).fn.integrable.const_mul (ε ^ 2)
        refine hi.congr (ae_of_all _ fun x => ?_)
        change ε ^ 2 * ((ε ^ 2)⁻¹ * normRadialDisk.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2)) = _
        rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hε.ne')])]
  have habs : |ε⁻¹⁻¹| = ε := by rw [inv_inv, abs_of_pos hε]
  have h1 (x₁ : ℝ) : (∫ x₂ : ℝ, normRadialDisk.fn.toFun (ε⁻¹ * x₁, ε⁻¹ * x₂)) =
      ε * ∫ y₂ : ℝ, normRadialDisk.fn.toFun (ε⁻¹ * x₁, y₂) := by
    rw [Measure.integral_comp_mul_left (fun y₂ => normRadialDisk.fn.toFun (ε⁻¹ * x₁, y₂)) ε⁻¹,
      habs, smul_eq_mul]
  simp_rw [h1, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y₁ => ∫ y₂ : ℝ, normRadialDisk.fn.toFun (y₁, y₂)) ε⁻¹,
    habs, smul_eq_mul]
  have hprod : (∫ y₁ : ℝ, ∫ y₂ : ℝ, normRadialDisk.fn.toFun (y₁, y₂)) = 1 := by
    rw [← integral_prod _ (by simpa [Measure.volume_eq_prod] using normRadialDisk.fn.integrable),
      ← Measure.volume_eq_prod, normRadialDisk_integral]
  rw [hprod]; field_simp [hε.ne']

theorem scaledRadialDisk_supNorm {ε : ℝ} (hε : 0 < ε) :
    (scaledRadialDisk ε hε).fn.supNorm = (ε ^ 2)⁻¹ * normRadialDisk.fn.supNorm := by
  refine le_antisymm (TestFnR2.supNorm_le _ fun x => by
    change |(ε ^ 2)⁻¹ * normRadialDisk.fn.toFun (ε⁻¹ * x.1, ε⁻¹ * x.2)| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
    exact mul_le_mul_of_nonneg_left (normRadialDisk.fn.abs_le_supNorm _) (inv_nonneg.mpr (sq_nonneg ε))) ?_
  have hpos : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hε)
  rw [← le_div_iff₀' hpos]
  refine TestFnR2.supNorm_le _ fun y => ?_
  rw [le_div_iff₀' hpos]
  have hle := (scaledRadialDisk ε hε).fn.abs_le_supNorm (ε * y.1, ε * y.2)
  change |(ε ^ 2)⁻¹ * normRadialDisk.fn.toFun (ε⁻¹ * (ε * y.1), ε⁻¹ * (ε * y.2))| ≤ _ at hle
  rw [inv_mul_cancel_left₀ hε.ne', inv_mul_cancel_left₀ hε.ne', abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))] at hle
  exact hle

theorem scaledRadialDisk_toPos_supportedIn {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((scaledRadialDisk ε hε).toPosTestFnR2 hε (by linarith : ε < 2 * ε)).fn.SupportedIn 2 ∧
    ((scaledRadialDisk ε hε).toPosTestFnR2 hε (by linarith : ε < 2 * ε)).fn.reflect1.SupportedIn 2 := by
  have hdisk (y : ℝ × ℝ) (hy : ε ^ 2 ≤ (y.1 - 2 * ε) ^ 2 + y.2 ^ 2) :
      ((scaledRadialDisk ε hε).toPosTestFnR2 hε (by linarith : ε < 2 * ε)).fn.toFun y = 0 := by
    simp only [DiskTestFnR2.toPosTestFnR2, TestFnR2.translate_toFun, sub_zero]
    exact (scaledRadialDisk ε hε).diskSupp (y.1 - 2 * ε, y.2) fun hmem => by
      change (y.1 - 2 * ε) ^ 2 + y.2 ^ 2 < ε ^ 2 at hmem; linarith
  refine ⟨fun x hx => hdisk x ?_, fun x hx => ?_⟩
  · rcases hx with h | h | h | h <;> norm_num at h <;> nlinarith [sq_nonneg x.2, sq_nonneg (x.1 - 2 * ε)]
  · simp only [TestFnR2.reflect1_toFun]
    refine hdisk (-x.1, x.2) ?_
    rcases hx with h | h | h | h <;> norm_num at h <;> nlinarith [sq_nonneg x.2, sq_nonneg (-x.1 - 2 * ε)]

/-! ### 2. Forward-Cone Positivity & Boost Invariance of `euclidLF` for Radial Unit Bumps -/

theorem continuous_euclidLF (f : TestFnR2) : Continuous (euclidLF f) := by
  let R : ℝ := (f.suppRadius : ℝ) + 1
  rw [continuous_iff_continuousAt]; intro z₀
  refine continuousAt_of_dominated (bound := fun x => Real.exp ((|z₀.re| + 1) * R) * |f.toFun x|)
    (Eventually.of_forall fun w => (integrable_euclidLF_integrand f w).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun w hw => ae_of_all _ fun x => by
      by_cases hx : f.toFun x = 0
      · simp [hx]
      · have hxr : |x.1| ≤ R := by
          have hlt : max |x.1| |x.2| < (f.suppRadius : ℝ) := by
            by_contra hge; push Not at hge; exact hx (f.eq_zero_of_suppRadius_le hge)
          exact (le_max_left _ _).trans (by dsimp only [R]; linarith)
        have hwr : |w.re| ≤ |z₀.re| + 1 := by
          have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ := Complex.abs_re_le_norm (w - z₀)
          have h2 : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          linarith [abs_sub_abs_le_abs_sub w.re z₀.re]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coneExpKernel, Complex.norm_exp, coneExpKernel_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hle : -x.1 * w.re ≤ (|z₀.re| + 1) * R := by
          calc -x.1 * w.re = -(x.1 * w.re) := by ring
            _ ≤ |x.1 * w.re| := neg_le_abs _
            _ = |x.1| * |w.re| := abs_mul _ _
            _ ≤ R * (|z₀.re| + 1) := mul_le_mul hxr hwr (abs_nonneg _) (by dsimp only [R]; positivity)
            _ = (|z₀.re| + 1) * R := mul_comm _ _
        calc |f.toFun x| * Real.exp (-x.1 * w.re)
            ≤ |f.toFun x| * Real.exp ((|z₀.re| + 1) * R) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (abs_nonneg _)
          _ = Real.exp ((|z₀.re| + 1) * R) * |f.toFun x| := mul_comm _ _)
    (f.integrable.abs.const_mul _) (ae_of_all _ fun x => by unfold coneExpKernel; fun_prop)

/-- **Forward-Cone Positivity & Boost Invariance of `euclidLF` for Radial Unit Bumps:**
for every smooth nonnegative radial disk bump `f : DiskTestFnR2 r` with `∫ f = 1` and every
`z` in the closed forward light cone `|z.im| ≤ z.re`:
1. `euclidLF f.fn (minkMomBoost β z) = euclidLF f.fn z` for all `β : ℝ`,
2. `(euclidLF f.fn z).im = 0`, and
3. `1 ≤ (euclidLF f.fn z).re`. -/
theorem euclidLF_radial_cone_props {r : ℝ} (f : DiskTestFnR2 r)
    (hf_nn : ∀ x, 0 ≤ f.fn.toFun x) (hf_int : ∫ x : ℝ × ℝ, f.fn.toFun x = 1)
    (hf_rad : ∀ θ : ℝ, f.rotate θ = f) :
    (∀ (β : ℝ) (z : ℂ), euclidLF f.fn (minkMomBoost β z) = euclidLF f.fn z) ∧
    (∀ {z : ℂ}, |z.im| ≤ z.re → (euclidLF f.fn z).im = 0 ∧ 1 ≤ (euclidLF f.fn z).re) := by
  let F : ℂ × ℂ → ℂ := fun w =>
    ∫ x : ℝ × ℝ, ((f.fn.toFun x : ℝ) : ℂ) * Complex.exp (-w.1 * (x.1 : ℂ) - w.2 * (x.2 : ℂ))
  have hF_euclid (z : ℂ) : euclidLF f.fn z = F ((z.re : ℂ), -I * (z.im : ℂ)) := by
    unfold euclidLF coneExpKernel; dsimp only [F]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; congr 2; ring
  have hF_rot_real (θ : ℝ) (w : ℂ × ℂ) : F (rot2DC (θ : ℂ) w) = F w := by
    dsimp only [F]
    rw [← (measurePreserving_rot2D θ).integral_comp' (f := (rot2DHomeomorph θ).toMeasurableEquiv)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hfr : f.fn.toFun (rot2D θ x) = f.fn.toFun x := by
      have h := congr_arg (fun d : DiskTestFnR2 r => d.fn.toFun (rot2D θ x)) (hf_rad θ)
      simpa [DiskTestFnR2.rotate, TestFnR2.rotate_toFun, rot2D_neg_rot2D] using h.symm
    change ((f.fn.toFun (rot2D θ x) : ℝ) : ℂ) *
      Complex.exp (-(rot2DC (θ : ℂ) w).1 * ((rot2D θ x).1 : ℂ) -
        (rot2DC (θ : ℂ) w).2 * ((rot2D θ x).2 : ℂ)) = _
    rw [hfr]; congr 2
    simp only [rot2DC, rot2D, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast
    have hcs : Complex.sin (θ : ℂ) ^ 2 + Complex.cos (θ : ℂ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    linear_combination (-w.1 * (x.1 : ℂ) - w.2 * (x.2 : ℂ)) * hcs
  have hF_rot_C (α : ℂ) (w : ℂ × ℂ) : F (rot2DC α w) = F w := by
    let R : ℝ := (f.fn.suppRadius : ℝ) + 1
    let g : ℂ → ℂ := fun ζ => F (rot2DC ζ w)
    have hg_diff : Differentiable ℂ g := by
      intro ζ₀
      let K : ℝ := Real.exp (|ζ₀.im| + 2)
      let B : ℝ := Real.exp (2 * R * (‖w.1‖ + ‖w.2‖) * K)
      let M : ℝ := 2 * R * (‖w.1‖ + ‖w.2‖) * K * B
      have hbd_cs (ζ : ℂ) (hζ : ζ ∈ Metric.ball ζ₀ 1) : ‖Complex.cos ζ‖ ≤ K ∧ ‖Complex.sin ζ‖ ≤ K := by
        have him : |ζ.im| ≤ |ζ₀.im| + 1 := by
          have h1 : |ζ.im - ζ₀.im| ≤ ‖ζ - ζ₀‖ := Complex.abs_im_le_norm (ζ - ζ₀)
          have h2 : ‖ζ - ζ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
          linarith [abs_sub_abs_le_abs_sub ζ.im ζ₀.im]
        have hcos : ‖Complex.cos ζ‖ ≤ Real.exp |ζ.im| := by
          rw [Complex.cos]
          calc ‖(Complex.exp (ζ * I) + Complex.exp (-ζ * I)) / 2‖
              ≤ (‖Complex.exp (ζ * I)‖ + ‖Complex.exp (-ζ * I)‖) / 2 := by
                rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
            _ = (Real.exp (-ζ.im) + Real.exp ζ.im) / 2 := by
                rw [Complex.norm_exp, Complex.norm_exp]; simp
            _ ≤ (Real.exp |ζ.im| + Real.exp |ζ.im|) / 2 := by
                have h1 := Real.exp_le_exp.mpr (neg_le_abs ζ.im)
                have h2 := Real.exp_le_exp.mpr (le_abs_self ζ.im); linarith
            _ = Real.exp |ζ.im| := by ring
        have hsin : ‖Complex.sin ζ‖ ≤ Real.exp |ζ.im| := by
          rw [Complex.sin]
          calc ‖(Complex.exp (-ζ * I) - Complex.exp (ζ * I)) * I / 2‖
              ≤ (‖Complex.exp (-ζ * I)‖ + ‖Complex.exp (ζ * I)‖) / 2 := by
                rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
                exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
            _ = (Real.exp ζ.im + Real.exp (-ζ.im)) / 2 := by
                rw [Complex.norm_exp, Complex.norm_exp]; simp
            _ ≤ (Real.exp |ζ.im| + Real.exp |ζ.im|) / 2 := by
                have h1 := Real.exp_le_exp.mpr (neg_le_abs ζ.im)
                have h2 := Real.exp_le_exp.mpr (le_abs_self ζ.im); linarith
            _ = Real.exp |ζ.im| := by ring
        exact ⟨hcos.trans (Real.exp_le_exp.mpr (by linarith)), hsin.trans (Real.exp_le_exp.mpr (by linarith))⟩
      let E (ζ : ℂ) (x : ℝ × ℝ) : ℂ :=
        -(rot2DC ζ w).1 * (x.1 : ℂ) - (rot2DC ζ w).2 * (x.2 : ℂ)
      let E' (ζ : ℂ) (x : ℝ × ℝ) : ℂ :=
        -(-Complex.sin ζ * w.1 - Complex.cos ζ * w.2) * (x.1 : ℂ) -
          (Complex.cos ζ * w.1 - Complex.sin ζ * w.2) * (x.2 : ℂ)
      have hderiv_E (x : ℝ × ℝ) (ζ : ℂ) : HasDerivAt (fun s => E s x) (E' ζ x) ζ := by
        have h1 : HasDerivAt (fun s : ℂ => Complex.cos s * w.1 - Complex.sin s * w.2)
            (-Complex.sin ζ * w.1 - Complex.cos ζ * w.2) ζ :=
          ((Complex.hasDerivAt_cos ζ).mul_const w.1).sub ((Complex.hasDerivAt_sin ζ).mul_const w.2)
        have h2 : HasDerivAt (fun s : ℂ => Complex.sin s * w.1 + Complex.cos s * w.2)
            (Complex.cos ζ * w.1 - Complex.sin ζ * w.2) ζ :=
          (((Complex.hasDerivAt_sin ζ).mul_const w.1).add ((Complex.hasDerivAt_cos ζ).mul_const w.2)).congr_deriv
            (by ring)
        exact ((h1.neg.mul_const (x.1 : ℂ)).sub (h2.mul_const (x.2 : ℂ)))
      have hint_F (ζ : ℂ) : Integrable (fun x : ℝ × ℝ => ((f.fn.toFun x : ℝ) : ℂ) * Complex.exp (E ζ x)) volume :=
        ((Complex.continuous_ofReal.comp f.fn.continuous).mul (by unfold E rot2DC; fun_prop)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact f.fn.hasCompactSupport fun x hx =>
            subset_tsupport _ (fun h0 => hx (by simp [h0])))
      have hF'_m : AEStronglyMeasurable (fun x : ℝ × ℝ =>
          ((f.fn.toFun x : ℝ) : ℂ) * (E' ζ₀ x * Complex.exp (E ζ₀ x))) volume :=
        ((Complex.continuous_ofReal.comp f.fn.continuous).mul (by unfold E E' rot2DC; fun_prop)).aestronglyMeasurable
      have hbound : ∀ᵐ x : ℝ × ℝ ∂volume, ∀ ζ ∈ Metric.ball ζ₀ 1,
          ‖((f.fn.toFun x : ℝ) : ℂ) * (E' ζ x * Complex.exp (E ζ x))‖ ≤ M * |f.fn.toFun x| :=
        ae_of_all _ fun x ζ hζ => by
          by_cases hx : f.fn.toFun x = 0
          · simp [hx]
          · have hxr : |x.1| ≤ R ∧ |x.2| ≤ R := by
              have hlt : max |x.1| |x.2| < (f.fn.suppRadius : ℝ) := by
                by_contra hge; push Not at hge; exact hx (f.fn.eq_zero_of_suppRadius_le hge)
              exact ⟨(le_max_left _ _).trans (by dsimp only [R]; linarith),
                (le_max_right _ _).trans (by dsimp only [R]; linarith)⟩
            obtain ⟨hcs, hsn⟩ := hbd_cs ζ hζ
            have hK : 0 ≤ K := (Real.exp_pos _).le
            have hrot1 : ‖(rot2DC ζ w).1‖ ≤ K * (‖w.1‖ + ‖w.2‖) := by
              calc ‖Complex.cos ζ * w.1 - Complex.sin ζ * w.2‖
                  ≤ ‖Complex.cos ζ‖ * ‖w.1‖ + ‖Complex.sin ζ‖ * ‖w.2‖ := by
                    simpa [norm_mul] using norm_sub_le (Complex.cos ζ * w.1) (Complex.sin ζ * w.2)
                _ ≤ K * ‖w.1‖ + K * ‖w.2‖ := by gcongr
                _ = K * (‖w.1‖ + ‖w.2‖) := by ring
            have hrot2 : ‖(rot2DC ζ w).2‖ ≤ K * (‖w.1‖ + ‖w.2‖) := by
              calc ‖Complex.sin ζ * w.1 + Complex.cos ζ * w.2‖
                  ≤ ‖Complex.sin ζ‖ * ‖w.1‖ + ‖Complex.cos ζ‖ * ‖w.2‖ := by
                    simpa [norm_mul] using norm_add_le (Complex.sin ζ * w.1) (Complex.cos ζ * w.2)
                _ ≤ K * ‖w.1‖ + K * ‖w.2‖ := by gcongr
                _ = K * (‖w.1‖ + ‖w.2‖) := by ring
            have hE_le : (E ζ x).re ≤ 2 * R * (‖w.1‖ + ‖w.2‖) * K := by
              calc (E ζ x).re ≤ ‖E ζ x‖ := Complex.re_le_norm _
                _ ≤ ‖(rot2DC ζ w).1‖ * |x.1| + ‖(rot2DC ζ w).2‖ * |x.2| := by
                    dsimp only [E]
                    calc ‖-(rot2DC ζ w).1 * (x.1 : ℂ) - (rot2DC ζ w).2 * (x.2 : ℂ)‖
                        ≤ ‖-(rot2DC ζ w).1 * (x.1 : ℂ)‖ + ‖(rot2DC ζ w).2 * (x.2 : ℂ)‖ := norm_sub_le _ _
                      _ = ‖(rot2DC ζ w).1‖ * |x.1| + ‖(rot2DC ζ w).2‖ * |x.2| := by
                          simp [Complex.norm_real, Real.norm_eq_abs]
                _ ≤ (K * (‖w.1‖ + ‖w.2‖)) * R + (K * (‖w.1‖ + ‖w.2‖)) * R :=
                    add_le_add (mul_le_mul hrot1 hxr.1 (abs_nonneg _) (by positivity))
                      (mul_le_mul hrot2 hxr.2 (abs_nonneg _) (by positivity))
                _ = 2 * R * (‖w.1‖ + ‖w.2‖) * K := by ring
            have hE'_le : ‖E' ζ x‖ ≤ 2 * R * (‖w.1‖ + ‖w.2‖) * K := by
              have ha : ‖-(-Complex.sin ζ * w.1 - Complex.cos ζ * w.2)‖ ≤ K * (‖w.1‖ + ‖w.2‖) := by
                rw [norm_neg]
                calc ‖-Complex.sin ζ * w.1 - Complex.cos ζ * w.2‖
                    ≤ ‖-Complex.sin ζ * w.1‖ + ‖Complex.cos ζ * w.2‖ := norm_sub_le _ _
                  _ = ‖Complex.sin ζ‖ * ‖w.1‖ + ‖Complex.cos ζ‖ * ‖w.2‖ := by simp
                  _ ≤ K * ‖w.1‖ + K * ‖w.2‖ := by gcongr
                  _ = K * (‖w.1‖ + ‖w.2‖) := by ring
              dsimp only [E']
              calc ‖-(-Complex.sin ζ * w.1 - Complex.cos ζ * w.2) * (x.1 : ℂ) -
                      (Complex.cos ζ * w.1 - Complex.sin ζ * w.2) * (x.2 : ℂ)‖
                  ≤ ‖-(-Complex.sin ζ * w.1 - Complex.cos ζ * w.2) * (x.1 : ℂ)‖ +
                      ‖(Complex.cos ζ * w.1 - Complex.sin ζ * w.2) * (x.2 : ℂ)‖ := norm_sub_le _ _
                _ = ‖-(-Complex.sin ζ * w.1 - Complex.cos ζ * w.2)‖ * |x.1| +
                      ‖Complex.cos ζ * w.1 - Complex.sin ζ * w.2‖ * |x.2| := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                _ ≤ (K * (‖w.1‖ + ‖w.2‖)) * R + (K * (‖w.1‖ + ‖w.2‖)) * R :=
                    add_le_add (mul_le_mul ha hxr.1 (abs_nonneg _) (by positivity))
                      (mul_le_mul hrot1 hxr.2 (abs_nonneg _) (by positivity))
                _ = 2 * R * (‖w.1‖ + ‖w.2‖) * K := by ring
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
            calc |f.fn.toFun x| * (‖E' ζ x‖ * Real.exp (E ζ x).re)
                ≤ |f.fn.toFun x| * ((2 * R * (‖w.1‖ + ‖w.2‖) * K) * B) := by
                  gcongr; exact Real.exp_le_exp.mpr hE_le
              _ = M * |f.fn.toFun x| := by dsimp only [M]; ring
      have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ zero_lt_one)
        (Eventually.of_forall fun ζ => (hint_F ζ).aestronglyMeasurable) (hint_F ζ₀) hF'_m hbound
        (f.fn.integrable.abs.const_mul M)
        (ae_of_all _ fun x ζ _ => ((hderiv_E x ζ).cexp.const_mul ((f.fn.toFun x : ℝ) : ℂ)).congr_deriv (by ring))
      exact hd.2.differentiableAt
    have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g ζ = F w := by
      rw [Filter.frequently_iff]; intro U hU
      rw [nhdsWithin, Filter.mem_inf_principal] at hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_ (Complex.ofReal_ne_zero.mpr (by positivity)), hF_rot_real (ε / 2) w⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    exact (hg_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_const (v := F w)) isPreconnected_univ (Set.mem_univ 0) hfreq (Set.mem_univ α)
  have hboost (β : ℝ) (z : ℂ) : euclidLF f.fn (minkMomBoost β z) = euclidLF f.fn z := by
    rw [hF_euclid, hF_euclid]
    have hrot : (((minkMomBoost β z).re : ℂ), -I * ((minkMomBoost β z).im : ℂ)) =
        rot2DC (I * ((-β : ℝ) : ℂ)) ((z.re : ℂ), -I * (z.im : ℂ)) := by
      unfold rot2DC
      have hc : Complex.cos (I * ((-β : ℝ) : ℂ)) = (Real.cosh β : ℂ) := by
        rw [show I * ((-β : ℝ) : ℂ) = ((-β : ℝ) : ℂ) * I by ring, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_neg]
      have hs : Complex.sin (I * ((-β : ℝ) : ℂ)) = -I * (Real.sinh β : ℂ) := by
        rw [show I * ((-β : ℝ) : ℂ) = ((-β : ℝ) : ℂ) * I by ring, Complex.sin_mul_I, ← Complex.ofReal_sinh, Real.sinh_neg]
        push_cast; ring
      rw [hc, hs, minkMomBoost_re, minkMomBoost_im]
      apply Prod.ext
      · push_cast; ring_nf; rw [Complex.I_sq]; ring
      · push_cast; ring
    rw [hrot, hF_rot_C]
  refine ⟨hboost, fun {z} hz => ?_⟩
  have hstrict : ∀ {w : ℂ}, |w.im| < w.re → (euclidLF f.fn w).im = 0 ∧ 1 ≤ (euclidLF f.fn w).re := by
    intro w hw
    have hmsq : 0 < w.re ^ 2 - w.im ^ 2 := by nlinarith [abs_lt.mp hw]
    let μ : ℝ := Real.sqrt (w.re ^ 2 - w.im ^ 2)
    have hμ : 0 < μ := Real.sqrt_pos.mpr hmsq
    have hwp : 0 < w.re + w.im := by linarith [(abs_lt.mp hw).1]
    let β : ℝ := Real.log ((w.re + w.im) / μ)
    have hch : μ * Real.cosh β = w.re := by
      rw [Real.cosh_eq, Real.exp_log (div_pos hwp hμ), Real.exp_neg, Real.exp_log (div_pos hwp hμ)]
      have hμ2 : μ ^ 2 = w.re ^ 2 - w.im ^ 2 := Real.sq_sqrt hmsq.le
      field_simp [hμ.ne', hwp.ne']; nlinarith
    have hsh : μ * Real.sinh β = w.im := by
      rw [Real.sinh_eq, Real.exp_log (div_pos hwp hμ), Real.exp_neg, Real.exp_log (div_pos hwp hμ)]
      have hμ2 : μ ^ 2 = w.re ^ 2 - w.im ^ 2 := Real.sq_sqrt hmsq.le
      field_simp [hμ.ne', hwp.ne']; nlinarith
    have hwb : minkMomBoost β (μ : ℂ) = w := by
      apply Complex.ext <;> simp [minkMomBoost_re, minkMomBoost_im, hch, hsh]
    rw [← hwb, hboost β (μ : ℂ), hF_euclid]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, mul_zero]
    have hreal : F ((μ : ℂ), 0) = ((∫ x : ℝ × ℝ, f.fn.toFun x * Real.exp (-μ * x.1) : ℝ) : ℂ) := by
      dsimp only [F]
      have hint_r : Integrable (fun x : ℝ × ℝ => f.fn.toFun x * Real.exp (-μ * x.1)) volume :=
        (f.fn.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact f.fn.hasCompactSupport fun x hx =>
            subset_tsupport _ (fun h0 => hx (by simp [h0])))
      have hcomm := (Complex.ofRealCLM.integral_comp_comm hint_r).symm
      change _ = Complex.ofRealCLM (∫ x : ℝ × ℝ, f.fn.toFun x * Real.exp (-μ * x.1))
      rw [hcomm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change ((f.fn.toFun x : ℝ) : ℂ) * Complex.exp (-(μ : ℂ) * (x.1 : ℂ) - 0 * (x.2 : ℂ)) =
        ((f.fn.toFun x * Real.exp (-μ * x.1) : ℝ) : ℂ)
      rw [Complex.ofReal_mul, Complex.ofReal_exp]; simp [neg_mul]
    rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hneg : (∫ x : ℝ × ℝ, f.fn.toFun x * Real.exp (μ * x.1)) =
        ∫ x : ℝ × ℝ, f.fn.toFun x * Real.exp (-μ * x.1) := by
      rw [← (measurePreserving_rot2D Real.pi).integral_comp' (f := (rot2DHomeomorph Real.pi).toMeasurableEquiv)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hfr : f.fn.toFun (rot2D Real.pi x) = f.fn.toFun x := by
        have h := congr_arg (fun d : DiskTestFnR2 r => d.fn.toFun (rot2D Real.pi x)) (hf_rad Real.pi)
        simpa [DiskTestFnR2.rotate, TestFnR2.rotate_toFun, rot2D_neg_rot2D] using h.symm
      change f.fn.toFun (rot2D Real.pi x) * Real.exp (μ * (rot2D Real.pi x).1) = _
      rw [hfr]; simp [rot2D]
    have hint_m : Integrable (fun x : ℝ × ℝ => f.fn.toFun x * Real.exp (-μ * x.1)) volume :=
      (f.fn.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact f.fn.hasCompactSupport fun x hx =>
          subset_tsupport _ (fun h0 => hx (by simp [h0])))
    have hint_p : Integrable (fun x : ℝ × ℝ => f.fn.toFun x * Real.exp (μ * x.1)) volume :=
      (f.fn.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact f.fn.hasCompactSupport fun x hx =>
          subset_tsupport _ (fun h0 => hx (by simp [h0])))
    have hge : 1 ≤ ∫ x : ℝ × ℝ, f.fn.toFun x * Real.cosh (μ * x.1) := by
      rw [← hf_int]
      refine integral_mono f.fn.integrable ((hint_p.add hint_m).div_const 2 |>.congr (ae_of_all _ fun x => by
        dsimp only [Pi.add_apply]; rw [Real.cosh_eq, neg_mul]; ring)) fun x => ?_
      have hc1 : 1 ≤ Real.cosh (μ * x.1) := by
        rw [Real.cosh_eq, Real.exp_neg]
        have he : 0 < Real.exp (μ * x.1) := Real.exp_pos _
        have hsq : 0 ≤ (Real.exp (μ * x.1) - 1) ^ 2 := sq_nonneg _
        have hinv : Real.exp (μ * x.1) * (Real.exp (μ * x.1))⁻¹ = 1 := mul_inv_cancel₀ he.ne'
        nlinarith [mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr he.le)]
      nlinarith [hf_nn x]
    have heq_cosh : (∫ x : ℝ × ℝ, f.fn.toFun x * Real.cosh (μ * x.1)) =
        ∫ x : ℝ × ℝ, f.fn.toFun x * Real.exp (-μ * x.1) := by
      have hrew : (fun x : ℝ × ℝ => f.fn.toFun x * Real.cosh (μ * x.1)) =
          fun x => (f.fn.toFun x * Real.exp (μ * x.1) + f.fn.toFun x * Real.exp (-μ * x.1)) / 2 :=
        funext fun x => by rw [Real.cosh_eq, neg_mul]; ring
      rw [hrew, integral_div, integral_add hint_p hint_m, hneg]; ring
    linarith
  let seq (n : ℕ) : ℂ := z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝 z) := by
    simpa [seq] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hseq_in (n : ℕ) : |(seq n).im| < (seq n).re := by
    simp only [seq, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim := ((continuous_euclidLF f.fn).tendsto z).comp hseq_tend
  exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
      (tendsto_const_nhds.congr fun n => (hstrict (hseq_in n)).1.symm),
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim)
      (Eventually.of_forall fun n => (hstrict (hseq_in n)).2)⟩

end

end SymmetryPhysics.QFT2D.Phi42D
