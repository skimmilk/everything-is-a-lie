/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanMaster

/-!
# 1+1D Poincaré Actions, Minkowski Fourier Transform, and Euclidean Laplace–Fourier Transform

Provides the 1+1D Lorentz/Poincaré harmonic-analysis foundation on `TestFnR2`:

1. **1+1D Minkowski Boosts & Poincaré Action (`minkBoost2D`, `TestFnR2.minkBoost`,
   `TestFnR2.poincareAct`, `measurePreserving_minkBoost2D`, `minkMomBoost`):**
   defines `SO⁺(1, 1)` boosts in position and momentum space, proves Lebesgue measure preservation
   (`det = cosh² β - sinh² β = 1`), forward light-cone preservation `|p| ≤ E`, and exact pairing
   with `coneExpKernel` and `lorentzBoost2D`.
2. **Minkowski Fourier & Euclidean Laplace–Fourier Transforms (`minkFourier`, `euclidLF`):**
   establishes linearity, Poincaré covariance, conjugation symmetry, and arbitrary-order polynomial
   energy decay `‖minkFourier f z‖ ≤ C_k(f) / (1 + |z.re|)^k` via repeated integration by parts
   along `partial1`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. 1+1D Minkowski Boosts, Poincaré Action, and Momentum Boosts -/

/-- 1+1D proper orthochronous Lorentz boost on Minkowski coordinates `(t, x) ∈ ℝ × ℝ`. -/
def minkBoost2D (β : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * Real.cosh β - x.2 * Real.sinh β, x.2 * Real.cosh β - x.1 * Real.sinh β)

@[simp] theorem minkBoost2D_zero (x : ℝ × ℝ) : minkBoost2D 0 x = x := by
  ext <;> simp [minkBoost2D]

theorem minkBoost2D_add (α β : ℝ) (x : ℝ × ℝ) :
    minkBoost2D α (minkBoost2D β x) = minkBoost2D (α + β) x := by
  ext <;> simp only [minkBoost2D, Real.cosh_add, Real.sinh_add] <;> ring

theorem minkBoost2D_neg_minkBoost2D (β : ℝ) (x : ℝ × ℝ) :
    minkBoost2D (-β) (minkBoost2D β x) = x := by
  rw [minkBoost2D_add, neg_add_cancel, minkBoost2D_zero]

theorem minkBoost2D_minkBoost2D_neg (β : ℝ) (x : ℝ × ℝ) :
    minkBoost2D β (minkBoost2D (-β) x) = x := by
  rw [minkBoost2D_add, add_neg_cancel, minkBoost2D_zero]

theorem minkBoost2D_interval (β : ℝ) (x : ℝ × ℝ) :
    (minkBoost2D β x).2 ^ 2 - (minkBoost2D β x).1 ^ 2 = x.2 ^ 2 - x.1 ^ 2 := by
  dsimp only [minkBoost2D]
  linear_combination (x.2 ^ 2 - x.1 ^ 2) * Real.cosh_sq_sub_sinh_sq β

/-- Linear-map packaging of `minkBoost2D β`. -/
def minkBoost2DLinearMap (β : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := minkBoost2D β
  map_add' x y := by ext <;> simp only [minkBoost2D, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    ext <;> simp only [minkBoost2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Homeomorphism packaging of `minkBoost2D β`. -/
def minkBoost2DHomeomorph (β : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := minkBoost2D β
  invFun := minkBoost2D (-β)
  left_inv := minkBoost2D_neg_minkBoost2D β
  right_inv := minkBoost2D_minkBoost2D_neg β
  continuous_toFun := by unfold minkBoost2D; fun_prop
  continuous_invFun := by unfold minkBoost2D; fun_prop

def minkBoost2DMeasurableEquiv (β : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (minkBoost2DHomeomorph β).toMeasurableEquiv

@[simp] theorem minkBoost2DMeasurableEquiv_apply (β : ℝ) (x : ℝ × ℝ) :
    minkBoost2DMeasurableEquiv β x = minkBoost2D β x := rfl

theorem det_minkBoost2DLinearMap (β : ℝ) : LinearMap.det (minkBoost2DLinearMap β) = 1 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h0 : b 0 = (1, 0) := (LinearEquiv.finTwoArrow ℝ ℝ).symm.injective
    (by ext i; fin_cases i <;> simp [b, LinearEquiv.finTwoArrow])
  have h1 : b 1 = (0, 1) := (LinearEquiv.finTwoArrow ℝ ℝ).symm.injective
    (by ext i; fin_cases i <;> simp [b, LinearEquiv.finTwoArrow])
  have hrep : ∀ i j : Fin 2, LinearMap.toMatrix b b (minkBoost2DLinearMap β) i j =
      ((LinearEquiv.finTwoArrow ℝ ℝ).symm (minkBoost2D β (b j))) i := fun i j => by
    simp [LinearMap.toMatrix_apply, b, minkBoost2DLinearMap]
  rw [hrep 0 0, hrep 1 1, hrep 0 1, hrep 1 0, h0, h1]
  simp only [minkBoost2D, LinearEquiv.finTwoArrow, one_mul, zero_mul, sub_zero, zero_sub]
  change Real.cosh β * Real.cosh β - -Real.sinh β * -Real.sinh β = 1
  linear_combination Real.cosh_sq_sub_sinh_sq β

theorem measurePreserving_minkBoost2D (β : ℝ) : MeasurePreserving (minkBoost2D β) volume volume where
  measurable := (minkBoost2DHomeomorph β).continuous.measurable
  map_eq := by
    have hdet : LinearMap.det (minkBoost2DLinearMap β) ≠ 0 := by
      rw [det_minkBoost2DLinearMap]; exact one_ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ℝ × ℝ))) hdet
    rw [det_minkBoost2DLinearMap, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap
    exact hmap

/-- Lorentz boost pullback `(Λ_β^* f)(x) = f(Λ_{-β} x)` on `TestFnR2`. -/
def TestFnR2.minkBoost (β : ℝ) (f : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun (minkBoost2D (-β) x)
  contDiff := f.contDiff.comp (by
    unfold minkBoost2D
    exact ((contDiff_fst.mul contDiff_const).sub (contDiff_snd.mul contDiff_const)).prodMk
      ((contDiff_snd.mul contDiff_const).sub (contDiff_fst.mul contDiff_const)))
  hasCompactSupport := f.hasCompactSupport.comp_homeomorph (minkBoost2DHomeomorph (-β))

/-- Proper orthochronous 1+1D Poincaré action `(P_{β, a} f)(x) = f(Λ_{-β}(x - a))` on `TestFnR2`. -/
def TestFnR2.poincareAct (β : ℝ) (a : ℝ × ℝ) (f : TestFnR2) : TestFnR2 :=
  (f.minkBoost β).translate a

@[simp] theorem TestFnR2.minkBoost_toFun (β : ℝ) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.minkBoost β).toFun x = f.toFun (minkBoost2D (-β) x) := rfl

@[simp] theorem TestFnR2.poincareAct_toFun (β : ℝ) (a : ℝ × ℝ) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.poincareAct β a).toFun x = f.toFun (minkBoost2D (-β) (x.1 - a.1, x.2 - a.2)) := rfl

/-- 1+1D Lorentz boost on energy–momentum space `ℂ ≃ ℝ²` (`z = E + i p`). -/
def minkMomBoost (β : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re * Real.cosh β + z.im * Real.sinh β, z.im * Real.cosh β + z.re * Real.sinh β⟩

@[simp] theorem minkMomBoost_re (β : ℝ) (z : ℂ) :
    (minkMomBoost β z).re = z.re * Real.cosh β + z.im * Real.sinh β := rfl

@[simp] theorem minkMomBoost_im (β : ℝ) (z : ℂ) :
    (minkMomBoost β z).im = z.im * Real.cosh β + z.re * Real.sinh β := rfl

@[simp] theorem minkMomBoost_zero (z : ℂ) : minkMomBoost 0 z = z := by
  apply Complex.ext <;> simp

theorem minkMomBoost_add (α β : ℝ) (z : ℂ) :
    minkMomBoost α (minkMomBoost β z) = minkMomBoost (α + β) z := by
  apply Complex.ext <;> simp only [minkMomBoost_re, minkMomBoost_im, Real.cosh_add, Real.sinh_add] <;> ring

theorem continuous_minkMomBoost (β : ℝ) : Continuous (minkMomBoost β) := by
  have heq : minkMomBoost β = fun z : ℂ =>
      ((z.re * Real.cosh β + z.im * Real.sinh β : ℝ) : ℂ) +
        ((z.im * Real.cosh β + z.re * Real.sinh β : ℝ) : ℂ) * I := by
    funext z
    apply Complex.ext
    · simp only [minkMomBoost_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    · simp only [minkMomBoost_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  rw [heq]; fun_prop

theorem measurable_minkMomBoost (β : ℝ) : Measurable (minkMomBoost β) :=
  (continuous_minkMomBoost β).measurable

theorem minkMomBoost_cone {β : ℝ} {z : ℂ} (hz : |z.im| ≤ z.re) :
    |(minkMomBoost β z).im| ≤ (minkMomBoost β z).re := by
  rw [minkMomBoost_re, minkMomBoost_im, abs_le]
  have h1 : 0 ≤ z.re + z.im := by linarith [(abs_le.mp hz).1]
  have h2 : 0 ≤ z.re - z.im := by linarith [(abs_le.mp hz).2]
  have hp : 0 < Real.cosh β + Real.sinh β := by
    have : Real.cosh β + Real.sinh β = Real.exp β := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [this]; exact Real.exp_pos β
  have hm : 0 < Real.cosh β - Real.sinh β := by
    have : Real.cosh β - Real.sinh β = Real.exp (-β) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [this]; exact Real.exp_pos (-β)
  constructor <;> nlinarith

theorem minkMomBoost_mass_sq (β : ℝ) (z : ℂ) :
    (minkMomBoost β z).re ^ 2 - (minkMomBoost β z).im ^ 2 = z.re ^ 2 - z.im ^ 2 := by
  rw [minkMomBoost_re, minkMomBoost_im]
  linear_combination (z.re ^ 2 - z.im ^ 2) * Real.cosh_sq_sub_sinh_sq β

theorem coneExpKernel_lorentzBoost2D (β : ℝ) (w : ℂ × ℂ) (z : ℂ) :
    coneExpKernel (lorentzBoost2D β w) z = coneExpKernel w (minkMomBoost β z) := by
  unfold coneExpKernel lorentzBoost2D rot2DC
  have hc : Complex.cos (I * (β : ℂ)) = (Real.cosh β : ℂ) := by
    rw [show I * (β : ℂ) = (β : ℂ) * I by ring, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hs : Complex.sin (I * (β : ℂ)) = I * (Real.sinh β : ℂ) := by
    rw [show I * (β : ℂ) = (β : ℂ) * I by ring, Complex.sin_mul_I, Complex.ofReal_sinh]; ring
  rw [hc, hs, minkMomBoost_re, minkMomBoost_im]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-! ### 2. Minkowski Fourier and Euclidean Laplace–Fourier Transforms on `TestFnR2` -/

/-- Minkowski Fourier transform `f̂_M(E, p) = ∫ f(t, x) e^{-i E t + i p x} dt dx`. -/
def minkFourier (f : TestFnR2) (z : ℂ) : ℂ :=
  ∫ x : ℝ × ℝ, ((f.toFun x : ℝ) : ℂ) * coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z

/-- Euclidean Laplace–Fourier transform `ℒf(E, p) = ∫ f(x₀, x₁) e^{-E x₀ + i p x₁} dx₀ dx₁`. -/
def euclidLF (f : TestFnR2) (z : ℂ) : ℂ :=
  ∫ x : ℝ × ℝ, ((f.toFun x : ℝ) : ℂ) * coneExpKernel ((x.1 : ℂ), (x.2 : ℂ)) z

lemma integrable_minkFourier_integrand (f : TestFnR2) (z : ℂ) :
    Integrable (fun x : ℝ × ℝ => ((f.toFun x : ℝ) : ℂ) * coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z) volume :=
  ((Complex.continuous_ofReal.comp f.continuous).mul (by unfold coneExpKernel; fun_prop)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx =>
      subset_tsupport _ (fun h0 => hx (by simp [h0])))

lemma integrable_euclidLF_integrand (f : TestFnR2) (z : ℂ) :
    Integrable (fun x : ℝ × ℝ => ((f.toFun x : ℝ) : ℂ) * coneExpKernel ((x.1 : ℂ), (x.2 : ℂ)) z) volume :=
  ((Complex.continuous_ofReal.comp f.continuous).mul (by unfold coneExpKernel; fun_prop)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx =>
      subset_tsupport _ (fun h0 => hx (by simp [h0])))

theorem continuous_minkFourier (f : TestFnR2) : Continuous (minkFourier f) := by
  refine continuous_of_dominated (bound := fun x => |f.toFun x|)
    (fun z => (integrable_minkFourier_integrand f z).aestronglyMeasurable)
    (fun z => ae_of_all _ fun x => ?_)
    f.integrable.abs (ae_of_all _ fun x => by unfold coneExpKernel; fun_prop)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coneExpKernel, Complex.norm_exp, coneExpKernel_re]
  simp

theorem minkFourier_norm_le_l1 (f : TestFnR2) (z : ℂ) :
    ‖minkFourier f z‖ ≤ ∫ x : ℝ × ℝ, |f.toFun x| := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    f.integrable.abs (ae_of_all _ fun x => ?_))
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coneExpKernel, Complex.norm_exp, coneExpKernel_re]
  simp

theorem minkFourier_add (f g : TestFnR2) (z : ℂ) :
    minkFourier (f + g) z = minkFourier f z + minkFourier g z := by
  unfold minkFourier
  rw [← integral_add (integrable_minkFourier_integrand f z) (integrable_minkFourier_integrand g z)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [add_mul])

theorem minkFourier_smul (c : ℝ) (f : TestFnR2) (z : ℂ) :
    minkFourier (c • f) z = (c : ℂ) * minkFourier f z := by
  unfold minkFourier; rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_assoc])

theorem minkFourier_translate (a : ℝ × ℝ) (f : TestFnR2) (z : ℂ) :
    minkFourier (f.translate a) z = coneExpKernel (I * (a.1 : ℂ), (a.2 : ℂ)) z * minkFourier f z := by
  unfold minkFourier
  rw [← (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) a).integral_comp'
    (f := MeasurableEquiv.addRight a), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : ((x.1 + a.1) - a.1, (x.2 + a.2) - a.2) = x := by ext <;> ring
  simp only [MeasurableEquiv.coe_addRight, TestFnR2.translate_toFun, Prod.fst_add, Prod.snd_add, hx]
  have hker : coneExpKernel (I * ((x.1 + a.1 : ℝ) : ℂ), ((x.2 + a.2 : ℝ) : ℂ)) z =
      coneExpKernel (I * (a.1 : ℂ), (a.2 : ℂ)) z * coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z := by
    rw [← coneExpKernel_add]; congr 1
    apply Prod.ext
    · simp only [Prod.fst_add]; push_cast; ring
    · simp only [Prod.snd_add]; push_cast; ring
  rw [hker]; ring

theorem minkFourier_minkBoost (β : ℝ) (f : TestFnR2) (z : ℂ) :
    minkFourier (f.minkBoost β) z = minkFourier f (minkMomBoost β z) := by
  unfold minkFourier
  rw [← (measurePreserving_minkBoost2D β).integral_comp' (f := minkBoost2DMeasurableEquiv β)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [minkBoost2DMeasurableEquiv_apply, TestFnR2.minkBoost_toFun, minkBoost2D_neg_minkBoost2D]
  congr 1
  have h1 : (I * ((minkBoost2D β x).1 : ℂ), ((minkBoost2D β x).2 : ℂ)) =
      lorentzBoost2D β (I * (x.1 : ℂ), (x.2 : ℂ)) := (lorentzBoost2D_minkowski β x.1 x.2).symm
  rw [h1, coneExpKernel_lorentzBoost2D]

theorem minkFourier_poincareAct (β : ℝ) (a : ℝ × ℝ) (f : TestFnR2) (z : ℂ) :
    minkFourier (f.poincareAct β a) z =
      coneExpKernel (I * (a.1 : ℂ), (a.2 : ℂ)) z * minkFourier f (minkMomBoost β z) := by
  rw [TestFnR2.poincareAct, minkFourier_translate, minkFourier_minkBoost]

theorem minkFourier_conj (f : TestFnR2) (z : ℂ) :
    starRingEnd ℂ (minkFourier f z) = minkFourier f (-z) := by
  unfold minkFourier
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, coneExpKernel_conj]
  congr 1; unfold coneExpKernel; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.neg_re, Complex.neg_im]
  push_cast; ring

/-- Integration by parts in the first coordinate: `i E · f̂_M(E, p) = (∂₁ f)̂_M(E, p)`. -/
theorem minkFourier_partial1 (f : TestFnR2) (z : ℂ) :
    I * (z.re : ℂ) * minkFourier f z = minkFourier f.partial1 z := by
  let R : ℝ := (f.suppRadius : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have h1d (x₂ : ℝ) :
      I * (z.re : ℂ) * (∫ x₁ : ℝ, ((f.toFun (x₁, x₂) : ℝ) : ℂ) *
        Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ))) =
      ∫ x₁ : ℝ, ((f.partial1.toFun (x₁, x₂) : ℝ) : ℂ) *
        Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ)) := by
    have hsupp_f (x₁ : ℝ) (hx : x₁ ∉ Set.Icc (-R) R) : f.toFun (x₁, x₂) = 0 := by
      refine f.eq_zero_of_suppRadius_le ?_
      have : R < |x₁| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (show (f.suppRadius : ℝ) ≤ |x₁| by dsimp only [R] at this; linarith).trans (le_max_left _ _)
    have hsupp_d (x₁ : ℝ) (hx : x₁ ∉ Set.Icc (-R) R) : f.partial1.toFun (x₁, x₂) = 0 := by
      refine TestFnR2.dirDeriv_supportedIn (1, 0) f.supportedIn_suppRadius (x₁, x₂) ?_
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · exact Or.inl (by dsimp only [R] at h; linarith)
      · exact Or.inr (Or.inl (by dsimp only [R] at h; linarith))
    have heq_f : ∫ x₁ : ℝ, ((f.toFun (x₁, x₂) : ℝ) : ℂ) * Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ)) =
        ∫ x₁ in (-R)..R, ((f.toFun (x₁, x₂) : ℝ) : ℂ) * Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ)) := by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
      by_cases hx : x₁ ∈ Set.Icc (-R) R
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hsupp_f x₁ hx]
    have heq_d : ∫ x₁ : ℝ, ((f.partial1.toFun (x₁, x₂) : ℝ) : ℂ) * Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ)) =
        ∫ x₁ in (-R)..R, ((f.partial1.toFun (x₁, x₂) : ℝ) : ℂ) * Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ)) := by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
      by_cases hx : x₁ ∈ Set.Icc (-R) R
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hsupp_d x₁ hx]
    rw [heq_f, heq_d]
    let u : ℝ → ℂ := fun x₁ => ((f.toFun (x₁, x₂) : ℝ) : ℂ)
    let u' : ℝ → ℂ := fun x₁ => ((f.partial1.toFun (x₁, x₂) : ℝ) : ℂ)
    let v : ℝ → ℂ := fun x₁ => Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ))
    let v' : ℝ → ℂ := fun x₁ => (-I * (z.re : ℂ)) * Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ))
    have hdu (x₁ : ℝ) : HasDerivAt u (u' x₁) x₁ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x₁ (f.hasDerivAt_fst (x₁, x₂)))
    have hdv (x₁ : ℝ) : HasDerivAt v (v' x₁) x₁ := by
      have harg : HasDerivAt (fun t : ℝ => -I * (t : ℂ) * (z.re : ℂ)) (-I * (z.re : ℂ)) x₁ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-I)).mul_const (z.re : ℂ)
      exact harg.cexp.congr_deriv (by dsimp only [v']; ring)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
      (fun x₁ _ => hdu x₁) (fun x₁ _ => hdv x₁)
      ((Complex.continuous_ofReal.comp (f.partial1.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _)
    have hbd1 : u R = 0 := by
      simp only [u, Complex.ofReal_eq_zero]
      exact f.eq_zero_of_suppRadius_le ((show (f.suppRadius : ℝ) ≤ |R| by rw [abs_of_pos hR]; dsimp only [R]; linarith).trans (le_max_left _ _))
    have hbd2 : u (-R) = 0 := by
      simp only [u, Complex.ofReal_eq_zero]
      exact f.eq_zero_of_suppRadius_le ((show (f.suppRadius : ℝ) ≤ |-R| by rw [abs_neg, abs_of_pos hR]; dsimp only [R]; linarith).trans (le_max_left _ _))
    rw [hbd1, hbd2, zero_mul, zero_mul, sub_zero] at hparts
    have hrew : (∫ x₁ in (-R)..R, u x₁ * v' x₁) = (-I * (z.re : ℂ)) * ∫ x₁ in (-R)..R, u x₁ * v x₁ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x₁ _ => by dsimp only [v']; ring
    rw [hrew] at hparts
    linear_combination -hparts
  unfold minkFourier
  rw [Measure.volume_eq_prod,
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact integrable_minkFourier_integrand f z),
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact integrable_minkFourier_integrand f.partial1 z),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
  have hsplit (g : TestFnR2) :
      (∫ x₁ : ℝ, ((g.toFun (x₁, x₂) : ℝ) : ℂ) * coneExpKernel (I * (x₁ : ℂ), (x₂ : ℂ)) z) =
      Complex.exp (I * (x₂ : ℂ) * (z.im : ℂ)) *
        ∫ x₁ : ℝ, ((g.toFun (x₁, x₂) : ℝ) : ℂ) * Complex.exp (-I * (x₁ : ℂ) * (z.re : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
    dsimp only; unfold coneExpKernel; rw [Complex.exp_add]; ring_nf
  dsimp only; rw [hsplit f, hsplit f.partial1]
  have h := h1d x₂; linear_combination Complex.exp (I * (x₂ : ℂ) * (z.im : ℂ)) * h

/-- Iterated `k`-th partial derivative in the first coordinate. -/
def TestFnR2.partial1Iter : ℕ → TestFnR2 → TestFnR2
  | 0, f => f
  | k + 1, f => (f.partial1Iter k).partial1

theorem minkFourier_partial1Iter (k : ℕ) (f : TestFnR2) (z : ℂ) :
    (I * (z.re : ℂ)) ^ k * minkFourier f z = minkFourier (f.partial1Iter k) z := by
  induction k with
  | zero => simp [TestFnR2.partial1Iter]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, TestFnR2.partial1Iter, minkFourier_partial1]

/-- Arbitrary-order polynomial energy decay of `minkFourier f` for every `f : TestFnR2` and `k : ℕ`:
`‖minkFourier f z‖ ≤ 2^k (‖f‖_{L¹} + ‖∂₁^k f‖_{L¹}) / (1 + |z.re|)^k`. -/
theorem minkFourier_poly_decay (k : ℕ) (f : TestFnR2) (z : ℂ) :
    ‖minkFourier f z‖ ≤
      ((2 : ℝ) ^ k * ((∫ x : ℝ × ℝ, |f.toFun x|) + (∫ x : ℝ × ℝ, |(f.partial1Iter k).toFun x|))) *
        (1 + |z.re|)⁻¹ ^ k := by
  have h1 : 0 < (1 + |z.re|) ^ k := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h1]
  have hpow : (1 + |z.re|) ^ k ≤ (2 : ℝ) ^ k * (1 + |z.re| ^ k) := by
    rcases le_total |z.re| 1 with h | h
    · have : (1 + |z.re|) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k * |z.re| ^ k by positivity]
    · have : (1 + |z.re|) ^ k ≤ (2 * |z.re|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  have hk : |z.re| ^ k * ‖minkFourier f z‖ ≤ ∫ x : ℝ × ℝ, |(f.partial1Iter k).toFun x| := by
    have hnorm : ‖(I * (z.re : ℂ)) ^ k * minkFourier f z‖ = |z.re| ^ k * ‖minkFourier f z‖ := by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, minkFourier_partial1Iter]
    exact minkFourier_norm_le_l1 (f.partial1Iter k) z
  have h0 := minkFourier_norm_le_l1 f z
  have hsum : (1 + |z.re| ^ k) * ‖minkFourier f z‖ ≤
      (∫ x : ℝ × ℝ, |f.toFun x|) + (∫ x : ℝ × ℝ, |(f.partial1Iter k).toFun x|) := by
    rw [add_mul, one_mul]; exact add_le_add h0 hk
  calc ‖minkFourier f z‖ * (1 + |z.re|) ^ k
      = (1 + |z.re|) ^ k * ‖minkFourier f z‖ := mul_comm _ _
    _ ≤ ((2 : ℝ) ^ k * (1 + |z.re| ^ k)) * ‖minkFourier f z‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ k * ((1 + |z.re| ^ k) * ‖minkFourier f z‖) := by ring
    _ ≤ (2 : ℝ) ^ k * ((∫ x : ℝ × ℝ, |f.toFun x|) + (∫ x : ℝ × ℝ, |(f.partial1Iter k).toFun x|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

end

end SymmetryPhysics.QFT2D.Phi42D
