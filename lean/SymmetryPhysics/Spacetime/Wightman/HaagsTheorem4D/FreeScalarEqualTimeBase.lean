/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.EqualTimeField4D

/-!
# 3D Spatial Fourier Embedding & Sharp-Time `L²(H_m⁺)` Convergence for the Free Massive Scalar

Provides the 1-particle and Fock-domain linear foundations for the sharp-time (`t = 0`) free
massive Klein–Gordon field (`m > 0`):

1. **3D Spatial Fourier Transform & On-Shell `L²` Embedding (`fourier3D`, `posShellLp3D`,
   `negShellLp3D`):** Uses `FourierTransform.fourierCLE` on `SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ`
   to show `fourier3D f ∈ L²(onShellMeasure m)` for every `f : TestFn3D`, and proves exact
   factorization `fourierOnShell hm (timeSpaceProd χ f) q = (∫ t, e^{i ω_m(q) t} χ(t)) · fourier3D f q`.
2. **Strong `L²(H_m⁺)` Sharp-Time Convergence (`tendsto_posShellLp_timeBump1D`,
   `tendsto_negShellLp_timeBump1D`):** Proves via dominated convergence that as `ε → 0⁺`,
   `posShellLp hm (timeBump1D hε ⊗ f) → posShellLp3D hm f` and
   `negShellLp hm (timeBump1D hε ⊗ f) → negShellLp3D hm f` in `Lp ℂ 2 (onShellMeasure m)`.
3. **Linear Sharp-Time Fock Operator (`freeScalarEqualTimeFock`, `freeScalarEqualTimeOp`):**
   Constructs `freeScalarEqualTimeOp hm : TestFn3D →ₗ[ℂ] (bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric Complex
open scoped Classical InnerProductSpace ENNReal FourierTransform

noncomputable section

/-! ### Section 1: 3D Spatial Fourier Transform & On-Shell `L²` Embedding -/

/-- Complex conjugation on 3D spatial Schwartz test functions `TestFn3D`. -/
def conjTestFn3D (f : TestFn3D) : TestFn3D :=
  f.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] lemma conjTestFn3D_apply (f : TestFn3D) (y : Fin 3 → ℝ) :
    conjTestFn3D f y = star (f y) := rfl

lemma conjTestFn_timeSpaceProd_timeBump1D {r : ℝ} (hr : 0 < r) (f : TestFn3D) :
    conjTestFn (timeSpaceProd (timeBump1D hr) f) =
      timeSpaceProd (timeBump1D hr) (conjTestFn3D f) := by
  ext x
  simp only [conjTestFn_apply, timeSpaceProd_apply, conjTestFn3D_apply, star_mul']
  rw [timeBump1D_real hr (x 0)]
  simp

/-- 3D spatial Fourier transform `f̂₃(q) = ∫_{ℝ³} e^{-i q · y} f(y) dy`. -/
def fourier3D (f : TestFn3D) (q : Fin 3 → ℝ) : ℂ :=
  ∫ y : Fin 3 → ℝ, Complex.exp (-I * ((∑ i : Fin 3, q i * y i : ℝ) : ℂ)) * f y

/-- Continuous `ℝ`-linear equivalence `(Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def euc3Equiv : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv

private lemma measurePreserving_euc3Equiv :
    MeasurePreserving euc3Equiv (volume : Measure (Fin 3 → ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm

private lemma inner_euc3Equiv (a b : Fin 3 → ℝ) :
    inner ℝ (euc3Equiv a) (euc3Equiv b) = ∑ i : Fin 3, a i * b i := by
  simp [euc3Equiv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- `fourier3D f` as a 3D Schwartz function via `FourierTransform.fourierCLE`. -/
def fourier3DSchwartz (f : TestFn3D) : TestFn3D :=
  let scale : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun q => (2 * Real.pi)⁻¹ • q
        invFun := fun q => (2 * Real.pi) • q
        map_add' := fun _ _ => smul_add _ _ _
        map_smul' := fun _ _ => smul_comm _ _ _
        left_inv := fun q => by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        right_inv := fun q => by dsimp only; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] }
  let fEuc : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euc3Equiv.symm f
  let hatEuc : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
    FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) fEuc
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euc3Equiv hatEuc)

lemma fourier3DSchwartz_apply (f : TestFn3D) (q : Fin 3 → ℝ) :
    fourier3DSchwartz f q = fourier3D f q := by
  change (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euc3Equiv.symm f))
    (euc3Equiv ((2 * Real.pi)⁻¹ • q)) = fourier3D f q
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hemb := euc3Equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← measurePreserving_euc3Equiv.integral_comp hemb]
  unfold fourier3D
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [Function.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rw [ContinuousLinearEquiv.symm_apply_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    inner_euc3Equiv]
  congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hsum : ∑ i : Fin 3, y i * ((2 * Real.pi)⁻¹ * q i) =
      (2 * Real.pi)⁻¹ * ∑ i : Fin 3, q i * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.smul_apply, smul_eq_mul, hsum]
  push_cast; field_simp [hpi]

/-- Every 3D Schwartz test function has `fourier3D f ∈ L²(onShellMeasure m)` for `m > 0`. -/
theorem memLp_fourier3D_onShell {m : ℝ} (hm : 0 < m) (f : TestFn3D) :
    MemLp (fourier3D f) 2 (onShellMeasure m) := by
  have heq : fourier3D f = ⇑(fourier3DSchwartz f) := funext fun q => (fourier3DSchwartz_apply f q).symm
  rw [heq]
  have hvol : Integrable (fun q : Fin 3 → ℝ => ‖fourier3DSchwartz f q‖ ^ 2) volume := by
    have hbd := (SchwartzMap.integrable (μ := volume) (fourier3DSchwartz f)).norm.const_mul
      (SchwartzMap.seminorm ℂ 0 0 (fourier3DSchwartz f))
    refine hbd.mono' ((fourier3DSchwartz f).continuous.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ (fourier3DSchwartz f) q) (norm_nonneg _)
  have hon : Integrable (fun q : Fin 3 → ℝ => ‖fourier3DSchwartz f q‖ ^ 2) (onShellMeasure m) :=
    (hvol.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)
  exact (memLp_two_iff_integrable_sq_norm (fourier3DSchwartz f).continuous.aestronglyMeasurable).mpr hon

/-- Positive-frequency 1-particle `L²(H_m⁺)` wavefunction of a sharp-time (`t = 0`) test function. -/
def posShellLp3D {m : ℝ} (hm : 0 < m) (f : TestFn3D) : Lp ℂ 2 (onShellMeasure m) :=
  (memLp_fourier3D_onShell hm f).toLp (fourier3D f)

/-- Negative-frequency 1-particle `L²(H_m⁺)` wavefunction of a sharp-time (`t = 0`) test function. -/
def negShellLp3D {m : ℝ} (hm : 0 < m) (f : TestFn3D) : Lp ℂ 2 (onShellMeasure m) :=
  posShellLp3D hm (conjTestFn3D f)

private lemma posShellLp3D_add {m : ℝ} (hm : 0 < m) (f₁ f₂ : TestFn3D) :
    posShellLp3D hm (f₁ + f₂) = posShellLp3D hm f₁ + posShellLp3D hm f₂ := by
  apply Lp.ext
  filter_upwards [(memLp_fourier3D_onShell hm (f₁ + f₂)).coeFn_toLp,
    (memLp_fourier3D_onShell hm f₁).coeFn_toLp, (memLp_fourier3D_onShell hm f₂).coeFn_toLp,
    Lp.coeFn_add (posShellLp3D hm f₁) (posShellLp3D hm f₂)] with q h12 h1 h2 hadd
  change (memLp_fourier3D_onShell hm (f₁ + f₂)).toLp _ q = _
  rw [h12, hadd, Pi.add_apply]; change _ = (memLp_fourier3D_onShell hm f₁).toLp _ q + (memLp_fourier3D_onShell hm f₂).toLp _ q
  rw [h1, h2]
  have hi (h : TestFn3D) : Integrable (fun y : Fin 3 → ℝ =>
      Complex.exp (-I * ((∑ i : Fin 3, q i * y i : ℝ) : ℂ)) * h y) volume :=
    h.integrable.norm.mono'
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))))).aestronglyMeasurable.mul
        h.continuous.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul, show -I * ((∑ i : Fin 3, q i * y i : ℝ) : ℂ) =
          ((-(∑ i : Fin 3, q i * y i) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  unfold fourier3D; rw [← integral_add (hi f₁) (hi f₂)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [mul_add])

private lemma posShellLp3D_smul {m : ℝ} (hm : 0 < m) (c : ℂ) (f : TestFn3D) :
    posShellLp3D hm (c • f) = c • posShellLp3D hm f := by
  apply Lp.ext
  filter_upwards [(memLp_fourier3D_onShell hm (c • f)).coeFn_toLp,
    (memLp_fourier3D_onShell hm f).coeFn_toLp, Lp.coeFn_smul c (posShellLp3D hm f)] with q h1 h2 hs
  change (memLp_fourier3D_onShell hm (c • f)).toLp _ q = _
  rw [h1, hs, Pi.smul_apply, smul_eq_mul]
  change fourier3D (c • f) q = c * (memLp_fourier3D_onShell hm f).toLp _ q
  rw [h2]; unfold fourier3D; rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by simp; ring)

/-! ### Section 2: Sharp-Time `L²(H_m⁺)` Convergence of `timeBump1D hε ⊗ f` -/

private lemma fourierOnShell_timeSpaceProd {m : ℝ} (hm : 0 < m) (χ : TestFn1D) (f : TestFn3D)
    (q : Fin 3 → ℝ) :
    fourierOnShell hm (timeSpaceProd χ f) q =
      (∫ t : ℝ, Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) * χ t) * fourier3D f q := by
  unfold fourierOnShell fourier4D fourier3D
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (0 : Fin 4)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) (0 : Fin 4)).symm
  rw [volume_pi, ← hmp.integral_comp' (g := fun x : Momentum =>
    Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * timeSpaceProd χ f x)]
  have hfun : (fun p : ℝ × (Fin 3 → ℝ) =>
      Complex.exp (I * (minkDot (onShellFourMom hm q) (e.symm p) : ℂ)) * timeSpaceProd χ f (e.symm p)) =
      fun p => (Complex.exp (I * ((omegaMass m q * p.1 : ℝ) : ℂ)) * χ p.1) *
        (Complex.exp (-I * ((∑ i : Fin 3, q i * p.2 i : ℝ) : ℂ)) * f p.2) := by
    funext ⟨t, y⟩
    have h0 : e.symm (t, y) 0 = t := congr_arg Prod.fst (e.apply_symm_apply (t, y))
    have hs : spatialPart (e.symm (t, y)) = y := congr_arg Prod.snd (e.apply_symm_apply (t, y))
    have hdot : minkDot (onShellFourMom hm q) (e.symm (t, y)) =
        omegaMass m q * t - ∑ i : Fin 3, q i * y i := by
      have h1 : e.symm (t, y) 1 = y 0 := congr_fun hs 0
      have h2 : e.symm (t, y) 2 = y 1 := congr_fun hs 1
      have h3 : e.symm (t, y) 3 = y 2 := congr_fun hs 2
      simp only [minkDot, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two,
        onShellFourMom_three, h0, h1, h2, h3, Fin.sum_univ_three]; ring
    simp only [timeSpaceProd_apply, h0, hs, hdot]
    rw [show I * ((omegaMass m q * t - ∑ i : Fin 3, q i * y i : ℝ) : ℂ) =
      I * ((omegaMass m q * t : ℝ) : ℂ) + (-I * ((∑ i : Fin 3, q i * y i : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add]
    ring
  change ∫ p : ℝ × (Fin 3 → ℝ),
      Complex.exp (I * (minkDot (onShellFourMom hm q) (e.symm p) : ℂ)) * timeSpaceProd χ f (e.symm p)
      ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))) = _
  rw [hfun, ← volume_pi]
  exact integral_prod_mul
    (f := fun t : ℝ => Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) * χ t)
    (g := fun y : Fin 3 → ℝ => Complex.exp (-I * ((∑ i : Fin 3, q i * y i : ℝ) : ℂ)) * f y)

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) : ‖Complex.exp (I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hftc : Complex.exp (I * (x : ℂ)) - 1 = ∫ s in (0 : ℝ)..x, I * Complex.exp (I * (s : ℂ)) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ => Complex.exp (I * (t : ℂ))) (I * Complex.exp (I * (s : ℂ))) s := fun s _ => by
      have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul I
      simpa [mul_comm] using h1.cexp
    have hint : IntervalIntegrable (fun s : ℝ => I * Complex.exp (I * (s : ℂ))) volume 0 x :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp
  rw [hftc]
  have hbd : ‖∫ s in (0 : ℝ)..x, I * Complex.exp (I * (s : ℂ))‖ ≤ (1 : ℝ) * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I])
  simpa [sub_zero] using hbd

/-- Strong `L²(H_m⁺)` sharp-time convergence `posShellLp hm (timeBump1D hε ⊗ f) → posShellLp3D hm f`. -/
theorem tendsto_posShellLp_timeBump1D {m : ℝ} (hm : 0 < m) (f : TestFn3D) :
    Tendsto
      (fun ε : ℝ =>
        if hε : 0 < ε then
          posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f))
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (posShellLp3D hm f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let c : ℝ → (Fin 3 → ℝ) → ℂ := fun ε q =>
    if hε : 0 < ε then ∫ t : ℝ, Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) * timeBump1D hε t
    else 0
  have hc_norm : ∀ ε : ℝ, (hε : 0 < ε) → ∀ q : Fin 3 → ℝ, ‖c ε q‖ ≤ 1 := fun ε hε q => by
    simp only [c, dif_pos hε]
    calc ‖∫ t : ℝ, Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) * timeBump1D hε t‖
        ≤ ∫ t : ℝ, ‖Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) * timeBump1D hε t‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖timeBump1D hε t‖ := integral_congr_ae (ae_of_all _ fun t => by
          dsimp only; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
      _ = 1 := integral_norm_timeBump1D hε
  have hc_sub_le : ∀ ε : ℝ, (hε : 0 < ε) → ∀ q : Fin 3 → ℝ, ‖c ε q - 1‖ ≤ omegaMass m q * ε := fun ε hε q => by
    have hdiff : c ε q - 1 = ∫ t : ℝ, (Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) - 1) * timeBump1D hε t := by
      simp only [c, dif_pos hε]
      have hi1 : Integrable (fun t : ℝ => Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) * timeBump1D hε t) volume :=
        (timeBump1D hε).integrable.norm.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))).aestronglyMeasurable.mul
            (timeBump1D hε).continuous.aestronglyMeasurable)
          (ae_of_all _ fun t => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
      conv_lhs => rw [← integral_timeBump1D hε]
      rw [← integral_sub hi1 (timeBump1D hε).integrable]
      exact integral_congr_ae (ae_of_all _ fun t => by ring)
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ t : ℝ, ‖(Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) - 1) * timeBump1D hε t‖ ≤
        ∫ t : ℝ, (omegaMass m q * ε) * ‖timeBump1D hε t‖ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((timeBump1D hε).integrable.norm.const_mul _) (ae_of_all _ fun t => ?_)
      dsimp only; rw [norm_mul]
      by_cases ht : ε ≤ |t|
      · rw [timeBump1D_eq_zero_of_abs_ge hε ht, norm_zero, mul_zero, mul_zero]
      · push Not at ht
        have h1 : ‖Complex.exp (I * ((omegaMass m q * t : ℝ) : ℂ)) - 1‖ ≤ |omegaMass m q * t| :=
          norm_exp_I_mul_sub_one_le _
        have h2 : |omegaMass m q * t| ≤ omegaMass m q * ε := by
          rw [abs_mul, abs_of_pos (massShellEnergy_pos hm q)]
          exact mul_le_mul_of_nonneg_left ht.le (massShellEnergy_pos hm q).le
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
    exact hmono.trans_eq (by rw [integral_const_mul, integral_norm_timeBump1D hε, mul_one])
  have hsq_eq : ∀ ε : ℝ, 0 < ε →
      ‖(if hε : 0 < ε then posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)) else 0) -
        posShellLp3D hm f‖ ^ 2 =
      ∫ q : Fin 3 → ℝ, ‖(c ε q - 1) * fourier3D f q‖ ^ 2 ∂(onShellMeasure m) := fun ε hε => by
    simp only [dif_pos hε]
    let δ : Lp ℂ 2 (onShellMeasure m) :=
      posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)) - posShellLp3D hm f
    have h1 : ‖δ‖ ^ 2 = ∫ q : Fin 3 → ℝ, ‖δ q‖ ^ 2 ∂(onShellMeasure m) := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
      simpa only [inner_self_eq_norm_sq] using hi
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)))
        (posShellLp3D hm f),
      (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)).mem_pos.coeFn_toLp,
      (memLp_fourier3D_onShell hm f).coeFn_toLp] with q hsub hp h3
    rw [hsub, Pi.sub_apply]
    have hp' : posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)) q =
        fourierOnShell hm (timeSpaceProd (timeBump1D hε) f) q := hp
    have h3' : posShellLp3D hm f q = fourier3D f q := h3
    rw [hp', h3', fourierOnShell_timeSpaceProd hm (timeBump1D hε) f q]
    simp only [c, dif_pos hε, sub_mul, one_mul]
  have hbound_int : Integrable (fun q : Fin 3 → ℝ => 4 * ‖fourier3D f q‖ ^ 2) (onShellMeasure m) :=
    ((memLp_two_iff_integrable_sq_norm (memLp_fourier3D_onShell hm f).aestronglyMeasurable).mp
      (memLp_fourier3D_onShell hm f)).const_mul 4
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun q : Fin 3 → ℝ => ‖(c ε q - 1) * fourier3D f q‖ ^ 2) (onShellMeasure m) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcont_c : Continuous fun q : Fin 3 → ℝ => c ε q := by
      simp only [c, dif_pos hε]
      exact continuous_of_dominated (bound := fun t => ‖timeBump1D hε t‖)
        (fun q => ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).mul (timeBump1D hε).continuous).aestronglyMeasurable)
        (fun q => ae_of_all _ fun t => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
        (timeBump1D hε).integrable.norm
        (ae_of_all _ fun t => (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_massShellEnergy m).mul continuous_const)))).mul continuous_const)
    exact (((hcont_c.sub continuous_const).aestronglyMeasurable.mul
      (memLp_fourier3D_onShell hm f).aestronglyMeasurable).norm).pow 2
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ q ∂(onShellMeasure m),
      ‖‖(c ε q - 1) * fourier3D f q‖ ^ 2‖ ≤ 4 * ‖fourier3D f q‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h2 : ‖c ε q - 1‖ ≤ 2 := by
      have := norm_sub_le (c ε q) (1 : ℂ)
      rw [norm_one] at this; linarith [hc_norm ε hε q]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (c ε q - 1)]) (sq_nonneg _)
  have hlim : ∀ᵐ q ∂(onShellMeasure m),
      Tendsto (fun ε : ℝ => ‖(c ε q - 1) * fourier3D f q‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ae_of_all _ fun q => by
      have h0 : Tendsto (fun ε : ℝ => (omegaMass m q * ε * ‖fourier3D f q‖) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous fun ε : ℝ => (omegaMass m q * ε * ‖fourier3D f q‖) ^ 2 := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h0
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [norm_mul]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hc_sub_le ε hε q) (norm_nonneg _)) 2
  have htend_int : Tendsto (fun ε : ℝ => ∫ q : Fin 3 → ℝ, ‖(c ε q - 1) * fourier3D f q‖ ^ 2 ∂(onShellMeasure m))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun q => 4 * ‖fourier3D f q‖ ^ 2)
        hmeas hdom hbound_int hlim
  have htend_sq : Tendsto (fun ε : ℝ =>
      ‖(if hε : 0 < ε then posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)) else 0) -
        posShellLp3D hm f‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    htend_int.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (hsq_eq ε hε).symm)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

/-- Strong `L²(H_m⁺)` sharp-time convergence `negShellLp hm (timeBump1D hε ⊗ f) → negShellLp3D hm f`. -/
theorem tendsto_negShellLp_timeBump1D {m : ℝ} (hm : 0 < m) (f : TestFn3D) :
    Tendsto
      (fun ε : ℝ =>
        if hε : 0 < ε then
          negShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f))
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (negShellLp3D hm f)) := by
  refine (tendsto_posShellLp_timeBump1D hm (conjTestFn3D f)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [dif_pos hε]
  change posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) (conjTestFn3D f))) =
    posShellLp hm (schwartzToFreeTestFn hm (conjTestFn (timeSpaceProd (timeBump1D hε) f)))
  rw [conjTestFn_timeSpaceProd_timeBump1D hε f]

/-! ### Section 3: Free Massive Scalar Sharp-Time Fock Operator -/

/-- Free massive scalar sharp-time (`t = 0`) operator on `BosonicFockDom m`. -/
def freeScalarEqualTimeFock {m : ℝ} (hm : 0 < m) (f : TestFn3D) :
    BosonicFockDom m →ₗ[ℂ] BosonicFockDom m :=
  bosonAnnihil m (negShellLp3D hm f) + bosonCreate m (posShellLp3D hm f)

private lemma createRaw_memLp_boson_et {m : ℝ} {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    MemLp (createRaw (onShellMeasure m) true ψ f) 2 (prodMeasure (onShellMeasure m) (n + 1)) := by
  have hterm (k : Fin (n + 1)) :
      MemLp (fun q : Fin (n + 1) → (Fin 3 → ℝ) => statSign true ^ k.val * ψ (q k) * f (q ∘ k.succAbove))
        2 (prodMeasure (onShellMeasure m) (n + 1)) := by
    have hprod : MemLp (fun p : (Fin 3 → ℝ) × (Fin n → (Fin 3 → ℝ)) => ψ p.1 * f p.2) 2
        ((onShellMeasure m).prod (prodMeasure (onShellMeasure m) n)) :=
      (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable ψ).comp_fst.mul (Lp.aestronglyMeasurable f).comp_snd)).mpr
        (((Lp.memLp ψ).norm.integrable_sq.mul_prod (Lp.memLp f).norm.integrable_sq).congr
          (ae_of_all _ fun p => by simp only [Pi.mul_apply, norm_mul, mul_pow]))
    exact (hprod.comp_measurePreserving (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k)).ae_eq
      (ae_of_all _ fun q => by change ψ (q k) * f (q ∘ k.succAbove) = _; simp [statSign])
  unfold createRaw; exact (memLp_finsetSum Finset.univ fun k _ => hterm k).const_mul _

lemma bosonCreate_add_psi {m : ℝ} (ψ₁ ψ₂ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonCreate m (ψ₁ + ψ₂) Φ = bosonCreate m ψ₁ Φ + bosonCreate m ψ₂ Φ := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    simp only [map_add, ih, createOp_single]
    have hsec : createSector (onShellMeasure m) true (ψ₁ + ψ₂) f =
        createSector (onShellMeasure m) true ψ₁ f + createSector (onShellMeasure m) true ψ₂ f := by
      apply Subtype.ext; apply Lp.ext
      have hqmp (k : Fin (n + 1)) : Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q k)
          (prodMeasure (onShellMeasure m) (n + 1)) (onShellMeasure m) :=
        (Measure.quasiMeasurePreserving_fst (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving
      have hraw (χ : Lp ℂ 2 (onShellMeasure m)) :
          (createSector (onShellMeasure m) true χ f).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
            createRaw (onShellMeasure m) true χ f.1 := (createRaw_memLp_boson_et χ f.1).coeFn_toLp
      filter_upwards [hraw (ψ₁ + ψ₂), hraw ψ₁, hraw ψ₂,
        Lp.coeFn_add (createSector (onShellMeasure m) true ψ₁ f).1 (createSector (onShellMeasure m) true ψ₂ f).1,
        ae_all_iff.mpr fun k : Fin (n + 1) => (hqmp k).ae_eq_comp (Lp.coeFn_add ψ₁ ψ₂)] with q h1 h2 h3 h4 h5
      rw [h1, Submodule.coe_add, h4, Pi.add_apply, h2, h3]; unfold createRaw
      simp only [Function.comp_apply, Pi.add_apply] at h5
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [h5 i]; ring
    rw [hsec, DFinsupp.single_add]; abel

lemma bosonCreate_smul_psi {m : ℝ} (c : ℂ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonCreate m (c • ψ) Φ = c • bosonCreate m ψ Φ := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    simp only [map_add, ih, createOp_single]
    have hsec : createSector (onShellMeasure m) true (c • ψ) f = c • createSector (onShellMeasure m) true ψ f := by
      apply Subtype.ext; apply Lp.ext
      have hqmp (k : Fin (n + 1)) : Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q k)
          (prodMeasure (onShellMeasure m) (n + 1)) (onShellMeasure m) :=
        (Measure.quasiMeasurePreserving_fst (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving
      have hraw (χ : Lp ℂ 2 (onShellMeasure m)) :
          (createSector (onShellMeasure m) true χ f).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
            createRaw (onShellMeasure m) true χ f.1 := (createRaw_memLp_boson_et χ f.1).coeFn_toLp
      filter_upwards [hraw (c • ψ), hraw ψ,
        Lp.coeFn_smul c (createSector (onShellMeasure m) true ψ f).1,
        ae_all_iff.mpr fun k : Fin (n + 1) => (hqmp k).ae_eq_comp (Lp.coeFn_smul c ψ)] with q h1 h2 h3 h4
      rw [h1, Submodule.coe_smul, h3, Pi.smul_apply, smul_eq_mul, h2]; unfold createRaw
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h4
      rw [mul_left_comm]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [h4 i]; ring
    rw [hsec, DFinsupp.single_smul]; exact DFinsupp.ext fun k => by simp [smul_add]

lemma bosonAnnihil_add_psi {m : ℝ} (ψ₁ ψ₂ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonAnnihil m (ψ₁ + ψ₂) Φ = bosonAnnihil m ψ₁ Φ + bosonAnnihil m ψ₂ Φ := by
  refine fockDomEmbed_injective m (ext_inner_left ℂ fun v => ?_)
  have hdense : Dense (Set.range (fockDomEmbed m)) := bosonicFockDomain_dense m
  have heq : ∀ u ∈ Set.range (fockDomEmbed m), ⟪u, fockDomEmbed m (bosonAnnihil m (ψ₁ + ψ₂) Φ)⟫_ℂ =
      ⟪u, fockDomEmbed m (bosonAnnihil m ψ₁ Φ + bosonAnnihil m ψ₂ Φ)⟫_ℂ := by
    rintro _ ⟨Ψ, rfl⟩
    rw [fockDomEmbed_inner, fockDomEmbed_inner, ← fockInner_createOp_left, bosonCreate_add_psi,
      fockInner_add_left, fockInner_createOp_left, fockInner_createOp_left, ← fockInner_add_right]
  exact congr_fun (Continuous.ext_on hdense (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) heq) v

lemma bosonAnnihil_smul_psi {m : ℝ} (c : ℂ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonAnnihil m (c • ψ) Φ = star c • bosonAnnihil m ψ Φ := by
  refine fockDomEmbed_injective m (ext_inner_left ℂ fun v => ?_)
  have hdense : Dense (Set.range (fockDomEmbed m)) := bosonicFockDomain_dense m
  have heq : ∀ u ∈ Set.range (fockDomEmbed m), ⟪u, fockDomEmbed m (bosonAnnihil m (c • ψ) Φ)⟫_ℂ =
      ⟪u, fockDomEmbed m (star c • bosonAnnihil m ψ Φ)⟫_ℂ := by
    rintro _ ⟨Ψ, rfl⟩
    rw [fockDomEmbed_inner, fockDomEmbed_inner, ← fockInner_createOp_left, bosonCreate_smul_psi,
      fockInner_smul_left, fockInner_createOp_left, fockInner_smul_right, Complex.star_def]
  exact congr_fun (Continuous.ext_on hdense (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) heq) v

/-- `ℂ`-linear sharp-time (`t = 0`) free massive scalar field operator on `bosonicFockDomain m`. -/
def freeScalarEqualTimeOp {m : ℝ} (hm : 0 < m) :
    TestFn3D →ₗ[ℂ] (bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m) where
  toFun f :=
    (fockDomEquiv m).toLinearMap.comp
      ((freeScalarEqualTimeFock hm f).comp (fockDomEquiv m).symm.toLinearMap)
  map_add' f₁ f₂ := LinearMap.ext fun ψ => Subtype.ext <| by
    have hneg : negShellLp3D hm (f₁ + f₂) = negShellLp3D hm f₁ + negShellLp3D hm f₂ := by
      have hc : conjTestFn3D (f₁ + f₂) = conjTestFn3D f₁ + conjTestFn3D f₂ := by ext y; simp
      change posShellLp3D hm (conjTestFn3D (f₁ + f₂)) = _
      rw [hc]; exact posShellLp3D_add hm (conjTestFn3D f₁) (conjTestFn3D f₂)
    have hF : freeScalarEqualTimeFock hm (f₁ + f₂) ((fockDomEquiv m).symm ψ) =
        freeScalarEqualTimeFock hm f₁ ((fockDomEquiv m).symm ψ) +
          freeScalarEqualTimeFock hm f₂ ((fockDomEquiv m).symm ψ) := by
      simp only [freeScalarEqualTimeFock, LinearMap.add_apply, posShellLp3D_add hm f₁ f₂, hneg,
        bosonAnnihil_add_psi, bosonCreate_add_psi]; abel
    exact (congr_arg (fockDomEmbed m) hF).trans (map_add (fockDomEmbed m) _ _)
  map_smul' c f := LinearMap.ext fun ψ => Subtype.ext <| by
    have hneg : negShellLp3D hm (c • f) = star c • negShellLp3D hm f := by
      have hc : conjTestFn3D (c • f) = star c • conjTestFn3D f := by ext y; simp
      change posShellLp3D hm (conjTestFn3D (c • f)) = _
      rw [hc]; exact posShellLp3D_smul hm (star c) (conjTestFn3D f)
    have hF : freeScalarEqualTimeFock hm (c • f) ((fockDomEquiv m).symm ψ) =
        c • freeScalarEqualTimeFock hm f ((fockDomEquiv m).symm ψ) := by
      simp only [freeScalarEqualTimeFock, LinearMap.add_apply, posShellLp3D_smul hm c f, hneg,
        bosonAnnihil_smul_psi, bosonCreate_smul_psi, star_star]
      exact DFinsupp.ext fun k => by simp [smul_add]
    exact (congr_arg (fockDomEmbed m) hF).trans (map_smul (fockDomEmbed m) c _)

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
