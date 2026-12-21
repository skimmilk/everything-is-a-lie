/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.PureWightmanSNAGTempering4D

/-!
# SNAG Derivation of the 4D Källén–Lehmann 2-Point Spectral Representation

Constructs matrix-valued forward-tube spectral data (`PureSpectralData ρ`) with real `SL(2, ℂ)`
covariance of the forward-tube Laplace kernel directly from `PureWightmanField4D` (via SNAG,
Schwartz continuity, and real Poincaré covariance — zero spectral-data axiom), for both `W_+`
(`spectralPlus`, `twoPoint_plus`) and `W_-` (`spectralMinus`, `twoPoint_minus`).
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric Function
open _root_.Complex hiding eta
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

/-- Matrix-valued momentum spectral data supported on `ClosedForwardCone`, with pointwise Hermitian
PSD density, Laplace tempering, and real `SL(2, ℂ)` covariance of the forward-tube Laplace kernel. -/
structure PureSpectralData {d : ℕ} (ρ : SpinorRep d) where
  ν : Measure Momentum
  sfinite : SFinite ν
  M : Momentum → Matrix (Fin d) (Fin d) ℂ
  support : ν ClosedForwardConeᶜ = 0
  meas : ∀ α β, Measurable (fun p => M p α β)
  posSemidef : ∀ p ∈ ClosedForwardCone, (M p).IsHermitian ∧ ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ (M p *ᵥ v)).re
  tempered : ∀ (α β : Fin d) (r : ℝ), 0 < r → Integrable (fun p : Momentum => Real.exp (-r * p 0) * ‖M p α β‖) ν
  laplace_real_covariant : ∀ (A : SL2C) {z : Fin 4 → ℂ}, z ∈ ForwardTube →
    (Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p (complexLorentzAct A (sl2cAdjInv A) z)) * M p α β ∂ν) =
      ρ.toRealRep A * (Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p z) * M p α β ∂ν) * (ρ.toRealRep A)ᴴ

/-- Forward-tube Laplace kernel attached to `PureSpectralData`. -/
def PureSpectralData.laplaceKernel {d : ℕ} {ρ : SpinorRep d} (S : PureSpectralData ρ) (z : Fin 4 → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p z) * S.M p α β ∂S.ν

private lemma measurePreserving_sl2Act_vol (A : SL2C) : MeasurePreserving (sl2ActCLE A) volume volume := by
  have hmeas : Measurable (sl2ActCLE A) := (sl2ActCLE A).continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  have hdet : LinearMap.det (sl2ActCLE A).toLinearEquiv.symm.toLinearMap = 1 := by
    have hmat : (sl2ActCLE A).toLinearEquiv.symm.toLinearMap = Matrix.toLin' (lorentzMat A⁻¹) :=
      LinearMap.ext fun y => (lorentzMat_mulVec_eq_sl2Act A⁻¹ y).symm
    rw [hmat, LinearMap.det_toLin', lorentzMat_det]
  rw [Measure.map_apply hmeas hs]
  change volume ((sl2ActCLE A).toLinearEquiv ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearEquiv, hdet]; simp

private lemma minkFourierPos_poincareRot (A : SL2C) (f : TestFn4D) (p : Momentum) :
    minkFourierPos (poincareTestAct (poincareRot A) f) p = minkFourierPos f (sl2Act A⁻¹ p) := by
  unfold minkFourierPos
  have hact (x : Momentum) : poincareTestAct (poincareRot A) f x = f (sl2Act A⁻¹ x) := by simp [poincareTestAct_apply, poincareRot]
  simp_rw [hact]
  have hcont : Continuous fun x : Momentum => f x * Complex.exp (I * (minkDot (sl2Act A⁻¹ p) x : ℂ)) :=
    f.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))
  have hchg := integral_map (μ := (volume : Measure Momentum)) (sl2ActCLE A⁻¹).continuous.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [(measurePreserving_sl2Act_vol A⁻¹).map_eq] at hchg; rw [hchg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only; congr 4; exact (minkowskiBilin_sl2Act A⁻¹ p x).symm

private lemma minkDotC_real_sl2c_pure (A : SL2C) (p : Momentum) (z : Fin 4 → ℂ) :
    minkDotC p (complexLorentzAct A (sl2cAdjInv A) z) = minkDotC (sl2Act A⁻¹ p) z := by
  have h1 (x : Momentum) : minkDot p (sl2Act A x) = minkDot (sl2Act A⁻¹ p) x := by
    have h := minkowskiBilin_sl2Act A⁻¹ p (sl2Act A x); rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one] at h; exact h.symm
  have hparts := complexLorentzAct_real_parts A z
  have hre := h1 (fun μ => (z μ).re); have him := h1 (fun μ => -(z μ).im)
  rw [← hparts.1] at hre; rw [← hparts.2] at him
  apply Complex.ext
  · simpa [minkDotC, minkDot] using hre
  · simp only [minkDotC, minkDot, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him ⊢; linarith

private lemma laplace_integrable_of_tempered {d : ℕ} {ν : Measure Momentum} {M : Momentum → Matrix (Fin d) (Fin d) ℂ}
    (hsupp : ν ClosedForwardConeᶜ = 0) (hmeas : ∀ α β, Measurable fun p => M p α β)
    (htemp : ∀ α β r, 0 < r → Integrable (fun p => Real.exp (-r * p 0) * ‖M p α β‖) ν)
    (α β : Fin d) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    Integrable (fun p : Momentum => Complex.exp (-I * minkDotC p z) * M p α β) ν := by
  set y : Momentum := fun μ => -(z μ).im; set c : ℝ := y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
  have h0 : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩
  have hc : 0 < c := (minkDot_nonneg_of_forwardCone h0 hz).2
  refine (htemp α β c hc).mono' ((by unfold minkDotC; fun_prop : Continuous fun p => Complex.exp (-I * minkDotC p z)).aestronglyMeasurable.mul
    (hmeas α β).aestronglyMeasurable) ?_
  filter_upwards [ae_iff.mpr hsupp] with p hp
  have hn : ‖Complex.exp (-I * minkDotC p z)‖ = Real.exp (-minkDot p y) := by
    rw [Complex.norm_exp]; congr 1
    simp only [minkDotC, minkDot, y, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [norm_mul, hn]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(minkDot_nonneg_of_forwardCone hp (show y ∈ OpenForwardCone from hz)).1])) (norm_nonneg _)

private lemma laplace_real_covariant_of_fourier {d : ℕ}
    {ν : Measure Momentum} {M : Momentum → Matrix (Fin d) (Fin d) ℂ}
    (hsupp : ν ClosedForwardConeᶜ = 0) (hmeas : ∀ α β, Measurable fun p => M p α β)
    (htemp : ∀ α β r, 0 < r → Integrable (fun p => Real.exp (-r * p 0) * ‖M p α β‖) ν)
    (A : SL2C) (B : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d)
    (hf1 : Integrable (fun p => ((‖minkFourierPos gaussChi0 (sl2Act A⁻¹ p)‖ ^ 2 : ℝ) : ℂ) * M p α β) ν)
    (hf2 : Integrable (fun q => ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * (B * M q * Bᴴ) α β) ν)
    (hfour : ∀ a : Momentum,
      (∫ p, Complex.exp (I * (minkDot (sl2Act A a) p : ℂ)) * ((‖minkFourierPos gaussChi0 (sl2Act A⁻¹ p)‖ ^ 2 : ℝ) : ℂ) * M p α β ∂ν) =
        ∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * (B * M q * Bᴴ) α β ∂ν)
    {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    (∫ p, Complex.exp (-I * minkDotC p (complexLorentzAct A (sl2cAdjInv A) z)) * M p α β ∂ν) =
      (B * (Matrix.of fun γ δ => ∫ q, Complex.exp (-I * minkDotC q z) * M q γ δ ∂ν) * Bᴴ) α β := by
  let w : Momentum → ℝ := fun q => ‖minkFourierPos gaussChi0 q‖ ^ 2
  have hw_c : Continuous w := (continuous_minkFourierPos gaussChi0).norm.pow 2
  have hw_inv_m : Measurable fun q : Momentum => (w q)⁻¹ := hw_c.measurable.inv
  let ν₁ := Measure.map (sl2Act A⁻¹) ν
  have hinv_act (q : Momentum) : sl2Act A (sl2Act A⁻¹ q) = q := by rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
  have hm_inv : Measurable (sl2Act A⁻¹) := (sl2ActCLE A⁻¹).continuous.measurable
  have hm_A : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
  have hmap_int {φ : Momentum → ℂ} (hφm : Measurable φ) (hφi : Integrable (fun p => φ (sl2Act A⁻¹ p)) ν) :
      Integrable φ ν₁ ∧ ∫ q, φ q ∂ν₁ = ∫ p, φ (sl2Act A⁻¹ p) ∂ν :=
    ⟨(integrable_map_measure hφm.aestronglyMeasurable hm_inv.aemeasurable).mpr hφi, integral_map hm_inv.aemeasurable hφm.aestronglyMeasurable⟩
  have hm_wM : Measurable fun q : Momentum => (w q : ℂ) * M (sl2Act A q) α β :=
    (Complex.continuous_ofReal.measurable.comp hw_c.measurable).mul ((hmeas α β).comp hm_A)
  have ⟨h1_int, _⟩ := hmap_int hm_wM
    (hf1.congr (ae_of_all _ fun p => by change ((‖minkFourierPos gaussChi0 (sl2Act A⁻¹ p)‖ ^ 2 : ℝ) : ℂ) * M p α β = (w (sl2Act A⁻¹ p) : ℂ) * M (sl2Act A (sl2Act A⁻¹ p)) α β; rw [hinv_act]))
  have hfour_map (a : Momentum) :
      (∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((w q : ℂ) * M (sl2Act A q) α β) ∂ν₁) =
        ∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((w q : ℂ) * (B * M q * Bᴴ) α β) ∂ν := by
    have he1 : Integrable (fun p => Complex.exp (I * (minkDot a (sl2Act A⁻¹ p) : ℂ)) * ((w (sl2Act A⁻¹ p) : ℂ) * M (sl2Act A (sl2Act A⁻¹ p)) α β)) ν := by
      have hm1 : Measurable fun p : Momentum => Complex.exp (I * (minkDot a (sl2Act A⁻¹ p) : ℂ)) * (((‖minkFourierPos gaussChi0 (sl2Act A⁻¹ p)‖ ^ 2 : ℝ) : ℂ) * M p α β) :=
        ((continuous_cexp_minkDot a).measurable.comp hm_inv).mul ((Complex.continuous_ofReal.measurable.comp (hw_c.measurable.comp hm_inv)).mul (hmeas α β))
      exact (hf1.norm.mono' hm1.aestronglyMeasurable
        (ae_of_all _ fun p => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])).congr
        (ae_of_all _ fun p => by change _ = Complex.exp (I * (minkDot a (sl2Act A⁻¹ p) : ℂ)) * ((w (sl2Act A⁻¹ p) : ℂ) * M (sl2Act A (sl2Act A⁻¹ p)) α β); rw [hinv_act])
    have hm_a : Measurable fun q : Momentum => Complex.exp (I * (minkDot a q : ℂ)) * ((w q : ℂ) * M (sl2Act A q) α β) :=
      (continuous_cexp_minkDot a).measurable.mul hm_wM
    rw [(hmap_int hm_a he1).2]
    refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans ((hfour a).trans (integral_congr_ae (ae_of_all _ fun _ => by ring)))
    rw [hinv_act, show minkDot a (sl2Act A⁻¹ p) = minkDot (sl2Act A a) p by
      have := minkowskiBilin_sl2Act A a (sl2Act A⁻¹ p); rw [hinv_act] at this; exact this.symm]; ring
  let g : Momentum → ℂ := fun q => Complex.exp (-I * minkDotC q z) * (((w q)⁻¹ : ℝ) : ℂ)
  have hg_m : Measurable g := (by unfold minkDotC; fun_prop : Continuous fun q => Complex.exp (-I * minkDotC q z)).measurable.mul (Complex.continuous_ofReal.measurable.comp hw_inv_m)
  have hg_cancel (q : Momentum) : g q * (w q : ℂ) = Complex.exp (-I * minkDotC q z) := by
    dsimp [g]; rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos (norm_minkFourierPos_gaussChi0_pos q) 2).ne', Complex.ofReal_one, mul_one]
  have hlap_A := laplace_integrable_of_tempered hsupp hmeas htemp α β (forwardTube_real_sl2c_invariant A hz)
  have hlap_comp : Integrable (fun p => g (sl2Act A⁻¹ p) * ((w (sl2Act A⁻¹ p) : ℂ) * M (sl2Act A (sl2Act A⁻¹ p)) α β)) ν :=
    hlap_A.congr (ae_of_all _ fun p => by dsimp only; rw [← mul_assoc, hg_cancel, hinv_act, minkDotC_real_sl2c_pure])
  have hm_g : Measurable fun q : Momentum => g q * ((w q : ℂ) * M (sl2Act A q) α β) := hg_m.mul hm_wM
  have ⟨hg1, hmap1⟩ := hmap_int hm_g hlap_comp
  have hg2 : Integrable (fun q => g q * ((w q : ℂ) * (B * M q * Bᴴ) α β)) ν :=
    (integrable_finsetSum Finset.univ fun γ _ => integrable_finsetSum Finset.univ fun δ _ =>
      ((laplace_integrable_of_tempered hsupp hmeas htemp γ δ hz).const_mul (B α γ)).mul_const (Bᴴ δ β)).congr
      (ae_of_all _ fun q => by
        dsimp only; rw [← mul_assoc, hg_cancel]; simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hres := complex_measure_eq_of_minkFourier_eq h1_int hf2 hfour_map hg_m hg1 hg2
  have hL : (∫ p, Complex.exp (-I * minkDotC p (complexLorentzAct A (sl2cAdjInv A) z)) * M p α β ∂ν) =
      ∫ q, g q * ((w q : ℂ) * M (sl2Act A q) α β) ∂ν₁ := by
    rw [hmap1]; exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [← mul_assoc, hg_cancel, hinv_act, minkDotC_real_sl2c_pure])
  rw [hL, hres]
  have hR : (∫ q, g q * ((w q : ℂ) * (B * M q * Bᴴ) α β) ∂ν) =
      ∑ γ : Fin d, ∑ δ : Fin d, B α γ * (∫ q, Complex.exp (-I * minkDotC q z) * M q γ δ ∂ν) * Bᴴ δ β := by
    have h1 : (∫ q, g q * ((w q : ℂ) * (B * M q * Bᴴ) α β) ∂ν) =
        ∫ q, ∑ γ : Fin d, ∑ δ : Fin d, B α γ * (Complex.exp (-I * minkDotC q z) * M q γ δ) * Bᴴ δ β ∂ν :=
      integral_congr_ae (ae_of_all _ fun q => by
        dsimp only; rw [← mul_assoc, hg_cancel]; simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [h1, integral_finsetSum Finset.univ fun γ _ => integrable_finsetSum Finset.univ fun δ _ =>
      ((laplace_integrable_of_tempered hsupp hmeas htemp γ δ hz).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [integral_finsetSum Finset.univ fun δ _ => ((laplace_integrable_of_tempered hsupp hmeas htemp γ δ hz).const_mul _).mul_const _]
    exact Finset.sum_congr rfl fun δ _ => by rw [integral_mul_const, integral_const_mul]
  rw [hR]; simp [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma snag_laplace_covariant_general {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hspec : (snagCovariantMomentumPVM U hU).E ClosedForwardCone = 1)
    (T : Fin d → TestFn4D →ₗ[ℂ] H) (hT_cont : ∀ α, Continuous (T α))
    (hT_trans : ∀ α a f, U (poincareTrans a) (T α f) = T α (poincareTestAct (poincareTrans a) f))
    (A : SL2C) (C : Matrix (Fin d) (Fin d) ℂ)
    (hcov : ∀ γ : Fin d, U (poincareRot A⁻¹) (T γ (poincareTestAct (poincareRot A) gaussChi0)) = ∑ δ : Fin d, C γ δ • T δ gaussChi0)
    {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    (Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p (complexLorentzAct A (sl2cAdjInv A) z)) *
        snagDensity U hU (fun γ => T γ gaussChi0) p α β ∂snagTemperedMeasure U hU (fun γ => T γ gaussChi0)) =
      C.map star * (Matrix.of fun γ δ => ∫ q : Momentum, Complex.exp (-I * minkDotC q z) *
        snagDensity U hU (fun γ => T γ gaussChi0) q γ δ ∂snagTemperedMeasure U hU (fun γ => T γ gaussChi0)) * Cᵀ := by
  let ψ := fun γ => T γ gaussChi0; let ν := snagTemperedMeasure U hU ψ; let M := snagDensity U hU ψ
  let hA := poincareTestAct (poincareRot A) gaussChi0
  have htp := snag_twoPoint_inner U hU T hT_cont hT_trans
  have hsupp := snagTemperedMeasure_support U hU hspec ψ; have hmeas := snagDensity_measurable U hU ψ
  have htemp : ∀ γ δ r, 0 < r → Integrable (fun p => Real.exp (-r * p 0) * ‖M p γ δ‖) ν :=
    fun γ δ _ hr => snag_tempered U hU hspec T hT_cont hT_trans γ δ hr
  ext α β
  have hint1 : Integrable (fun p => ((‖minkFourierPos gaussChi0 (sl2Act A⁻¹ p)‖ ^ 2 : ℝ) : ℂ) * M p α β) ν :=
    (htp α β hA hA 0).1.congr (ae_of_all _ fun p => by dsimp only; rw [minkFourierPos_poincareRot, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow])
  have hint2 : Integrable (fun q => ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * (C.map star * M q * Cᵀ) α β) ν :=
    (integrable_finsetSum Finset.univ fun γ _ => integrable_finsetSum Finset.univ fun δ _ =>
      (((htp γ δ gaussChi0 gaussChi0 0).1).const_mul (star (C α γ))).mul_const (C β δ)).congr
      (ae_of_all _ fun q => by
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
          Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hfour (a : Momentum) :
      (∫ p, Complex.exp (I * (minkDot (sl2Act A a) p : ℂ)) * ((‖minkFourierPos gaussChi0 (sl2Act A⁻¹ p)‖ ^ 2 : ℝ) : ℂ) * M p α β ∂ν) =
        ∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * (C.map star * M q * Cᵀ) α β ∂ν := by
    have hL : ⟪U (poincareRot A⁻¹) (T α hA), U (poincareTrans a) (U (poincareRot A⁻¹) (T β hA))⟫_ℂ =
        ∫ p, Complex.exp (I * (minkDot (sl2Act A a) p : ℂ)) * ((‖minkFourierPos gaussChi0 (sl2Act A⁻¹ p)‖ ^ 2 : ℝ) : ℂ) * M p α β ∂ν := by
      have hconj : poincareRot A * poincareTrans a * poincareRot A⁻¹ = poincareTrans (sl2Act A a) := by
        have h := poincare_conj_trans (poincareRot A) a; rwa [poincareRot_inv] at h
      rw [unitary_mul_apply, unitary_inner_inv_mul, poincareRot_inv, inv_inv, ← mul_assoc, hconj, (htp α β hA hA (sl2Act A a)).2]
      exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [minkFourierPos_poincareRot, mul_assoc (Complex.exp _), Complex.star_def, Complex.conj_mul', Complex.ofReal_pow])
    have hR : ⟪U (poincareRot A⁻¹) (T α hA), U (poincareTrans a) (U (poincareRot A⁻¹) (T β hA))⟫_ℂ =
        ∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * (C.map star * M q * Cᵀ) α β ∂ν := by
      rw [hcov α, hcov β, map_sum, sum_inner]
      have hterm (γ : Fin d) : ⟪C α γ • T γ gaussChi0, ∑ δ : Fin d, U (poincareTrans a) (C β δ • T δ gaussChi0)⟫_ℂ =
          ∑ δ : Fin d, star (C α γ) * (∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ ∂ν) * C β δ := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun δ _ => ?_
        rw [map_smul, inner_smul_left, inner_smul_right, (htp γ δ gaussChi0 gaussChi0 a).2, ← Complex.star_def]
        have hsq : (∫ q, Complex.exp (I * (minkDot a q : ℂ)) * star (minkFourierPos gaussChi0 q) * minkFourierPos gaussChi0 q * M q γ δ ∂ν) =
            ∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ ∂ν :=
          integral_congr_ae (ae_of_all _ fun q => by dsimp only; rw [mul_assoc (Complex.exp _), Complex.star_def, Complex.conj_mul', Complex.ofReal_pow])
        rw [hsq]; ring
      simp_rw [hterm]
      have hint_gd (γ δ : Fin d) : Integrable (fun q => star (C α γ) * (Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ) * C β δ) ν := by
        have hm_b : Measurable fun q : Momentum => Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ :=
          ((continuous_cexp_minkDot a).measurable.mul (Complex.continuous_ofReal.measurable.comp ((continuous_minkFourierPos gaussChi0).norm.pow 2).measurable)).mul (hmeas γ δ)
        have hbase : Integrable (fun q => Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ) ν :=
          (htp γ δ gaussChi0 gaussChi0 0).1.norm.mono' hm_b.aestronglyMeasurable
            (ae_of_all _ fun q => by
              change ‖Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ‖ ≤
                ‖star (minkFourierPos gaussChi0 q) * minkFourierPos gaussChi0 q * M q γ δ‖
              rw [norm_mul, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.star_def, Complex.norm_conj, sq])
        exact (hbase.const_mul _).mul_const _
      rw [show (∑ γ : Fin d, ∑ δ : Fin d, star (C α γ) * (∫ q, Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ ∂ν) * C β δ) =
          ∫ q, ∑ γ : Fin d, ∑ δ : Fin d, star (C α γ) * (Complex.exp (I * (minkDot a q : ℂ)) * ((‖minkFourierPos gaussChi0 q‖ ^ 2 : ℝ) : ℂ) * M q γ δ) * C β δ ∂ν by
        rw [integral_finsetSum Finset.univ fun γ _ => integrable_finsetSum Finset.univ fun δ _ => hint_gd γ δ]
        exact Finset.sum_congr rfl fun γ _ => by rw [integral_finsetSum Finset.univ fun δ _ => hint_gd γ δ]; exact Finset.sum_congr rfl fun δ _ => by rw [integral_mul_const, integral_const_mul]]
      exact integral_congr_ae (ae_of_all _ fun q => by
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    exact hL.symm.trans hR
  have hCH : (C.map star)ᴴ = Cᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hres := laplace_real_covariant_of_fourier hsupp hmeas htemp A (C.map star) α β hint1 (by rw [hCH]; exact hint2) (fun a => by rw [hCH]; exact hfour a) hz
  rwa [hCH] at hres

private lemma poincareTestAct_rot_inv_cancel (A : SL2C) (f : TestFn4D) :
    poincareTestAct (poincareRot A⁻¹) (poincareTestAct (poincareRot A) f) = f := by
  ext x; simp only [poincareTestAct_apply, poincareRot, sub_zero, inv_inv, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]

private theorem PureWightmanField4D.spectralPlus_cov {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H)
    (A : SL2C) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    (Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p (complexLorentzAct A (sl2cAdjInv A) z)) *
        snagDensity F.U F.U_trans_cont (fun α => F.fieldAdjVacLM α gaussChi0) p α β ∂snagTemperedMeasure F.U F.U_trans_cont (fun α => F.fieldAdjVacLM α gaussChi0)) =
      ρ.toRealRep A * (Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p z) *
        snagDensity F.U F.U_trans_cont (fun α => F.fieldAdjVacLM α gaussChi0) p α β ∂snagTemperedMeasure F.U F.U_trans_cont (fun α => F.fieldAdjVacLM α gaussChi0)) * (ρ.toRealRep A)ᴴ := by
  have hcov (γ : Fin d) : F.U (poincareRot A⁻¹) (F.fieldAdjVacLM γ (poincareTestAct (poincareRot A) gaussChi0)) =
      ∑ δ : Fin d, (ρ.toRealRep A).map star γ δ • F.fieldAdjVacLM δ gaussChi0 := by
    change F.U (poincareRot A⁻¹) (F.fieldAdj γ (poincareTestAct (poincareRot A) gaussChi0) ⟨F.Ω, F.Ω_mem_domain⟩ : H) = _
    rw [F.fieldAdj_poincare_covariant (poincareRot A⁻¹) γ _ ⟨F.Ω, F.Ω_mem_domain⟩, poincareTestAct_rot_inv_cancel]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hrot : (poincareRot A⁻¹).rot⁻¹ = A := inv_inv A
    rw [hrot]; exact congr_arg (fun x => _ • (F.fieldAdj δ gaussChi0 x : H)) (Subtype.ext (F.Ω_inv _))
  have h := snag_laplace_covariant_general F.U F.U_trans_cont F.spectral_condition F.fieldAdjVacLM F.fieldAdj_vac_continuous F.fieldAdjVacLM_trans A ((ρ.toRealRep A).map star) hcov hz
  have h1 : ((ρ.toRealRep A).map star).map star = ρ.toRealRep A := by ext i j; simp
  have h2 : ((ρ.toRealRep A).map star)ᵀ = (ρ.toRealRep A)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h1, h2] at h; exact h

/-- Positive-frequency (`W_+`) SNAG spectral data derived directly from `PureWightmanField4D`. -/
def PureWightmanField4D.spectralPlus {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) : PureSpectralData ρ where
  ν := snagTemperedMeasure F.U F.U_trans_cont (fun α => F.fieldAdjVacLM α gaussChi0)
  sfinite := by have := snagTemperedMeasure_sigmaFinite F.U F.U_trans_cont (fun α => F.fieldAdjVacLM α gaussChi0); infer_instance
  M := snagDensity F.U F.U_trans_cont (fun α => F.fieldAdjVacLM α gaussChi0)
  support := snagTemperedMeasure_support F.U F.U_trans_cont F.spectral_condition _
  meas := snagDensity_measurable F.U F.U_trans_cont _
  posSemidef p _ := ⟨(snagDensity_props F.U F.U_trans_cont _ p).1, (snagDensity_props F.U F.U_trans_cont _ p).2.2⟩
  tempered α β _ hr := snag_tempered F.U F.U_trans_cont F.spectral_condition F.fieldAdjVacLM F.fieldAdj_vac_continuous F.fieldAdjVacLM_trans α β hr
  laplace_real_covariant A _ hz := F.spectralPlus_cov A hz

private theorem PureWightmanField4D.spectralMinus_posSemidef {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) (p : Momentum) :
    let M₀ := snagDensity F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0) p
    M₀ᵀ.IsHermitian ∧ ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ (M₀ᵀ *ᵥ v)).re := by
  dsimp only
  set M₀ := snagDensity F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0) p
  have ⟨hH, _, hpsd⟩ := snagDensity_props F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0) p
  refine ⟨Matrix.ext fun α β => by
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congr_fun (congr_fun hH.eq β) α, fun v => ?_⟩
  have h1 := hpsd (star v)
  have heq : star (star v) ⬝ᵥ (M₀ *ᵥ star v) = star (star v ⬝ᵥ (M₀ᵀ *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, star_sum, star_mul, Pi.star_apply, star_star]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hHαβ : star (M₀ β α) = M₀ α β := congr_fun (congr_fun hH.eq α) β
    rw [hHαβ]; ring
  rw [heq, Complex.star_def, Complex.conj_re] at h1; exact h1

private theorem PureWightmanField4D.spectralMinus_cov {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H)
    (A : SL2C) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    (Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p (complexLorentzAct A (sl2cAdjInv A) z)) *
        (snagDensity F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0) p)ᵀ α β ∂snagTemperedMeasure F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0)) =
      ρ.toRealRep A * (Matrix.of fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p z) *
        (snagDensity F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0) p)ᵀ α β ∂snagTemperedMeasure F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0)) * (ρ.toRealRep A)ᴴ := by
  have hcov (γ : Fin d) : F.U (poincareRot A⁻¹) (F.fieldVacLM γ (poincareTestAct (poincareRot A) gaussChi0)) =
      ∑ δ : Fin d, ρ.toRealRep A γ δ • F.fieldVacLM δ gaussChi0 := by
    change F.U (poincareRot A⁻¹) (F.field γ (poincareTestAct (poincareRot A) gaussChi0) ⟨F.Ω, F.Ω_mem_domain⟩ : H) = _
    rw [F.poincare_covariant (poincareRot A⁻¹) γ _ ⟨F.Ω, F.Ω_mem_domain⟩, poincareTestAct_rot_inv_cancel]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hrot : (poincareRot A⁻¹).rot⁻¹ = A := inv_inv A
    rw [hrot]; exact congr_arg (fun x => _ • (F.field δ gaussChi0 x : H)) (Subtype.ext (F.Ω_inv _))
  have h := congr_arg Matrix.transpose (snag_laplace_covariant_general F.U F.U_trans_cont F.spectral_condition F.fieldVacLM F.field_vac_continuous F.fieldVacLM_trans A (ρ.toRealRep A) hcov hz)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h
  have h2 : ((ρ.toRealRep A).map star)ᵀ = (ρ.toRealRep A)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h2, ← Matrix.mul_assoc] at h
  exact h

/-- Negative-frequency (`W_-`) SNAG spectral data derived directly from `PureWightmanField4D`
(with matrix transpose aligning covariance with `ρ.toRealRep A * W_- * (ρ.toRealRep A)ᴴ`). -/
def PureWightmanField4D.spectralMinus {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) : PureSpectralData ρ where
  ν := snagTemperedMeasure F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0)
  sfinite := by have := snagTemperedMeasure_sigmaFinite F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0); infer_instance
  M := fun p => (snagDensity F.U F.U_trans_cont (fun α => F.fieldVacLM α gaussChi0) p)ᵀ
  support := snagTemperedMeasure_support F.U F.U_trans_cont F.spectral_condition _
  meas α β := snagDensity_measurable F.U F.U_trans_cont _ β α
  posSemidef p _ := F.spectralMinus_posSemidef p
  tempered α β _ hr := snag_tempered F.U F.U_trans_cont F.spectral_condition F.fieldVacLM F.field_vac_continuous F.fieldVacLM_trans β α hr
  laplace_real_covariant A _ hz := F.spectralMinus_cov A hz

/-- Exact `W_+` 2-point momentum representation derived directly from `PureWightmanField4D`. -/
theorem PureWightmanField4D.twoPoint_plus {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) (α β : Fin d) (f g : TestFn4D) :
    Integrable (fun p : Momentum => minkFourierNeg f p * minkFourierPos g p * F.spectralPlus.M p α β) F.spectralPlus.ν ∧
    ⟪(F.fieldAdj α (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ : H), (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * F.spectralPlus.M p α β ∂F.spectralPlus.ν := by
  have ⟨hi, heq⟩ := snag_twoPoint_inner F.U F.U_trans_cont F.fieldAdjVacLM F.fieldAdj_vac_continuous F.fieldAdjVacLM_trans α β (conjTestFn f) g 0
  have hst (p : Momentum) : star (minkFourierPos (conjTestFn f) p) = minkFourierNeg f p := by
    rw [minkFourierPos, minkFourierNeg, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [conjTestFn_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply, neg_mul])
  refine ⟨hi.congr (ae_of_all _ fun p => by dsimp only [PureWightmanField4D.spectralPlus]; rw [hst]), ?_⟩
  rw [poincareTrans_zero, map_one] at heq
  exact heq.trans (integral_congr_ae (ae_of_all _ fun p => by dsimp only [PureWightmanField4D.spectralPlus]; rw [minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hst]))

/-- Exact `W_-` 2-point momentum representation derived directly from `PureWightmanField4D`. -/
theorem PureWightmanField4D.twoPoint_minus {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) (α β : Fin d) (f g : TestFn4D) :
    Integrable (fun p : Momentum => minkFourierPos f p * minkFourierNeg g p * F.spectralMinus.M p α β) F.spectralMinus.ν ∧
    ⟪(F.field β (conjTestFn g) ⟨F.Ω, F.Ω_mem_domain⟩ : H), (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierPos f p * minkFourierNeg g p * F.spectralMinus.M p α β ∂F.spectralMinus.ν := by
  have ⟨hi, heq⟩ := snag_twoPoint_inner F.U F.U_trans_cont F.fieldVacLM F.field_vac_continuous F.fieldVacLM_trans β α (conjTestFn g) f 0
  have hst (p : Momentum) : star (minkFourierPos (conjTestFn g) p) = minkFourierNeg g p := by
    rw [minkFourierPos, minkFourierNeg, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [conjTestFn_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply, neg_mul])
  refine ⟨hi.congr (ae_of_all _ fun p => by dsimp only [PureWightmanField4D.spectralMinus]; rw [hst]; simp [mul_comm]), ?_⟩
  rw [poincareTrans_zero, map_one] at heq
  exact heq.trans (integral_congr_ae (ae_of_all _ fun p => by
    dsimp only [PureWightmanField4D.spectralMinus]
    rw [minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hst, Matrix.transpose_apply]; ring))

end
end EverythingIsALie.Spacetime.Wightman
