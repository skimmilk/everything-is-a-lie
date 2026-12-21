/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.BargmannHallWightman2Pt

/-!
# Real-Covariant Källén–Lehmann Spectral Measures and Boundary-Value Pairing

1. Concrete `IsHolomorphicSpinorRep` instances for scalar, left/right Weyl, Dirac, 4-vector,
   tensor products, and all `generalSpinorRep n₁ n₂`.
2. Forward-tube holomorphy (`laplaceKernel_differentiableOn_forwardTube`), real `SL(2, ℂ)`
   covariance (`laplaceKernel_real_covariant`), and derivation of `KallenLehmannTwoPoint`
   (`kallenLehmannTwoPoint_of_realSpectral`) from real-covariant positive-semidefinite spectral
   measures with zero extended-tube or complex-covariance axioms.
3. Spacelike boundary-value pairing (`bhw_boundary_pairing_plus`, `bhw_boundary_pairing_minus`)
   equating momentum-space Källén–Lehmann pairings to spacetime integrals against `bhwExtend2Pt`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Concrete Holomorphic Spinor Representations -/

private lemma diff_prod_fst_apply (k : Fin 4) : Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => p.1 k) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))).differentiable
private lemma diff_prod_snd_apply (k : Fin 4) : Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => p.2 k) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))).differentiable

lemma isHolomorphicSpinorRep_scalar : IsHolomorphicSpinorRep scalarSpinorRep :=
  ⟨fun _ _ => 1, fun _ _ => differentiable_const _, fun _ _ => rfl⟩
lemma isHolomorphicSpinorRep_weylLeft : IsHolomorphicSpinorRep weylLeftSpinorRep :=
  ⟨fun a _ => mat2OfVec a, fun i j => by fin_cases i <;> fin_cases j <;> exact diff_prod_fst_apply _, fun A _ => (mat2OfVec_vecOfMat2 A.1).symm⟩
lemma isHolomorphicSpinorRep_weylRight : IsHolomorphicSpinorRep weylRightSpinorRep :=
  ⟨fun _ b => mat2OfVec b, fun i j => by fin_cases i <;> fin_cases j <;> exact diff_prod_snd_apply _, fun _ B => (mat2OfVec_vecOfMat2 B.1).symm⟩
lemma isHolomorphicSpinorRep_dirac : IsHolomorphicSpinorRep diracSpinorRep4D :=
  ⟨fun a b => block4 (mat2OfVec a) 0 0 (mat2OfVec b),
    fun i j => by fin_cases i <;> fin_cases j <;> simp only [block4, mat2OfVec, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] <;>
      first | exact differentiable_const _ | exact diff_prod_fst_apply _ | exact diff_prod_snd_apply _,
    fun A B => by dsimp only; change block4 A.1 0 0 B.1 = _; rw [mat2OfVec_vecOfMat2, mat2OfVec_vecOfMat2]⟩
lemma isHolomorphicSpinorRep_vector : IsHolomorphicSpinorRep vectorSpinorRep := by
  refine ⟨fun a b μ ν => unhermC (mat2OfVec a * hermMatC (Pi.single ν 1) * mat2OfVec (vecAdjugate b)) μ, fun μ ν => ?_, fun A B => ?_⟩
  · have h1 (i j : Fin 2) : Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => mat2OfVec p.1 i j) := by
      fin_cases i <;> fin_cases j <;> exact diff_prod_fst_apply _
    have h2 (i j : Fin 2) : Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => mat2OfVec (vecAdjugate p.2) i j) := by
      fin_cases i <;> fin_cases j <;> first | exact diff_prod_snd_apply _ | exact (diff_prod_snd_apply _).neg
    exact differentiableOn_univ.mp ((differentiableOn_pi.mp (diffOn_unhermC fun i j => by
      simp only [Matrix.mul_apply]; exact DifferentiableOn.fun_sum fun k _ =>
        (DifferentiableOn.fun_sum fun l _ => (h1 i l).differentiableOn.mul (differentiableOn_const _)).mul (h2 k j).differentiableOn)) μ)
  · ext μ ν; simp only [vectorSpinorRep, MonoidHom.coe_mk, OneHom.coe_mk, complexLorentzMat, complexLorentzAct]
    rw [vecAdjugate_eq_inv, mat2OfVec_vecOfMat2, mat2OfVec_vecOfMat2]
lemma isHolomorphicSpinorRep_tensorProd {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (h₁ : IsHolomorphicSpinorRep ρ₁) (h₂ : IsHolomorphicSpinorRep ρ₂) : IsHolomorphicSpinorRep (ρ₁.tensorProd ρ₂) := by
  rcases h₁ with ⟨F₁, hF₁, heq₁⟩; rcases h₂ with ⟨F₂, hF₂, heq₂⟩
  exact ⟨fun a b i j => F₁ a b (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      F₂ a b (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
    fun i j => (hF₁ _ _).mul (hF₂ _ _), fun A B => by ext i j; change ρ₁.holoRep (A, B) _ _ * ρ₂.holoRep (A, B) _ _ = _; rw [heq₁, heq₂]⟩
lemma isHolomorphicSpinorRep_spinorPowerLeft : ∀ n : ℕ, IsHolomorphicSpinorRep (spinorPowerLeft n)
  | 0 => isHolomorphicSpinorRep_scalar
  | n + 1 => isHolomorphicSpinorRep_tensorProd (isHolomorphicSpinorRep_spinorPowerLeft n) isHolomorphicSpinorRep_weylLeft
lemma isHolomorphicSpinorRep_spinorPowerRight : ∀ n : ℕ, IsHolomorphicSpinorRep (spinorPowerRight n)
  | 0 => isHolomorphicSpinorRep_scalar
  | n + 1 => isHolomorphicSpinorRep_tensorProd (isHolomorphicSpinorRep_spinorPowerRight n) isHolomorphicSpinorRep_weylRight
theorem isHolomorphicSpinorRep_general (n₁ n₂ : ℕ) : IsHolomorphicSpinorRep (generalSpinorRep n₁ n₂) :=
  isHolomorphicSpinorRep_tensorProd (isHolomorphicSpinorRep_spinorPowerLeft n₁) (isHolomorphicSpinorRep_spinorPowerRight n₂)

/-! ### Section 2: Real-Covariant Källén–Lehmann Spectral Measures -/

/-- A positive-semidefinite, real-`SL(2, ℂ)`-covariant, Laplace-tempered spectral measure `(ν, M)`
supported on `ClosedForwardCone` — with ZERO extended-tube or complex-covariance hypotheses. -/
structure RealKallenLehmannSpectral {d : ℕ} (ρ : SpinorRep d) where
  ν : Measure Momentum
  sfinite : SFinite ν
  M : Momentum → Matrix (Fin d) (Fin d) ℂ
  support : ν ClosedForwardConeᶜ = 0
  meas : ∀ α β, Measurable (fun p => M p α β)
  lorentz_inv_measure : ∀ A : SL2C, Measure.map (sl2Act A) ν = ν
  posSemidef : ∀ p ∈ ClosedForwardCone,
    (M p).IsHermitian ∧ ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ (M p *ᵥ v)).re
  real_covariant : ∀ (A : SL2C) {p : Momentum}, p ∈ ClosedForwardCone →
    ρ.toRealRep A * M p * (ρ.toRealRep A)ᴴ = M (sl2Act A p)
  tempered : ∀ (α β : Fin d) (r : ℝ), 0 < r →
    Integrable (fun p : Momentum => Real.exp (-r * p 0) * ‖M p α β‖) ν

namespace RealKallenLehmannSpectral
variable {d : ℕ} {ρ : SpinorRep d} (S : RealKallenLehmannSpectral ρ)

def laplaceKernel (z : Fin 4 → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun α β => ∫ p : Momentum, Complex.exp (-I * minkDotC p z) * S.M p α β ∂S.ν

def diagMeasure (α : Fin d) : Measure Momentum :=
  S.ν.withDensity (fun p => ENNReal.ofReal (S.M p α α).re)

lemma ae_mem_closedForwardCone : ∀ᵐ p ∂S.ν, p ∈ ClosedForwardCone := by rw [ae_iff]; exact S.support

lemma diag_nonneg_and_im_zero {p : Momentum} (hp : p ∈ ClosedForwardCone) (α : Fin d) :
    0 ≤ (S.M p α α).re ∧ (S.M p α α).im = 0 := by
  have ⟨hH, hpsd⟩ := S.posSemidef p hp
  have h1 := hpsd (Pi.single α 1); rw [show star (Pi.single α (1 : ℂ)) ⬝ᵥ (S.M p *ᵥ Pi.single α 1) = S.M p α α by simp [Matrix.mulVec_single]] at h1
  have h2 := congr_arg Complex.im (congr_fun (congr_fun hH.eq α) α)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h2; exact ⟨h1, by linarith⟩

lemma diagMeasure_support (α : Fin d) : S.diagMeasure α ClosedForwardConeᶜ = 0 := by
  rw [diagMeasure, withDensity_apply _ closedForwardCone_measurable.compl, Measure.restrict_eq_zero.mpr S.support]; simp

lemma diagMeasure_tempered (α : Fin d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : Momentum => Real.exp (-r * p 0)) (S.diagMeasure α) := by
  have hmeas : Measurable (fun p => ENNReal.ofReal (S.M p α α).re) :=
    (Complex.continuous_re.measurable.comp (S.meas α α)).ennreal_ofReal
  refine (integrable_withDensity_iff_integrable_smul₀' hmeas.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr ?_
  refine (S.tempered α α r hr).mono' ((hmeas.ennreal_toReal.aestronglyMeasurable).smul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable) ?_
  filter_upwards [S.ae_mem_closedForwardCone] with p hp
  have hnn := (S.diag_nonneg_and_im_zero hp α).1
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) (Real.exp_pos _).le

lemma laplaceKernel_diag_pureImagTime (α : Fin d) {r : ℝ} (hr : 0 < r) :
    S.laplaceKernel (pureImagTime r) α α = ((∫ p : Momentum, Real.exp (-r * p 0) ∂(S.diagMeasure α) : ℝ) : ℂ) := by
  have hmeas : Measurable (fun p => ENNReal.ofReal (S.M p α α).re) :=
    (Complex.continuous_re.measurable.comp (S.meas α α)).ennreal_ofReal
  have hintR : Integrable (fun p : Momentum => Real.exp (-r * p 0) * (S.M p α α).re) S.ν :=
    (S.tempered α α r hr).mono' ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable.mul
      (Complex.continuous_re.measurable.comp (S.meas α α)).aestronglyMeasurable) (ae_of_all _ fun p => by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le)
  have h1 : S.laplaceKernel (pureImagTime r) α α =
      ∫ p : Momentum, Complex.ofRealCLM (Real.exp (-r * p 0) * (S.M p α α).re) ∂S.ν := by
    refine integral_congr_ae ?_; filter_upwards [S.ae_mem_closedForwardCone] with p hp
    rw [minkDotC_pureImagTime, ← Complex.ofReal_exp]; change _ = ((_ * _ : ℝ) : ℂ); rw [Complex.ofReal_mul]
    exact congr_arg₂ (· * ·) (by congr 2; ring) (Complex.ext rfl (by simp [(S.diag_nonneg_and_im_zero hp α).2]))
  rw [h1, Complex.ofRealCLM.integral_comp_comm hintR]
  change ((∫ p : Momentum, Real.exp (-r * p 0) * (S.M p α α).re ∂S.ν : ℝ) : ℂ) = _
  congr 1; rw [diagMeasure, integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_; filter_upwards [S.ae_mem_closedForwardCone] with p hp
  rw [smul_eq_mul, ENNReal.toReal_ofReal (S.diag_nonneg_and_im_zero hp α).1, mul_comm]

lemma norm_exp_neg_I_minkDotC (p : Momentum) (z : Fin 4 → ℂ) :
    ‖Complex.exp (-I * minkDotC p z)‖ = Real.exp (-minkDot p (fun μ => -(z μ).im)) := by
  rw [Complex.norm_exp]; congr 1
  simp only [minkDotC, minkDot, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma zero_mem_closedForwardCone : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩

lemma laplaceKernel_integrable (α β : Fin d) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    Integrable (fun p : Momentum => Complex.exp (-I * minkDotC p z) * S.M p α β) S.ν := by
  set y : Momentum := fun μ => -(z μ).im; set c : ℝ := y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
  have hc : 0 < c := (minkDot_nonneg_of_forwardCone zero_mem_closedForwardCone hz).2
  have hcont : Continuous (fun p : Momentum => Complex.exp (-I * minkDotC p z)) := by unfold minkDotC; fun_prop
  refine (S.tempered α β c hc).mono' (hcont.aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable) ?_
  filter_upwards [S.ae_mem_closedForwardCone] with p hp
  rw [norm_mul, norm_exp_neg_I_minkDotC]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(minkDot_nonneg_of_forwardCone hp
    (show (fun μ => -(z μ).im) ∈ OpenForwardCone from hz)).1])) (norm_nonneg _)

/-- Every `RealKallenLehmannSpectral` Laplace kernel is Fréchet-holomorphic on `ForwardTube`. -/
theorem laplaceKernel_differentiableOn_forwardTube (α β : Fin d) :
    DifferentiableOn ℂ (fun z => S.laplaceKernel z α β) ForwardTube := by
  intro z₀ hz₀
  set y₀ : Momentum := fun μ => -(z₀ μ).im; set c₀ : ℝ := y₀ 0 - Real.sqrt (y₀ 1 ^ 2 + y₀ 2 ^ 2 + y₀ 3 ^ 2)
  have hc₀ : 0 < c₀ := (minkDot_nonneg_of_forwardCone zero_mem_closedForwardCone hz₀).2
  have hcont_c : Continuous (fun z : Fin 4 → ℂ =>
      (-(z 0).im) - Real.sqrt ((-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2)) := by fun_prop
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hcont_c).mem_nhds (by change c₀ / 2 < c₀; linarith))
  let Llin : Momentum →ₗ[ℝ] ((Fin 4 → ℂ) →L[ℂ] ℂ) :=
    { toFun := fun p => LinearMap.toContinuousLinearMap
        { toFun := fun h => -I * minkDotC p h, map_add' := fun _ _ => by simp [minkDotC]; ring,
          map_smul' := fun _ _ => by simp [minkDotC]; ring }
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [minkDotC]; ring
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [minkDotC]; ring }
  have hL_norm (p : Momentum) (hp : p ∈ ClosedForwardCone) : ‖Llin p‖ ≤ 4 * p 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hp.1]) fun h => ?_
    change ‖-I * minkDotC p h‖ ≤ 4 * p 0 * ‖h‖; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hpk (μ : Fin 4) : ‖(p μ : ℂ)‖ ≤ p 0 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; have hp2 := hp.2; rw [minkNormSq_eq] at hp2
      fin_cases μ
      · exact (abs_of_nonneg hp.1).le
      · change |p 1| ≤ p 0; rw [abs_le]; constructor <;> nlinarith [hp.1, sq_nonneg (p 2), sq_nonneg (p 3)]
      · change |p 2| ≤ p 0; rw [abs_le]; constructor <;> nlinarith [hp.1, sq_nonneg (p 1), sq_nonneg (p 3)]
      · change |p 3| ≤ p 0; rw [abs_le]; constructor <;> nlinarith [hp.1, sq_nonneg (p 1), sq_nonneg (p 2)]
    unfold minkDotC
    have htri : ‖(p 0 : ℂ) * h 0 - (p 1 : ℂ) * h 1 - (p 2 : ℂ) * h 2 - (p 3 : ℂ) * h 3‖ ≤
        ‖(p 0 : ℂ) * h 0‖ + ‖(p 1 : ℂ) * h 1‖ + ‖(p 2 : ℂ) * h 2‖ + ‖(p 3 : ℂ) * h 3‖ := by
      linarith [norm_sub_le ((p 0 : ℂ) * h 0 - (p 1 : ℂ) * h 1 - (p 2 : ℂ) * h 2) ((p 3 : ℂ) * h 3),
        norm_sub_le ((p 0 : ℂ) * h 0 - (p 1 : ℂ) * h 1) ((p 2 : ℂ) * h 2), norm_sub_le ((p 0 : ℂ) * h 0) ((p 1 : ℂ) * h 1)]
    simp only [norm_mul] at htri
    linarith [mul_le_mul (hpk 0) (norm_le_pi_norm h 0) (norm_nonneg _) hp.1,
      mul_le_mul (hpk 1) (norm_le_pi_norm h 1) (norm_nonneg _) hp.1,
      mul_le_mul (hpk 2) (norm_le_pi_norm h 2) (norm_nonneg _) hp.1,
      mul_le_mul (hpk 3) (norm_le_pi_norm h 3) (norm_nonneg _) hp.1]
  let K : (Fin 4 → ℂ) → Momentum → ℂ := fun z p => Complex.exp (Llin p z) * S.M p α β
  let K' : (Fin 4 → ℂ) → Momentum → ((Fin 4 → ℂ) →L[ℂ] ℂ) := fun z p => K z p • Llin p
  have hcont_K (z : Fin 4 → ℂ) : Continuous (fun p : Momentum => Complex.exp (Llin p z)) := by
    change Continuous (fun p : Momentum => Complex.exp (-I * minkDotC p z)); unfold minkDotC; fun_prop
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := K) (F' := K')
    (bound := fun p => (16 / c₀) * (Real.exp (-(c₀ / 4) * p 0) * ‖S.M p α β‖))
    (x₀ := z₀) (s := Metric.ball z₀ r) (Metric.ball_mem_nhds z₀ hr_pos)
    (Filter.Eventually.of_forall fun z => (hcont_K z).aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable)
    (S.laplaceKernel_integrable α β hz₀)
    (((hcont_K z₀).aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable).smul
      (LinearMap.continuous_of_finiteDimensional Llin).aestronglyMeasurable)
    (by filter_upwards [S.ae_mem_closedForwardCone] with p hp z hz
        simp only [K', K, norm_smul, norm_mul]
        have hcz : c₀ / 2 < (-(z 0).im) - Real.sqrt ((-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2) := hball hz
        have hz_ft : z ∈ ForwardTube := by
          have hs_nn : 0 ≤ Real.sqrt ((-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2) := Real.sqrt_nonneg _
          refine ⟨by linarith, ?_⟩; rw [minkNormSq_eq]
          have := Real.sq_sqrt (show 0 ≤ (-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2 by positivity); nlinarith
        have hdot := (minkDot_nonneg_of_forwardCone hp (show (fun μ => -(z μ).im) ∈ OpenForwardCone from hz_ft)).1
        have hexp : ‖Complex.exp (Llin p z)‖ ≤ Real.exp (-(c₀ / 2) * p 0) := by
          change ‖Complex.exp (-I * minkDotC p z)‖ ≤ _; rw [norm_exp_neg_I_minkDotC]; exact Real.exp_le_exp.mpr (by nlinarith [hp.1])
        have hlin : (c₀ / 4) * p 0 * Real.exp (-(c₀ / 4) * p 0) ≤ 1 := by
          have h3 := mul_le_mul_of_nonneg_right (show (c₀ / 4) * p 0 ≤ Real.exp ((c₀ / 4) * p 0) by
            linarith [Real.add_one_le_exp ((c₀ / 4) * p 0)]) (Real.exp_pos (-(c₀ / 4) * p 0)).le
          rwa [← Real.exp_add, show c₀ / 4 * p 0 + -(c₀ / 4) * p 0 = 0 by ring, Real.exp_zero] at h3
        have hp_bd : p 0 * Real.exp (-(c₀ / 2) * p 0) ≤ (4 / c₀) * Real.exp (-(c₀ / 4) * p 0) := by
          rw [show Real.exp (-(c₀ / 2) * p 0) = Real.exp (-(c₀ / 4) * p 0) * Real.exp (-(c₀ / 4) * p 0) by
            rw [← Real.exp_add]; congr 1; ring]
          have hmul : (c₀ / 4) * (p 0 * (Real.exp (-(c₀ / 4) * p 0) * Real.exp (-(c₀ / 4) * p 0))) ≤ 1 * Real.exp (-(c₀ / 4) * p 0) := by
            rw [show (c₀ / 4) * (p 0 * (Real.exp (-(c₀ / 4) * p 0) * Real.exp (-(c₀ / 4) * p 0))) =
              ((c₀ / 4) * p 0 * Real.exp (-(c₀ / 4) * p 0)) * Real.exp (-(c₀ / 4) * p 0) by ring]
            exact mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
          have hle := (le_div_iff₀' (show 0 < c₀ / 4 by positivity)).mpr hmul
          have hrhs : 1 * Real.exp (-(c₀ / 4) * p 0) / (c₀ / 4) = 4 / c₀ * Real.exp (-(c₀ / 4) * p 0) := by field_simp [hc₀.ne']
          linarith
        calc ‖Complex.exp (Llin p z)‖ * ‖S.M p α β‖ * ‖Llin p‖
            ≤ Real.exp (-(c₀ / 2) * p 0) * ‖S.M p α β‖ * (4 * p 0) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) (hL_norm p hp) (norm_nonneg _) (by positivity)
          _ = 4 * (p 0 * Real.exp (-(c₀ / 2) * p 0)) * ‖S.M p α β‖ := by ring
          _ ≤ 4 * ((4 / c₀) * Real.exp (-(c₀ / 4) * p 0)) * ‖S.M p α β‖ := by nlinarith [norm_nonneg (S.M p α β)]
          _ = 16 / c₀ * (Real.exp (-(c₀ / 4) * p 0) * ‖S.M p α β‖) := by ring)
    ((S.tempered α β (c₀ / 4) (by positivity)).const_mul (16 / c₀))
    (Filter.Eventually.of_forall fun p z _ => by
      simpa [K', K, smul_smul, mul_comm] using
        ((Complex.hasDerivAt_exp (Llin p z)).comp_hasFDerivAt z (Llin p).hasFDerivAt).mul_const (S.M p α β))).differentiableAt.differentiableWithinAt

private lemma minkDotC_real_sl2c (A : SL2C) (p : Momentum) (z : Fin 4 → ℂ) :
    minkDotC p (complexLorentzAct A (sl2cAdjInv A) z) = minkDotC (sl2Act A⁻¹ p) z := by
  have h1 (x : Momentum) : minkDot p (sl2Act A x) = minkDot (sl2Act A⁻¹ p) x := by
    have h := minkowskiBilin_sl2Act A⁻¹ p (sl2Act A x); rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one] at h; exact h.symm
  have hparts := complexLorentzAct_real_parts A z
  have hre := h1 (fun μ => (z μ).re); have him := h1 (fun μ => -(z μ).im)
  rw [← hparts.1] at hre; rw [← hparts.2] at him
  apply Complex.ext
  · simpa [minkDotC, minkDot] using hre
  · simp only [minkDotC, minkDot, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him ⊢; linarith

/-- Every `RealKallenLehmannSpectral` Laplace kernel is covariant under real `SL(2, ℂ)` on `ForwardTube`. -/
theorem laplaceKernel_real_covariant (A : SL2C) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    S.laplaceKernel (complexLorentzAct A (sl2cAdjInv A) z) =
      ρ.toRealRep A * S.laplaceKernel z * (ρ.toRealRep A)ᴴ := by
  have hinv_act (q : Momentum) : sl2Act A⁻¹ (sl2Act A q) = q := by rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one]
  ext α β; dsimp only [laplaceKernel]
  have hcont_exp : Continuous (fun p : Momentum => Complex.exp (-I * minkDotC p (complexLorentzAct A (sl2cAdjInv A) z))) := by
    unfold minkDotC; fun_prop
  have hmeas_act : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
  have hchg := integral_map (μ := S.ν) hmeas_act.aemeasurable
    (hcont_exp.aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable)
  rw [S.lorentz_inv_measure A] at hchg
  change (∫ p : Momentum, ((fun q => Complex.exp (-I * minkDotC q (complexLorentzAct A (sl2cAdjInv A) z))) * fun q => S.M q α β) p ∂S.ν) = _
  rw [hchg]
  change (∫ q : Momentum, Complex.exp (-I * minkDotC (sl2Act A q) (complexLorentzAct A (sl2cAdjInv A) z)) * S.M (sl2Act A q) α β ∂S.ν) = _
  rw [show (∫ q : Momentum, Complex.exp (-I * minkDotC (sl2Act A q) (complexLorentzAct A (sl2cAdjInv A) z)) * S.M (sl2Act A q) α β ∂S.ν) =
      ∫ q : Momentum, ∑ δ : Fin d, ∑ γ : Fin d, (ρ.toRealRep A α γ * (ρ.toRealRep A)ᴴ δ β) *
        (Complex.exp (-I * minkDotC q z) * S.M q γ δ) ∂S.ν by
      refine integral_congr_ae ?_; filter_upwards [S.ae_mem_closedForwardCone] with q hq
      rw [minkDotC_real_sl2c, hinv_act, ← S.real_covariant A hq]
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
    integral_finsetSum _ fun δ _ => integrable_finsetSum _ fun γ _ => (S.laplaceKernel_integrable γ δ hz).const_mul _]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [integral_finsetSum _ fun γ _ => (S.laplaceKernel_integrable γ δ hz).const_mul _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun γ _ => by rw [integral_const_mul]; dsimp only [laplaceKernel]; simp only [neg_mul]; ring

end RealKallenLehmannSpectral

/-- **First-Principles Derivation of `KallenLehmannTwoPoint`:** Given ONLY real-`SL(2, ℂ)`-covariant
positive-semidefinite spectral measures `(S_plus, S_minus)` supported on `ClosedForwardCone`,
2-point BHW derives extended-tube `W_plus`, `W_minus` and full complex `SL(2, ℂ)²` covariance. -/
def kallenLehmannTwoPoint_of_realSpectral {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (S_plus S_minus : RealKallenLehmannSpectral ρ) : KallenLehmannTwoPoint ρ where
  W_plus := bhwExtend2Pt hρ S_plus.laplaceKernel
  W_minus := bhwExtend2Pt hρ S_minus.laplaceKernel
  μ_plus := S_plus.diagMeasure
  μ_minus := S_minus.diagMeasure
  support_plus := S_plus.diagMeasure_support
  support_minus := S_minus.diagMeasure_support
  tempered_plus α _ hr := S_plus.diagMeasure_tempered α hr
  tempered_minus α _ hr := S_minus.diagMeasure_tempered α hr
  covariant_plus A B _ hz := (bargmann_hall_wightman_2pt hρ S_plus.laplaceKernel_differentiableOn_forwardTube
    (fun C _ hw => S_plus.laplaceKernel_real_covariant C hw)).2.2.1 A B hz
  covariant_minus A B _ hz := (bargmann_hall_wightman_2pt hρ S_minus.laplaceKernel_differentiableOn_forwardTube
    (fun C _ hw => S_minus.laplaceKernel_real_covariant C hw)).2.2.1 A B hz
  diag_laplace_plus α r hr := by
    rw [(bargmann_hall_wightman_2pt hρ S_plus.laplaceKernel_differentiableOn_forwardTube
      (fun C _ hw => S_plus.laplaceKernel_real_covariant C hw)).2.1 (pureImagTime r) (pureImagTime_mem_forwardTube hr)]
    exact S_plus.laplaceKernel_diag_pureImagTime α hr
  diag_laplace_minus α r hr := by
    rw [(bargmann_hall_wightman_2pt hρ S_minus.laplaceKernel_differentiableOn_forwardTube
      (fun C _ hw => S_minus.laplaceKernel_real_covariant C hw)).2.1 (pureImagTime r) (pureImagTime_mem_forwardTube hr)]
    exact S_minus.laplaceKernel_diag_pureImagTime α hr

/-- Non-vacuity witness: the constant scalar spectral measure `δ₀`. -/
def constantScalarRealSpectral : RealKallenLehmannSpectral scalarSpinorRep where
  ν := Measure.dirac 0
  sfinite := inferInstance
  M := fun _ => 1
  support := by
    have h0 : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩
    rw [Measure.dirac_apply' _ closedForwardCone_measurable.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0)]
  meas _ _ := measurable_const
  lorentz_inv_measure A := by
    have hmeas : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
    rw [Measure.map_dirac' hmeas, show sl2Act A 0 = 0 from map_zero (sl2ActCLE A)]
  posSemidef _ _ := ⟨Matrix.isHermitian_one, fun v => by
    simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_one, Pi.star_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)⟩
  real_covariant _ _ _ := by simp [scalarSpinorRep, SpinorRep.toRealRep]
  tempered _ _ _ _ := integrable_dirac (by simp)

/-! ### Section 3: Spacelike Boundary-Value Pairing via Fubini and Dominated Convergence -/

lemma isOpen_spacelikeSet : IsOpen SpacelikeSet := isOpen_lt (by unfold minkNormSq minkDot; fun_prop) continuous_const

lemma neg_mem_spacelikeSet {ξ : Momentum} (hξ : ξ ∈ SpacelikeSet) : -ξ ∈ SpacelikeSet := by
  have h : minkNormSq ξ < 0 := hξ
  change minkNormSq (-ξ) < 0; rw [minkNormSq_eq] at h ⊢; simp only [Pi.neg_apply, neg_sq]; exact h

private lemma minkDotC_realVecC_add_pureImag (p x y : Momentum) (ε : ℝ) :
    Complex.exp (-I * minkDotC p (realVecC (x - y) + pureImagTime ε)) =
      Complex.exp (-I * (minkDot p x : ℂ)) * Complex.exp (I * (minkDot p y : ℂ)) * ((Real.exp (-ε * p 0) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; simp only [minkDotC, minkDot, realVecC, pureImagTime, Pi.add_apply, Pi.sub_apply]
  push_cast; linear_combination (p 0 : ℂ) * (ε : ℂ) * Complex.I_sq

private lemma realVecC_add_pureImag_mem_forwardTube (x : Momentum) {ε : ℝ} (hε : 0 < ε) :
    realVecC x + pureImagTime ε ∈ ForwardTube := by
  have him : (fun μ => -((realVecC x + pureImagTime ε) μ).im) = ![ε, 0, 0, 0] := by
    ext μ; fin_cases μ <;> simp [realVecC, pureImagTime]
  change (fun μ => -((realVecC x + pureImagTime ε) μ).im) ∈ OpenForwardCone
  rw [him]; exact ⟨by simp [hε], by simp [minkNormSq_eq]; positivity⟩

private lemma norm_minkFourierPos_le (g : TestFn4D) (p : Momentum) :
    ‖minkFourierPos g p‖ ≤ ∫ y : Momentum, ‖g y‖ :=
  (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => by
    dsimp only; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]))

private lemma fubini_forwardTube_pairing {d : ℕ} {ρ : SpinorRep d}
    (S : RealKallenLehmannSpectral ρ) (α β : Fin d) (f g : TestFn4D) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : Momentum, ∫ y : Momentum, f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime ε) α β) =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν := by
  have : SFinite S.ν := S.sfinite
  have hinner (x : Momentum) :
      (∫ y : Momentum, f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime ε) α β) =
        ∫ p : Momentum, (f x * Complex.exp (-I * (minkDot p x : ℂ))) * minkFourierPos g p *
          ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν := by
    let H : Momentum → Momentum → ℂ := fun y p =>
      f x * g y * (Complex.exp (-I * minkDotC p (realVecC (x - y) + pureImagTime ε)) * S.M p α β)
    have h1 : Continuous (fun q : Momentum × Momentum =>
        f x * g q.1 * Complex.exp (-I * minkDotC q.2 (realVecC (x - q.1) + pureImagTime ε))) := by
      unfold minkDotC realVecC pureImagTime; have hc : Continuous (fun q : Momentum × Momentum => g q.1) := g.continuous.comp continuous_fst; fun_prop
    have hH_int : Integrable (Function.uncurry H) (volume.prod S.ν) :=
      ((g.integrable.norm.const_mul ‖f x‖).mul_prod (S.tempered α β ε hε)).mono'
        ((h1.aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable.comp_snd).congr
          (ae_of_all _ fun ⟨y, p⟩ => by dsimp [Function.uncurry, H]; ring))
        (ae_of_all _ fun ⟨y, p⟩ => by
          dsimp only [Function.uncurry, H]
          rw [minkDotC_realVecC_add_pureImag, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
            show -I * (minkDot p x : ℂ) = (-(minkDot p x) : ℝ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_comm I, Complex.norm_exp_ofReal_mul_I,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; simp [mul_assoc])
    simp_rw [show ∀ y, f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime ε) α β = ∫ p, H y p ∂S.ν from
      fun y => by dsimp only [RealKallenLehmannSpectral.laplaceKernel, H]; rw [integral_const_mul]]
    rw [integral_integral_swap hH_int]; refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only
    rw [show (fun y => H y p) = fun y => (g y * Complex.exp (I * (minkDot p y : ℂ))) *
        (f x * Complex.exp (-I * (minkDot p x : ℂ)) * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β) from
      funext fun y => by dsimp only [H]; rw [minkDotC_realVecC_add_pureImag]; ring, integral_mul_const]
    dsimp only [minkFourierPos]; ring
  simp_rw [hinner]
  let K : Momentum → Momentum → ℂ := fun x p =>
    (f x * Complex.exp (-I * (minkDot p x : ℂ))) * minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β
  have hfour_meas : Measurable (minkFourierPos g) := (continuous_of_dominated (bound := fun y => ‖g y‖)
    (fun _ => (g.continuous.mul (by unfold minkDot; fun_prop)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun y => by
      change ‖g y * Complex.exp (I * (minkDot _ y : ℂ))‖ ≤ ‖g y‖
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    g.integrable.norm (ae_of_all _ fun _ => by unfold minkDot; fun_prop)).measurable
  have h1 : Continuous (fun q : Momentum × Momentum => f q.1 * Complex.exp (-I * (minkDot q.2 q.1 : ℂ))) := by
    unfold minkDot; have hc : Continuous (fun q : Momentum × Momentum => f q.1) := f.continuous.comp continuous_fst; fun_prop
  have h2 : Measurable (fun p : Momentum => minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β) :=
    (hfour_meas.mul (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_pi_apply 0))))).mul (S.meas α β)
  have hK_int : Integrable (Function.uncurry K) (volume.prod S.ν) :=
    ((f.integrable.norm.mul_const (∫ y : Momentum, ‖g y‖)).mul_prod (S.tempered α β ε hε)).mono'
      ((h1.aestronglyMeasurable.mul h2.aestronglyMeasurable.comp_snd).congr
        (ae_of_all _ fun ⟨x, p⟩ => by dsimp [Function.uncurry, K]; ring))
      (ae_of_all _ fun ⟨x, p⟩ => by
        dsimp only [Function.uncurry, K]
        rw [norm_mul, norm_mul, norm_mul, norm_mul,
          show -I * (minkDot p x : ℂ) = (-(minkDot p x) : ℝ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hfg := mul_le_mul_of_nonneg_left (norm_minkFourierPos_le g p) (norm_nonneg (f x))
        have h3 := mul_le_mul_of_nonneg_right hfg (mul_nonneg (Real.exp_pos (-ε * p 0)).le (norm_nonneg (S.M p α β)))
        linarith [show ‖f x‖ * ‖minkFourierPos g p‖ * Real.exp (-ε * p 0) * ‖S.M p α β‖ =
          ‖f x‖ * ‖minkFourierPos g p‖ * (Real.exp (-ε * p 0) * ‖S.M p α β‖) by ring])
  rw [integral_integral_swap hK_int]; refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only
  rw [show (fun x => K x p) = fun x => (f x * Complex.exp (-I * (minkDot p x : ℂ))) *
      (minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β) from
    funext fun x => by dsimp only [K]; ring, integral_mul_const]
  dsimp only [minkFourierNeg]; ring

lemma integrable_mul_kernel_of_spacelike {f g : TestFn4D} {H : Momentum → ℂ}
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hsep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet) (hH_cont : ContinuousOn H SpacelikeSet) :
    Integrable (fun q : Momentum × Momentum => f q.1 * g q.2 * H (q.1 - q.2)) (volume.prod volume) := by
  have hcont : Continuous (fun q : Momentum × Momentum => f q.1 * g q.2 * H (q.1 - q.2)) := by
    rw [continuous_iff_continuousAt]; intro q
    by_cases hq : q ∈ tsupport f ×ˢ tsupport g
    · exact ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).continuousAt.mul
        (ContinuousAt.comp (g := H) (f := fun p : Momentum × Momentum => p.1 - p.2)
          (hH_cont.continuousAt (isOpen_spacelikeSet.mem_nhds (hsep q.1 hq.1 q.2 hq.2)))
          (continuous_fst.sub continuous_snd).continuousAt)
    · refine continuousAt_const (y := (0 : ℂ)).congr
        (Filter.eventually_of_mem ((hf_supp.prod hg_supp).isClosed.isOpen_compl.mem_nhds hq) fun p hp => ?_)
      dsimp only; by_cases hf0 : p.1 ∈ tsupport f
      · rw [image_eq_zero_of_notMem_tsupport (fun hg0 => hp ⟨hf0, hg0⟩), mul_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hf0, zero_mul, zero_mul]
  obtain ⟨C, hC⟩ := (hf_supp.prod hg_supp).exists_bound_of_continuousOn
    (hH_cont.comp (continuous_fst.sub continuous_snd).continuousOn fun q hq => hsep q.1 hq.1 q.2 hq.2)
  refine ((f.integrable.norm.mul_prod g.integrable.norm).const_mul (max C 0)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  by_cases hq : q ∈ tsupport f ×ˢ tsupport g
  · have hbd : ‖H (q.1 - q.2)‖ ≤ max C 0 := (hC q hq).trans (le_max_left C 0)
    rw [norm_mul, norm_mul]
    have := mul_le_mul_of_nonneg_left hbd (mul_nonneg (norm_nonneg (f q.1)) (norm_nonneg (g q.2))); linarith
  · by_cases hf0 : q.1 ∈ tsupport f
    · rw [image_eq_zero_of_notMem_tsupport (fun hg0 => hq ⟨hf0, hg0⟩), mul_zero, zero_mul, norm_zero]; positivity
    · rw [image_eq_zero_of_notMem_tsupport hf0, zero_mul, zero_mul, norm_zero]; positivity

/-- **Boundary-Value Pairing Theorem (`W_+`):** For spacelike-separated compactly-supported test
functions `f, g`, the momentum-space Källén–Lehmann pairing equals the spacetime integral against
`bhwExtend2Pt hρ S.laplaceKernel (realVecC (x - y))`. -/
theorem bhw_boundary_pairing_plus {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (S : RealKallenLehmannSpectral ρ) (α β : Fin d) {f g : TestFn4D}
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hsep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet)
    (hint : Integrable (fun p : Momentum => minkFourierNeg f p * minkFourierPos g p * S.M p α β) S.ν) :
    (∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * S.M p α β ∂S.ν) =
      ∫ x : Momentum, ∫ y : Momentum, f x * g y * bhwExtend2Pt hρ S.laplaceKernel (realVecC (x - y)) α β := by
  have hbhw := bargmann_hall_wightman_2pt hρ S.laplaceKernel_differentiableOn_forwardTube
    (fun A _ hz => S.laplaceKernel_real_covariant A hz)
  have hW_cont : ContinuousOn (fun z => bhwExtend2Pt hρ S.laplaceKernel z α β) ExtendedTube := (hbhw.1 α β).continuousOn
  let K : Set (Momentum × Momentum) := tsupport f ×ˢ tsupport g; have hK_comp : IsCompact K := hf_supp.prod hg_supp
  let Φ : (Momentum × Momentum) × ℝ → (Fin 4 → ℂ) := fun q => realVecC (q.1.1 - q.1.2) + pureImagTime q.2
  have hΦ_cont : Continuous Φ := continuous_pi fun μ => by
    have h1 : Continuous (fun q : (Momentum × Momentum) × ℝ => ((q.1.1 μ - q.1.2 μ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_apply μ).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply μ).comp (continuous_snd.comp continuous_fst)))
    have h2 : Continuous (fun q : (Momentum × Momentum) × ℝ => (-I * (q.2 : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)
    by_cases hμ : μ = 0
    · subst hμ; exact h1.add h2
    · simpa [Φ, realVecC, pureImagTime, hμ] using h1
  have hΦ0 (q : Momentum × Momentum) : Φ (q, 0) = realVecC (q.1 - q.2) := by
    dsimp [Φ]; rw [show pureImagTime 0 = 0 by ext μ; simp [pureImagTime], add_zero]
  obtain ⟨U, V, _, hV_open, hKU, h0V, hUV⟩ := generalized_tube_lemma hK_comp isCompact_singleton
    (isOpen_extendedTube_w4d.preimage hΦ_cont) (by
      rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩; rw [Set.mem_singleton_iff] at ht; subst ht
      change Φ ((x, y), 0) ∈ ExtendedTube; rw [hΦ0]; exact spacelike_mem_extendedTube (hsep x hx y hy))
  obtain ⟨ε₀, hε₀, hball_V⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V rfl)
  let ε₁ : ℝ := ε₀ / 2; have hε₁ : 0 < ε₁ := half_pos hε₀
  obtain ⟨C, hC⟩ := (hK_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := ε₁))).exists_bound_of_continuousOn
    (hW_cont.comp hΦ_cont.continuousOn fun q ⟨hqK, hqt⟩ => hUV ⟨hKU hqK, hball_V (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hqt.1]; linarith [hqt.2, show ε₁ = ε₀ / 2 from rfl])⟩)
  set C₀ : ℝ := max C 0; obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε₁
  let seq : ℕ → ℝ := fun n => 1 / ((n + N₀ : ℕ) + 1 : ℝ)
  have hseq_pos (n : ℕ) : 0 < seq n := by dsimp [seq]; positivity
  have hseq_le (n : ℕ) : seq n ≤ ε₁ :=
    le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show N₀ + 1 ≤ n + N₀ + 1 by omega))) hN₀.le
  have hseq_tend : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N₀)
  have hcont_n (n : ℕ) : Continuous (fun q : Momentum × Momentum =>
      f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β) :=
    ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul
      (continuousOn_univ.mp (hW_cont.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun q _ => forwardTube_subset_extendedTube (realVecC_add_pureImag_mem_forwardTube (q.1 - q.2) (hseq_pos n))))
  have hbd_n (n : ℕ) (q : Momentum × Momentum) :
      ‖f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β‖ ≤ C₀ * (‖f q.1‖ * ‖g q.2‖) := by
    by_cases hq : q ∈ K
    · have hbd : ‖bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β‖ ≤ C₀ :=
        (hC (q, seq n) ⟨hq, (hseq_pos n).le, hseq_le n⟩).trans (le_max_left C 0)
      rw [norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_left hbd (mul_nonneg (norm_nonneg (f q.1)) (norm_nonneg (g q.2))); linarith
    · by_cases hf0 : q.1 ∈ tsupport f
      · rw [image_eq_zero_of_notMem_tsupport (fun hg0 => hq ⟨hf0, hg0⟩), mul_zero, zero_mul, norm_zero]; positivity
      · rw [image_eq_zero_of_notMem_tsupport hf0, zero_mul, zero_mul, norm_zero]; positivity
  have hseq_eq (n : ℕ) :
      (∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν) =
      ∫ q : Momentum × Momentum, f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β ∂(volume.prod volume) := by
    rw [← fubini_forwardTube_pairing S α β f g (hseq_pos n), show (fun x : Momentum => ∫ y : Momentum,
        f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime (seq n)) α β) =
      fun x => ∫ y : Momentum, f x * g y * bhwExtend2Pt hρ S.laplaceKernel (Φ ((x, y), seq n)) α β from funext fun x =>
        integral_congr_ae (ae_of_all _ fun y => by
          dsimp only [Φ]; rw [hbhw.2.1 _ (realVecC_add_pureImag_mem_forwardTube (x - y) (hseq_pos n))])]
    exact (integral_prod _ (((f.integrable.norm.mul_prod g.integrable.norm).const_mul C₀).mono'
      (hcont_n n).aestronglyMeasurable (ae_of_all _ (hbd_n n)))).symm
  have htend_mom : Tendsto (fun n => ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p *
        ((Real.exp (-seq n * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν) atTop
      (𝓝 (∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * S.M p α β ∂S.ν)) :=
    tendsto_integral_of_dominated_convergence (fun p => ‖minkFourierNeg f p * minkFourierPos g p * S.M p α β‖)
      (fun n => (hint.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_apply 0)))).aestronglyMeasurable).congr (ae_of_all _ fun p => by
          change (minkFourierNeg f p * minkFourierPos g p * S.M p α β) * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) = _; ring))
      hint.norm (fun n => by
        filter_upwards [S.ae_mem_closedForwardCone] with p hp
        rw [show minkFourierNeg f p * minkFourierPos g p * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) * S.M p α β =
          (minkFourierNeg f p * minkFourierPos g p * S.M p α β) * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) by ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hseq_pos n, hp.1])))
      (by filter_upwards [S.ae_mem_closedForwardCone] with p _
          have h0 : Tendsto (fun n => -seq n * p 0) atTop (𝓝 0) := by simpa using hseq_tend.neg.mul_const (p 0)
          have hexpR : Tendsto (fun n => Real.exp (-seq n * p 0)) atTop (𝓝 1) := by
            simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
          have hexp : Tendsto (fun n => ((Real.exp (-seq n * p 0) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
            simpa only [Function.comp_def, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hexpR
          simpa using ((tendsto_const_nhds (x := minkFourierNeg f p * minkFourierPos g p)).mul hexp).mul
            (tendsto_const_nhds (x := S.M p α β)))
  have htend_sp : Tendsto (fun n => ∫ q : Momentum × Momentum,
        f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β ∂(volume.prod volume)) atTop
      (𝓝 (∫ q : Momentum × Momentum,
        f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (realVecC (q.1 - q.2)) α β ∂(volume.prod volume))) :=
    tendsto_integral_of_dominated_convergence (fun q => C₀ * (‖f q.1‖ * ‖g q.2‖))
      (fun n => (hcont_n n).aestronglyMeasurable) ((f.integrable.norm.mul_prod g.integrable.norm).const_mul C₀)
      (fun n => ae_of_all _ (hbd_n n)) (ae_of_all _ fun q => by
        by_cases hq : q ∈ K
        · have hΦt : Tendsto (fun n => Φ (q, seq n)) atTop (𝓝 (realVecC (q.1 - q.2))) := by
            rw [← hΦ0 q]; exact hΦ_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hseq_tend)
          exact tendsto_const_nhds.mul ((hW_cont.continuousAt (isOpen_extendedTube_w4d.mem_nhds
            (spacelike_mem_extendedTube (hsep q.1 hq.1 q.2 hq.2)))).tendsto.comp hΦt)
        · by_cases hf0 : q.1 ∈ tsupport f
          · simp only [image_eq_zero_of_notMem_tsupport (fun hg0 => hq ⟨hf0, hg0⟩), mul_zero, zero_mul]; exact tendsto_const_nhds
          · simp only [image_eq_zero_of_notMem_tsupport hf0, zero_mul]; exact tendsto_const_nhds)
  have hH_cont : ContinuousOn (fun ξ : Momentum => bhwExtend2Pt hρ S.laplaceKernel (realVecC ξ) α β) SpacelikeSet :=
    hW_cont.comp (continuous_pi fun μ => Complex.continuous_ofReal.comp (continuous_apply μ)).continuousOn fun _ => spacelike_mem_extendedTube
  rw [← integral_prod _ (integrable_mul_kernel_of_spacelike hf_supp hg_supp hsep hH_cont)]
  exact tendsto_nhds_unique htend_mom (by simpa only [← hseq_eq] using htend_sp)

/-- **Boundary-Value Pairing Theorem (`W_-`):** Swapped-argument pairing yielding `W_- (-(x - y))`. -/
theorem bhw_boundary_pairing_minus {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (S : RealKallenLehmannSpectral ρ) (α β : Fin d) {f g : TestFn4D}
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hsep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet)
    (hint : Integrable (fun p : Momentum => minkFourierPos f p * minkFourierNeg g p * S.M p α β) S.ν) :
    (∫ p : Momentum, minkFourierPos f p * minkFourierNeg g p * S.M p α β ∂S.ν) =
      ∫ x : Momentum, ∫ y : Momentum, f x * g y * bhwExtend2Pt hρ S.laplaceKernel (realVecC (-(x - y))) α β := by
  have hsep' : ∀ y ∈ tsupport g, ∀ x ∈ tsupport f, (y - x) ∈ SpacelikeSet := fun y hy x hx => by
    rw [show y - x = -(x - y) by abel]; exact neg_mem_spacelikeSet (hsep x hx y hy)
  have hbhw := bargmann_hall_wightman_2pt hρ S.laplaceKernel_differentiableOn_forwardTube
    (fun A _ hz => S.laplaceKernel_real_covariant A hz)
  have hH_cont : ContinuousOn (fun ξ : Momentum => bhwExtend2Pt hρ S.laplaceKernel (realVecC ξ) α β) SpacelikeSet :=
    (hbhw.1 α β).continuousOn.comp (continuous_pi fun μ => Complex.continuous_ofReal.comp (continuous_apply μ)).continuousOn
      fun _ => spacelike_mem_extendedTube
  rw [show (∫ p, minkFourierPos f p * minkFourierNeg g p * S.M p α β ∂S.ν) =
      ∫ p, minkFourierNeg g p * minkFourierPos f p * S.M p α β ∂S.ν from integral_congr_ae (ae_of_all _ fun _ => by ring),
    bhw_boundary_pairing_plus hρ S α β hg_supp hf_supp hsep' (hint.congr (ae_of_all _ fun _ => by ring)),
    integral_integral_swap (integrable_mul_kernel_of_spacelike hg_supp hf_supp hsep' hH_cont)]
  exact integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => by
    dsimp only; rw [show y - x = -(x - y) by abel]; ring))

end
end EverythingIsALie.Spacetime.Wightman
