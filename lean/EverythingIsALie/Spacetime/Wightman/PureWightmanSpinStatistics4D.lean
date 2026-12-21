/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.PureWightmanSNAGSpectral4D
import EverythingIsALie.Spacetime.Wightman.PureWightmanFreeScalar4D
import EverythingIsALie.Spacetime.Wightman.SpinStatisticsFromOpLocality4D

/-!
# Unconditional 4D Spin–Statistics from Pure Wightman Axioms via SNAG and BHW

Completes the derivation of the 4D Spin–Statistics theorem directly from the textbook pure Wightman
axioms (`PureWightmanField4D`: SNAG forward-cone spectral condition, Schwartz vacuum continuity,
and real Poincaré covariance — with zero spectral-data, extended-tube, or 2-point locality axioms):

1. Forward-tube holomorphy, 2-point BHW extension (`kallenLehmannTwoPoint_of_pureSpectral`),
   `PureWightmanField4D.toWightmanField4D`, and spacelike boundary-value pairings for `PureSpectralData`.
2. Shrinking-bump derivation of Jost-point 2-point locality from `PureOpSpacelikeComm` /
   `PureOpSpacelikeAnticomm`, yielding `spin_statistics_4d_from_pure_wightman_boson`,
   `spin_statistics_4d_from_pure_wightman_fermion`, and `spin_statistics_4d_from_pure_wightman_general`.
3. Non-vacuity witness on the infinite-dimensional 4D free massive Klein–Gordon bosonic Fock field
   (`freeScalarDomainOp_vac_continuous`, `freeScalarPureWightmanField`, strict non-triviality,
   `PureOpSpacelikeComm`, and `¬ PureOpSpacelikeAnticomm` directly via
   `spin_statistics_4d_from_pure_wightman_boson`), bundled in
   `pure_wightman_snag_spin_statistics_4d_master`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric Function
open _root_.Complex hiding eta
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

/-! ### Section 1: Forward-Tube Holomorphy, BHW Extension, and Boundary-Value Pairing -/

namespace PureSpectralData
variable {d : ℕ} {ρ : SpinorRep d} (S : PureSpectralData ρ)

/-- Diagonal spectral measure `dμ_α(p) = (M(p)_{αα}).re dν(p)`. -/
def diagMeasure (α : Fin d) : Measure Momentum :=
  S.ν.withDensity (fun p => ENNReal.ofReal (S.M p α α).re)

lemma ae_mem_closedForwardCone : ∀ᵐ p ∂S.ν, p ∈ ClosedForwardCone := by rw [ae_iff]; exact S.support

lemma diag_nonneg_and_im_zero {p : Momentum} (hp : p ∈ ClosedForwardCone) (α : Fin d) :
    0 ≤ (S.M p α α).re ∧ (S.M p α α).im = 0 := by
  have ⟨hH, hpsd⟩ := S.posSemidef p hp
  have h1 := hpsd (Pi.single α 1)
  rw [show star (Pi.single α (1 : ℂ)) ⬝ᵥ (S.M p *ᵥ Pi.single α 1) = S.M p α α by simp [Matrix.mulVec_single]] at h1
  have h2 := congr_arg Complex.im (congr_fun (congr_fun hH.eq α) α)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h2; exact ⟨h1, by linarith⟩

lemma diagMeasure_support (α : Fin d) : S.diagMeasure α ClosedForwardConeᶜ = 0 := by
  rw [diagMeasure, withDensity_apply _ closedForwardCone_measurable.compl, Measure.restrict_eq_zero.mpr S.support]; simp

lemma diagMeasure_tempered (α : Fin d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : Momentum => Real.exp (-r * p 0)) (S.diagMeasure α) := by
  have hmeas : Measurable (fun p => ENNReal.ofReal (S.M p α α).re) := (Complex.continuous_re.measurable.comp (S.meas α α)).ennreal_ofReal
  refine (integrable_withDensity_iff_integrable_smul₀' hmeas.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr ?_
  refine (S.tempered α α r hr).mono' ((hmeas.ennreal_toReal.aestronglyMeasurable).smul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable) ?_
  filter_upwards [S.ae_mem_closedForwardCone] with p hp
  have hnn := (S.diag_nonneg_and_im_zero hp α).1
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) (Real.exp_pos _).le

lemma laplaceKernel_diag_pureImagTime (α : Fin d) {r : ℝ} (hr : 0 < r) :
    S.laplaceKernel (pureImagTime r) α α = ((∫ p : Momentum, Real.exp (-r * p 0) ∂(S.diagMeasure α) : ℝ) : ℂ) := by
  have hmeas : Measurable (fun p => ENNReal.ofReal (S.M p α α).re) := (Complex.continuous_re.measurable.comp (S.meas α α)).ennreal_ofReal
  have hintR : Integrable (fun p : Momentum => Real.exp (-r * p 0) * (S.M p α α).re) S.ν :=
    (S.tempered α α r hr).mono' ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable.mul
      (Complex.continuous_re.measurable.comp (S.meas α α)).aestronglyMeasurable) (ae_of_all _ fun p => by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le)
  have h1 : S.laplaceKernel (pureImagTime r) α α = ∫ p : Momentum, Complex.ofRealCLM (Real.exp (-r * p 0) * (S.M p α α).re) ∂S.ν := by
    refine integral_congr_ae ?_; filter_upwards [S.ae_mem_closedForwardCone] with p hp
    rw [minkDotC_pureImagTime, ← Complex.ofReal_exp]; change _ = ((_ * _ : ℝ) : ℂ); rw [Complex.ofReal_mul]
    exact congr_arg₂ (· * ·) (by congr 2; ring) (Complex.ext rfl (by simp [(S.diag_nonneg_and_im_zero hp α).2]))
  rw [h1, Complex.ofRealCLM.integral_comp_comm hintR]
  change ((∫ p : Momentum, Real.exp (-r * p 0) * (S.M p α α).re ∂S.ν : ℝ) : ℂ) = _; congr 1
  rw [diagMeasure, integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_; filter_upwards [S.ae_mem_closedForwardCone] with p hp
  rw [smul_eq_mul, ENNReal.toReal_ofReal (S.diag_nonneg_and_im_zero hp α).1, mul_comm]

lemma laplaceKernel_integrable (α β : Fin d) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    Integrable (fun p : Momentum => Complex.exp (-I * minkDotC p z) * S.M p α β) S.ν := by
  set y : Momentum := fun μ => -(z μ).im; set c : ℝ := y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
  have h0 : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩
  have hc : 0 < c := (minkDot_nonneg_of_forwardCone h0 hz).2
  refine (S.tempered α β c hc).mono' ((by unfold minkDotC; fun_prop : Continuous fun p => Complex.exp (-I * minkDotC p z)).aestronglyMeasurable.mul
    (S.meas α β).aestronglyMeasurable) ?_
  filter_upwards [S.ae_mem_closedForwardCone] with p hp
  have hn : ‖Complex.exp (-I * minkDotC p z)‖ = Real.exp (-minkDot p y) := by
    rw [Complex.norm_exp]; congr 1
    simp only [minkDotC, minkDot, y, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [norm_mul, hn]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(minkDot_nonneg_of_forwardCone hp (show y ∈ OpenForwardCone from hz)).1])) (norm_nonneg _)

/-- Fréchet holomorphy of `S.laplaceKernel` on `ForwardTube`. -/
theorem laplaceKernel_differentiableOn_forwardTube (α β : Fin d) :
    DifferentiableOn ℂ (fun z => S.laplaceKernel z α β) ForwardTube := by
  intro z₀ hz₀
  set y₀ : Momentum := fun μ => -(z₀ μ).im; set c₀ : ℝ := y₀ 0 - Real.sqrt (y₀ 1 ^ 2 + y₀ 2 ^ 2 + y₀ 3 ^ 2)
  have h0 : (0 : Momentum) ∈ ClosedForwardCone := ⟨le_rfl, by simp [minkNormSq_eq]⟩
  have hc₀ : 0 < c₀ := (minkDot_nonneg_of_forwardCone h0 hz₀).2
  have hcont_c : Continuous (fun z : Fin 4 → ℂ => (-(z 0).im) - Real.sqrt ((-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2)) := by fun_prop
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hcont_c).mem_nhds (by change c₀ / 2 < c₀; linarith))
  let Llin : Momentum →ₗ[ℝ] ((Fin 4 → ℂ) →L[ℂ] ℂ) :=
    { toFun := fun p => LinearMap.toContinuousLinearMap
        { toFun := fun h => -I * minkDotC p h, map_add' := fun _ _ => by simp [minkDotC]; ring, map_smul' := fun _ _ => by simp [minkDotC]; ring }
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [minkDotC]; ring
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp [minkDotC]; ring }
  have hL_norm (p : Momentum) (hp : p ∈ ClosedForwardCone) : ‖Llin p‖ ≤ 4 * p 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hp.1]) fun h => ?_
    change ‖-I * minkDotC p h‖ ≤ 4 * p 0 * ‖h‖; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hpk (μ : Fin 4) : ‖(p μ : ℂ)‖ ≤ p 0 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; have hp2 := hp.2; rw [minkNormSq_eq] at hp2
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact (abs_of_nonneg hp.1).le
      · rw [abs_le]; constructor <;> nlinarith [hp.1, hp2, sq_nonneg (p 2), sq_nonneg (p 3)]
      · rw [abs_le]; constructor <;> nlinarith [hp.1, hp2, sq_nonneg (p 1), sq_nonneg (p 3)]
      · rw [abs_le]; constructor <;> nlinarith [hp.1, hp2, sq_nonneg (p 1), sq_nonneg (p 2)]
    unfold minkDotC
    have htri : ‖(p 0 : ℂ) * h 0 - (p 1 : ℂ) * h 1 - (p 2 : ℂ) * h 2 - (p 3 : ℂ) * h 3‖ ≤
        ‖(p 0 : ℂ) * h 0‖ + ‖(p 1 : ℂ) * h 1‖ + ‖(p 2 : ℂ) * h 2‖ + ‖(p 3 : ℂ) * h 3‖ := by
      linarith [norm_sub_le ((p 0 : ℂ) * h 0 - (p 1 : ℂ) * h 1 - (p 2 : ℂ) * h 2) ((p 3 : ℂ) * h 3),
        norm_sub_le ((p 0 : ℂ) * h 0 - (p 1 : ℂ) * h 1) ((p 2 : ℂ) * h 2), norm_sub_le ((p 0 : ℂ) * h 0) ((p 1 : ℂ) * h 1)]
    simp only [norm_mul] at htri
    linarith [mul_le_mul (hpk 0) (norm_le_pi_norm h 0) (norm_nonneg _) hp.1, mul_le_mul (hpk 1) (norm_le_pi_norm h 1) (norm_nonneg _) hp.1,
      mul_le_mul (hpk 2) (norm_le_pi_norm h 2) (norm_nonneg _) hp.1, mul_le_mul (hpk 3) (norm_le_pi_norm h 3) (norm_nonneg _) hp.1]
  let K : (Fin 4 → ℂ) → Momentum → ℂ := fun z p => Complex.exp (Llin p z) * S.M p α β
  let K' : (Fin 4 → ℂ) → Momentum → ((Fin 4 → ℂ) →L[ℂ] ℂ) := fun z p => K z p • Llin p
  have hcont_K (z : Fin 4 → ℂ) : Continuous (fun p : Momentum => Complex.exp (Llin p z)) := by
    change Continuous (fun p : Momentum => Complex.exp (-I * minkDotC p z)); unfold minkDotC; fun_prop
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := K) (F' := K')
    (bound := fun p => (16 / c₀) * (Real.exp (-(c₀ / 4) * p 0) * ‖S.M p α β‖)) (x₀ := z₀) (s := Metric.ball z₀ r) (Metric.ball_mem_nhds z₀ hr_pos)
    (Eventually.of_forall fun z => (hcont_K z).aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable) (S.laplaceKernel_integrable α β hz₀)
    (((hcont_K z₀).aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable).smul (LinearMap.continuous_of_finiteDimensional Llin).aestronglyMeasurable)
    (by filter_upwards [S.ae_mem_closedForwardCone] with p hp z hz
        simp only [K', K, norm_smul, norm_mul]
        have hcz : c₀ / 2 < (-(z 0).im) - Real.sqrt ((-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2) := hball hz
        have hz_ft : z ∈ ForwardTube := by
          have hs_nn : 0 ≤ Real.sqrt ((-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2) := Real.sqrt_nonneg _
          refine ⟨by linarith, ?_⟩; rw [minkNormSq_eq]
          have := Real.sq_sqrt (show 0 ≤ (-(z 1).im) ^ 2 + (-(z 2).im) ^ 2 + (-(z 3).im) ^ 2 by positivity); nlinarith
        have hdot := (minkDot_nonneg_of_forwardCone hp (show (fun μ => -(z μ).im) ∈ OpenForwardCone from hz_ft)).1
        have hexp : ‖Complex.exp (Llin p z)‖ ≤ Real.exp (-(c₀ / 2) * p 0) := by
          change ‖Complex.exp (-I * minkDotC p z)‖ ≤ _
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
          have hre_eq : (-I * minkDotC p z).re = -minkDot p (fun μ => -(z μ).im) := by
            simp only [minkDotC, minkDot, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              zero_mul, one_mul, zero_sub, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hre_eq]; nlinarith [hp.1]
        have hlin : (c₀ / 4) * p 0 * Real.exp (-(c₀ / 4) * p 0) ≤ 1 := by
          have h3 := mul_le_mul_of_nonneg_right (show (c₀ / 4) * p 0 ≤ Real.exp ((c₀ / 4) * p 0) by linarith [Real.add_one_le_exp ((c₀ / 4) * p 0)]) (Real.exp_pos (-(c₀ / 4) * p 0)).le
          rwa [← Real.exp_add, show c₀ / 4 * p 0 + -(c₀ / 4) * p 0 = 0 by ring, Real.exp_zero] at h3
        have hp_bd : p 0 * Real.exp (-(c₀ / 2) * p 0) ≤ (4 / c₀) * Real.exp (-(c₀ / 4) * p 0) := by
          rw [show Real.exp (-(c₀ / 2) * p 0) = Real.exp (-(c₀ / 4) * p 0) * Real.exp (-(c₀ / 4) * p 0) by rw [← Real.exp_add]; congr 1; ring]
          have hmul : (c₀ / 4) * (p 0 * (Real.exp (-(c₀ / 4) * p 0) * Real.exp (-(c₀ / 4) * p 0))) ≤ 1 * Real.exp (-(c₀ / 4) * p 0) := by
            rw [show (c₀ / 4) * (p 0 * (Real.exp (-(c₀ / 4) * p 0) * Real.exp (-(c₀ / 4) * p 0))) = ((c₀ / 4) * p 0 * Real.exp (-(c₀ / 4) * p 0)) * Real.exp (-(c₀ / 4) * p 0) by ring]
            exact mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
          have hle := (le_div_iff₀' (show 0 < c₀ / 4 by positivity)).mpr hmul
          have hrhs : 1 * Real.exp (-(c₀ / 4) * p 0) / (c₀ / 4) = 4 / c₀ * Real.exp (-(c₀ / 4) * p 0) := by field_simp [hc₀.ne']
          linarith
        calc ‖Complex.exp (Llin p z)‖ * ‖S.M p α β‖ * ‖Llin p‖
            ≤ Real.exp (-(c₀ / 2) * p 0) * ‖S.M p α β‖ * (4 * p 0) := mul_le_mul (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) (hL_norm p hp) (norm_nonneg _) (by positivity)
          _ = 4 * (p 0 * Real.exp (-(c₀ / 2) * p 0)) * ‖S.M p α β‖ := by ring
          _ ≤ 4 * ((4 / c₀) * Real.exp (-(c₀ / 4) * p 0)) * ‖S.M p α β‖ := by nlinarith [norm_nonneg (S.M p α β)]
          _ = 16 / c₀ * (Real.exp (-(c₀ / 4) * p 0) * ‖S.M p α β‖) := by ring)
    ((S.tempered α β (c₀ / 4) (by positivity)).const_mul (16 / c₀))
    (Eventually.of_forall fun p z _ => by
      simpa [K', K, smul_smul, mul_comm] using ((Complex.hasDerivAt_exp (Llin p z)).comp_hasFDerivAt z (Llin p).hasFDerivAt).mul_const (S.M p α β))).differentiableAt.differentiableWithinAt

end PureSpectralData

/-- Derive a full `KallenLehmannTwoPoint ρ` from `PureSpectralData` via 2-point BHW. -/
def kallenLehmannTwoPoint_of_pureSpectral {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (S_plus S_minus : PureSpectralData ρ) : KallenLehmannTwoPoint ρ :=
  let hp := bargmann_hall_wightman_2pt hρ S_plus.laplaceKernel_differentiableOn_forwardTube (fun A _ hz => S_plus.laplace_real_covariant A hz)
  let hm := bargmann_hall_wightman_2pt hρ S_minus.laplaceKernel_differentiableOn_forwardTube (fun A _ hz => S_minus.laplace_real_covariant A hz)
  { W_plus := bhwExtend2Pt hρ S_plus.laplaceKernel
    W_minus := bhwExtend2Pt hρ S_minus.laplaceKernel
    μ_plus := S_plus.diagMeasure
    μ_minus := S_minus.diagMeasure
    support_plus := S_plus.diagMeasure_support
    support_minus := S_minus.diagMeasure_support
    tempered_plus := fun α _ hr => S_plus.diagMeasure_tempered α hr
    tempered_minus := fun α _ hr => S_minus.diagMeasure_tempered α hr
    covariant_plus := fun A B _ hz => hp.2.2.1 A B hz
    covariant_minus := fun A B _ hz => hm.2.2.1 A B hz
    diag_laplace_plus := fun α _ hr => by rw [hp.2.1 _ (pureImagTime_mem_forwardTube hr)]; exact S_plus.laplaceKernel_diag_pureImagTime α hr
    diag_laplace_minus := fun α _ hr => by rw [hm.2.1 _ (pureImagTime_mem_forwardTube hr)]; exact S_minus.laplaceKernel_diag_pureImagTime α hr }

private lemma pure_norm_sq_eq_diagMeasure {d : ℕ} {ρ : SpinorRep d} (S : PureSpectralData ρ)
    (α : Fin d) (f : TestFn4D) {v : H} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hint : Integrable (fun p : Momentum => minkFourierPos f p * minkFourierNeg (conjTestFn f) p * S.M p α α) S.ν)
    (hinner : ⟪v, v⟫_ℂ = ∫ p : Momentum, minkFourierPos f p * minkFourierNeg (conjTestFn f) p * S.M p α α ∂S.ν) :
    ‖v‖ ^ 2 = ∫ p : Momentum, ‖minkFourierPos f p‖ ^ 2 ∂(S.diagMeasure α) := by
  have hre : ‖v‖ ^ 2 = ∫ p : Momentum, (minkFourierPos f p * minkFourierNeg (conjTestFn f) p * S.M p α α).re ∂S.ν := by
    have h1 := congr_arg Complex.re hinner
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h1
    rw [h1, RCLike.re_eq_complex_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]; rfl
  have hmeas_re : Measurable fun p : Momentum => ENNReal.ofReal (S.M p α α).re :=
    (Complex.continuous_re.measurable.comp (S.meas α α)).ennreal_ofReal
  rw [hre, PureSpectralData.diagMeasure, integral_withDensity_eq_integral_toReal_smul hmeas_re (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_; filter_upwards [S.ae_mem_closedForwardCone] with p hp
  have ⟨hnn, him⟩ := S.diag_nonneg_and_im_zero hp α
  have hneg : minkFourierNeg (conjTestFn f) p = star (minkFourierPos f p) := by
    rw [minkFourierNeg, minkFourierPos, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [conjTestFn_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.star_def, neg_mul])
  rw [hneg, smul_eq_mul, ENNReal.toReal_ofReal hnn, Complex.star_def, Complex.mul_conj', Complex.mul_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

private lemma conjTestFn_self (f : TestFn4D) : conjTestFn (conjTestFn f) = f := by
  ext x; simp [conjTestFn_apply]

/-- Every `PureWightmanField4D` derives a full `WightmanField4D` via SNAG + 2-point BHW. -/
def PureWightmanField4D.toWightmanField4D {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) : WightmanField4D ρ H where
  U := F.U
  U_trans_cont := F.U_trans_cont
  spectral_condition := F.spectral_condition
  Ω := F.Ω
  Ω_norm := F.Ω_norm
  Ω_inv := F.Ω_inv
  domain := F.domain
  domain_dense := F.domain_dense
  Ω_mem_domain := F.Ω_mem_domain
  domain_poincare_inv := F.domain_poincare_inv
  field := fun α f => F.field α f
  fieldAdj := fun α f => F.fieldAdj α f
  field_adj_inner := F.field_adj_inner
  poincare_covariant := F.poincare_covariant
  twoPoint := kallenLehmannTwoPoint_of_pureSpectral hρ F.spectralPlus F.spectralMinus
  norm_sq_field_vac α f := pure_norm_sq_eq_diagMeasure F.spectralMinus α f
    (F.twoPoint_minus α α f (conjTestFn f)).1 (by simpa [conjTestFn_self] using (F.twoPoint_minus α α f (conjTestFn f)).2)
  norm_sq_fieldAdj_vac α f := pure_norm_sq_eq_diagMeasure F.spectralPlus α f
    ((F.twoPoint_plus α α (conjTestFn f) f).1.congr (ae_of_all _ fun _ => by ring))
    (by have h := (F.twoPoint_plus α α (conjTestFn f) f).2; rw [conjTestFn_self] at h
        rw [h]; exact integral_congr_ae (ae_of_all _ fun _ => by ring))

private lemma pure_fubini_forwardTube_pairing {d : ℕ} {ρ : SpinorRep d}
    (S : PureSpectralData ρ) (α β : Fin d) (f g : TestFn4D) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : Momentum, ∫ y : Momentum, f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime ε) α β) =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν := by
  have : SFinite S.ν := S.sfinite
  have hmd (p x y : Momentum) : Complex.exp (-I * minkDotC p (realVecC (x - y) + pureImagTime ε)) =
      Complex.exp (-I * (minkDot p x : ℂ)) * Complex.exp (I * (minkDot p y : ℂ)) * ((Real.exp (-ε * p 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [minkDotC, realVecC, pureImagTime, minkDot, Pi.add_apply, Pi.sub_apply, Fin.isValue]
    push_cast; linear_combination ((ε : ℂ) * (p 0 : ℂ)) * Complex.I_sq
  have hinner (x : Momentum) :
      (∫ y : Momentum, f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime ε) α β) =
        ∫ p : Momentum, (f x * Complex.exp (-I * (minkDot p x : ℂ))) * minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν := by
    let H : Momentum → Momentum → ℂ := fun y p => f x * g y * (Complex.exp (-I * minkDotC p (realVecC (x - y) + pureImagTime ε)) * S.M p α β)
    have h1 : Continuous (fun q : Momentum × Momentum => f x * g q.1 * Complex.exp (-I * minkDotC q.2 (realVecC (x - q.1) + pureImagTime ε))) := by
      unfold minkDotC realVecC pureImagTime; have hc : Continuous (fun q : Momentum × Momentum => g q.1) := g.continuous.comp continuous_fst; fun_prop
    have hH_int : Integrable (Function.uncurry H) (volume.prod S.ν) :=
      ((g.integrable.norm.const_mul ‖f x‖).mul_prod (S.tempered α β ε hε)).mono'
        ((h1.aestronglyMeasurable.mul (S.meas α β).aestronglyMeasurable.comp_snd).congr (ae_of_all _ fun ⟨y, p⟩ => by dsimp [Function.uncurry, H]; ring))
        (ae_of_all _ fun ⟨y, p⟩ => by
          dsimp only [Function.uncurry, H]; rw [hmd, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
            show -I * (minkDot p x : ℂ) = (-(minkDot p x) : ℝ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_comm I, Complex.norm_exp_ofReal_mul_I,
            Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; simp [mul_assoc])
    simp_rw [show ∀ y, f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime ε) α β = ∫ p, H y p ∂S.ν from
      fun y => by dsimp only [PureSpectralData.laplaceKernel, Matrix.of_apply, H]; rw [integral_const_mul]]
    rw [integral_integral_swap hH_int]; refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only
    rw [show (fun y => H y p) = fun y => (g y * Complex.exp (I * (minkDot p y : ℂ))) *
        (f x * Complex.exp (-I * (minkDot p x : ℂ)) * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β) from
      funext fun y => by dsimp only [H]; rw [hmd]; ring, integral_mul_const]; dsimp only [minkFourierPos]; ring
  simp_rw [hinner]
  let K : Momentum → Momentum → ℂ := fun x p => (f x * Complex.exp (-I * (minkDot p x : ℂ))) * minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β
  have hfour_meas : Measurable (minkFourierPos g) := (continuous_of_dominated (bound := fun y => ‖g y‖)
    (fun _ => (g.continuous.mul (by unfold minkDot; fun_prop)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun y => by change ‖g y * Complex.exp (I * (minkDot _ y : ℂ))‖ ≤ ‖g y‖; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    g.integrable.norm (ae_of_all _ fun _ => by unfold minkDot; fun_prop)).measurable
  have h1 : Continuous (fun q : Momentum × Momentum => f q.1 * Complex.exp (-I * (minkDot q.2 q.1 : ℂ))) := by
    unfold minkDot; have hc : Continuous (fun q : Momentum × Momentum => f q.1) := f.continuous.comp continuous_fst; fun_prop
  have h2 : Measurable (fun p : Momentum => minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β) :=
    (hfour_meas.mul (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_pi_apply 0))))).mul (S.meas α β)
  have hmf_le (p : Momentum) : ‖minkFourierPos g p‖ ≤ ∫ y : Momentum, ‖g y‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]))
  have hK_int : Integrable (Function.uncurry K) (volume.prod S.ν) :=
    ((f.integrable.norm.mul_const (∫ y : Momentum, ‖g y‖)).mul_prod (S.tempered α β ε hε)).mono'
      ((h1.aestronglyMeasurable.mul h2.aestronglyMeasurable.comp_snd).congr (ae_of_all _ fun ⟨x, p⟩ => by dsimp [Function.uncurry, K]; ring))
      (ae_of_all _ fun ⟨x, p⟩ => by
        dsimp only [Function.uncurry, K]; rw [norm_mul, norm_mul, norm_mul, norm_mul,
          show -I * (minkDot p x : ℂ) = (-(minkDot p x) : ℝ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmf_le p) (norm_nonneg (f x))) (mul_nonneg (Real.exp_pos (-ε * p 0)).le (norm_nonneg (S.M p α β)))
        linarith [show ‖f x‖ * ‖minkFourierPos g p‖ * Real.exp (-ε * p 0) * ‖S.M p α β‖ = ‖f x‖ * ‖minkFourierPos g p‖ * (Real.exp (-ε * p 0) * ‖S.M p α β‖) by ring])
  rw [integral_integral_swap hK_int]; refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only
  rw [show (fun x => K x p) = fun x => (f x * Complex.exp (-I * (minkDot p x : ℂ))) * (minkFourierPos g p * ((Real.exp (-ε * p 0) : ℝ) : ℂ) * S.M p α β) from
    funext fun x => by dsimp only [K]; ring, integral_mul_const]; dsimp only [minkFourierNeg]; ring

/-- **Spacelike Boundary-Value Pairing (`W_+`)** for `PureSpectralData`. -/
theorem pure_bhw_boundary_pairing_plus {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (S : PureSpectralData ρ) (α β : Fin d) {f g : TestFn4D}
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hsep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet)
    (hint : Integrable (fun p : Momentum => minkFourierNeg f p * minkFourierPos g p * S.M p α β) S.ν) :
    (∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * S.M p α β ∂S.ν) =
      ∫ x : Momentum, ∫ y : Momentum, f x * g y * bhwExtend2Pt hρ S.laplaceKernel (realVecC (x - y)) α β := by
  have hbhw := bargmann_hall_wightman_2pt hρ S.laplaceKernel_differentiableOn_forwardTube (fun A _ hz => S.laplace_real_covariant A hz)
  have hW_cont : ContinuousOn (fun z => bhwExtend2Pt hρ S.laplaceKernel z α β) ExtendedTube := (hbhw.1 α β).continuousOn
  let K : Set (Momentum × Momentum) := tsupport f ×ˢ tsupport g; have hK_comp : IsCompact K := hf_supp.prod hg_supp
  let Φ : (Momentum × Momentum) × ℝ → (Fin 4 → ℂ) := fun q => realVecC (q.1.1 - q.1.2) + pureImagTime q.2
  have hΦ_cont : Continuous Φ := continuous_pi fun μ => by
    have h1 : Continuous (fun q : (Momentum × Momentum) × ℝ => ((q.1.1 μ - q.1.2 μ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_apply μ).comp (continuous_fst.comp continuous_fst)).sub ((continuous_apply μ).comp (continuous_snd.comp continuous_fst)))
    have h2 : Continuous (fun q : (Momentum × Momentum) × ℝ => (-I * (q.2 : ℂ))) := continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)
    by_cases hμ : μ = 0
    · subst hμ; exact h1.add h2
    · simpa [Φ, realVecC, pureImagTime, hμ] using h1
  have hΦ0 (q : Momentum × Momentum) : Φ (q, 0) = realVecC (q.1 - q.2) := by
    dsimp [Φ]; rw [show pureImagTime 0 = 0 by ext μ; simp [pureImagTime], add_zero]
  have hft_add (ξ : Momentum) {ε : ℝ} (hε : 0 < ε) : realVecC ξ + pureImagTime ε ∈ ForwardTube := by
    have him : (fun μ => -((realVecC ξ + pureImagTime ε) μ).im) = fun μ => if μ = 0 then ε else 0 := by
      ext μ; by_cases hμ : μ = 0 <;> simp [realVecC, pureImagTime, hμ]
    change (fun μ => -((realVecC ξ + pureImagTime ε) μ).im) ∈ OpenForwardCone
    rw [him]; refine ⟨by simpa using hε, ?_⟩; rw [minkNormSq_eq]; simp; positivity
  obtain ⟨U, V, _, hV_open, hKU, h0V, hUV⟩ := generalized_tube_lemma hK_comp isCompact_singleton (isOpen_extendedTube_w4d.preimage hΦ_cont) (by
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
  have hseq_le (n : ℕ) : seq n ≤ ε₁ := le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show N₀ + 1 ≤ n + N₀ + 1 by omega))) hN₀.le
  have hseq_tend : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N₀)
  have hcont_n (n : ℕ) : Continuous (fun q : Momentum × Momentum => f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β) :=
    ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul
      (continuousOn_univ.mp (hW_cont.comp (hΦ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn fun q _ => forwardTube_subset_extendedTube (hft_add (q.1 - q.2) (hseq_pos n))))
  have hbd_n (n : ℕ) (q : Momentum × Momentum) : ‖f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β‖ ≤ C₀ * (‖f q.1‖ * ‖g q.2‖) := by
    by_cases hq : q ∈ K
    · have hbd : ‖bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β‖ ≤ C₀ := (hC (q, seq n) ⟨hq, (hseq_pos n).le, hseq_le n⟩).trans (le_max_left C 0)
      rw [norm_mul, norm_mul]; linarith [mul_le_mul_of_nonneg_left hbd (mul_nonneg (norm_nonneg (f q.1)) (norm_nonneg (g q.2)))]
    · by_cases hf0 : q.1 ∈ tsupport f
      · rw [image_eq_zero_of_notMem_tsupport (fun hg0 => hq ⟨hf0, hg0⟩), mul_zero, zero_mul, norm_zero]; positivity
      · rw [image_eq_zero_of_notMem_tsupport hf0, zero_mul, zero_mul, norm_zero]; positivity
  have hseq_eq (n : ℕ) :
      (∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν) =
      ∫ q : Momentum × Momentum, f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β ∂(volume.prod volume) := by
    rw [← pure_fubini_forwardTube_pairing S α β f g (hseq_pos n), show (fun x : Momentum => ∫ y : Momentum,
        f x * g y * S.laplaceKernel (realVecC (x - y) + pureImagTime (seq n)) α β) =
      fun x => ∫ y : Momentum, f x * g y * bhwExtend2Pt hρ S.laplaceKernel (Φ ((x, y), seq n)) α β from funext fun x =>
        integral_congr_ae (ae_of_all _ fun y => by dsimp only [Φ]; rw [hbhw.2.1 _ (hft_add (x - y) (hseq_pos n))])]
    exact (integral_prod _ (((f.integrable.norm.mul_prod g.integrable.norm).const_mul C₀).mono' (hcont_n n).aestronglyMeasurable (ae_of_all _ (hbd_n n)))).symm
  have htend_mom : Tendsto (fun n => ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) * S.M p α β ∂S.ν) atTop
      (𝓝 (∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * S.M p α β ∂S.ν)) :=
    tendsto_integral_of_dominated_convergence (fun p => ‖minkFourierNeg f p * minkFourierPos g p * S.M p α β‖)
      (fun n => (hint.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)))).aestronglyMeasurable).congr
        (ae_of_all _ fun p => by change (minkFourierNeg f p * minkFourierPos g p * S.M p α β) * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) = _; ring))
      hint.norm (fun n => by
        filter_upwards [S.ae_mem_closedForwardCone] with p hp
        rw [show minkFourierNeg f p * minkFourierPos g p * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) * S.M p α β =
          (minkFourierNeg f p * minkFourierPos g p * S.M p α β) * ((Real.exp (-seq n * p 0) : ℝ) : ℂ) by ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hseq_pos n, hp.1])))
      (by filter_upwards [S.ae_mem_closedForwardCone] with p _
          have h0 : Tendsto (fun n => -seq n * p 0) atTop (𝓝 0) := by simpa using hseq_tend.neg.mul_const (p 0)
          have hexp : Tendsto (fun n => ((Real.exp (-seq n * p 0) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
            simpa only [Function.comp_def, Complex.ofReal_one, Real.exp_zero] using (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h0
          simpa using ((tendsto_const_nhds (x := minkFourierNeg f p * minkFourierPos g p)).mul hexp).mul (tendsto_const_nhds (x := S.M p α β)))
  have htend_sp : Tendsto (fun n => ∫ q : Momentum × Momentum, f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (Φ (q, seq n)) α β ∂(volume.prod volume)) atTop
      (𝓝 (∫ q : Momentum × Momentum, f q.1 * g q.2 * bhwExtend2Pt hρ S.laplaceKernel (realVecC (q.1 - q.2)) α β ∂(volume.prod volume))) :=
    tendsto_integral_of_dominated_convergence (fun q => C₀ * (‖f q.1‖ * ‖g q.2‖))
      (fun n => (hcont_n n).aestronglyMeasurable) ((f.integrable.norm.mul_prod g.integrable.norm).const_mul C₀) (fun n => ae_of_all _ (hbd_n n)) (ae_of_all _ fun q => by
        by_cases hq : q ∈ K
        · have hΦt : Tendsto (fun n => Φ (q, seq n)) atTop (𝓝 (realVecC (q.1 - q.2))) := by
            rw [← hΦ0 q]; exact hΦ_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hseq_tend)
          exact tendsto_const_nhds.mul ((hW_cont.continuousAt (isOpen_extendedTube_w4d.mem_nhds (spacelike_mem_extendedTube (hsep q.1 hq.1 q.2 hq.2)))).tendsto.comp hΦt)
        · by_cases hf0 : q.1 ∈ tsupport f
          · simp only [image_eq_zero_of_notMem_tsupport (fun hg0 => hq ⟨hf0, hg0⟩), mul_zero, zero_mul]; exact tendsto_const_nhds
          · simp only [image_eq_zero_of_notMem_tsupport hf0, zero_mul]; exact tendsto_const_nhds)
  have hH_cont : ContinuousOn (fun ξ : Momentum => bhwExtend2Pt hρ S.laplaceKernel (realVecC ξ) α β) SpacelikeSet :=
    hW_cont.comp (continuous_pi fun μ => Complex.continuous_ofReal.comp (continuous_apply μ)).continuousOn fun _ => spacelike_mem_extendedTube
  rw [← integral_prod _ (integrable_mul_kernel_of_spacelike hf_supp hg_supp hsep hH_cont)]
  exact tendsto_nhds_unique htend_mom (by simpa only [← hseq_eq] using htend_sp)

/-- **Spacelike Boundary-Value Pairing (`W_-`)** for `PureSpectralData`. -/
theorem pure_bhw_boundary_pairing_minus {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (S : PureSpectralData ρ) (α β : Fin d) {f g : TestFn4D}
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hsep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet)
    (hint : Integrable (fun p : Momentum => minkFourierPos f p * minkFourierNeg g p * S.M p α β) S.ν) :
    (∫ p : Momentum, minkFourierPos f p * minkFourierNeg g p * S.M p α β ∂S.ν) =
      ∫ x : Momentum, ∫ y : Momentum, f x * g y * bhwExtend2Pt hρ S.laplaceKernel (realVecC (-(x - y))) α β := by
  have hsep' : ∀ y ∈ tsupport g, ∀ x ∈ tsupport f, (y - x) ∈ SpacelikeSet := fun y hy x hx => by
    rw [show y - x = -(x - y) by abel]; exact neg_mem_spacelikeSet (hsep x hx y hy)
  have hbhw := bargmann_hall_wightman_2pt hρ S.laplaceKernel_differentiableOn_forwardTube (fun A _ hz => S.laplace_real_covariant A hz)
  have hH_cont : ContinuousOn (fun ξ : Momentum => bhwExtend2Pt hρ S.laplaceKernel (realVecC ξ) α β) SpacelikeSet :=
    (hbhw.1 α β).continuousOn.comp (continuous_pi fun μ => Complex.continuous_ofReal.comp (continuous_apply μ)).continuousOn fun _ => spacelike_mem_extendedTube
  rw [show (∫ p, minkFourierPos f p * minkFourierNeg g p * S.M p α β ∂S.ν) = ∫ p, minkFourierNeg g p * minkFourierPos f p * S.M p α β ∂S.ν from integral_congr_ae (ae_of_all _ fun _ => by ring),
    pure_bhw_boundary_pairing_plus hρ S α β hg_supp hf_supp hsep' (hint.congr (ae_of_all _ fun _ => by ring)),
    integral_integral_swap (integrable_mul_kernel_of_spacelike hg_supp hf_supp hsep' hH_cont)]
  exact integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [show y - x = -(x - y) by abel]; ring))

/-! ### Section 2: Operator Locality ⇒ Jost Locality & Pure-Wightman 4D Spin–Statistics -/

private lemma pure_shrinking_bump_vanishes {Hfn : Momentum → ℂ} {ξ : Momentum} (hξ : ξ ∈ SpacelikeSet)
    (hH_cont : ContinuousOn Hfn SpacelikeSet)
    (hzero : ∀ {r : ℝ} (hr : 0 < r),
      (∀ x ∈ Metric.closedBall ξ r, ∀ y ∈ Metric.closedBall (0 : Momentum) r, (x - y) ∈ SpacelikeSet) →
      (∫ x : Momentum, ∫ y : Momentum, bumpTestFn ξ hr x * bumpTestFn 0 hr y * Hfn (x - y)) = 0) :
    Hfn ξ = 0 := by
  by_contra hne; set c : ℝ := ‖Hfn ξ‖; have hc : 0 < c := norm_pos_iff.mpr hne
  obtain ⟨r₁, hr₁, hsep₁⟩ := bumpTestFn_spacelike_nbhd hξ
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (isOpen_spacelikeSet.mem_nhds hξ)) (c / 2) (half_pos hc)
  let r : ℝ := min r₁ (δ / 3); have hr : 0 < r := lt_min hr₁ (by positivity)
  have hsep_r : ∀ x ∈ Metric.closedBall ξ r, ∀ y ∈ Metric.closedBall (0 : Momentum) r, (x - y) ∈ SpacelikeSet :=
    fun x hx y hy => hsep₁ x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx) y (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
  let f := bumpTestFn ξ hr; let g := bumpTestFn 0 hr
  have hsep_fg : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet :=
    fun x hx y hy => hsep_r x (bumpTestFn_tsupport_subset ξ hr hx) y (bumpTestFn_tsupport_subset 0 hr hy)
  have hIf := bumpTestFn_integral_pos ξ hr; have hIg := bumpTestFn_integral_pos 0 hr
  have hf_eq (x : Momentum) : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [f, (bumpTestFn_nonneg ξ hr x).2])
  have hg_eq (y : Momentum) : g y = ((g y).re : ℂ) := Complex.ext rfl (by simp [g, (bumpTestFn_nonneg 0 hr y).2])
  have hnorm_f (x : Momentum) : ‖f x‖ = (f x).re := by rw [hf_eq x, Complex.norm_real, Real.norm_of_nonneg (bumpTestFn_nonneg ξ hr x).1]; rfl
  have hnorm_g (y : Momentum) : ‖g y‖ = (g y).re := by rw [hg_eq y, Complex.norm_real, Real.norm_of_nonneg (bumpTestFn_nonneg 0 hr y).1]; rfl
  have hint_c : Integrable (fun q : Momentum × Momentum => f q.1 * g q.2 * Hfn ξ) (volume.prod volume) := (f.integrable.mul_prod g.integrable).mul_const (Hfn ξ)
  have hint_v := integrable_mul_kernel_of_spacelike (bumpTestFn_hasCompactSupport ξ hr) (bumpTestFn_hasCompactSupport 0 hr) hsep_fg hH_cont
  have hprod_0 : (∫ q : Momentum × Momentum, f q.1 * g q.2 * Hfn (q.1 - q.2) ∂(volume.prod volume)) = 0 := by rw [integral_prod _ hint_v]; exact hzero hr hsep_r
  have hprod_c : (∫ q : Momentum × Momentum, f q.1 * g q.2 * Hfn ξ ∂(volume.prod volume)) =
      (((∫ x : Momentum, (f x).re) * (∫ y : Momentum, (g y).re) : ℝ) : ℂ) * Hfn ξ := by
    rw [integral_mul_const, integral_prod_mul,
      show (∫ x, f x) = ((∫ x, (f x).re : ℝ) : ℂ) by
        rw [show (fun x => f x) = fun x => Complex.ofRealCLM (Complex.reCLM (f x)) from funext hf_eq,
          Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp f.integrable)]; rfl,
      show (∫ y, g y) = ((∫ y, (g y).re : ℝ) : ℂ) by
        rw [show (fun y => g y) = fun y => Complex.ofRealCLM (Complex.reCLM (g y)) from funext hg_eq,
          Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp g.integrable)]; rfl]
    push_cast; rfl
  have hdiff : ‖∫ q : Momentum × Momentum, f q.1 * g q.2 * Hfn ξ ∂(volume.prod volume)‖ ≤ (c / 2) * ((∫ x : Momentum, (f x).re) * (∫ y : Momentum, (g y).re)) := by
    rw [← sub_zero (∫ q, f q.1 * g q.2 * Hfn ξ ∂(volume.prod volume)), ← hprod_0, ← integral_sub hint_c hint_v]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_c.sub hint_v).norm ((f.integrable.norm.mul_prod g.integrable.norm).const_mul (c / 2)) fun q => ?_).trans_eq ?_)
    · change ‖f q.1 * g q.2 * Hfn ξ - f q.1 * g q.2 * Hfn (q.1 - q.2)‖ ≤ _; rw [← mul_sub, norm_mul, norm_mul]
      by_cases hq : q.1 ∈ tsupport f ∧ q.2 ∈ tsupport g
      · have hx := Metric.mem_closedBall.mp (bumpTestFn_tsupport_subset ξ hr hq.1)
        have hy := Metric.mem_closedBall.mp (bumpTestFn_tsupport_subset 0 hr hq.2)
        rw [dist_eq_norm] at hx hy; rw [sub_zero] at hy
        have htri : ‖(q.1 - q.2) - ξ‖ ≤ ‖q.1 - ξ‖ + ‖q.2‖ := by rw [show (q.1 - q.2) - ξ = (q.1 - ξ) + (-q.2) by abel]; simpa [norm_neg] using norm_add_le (q.1 - ξ) (-q.2)
        have hlt : ‖Hfn ξ - Hfn (q.1 - q.2)‖ ≤ c / 2 := by
          have := hclose (by rw [dist_eq_norm]; have : r ≤ δ / 3 := min_le_right _ _; linarith); rw [dist_comm, dist_eq_norm] at this; exact this.le
        linarith [mul_le_mul_of_nonneg_left hlt (mul_nonneg (norm_nonneg (f q.1)) (norm_nonneg (g q.2)))]
      · by_cases hf0 : q.1 ∈ tsupport f
        · rw [image_eq_zero_of_notMem_tsupport (fun hg0 => hq ⟨hf0, hg0⟩), norm_zero, mul_zero, zero_mul, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hf0, norm_zero, zero_mul, zero_mul, mul_zero]
    · rw [integral_const_mul, integral_prod_mul (f := fun x => ‖f x‖) (g := fun y => ‖g y‖)]; simp_rw [hnorm_f, hnorm_g]
  rw [hprod_c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hIf.le hIg.le)] at hdiff
  nlinarith [mul_pos hIf hIg]

private lemma pure_jost_locality_of_op_sign {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (ε : ℂ)
    (hop : ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g →
      F.field α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) + ε • F.fieldAdj β g (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩) = 0) :
    ∀ ξ ∈ SpacelikeSet,
      bhwExtend2Pt hρ F.spectralPlus.laplaceKernel (realVecC ξ) +
        ε • bhwExtend2Pt hρ F.spectralMinus.laplaceKernel (realVecC (-ξ)) = 0 := by
  have hbhw_p := bargmann_hall_wightman_2pt hρ F.spectralPlus.laplaceKernel_differentiableOn_forwardTube (fun A _ hz => F.spectralPlus.laplace_real_covariant A hz)
  have hbhw_m := bargmann_hall_wightman_2pt hρ F.spectralMinus.laplaceKernel_differentiableOn_forwardTube (fun A _ hz => F.spectralMinus.laplace_real_covariant A hz)
  intro ξ hξ; ext α β
  let Hp : Momentum → ℂ := fun ζ => bhwExtend2Pt hρ F.spectralPlus.laplaceKernel (realVecC ζ) α β
  let Hm : Momentum → ℂ := fun ζ => bhwExtend2Pt hρ F.spectralMinus.laplaceKernel (realVecC (-ζ)) α β
  let Hfn : Momentum → ℂ := fun ζ => Hp ζ + ε * Hm ζ
  have hrc : Continuous realVecC := continuous_pi fun μ => Complex.continuous_ofReal.comp (continuous_apply μ)
  have hHp_cont : ContinuousOn Hp SpacelikeSet := (hbhw_p.1 α β).continuousOn.comp hrc.continuousOn fun _ => spacelike_mem_extendedTube
  have hHm_cont : ContinuousOn Hm SpacelikeSet := (hbhw_m.1 α β).continuousOn.comp (hrc.comp continuous_neg).continuousOn fun _ h => spacelike_mem_extendedTube (neg_mem_spacelikeSet h)
  refine pure_shrinking_bump_vanishes hξ (hHp_cont.add (continuousOn_const.mul hHm_cont)) fun {r} hr hsep_r => ?_
  let f := bumpTestFn ξ hr; let g := bumpTestFn 0 hr
  have hf_s := bumpTestFn_hasCompactSupport ξ hr; have hg_s := bumpTestFn_hasCompactSupport 0 hr
  have hsep_fg : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet :=
    fun x hx y hy => hsep_r x (bumpTestFn_tsupport_subset ξ hr hx) y (bumpTestFn_tsupport_subset 0 hr hy)
  have hsp : SpacelikeSeparated f g := fun x y hx hy => hsep_fg x (subset_tsupport f hx) y (subset_tsupport g hy)
  have hinner0 : ⟪(F.Ω : H), ((F.field α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ +
      ε * ⟪(F.Ω : H), ((F.fieldAdj β g (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ = 0 := by
    simpa [inner_add_right, inner_smul_right] using congr_arg (fun v : H => ⟪F.Ω, v⟫_ℂ) (congr_arg Subtype.val (hop α β f g hsp))
  have ht1 : ⟪(F.Ω : H), ((F.field α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * F.spectralPlus.M p α β ∂F.spectralPlus.ν := by
    rw [← (F.twoPoint_plus α β f g).2, ← inner_conj_symm, F.field_adj_inner α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) ⟨F.Ω, F.Ω_mem_domain⟩, inner_conj_symm]
  have ht2 : ⟪(F.Ω : H), ((F.fieldAdj β g (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierPos f p * minkFourierNeg g p * F.spectralMinus.M p α β ∂F.spectralMinus.ν := by
    rw [← (F.twoPoint_minus α β f g).2]
    have h := F.field_adj_inner β (conjTestFn g) ⟨F.Ω, F.Ω_mem_domain⟩ (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩)
    rw [conjTestFn_self] at h; rw [h]
  rw [ht1, ht2, pure_bhw_boundary_pairing_plus hρ F.spectralPlus α β hf_s hg_s hsep_fg (F.twoPoint_plus α β f g).1,
    pure_bhw_boundary_pairing_minus hρ F.spectralMinus α β hf_s hg_s hsep_fg (F.twoPoint_minus α β f g).1] at hinner0
  have hint_p := integrable_mul_kernel_of_spacelike hf_s hg_s hsep_fg hHp_cont
  have hint_m := integrable_mul_kernel_of_spacelike hf_s hg_s hsep_fg hHm_cont
  rw [← hinner0, ← integral_prod _ hint_p, ← integral_prod _ hint_m, ← integral_const_mul,
    ← integral_add hint_p (hint_m.const_mul ε), ← integral_prod _ (integrable_mul_kernel_of_spacelike hf_s hg_s hsep_fg (hHp_cont.add (continuousOn_const.mul hHm_cont)))]
  exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ => by dsimp only [Hfn, Pi.add_apply, Pi.mul_apply]; ring)

/-- **Pure-Wightman 4D Spin–Statistics Theorem (Bosons):** Zero spectral-data, extended-tube, or
2-point locality axioms. -/
theorem spin_statistics_4d_from_pure_wightman_boson {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (heven : Even ρ.parity) (hanti : PureOpSpacelikeAnticomm F) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  spin_statistics_4d_boson_anticomm_vanishes (F.toWightmanField4D hρ) heven fun ξ hξ => by
    simpa [PureWightmanField4D.toWightmanField4D, kallenLehmannTwoPoint_of_pureSpectral] using
      pure_jost_locality_of_op_sign hρ F 1 (fun α β f g hsp => by simpa using hanti α β f g hsp ⟨F.Ω, F.Ω_mem_domain⟩) ξ hξ

/-- **Pure-Wightman 4D Spin–Statistics Theorem (Fermions):** Zero spectral-data, extended-tube, or
2-point locality axioms. -/
theorem spin_statistics_4d_from_pure_wightman_fermion {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (hodd : Odd ρ.parity) (hcomm : PureOpSpacelikeComm F) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  spin_statistics_4d_fermion_comm_vanishes (F.toWightmanField4D hρ) hodd fun ξ hξ => by
    simpa [PureWightmanField4D.toWightmanField4D, kallenLehmannTwoPoint_of_pureSpectral, sub_eq_add_neg] using
      pure_jost_locality_of_op_sign hρ F (-1) (fun α β f g hsp => by simpa [sub_eq_add_neg] using hcomm α β f g hsp ⟨F.Ω, F.Ω_mem_domain⟩) ξ hξ

/-- **Pure-Wightman 4D Spin–Statistics Theorem (General `(j₁, j₂)` Spinors):** Applies to every
`generalSpinorRep n₁ n₂` from raw Wightman axioms alone. -/
theorem spin_statistics_4d_from_pure_wightman_general {n₁ n₂ : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D (generalSpinorRep n₁ n₂) H)
    (hwrong : (Even (n₁ + n₂) ∧ PureOpSpacelikeAnticomm F) ∨ (Odd (n₁ + n₂) ∧ PureOpSpacelikeComm F)) :
    ∀ (α : Fin (2 ^ n₁ * 2 ^ n₂)) (f : TestFn4D),
      F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
  rcases hwrong with ⟨he, ha⟩ | ⟨ho, hc⟩
  · exact spin_statistics_4d_from_pure_wightman_boson (isHolomorphicSpinorRep_general n₁ n₂) F (by rwa [generalSpinorRep_parity]) ha
  · exact spin_statistics_4d_from_pure_wightman_fermion (isHolomorphicSpinorRep_general n₁ n₂) F (by rwa [generalSpinorRep_parity]) hc

/-! ### Section 3: Non-Vacuity Witness & Master Theorem -/

/-- **Direct Spin–Statistics Exclusion of Anticommutation on the Free Massive Scalar Field:**
Proved directly via `spin_statistics_4d_from_pure_wightman_boson`. -/
theorem freeScalarPureWightmanField_not_anticomm {m : ℝ} (hm : 0 < m) :
    ¬ PureOpSpacelikeAnticomm (freeScalarPureWightmanField hm) := by
  intro hanti
  obtain ⟨f₀, hpos⟩ := freeScalarPureWightmanField_nontrivial hm
  have h0 := (spin_statistics_4d_from_pure_wightman_boson isHolomorphicSpinorRep_scalar
    (freeScalarPureWightmanField hm) (by simp [scalarSpinorRep]) hanti 0 f₀).1
  rw [h0, ZeroMemClass.coe_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Master Theorem (Pure-Wightman SNAG → BHW → 4D Spin–Statistics & Infinite-Dimensional Witness):**
Bundles the unconditional 4D Spin–Statistics theorem for bosons, fermions, and all general `(j₁, j₂)`
spinors directly from raw `PureWightmanField4D` axioms (SNAG spectral condition + Schwartz continuity
+ real Poincaré covariance, with zero spectral-data, extended-tube, or 2-point locality axioms),
together with the infinite-dimensional 4D free massive Klein–Gordon non-vacuity witness. -/
theorem pure_wightman_snag_spin_statistics_4d_master :
    (∀ {d : ℕ} {ρ : SpinorRep d}, IsHolomorphicSpinorRep ρ → ∀ {H : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : PureWightmanField4D ρ H), Even ρ.parity → PureOpSpacelikeAnticomm F →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (∀ {d : ℕ} {ρ : SpinorRep d}, IsHolomorphicSpinorRep ρ → ∀ {H : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : PureWightmanField4D ρ H), Odd ρ.parity → PureOpSpacelikeComm F →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (∀ {n₁ n₂ : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : PureWightmanField4D (generalSpinorRep n₁ n₂) H),
      ((Even (n₁ + n₂) ∧ PureOpSpacelikeAnticomm F) ∨ (Odd (n₁ + n₂) ∧ PureOpSpacelikeComm F)) →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (∀ {m : ℝ} (hm : 0 < m), CompleteSpace (BosonicFockHilbert m) ∧ ¬ FiniteDimensional ℂ (BosonicFockHilbert m) ∧
      PureOpSpacelikeComm (freeScalarPureWightmanField hm) ∧
      (∃ f₀ : TestFn4D, 0 < ‖((freeScalarPureWightmanField hm).field 0 f₀ ⟨(freeScalarPureWightmanField hm).Ω,
        (freeScalarPureWightmanField hm).Ω_mem_domain⟩ : BosonicFockHilbert m)‖) ∧
      ¬ PureOpSpacelikeAnticomm (freeScalarPureWightmanField hm)) :=
  ⟨fun hρ _ _ _ _ F he ha => spin_statistics_4d_from_pure_wightman_boson hρ F he ha,
   fun hρ _ _ _ _ F ho hc => spin_statistics_4d_from_pure_wightman_fermion hρ F ho hc,
   fun F hw => spin_statistics_4d_from_pure_wightman_general F hw,
   fun {m} hm => ⟨bosonicFockHilbert_complete m, bosonicFockHilbert_infiniteDimensional hm,
     freeScalarPureWightmanField_comm hm, freeScalarPureWightmanField_nontrivial hm,
     freeScalarPureWightmanField_not_anticomm hm⟩⟩

end
end EverythingIsALie.Spacetime.Wightman
