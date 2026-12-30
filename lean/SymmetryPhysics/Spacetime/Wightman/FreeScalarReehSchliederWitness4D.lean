/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalar01CPT4D

/-!
# Free Massive Scalar Difference-Variable Witness for 4D Reeh–Schlieder `hfl`

Verifies that the full local 4D free massive scalar field `freeScalarWightmanField hm` (`m > 0`)
satisfies the difference-variable Fourier–Laplace hypothesis of
`ReehSchlieder4D.reeh_schlieder_wightman_cyclicity` on all shifted 2-point vacuum correlations
in `shiftGapConfig a = ![a 0, a 1 - a 0]`, and is strictly non-constant in the shift `a`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

private lemma continuous_minkFourierPos_rs (h : TestFn4D) : Continuous (minkFourierPos h) :=
  continuous_of_dominated (bound := fun x : Momentum => ‖h x‖)
    (fun p => (h.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
    (fun p => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    h.integrable.norm (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))

private lemma minkFourierPos_trans_eq (a p : Momentum) (f : TestFn4D) :
    minkFourierPos (poincareTestAct (poincareTrans a) f) p =
      Complex.exp (I * (minkDot p a : ℂ)) * minkFourierPos f p := by
  unfold minkFourierPos
  have hact : ∀ x : Momentum, poincareTestAct (poincareTrans a) f x = f (x - a) := fun x => by
    rw [poincareTestAct_apply]; simp [poincareTrans, sl2Act_one]
  simp_rw [hact]
  have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun x : Momentum => f (x - a) * Complex.exp (I * (minkDot p x : ℂ))) (-a)
  have htr' : ∫ x : Momentum, f (x - a) * Complex.exp (I * (minkDot p x : ℂ)) =
      ∫ y : Momentum, f y * Complex.exp (I * (minkDot p (y + a) : ℂ)) := by
    rw [← htr]; refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [sub_neg_eq_add]
  rw [htr', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hlin : (minkDot p (y + a) : ℂ) = (minkDot p y : ℂ) + (minkDot p a : ℂ) := by
    simp only [minkDot, Pi.add_apply]; push_cast; ring
  dsimp only; rw [hlin, mul_add, Complex.exp_add]; ring

private lemma star_minkFourierPos_conj (f : TestFn4D) (p : Momentum) :
    star (minkFourierPos (conjTestFn f) p) = minkFourierPos f (-p) := by
  unfold minkFourierPos
  have hstar : star (∫ x : Momentum, conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ))) =
      ∫ x : Momentum, star (conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ))) := by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm (μ := volume)
      (φ := fun x : Momentum => conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ)))).symm
  rw [hstar]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [Complex.star_def, map_mul, ← Complex.star_def, conjTestFn_apply, star_star,
    Complex.star_def, ← Complex.exp_conj]
  congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, minkDot, Pi.neg_apply]; push_cast; ring

private lemma minkFourierPos_conj_neg_mul (f : TestFn4D) (p : Momentum) :
    minkFourierPos (conjTestFn f) (-p) * minkFourierPos f p = ((‖minkFourierPos f p‖ ^ 2 : ℝ) : ℂ) := by
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  have hst : minkFourierPos (conjTestFn f) (-p) = star (minkFourierPos f p) := by
    simpa [hcc] using (star_minkFourierPos_conj (conjTestFn f) p).symm
  rw [hst, Complex.star_def, Complex.conj_mul']; push_cast; rfl

private lemma integrable_minkFourierPos_prod_onShell {m : ℝ} (hm : 0 < m) (f₀ f₁ : TestFn4D) :
    Integrable (fun p : Momentum => minkFourierPos f₀ (-p) * minkFourierPos f₁ p) (onShellMomentumMeasure hm) := by
  have hcont : Continuous fun p : Momentum => minkFourierPos f₀ (-p) * minkFourierPos f₁ p :=
    ((continuous_minkFourierPos_rs f₀).comp continuous_neg).mul (continuous_minkFourierPos_rs f₁)
  rw [onShellMomentumMeasure, integrable_map_measure hcont.aestronglyMeasurable
    (continuous_onShellFourMom_cpt hm).measurable.aemeasurable]
  have hint := (memLp_fourierOnShell_schwartz hm (conjTestFn f₀)).star.integrable_mul
    (memLp_fourierOnShell_schwartz hm f₁)
  refine hint.congr (ae_of_all _ fun q => ?_)
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.star_apply, fourierOnShell, schwartzToFreeTestFn]
  rw [← minkFourierPos_eq_fourier4D, ← minkFourierPos_eq_fourier4D, star_minkFourierPos_conj]

private lemma integrable_norm_sq_minkFourierPos_onShell {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    Integrable (fun p : Momentum => (‖minkFourierPos f p‖ ^ 2 : ℝ)) (onShellMomentumMeasure hm) := by
  have h := (integrable_minkFourierPos_prod_onShell hm (conjTestFn f) f).re
  refine h.congr (ae_of_all _ fun p => ?_)
  change (minkFourierPos (conjTestFn f) (-p) * minkFourierPos f p).re = ‖minkFourierPos f p‖ ^ 2
  rw [minkFourierPos_conj_neg_mul, Complex.ofReal_re]

private lemma wightman_twoPoint_foldr_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : WightmanField4D scalarSpinorRep H) (f₀ f₁ : TestFn4D) (a : Fin 2 → Momentum) :
    ⟪F.Ω, ((List.ofFn fun k : Fin 2 => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (![f₀, f₁] k))).foldr
      (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩ : F.domain).1⟫_ℂ =
    ⟪(F.fieldAdj 0 (conjTestFn (poincareTestAct (poincareTrans (a 0)) f₀)) ⟨F.Ω, F.Ω_mem_domain⟩ : H),
      (F.field 0 (poincareTestAct (poincareTrans (a 1)) f₁) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hadj := F.field_adj_inner 0 (poincareTestAct (poincareTrans (a 0)) f₀)
    (F.field 0 (poincareTestAct (poincareTrans (a 1)) f₁) ⟨F.Ω, F.Ω_mem_domain⟩) ⟨F.Ω, F.Ω_mem_domain⟩
  rw [← inner_conj_symm, hadj, inner_conj_symm]

private lemma freeScalarWightmanField_field_vac {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ((freeScalarWightmanField hm).field 0 f
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ : BosonicFockHilbert m) =
    (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) := rfl

private lemma freeScalarWightmanField_fieldAdj_vac {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ((freeScalarWightmanField hm).fieldAdj 0 f
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ : BosonicFockHilbert m) =
    (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) := rfl

private lemma norm_sq_eq_re_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : H) :
    (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

private lemma re_ofReal_mul_exp_I (r θ : ℝ) : ((r : ℂ) * Complex.exp (I * (θ : ℂ))).re = r * Real.cos θ := by
  rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma re_integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) :
    (∫ x, ((g x : ℝ) : ℂ) ∂μ).re = ∫ x, g x ∂μ := by
  change Complex.reCLM (∫ x, Complex.ofRealCLM (g x) ∂μ) = ∫ x, g x ∂μ
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM (Complex.ofRealCLM.integrable_comp hg)]
  exact integral_congr_ae (ae_of_all _ fun _ => Complex.ofReal_re _)

private lemma freeScalar_twoPoint_inner_shifted {m : ℝ} (hm : 0 < m) (f₀ f₁ : TestFn4D) (a : Fin 2 → Momentum) :
    ⟪(freeScalarDomainOp hm (conjTestFn (poincareTestAct (poincareTrans (a 0)) f₀))
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m),
      (freeScalarDomainOp hm (poincareTestAct (poincareTrans (a 1)) f₁)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)⟫_ℂ =
    ∫ p : Momentum, (minkFourierPos f₀ (-p) * minkFourierPos f₁ p) *
      Complex.exp (I * (minkDot p (a 1 - a 0) : ℂ)) ∂(onShellMomentumMeasure hm) := by
  rw [freeScalar01_twoPoint_inner hm]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [minkFourierPos_trans_eq (a 0) (-p) f₀, minkFourierPos_trans_eq (a 1) p f₁]
  have hdot : (minkDot (-p) (a 0) : ℂ) + (minkDot p (a 1) : ℂ) = (minkDot p (a 1 - a 0) : ℂ) := by
    simp only [minkDot, Pi.neg_apply, Pi.sub_apply]; push_cast; ring
  calc (Complex.exp (I * (minkDot (-p) (a 0) : ℂ)) * minkFourierPos f₀ (-p)) *
        (Complex.exp (I * (minkDot p (a 1) : ℂ)) * minkFourierPos f₁ p)
      = (minkFourierPos f₀ (-p) * minkFourierPos f₁ p) *
        (Complex.exp (I * (minkDot (-p) (a 0) : ℂ)) * Complex.exp (I * (minkDot p (a 1) : ℂ))) := by ring
    _ = (minkFourierPos f₀ (-p) * minkFourierPos f₁ p) * Complex.exp (I * (minkDot p (a 1 - a 0) : ℂ)) := by
        rw [← Complex.exp_add, ← mul_add, hdot]

private lemma onShell_exp_integral_nonconstant {m : ℝ} (hm : 0 < m) (f : TestFn4D)
    (hf_pos : 0 < ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖) :
    ∃ a₁ : Momentum,
      ∫ p : Momentum, (minkFourierPos (conjTestFn f) (-p) * minkFourierPos f p) *
          Complex.exp (I * (minkDot p (a₁ - 0) : ℂ)) ∂(onShellMomentumMeasure hm) ≠
        ∫ p : Momentum, (minkFourierPos (conjTestFn f) (-p) * minkFourierPos f p) *
          Complex.exp (I * (minkDot p ((0 : Momentum) - 0) : ℂ)) ∂(onShellMomentumMeasure hm) := by
  have hint_sq := integrable_norm_sq_minkFourierPos_onShell hm f
  have hcont_m := continuous_minkFourierPos_rs f
  by_contra hall; push Not at hall
  have hzero_im : ∀ t : ℝ,
      ∫ p : Momentum, (‖minkFourierPos f p‖ ^ 2 : ℝ) * (1 - Real.cos (t * p 0)) ∂(onShellMomentumMeasure hm) = 0 := fun t => by
    have ht := congr_arg Complex.re (hall ![t, 0, 0, 0])
    simp_rw [minkFourierPos_conj_neg_mul f] at ht
    have hdot_t (p : Momentum) : minkDot p (![t, 0, 0, 0] - 0) = t * p 0 := by simp [minkDot]; ring
    have hdot_0 (p : Momentum) : minkDot p ((0 : Momentum) - 0) = 0 := by simp [minkDot]
    simp_rw [hdot_t, hdot_0] at ht
    have hint_c : Integrable (fun p : Momentum => ((‖minkFourierPos f p‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((t * p 0 : ℝ) : ℂ)))
        (onShellMomentumMeasure hm) :=
      hint_sq.mono' (((Complex.continuous_ofReal.comp (hcont_m.norm.pow 2)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_apply 0)))))).aestronglyMeasurable) (ae_of_all _ fun p => by
            rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)])
    have hre1 : (∫ p : Momentum, ((‖minkFourierPos f p‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((t * p 0 : ℝ) : ℂ)) ∂(onShellMomentumMeasure hm)).re =
        ∫ p : Momentum, (‖minkFourierPos f p‖ ^ 2 : ℝ) * Real.cos (t * p 0) ∂(onShellMomentumMeasure hm) := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      exact re_ofReal_mul_exp_I (‖minkFourierPos f p‖ ^ 2) (t * p 0)
    have hre0 : (∫ p : Momentum, ((‖minkFourierPos f p‖ ^ 2 : ℝ) : ℂ) * Complex.exp (I * ((0 : ℝ) : ℂ)) ∂(onShellMomentumMeasure hm)).re =
        ∫ p : Momentum, (‖minkFourierPos f p‖ ^ 2 : ℝ) ∂(onShellMomentumMeasure hm) := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact re_integral_ofReal hint_sq
    rw [hre1, hre0] at ht
    have hint_cos : Integrable (fun p : Momentum => (‖minkFourierPos f p‖ ^ 2 : ℝ) * Real.cos (t * p 0))
        (onShellMomentumMeasure hm) :=
      hint_sq.mono' ((hcont_m.norm.pow 2).mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_apply 0)))).aestronglyMeasurable (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
    have hsub := integral_sub hint_sq hint_cos
    have heq : (fun p : Momentum => (‖minkFourierPos f p‖ ^ 2 : ℝ) * (1 - Real.cos (t * p 0))) =
        fun p => (‖minkFourierPos f p‖ ^ 2 : ℝ) - (‖minkFourierPos f p‖ ^ 2 : ℝ) * Real.cos (t * p 0) :=
      funext fun p => by ring
    rw [heq, hsub, sub_eq_zero]; exact ht.symm
  have hnorm_pos : 0 < ∫ p : Momentum, (‖minkFourierPos f p‖ ^ 2 : ℝ) ∂(onShellMomentumMeasure hm) := by
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    have hvac_eq : (freeScalarDomainOp hm (conjTestFn (conjTestFn f))
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) =
        (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) :=
      congr_arg (fun g => (freeScalarDomainOp hm g ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)) hcc
    have hsq1 : ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ ^ 2 =
        (∫ p : Momentum, minkFourierPos (conjTestFn f) (-p) * minkFourierPos f p ∂(onShellMomentumMeasure hm)).re :=
      (norm_sq_eq_re_inner_self _).symm.trans
        ((congr_arg (fun v => (⟪v, (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)⟫_ℂ).re) hvac_eq).symm.trans
          (congr_arg Complex.re (freeScalar01_twoPoint_inner hm (conjTestFn f) f)))
    have hsq2 : (∫ p : Momentum, minkFourierPos (conjTestFn f) (-p) * minkFourierPos f p ∂(onShellMomentumMeasure hm)).re =
        ∫ p : Momentum, (‖minkFourierPos f p‖ ^ 2 : ℝ) ∂(onShellMomentumMeasure hm) := by
      simp_rw [minkFourierPos_conj_neg_mul f]
      exact re_integral_ofReal hint_sq
    exact (sq_pos_of_pos hf_pos).trans_eq (hsq1.trans hsq2)
  have hae_cos : ∀ q : ℚ, ∀ᵐ p ∂(onShellMomentumMeasure hm),
      (‖minkFourierPos f p‖ ^ 2 : ℝ) * (1 - Real.cos ((q : ℝ) * p 0)) = 0 := fun q => by
    have hnn : ∀ p : Momentum, 0 ≤ (‖minkFourierPos f p‖ ^ 2 : ℝ) * (1 - Real.cos ((q : ℝ) * p 0)) := fun p =>
      mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one ((q : ℝ) * p 0)])
    have hint_q : Integrable (fun p : Momentum => (‖minkFourierPos f p‖ ^ 2 : ℝ) * (1 - Real.cos ((q : ℝ) * p 0)))
        (onShellMomentumMeasure hm) :=
      (hint_sq.const_mul 2).mono' ((hcont_m.norm.pow 2).mul (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul (continuous_apply 0))))).aestronglyMeasurable (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (hnn p)]
          have : 1 - Real.cos ((q : ℝ) * p 0) ≤ 2 := by linarith [Real.neg_one_le_cos ((q : ℝ) * p 0)]
          nlinarith [sq_nonneg ‖minkFourierPos f p‖])
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hint_q).mp (hzero_im q)
  have hae_all : ∀ᵐ p ∂(onShellMomentumMeasure hm), ‖minkFourierPos f p‖ ^ 2 = 0 := by
    have hp0_pos : ∀ᵐ p ∂(onShellMomentumMeasure hm), 0 < p 0 := by
      rw [onShellMomentumMeasure, ae_map_iff (continuous_onShellFourMom_cpt hm).measurable.aemeasurable
        (isOpen_lt continuous_const (continuous_apply 0)).measurableSet]
      exact ae_of_all _ fun q => by rw [onShellFourMom_zero]; exact omegaMass_pos_cpt hm q
    filter_upwards [ae_all_iff.mpr hae_cos, hp0_pos] with p hp hpos
    by_contra hne
    have hcos1 : ∀ q : ℚ, Real.cos ((q : ℝ) * p 0) = 1 := fun q => by
      rcases mul_eq_zero.mp (hp q) with h0 | h1
      · exact absurd h0 hne
      · linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Real.pi / (2 * p 0) < 3 * Real.pi / (2 * p 0) from
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity))
    have hlo : Real.pi / 2 < (q : ℝ) * p 0 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * p 0)).mp hq1; linarith
    have hhi : (q : ℝ) * p 0 < Real.pi + Real.pi / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * p 0)).mp hq2; linarith
    have hneg : Real.cos ((q : ℝ) * p 0) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi
    linarith [hcos1 q]
  have hzero := integral_eq_zero_of_ae hae_all
  linarith

private lemma freeScalar_twoPoint_vac_eq {m : ℝ} (hm : 0 < m) (f₀ f₁ : TestFn4D) (a : Fin 2 → Momentum) :
    ⟪(freeScalarWightmanField hm).Ω,
      ((List.ofFn fun k : Fin 2 => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (![f₀, f₁] k))).foldr
        (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
        (freeScalarWightmanField hm).domain).1⟫_ℂ =
    ∫ p : Momentum, (minkFourierPos f₀ (-p) * minkFourierPos f₁ p) *
      Complex.exp (I * (minkDot p (a 1 - a 0) : ℂ)) ∂(onShellMomentumMeasure hm) :=
  (wightman_twoPoint_foldr_eq (freeScalarWightmanField hm) f₀ f₁ a).trans
    ((congr_arg₂ (fun u v : BosonicFockHilbert m => ⟪u, v⟫_ℂ)
      (freeScalarWightmanField_fieldAdj_vac hm _) (freeScalarWightmanField_field_vac hm _)).trans
      (freeScalar_twoPoint_inner_shifted hm f₀ f₁ a))

private lemma freeScalar_shiftGap_nonconstant {m : ℝ} (hm : 0 < m) :
    ∃ (f₀ f₁ : TestFn4D) (a₁ : Momentum),
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun k : Fin 2 => ((0 : Fin 1), poincareTestAct (poincareTrans (![0, a₁] k)) (![f₀, f₁] k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ ≠
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun k : Fin 2 => ((0 : Fin 1), poincareTestAct (poincareTrans (![0, 0] k)) (![f₀, f₁] k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ :=
  Exists.elim (freeScalarWightmanField_nontrivial hm) fun f hf_pos =>
    Exists.elim (onShell_exp_integral_nonconstant hm f hf_pos) fun a₁ ha₁ =>
      ⟨conjTestFn f, f, a₁, fun heq => ha₁ ((freeScalar_twoPoint_vac_eq hm (conjTestFn f) f ![0, a₁]).symm.trans
        (heq.trans (freeScalar_twoPoint_vac_eq hm (conjTestFn f) f ![0, 0])))⟩

/-- **Non-Constant Free-Field Witness for Difference-Variable Reeh–Schlieder `hfl`:**
For the full local 4D free massive scalar field `freeScalarWightmanField hm` (`m > 0`),
every pair of test functions `f₀, f₁ : TestFn4D` satisfies the difference-variable Fourier–Laplace
representation `⟪Ω, φ(f₀^{a₀}) φ(f₁^{a₁}) Ω⟫_ℂ = fourierLaplace 2 μ g (ofRealConfig (shiftGapConfig a))`
with `μ` supported on `(ClosedForwardCone)^2` and `Integrable g μ`; moreover, there exist
`f₀, f₁` and a shift `a₁` where the correlation is strictly non-constant in `a`. -/
theorem freeScalar_shiftGap_fourierLaplace_witness {m : ℝ} (hm : 0 < m) :
    (∀ f₀ f₁ : TestFn4D,
      ∃ (μ : Measure (Fin 2 → Momentum)) (g : (Fin 2 → Momentum) → ℂ),
        μ (ClosedForwardConeConfig 2)ᶜ = 0 ∧ Integrable g μ ∧
        ∀ a : Fin 2 → Momentum,
          ⟪(freeScalarWightmanField hm).Ω,
            ((List.ofFn fun k : Fin 2 => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (![f₀, f₁] k))).foldr
              (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
              ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
              (freeScalarWightmanField hm).domain).1⟫_ℂ =
          fourierLaplace 2 μ g (ofRealConfig (shiftGapConfig a))) ∧
    (∃ (f₀ f₁ : TestFn4D) (a₁ : Momentum),
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun k : Fin 2 => ((0 : Fin 1), poincareTestAct (poincareTrans (![0, a₁] k)) (![f₀, f₁] k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ ≠
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun k : Fin 2 => ((0 : Fin 1), poincareTestAct (poincareTrans (![0, 0] k)) (![f₀, f₁] k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ) := by
  refine ⟨?_, freeScalar_shiftGap_nonconstant hm⟩
  let emb : Momentum → (Fin 2 → Momentum) := fun p => ![0, p]
  have hemb_cont : Continuous emb := continuous_pi fun k => by fin_cases k; exact continuous_const; exact continuous_id
  let μ : Measure (Fin 2 → Momentum) := Measure.map emb (onShellMomentumMeasure hm)
  have hsupp : μ (ClosedForwardConeConfig 2)ᶜ = 0 := by
    rw [Measure.map_apply hemb_cont.measurable (closedForwardConeConfig_measurable 2).compl]
    have hpre : emb ⁻¹' (ClosedForwardConeConfig 2)ᶜ ⊆ ClosedForwardConeᶜ := fun p hp hp_mem =>
      hp fun k => by
        fin_cases k
        · exact ⟨le_rfl, by simp [emb, minkowskiQuad]⟩
        · simpa [emb, ← closedForwardCone_eq] using hp_mem
    exact measure_mono_null hpre (onShellMomentumMeasure_support hm)
  intro f₀ f₁
  let g : (Fin 2 → Momentum) → ℂ := fun q => minkFourierPos f₀ (-q 1) * minkFourierPos f₁ (q 1)
  have hg_cont : Continuous g :=
    ((continuous_minkFourierPos_rs f₀).comp (continuous_neg.comp (continuous_apply 1))).mul
      ((continuous_minkFourierPos_rs f₁).comp (continuous_apply 1))
  have hg_int : Integrable g μ := by
    rw [integrable_map_measure hg_cont.aestronglyMeasurable hemb_cont.measurable.aemeasurable]
    exact integrable_minkFourierPos_prod_onShell hm f₀ f₁
  refine ⟨μ, g, hsupp, hg_int, fun a => (freeScalar_twoPoint_vac_eq hm f₀ f₁ a).trans ?_⟩
  unfold fourierLaplace
  have hcont_int : Continuous fun q : Fin 2 → Momentum =>
      g q * Complex.exp (I * ∑ k : Fin 2, minkowskiBilinC (ofRealVec (q k)) (ofRealConfig (shiftGapConfig a) k)) :=
    hg_cont.mul (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => by
      have hq (μ : Fin 4) : Continuous fun q : Fin 2 → Momentum => (q k μ : ℂ) :=
        Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply k))
      unfold minkowskiBilinC ofRealVec
      exact (((hq 0).mul continuous_const).sub ((hq 1).mul continuous_const)).sub
        ((hq 2).mul continuous_const) |>.sub ((hq 3).mul continuous_const))))
  rw [MeasureTheory.integral_map hemb_cont.measurable.aemeasurable hcont_int.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [g, emb]
  congr 2
  rw [Fin.sum_univ_two]
  have h0 : minkowskiBilinC (ofRealVec (0 : Momentum)) (ofRealConfig (shiftGapConfig a) 0) = 0 := by
    simp [minkowskiBilinC, ofRealVec]
  have h1 : minkowskiBilinC (ofRealVec p) (ofRealConfig (shiftGapConfig a) 1) = (minkDot p (a 1 - a 0) : ℂ) := by
    simp [minkowskiBilinC, ofRealConfig, shiftGapConfig, ofRealVec, minkDot]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zero_add]

end
end SymmetryPhysics.Spacetime.Wightman
