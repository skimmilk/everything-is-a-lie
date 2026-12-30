/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.TranslationFactorization

/-!
# Normalized Compactly Supported 4D Smooth Bumps and Product Approximate Identities

Provides explicit normalized compactly supported real-valued Schwartz bumps `bump4D c hr : TestFn4D`
centered at `c : Momentum` and supported in `Metric.closedBall c r`, together with:
1. Pointwise support, nonnegativity, strict positive lower bound on `Metric.ball c (r / 4)`,
   and unit integral `∫ u, bump4D c hr u = 1`.
2. Single-variable Minkowski Fourier inversion `minkFourierPos_inv1` on `TestFn4D`.
3. Product approximate-identity convergence `integral_prod_bump4D_tendsto` on `(Fin k → Momentum)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric Complex

noncomputable section

private def rawBump4D (r : ℝ) (u : Momentum) : ℝ :=
  Real.smoothTransition (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) / r ^ 2)

private lemma contDiff_rawBump4D (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rawBump4D r) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun u : Momentum => u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    have hcoord (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun u : Momentum => u μ ^ 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).pow 2
    exact (((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (hsq.div_const (r ^ 2)))

private lemma rawBump4D_eq_zero_of_norm_ge {r : ℝ} (hr : 0 < r) {u : Momentum} (hu : r ≤ ‖u‖) :
    rawBump4D r u = 0 := by
  have hle : ‖u‖ ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    have hpi : ‖u‖ ≤ Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        fin_cases μ <;> dsimp <;>
          nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    have hsq := pow_le_pow_left₀ (norm_nonneg u) hpi 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hge1 : 1 ≤ (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) / r ^ 2 :=
    (one_le_div (pow_pos hr 2)).mpr (by nlinarith [norm_nonneg u])
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma hasCompactSupport_rawBump4D {r : ℝ} (hr : 0 < r) : HasCompactSupport (rawBump4D r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) r) fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt; exact hu (rawBump4D_eq_zero_of_norm_ge hr hlt.le)

private lemma integral_rawBump4D_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ u : Momentum, rawBump4D r u :=
  (contDiff_rawBump4D r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_rawBump4D hr) (fun _ => Real.smoothTransition.nonneg _) (x := 0)
    (by simp [rawBump4D, Real.smoothTransition.one_of_one_le le_rfl])

/-- Normalized real-valued smooth bump on `Momentum` supported in `closedBall 0 r` with integral `1`. -/
def bump4DZero {r : ℝ} (hr : 0 < r) : TestFn4D :=
  let c : ℝ := (∫ u : Momentum, rawBump4D r u)⁻¹
  { toFun := fun u => ((c * rawBump4D r u : ℝ) : ℂ)
    smooth' := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_rawBump4D r))
    decay' := fun k n => by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Momentum => ((c * rawBump4D r y : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := c)).mul (contDiff_rawBump4D r))
      have hcont : Continuous fun u : Momentum =>
          ‖u‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => ((c * rawBump4D r y : ℝ) : ℂ)) u‖ :=
        (continuous_norm.pow k).mul ((hcd.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Momentum) (r + 1)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun u => ?_⟩
      by_cases hu : ‖u‖ ≤ r + 1
      · have hbd := hC u (by rwa [Metric.mem_closedBall, dist_zero_right])
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg u) k) (norm_nonneg _))] at hbd
        exact hbd.trans (le_max_left _ _)
      · push Not at hu
        have hev : (fun y : Momentum => ((c * rawBump4D r y : ℝ) : ℂ)) =ᶠ[𝓝 u] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : r < ‖u‖))
            fun y hy => by simp [rawBump4D_eq_zero_of_norm_ge hr (le_of_lt hy)]
        rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact le_max_right _ _ }

/-- Normalized smooth bump centered at `c : Momentum`, supported in `closedBall c r`. -/
def bump4D (c : Momentum) {r : ℝ} (hr : 0 < r) : TestFn4D :=
  (bump4DZero hr).compSubConstCLM ℂ c

lemma bump4D_apply (c : Momentum) {r : ℝ} (hr : 0 < r) (u : Momentum) :
    bump4D c hr u = ((((∫ y : Momentum, rawBump4D r y)⁻¹ * rawBump4D r (u - c) : ℝ)) : ℂ) := rfl

lemma bump4D_eq_zero_of_norm_ge (c : Momentum) {r : ℝ} (hr : 0 < r) {u : Momentum}
    (hu : r ≤ ‖u - c‖) : bump4D c hr u = 0 := by
  rw [bump4D_apply, rawBump4D_eq_zero_of_norm_ge hr hu, mul_zero, Complex.ofReal_zero]

lemma bump4D_re_nonneg (c : Momentum) {r : ℝ} (hr : 0 < r) (u : Momentum) :
    0 ≤ (bump4D c hr u).re :=
  mul_nonneg (inv_nonneg.mpr (integral_rawBump4D_pos hr).le) (Real.smoothTransition.nonneg _)

lemma bump4D_im_zero (c : Momentum) {r : ℝ} (hr : 0 < r) (u : Momentum) :
    (bump4D c hr u).im = 0 := rfl

lemma bump4D_norm_eq_re (c : Momentum) {r : ℝ} (hr : 0 < r) (u : Momentum) :
    ‖bump4D c hr u‖ = (bump4D c hr u).re := by
  have hnn : 0 ≤ (∫ y : Momentum, rawBump4D r y)⁻¹ * rawBump4D r (u - c) := bump4D_re_nonneg c hr u
  rw [bump4D_apply, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.ofReal_re]

lemma bump4D_re_lower (c : Momentum) {r : ℝ} (hr : 0 < r) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ u ∈ Metric.ball c (r / 4), δ₀ ≤ (bump4D c hr u).re := by
  refine ⟨(∫ y : Momentum, rawBump4D r y)⁻¹ * Real.smoothTransition (3 / 4),
    mul_pos (inv_pos.mpr (integral_rawBump4D_pos hr)) (Real.smoothTransition.pos_of_pos (by norm_num)),
    fun u hu => ?_⟩
  have hdist : ‖u - c‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hcoord (μ : Fin 4) : |(u - c) μ| ≤ r / 4 := by
    have := norm_le_pi_norm (u - c) μ; rw [Real.norm_eq_abs] at this; linarith
  have hsq : (u - c) 0 ^ 2 + (u - c) 1 ^ 2 + (u - c) 2 ^ 2 + (u - c) 3 ^ 2 ≤ r ^ 2 / 4 := by
    have hc (μ : Fin 4) : (u - c) μ ^ 2 ≤ (r / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord μ) 2
    nlinarith [hc 0, hc 1, hc 2, hc 3]
  have harg : (3 : ℝ) / 4 ≤ 1 - ((u - c) 0 ^ 2 + (u - c) 1 ^ 2 + (u - c) 2 ^ 2 + (u - c) 3 ^ 2) / r ^ 2 := by
    have : ((u - c) 0 ^ 2 + (u - c) 1 ^ 2 + (u - c) 2 ^ 2 + (u - c) 3 ^ 2) / r ^ 2 ≤ 1 / 4 :=
      (div_le_iff₀ (pow_pos hr 2)).mpr (by linarith)
    linarith
  change (∫ y : Momentum, rawBump4D r y)⁻¹ * Real.smoothTransition (3 / 4) ≤
    (∫ y : Momentum, rawBump4D r y)⁻¹ * rawBump4D r (u - c)
  exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone harg)
    (inv_nonneg.mpr (integral_rawBump4D_pos hr).le)

lemma integral_bump4D (c : Momentum) {r : ℝ} (hr : 0 < r) :
    ∫ u : Momentum, bump4D c hr u = 1 := by
  have hsub : ∫ u : Momentum, bump4D c hr u = ∫ u : Momentum, bump4DZero hr u := by
    change ∫ u : Momentum, bump4DZero hr (u - c) = _
    exact MeasureTheory.integral_sub_right_eq_self (fun u => bump4DZero hr u) c
  rw [hsub]
  change ∫ u : Momentum, Complex.ofRealCLM ((∫ y : Momentum, rawBump4D r y)⁻¹ * rawBump4D r u) = 1
  have hint : Integrable (fun u : Momentum => (∫ y : Momentum, rawBump4D r y)⁻¹ * rawBump4D r u) volume :=
    ((contDiff_rawBump4D r).continuous.integrable_of_hasCompactSupport (hasCompactSupport_rawBump4D hr)).const_mul _
  rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint, MeasureTheory.integral_const_mul,
    inv_mul_cancel₀ (integral_rawBump4D_pos hr).ne']
  simp

private def lift1Schwartz : TestFn4D ≃L[ℂ] SchwartzConfig 1 :=
  schwartzCompCLE (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y : Fin 1 → Momentum => y 0
      invFun := fun u : Momentum => fun _ => u
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun y => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl })

/-- Exact 1-variable Minkowski Fourier inversion on `TestFn4D`. -/
lemma minkFourierPos_inv1 (ψ : TestFn4D) :
    ∃ h : TestFn4D, ∀ p : Momentum, minkFourierPos h p = ψ p := by
  let h : TestFn4D := lift1Schwartz.symm ((nPointMinkFourierPosCLE 1).symm (lift1Schwartz ψ))
  refine ⟨h, fun p => ?_⟩
  have hprod : lift1Schwartz h = prodSchwartz (fun _ : Fin 1 => h) := by
    ext x; change h (x 0) = ∏ _k : Fin 1, h (x 0); simp
  have hf1 : nPointMinkFourierPosCLE 1 (lift1Schwartz h) = lift1Schwartz ψ := by
    change nPointMinkFourierPosCLE 1 (lift1Schwartz (lift1Schwartz.symm _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hval := congrArg (fun F : SchwartzConfig 1 => F (fun _ : Fin 1 => p)) hf1
  rw [hprod, nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz] at hval
  change minkFourierPos h p = (lift1Schwartz ψ) (fun _ : Fin 1 => p)
  simpa using hval

lemma integral_prod_bump4D :
    ∀ {k : ℕ} {r : ℝ} (hr : 0 < r),
      (∫ u : Fin k → Momentum, ∏ i : Fin k, bump4D 0 hr (u i)) = 1
  | 0, _, _ => by
      have hvol : (volume : Measure (Fin 0 → Momentum)) Set.univ = 1 := by
        rw [volume_pi, Measure.pi_univ]; simp
      simp [Measure.real, hvol]
  | k + 1, r, hr => by
      let e : (Fin (k + 1) → Momentum) ≃ᵐ Momentum × (Fin k → Momentum) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Momentum) 0
      have hmp : MeasurePreserving e.symm
          ((volume : Measure Momentum).prod (volume : Measure (Fin k → Momentum)))
          (volume : Measure (Fin (k + 1) → Momentum)) := by
        rw [volume_pi, volume_pi]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure Momentum)) 0).symm
      rw [← hmp.integral_comp' (g := fun u => ∏ i : Fin (k + 1), bump4D 0 hr (u i))]
      have hsplit (z : Momentum × (Fin k → Momentum)) :
          (∏ i : Fin (k + 1), bump4D 0 hr (e.symm z i)) =
            bump4D 0 hr z.1 * ∏ j : Fin k, bump4D 0 hr (z.2 j) := by
        rw [Fin.prod_univ_succ]; simp [e]
      simp_rw [hsplit]
      exact (MeasureTheory.integral_prod_mul (bump4D 0 hr)
        (fun v : Fin k → Momentum => ∏ j, bump4D 0 hr (v j))).trans
        (by rw [integral_bump4D 0 hr, integral_prod_bump4D hr, mul_one])

lemma prod_bump4D_re_norm {k : ℕ} {r : ℝ} (hr : 0 < r) (u : Fin k → Momentum) :
    (∏ i : Fin k, bump4D 0 hr (u i)) = ((‖∏ i : Fin k, bump4D 0 hr (u i)‖ : ℝ) : ℂ) := by
  have h1 (i : Fin k) : bump4D 0 hr (u i) = ((‖bump4D 0 hr (u i)‖ : ℝ) : ℂ) :=
    Complex.ext (bump4D_norm_eq_re 0 hr (u i)).symm (bump4D_im_zero 0 hr (u i))
  calc (∏ i : Fin k, bump4D 0 hr (u i))
      = ∏ i : Fin k, ((‖bump4D 0 hr (u i)‖ : ℝ) : ℂ) := Finset.prod_congr rfl fun i _ => h1 i
    _ = ((‖∏ i : Fin k, bump4D 0 hr (u i)‖ : ℝ) : ℂ) := by rw [← Complex.ofReal_prod, norm_prod]

lemma prod_bump4D_eq_zero_of_norm_ge {k : ℕ} {r : ℝ} (hr : 0 < r)
    {u : Fin k → Momentum} (hu : r ≤ ‖u‖) :
    (∏ i : Fin k, bump4D 0 hr (u i)) = 0 := by
  have hex : ∃ i : Fin k, r ≤ ‖u i‖ := by
    by_contra hall; push Not at hall
    by_cases hk : k = 0
    · subst hk
      have hu0 : ‖u‖ = 0 := by rw [Subsingleton.elim u 0, norm_zero]
      linarith
    · have hlt : ‖u‖ < r := by
        rw [Pi.norm_def]
        have hsup : (Finset.univ.sup fun i : Fin k => ‖u i‖₊) < ⟨r, hr.le⟩ :=
          (Finset.sup_lt_iff (by exact_mod_cast hr : (0 : NNReal) < ⟨r, hr.le⟩)).mpr fun i _ =>
            by exact_mod_cast hall i
        exact_mod_cast hsup
      linarith
  rcases hex with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bump4D_eq_zero_of_norm_ge 0 hr (by simpa using hi))

lemma integrable_prod_bump4D {k : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : Fin k → Momentum => ∏ i : Fin k, bump4D 0 hr (u i)) volume := by
  have hcont : Continuous fun u : Fin k → Momentum => ∏ i : Fin k, bump4D 0 hr (u i) :=
    continuous_finsetProd Finset.univ fun i _ => (bump4D 0 hr).continuous.comp (continuous_apply i)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin k → Momentum) r) fun u hu => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push Not at hlt; exact hu (prod_bump4D_eq_zero_of_norm_ge hr hlt.le)

lemma integral_norm_prod_bump4D {k : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫ u : Fin k → Momentum, ‖∏ i : Fin k, bump4D 0 hr (u i)‖) = 1 := by
  have h1 := congrArg Complex.re (integral_prod_bump4D hr (k := k))
  have h2 : (∫ u : Fin k → Momentum, ∏ i : Fin k, bump4D 0 hr (u i)) =
      ((∫ u : Fin k → Momentum, ‖∏ i : Fin k, bump4D 0 hr (u i)‖ : ℝ) : ℂ) := by
    rw [show (∫ u : Fin k → Momentum, ∏ i : Fin k, bump4D 0 hr (u i)) =
        ∫ u : Fin k → Momentum, Complex.ofRealCLM ‖∏ i : Fin k, bump4D 0 hr (u i)‖ from
      integral_congr_ae (ae_of_all _ fun u => prod_bump4D_re_norm hr u)]
    exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM (integrable_prod_bump4D hr).norm
  rw [h2, Complex.ofReal_re, Complex.one_re] at h1
  exact h1

/-- Product approximate-identity convergence on `Fin k → Momentum` for continuous functions. -/
lemma integral_prod_bump4D_tendsto {k : ℕ} {G : (Fin k → Momentum) → ℂ}
    (hG_cont : Continuous G) :
    Tendsto (fun n : ℕ => ∫ u : Fin k → Momentum,
      (∏ i : Fin k, bump4D 0 (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹) (u i)) * G u)
      atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
  refine ⟨N, fun n hn => ?_⟩
  have hr : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have hr_lt : (n + 1 : ℝ)⁻¹ < δ := by
    have h1 : δ⁻¹ < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    exact (inv_lt_comm₀ hδ (by positivity)).mp h1
  let B : (Fin k → Momentum) → ℂ := fun u => ∏ i : Fin k, bump4D 0 hr (u i)
  have hB_int : Integrable B volume := integrable_prod_bump4D hr
  have hBG_int : Integrable (fun u => B u * G u) volume := by
    have hcont : Continuous fun u => B u * G u :=
      (continuous_finsetProd Finset.univ fun i _ => (bump4D 0 hr).continuous.comp (continuous_apply i)).mul hG_cont
    have hcomp : HasCompactSupport (fun u => B u * G u) := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin k → Momentum) (n + 1 : ℝ)⁻¹) fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt; push Not at hlt
        exact hu (by dsimp only [B]; rw [prod_bump4D_eq_zero_of_norm_ge hr hlt.le, zero_mul])
    exact hcont.integrable_of_hasCompactSupport hcomp
  have hdiff : (∫ u, B u * G u) - G 0 = ∫ u, B u * (G u - G 0) := by
    have hconst : G 0 = ∫ u, B u * G 0 := by rw [integral_mul_const, integral_prod_bump4D hr, one_mul]
    conv_lhs => rw [hconst]
    rw [← MeasureTheory.integral_sub hBG_int (hB_int.mul_const (G 0))]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  rw [dist_eq_norm, hdiff]
  have hle : ‖∫ u, B u * (G u - G 0)‖ ≤ ε / 2 := by
    calc ‖∫ u, B u * (G u - G 0)‖
        ≤ ∫ u, ‖B u * (G u - G 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, ‖B u‖ * (ε / 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hB_int.norm.mul_const (ε / 2)) (ae_of_all _ fun u => ?_)
          dsimp only [B]
          by_cases hu : ‖u‖ < (n + 1 : ℝ)⁻¹
          · rw [norm_mul]
            have hd : dist u 0 < δ := by rw [dist_zero_right]; exact hu.trans hr_lt
            exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hGδ hd).le) (norm_nonneg _)
          · push Not at hu
            rw [prod_bump4D_eq_zero_of_norm_ge hr hu, zero_mul, norm_zero, zero_mul]
      _ = ε / 2 := by rw [integral_mul_const, integral_norm_prod_bump4D hr, one_mul]
  linarith

end
end SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
