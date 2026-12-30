/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanConvolve

/-!
# Open-Set Vanishing Theorem for Forward-Cone Tempered Distributions

Constructs compactly supported normalized smooth approximate-identity bumps `unitBumpSchwartz`
and integral tempered distributions `integralTemperedDist`, then combines them with the
convolution-regularized forward-tube Laplace transform (`convolvedLaplace`) and
`forwardTube_real_boundary_eq_zero` to prove `temperedDist_eq_zero_of_open_vanishing`:
any continuous polynomially-bounded function `G : (Fin m → Momentum) → ℂ` whose induced tempered
distribution has distributional Fourier support in `(V̄₊)^m` and which vanishes on a nonempty open
set vanishes identically everywhere on `(ℝ⁴)^m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Complex

noncomputable section

/-! ### Section 1: Compactly Supported Normalized Smooth Bump -/

private def rawBump (m : ℕ) (r : ℝ) (x : Fin m → Momentum) : ℝ :=
  Real.smoothTransition (1 - ‖eucConfigEquiv m x‖ ^ 2 / r ^ 2)

private lemma contDiff_rawBump (m : ℕ) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rawBump m r) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → Momentum => ‖eucConfigEquiv m x‖ ^ 2) :=
    ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin (m * 4)))).comp
      (eucConfigEquiv m).hasTemperateGrowth).1
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (hsq.div_const (r ^ 2)))

private lemma rawBump_eq_zero_of_norm_ge {m : ℕ} {r : ℝ} (hr : 0 < r) {x : Fin m → Momentum}
    (hx : r ≤ ‖x‖) : rawBump m r x = 0 := by
  have heuc : ‖x‖ ≤ ‖eucConfigEquiv m x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => ?_
    have hsq : ‖x k μ‖ ^ 2 ≤ ‖eucConfigEquiv m x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ‖x k μ‖ ^ 2 = ‖(eucConfigEquiv m x).ofLp (finProdFinEquiv (k, μ))‖ ^ 2 := by
        have hv : (eucConfigEquiv m x).ofLp (finProdFinEquiv (k, μ)) = x k μ := by
          change x (finProdFinEquiv.symm (finProdFinEquiv (k, μ))).1
            (finProdFinEquiv.symm (finProdFinEquiv (k, μ))).2 = x k μ
          rw [Equiv.symm_apply_apply]
        rw [hv]
      rw [hterm]
      exact Finset.single_le_sum (f := fun i => ‖(eucConfigEquiv m x).ofLp i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ _)
    nlinarith [norm_nonneg (x k μ), norm_nonneg (eucConfigEquiv m x)]
  have hsq : r ^ 2 ≤ ‖eucConfigEquiv m x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hdiv : 1 ≤ ‖eucConfigEquiv m x‖ ^ 2 / r ^ 2 := (one_le_div (pow_pos hr 2)).mpr hsq
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma hasCompactSupport_rawBump {m : ℕ} {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (rawBump m r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin m → Momentum) r)
    fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt; exact hx (rawBump_eq_zero_of_norm_ge hr hlt.le)

private lemma integral_rawBump_pos {m : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < ∫ x : Fin m → Momentum, rawBump m r x :=
  (contDiff_rawBump m r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_rawBump hr) (fun _ => Real.smoothTransition.nonneg _) (x := 0)
    (by simp [rawBump, Real.smoothTransition.one_of_one_le le_rfl])

/-- Normalized compactly-supported smooth bump on `(ℝ⁴)^m` supported in `closedBall 0 r`. -/
def unitBumpSchwartz (m : ℕ) (r : ℝ) (hr : 0 < r) : SchwartzConfig m :=
  let c : ℝ := (∫ x : Fin m → Momentum, rawBump m r x)⁻¹
  { toFun := fun x => ((c * rawBump m r x : ℝ) : ℂ)
    smooth' := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_rawBump m r))
    decay' := fun k n => by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin m → Momentum => ((c * rawBump m r y : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := c)).mul (contDiff_rawBump m r))
      have hcont : Continuous (fun x : Fin m → Momentum =>
          ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => ((c * rawBump m r y : ℝ) : ℂ)) x‖) :=
        (continuous_norm.pow k).mul ((hcd.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin m → Momentum) (r + 1)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun x => ?_⟩
      by_cases hx : ‖x‖ ≤ r + 1
      · have hbd := hC x (by rwa [Metric.mem_closedBall, dist_zero_right])
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (norm_nonneg _))] at hbd
        exact hbd.trans (le_max_left _ _)
      · push Not at hx
        have hopen : IsOpen { y : Fin m → Momentum | r < ‖y‖ } := isOpen_lt continuous_const continuous_norm
        have hev : (fun y => ((c * rawBump m r y : ℝ) : ℂ)) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
          Filter.eventually_of_mem (hopen.mem_nhds (show r < ‖x‖ by linarith)) fun y hy => by
            simp [rawBump_eq_zero_of_norm_ge hr (le_of_lt hy)]
        rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact le_max_right _ _ }

lemma unitBumpSchwartz_eq_zero_of_norm_ge {m : ℕ} {r : ℝ} (hr : 0 < r) {x : Fin m → Momentum}
    (hx : r ≤ ‖x‖) : unitBumpSchwartz m r hr x = 0 := by
  change (((∫ y, rawBump m r y)⁻¹ * rawBump m r x : ℝ) : ℂ) = 0
  rw [rawBump_eq_zero_of_norm_ge hr hx, mul_zero, Complex.ofReal_zero]

lemma unitBumpSchwartz_re_nonneg {m : ℕ} {r : ℝ} (hr : 0 < r) (x : Fin m → Momentum) :
    0 ≤ (unitBumpSchwartz m r hr x).re :=
  mul_nonneg (inv_nonneg.mpr (integral_rawBump_pos hr).le) (Real.smoothTransition.nonneg _)

lemma unitBumpSchwartz_norm_eq_re {m : ℕ} {r : ℝ} (hr : 0 < r) (x : Fin m → Momentum) :
    ‖unitBumpSchwartz m r hr x‖ = (unitBumpSchwartz m r hr x).re := by
  change ‖(((∫ y, rawBump m r y)⁻¹ * rawBump m r x : ℝ) : ℂ)‖ = (∫ y, rawBump m r y)⁻¹ * rawBump m r x
  have hrb : 0 ≤ rawBump m r x := Real.smoothTransition.nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (integral_rawBump_pos hr).le) hrb)]

lemma integral_unitBumpSchwartz {m : ℕ} {r : ℝ} (hr : 0 < r) :
    ∫ x : Fin m → Momentum, unitBumpSchwartz m r hr x = 1 := by
  change ∫ x : Fin m → Momentum, Complex.ofRealCLM ((∫ y, rawBump m r y)⁻¹ * rawBump m r x) = 1
  have hint : Integrable (fun x : Fin m → Momentum => (∫ y, rawBump m r y)⁻¹ * rawBump m r x) volume :=
    (((contDiff_rawBump m r).continuous.integrable_of_hasCompactSupport (hasCompactSupport_rawBump hr)).const_mul _)
  rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint, MeasureTheory.integral_const_mul,
    inv_mul_cancel₀ (integral_rawBump_pos hr).ne']
  simp

/-! ### Section 2: Integral Tempered Distributions -/

private lemma pow_one_add_norm_mul_le {m : ℕ} (N : ℕ) (φ : SchwartzConfig m) (x : Fin m → Momentum) :
    (1 + ‖x‖) ^ N * ‖φ x‖ ≤ (2 : ℝ) ^ N * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ N 0 φ) := by
  have hpow : (1 + ‖x‖) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖x‖ ^ N) := by
    rcases le_total 1 ‖x‖ with h | h
    · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) N).trans_eq (mul_pow 2 _ N)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N]
    · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) N
      nlinarith [pow_nonneg (norm_nonneg x) N, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N]
  calc (1 + ‖x‖) ^ N * ‖φ x‖
      ≤ (2 : ℝ) ^ N * (1 + ‖x‖ ^ N) * ‖φ x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ N * (‖x‖ ^ 0 * ‖iteratedFDeriv ℝ 0 φ x‖ + ‖x‖ ^ N * ‖iteratedFDeriv ℝ 0 φ x‖) := by
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (SchwartzMap.le_seminorm ℂ 0 0 φ x) (SchwartzMap.le_seminorm ℂ N 0 φ x)) (by positivity)

lemma continuous_of_schwartz_bound {m : ℕ} (L : SchwartzConfig m →ₗ[ℂ] ℂ)
    (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hbd : ∀ φ : SchwartzConfig m, ‖L φ‖ ≤ B * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ N 0 φ)) :
    Continuous L := by
  refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    (norm_withSeminorms ℂ ℂ) L fun _ => ?_
  refine ⟨{(0, 0), (N, 0)}, ⟨2 * B, by linarith⟩, fun φ => ?_⟩
  change ‖L φ‖ ≤ (2 * B) *
    (Finset.sup {(0, 0), (N, 0)} (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) φ
  rw [Finset.sup_insert, Finset.sup_singleton, Seminorm.sup_apply]
  have h1 := hbd φ
  have hm1 : SchwartzMap.seminorm ℂ 0 0 φ ≤
      SchwartzMap.seminorm ℂ 0 0 φ ⊔ SchwartzMap.seminorm ℂ N 0 φ := le_sup_left
  have hm2 : SchwartzMap.seminorm ℂ N 0 φ ≤
      SchwartzMap.seminorm ℂ 0 0 φ ⊔ SchwartzMap.seminorm ℂ N 0 φ := le_sup_right
  change ‖L φ‖ ≤ (2 * B) * (SchwartzMap.seminorm ℂ 0 0 φ ⊔ SchwartzMap.seminorm ℂ N 0 φ)
  nlinarith

/-- Tempered distribution `φ ↦ ∫ x, φ x * G x` induced by a continuous polynomially-bounded `G`. -/
def integralTemperedDist {m : ℕ} (G : (Fin m → Momentum) → ℂ)
    (hG_cont : Continuous G)
    (hG_bd : ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ d) :
    SchwartzConfig m →L[ℂ] ℂ :=
  let C : ℝ := hG_bd.choose
  let hC : 0 ≤ C := hG_bd.choose_spec.1
  let d : ℕ := hG_bd.choose_spec.2.choose
  let hbd : ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ d := hG_bd.choose_spec.2.choose_spec
  let w : (Fin m → Momentum) → ℝ := fun x => ((1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m))⁻¹
  have hw_int : Integrable w volume := integrable_inv_poly_volume m
  have hw_nn (x : Fin m → Momentum) : 0 ≤ w x := by dsimp only [w]; positivity
  let M_const : ℝ := C * ((m : ℝ) + 1) ^ (8 * m) * (2 : ℝ) ^ (d + 8 * m)
  have hM_nn : 0 ≤ M_const := by positivity
  have hpt (φ : SchwartzConfig m) (x : Fin m → Momentum) :
      ‖φ x * G x‖ ≤ (M_const * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ (d + 8 * m) 0 φ)) * w x := by
    rw [norm_mul]
    have hsum_le : 1 + ∑ k : Fin m, ‖x k‖ ≤ ((m : ℝ) + 1) * (1 + ‖x‖) := by
      have h1 : ∑ k : Fin m, ‖x k‖ ≤ (m : ℝ) * ‖x‖ := by
        calc ∑ k : Fin m, ‖x k‖ ≤ ∑ _k : Fin m, ‖x‖ := Finset.sum_le_sum fun k _ => norm_le_pi_norm x k
          _ = (m : ℝ) * ‖x‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith [norm_nonneg x]
    have hsum_pos : 0 < (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) :=
      pow_pos (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (x k)]) _
    have hpow_sum : (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) ≤ ((m : ℝ) + 1) ^ (8 * m) * (1 + ‖x‖) ^ (8 * m) :=
      (pow_le_pow_left₀ (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (x k)])
        hsum_le (8 * m)).trans_eq (mul_pow _ _ _)
    have hG1 : ‖φ x‖ * ‖G x‖ ≤ C * (1 + ‖x‖) ^ d * ‖φ x‖ := by
      calc ‖φ x‖ * ‖G x‖ ≤ ‖φ x‖ * (C * (1 + ‖x‖) ^ d) := mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)
        _ = C * (1 + ‖x‖) ^ d * ‖φ x‖ := by ring
    have hstep1 : C * (1 + ‖x‖) ^ d * ‖φ x‖ =
        (C * (1 + ‖x‖) ^ d * (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) * ‖φ x‖) * w x := by
      dsimp only [w]; field_simp [hsum_pos.ne']
    have hstep2 : C * (1 + ‖x‖) ^ d * (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) * ‖φ x‖ ≤
        M_const * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ (d + 8 * m) 0 φ) := by
      calc C * (1 + ‖x‖) ^ d * (1 + ∑ k : Fin m, ‖x k‖) ^ (8 * m) * ‖φ x‖
          ≤ C * (1 + ‖x‖) ^ d * (((m : ℝ) + 1) ^ (8 * m) * (1 + ‖x‖) ^ (8 * m)) * ‖φ x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_sum (by positivity)) (norm_nonneg _)
        _ = C * ((m : ℝ) + 1) ^ (8 * m) * ((1 + ‖x‖) ^ (d + 8 * m) * ‖φ x‖) := by rw [pow_add]; ring
        _ ≤ C * ((m : ℝ) + 1) ^ (8 * m) * ((2 : ℝ) ^ (d + 8 * m) *
              (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ (d + 8 * m) 0 φ)) :=
            mul_le_mul_of_nonneg_left (pow_one_add_norm_mul_le (d + 8 * m) φ x) (by positivity)
        _ = M_const * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ (d + 8 * m) 0 φ) := by
            dsimp only [M_const]; ring
    exact hG1.trans (hstep1.le.trans (mul_le_mul_of_nonneg_right hstep2 (hw_nn x)))
  have hint_prod (φ : SchwartzConfig m) : Integrable (fun x => φ x * G x) volume :=
    Integrable.mono' (hw_int.const_mul _) (φ.continuous.mul hG_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall (hpt φ))
  let L : SchwartzConfig m →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ x, φ x * G x
      map_add' := fun φ₁ φ₂ => by
        simp only [add_apply, add_mul]; exact MeasureTheory.integral_add (hint_prod φ₁) (hint_prod φ₂)
      map_smul' := fun c φ => by
        simp only [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact MeasureTheory.integral_const_mul c _ }
  let K_int : ℝ := ∫ x : Fin m → Momentum, w x
  have hK_nn : 0 ≤ K_int := MeasureTheory.integral_nonneg hw_nn
  have hcont : Continuous L := continuous_of_schwartz_bound L (d + 8 * m) (M_const * K_int)
    (mul_nonneg hM_nn hK_nn) fun φ => by
      change ‖∫ x, φ x * G x‖ ≤ _
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hint_bd := MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hw_int.const_mul _) (Filter.Eventually.of_forall (hpt φ))
      rw [MeasureTheory.integral_const_mul] at hint_bd
      exact hint_bd.trans_eq (by dsimp only [K_int]; ring)
  ⟨L, hcont⟩

lemma integralTemperedDist_apply {m : ℕ} (G : (Fin m → Momentum) → ℂ)
    (hG_cont : Continuous G)
    (hG_bd : ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ d)
    (φ : SchwartzConfig m) :
    integralTemperedDist G hG_cont hG_bd φ = ∫ x, φ x * G x := rfl

/-! ### Section 3: Open-Set Vanishing Theorem -/

/-- **Convolution-Regularized Boundary Vanishing Theorem:** Any continuous polynomially-bounded
function `G : (Fin m → Momentum) → ℂ` whose induced tempered distribution has forward-cone
distributional Fourier support and which vanishes on a nonempty open set `U` vanishes identically. -/
theorem temperedDist_eq_zero_of_open_vanishing {m : ℕ} {G : (Fin m → Momentum) → ℂ}
    (hG_cont : Continuous G)
    (hG_bd : ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ d)
    (hsupp : HasForwardConeFourierSupport m (integralTemperedDist G hG_cont hG_bd))
    {U : Set (Fin m → Momentum)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hzero : ∀ x ∈ U, G x = 0) :
    ∀ x : Fin m → Momentum, G x = 0 := by
  let T : SchwartzConfig m →L[ℂ] ℂ := integralTemperedDist G hG_cont hG_bd
  rcases hU_ne with ⟨x₀, hx₀⟩
  obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  have hconv_zero : ∀ r : ℝ, (hr : 0 < r) → r < R / 2 → ∀ x : Fin m → Momentum,
      ∫ y, unitBumpSchwartz m r hr (x - y) * G y = 0 := by
    intro r hr hrR x
    have hV_zero : ∀ u ∈ Metric.ball x₀ (R / 2),
        convolvedLaplace m T (unitBumpSchwartz m r hr) (ofRealConfig u) = 0 := by
      intro u hu
      rw [convolvedLaplace_ofRealConfig hsupp]
      change ∫ y, unitBumpSchwartz m r hr (u - y) * G y = 0
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : r ≤ ‖u - y‖
      · dsimp only; rw [unitBumpSchwartz_eq_zero_of_norm_ge hr hy, zero_mul]; rfl
      · push Not at hy
        have hyU : y ∈ U := hball (by
          rw [Metric.mem_ball] at hu ⊢
          calc dist y x₀ ≤ dist y u + dist u x₀ := dist_triangle y u x₀
            _ = ‖u - y‖ + dist u x₀ := by rw [dist_comm, dist_eq_norm]
            _ < R / 2 + R / 2 := add_lt_add (hy.trans hrR) hu
            _ = R := by ring)
        dsimp only; rw [hzero y hyU, mul_zero]; rfl
    have hglobal := (forwardTube_real_boundary_eq_zero
      (differentiableOn_convolvedLaplace m T (unitBumpSchwartz m r hr))
      Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self (by positivity)⟩
      (continuousOn_convolvedLaplace m T (unitBumpSchwartz m r hr)) hV_zero).2 x
    rw [convolvedLaplace_ofRealConfig hsupp] at hglobal
    exact hglobal
  intro x
  by_contra hne
  set ε : ℝ := ‖G x‖ / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hG_near⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := x)) ε hε_pos
  let r : ℝ := min (R / 4) (δ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r < R / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (by linarith)
  have hint_bump : Integrable (fun y : Fin m → Momentum => unitBumpSchwartz m r hr_pos (x - y)) volume := by
    have hcomp : HasCompactSupport (fun y : Fin m → Momentum => unitBumpSchwartz m r hr_pos (x - y)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) fun y hy => by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        by_contra hlt; push Not at hlt; exact hy (unitBumpSchwartz_eq_zero_of_norm_ge hr_pos hlt.le)
    exact ((unitBumpSchwartz m r hr_pos).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport hcomp
  have hint_unit : ∫ y : Fin m → Momentum, unitBumpSchwartz m r hr_pos (x - y) = 1 := by
    have h1 : (fun y : Fin m → Momentum => unitBumpSchwartz m r hr_pos (x - y)) =
        fun y => unitBumpSchwartz m r hr_pos (-(y - x)) := by ext y; simp [sub_eq_add_neg]
    rw [h1, MeasureTheory.integral_sub_right_eq_self (fun u => unitBumpSchwartz m r hr_pos (-u)) x,
      MeasureTheory.integral_neg_eq_self, integral_unitBumpSchwartz hr_pos]
  have hint_prod : Integrable (fun y => unitBumpSchwartz m r hr_pos (x - y) * G y) volume := by
    have hcomp : HasCompactSupport (fun y => unitBumpSchwartz m r hr_pos (x - y) * G y) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) fun y hy => by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        by_contra hlt; push Not at hlt
        exact hy (by dsimp only; rw [unitBumpSchwartz_eq_zero_of_norm_ge hr_pos hlt.le, zero_mul])
    exact (((unitBumpSchwartz m r hr_pos).continuous.comp (continuous_const.sub continuous_id)).mul hG_cont).integrable_of_hasCompactSupport hcomp
  have hint_const : Integrable (fun y => unitBumpSchwartz m r hr_pos (x - y) * G x) volume :=
    hint_bump.mul_const (G x)
  have hdiff_eq : -G x = ∫ y, unitBumpSchwartz m r hr_pos (x - y) * (G y - G x) := by
    have hsub : ∫ y, (unitBumpSchwartz m r hr_pos (x - y) * G y - unitBumpSchwartz m r hr_pos (x - y) * G x) =
        (∫ y, unitBumpSchwartz m r hr_pos (x - y) * G y) - ∫ y, unitBumpSchwartz m r hr_pos (x - y) * G x :=
      MeasureTheory.integral_sub hint_prod hint_const
    simp_rw [← mul_sub] at hsub
    rw [hsub, hconv_zero r hr_pos hrR x, MeasureTheory.integral_mul_const, hint_unit, one_mul, zero_sub]
  have hnorm_le : ‖G x‖ ≤ ε := by
    rw [← norm_neg, hdiff_eq]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hint_re : Integrable (fun y => (unitBumpSchwartz m r hr_pos (x - y)).re * ε) volume :=
      (Complex.reCLM.integrable_comp hint_bump).mul_const ε
    refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hint_re (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
    · dsimp only; rw [norm_mul, unitBumpSchwartz_norm_eq_re hr_pos]
      by_cases hy : r ≤ ‖x - y‖
      · rw [unitBumpSchwartz_eq_zero_of_norm_ge hr_pos hy]; simp
      · push Not at hy
        have hnear : ‖G y - G x‖ < ε := by
          rw [← dist_eq_norm]
          exact hG_near (by rw [dist_comm, dist_eq_norm]; exact hy.trans hrδ)
        exact mul_le_mul_of_nonneg_left hnear.le (unitBumpSchwartz_re_nonneg hr_pos _)
    · rw [MeasureTheory.integral_mul_const]
      have hre_int : ∫ y, (unitBumpSchwartz m r hr_pos (x - y)).re = 1 := by
        have := congrArg Complex.re hint_unit
        rw [Complex.one_re, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_bump] at this
        exact this
      rw [hre_int, one_mul]
  have hpos : 0 < ‖G x‖ := norm_pos_iff.mpr hne
  dsimp only [ε] at hnorm_le
  linarith

end
end SymmetryPhysics.Spacetime.Wightman
