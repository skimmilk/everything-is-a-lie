/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolytubeCauchyShift

/-!
# Orthant Support, Polynomial Growth, Continuity, and Fourier Inversion on `RightPolytube ι`

Completes the general finite-index right-half-plane polytube inverse Laplace theory:

1. `norm_polytubeInvLaplaceAt_le`: exact contour-dependent bound `≤ C * 2^{-|ι|} ∏ e^{σ_i u_i} (1 + σ_i⁻¹)^M σ_i⁻¹`.
2. `polytubeInvLaplace_eq_zero_of_neg`: sending `σ_{i₀} → +∞` gives exact orthant support `[0, ∞)^ι`.
3. `polytubeInvLaplace_poly_bound`: choosing `σ_i = (1 + u_i)⁻¹` gives polynomial growth
   `‖F u‖ ≤ C * (e * 2^M)^|ι| * ∏ i, (1 + u_i)^{M + 1}` on `[0, ∞)^ι`.
4. `polytubeInvLaplace_continuous`: global continuity by dominated convergence.
5. `polytube_eq_laplace_of_invLaplace`: exact Laplace reconstruction
   `H z = ∫ u : ι → ℝ, polytubeInvLaplace H u * exp (-∑ i, z i * u i)` on `RightPolytube ι`
   via `EuclideanSpace ℝ ι` Fourier inversion (`Continuous.fourierInv_fourier_eq`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical FourierTransform
open MeasureTheory Filter Complex

noncomputable section

/-- Pointwise bound on `polytubeInvLaplaceAt H σ u` for any `σ > 0`. -/
lemma norm_polytubeInvLaplaceAt_le {ι : Type*} [Fintype ι]
    {H : (ι → ℂ) → ℂ} {C : ℝ} {M : ℕ}
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (u : ι → ℝ) :
    ‖polytubeInvLaplaceAt H σ u‖ ≤
      C * (2 : ℝ)⁻¹ ^ Fintype.card ι * ∏ i : ι, Real.exp (σ i * u i) * (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹ := by
  unfold polytubeInvLaplaceAt
  rw [norm_mul, norm_inv, norm_pow, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]]
  have hint_bd : ‖∫ t : ι → ℝ, H (fun i => (σ i : ℂ) + (t i : ℂ) * I) *
        Complex.exp (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ))‖ ≤
      C * (Real.exp (∑ i : ι, σ i * u i)) * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * (Real.pi / σ i) := by
    calc _ ≤ ∫ t : ι → ℝ, ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I) *
              Complex.exp (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ t : ι → ℝ, C * Real.exp (∑ i : ι, σ i * u i) *
            ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((Integrable.fintype_prod fun i => (integrable_inv_sq_add_sq (hσ i)).const_mul _).const_mul _)
            (ae_of_all _ fun t => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp]
          have hre : (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (u i : ℂ)).re = ∑ i : ι, σ i * u i := by
            rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp
          rw [hre]
          calc ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ * Real.exp (∑ i : ι, σ i * u i)
              ≤ (C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹) * Real.exp (∑ i : ι, σ i * u i) :=
                mul_le_mul_of_nonneg_right (hH_bd σ t hσ) (Real.exp_pos _).le
            _ = _ := by ring
      _ = C * Real.exp (∑ i : ι, σ i * u i) *
            ∫ t : ι → ℝ, ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹ := integral_const_mul _ _
      _ = C * Real.exp (∑ i : ι, σ i * u i) * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * (Real.pi / σ i) := by
          congr 1
          change (∫ t : ι → ℝ, ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹ ∂Measure.pi fun _ => volume) = _
          rw [integral_fintype_prod_eq_prod fun i x => (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + x ^ 2)⁻¹]
          exact Finset.prod_congr rfl fun i _ => by rw [integral_const_mul, integral_inv_sq_add_sq (hσ i)]
  have hrew : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      (C * Real.exp (∑ i : ι, σ i * u i) * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * (Real.pi / σ i)) =
      C * (2 : ℝ)⁻¹ ^ Fintype.card ι * ∏ i : ι, Real.exp (σ i * u i) * (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹ := by
    rw [Real.exp_sum, mul_pow, mul_inv, ← inv_pow, ← inv_pow]
    have hpi : (∏ i : ι, (1 + (σ i)⁻¹) ^ M * (Real.pi / σ i)) =
        Real.pi ^ Fintype.card ι * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹ := by
      have : (∏ i : ι, (1 + (σ i)⁻¹) ^ M * (Real.pi / σ i)) =
          ∏ i : ι, Real.pi * ((1 + (σ i)⁻¹) ^ M * (σ i)⁻¹) :=
        Finset.prod_congr rfl fun i _ => by ring
      rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [hpi]
    have hpi_cancel : (Real.pi⁻¹) ^ Fintype.card ι * Real.pi ^ Fintype.card ι = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ Real.pi_ne_zero, one_pow]
    calc (2⁻¹) ^ Fintype.card ι * (Real.pi⁻¹) ^ Fintype.card ι *
          (C * (∏ i : ι, Real.exp (σ i * u i)) * (Real.pi ^ Fintype.card ι * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹))
        = C * (2⁻¹) ^ Fintype.card ι * ((Real.pi⁻¹) ^ Fintype.card ι * Real.pi ^ Fintype.card ι) *
          ((∏ i : ι, Real.exp (σ i * u i)) * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹) := by ring
      _ = C * (2⁻¹) ^ Fintype.card ι * ∏ i : ι, Real.exp (σ i * u i) * (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹ := by
          rw [hpi_cancel, mul_one, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun i _ => by ring
  exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq hrew

/-- **Exact Orthant Support:** `polytubeInvLaplace H u = 0` whenever any coordinate `u i₀ < 0`. -/
theorem polytubeInvLaplace_eq_zero_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) → ℂ} (hH_diff : DifferentiableOn ℂ H (RightPolytube ι))
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C)
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹)
    {u : ι → ℝ} {i₀ : ι} (hu : u i₀ < 0) :
    polytubeInvLaplace H u = 0 := by
  let B : ℝ := C * (2 : ℝ)⁻¹ ^ Fintype.card ι *
    ∏ i ∈ Finset.univ.erase i₀, Real.exp (1 * u i) * (1 + (1 : ℝ)⁻¹) ^ M * (1 : ℝ)⁻¹
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC (by positivity))
    (Finset.prod_nonneg fun i _ => by positivity)
  have hbound (n : ℕ) :
      ‖polytubeInvLaplace H u‖ ≤ B * ((2 : ℝ) ^ M * Real.exp (((n : ℝ) + 1) * u i₀)) := by
    let σ := Function.update (fun _ : ι => (1 : ℝ)) i₀ ((n : ℝ) + 1)
    have hσ : ∀ i, 0 < σ i := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp [σ]; positivity
      · simp [σ, hi]
    rw [← polytubeInvLaplace_indep_sigma hH_diff hC hH_bd hσ u]
    refine (norm_polytubeInvLaplaceAt_le hH_bd hσ u).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hprod_eq : (∏ i ∈ Finset.univ.erase i₀, Real.exp (σ i * u i) * (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹) =
        ∏ i ∈ Finset.univ.erase i₀, Real.exp (1 * u i) * (1 + (1 : ℝ)⁻¹) ^ M * (1 : ℝ)⁻¹ :=
      Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [σ, hne]
    rw [hprod_eq]
    have hσ0 : σ i₀ = (n : ℝ) + 1 := Function.update_self i₀ _ _
    rw [hσ0]
    have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1M : (1 + ((n : ℝ) + 1)⁻¹) ^ M ≤ (2 : ℝ) ^ M :=
      pow_le_pow_left₀ (by positivity) (by linarith) M
    have hterm : Real.exp (((n : ℝ) + 1) * u i₀) * (1 + ((n : ℝ) + 1)⁻¹) ^ M * ((n : ℝ) + 1)⁻¹ ≤
        (2 : ℝ) ^ M * Real.exp (((n : ℝ) + 1) * u i₀) := by
      have hexp_nn : 0 ≤ Real.exp (((n : ℝ) + 1) * u i₀) := (Real.exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_left h1M hexp_nn
      have h2 := mul_le_mul_of_nonneg_left hinv1 (mul_nonneg hexp_nn (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M))
      linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)]
    calc C * (2 : ℝ)⁻¹ ^ Fintype.card ι *
          (Real.exp (((n : ℝ) + 1) * u i₀) * (1 + ((n : ℝ) + 1)⁻¹) ^ M * ((n : ℝ) + 1)⁻¹ *
            ∏ i ∈ Finset.univ.erase i₀, Real.exp (1 * u i) * (1 + (1 : ℝ)⁻¹) ^ M * (1 : ℝ)⁻¹)
        = B * (Real.exp (((n : ℝ) + 1) * u i₀) * (1 + ((n : ℝ) + 1)⁻¹) ^ M * ((n : ℝ) + 1)⁻¹) := by
          dsimp only [B]; ring
      _ ≤ B * ((2 : ℝ) ^ M * Real.exp (((n : ℝ) + 1) * u i₀)) := mul_le_mul_of_nonneg_left hterm hB
  have hlim : Tendsto (fun n : ℕ => B * ((2 : ℝ) ^ M * Real.exp (((n : ℝ) + 1) * u i₀))) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * u i₀) atTop atBot :=
      Tendsto.atTop_mul_const_of_neg hu (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hexp : Tendsto (fun n : ℕ => Real.exp (((n : ℝ) + 1) * u i₀)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa using (hexp.const_mul ((2 : ℝ) ^ M)).const_mul B
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound) (norm_nonneg _))

/-- **Polynomial Growth on the Orthant `[0, ∞)^ι`:**
choosing `σ i = (1 + u i)⁻¹` gives `‖polytubeInvLaplace H u‖ ≤ C * (e * 2^M)^|ι| * ∏ i, (1 + u i)^{M + 1}`. -/
theorem polytubeInvLaplace_poly_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) → ℂ} (hH_diff : DifferentiableOn ℂ H (RightPolytube ι))
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C)
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ‖polytubeInvLaplace H u‖ ≤
      C * (Real.exp 1 * (2 : ℝ) ^ M) ^ Fintype.card ι * ∏ i : ι, (1 + u i) ^ (M + 1) := by
  let σ : ι → ℝ := fun i => (1 + u i)⁻¹
  have hσ : ∀ i, 0 < σ i := fun i => inv_pos.mpr (by linarith [hu i])
  rw [← polytubeInvLaplace_indep_sigma hH_diff hC hH_bd hσ u]
  refine (norm_polytubeInvLaplaceAt_le hH_bd hσ u).trans ?_
  have h2le : (2 : ℝ)⁻¹ ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc C * (2 : ℝ)⁻¹ ^ Fintype.card ι * ∏ i : ι, Real.exp (σ i * u i) * (1 + (σ i)⁻¹) ^ M * (σ i)⁻¹
      ≤ C * 1 * ∏ i : ι, (Real.exp 1 * (2 : ℝ) ^ M * (1 + u i) ^ (M + 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2le hC) ?_
          (Finset.prod_nonneg fun i _ => by have := hσ i; positivity) (mul_nonneg hC zero_le_one)
        refine Finset.prod_le_prod (fun i _ => by have := hσ i; positivity) fun i _ => ?_
        have h1 : Real.exp (σ i * u i) ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [σ]; rw [inv_mul_eq_div, div_le_one (by linarith [hu i])]; linarith
        have h2 : (1 + (1 + u i)) ^ M ≤ (2 : ℝ) ^ M * (1 + u i) ^ M := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith [hu i]) (by linarith [hu i]) M
        have h3 : (σ i)⁻¹ = 1 + u i := inv_inv _
        rw [h3, pow_succ]
        calc Real.exp (σ i * u i) * (1 + (1 + u i)) ^ M * (1 + u i)
            ≤ Real.exp 1 * ((2 : ℝ) ^ M * (1 + u i) ^ M) * (1 + u i) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h1 h2 (pow_nonneg (by linarith [hu i]) M) (Real.exp_pos 1).le)
                (by linarith [hu i])
          _ = Real.exp 1 * (2 : ℝ) ^ M * ((1 + u i) ^ M * (1 + u i)) := by ring
    _ = C * (Real.exp 1 * (2 : ℝ) ^ M) ^ Fintype.card ι * ∏ i : ι, (1 + u i) ^ (M + 1) := by
        rw [mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring

/-- **Global Continuity** of `polytubeInvLaplace H`. -/
theorem polytubeInvLaplace_continuous {ι : Type*} [Fintype ι]
    {H : (ι → ℂ) → ℂ} (hH_diff : DifferentiableOn ℂ H (RightPolytube ι))
    {C : ℝ} {M : ℕ}
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹) :
    Continuous (polytubeInvLaplace H) := by
  rw [continuous_iff_continuousAt]; intro u₀
  unfold polytubeInvLaplace polytubeInvLaplaceAt
  refine continuousAt_const.mul ?_
  let K : ℝ := C * Real.exp (∑ i : ι, (|u₀ i| + 1)) * (2 : ℝ) ^ (M * Fintype.card ι)
  have hbound_int : Integrable (fun t : ι → ℝ => K * ∏ i : ι, (1 + (t i) ^ 2)⁻¹) volume :=
    (Integrable.fintype_prod fun _ : ι => integrable_inv_one_add_sq).const_mul K
  have hcont_H : Continuous (fun t : ι → ℝ => H (fun i => (1 : ℂ) + (t i : ℂ) * I)) :=
    hH_diff.continuousOn.comp_continuous (continuous_pi fun i => by fun_prop) fun t i => by simp
  refine continuousAt_of_dominated (bound := fun t => K * ∏ i : ι, (1 + (t i) ^ 2)⁻¹)
    (Eventually.of_forall fun u =>
      (hcont_H.mul (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ => by fun_prop))).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu => ae_of_all _ fun t => ?_)
    hbound_int (ae_of_all _ fun t =>
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))))).continuousAt)
  dsimp only
  rw [norm_mul, Complex.norm_exp]
  have hre : (∑ i : ι, (((1 : ℝ) : ℂ) + (t i : ℂ) * I) * (u i : ℂ)).re = ∑ i : ι, u i := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => by simp
  rw [hre]
  have hdist : ‖u - u₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hsum_le : ∑ i : ι, u i ≤ ∑ i : ι, (|u₀ i| + 1) := Finset.sum_le_sum fun i _ => by
    have hi : |u i - u₀ i| ≤ 1 := ((norm_le_pi_norm (u - u₀) i).trans hdist.le)
    linarith [(abs_le.mp hi).2, le_abs_self (u₀ i)]
  have hH1 := hH_bd (fun _ => 1) t (fun _ => zero_lt_one)
  simp only [inv_one, one_pow, one_add_one_eq_two, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← pow_mul] at hH1
  have hC_nn : 0 ≤ C := by
    have h0 := hH_bd (fun _ => 1) (fun _ => 0) (fun _ => zero_lt_one)
    have hpos : (0 : ℝ) < ∏ _i : ι, (1 + (1 : ℝ)⁻¹) ^ M * ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2)⁻¹ :=
      Finset.prod_pos fun _ _ => by norm_num
    nlinarith [norm_nonneg (H fun _ : ι => ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)]
  calc ‖H (fun i => ((1 : ℝ) : ℂ) + (t i : ℂ) * I)‖ * Real.exp (∑ i : ι, u i)
      ≤ (C * ((2 : ℝ) ^ (M * Fintype.card ι) * ∏ i : ι, (1 + (t i) ^ 2)⁻¹)) *
          Real.exp (∑ i : ι, (|u₀ i| + 1)) :=
        mul_le_mul hH1 (Real.exp_le_exp.mpr hsum_le) (Real.exp_pos _).le (by positivity)
    _ = K * ∏ i : ι, (1 + (t i) ^ 2)⁻¹ := by dsimp only [K]; ring

/-- **Exact Multi-Variable Laplace Reconstruction via Fourier Inversion on `EuclideanSpace ℝ ι`:**
for every `z ∈ RightPolytube ι`,
`H z = ∫ u : ι → ℝ, polytubeInvLaplace H u * exp (-∑ i, z i * u i)`. -/
theorem polytube_eq_laplace_of_invLaplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) → ℂ} (hH_diff : DifferentiableOn ℂ H (RightPolytube ι))
    {C : ℝ} {M : ℕ} (hC : 0 ≤ C)
    (hH_bd : ∀ (σ t : ι → ℝ), (∀ i, 0 < σ i) →
      ‖H (fun i => (σ i : ℂ) + (t i : ℂ) * I)‖ ≤
        C * ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (t i) ^ 2)⁻¹)
    {z : ι → ℂ} (hz : z ∈ RightPolytube ι) :
    H z = ∫ u : ι → ℝ, polytubeInvLaplace H u * Complex.exp (-∑ i : ι, z i * (u i : ℂ)) := by
  let σ : ι → ℝ := fun i => (z i).re
  let t₀ : ι → ℝ := fun i => (z i).im
  have hσ : ∀ i, 0 < σ i := hz
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp ι
  let f : EuclideanSpace ℝ ι → ℂ := fun x =>
    H (fun i => (σ i : ℂ) + (-(2 * Real.pi * x i) : ℝ) * I)
  have hf_cont : Continuous f :=
    hH_diff.continuousOn.comp_continuous
      (continuous_pi fun i => continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i)).neg).mul continuous_const))
      fun x i => by simp [hσ i]
  have hf_int : Integrable f volume := by
    let g_sc : (ι → ℝ) → ℂ := fun x => H (fun i => (σ i : ℂ) + (-(2 * Real.pi * x i) : ℝ) * I)
    have hcomp : Integrable g_sc volume := by
      have h1 : Integrable (fun x : ι → ℝ =>
          ∏ i : ι, (1 + (σ i)⁻¹) ^ M * ((σ i) ^ 2 + (-(2 * Real.pi) * x i) ^ 2)⁻¹) volume :=
        Integrable.fintype_prod fun i =>
          ((integrable_inv_sq_add_sq (hσ i)).comp_mul_left' (neg_ne_zero.mpr h2pi_ne)).const_mul _
      have hcont_gs : Continuous g_sc :=
        hH_diff.continuousOn.comp_continuous (continuous_pi fun i => by fun_prop)
          fun x i => by simp [hσ i]
      exact (h1.const_mul C).mono' hcont_gs.aestronglyMeasurable (ae_of_all _ fun x => by
        have h := hH_bd σ (fun i => -(2 * Real.pi) * x i) hσ
        have heq : (fun i => (σ i : ℂ) + (-(2 * Real.pi * x i) : ℝ) * I) =
            (fun i => (σ i : ℂ) + ((-(2 * Real.pi) * x i : ℝ) : ℂ) * I) := by
          funext i; congr 2; exact_mod_cast (show -(2 * Real.pi * x i) = -(2 * Real.pi) * x i by ring)
        dsimp only [g_sc]; rw [heq]; exact h)
    have heq : f = g_sc ∘ e.symm := funext fun x => rfl
    rw [heq]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hcomp
  have hFf_eq (v : EuclideanSpace ℝ ι) :
      (𝓕 f) v = Complex.exp (-∑ i : ι, (σ i : ℂ) * (v i : ℂ)) * polytubeInvLaplace H (e.symm v) := by
    rw [Real.fourier_eq, ← hmp.integral_comp' (f := e),
      ← polytubeInvLaplace_indep_sigma hH_diff hC hH_bd hσ (e.symm v)]
    unfold polytubeInvLaplaceAt
    have hscale_int :
        (∫ t : ι → ℝ, H (fun i => (σ i : ℂ) + (t i : ℂ) * I) *
          Complex.exp (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (v i : ℂ))) =
        ((2 * Real.pi : ℂ) ^ Fintype.card ι) *
          ∫ x : ι → ℝ, H (fun i => (σ i : ℂ) + (-(2 * Real.pi * x i) : ℝ) * I) *
            Complex.exp (∑ i : ι, ((σ i : ℂ) + (-(2 * Real.pi * x i) : ℝ) * I) * (v i : ℂ)) := by
      have hsc := MeasureTheory.Measure.integral_comp_smul (volume : Measure (ι → ℝ))
        (fun t : ι → ℝ => H (fun i => (σ i : ℂ) + (t i : ℂ) * I) *
          Complex.exp (∑ i : ι, ((σ i : ℂ) + (t i : ℂ) * I) * (v i : ℂ))) (-(2 * Real.pi))
      rw [Module.finrank_pi, abs_inv, abs_pow, abs_neg, abs_of_pos Real.two_pi_pos,
        Complex.real_smul] at hsc
      have hne : ((2 * Real.pi : ℂ) ^ Fintype.card ι) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast h2pi_ne)
      have hcast : ((((2 * Real.pi) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ := by
        push_cast; rfl
      rw [hcast] at hsc
      have hmul_both := congr_arg (fun w => ((2 * Real.pi : ℂ) ^ Fintype.card ι) * w) hsc
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul_both
      rw [← hmul_both]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [Pi.smul_apply, smul_eq_mul]; congr 1
      · congr 1; funext i; push_cast; ring
      · congr 1; refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
    have hne : ((2 * Real.pi : ℂ) ^ Fintype.card ι) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast h2pi_ne)
    change ∫ x : ι → ℝ, Real.fourierChar (-inner ℝ (e x) v) • f (e x) = _
    have hve : ∀ i, e.symm v i = v i := fun _ => rfl
    simp_rw [hve]
    rw [hscale_int, ← mul_assoc (((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹),
      inv_mul_cancel₀ hne, one_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [f]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      mul_comm (Complex.exp _) (H _), mul_left_comm (Complex.exp _) (H _), ← Complex.exp_add]
    congr 1
    have hinner : inner ℝ (e x) v = ∑ i : ι, x i * v i := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [e, mul_comm]
    rw [hinner]; congr 1
    have hpush : (2 * Real.pi * -∑ i : ι, x i * v i : ℝ) = ∑ i : ι, -(2 * Real.pi * x i * v i) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hpush, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hFf_int : Integrable (𝓕 f) volume := by
    let C₁ : ℝ := C * (Real.exp 1 * (2 : ℝ) ^ M) ^ Fintype.card ι
    have h1d (i : ι) : Integrable (fun r : ℝ =>
        if 0 ≤ r then Real.exp (-σ i * r) * (1 + r) ^ (M + 1) else 0) volume := by
      let A_i : ℝ := (2 : ℝ) ^ (M + 1) * (1 + ((M + 1).factorial : ℝ) / (σ i / 2) ^ (M + 1))
      have hpos : IntegrableOn (fun r : ℝ => Real.exp (-σ i * r) * (1 + r) ^ (M + 1)) (Set.Ici 0) volume := by
        have hdom : IntegrableOn (fun r : ℝ => A_i * Real.exp (-(σ i / 2) * r)) (Set.Ici 0) volume :=
          IntegrableOn.congr_set_ae ((integrableOn_exp_mul_Ioi (by linarith [hσ i] : -(σ i / 2) < 0) 0).const_mul A_i)
            Ioi_ae_eq_Ici.symm
        refine hdom.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun r (hr : 0 ≤ r) => ?_))
        rw [Real.norm_of_nonneg (by positivity)]
        have hpow : (1 + r) ^ (M + 1) ≤ (2 : ℝ) ^ (M + 1) * (1 + r ^ (M + 1)) := by
          rcases le_total r 1 with h | h
          · have : (1 + r) ^ (M + 1) ≤ (2 : ℝ) ^ (M + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (M + 1) * r ^ (M + 1) by positivity]
          · have : (1 + r) ^ (M + 1) ≤ (2 * r) ^ (M + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
            rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (M + 1) by positivity]
        have hfac : r ^ (M + 1) * Real.exp (-(σ i / 2) * r) ≤
            ((M + 1).factorial : ℝ) / (σ i / 2) ^ (M + 1) := by
          have h1 := Real.pow_div_factorial_le_exp ((σ i / 2) * r) (by have := hσ i; positivity) (M + 1)
          have h2 : r ^ (M + 1) ≤ ((M + 1).factorial : ℝ) / (σ i / 2) ^ (M + 1) * Real.exp ((σ i / 2) * r) := by
            calc r ^ (M + 1) = ((M + 1).factorial : ℝ) / (σ i / 2) ^ (M + 1) *
                  (((σ i / 2) * r) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
                  rw [mul_pow]; field_simp [(half_pos (hσ i)).ne', (Nat.cast_pos.mpr (Nat.factorial_pos (M + 1))).ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by have := hσ i; positivity)
          have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(σ i / 2) * r)).le
          rw [mul_assoc, ← Real.exp_add, show (σ i / 2) * r + -(σ i / 2) * r = 0 by ring,
            Real.exp_zero, mul_one] at hmul
          exact hmul
        have hsplit : Real.exp (-σ i * r) = Real.exp (-(σ i / 2) * r) * Real.exp (-(σ i / 2) * r) := by
          rw [← Real.exp_add]; congr 1; ring
        have he1 : Real.exp (-(σ i / 2) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hσ i])
        rw [hsplit]
        calc Real.exp (-(σ i / 2) * r) * Real.exp (-(σ i / 2) * r) * (1 + r) ^ (M + 1)
            ≤ Real.exp (-(σ i / 2) * r) * Real.exp (-(σ i / 2) * r) * ((2 : ℝ) ^ (M + 1) * (1 + r ^ (M + 1))) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (2 : ℝ) ^ (M + 1) * (Real.exp (-(σ i / 2) * r) + r ^ (M + 1) * Real.exp (-(σ i / 2) * r)) *
                Real.exp (-(σ i / 2) * r) := by ring
          _ ≤ A_i * Real.exp (-(σ i / 2) * r) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                (Real.exp_pos _).le
      rw [← integrable_indicator_iff measurableSet_Ici] at hpos
      exact hpos.congr (ae_of_all _ fun r => by by_cases hr : 0 ≤ r <;> simp [hr])
    have hprod_u : Integrable (fun u : ι → ℝ => C₁ * ∏ i : ι,
        if 0 ≤ u i then Real.exp (-σ i * u i) * (1 + u i) ^ (M + 1) else 0) volume :=
      (Integrable.fintype_prod h1d).const_mul C₁
    have hdom_v : Integrable (fun v : EuclideanSpace ℝ ι => C₁ * ∏ i : ι,
        if 0 ≤ v i then Real.exp (-σ i * v i) * (1 + v i) ^ (M + 1) else 0) volume :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hprod_u
    have hcont_Ff : Continuous (𝓕 f) := by
      have heq : (𝓕 f) = fun v => Complex.exp (-∑ i : ι, (σ i : ℂ) * (v i : ℂ)) * polytubeInvLaplace H (e.symm v) :=
        funext hFf_eq
      rw [heq]
      refine (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i))).neg).mul
        ((polytubeInvLaplace_continuous hH_diff hH_bd).comp (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)))
    refine hdom_v.mono' hcont_Ff.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [hFf_eq v]
    by_cases hv : ∀ i, 0 ≤ v i
    · rw [norm_mul, Complex.norm_exp]
      have hre : (-∑ i : ι, (σ i : ℂ) * (v i : ℂ)).re = ∑ i : ι, (-σ i * v i) := by
        rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp
      rw [hre, Real.exp_sum]
      have hpb := polytubeInvLaplace_poly_bound hH_diff hC hH_bd (u := e.symm v) hv
      have hprod_if : (∏ i : ι, if 0 ≤ v i then Real.exp (-σ i * v i) * (1 + v i) ^ (M + 1) else 0) =
          (∏ i : ι, Real.exp (-σ i * v i)) * (∏ i : ι, (1 + v i) ^ (M + 1)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by simp [hv i]
      rw [hprod_if]
      calc (∏ i : ι, Real.exp (-σ i * v i)) * ‖polytubeInvLaplace H (e.symm v)‖
          ≤ (∏ i : ι, Real.exp (-σ i * v i)) * (C₁ * ∏ i : ι, (1 + v i) ^ (M + 1)) :=
            mul_le_mul_of_nonneg_left hpb (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        _ = C₁ * ((∏ i : ι, Real.exp (-σ i * v i)) * ∏ i : ι, (1 + v i) ^ (M + 1)) := by ring
    · push Not at hv; rcases hv with ⟨i₀, hi₀⟩
      have h0 : polytubeInvLaplace H (e.symm v) = 0 :=
        polytubeInvLaplace_eq_zero_of_neg hH_diff hC hH_bd (i₀ := i₀) hi₀
      rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hC (by positivity))
        (Finset.prod_nonneg fun i _ => by split_ifs <;> positivity)
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hFf_int
  let x₀ : EuclideanSpace ℝ ι := e (fun i => -t₀ i / (2 * Real.pi))
  have hfx₀ : f x₀ = H z := by
    dsimp only [f, x₀]
    congr 1; funext i
    have hxi : e (fun j => -t₀ j / (2 * Real.pi)) i = -t₀ i / (2 * Real.pi) := rfl
    rw [hxi, show -(2 * Real.pi * (-t₀ i / (2 * Real.pi))) = t₀ i by field_simp [Real.pi_ne_zero]]
    exact Complex.re_add_im (z i)
  rw [← hfx₀, ← congr_fun hinv x₀, Real.fourierInv_eq, ← hmp.integral_comp' (f := e)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [hFf_eq (e u), Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have heu : e.symm (e u) = u := e.symm_apply_apply u
  rw [heu, ← mul_assoc, ← Complex.exp_add, mul_comm _ (polytubeInvLaplace H u)]
  congr 1; congr 1
  have hinner : inner ℝ (e u) x₀ = ∑ i : ι, u i * (-t₀ i / (2 * Real.pi)) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [e, x₀, mul_comm]
  rw [hinner]
  have hmul : (2 * Real.pi * ∑ i : ι, u i * (-t₀ i / (2 * Real.pi)) : ℝ) = ∑ i : ι, -(t₀ i * u i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp [Real.pi_ne_zero]
  rw [hmul, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hzi : z i = (σ i : ℂ) + (t₀ i : ℂ) * I := (Complex.re_add_im (z i)).symm
  have heui : (e u).ofLp i = u i := rfl
  rw [hzi, heui]; push_cast; ring

end

end SymmetryPhysics.QFT2D.Phi42D
