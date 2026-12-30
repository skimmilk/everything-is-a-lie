/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CPrincipalWeyl

/-!
# Exact Unitary Equivalence `(ν, m) ≃ (-ν, -m)` for `SL(2, ℂ)` Principal Series

Completes the `ε → 0⁺` regularized Riesz-kernel limit for the Weyl involution `weylSL2C` and
combines it with `sl2c_bruhat_decomp` to prove exact global unitary equivalence:
- `sl2cPrincipalSeriesEquivSymm_intertwines`: `sl2cPrincipalSeriesEquivSymm ν m` intertwines
  `sl2cPrincipalSeriesRep ν m A` with `sl2cPrincipalSeriesRep (-ν) (-m) A` for every `A : SL2C`.
- `wignerZeroPrincipalSeriesEquivSymm_intertwines`: the induced unitary equivalence for the
  zero-momentum Poincaré principal-series representations `wignerZeroPrincipalSeriesRep ν m`
  and `wignerZeroPrincipalSeriesRep (-ν) (-m)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform Classical
noncomputable section

private lemma rpowMulSchwartz_L1_L2_tendsto (f : 𝓢(ℂ, ℂ))
    (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f) :
    Filter.Tendsto (fun n : ℕ => ∫ z : ℂ, ‖rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van z - f z‖ ∂volume)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => ‖(rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van).toLp 2 volume - f.toLp 2 volume‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨U, hU, hvan⟩ := hf_van 0 rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  let M : ℝ := max (r ^ (-(1 / 2 : ℝ))) 1 + 1
  have hdom (n : ℕ) (z : ℂ) :
      ‖rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van z - f z‖ ≤ M * ‖f z‖ := by
    by_cases hf0 : f z = 0
    · simp [rpowMulSchwartz_apply, hf0]
    · have hz0 : z ≠ 0 := fun h => hf0 (by subst h; exact hvan (mem_of_mem_nhds hU))
      have hge_r : r ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        exact hf0 (hvan (hr_sub (by simpa [Metric.mem_ball, dist_zero_right] using hlt)))
      have hε : 0 ≤ 2 * (1 / (4 * ((n : ℝ) + 1))) ∧ 2 * (1 / (4 * ((n : ℝ) + 1))) ≤ 1 / 2 := by
        constructor
        · positivity
        · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h2 : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
      have hrp_le : ‖z‖ ^ (-(2 * (1 / (4 * ((n : ℝ) + 1))))) ≤ max (r ^ (-(1 / 2 : ℝ))) 1 := by
        by_cases hz1 : 1 ≤ ‖z‖
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith)).trans (le_max_right _ _)
        · push Not at hz1
          have h1 : ‖z‖ ^ (-(2 * (1 / (4 * ((n : ℝ) + 1))))) ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz0) hz1.le (by linarith)
          have h2 : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ r ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hr_pos hge_r (by norm_num)
          exact (h1.trans h2).trans (le_max_left _ _)
      rw [rpowMulSchwartz_apply, if_neg hz0,
        show ((‖z‖ ^ (-2 * (1 / (4 * ((n : ℝ) + 1)))) : ℝ) : ℂ) * f z - f z =
          (((‖z‖ ^ (-(2 * (1 / (4 * ((n : ℝ) + 1))))) - 1 : ℝ) : ℂ)) * f z by push_cast; ring_nf,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [abs_le]; constructor
      · linarith [Real.rpow_nonneg (norm_nonneg z) (-(2 * (1 / (4 * ((n : ℝ) + 1))))), le_max_right (r ^ (-(1 / 2 : ℝ))) 1]
      · dsimp only [M]; linarith
  have hpt (z : ℂ) : Filter.Tendsto (fun n : ℕ => ‖rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van z - f z‖)
      Filter.atTop (nhds 0) := by
    by_cases hz0 : z = 0
    · subst hz0; simp [rpowMulSchwartz_apply, hvan (mem_of_mem_nhds hU)]
    · have hexp_tend : Filter.Tendsto (fun n : ℕ => -2 * (1 / (4 * ((n : ℝ) + 1)))) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Filter.Tendsto (fun n : ℕ => -(1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
          simpa using h1.const_mul (-(1 / 2 : ℝ))
        exact h2.congr fun n => by field_simp; ring
      have hrp_tend : Filter.Tendsto (fun n : ℕ => ‖z‖ ^ (-2 * (1 / (4 * ((n : ℝ) + 1))))) Filter.atTop (nhds 1) := by
        have h0 := (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hz0)).tendsto.comp hexp_tend
        rw [Real.rpow_zero] at h0; exact h0
      have ht := (((Complex.continuous_ofReal.tendsto 1).comp hrp_tend).mul_const (f z)).sub (tendsto_const_nhds (x := f z)) |>.norm
      simpa [rpowMulSchwartz_apply, hz0] using ht
  refine ⟨?_, ?_⟩
  · have htd := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
      (F := fun n (z : ℂ) => ‖rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van z - f z‖)
      (f := fun _ : ℂ => (0 : ℝ)) (fun z => M * ‖f z‖)
      (fun n => ((rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van).continuous.sub f.continuous).norm.aestronglyMeasurable)
      ((f.integrable (μ := volume)).norm.const_mul M)
      (fun n => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom n z) (ae_of_all _ hpt)
    simpa only [integral_zero] using htd
  · have hf2 : Integrable (fun z : ℂ => ‖f z‖ ^ 2) volume := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
        (L2.integrable_inner (𝕜 := ℂ) (f.toLp 2 volume) (f.toLp 2 volume)).re.congr
          (by filter_upwards [f.coeFn_toLp 2 volume] with z hz; simp [hz, ← Complex.ofReal_pow])
    have hsq_eq (n : ℕ) : ‖(rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van).toLp 2 volume - f.toLp 2 volume‖ ^ 2 =
        ∫ z : ℂ, ‖rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van z - f z‖ ^ 2 ∂volume := by
      let δ := (rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van).toLp 2 volume - f.toLp 2 volume
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
      rw [show ‖δ‖ ^ 2 = ∫ z, ‖δ z‖ ^ 2 ∂volume by simpa only [inner_self_eq_norm_sq] using hi]
      exact integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub ((rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van).toLp 2 volume) (f.toLp 2 volume),
          (rpowMulSchwartz _ f hf_supp hf_van).coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with z hs h1 h2
        dsimp only [δ]; rw [hs, Pi.sub_apply, h1, h2])
    have htend_sq : Filter.Tendsto (fun n : ℕ => ‖(rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van).toLp 2 volume - f.toLp 2 volume‖ ^ 2)
        Filter.atTop (nhds 0) := by
      simp_rw [hsq_eq]
      have htd := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
        (F := fun n (z : ℂ) => ‖rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van z - f z‖ ^ 2)
        (f := fun _ : ℂ => (0 : ℝ)) (fun z => M ^ 2 * ‖f z‖ ^ 2)
        (fun n => ((continuous_pow (M := ℝ) 2).comp ((rpowMulSchwartz (1 / (4 * ((n : ℝ) + 1))) f hf_supp hf_van).continuous.sub f.continuous).norm).aestronglyMeasurable)
        (hf2.const_mul (M ^ 2))
        (fun n => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hdom n z) 2)
        (ae_of_all _ fun z => by simpa using (hpt z).pow 2)
      simpa only [integral_zero] using htd
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

private lemma fourier_L2_cauchy_schwarz (h₁ h₂ : 𝓢(ℂ, ℂ)) :
    ∫ ξ : ℂ, ‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ∂volume ≤
      ‖h₁.toLp 2 volume‖ * ‖h₂.toLp 2 volume‖ := by
  have h1 : ‖((𝓕 h₁ : 𝓢(ℂ, ℂ))).toLp 2 volume‖ = ‖h₁.toLp 2 volume‖ := by
    rw [← SchwartzMap.toLp_fourier_eq h₁]; exact sl2cFourier.norm_map _
  have h2 : ‖((𝓕 h₂ : 𝓢(ℂ, ℂ))).toLp 2 volume‖ = ‖h₂.toLp 2 volume‖ := by
    rw [← SchwartzMap.toLp_fourier_eq h₂]; exact sl2cFourier.norm_map _
  rw [← h1, ← h2]
  have hnm (h : 𝓢(ℂ, ℂ)) : ∫ ξ : ℂ, ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 ∂volume = ‖((𝓕 h : 𝓢(ℂ, ℂ))).toLp 2 volume‖ ^ 2 := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) ((𝓕 h).toLp 2 volume) ((𝓕 h).toLp 2 volume))
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
    rw [show ‖((𝓕 h : 𝓢(ℂ, ℂ))).toLp 2 volume‖ ^ 2 = ∫ ξ, ‖(((𝓕 h : 𝓢(ℂ, ℂ))).toLp 2 volume : ℂ → ℂ) ξ‖ ^ 2 ∂volume by
      simpa only [inner_self_eq_norm_sq] using hi]
    exact integral_congr_ae (by filter_upwards [(𝓕 h).coeFn_toLp 2 volume] with ξ hξ; rw [hξ])
  have hint (h : 𝓢(ℂ, ℂ)) : Integrable (fun ξ : ℂ => ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2) volume := by
    simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℂ) ((𝓕 h).toLp 2 volume) ((𝓕 h).toLp 2 volume)).re.congr
        (by filter_upwards [(𝓕 h).coeFn_toLp 2 volume] with ξ hξ; simp [hξ, ← Complex.ofReal_pow])
  have hint12 : Integrable (fun ξ : ℂ => ‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖) volume :=
    (((hint h₁).add (hint h₂)).const_mul (1 / 2 : ℝ)).mono'
      ((𝓕 h₁).continuous.norm.aestronglyMeasurable.mul (𝓕 h₂).continuous.norm.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ - ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖)])
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * ‖((𝓕 h₁ : 𝓢(ℂ, ℂ))).toLp 2 volume‖ ^ 2 +
      2 * t * (∫ ξ : ℂ, ‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ∂volume) +
      ‖((𝓕 h₂ : 𝓢(ℂ, ℂ))).toLp 2 volume‖ ^ 2 := by
    have hsum1 : Integrable (fun ξ : ℂ => t ^ 2 * ‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ^ 2 +
        2 * t * (‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖)) volume :=
      ((hint h₁).const_mul _).add (hint12.const_mul _)
    rw [← hnm h₁, ← hnm h₂, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint h₁).const_mul _) (hint12.const_mul _),
      ← integral_add hsum1 (hint h₂)]
    exact integral_nonneg fun ξ => by change 0 ≤ _; nlinarith [sq_nonneg (t * ‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ + ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖)]
  set I12 := ∫ ξ : ℂ, ‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ∂volume
  set A := ‖((𝓕 h₁ : 𝓢(ℂ, ℂ))).toLp 2 volume‖
  set B := ‖((𝓕 h₂ : 𝓢(ℂ, ℂ))).toLp 2 volume‖
  have hI12_nn : 0 ≤ I12 := integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : I12 ^ 2 ≤ (A * B) ^ 2 := by
    by_cases ha0 : A = 0
    · have h10 : ∀ t : ℝ, 0 ≤ 2 * t * I12 + B ^ 2 := fun t => by simpa [ha0] using hquad t
      have hI0 : I12 = 0 := by
        by_contra hne
        have hpos : 0 < I12 := lt_of_le_of_ne hI12_nn (Ne.symm hne)
        have hval := h10 (-(B ^ 2 + 1) / (2 * I12))
        have hcancel : 2 * (-(B ^ 2 + 1) / (2 * I12)) * I12 = -(B ^ 2 + 1) := by field_simp [hpos.ne']
        linarith
      simp [hI0, ha0]
    · have ha_pos : 0 < A ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0))
      have hmul := mul_nonneg ha_pos.le (hquad (-I12 / A ^ 2))
      have hrew : A ^ 2 * ((-I12 / A ^ 2) ^ 2 * A ^ 2 + 2 * (-I12 / A ^ 2) * I12 + B ^ 2) = (A * B) ^ 2 - I12 ^ 2 := by
        field_simp [ha_pos.ne']; ring
      linarith
  nlinarith [sq_nonneg (I12 - A * B), hI12_nn, mul_nonneg (norm_nonneg (((𝓕 h₁ : 𝓢(ℂ, ℂ))).toLp 2 volume))
    (norm_nonneg (((𝓕 h₂ : 𝓢(ℂ, ℂ))).toLp 2 volume))]

private lemma fourier_weighted_inner_tendsto (ν : ℝ) (m : ℤ)
    (Fn Gn : ℕ → 𝓢(ℂ, ℂ)) (F G : 𝓢(ℂ, ℂ))
    (hF1 : Filter.Tendsto (fun n => ∫ z : ℂ, ‖Fn n z - F z‖ ∂volume) Filter.atTop (nhds 0))
    (hG1 : Filter.Tendsto (fun n => ∫ z : ℂ, ‖Gn n z - G z‖ ∂volume) Filter.atTop (nhds 0))
    (hF2 : Filter.Tendsto (fun n => ‖(Fn n).toLp 2 volume - F.toLp 2 volume‖) Filter.atTop (nhds 0))
    (hG2 : Filter.Tendsto (fun n => ‖(Gn n).toLp 2 volume - G.toLp 2 volume‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ =>
      ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * (1 / (4 * ((n : ℝ) + 1)))) : ℝ) : ℂ) *
        Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
        star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume)
      Filter.atTop (nhds ⟪sl2cPrincipalSeriesEquivSymm ν m (F.toLp 2 volume), G.toLp 2 volume⟫_ℂ) := by
  let ε (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_le (n : ℕ) : ε n ≤ 1 / 4 := by
    dsimp only [ε]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
    exact h1.congr fun n => by dsimp only [ε]; field_simp
  let B : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hF_sup (h : 𝓢(ℂ, ℂ)) (ξ : ℂ) : ‖((𝓕 h : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤ ∫ z : ℂ, ‖h z‖ ∂volume := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun z => by
      dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]))
  have hF_unif (n : ℕ) (ξ : ℂ) : ‖((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤
      ∫ z : ℂ, ‖Fn n z - F z‖ ∂volume := by
    have hsub : ((𝓕 (Fn n - F) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ = ((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ := by
      change (SchwartzMap.fourierTransformCLM ℝ (Fn n - F)) ξ = _; rw [map_sub]; rfl
    rw [← hsub]; exact hF_sup (Fn n - F) ξ
  have hG_unif (n : ℕ) (ξ : ℂ) : ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤
      ∫ z : ℂ, ‖Gn n z - G z‖ ∂volume := by
    have hsub : ((𝓕 (Gn n - G) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ = ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ := by
      change (SchwartzMap.fourierTransformCLM ℝ (Gn n - G)) ξ = _; rw [map_sub]; rfl
    rw [← hsub]; exact hF_sup (Gn n - G) ξ
  have hseq_bd : ∀ {a : ℕ → ℝ}, Filter.Tendsto a Filter.atTop (nhds 0) → ∃ C : ℝ, ∀ n : ℕ, a n ≤ C := fun {a} ha => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
    refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ a), fun n => ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn; rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self (a n)).trans (h1.le.trans (le_max_left _ _))
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨CF, hCF⟩ := hseq_bd hF1
  obtain ⟨CG, hCG⟩ := hseq_bd hG1
  have hF_bd (n : ℕ) (ξ : ℂ) : ‖((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤ max CF 0 + ∫ z : ℂ, ‖F z‖ ∂volume := by
    have h1 : ‖((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤ ‖((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ + ‖((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ := by
      calc _ = ‖(((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) + ((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith [hF_unif n ξ, hF_sup F ξ, hCF n, le_max_left CF 0]
  have hG_bd (n : ℕ) (ξ : ℂ) : ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤ max CG 0 + ∫ z : ℂ, ‖G z‖ ∂volume := by
    have h1 : ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤ ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ + ‖((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ := by
      calc _ = ‖(((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) + ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith [hG_unif n ξ, hF_sup G ξ, hCG n, le_max_left CG 0]
  let φ : ℂ → ℂ := sl2cPrincipalPhase (-ν) (-m)
  have hnorm_φ (ξ : ℂ) : ‖φ ξ‖ = 1 := norm_sl2cPrincipalPhase (-ν) (-m) ξ
  have htarget_eq : ⟪sl2cPrincipalSeriesEquivSymm ν m (F.toLp 2 volume), G.toLp 2 volume⟫_ℂ =
      ∫ ξ : ℂ, φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
    rw [← sl2cFourier.inner_map_map, sl2cPrincipalSeriesEquivSymm_fourier, L2.inner_def (𝕜 := ℂ)]
    have hFf : sl2cFourier (F.toLp 2 volume) = (𝓕 F).toLp 2 volume := SchwartzMap.toLp_fourier_eq F
    have hFg : sl2cFourier (G.toLp 2 volume) = (𝓕 G).toLp 2 volume := SchwartzMap.toLp_fourier_eq G
    refine integral_congr_ae ?_
    filter_upwards [sl2cPrincipalMultEquiv_coeFn ν m (sl2cFourier (F.toLp 2 volume)),
      hFf ▸ (𝓕 F).coeFn_toLp 2 volume, hFg ▸ (𝓕 G).coeFn_toLp 2 volume] with ξ h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, ← Complex.star_def, star_mul', sl2cPrincipalPhase_star]; ring
  rw [htarget_eq]
  have hφ_eq (ξ : ℂ) (hξ : ξ ≠ 0) :
      Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m = φ ξ := by
    simp [φ, sl2cPrincipalPhase, hξ]
  have hmeas_prod (p : ℝ) (h₁ h₂ : 𝓢(ℂ, ℂ)) (s : Set ℂ) :
      AEStronglyMeasurable (fun ξ : ℂ => ((‖ξ‖ ^ p : ℝ) : ℂ) * φ ξ * star (((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ)
        (volume.restrict s) :=
    ((((Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const p)).mul
      (measurable_sl2cPrincipalPhase (-ν) (-m))).aestronglyMeasurable.mul
      (𝓕 h₁).continuous.star.aestronglyMeasurable).mul (𝓕 h₂).continuous.aestronglyMeasurable)
  have hint_Bc_gen (n : ℕ) (h₁ h₂ : 𝓢(ℂ, ℂ)) (C₂ : ℝ) (hC₂ : ∀ ξ, ‖((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ≤ C₂) :
      IntegrableOn (fun ξ => ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 h₂ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) Bᶜ volume := by
    have hdom : IntegrableOn (fun ξ => ‖((𝓕 h₁ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * C₂) Bᶜ volume :=
      ((𝓕 h₁).integrable.norm.mul_const C₂).integrableOn
    refine hdom.mono' (hmeas_prod (-2 * ε n) h₁ h₂ Bᶜ) ?_
    filter_upwards [ae_restrict_mem hB_meas.compl] with ξ hξBc
    have hgt1 : 1 < ‖ξ‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξBc
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm_φ, mul_one, norm_star]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (by linarith [hε_pos n])))
      (hC₂ ξ) (norm_nonneg _) (norm_nonneg _)
  have hrew_n (n : ℕ) :
      ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
          star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume =
      (∫ ξ in B, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) +
      (∫ ξ in Bᶜ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) := by
    have hcongr : (fun ξ : ℂ => ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
          star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) =ᵐ[volume]
        fun ξ => ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ := by
      filter_upwards [ae_iff.mpr (show (volume : Measure ℂ) {ξ | ¬ ξ ≠ 0} = 0 by simp)] with ξ hξ
      rw [mul_assoc ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ), hφ_eq ξ hξ]
    have hint_B : IntegrableOn (fun ξ => ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) B volume := by
      refine ((integrableOn_rpow_closedBall_one (σ := 1 / 4) (by norm_num) (by norm_num)).mul_const
        ((max CF 0 + ∫ z, ‖F z‖) * (max CG 0 + ∫ z, ‖G z‖))).mono' (hmeas_prod (-2 * ε n) (Fn n) (Gn n) B) ?_
      filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae (ae_iff.mpr (show (volume : Measure ℂ) {ξ | ¬ ξ ≠ 0} = 0 by simp))] with ξ hξB hξ0
      have hle1 : ‖ξ‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξB
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm_φ, mul_one, norm_star]
      rw [mul_assoc]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hξ0) hle1 (by linarith [hε_le n]))
        (mul_le_mul (hF_bd n ξ) (hG_bd n ξ) (norm_nonneg _) (by positivity)) (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [integral_congr_ae hcongr, ← integral_add_compl hB_meas (by
      rw [← integrableOn_univ, ← Set.union_compl_self B]; exact hint_B.union (hint_Bc_gen n (Fn n) (Gn n) _ (hG_bd n)))]
  have htarget_split :
      ∫ ξ : ℂ, φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume =
      (∫ ξ in B, φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) +
      (∫ ξ in Bᶜ, φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) :=
    (integral_add_compl hB_meas (((𝓕 F).integrable.norm.mul_const (∫ z, ‖G z‖)).mono'
      (((measurable_sl2cPrincipalPhase (-ν) (-m)).aestronglyMeasurable.mul (𝓕 F).continuous.star.aestronglyMeasurable).mul (𝓕 G).continuous.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by
        simp only [norm_mul, hnorm_φ, one_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (hF_sup G ξ) (norm_nonneg _)))).symm
  have hrew_n' : (fun n : ℕ => ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * (1 / (4 * ((n : ℝ) + 1)))) : ℝ) : ℂ) *
        Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
        star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) =
      fun n => (∫ ξ in B, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) +
      (∫ ξ in Bᶜ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) :=
    funext hrew_n
  rw [hrew_n', htarget_split]
  refine Filter.Tendsto.add ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun ξ => ‖ξ‖ ^ (-2 * (1 / 4 : ℝ)) * ((max CF 0 + ∫ z, ‖F z‖) * (max CG 0 + ∫ z, ‖G z‖)))
      (fun n => hmeas_prod (-2 * ε n) (Fn n) (Gn n) B)
      ((integrableOn_rpow_closedBall_one (σ := 1 / 4) (by norm_num) (by norm_num)).mul_const _)
      (fun n => by
        filter_upwards [ae_restrict_mem hB_meas, ae_restrict_of_ae (ae_iff.mpr (show (volume : Measure ℂ) {ξ | ¬ ξ ≠ 0} = 0 by simp))] with ξ hξB hξ0
        have hle1 : ‖ξ‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξB
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm_φ, mul_one, norm_star]
        rw [mul_assoc]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hξ0) hle1 (by linarith [hε_le n]))
          (mul_le_mul (hF_bd n ξ) (hG_bd n ξ) (norm_nonneg _) (by positivity)) (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
      ?_
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (show (volume : Measure ℂ) {ξ | ¬ ξ ≠ 0} = 0 by simp))] with ξ hξ0
    have hrp : Filter.Tendsto (fun n => ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
      have h1 := (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hξ0)).tendsto.comp (hε_tend.const_mul (-2 : ℝ))
      rw [mul_zero, Real.rpow_zero] at h1; exact (Complex.continuous_ofReal.tendsto 1).comp h1
    have hFt : Filter.Tendsto (fun n => star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ)) Filter.atTop (nhds (star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => hF_unif n ξ) hF1))
    have hGt : Filter.Tendsto (fun n => ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) Filter.atTop (nhds (((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => hG_unif n ξ) hG1)
    simpa [one_mul] using ((hrp.mul_const (φ ξ)).mul hFt).mul hGt
  · have hmain : Filter.Tendsto (fun n : ℕ =>
        ∫ ξ in Bᶜ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume)
        Filter.atTop (nhds (∫ ξ in Bᶜ, φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun ξ => ‖((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖)
        (fun n => hmeas_prod (-2 * ε n) F G Bᶜ)
        ((((𝓕 F).integrable.norm.mul_const (∫ z, ‖G z‖)).mono' ((𝓕 F).continuous.norm.aestronglyMeasurable.mul (𝓕 G).continuous.norm.aestronglyMeasurable)
          (ae_of_all _ fun ξ => by dsimp only [Pi.mul_apply]; rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact mul_le_mul_of_nonneg_left (hF_sup G ξ) (norm_nonneg _))).integrableOn)
        (fun n => by
          filter_upwards [ae_restrict_mem hB_meas.compl] with ξ hξBc
          have hgt1 : 1 < ‖ξ‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξBc
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm_φ, mul_one, norm_star]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (by linarith [hε_pos n]))) (norm_nonneg _))
        ?_
      filter_upwards [ae_restrict_mem hB_meas.compl] with ξ hξBc
      have hgt1 : 1 < ‖ξ‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξBc
      have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hrp : Filter.Tendsto (fun n => ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
        have h1 := (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hξ0)).tendsto.comp (hε_tend.const_mul (-2 : ℝ))
        rw [mul_zero, Real.rpow_zero] at h1; exact (Complex.continuous_ofReal.tendsto 1).comp h1
      simpa [one_mul] using ((hrp.mul_const (φ ξ)).mul_const _).mul_const _
    have hrem : Filter.Tendsto (fun n : ℕ =>
        (∫ ξ in Bᶜ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) -
        (∫ ξ in Bᶜ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound (n : ℕ) :
          ‖(∫ ξ in Bᶜ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) -
           (∫ ξ in Bᶜ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume)‖ ≤
          ‖(Fn n).toLp 2 volume - F.toLp 2 volume‖ * ‖(Gn n).toLp 2 volume‖ +
          ‖F.toLp 2 volume‖ * ‖(Gn n).toLp 2 volume - G.toLp 2 volume‖ := by
        have hint1 := hint_Bc_gen n (Fn n) (Gn n) _ (hG_bd n)
        have hint2 := hint_Bc_gen n F G _ (hF_sup G)
        rw [← integral_sub hint1 hint2]
        have hint_a : Integrable (fun ξ : ℂ => ‖((𝓕 (Fn n - F) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖) volume :=
          ((𝓕 (Fn n - F)).integrable.norm.mul_const (max CG 0 + ∫ z, ‖G z‖)).mono'
            ((𝓕 (Fn n - F)).continuous.norm.aestronglyMeasurable.mul (𝓕 (Gn n)).continuous.norm.aestronglyMeasurable)
            (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hG_bd n ξ) (norm_nonneg _))
        have hint_b : Integrable (fun ξ : ℂ => ‖((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n - G) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖) volume :=
          ((𝓕 F).integrable.norm.mul_const (∫ z, ‖(Gn n - G) z‖)).mono'
            ((𝓕 F).continuous.norm.aestronglyMeasurable.mul (𝓕 (Gn n - G)).continuous.norm.aestronglyMeasurable)
            (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (hF_sup (Gn n - G) ξ) (norm_nonneg _))
        calc ‖∫ ξ in Bᶜ, _ ∂volume‖
            ≤ ∫ ξ in Bᶜ, ‖((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ -
                ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ξ in Bᶜ, (‖((𝓕 (Fn n - F) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ +
                ‖((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n - G) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖) ∂volume := by
              refine setIntegral_mono_on (hint1.sub hint2).norm (hint_a.add hint_b).integrableOn hB_meas.compl fun ξ hξBc => ?_
              have hgt1 : 1 < ‖ξ‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξBc
              have hrp : ‖ξ‖ ^ (-2 * ε n) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (by linarith [hε_pos n])
              have hFsub : ((𝓕 (Fn n - F) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ = ((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ := by
                change (SchwartzMap.fourierTransformCLM ℝ (Fn n - F)) ξ = _; rw [map_sub]; rfl
              have hGsub : ((𝓕 (Gn n - G) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ = ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ - ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ := by
                change (SchwartzMap.fourierTransformCLM ℝ (Gn n - G)) ξ = _; rw [map_sub]; rfl
              have hdiff : ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 (Fn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ -
                  ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ * star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ =
                  ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * φ ξ *
                    (star (((𝓕 (Fn n - F) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ +
                     star (((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 (Gn n - G) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) := by
                rw [hFsub, hGsub, star_sub]; ring
              rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
                hnorm_φ, mul_one]
              refine (mul_le_of_le_one_left (norm_nonneg _) hrp).trans ((norm_add_le _ _).trans ?_)
              simp only [norm_mul, norm_star, le_rfl]
          _ ≤ ∫ ξ : ℂ, (‖((𝓕 (Fn n - F) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ +
                ‖((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n - G) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖) ∂volume :=
              setIntegral_le_integral (hint_a.add hint_b) (ae_of_all _ fun _ => by positivity)
          _ = (∫ ξ : ℂ, ‖((𝓕 (Fn n - F) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ∂volume) +
              (∫ ξ : ℂ, ‖((𝓕 F : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ * ‖((𝓕 (Gn n - G) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ‖ ∂volume) :=
              integral_add hint_a hint_b
          _ ≤ ‖(Fn n - F).toLp 2 volume‖ * ‖(Gn n).toLp 2 volume‖ + ‖F.toLp 2 volume‖ * ‖(Gn n - G).toLp 2 volume‖ :=
              add_le_add (fourier_L2_cauchy_schwarz (Fn n - F) (Gn n)) (fourier_L2_cauchy_schwarz F (Gn n - G))
          _ = ‖(Fn n).toLp 2 volume - F.toLp 2 volume‖ * ‖(Gn n).toLp 2 volume‖ +
              ‖F.toLp 2 volume‖ * ‖(Gn n).toLp 2 volume - G.toLp 2 volume‖ := by
              rw [show (Fn n - F).toLp 2 volume = (Fn n).toLp 2 volume - F.toLp 2 volume from map_sub (SchwartzMap.toLpCLM ℝ ℂ 2 volume) _ _,
                show (Gn n - G).toLp 2 volume = (Gn n).toLp 2 volume - G.toLp 2 volume from map_sub (SchwartzMap.toLpCLM ℝ ℂ 2 volume) _ _]
      have hG2_norm : Filter.Tendsto (fun n => ‖(Gn n).toLp 2 volume‖) Filter.atTop (nhds ‖G.toLp 2 volume‖) :=
        continuous_norm.continuousAt.tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.mpr hG2)
      have hbd_tend : Filter.Tendsto (fun n => ‖(Fn n).toLp 2 volume - F.toLp 2 volume‖ * ‖(Gn n).toLp 2 volume‖ +
          ‖F.toLp 2 volume‖ * ‖(Gn n).toLp 2 volume - G.toLp 2 volume‖) Filter.atTop (nhds 0) := by
        simpa using (hF2.mul hG2_norm).add (hG2.const_mul ‖F.toLp 2 volume‖)
      exact squeeze_zero (fun _ => norm_nonneg _) hbound hbd_tend
    simpa using hrem.add hmain

private lemma dense_compact_vanishing_zero_L2 :
    Dense {χ : SL2CPrincipalSeriesL2 | ∃ f : 𝓢(ℂ, ℂ), HasCompactSupport f ∧ VanishesNear ({0} : Set ℂ) f ∧ χ = f.toLp 2 volume} := by
  rw [Metric.dense_iff]; intro χ ε hε
  obtain ⟨_, hf₀_ball, f, rfl⟩ := Metric.dense_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) χ (ε / 2) (half_pos hε)
  let B (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let η (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
    inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by linarith)⟩
  let cut (n : ℕ) (z : ℂ) : ℝ := B n z * (1 - η n z)
  have hcut_bd (n : ℕ) (z : ℂ) : 0 ≤ cut n z ∧ cut n z ≤ 1 :=
    ⟨mul_nonneg (B n).nonneg (sub_nonneg.mpr (η n).le_one),
     mul_le_one₀ (B n).le_one (sub_nonneg.mpr (η n).le_one) (sub_le_self 1 (η n).nonneg)⟩
  let fn (n : ℕ) : 𝓢(ℂ, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := fun z : ℂ => ((cut n z : ℝ) : ℂ) * f z)
      ((((B n).hasCompactSupport.mul_right (f' := fun z => (1 : ℝ) - η n z)).comp_left Complex.ofReal_zero).mul_right)
      ((Complex.ofRealCLM.contDiff.comp ((B n).contDiff.mul ((contDiff_const (c := (1 : ℝ))).sub (η n).contDiff))).mul f.smooth')
  have hfn_supp (n : ℕ) : HasCompactSupport (fn n) :=
    (((B n).hasCompactSupport.mul_right (f' := fun z => (1 : ℝ) - η n z)).comp_left Complex.ofReal_zero).mul_right
  have hfn_van (n : ℕ) : VanishesNear ({0} : Set ℂ) (fn n) := by
    rintro p hp; rw [Set.mem_singleton_iff] at hp; subst hp
    refine ⟨Metric.ball 0 (η n).rIn, Metric.ball_mem_nhds 0 (η n).rIn_pos, fun z hz => ?_⟩
    change ((B n z * (1 - η n z) : ℝ) : ℂ) * f z = 0
    rw [(η n).one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]; simp
  have hf2 : Integrable (fun z : ℂ => ‖f z‖ ^ 2) volume := by
    simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℂ) (f.toLp 2 volume) (f.toLp 2 volume)).re.congr
        (by filter_upwards [f.coeFn_toLp 2 volume] with z hz; simp [hz, ← Complex.ofReal_pow])
  have hL2_tend : Filter.Tendsto (fun n : ℕ => ‖f.toLp 2 volume - (fn n).toLp 2 volume‖ ^ 2) Filter.atTop (nhds 0) := by
    have hsq (n : ℕ) : ‖f.toLp 2 volume - (fn n).toLp 2 volume‖ ^ 2 = ∫ z : ℂ, ‖f z - fn n z‖ ^ 2 ∂volume := by
      let δ := f.toLp 2 volume - (fn n).toLp 2 volume
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
      rw [show ‖δ‖ ^ 2 = ∫ z, ‖δ z‖ ^ 2 ∂volume by simpa only [inner_self_eq_norm_sq] using hi]
      exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub (f.toLp 2 volume) ((fn n).toLp 2 volume), f.coeFn_toLp 2 volume, (fn n).coeFn_toLp 2 volume] with z hs h1 h2; dsimp only [δ]; rw [hs, Pi.sub_apply, h1, h2])
    simp_rw [hsq]
    have htd := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
      (F := fun n (z : ℂ) => ‖f z - fn n z‖ ^ 2) (f := fun _ : ℂ => (0 : ℝ)) (fun z => ‖f z‖ ^ 2)
      (fun n => ((continuous_pow (M := ℝ) 2).comp (f.continuous.sub (fn n).continuous).norm).aestronglyMeasurable) hf2
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        change ‖f z - ((cut n z : ℝ) : ℂ) * f z‖ ≤ ‖f z‖
        rw [show f z - ((cut n z : ℝ) : ℂ) * f z = (((1 - cut n z : ℝ) : ℂ)) * f z by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hcut_bd n z).2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hcut_bd n z).1]))
      (by
        filter_upwards [ae_iff.mpr (show (volume : Measure ℂ) {z | ¬ z ≠ 0} = 0 by simp)] with z hz0
        have hcut_t : Filter.Tendsto (fun n => cut n z) Filter.atTop (nhds 1) := by
          have hB : Filter.Tendsto (fun n => B n z) Filter.atTop (nhds 1) :=
            tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Nat.ceil ‖z‖, fun n hn =>
              ((B n).one_of_mem_closedBall (by simp only [Metric.mem_closedBall, dist_zero_right, B]; linarith [Nat.le_ceil ‖z‖, show (Nat.ceil ‖z‖ : ℝ) ≤ n by exact_mod_cast hn])).symm⟩)
          have hη : Filter.Tendsto (fun n => 1 - η n z) Filter.atTop (nhds 1) := by
            obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖⁻¹
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
            have hlt : ((n : ℝ) + 1)⁻¹ < dist z 0 := by
              rw [dist_zero_right, inv_lt_comm₀ (by positivity) (norm_pos_iff.mpr hz0)]
              linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
            symm; simp [(η n).zero_of_le_dist hlt.le]
          simpa using hB.mul hη
        have ht := (((tendsto_const_nhds (x := f z)).sub (((Complex.continuous_ofReal.tendsto 1).comp hcut_t).mul_const (f z))).norm).pow 2
        simpa [fn, cut] using ht)
    simpa only [integral_zero] using htd
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL2_tend ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
  refine ⟨(fn N).toLp 2 volume, ?_, ⟨fn N, hfn_supp N, hfn_van N, rfl⟩⟩
  have hlt : ‖f.toLp 2 volume - (fn N).toLp 2 volume‖ < ε / 2 := by
    have hN' := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hN'
    exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le hN'
  have h1 : ‖f.toLp 2 volume - χ‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf₀_ball
  have hf_dist : ‖(fn N).toLp 2 volume - χ‖ < ε :=
    calc ‖(fn N).toLp 2 volume - χ‖ = ‖((fn N).toLp 2 volume - f.toLp 2 volume) + (f.toLp 2 volume - χ)‖ := by abel_nf
      _ ≤ ‖(fn N).toLp 2 volume - f.toLp 2 volume‖ + ‖f.toLp 2 volume - χ‖ := norm_add_le _ _
      _ = ‖f.toLp 2 volume - (fn N).toLp 2 volume‖ + ‖f.toLp 2 volume - χ‖ := by rw [norm_sub_rev]
      _ < ε / 2 + ε / 2 := add_lt_add hlt h1
      _ = ε := add_halves ε
  simpa [Metric.mem_ball, dist_eq_norm] using hf_dist

private lemma sl2cPrincipalEquiv_weyl (ν : ℝ) (m : ℤ) (ψ : SL2CPrincipalSeriesL2) :
    sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m weylSL2C ψ) =
      sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C (sl2cPrincipalSeriesEquivSymm ν m ψ) := by
  have hfg_eq (f g : 𝓢(ℂ, ℂ)) (hf_supp : HasCompactSupport f) (hf_van : VanishesNear ({0} : Set ℂ) f)
      (hg_supp : HasCompactSupport g) (hg_van : VanishesNear ({0} : Set ℂ) g) :
      ⟪sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m weylSL2C (f.toLp 2 volume)), g.toLp 2 volume⟫_ℂ =
        ⟪sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C (sl2cPrincipalSeriesEquivSymm ν m (f.toLp 2 volume)), g.toLp 2 volume⟫_ℂ := by
    let wf := weylActSchwartz ν m f hf_supp hf_van
    let wg := weylActSchwartz (-ν) (-m) g hg_supp hg_van
    have hwg_supp := weylActSchwartz_hasCompactSupport (-ν) (-m) g hg_supp hg_van
    have hwg_van := weylActSchwartz_vanishesNear (-ν) (-m) g hg_supp hg_van
    let ε (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 1))
    have hε0 (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
    have hε1 (n : ℕ) : ε n < 1 / 2 := by
      dsimp only [ε]; have : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (one_div_le_one_div_of_le (by norm_num) this).trans_lt (by norm_num)
    have hseq_eq (n : ℕ) :
        ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
            star (((𝓕 wf : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume =
          (-1 : ℂ) ^ m *
            ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
              star (((𝓕 (rpowMulSchwartz (ε n) f hf_supp hf_van) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) *
              ((𝓕 (rpowMulSchwartz (ε n) wg hwg_supp hwg_van) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := by
      have hpos := principalRegKernel_weyl_identity (ε n) ν m f g hf_supp hf_van hg_supp hg_van
      rw [principalRegKernel_fourier_identity (hε0 n) (hε1 n) ν m wf g,
        principalRegKernel_fourier_identity (hε0 n) (hε1 n) ν m (rpowMulSchwartz (ε n) f hf_supp hf_van)
          (rpowMulSchwartz (ε n) wg hwg_supp hwg_van),
        mul_left_comm] at hpos
      exact mul_left_cancel₀ (principalRegConst_ne_zero (hε0 n) (hε1 n) ν m) hpos
    have hlimL := fourier_weighted_inner_tendsto ν m (fun _ => wf) (fun _ => g) wf g
      (by simp) (by simp) (by simp) (by simp)
    have hf_lim := rpowMulSchwartz_L1_L2_tendsto f hf_supp hf_van
    have hwg_lim := rpowMulSchwartz_L1_L2_tendsto wg hwg_supp hwg_van
    have hlimR := (fourier_weighted_inner_tendsto ν m
      (fun n => rpowMulSchwartz (ε n) f hf_supp hf_van) (fun n => rpowMulSchwartz (ε n) wg hwg_supp hwg_van)
      f wg hf_lim.1 hwg_lim.1 hf_lim.2 hwg_lim.2).const_mul ((-1 : ℂ) ^ m)
    have hlim_eq : ⟪sl2cPrincipalSeriesEquivSymm ν m (wf.toLp 2 volume), g.toLp 2 volume⟫_ℂ =
        (-1 : ℂ) ^ m * ⟪sl2cPrincipalSeriesEquivSymm ν m (f.toLp 2 volume), wg.toLp 2 volume⟫_ℂ := by
      have hfun : (fun n : ℕ => ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
            star (((𝓕 wf : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) * ((𝓕 g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume) =
          fun n : ℕ => (-1 : ℂ) ^ m * ∫ ξ : ℂ, ((‖ξ‖ ^ (-2 * ε n) : ℝ) : ℂ) * Complex.exp (I * ((-ν * Real.log ‖ξ‖ : ℝ) : ℂ)) * (ξ / (‖ξ‖ : ℂ)) ^ m *
            star (((𝓕 (rpowMulSchwartz (ε n) f hf_supp hf_van) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ) *
            ((𝓕 (rpowMulSchwartz (ε n) wg hwg_supp hwg_van) : 𝓢(ℂ, ℂ)) : ℂ → ℂ) ξ ∂volume := funext hseq_eq
      rw [hfun] at hlimL
      exact tendsto_nhds_unique hlimL hlimR
    rw [weylActSchwartz_toLp, weylActSchwartz_toLp] at hlim_eq
    have hweyl_sq : weylSL2C * weylSL2C = ⟨!![-1, 0; 0, -1], by rw [Matrix.det_fin_two]; simp⟩ := Subtype.ext <| by
      change weylSL2C.1 * weylSL2C.1 = _; ext i j; fin_cases i <;> fin_cases j <;> simp [weylSL2C, Matrix.mul_apply, Fin.sum_univ_two]
    have hnegI (χ : SL2CPrincipalSeriesL2) :
        sl2cPrincipalSeriesRep (-ν) (-m) (weylSL2C * weylSL2C) χ = ((-1 : ℂ) ^ m) • χ := by
      have hinv : (weylSL2C * weylSL2C)⁻¹ = weylSL2C * weylSL2C := inv_eq_of_mul_eq_one_left (Subtype.ext <| by
        change (weylSL2C * weylSL2C).1 * (weylSL2C * weylSL2C).1 = 1
        rw [hweyl_sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      have hden (z : ℂ) : mobiusDenom (weylSL2C * weylSL2C)⁻¹ z = -1 := by rw [hinv, hweyl_sq]; simp [mobiusDenom]
      have hact (z : ℂ) : mobiusAct (weylSL2C * weylSL2C)⁻¹ z = z := by rw [hinv, hweyl_sq]; simp [mobiusAct, mobiusDenom]
      have hps : psChar (-ν) (-m) (-1 : ℂ) = (-1 : ℂ) ^ m := by
        simp [psChar, _root_.zpow_neg, show ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m by rw [← _root_.inv_zpow, inv_neg, inv_one]]
      have hmem : MemLp (fun z => psChar (-ν) (-m) (mobiusDenom (weylSL2C * weylSL2C)⁻¹ z) * (χ : ℂ → ℂ) (mobiusAct (weylSL2C * weylSL2C)⁻¹ z)) 2 volume :=
        ((Lp.memLp χ).const_smul ((-1 : ℂ) ^ m)).ae_eq (ae_of_all _ fun z => by dsimp only; rw [hden z, hact z, hps]; rfl)
      apply Lp.ext
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul ((-1 : ℂ) ^ m) χ] with z h1 h2
      change (hmem.toLp _ : ℂ → ℂ) z = _
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, hden z, hact z, hps]
    have hadj (u v : SL2CPrincipalSeriesL2) :
        ⟪sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C u, v⟫_ℂ = (-1 : ℂ) ^ m * ⟪u, sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C v⟫_ℂ := by
      have h1 := (sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C).inner_map_map (sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C u) v
      change ⟪(sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C * sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C) u, _⟫_ℂ = _ at h1
      rw [← map_mul, hnegI u, inner_smul_left] at h1
      have hst : (starRingEnd ℂ) ((-1 : ℂ) ^ m) = (-1 : ℂ) ^ m := by rw [← Complex.star_def, star_zpow₀]; simp
      rw [hst] at h1
      exact h1.symm
    rw [hlim_eq, hadj]
  let L₁ : SL2CPrincipalSeriesL2 →L[ℂ] SL2CPrincipalSeriesL2 :=
    (sl2cPrincipalSeriesEquivSymm ν m).toLinearIsometry.toContinuousLinearMap ∘L
      (sl2cPrincipalSeriesRep ν m weylSL2C).toContinuousLinearMap
  let L₂ : SL2CPrincipalSeriesL2 →L[ℂ] SL2CPrincipalSeriesL2 :=
    (sl2cPrincipalSeriesRep (-ν) (-m) weylSL2C).toContinuousLinearMap ∘L
      (sl2cPrincipalSeriesEquivSymm ν m).toLinearIsometry.toContinuousLinearMap
  have hcl_outer : IsClosed {χ : SL2CPrincipalSeriesL2 | L₁ χ = L₂ χ} := isClosed_eq L₁.continuous L₂.continuous
  have hsub_outer : {χ : SL2CPrincipalSeriesL2 | ∃ f : 𝓢(ℂ, ℂ), HasCompactSupport f ∧ VanishesNear ({0} : Set ℂ) f ∧ χ = f.toLp 2 volume} ⊆
      {χ | L₁ χ = L₂ χ} := by
    rintro _ ⟨f, hf_supp, hf_van, rfl⟩
    refine ext_inner_right ℂ fun χ => ?_
    have hcl_inner : IsClosed {η : SL2CPrincipalSeriesL2 | ⟪L₁ (f.toLp 2 volume), η⟫_ℂ = ⟪L₂ (f.toLp 2 volume), η⟫_ℂ} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    have hsub_inner : {η : SL2CPrincipalSeriesL2 | ∃ g : 𝓢(ℂ, ℂ), HasCompactSupport g ∧ VanishesNear ({0} : Set ℂ) g ∧ η = g.toLp 2 volume} ⊆
        {η | ⟪L₁ (f.toLp 2 volume), η⟫_ℂ = ⟪L₂ (f.toLp 2 volume), η⟫_ℂ} := by
      rintro _ ⟨g, hg_supp, hg_van, rfl⟩
      exact hfg_eq f g hf_supp hf_van hg_supp hg_van
    exact (hcl_inner.closure_subset_iff.mpr hsub_inner) (dense_compact_vanishing_zero_L2 χ)
  exact (hcl_outer.closure_subset_iff.mpr hsub_outer) (dense_compact_vanishing_zero_L2 ψ)

/-- **Exact Unitary Equivalence `(ν, m) ≃ (-ν, -m)` for `SL(2, ℂ)` Principal Series:**
for every `A : SL2C` and `ψ : SL2CPrincipalSeriesL2`, `sl2cPrincipalSeriesEquivSymm ν m`
intertwines `sl2cPrincipalSeriesRep ν m A` with `sl2cPrincipalSeriesRep (-ν) (-m) A`. -/
theorem sl2cPrincipalSeriesEquivSymm_intertwines (ν : ℝ) (m : ℤ) (A : SL2C) (ψ : SL2CPrincipalSeriesL2) :
    sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m A ψ) =
      sl2cPrincipalSeriesRep (-ν) (-m) A (sl2cPrincipalSeriesEquivSymm ν m ψ) := by
  have hmul : ∀ {B C : SL2C},
      (∀ χ, sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m B χ) =
        sl2cPrincipalSeriesRep (-ν) (-m) B (sl2cPrincipalSeriesEquivSymm ν m χ)) →
      (∀ χ, sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m C χ) =
        sl2cPrincipalSeriesRep (-ν) (-m) C (sl2cPrincipalSeriesEquivSymm ν m χ)) →
      ∀ χ, sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m (B * C) χ) =
        sl2cPrincipalSeriesRep (-ν) (-m) (B * C) (sl2cPrincipalSeriesEquivSymm ν m χ) := by
    intro B C hB hC χ
    rw [map_mul, map_mul]
    change sl2cPrincipalSeriesEquivSymm ν m (sl2cPrincipalSeriesRep ν m B (sl2cPrincipalSeriesRep ν m C χ)) =
      sl2cPrincipalSeriesRep (-ν) (-m) B (sl2cPrincipalSeriesRep (-ν) (-m) C (sl2cPrincipalSeriesEquivSymm ν m χ))
    rw [hB, hC]
  rcases sl2c_bruhat_decomp A with ⟨a, ha, b, rfl⟩ | ⟨b₁, b₂, c, hc, rfl⟩
  · exact hmul (sl2cPrincipalEquiv_upperUnip ν m b) (sl2cPrincipalEquiv_diag ν m ha) ψ
  · exact hmul (hmul (hmul (sl2cPrincipalEquiv_upperUnip ν m b₁) (sl2cPrincipalEquiv_weyl ν m))
      (sl2cPrincipalEquiv_diag ν m hc)) (sl2cPrincipalEquiv_upperUnip ν m b₂) ψ

/-- **Exact Unitary Equivalence `(ν, m) ≃ (-ν, -m)` for Zero-Momentum Poincaré Principal Series.** -/
theorem wignerZeroPrincipalSeriesEquivSymm_intertwines (ν : ℝ) (m : ℤ) (g : PoincareCover)
    (ψ : SL2CPrincipalSeriesL2) :
    sl2cPrincipalSeriesEquivSymm ν m (wignerZeroPrincipalSeriesRep ν m g ψ) =
      wignerZeroPrincipalSeriesRep (-ν) (-m) g (sl2cPrincipalSeriesEquivSymm ν m ψ) :=
  sl2cPrincipalSeriesEquivSymm_intertwines ν m g.rot ψ

end
end SymmetryPhysics.Spacetime.Wigner
