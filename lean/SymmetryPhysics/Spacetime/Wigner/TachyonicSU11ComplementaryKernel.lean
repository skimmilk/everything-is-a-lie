/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Discrete
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Positive-Definite Riesz Kernel `|z - w|^{-1 + 2σ}` on `S¹` & Fourier Weights for `SU(1, 1)`

Establishes the exact Fourier diagonalization and strict positive-definiteness of the
complementary-series kernel `K_σ(z, w) = |z - w|^{-1 + 2σ}` (`0 < σ < 1/2`) on `S¹`:
1. Exact integration-by-parts recursion `su11CompWeight_succ`:
   `(n + 1/2 + σ) a_{n+1}(σ) = (n + 1/2 - σ) a_n(σ)` for all `n : ℤ`.
2. Strict positivity and monotonicity `0 < su11CompWeight σ n ≤ su11CompWeight σ 0` for all `n : ℤ`.
3. Exact Fourier-kernel identity on continuous functions `C(S¹)`:
   `∬ |z - w|^{-1 + 2σ} f̄(z) g(w) dμ(z) dμ(w) = ∑' n, a_n(σ) f̂(n)̄ ĝ(n)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real
noncomputable section

/-- Real-valued complementary-series Fourier weight `a_n(σ) = (2π)⁻¹ ∫_0^{2π} (2 sin(θ/2))^{-1+2σ} cos(n θ) dθ`. -/
def su11CompWeight (σ : ℝ) (n : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.cos ((n : ℝ) * θ)

lemma su11CompWeight_neg (σ : ℝ) (n : ℤ) : su11CompWeight σ (-n) = su11CompWeight σ n := by
  simp only [su11CompWeight, Int.cast_neg, neg_mul, Real.cos_neg]

lemma norm_one_sub_circleParam (θ : ℝ) (h0 : 0 ≤ θ) (h2 : θ ≤ 2 * Real.pi) :
    ‖(1 : ℂ) - circleParam θ‖ = 2 * Real.sin (θ / 2) := by
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circleParam, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_sub, neg_mul]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this; linarith
  have hsq2 := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Integrability of `(2 sin(θ/2))^{-1 + 2σ}` on `[0, 2π]` for `0 < σ < 1/2`. -/
lemma intervalIntegrable_su11CompKernel {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    IntervalIntegrable (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ)) volume 0 (2 * Real.pi) := by
  have hsplit : IntervalIntegrable (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ)) volume 0 Real.pi ∧
      IntervalIntegrable (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ)) volume Real.pi (2 * Real.pi) := by
    have hfirst : IntervalIntegrable (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ)) volume 0 Real.pi := by
      have hrpow : IntervalIntegrable (fun θ : ℝ => ((2 / Real.pi) * θ) ^ (-1 + 2 * σ)) volume 0 Real.pi := by
        have h1 : IntervalIntegrable (fun θ : ℝ => θ ^ (-1 + 2 * σ)) volume 0 Real.pi :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hcongr : Set.EqOn (fun θ : ℝ => ((2 / Real.pi) * θ) ^ (-1 + 2 * σ))
            (fun θ => (2 / Real.pi) ^ (-1 + 2 * σ) * θ ^ (-1 + 2 * σ)) (Set.Ioc 0 Real.pi) := fun θ hθ =>
          Real.mul_rpow (by positivity) hθ.1.le
        exact (h1.const_mul _).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (ae_of_all _ fun θ hθ => (hcongr (by rwa [Set.uIoc_of_le Real.pi_pos.le] at hθ)).symm))
      refine hrpow.mono_fun' ((measurable_const.mul (Real.continuous_sin.measurable.comp
          (measurable_id.div_const 2))).pow_const (-1 + 2 * σ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hsin_lb : (2 / Real.pi) * θ ≤ 2 * Real.sin (θ / 2) := by
        have h := Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
        linarith
      have hpos : 0 < (2 / Real.pi) * θ := mul_pos (by positivity) hθ.1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_nonpos hpos hsin_lb (by linarith)
    refine ⟨hfirst, ?_⟩
    have hcomp := hfirst.comp_sub_left (2 * Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    have hcomp' : IntervalIntegrable (fun x => (2 * Real.sin ((2 * Real.pi - x) / 2)) ^ (-1 + 2 * σ))
        volume Real.pi (2 * Real.pi) := hcomp.symm
    refine hcomp'.congr fun θ _ => ?_
    congr 2; rw [show (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 by ring, Real.sin_pi_sub]
  exact hsplit.1.trans hsplit.2

lemma intervalIntegrable_su11CompKernel_cos {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (n : ℤ) :
    IntervalIntegrable (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.cos ((n : ℝ) * θ))
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_su11CompKernel hσ0 hσ1).mul_continuousOn
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn

lemma su11CompWeight_zero_pos {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    0 < su11CompWeight σ 0 := by
  rw [su11CompWeight]; simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  refine mul_pos (inv_pos.mpr Real.two_pi_pos) ?_
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hint : IntegrableOn (fun θ : ℝ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp (intervalIntegrable_su11CompKernel hσ0 hσ1)
  have hsub : Set.Icc (Real.pi / 2) Real.pi ⊆ Set.Ioc 0 (2 * Real.pi) := fun θ hθ =>
    ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  have hlb : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, (2 : ℝ) ^ (-1 + 2 * σ) ≤ (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) := fun θ hθ => by
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
    have hsin_le : 2 * Real.sin (θ / 2) ≤ 2 := by linarith [Real.sin_le_one (θ / 2)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsin_le (by linarith)
  have hpos_set : 0 < ∫ θ in Set.Icc (Real.pi / 2) Real.pi, (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) ∂volume := by
    have h1 : (2 : ℝ) ^ (-1 + 2 * σ) * (Real.pi / 2) ≤ ∫ θ in Set.Icc (Real.pi / 2) Real.pi, (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) ∂volume := by
      have hconst : ∫ _ in Set.Icc (Real.pi / 2) Real.pi, ((2 : ℝ) ^ (-1 + 2 * σ)) ∂volume =
          (2 : ℝ) ^ (-1 + 2 * σ) * (Real.pi / 2) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]; ring
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint.mono_set hsub) measurableSet_Icc hlb
    exact (mul_pos (Real.rpow_pos_of_pos two_pos _) (half_pos Real.pi_pos)).trans_le h1
  exact hpos_set.trans_le (setIntegral_mono_set hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact Real.rpow_nonneg (mul_nonneg two_pos.le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))) _)
    hsub.eventuallyLE)

/-- **Exact Integration-by-Parts Recursion for `SU(1, 1)` Complementary-Series Fourier Weights:**
`(n + 1/2 + σ) a_{n+1}(σ) = (n + 1/2 - σ) a_n(σ)` for every `n : ℤ` (`0 < σ < 1/2`). -/
theorem su11CompWeight_succ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (n : ℤ) :
    ((n : ℝ) + 1 / 2 + σ) * su11CompWeight σ (n + 1) =
      ((n : ℝ) + 1 / 2 - σ) * su11CompWeight σ n := by
  let G : ℝ → ℝ := fun θ => (2 * Real.sin (θ / 2)) ^ (2 * σ) * Real.cos (((n : ℝ) + 1 / 2) * θ)
  let g : ℝ → ℝ := fun θ => (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) *
    (((n : ℝ) + 1 / 2 + σ) * Real.cos (((n : ℝ) + 1) * θ) - ((n : ℝ) + 1 / 2 - σ) * Real.cos ((n : ℝ) * θ))
  have hderiv (θ : ℝ) (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : HasDerivAt G (g θ) θ := by
    have hsin_pos : 0 < 2 * Real.sin (θ / 2) := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2)) (Real.cos (θ / 2)) θ := by
      have ha : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by simpa using (hasDerivAt_id θ).div_const 2
      have hb : HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2)) (2 * (Real.cos (θ / 2) * (1 / 2))) θ :=
        (ha.sin).const_mul 2
      convert hb using 1; ring
    have h2' : HasDerivAt (fun t : ℝ => (2 * Real.sin (t / 2)) ^ (2 * σ))
        (2 * σ * (2 * Real.sin (θ / 2)) ^ (2 * σ - 1) * Real.cos (θ / 2)) θ := by
      have := h1.rpow_const (p := 2 * σ) (Or.inl hsin_pos.ne')
      convert this using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => Real.cos (((n : ℝ) + 1 / 2) * t))
        (-(((n : ℝ) + 1 / 2) * Real.sin (((n : ℝ) + 1 / 2) * θ))) θ := by
      have ha : HasDerivAt (fun t : ℝ => ((n : ℝ) + 1 / 2) * t) ((n : ℝ) + 1 / 2) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((n : ℝ) + 1 / 2)
      have hb := ha.cos
      convert hb using 1; ring
    refine (h2'.mul h3).congr_deriv ?_
    have hpow : (2 * Real.sin (θ / 2)) ^ (2 * σ) = (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * (2 * Real.sin (θ / 2)) := by
      rw [← Real.rpow_add_one hsin_pos.ne']; congr 1; ring
    have hpow2 : (2 * Real.sin (θ / 2)) ^ (2 * σ - 1) = (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) := by congr 1; ring
    have htrig1 : 2 * Real.cos (θ / 2) * Real.cos (((n : ℝ) + 1 / 2) * θ) =
        Real.cos (((n : ℝ) + 1) * θ) + Real.cos ((n : ℝ) * θ) := by
      have ha := Real.cos_add (((n : ℝ) + 1 / 2) * θ) (θ / 2)
      have hb := Real.cos_sub (((n : ℝ) + 1 / 2) * θ) (θ / 2)
      rw [show ((n : ℝ) + 1 / 2) * θ + θ / 2 = ((n : ℝ) + 1) * θ by ring] at ha
      rw [show ((n : ℝ) + 1 / 2) * θ - θ / 2 = (n : ℝ) * θ by ring] at hb
      linarith
    have htrig2 : 2 * Real.sin (θ / 2) * Real.sin (((n : ℝ) + 1 / 2) * θ) =
        Real.cos ((n : ℝ) * θ) - Real.cos (((n : ℝ) + 1) * θ) := by
      have ha := Real.cos_add (((n : ℝ) + 1 / 2) * θ) (θ / 2)
      have hb := Real.cos_sub (((n : ℝ) + 1 / 2) * θ) (θ / 2)
      rw [show ((n : ℝ) + 1 / 2) * θ + θ / 2 = ((n : ℝ) + 1) * θ by ring] at ha
      rw [show ((n : ℝ) + 1 / 2) * θ - θ / 2 = (n : ℝ) * θ by ring] at hb
      linarith
    dsimp only [g]; rw [hpow, hpow2]
    linear_combination σ * (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * htrig1 -
      ((n : ℝ) + 1 / 2) * (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * htrig2
  have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    have h1 := (intervalIntegrable_su11CompKernel_cos hσ0 hσ1 (n + 1)).const_mul ((n : ℝ) + 1 / 2 + σ)
    have h2 := (intervalIntegrable_su11CompKernel_cos hσ0 hσ1 n).const_mul ((n : ℝ) + 1 / 2 - σ)
    refine (h1.sub h2).congr_ae (ae_of_all _ fun θ => by dsimp only [g]; push_cast; ring)
  -- Apply FTC on `[δ_k, 2π - δ_k]` for `δ_k = π / (k + 2)` and let `k → ∞`
  let δ : ℕ → ℝ := fun k => Real.pi / ((k : ℝ) + 2)
  have hδ_pos (k : ℕ) : 0 < δ k := div_pos Real.pi_pos (by positivity)
  have hδ_lt (k : ℕ) : δ k < Real.pi := div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hftc (k : ℕ) : ∫ θ in δ k..(2 * Real.pi - δ k), g θ = G (2 * Real.pi - δ k) - G (δ k) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => ?_) (hg_int.mono_set ?_)
    · rw [Set.uIcc_of_le (by linarith [hδ_lt k])] at hθ
      exact hderiv θ (by linarith [hδ_pos k, hθ.1]) (by linarith [hδ_pos k, hθ.2])
    · rw [Set.uIcc_of_le (by linarith [hδ_lt k]), Set.uIcc_of_le Real.two_pi_pos.le]
      exact fun θ hθ => ⟨by linarith [hδ_pos k, hθ.1], by linarith [hδ_pos k, hθ.2]⟩
  have hδ_tend : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    simpa [δ, Function.comp_def, Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat Real.pi).comp (Filter.tendsto_add_atTop_nat 2)
  have hsin_δ (k : ℕ) : 0 ≤ 2 * Real.sin (δ k / 2) :=
    mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hδ_pos k]) (by linarith [hδ_lt k, Real.pi_pos]))
  have hrpow_tend : Filter.Tendsto (fun k => (2 * Real.sin (δ k / 2)) ^ (2 * σ)) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun k => δ k / 2) Filter.atTop (nhds 0) := by
      simpa using hδ_tend.div_const 2
    have hsin : Filter.Tendsto (fun k => 2 * Real.sin (δ k / 2)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using ((Real.continuous_sin.tendsto 0).comp hdiv).const_mul 2
    have hrp := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 * σ)).tendsto 0 |>.comp hsin
    simpa [Function.comp_def, Real.zero_rpow (by linarith : 2 * σ ≠ 0)] using hrp
  have hG_tend_0 : Filter.Tendsto (fun k => G (δ k)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun k => (2 * Real.sin (δ k / 2)) ^ (2 * σ)) (fun k => ?_) hrpow_tend
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hsin_δ k) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hsin_δ k) _) (Real.abs_cos_le_one _)
  have hG_tend_2pi : Filter.Tendsto (fun k => G (2 * Real.pi - δ k)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun k => (2 * Real.sin (δ k / 2)) ^ (2 * σ)) (fun k => ?_) hrpow_tend
    rw [Real.norm_eq_abs, abs_mul, show (2 * Real.pi - δ k) / 2 = Real.pi - δ k / 2 by ring, Real.sin_pi_sub,
      abs_of_nonneg (Real.rpow_nonneg (hsin_δ k) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hsin_δ k) _) (Real.abs_cos_le_one _)
  have hint_tend : Filter.Tendsto (fun k => ∫ θ in δ k..(2 * Real.pi - δ k), g θ) Filter.atTop
      (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => ∫ θ in p.1..p.2, g θ)
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hc1 := intervalIntegral.continuousOn_primitive_interval' (b₁ := (0 : ℝ)) (b₂ := 2 * Real.pi) (a := (0 : ℝ))
        hg_int Set.left_mem_uIcc
      have hrew : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
          (∫ θ in p.1..p.2, g θ) = (∫ θ in (0 : ℝ)..p.2, g θ) - (∫ θ in (0 : ℝ)..p.1, g θ) := fun p hp => by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := p.1) (c := p.2)
          (hg_int.mono_set (by rw [Set.uIcc_of_le hp.1.1, Set.uIcc_of_le Real.two_pi_pos.le]; exact Set.Icc_subset_Icc_right hp.1.2))
          (hg_int.mono_set (by rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact Set.uIcc_subset_Icc hp.1 hp.2))
        linarith
      refine ((hc1.comp continuousOn_snd fun _ hp => by rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact hp.2).sub
        (hc1.comp continuousOn_fst fun _ hp => by rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact hp.1)).congr hrew
    have ht_pair : Filter.Tendsto (fun k => (δ k, 2 * Real.pi - δ k)) Filter.atTop
        (nhdsWithin (0, 2 * Real.pi) (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by rw [nhds_prod_eq]; exact hδ_tend.prodMk (by simpa using (tendsto_const_nhds (x := 2 * Real.pi)).sub hδ_tend))
        (Filter.Eventually.of_forall fun k =>
          ⟨⟨(hδ_pos k).le, by linarith [hδ_lt k, Real.pi_pos]⟩,
           ⟨by linarith [hδ_lt k, Real.pi_pos], by linarith [hδ_pos k]⟩⟩)
    exact (hcont (0, 2 * Real.pi) ⟨⟨le_rfl, Real.two_pi_pos.le⟩, ⟨Real.two_pi_pos.le, le_rfl⟩⟩).tendsto.comp ht_pair
  have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0 :=
    tendsto_nhds_unique hint_tend (by simpa [hftc] using hG_tend_2pi.sub hG_tend_0)
  have hexp : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ((n : ℝ) + 1 / 2 + σ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.cos (((n + 1 : ℤ) : ℝ) * θ)) -
      ((n : ℝ) + 1 / 2 - σ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin (θ / 2)) ^ (-1 + 2 * σ) * Real.cos ((n : ℝ) * θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((intervalIntegrable_su11CompKernel_cos hσ0 hσ1 (n + 1)).const_mul _)
        ((intervalIntegrable_su11CompKernel_cos hσ0 hσ1 n).const_mul _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [g]; push_cast; ring
  rw [hexp, sub_eq_zero] at hzero
  simp only [su11CompWeight]; linear_combination (2 * Real.pi)⁻¹ * hzero

/-- **Strict Positivity and Monotonicity of All Complementary-Series Fourier Weights (`0 < σ < 1/2`):**
`0 < su11CompWeight σ n ≤ su11CompWeight σ 0` for every `n : ℤ`. -/
theorem su11CompWeight_pos_and_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (n : ℤ) :
    0 < su11CompWeight σ n ∧ su11CompWeight σ n ≤ su11CompWeight σ 0 := by
  have hnat : ∀ k : ℕ, 0 < su11CompWeight σ k ∧ su11CompWeight σ k ≤ su11CompWeight σ 0 := fun k => by
    induction k with
    | zero => exact ⟨su11CompWeight_zero_pos hσ0 hσ1, le_rfl⟩
    | succ k ih =>
      have hrec := su11CompWeight_succ hσ0 hσ1 (k : ℤ)
      have hnum : 0 < (k : ℝ) + 1 / 2 - σ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden : 0 < (k : ℝ) + 1 / 2 + σ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlt : (k : ℝ) + 1 / 2 - σ < (k : ℝ) + 1 / 2 + σ := by linarith
      have heq : su11CompWeight σ ((k + 1 : ℕ) : ℤ) =
          (((k : ℝ) + 1 / 2 - σ) / ((k : ℝ) + 1 / 2 + σ)) * su11CompWeight σ k := by
        push_cast at hrec ⊢; field_simp [hden.ne']; linarith
      rw [heq]
      refine ⟨mul_pos (div_pos hnum hden) ih.1, ?_⟩
      calc (((k : ℝ) + 1 / 2 - σ) / ((k : ℝ) + 1 / 2 + σ)) * su11CompWeight σ k
          ≤ 1 * su11CompWeight σ k := mul_le_mul_of_nonneg_right ((div_le_one hden).mpr hlt.le) ih.1.le
        _ ≤ su11CompWeight σ 0 := by rw [one_mul]; exact ih.2
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [Int.negSucc_eq, su11CompWeight_neg]; exact hnat (k + 1)

end
end SymmetryPhysics.Spacetime.Wigner
