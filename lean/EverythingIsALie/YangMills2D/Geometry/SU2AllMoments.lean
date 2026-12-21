/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2FourthMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# All-Order `O(t^m)` Moment Bounds and All-Order Kolmogorov Process on `SU(2)`

Extends the fourth-moment estimate of `YangMills2DSU2FourthMoment` to ALL even moments `2m`
(`m : ℕ`) for Driver's continuum Brownian motion on `SU(2) ≅ S³`:

1. **All-order heat-kernel moment bound (`su2_brownian_all_moments_le`):**
   combines the Weyl integration formula on `SU(2)` with the exact non-Abelian instanton Poisson
   summation formula (`heatKernel_poisson_summation`) for `0 < t ≤ 1` (and the diameter bound
   `su2ChordalDistSq ≤ 4` for `t > 1`) to prove
   `∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure ≤ su2MomentConst m * t ^ m`
   for EVERY `m : ℕ` and EVERY `t > 0`, with explicit constant `su2MomentConst m = 2^(m + 6) * (m + 1)!`.
2. **Path-space all-order moments and Markov tail bounds:**
   lifts the heat-kernel bound via `integral_su2PathMeasure_pair` to
   `E[su2ChordalDist(ω s, ω t)^(2m)] ≤ su2MomentConst m * |s - t|^m` for all `m : ℕ` and all
   `s, t ∈ [0, ∞)`, deduces the all-order Markov tail inequality (`su2PathMeasure_markov_chordal_order`),
   and verifies Mathlib's `ProbabilityTheory.IsKolmogorovProcess` with `p = 2m`, `q = m` for every
   `m ≥ 1` (`isKolmogorovProcess_su2PathMeasure_all_orders`).
-/

namespace EverythingIsALie.YangMills2D.DriverBrownian
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal NNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.Topology.VanDerBlij EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory Filter _root_.Topology Set
noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : E4) 1

/-! ### 1. Explicit Moment Constant and Elementary Analytic Estimates -/

/-- Explicit positive constant `C_m = 2^(m + 6) * (m + 1)!` controlling the `2m`-th chordal
moment of `SU(2)` Brownian motion uniformly for all `t > 0`. -/
def su2MomentConst (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (m + 6) * ((m + 1).factorial : ℝ)

theorem su2MomentConst_pos (m : ℕ) : 0 < su2MomentConst m := by
  unfold su2MomentConst; positivity

private lemma two_pow_le_succ_factorial : ∀ m : ℕ, (2 : ℝ) ^ m ≤ ((m + 1).factorial : ℝ)
  | 0 => by norm_num
  | m + 1 => by
      have ih := two_pow_le_succ_factorial m
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      exact mul_le_mul h2 ih (by positivity) (by positivity)

private lemma four_pow_le_su2MomentConst (m : ℕ) : (4 : ℝ) ^ m ≤ su2MomentConst m := by
  unfold su2MomentConst
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 6) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h4]
  exact mul_le_mul hpow (two_pow_le_succ_factorial m) (by positivity) (by positivity)

private lemma two_sub_two_cos_nonneg (x : ℝ) : 0 ≤ 2 - 2 * Real.cos x := by
  linarith [Real.cos_le_one x]

private lemma two_sub_two_cos_le_sq (x : ℝ) : 2 - 2 * Real.cos x ≤ x ^ 2 := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma sin_mul_le_sq (x : ℝ) : Real.sin x * x ≤ x ^ 2 := by
  calc Real.sin x * x ≤ |Real.sin x * x| := le_abs_self _
    _ = |Real.sin x| * |x| := abs_mul _ _
    _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)
    _ = x ^ 2 := by rw [← sq, sq_abs]

private lemma pow_two_mul_add_two_mul_exp_le (m : ℕ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    u ^ (2 * m + 2) * Real.exp (-(u ^ 2) / t) ≤
      (2 * t) ^ (m + 1) * ((m + 1).factorial : ℝ) * Real.exp (-(u ^ 2) / (2 * t)) := by
  set y : ℝ := u ^ 2 / (2 * t)
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hfac : y ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp y :=
    (Finset.single_le_sum (f := fun i => y ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1)))).trans
      (Real.sum_le_exp_of_nonneg hy (m + 2))
  have hpow_le : y ^ (m + 1) ≤ ((m + 1).factorial : ℝ) * Real.exp y := by
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))), mul_comm] at hfac
  have hu_eq : u ^ (2 * m + 2) = (2 * t) ^ (m + 1) * y ^ (m + 1) := by
    dsimp only [y]
    rw [div_pow, mul_div_cancel₀ _ (by positivity : (2 * t) ^ (m + 1) ≠ 0), ← pow_mul]
    congr 1
  have hexp_eq : Real.exp y * Real.exp (-(u ^ 2) / t) = Real.exp (-(u ^ 2) / (2 * t)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [y]; field_simp [ht.ne']; ring
  calc u ^ (2 * m + 2) * Real.exp (-(u ^ 2) / t)
      = (2 * t) ^ (m + 1) * y ^ (m + 1) * Real.exp (-(u ^ 2) / t) := by rw [hu_eq]
    _ ≤ (2 * t) ^ (m + 1) * (((m + 1).factorial : ℝ) * Real.exp y) * Real.exp (-(u ^ 2) / t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          (Real.exp_pos _).le
    _ = (2 * t) ^ (m + 1) * ((m + 1).factorial : ℝ) * (Real.exp y * Real.exp (-(u ^ 2) / t)) := by ring
    _ = (2 * t) ^ (m + 1) * ((m + 1).factorial : ℝ) * Real.exp (-(u ^ 2) / (2 * t)) := by rw [hexp_eq]

private lemma exp_neg_shifted_sq_div_two_le {t θ : ℝ} (ht : 0 < t) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (k : ℤ) :
    Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t)) ≤
      Real.exp (Real.pi ^ 2 / (2 * t)) * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2) := by
  set u : ℝ := θ + 2 * Real.pi * (k : ℝ)
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ hθ0 hθπ 2
  have hsq : (2 * Real.pi * (k : ℝ)) ^ 2 ≤ 2 * u ^ 2 + 2 * Real.pi ^ 2 := by
    have : 2 * Real.pi * (k : ℝ) = u - θ := by simp only [u]; ring
    rw [this]; nlinarith [sq_nonneg (u + θ)]
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * t)
  have h1 : (2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t) = (Real.pi ^ 2 / t) * (k : ℝ) ^ 2 := by ring
  have h2 : (2 * u ^ 2 + 2 * Real.pi ^ 2) / (4 * t) = u ^ 2 / (2 * t) + Real.pi ^ 2 / (2 * t) := by ring
  rw [h1, h2] at hdiv
  rw [neg_div]; linarith

private lemma shifted_gaussian_summable {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Summable (fun k : ℤ => Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t))) := by
  refine (summable_shifted_exp_neg_sq (by positivity : 0 < 2 * Real.pi / t)
    (θ / (2 * Real.pi))).congr fun k => ?_
  congr 1; field_simp [Real.pi_ne_zero, ht.ne']; ring

private lemma integrable_and_integral_tsum_shifted_gaussian_le {t : ℝ} (ht : 0 < t) :
    Integrable (fun θ : ℝ => ∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t)))
        (volume.restrict (Set.Ioc 0 Real.pi)) ∧
      (∫ θ in Set.Ioc (0 : ℝ) Real.pi,
          ∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t))) ≤
        Real.sqrt (2 * Real.pi * t) := by
  let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / (2 * t))
  let F : ℤ → ℝ → ℝ := fun k θ => g (θ + 2 * Real.pi * (k : ℝ))
  have hg_cont : Continuous g := by fun_prop
  have hF_int : ∀ k : ℤ, Integrable (F k) (volume.restrict (Set.Ioc 0 Real.pi)) := fun k =>
    (hg_cont.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hsum_norm : Summable (fun k : ℤ => ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ‖F k θ‖) := by
    let C : ℝ := Real.pi * Real.exp (Real.pi ^ 2 / (2 * t))
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 / t)).mul_left C)
    have hdom : IntegrableOn (fun _ : ℝ => Real.exp (Real.pi ^ 2 / (2 * t)) *
        Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2)) (Set.Ioc 0 Real.pi) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    calc ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ‖F k θ‖
        ≤ ∫ _θ in Set.Ioc (0 : ℝ) Real.pi,
            Real.exp (Real.pi ^ 2 / (2 * t)) * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2) := by
          refine setIntegral_mono_on (hF_int k).norm hdom measurableSet_Ioc fun θ hθ => ?_
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact exp_neg_shifted_sq_div_two_le ht hθ.1.le hθ.2 k
      _ = C * Real.exp (-(Real.pi ^ 2 / t) * (k : ℝ) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
          simp only [C]; ring
  have htsum_int : Integrable (fun θ : ℝ => ∑' k : ℤ, F k θ) (volume.restrict (Set.Ioc 0 Real.pi)) := by
    have hcontOn : ContinuousOn (fun θ : ℝ => ∑' k : ℤ, F k θ) (Set.Icc 0 Real.pi) :=
      continuousOn_tsum (fun k => (hg_cont.comp (continuous_id.add continuous_const)).continuousOn)
        ((summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 / t)).mul_left
          (Real.exp (Real.pi ^ 2 / (2 * t))))
        (fun k θ hθ => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact exp_neg_shifted_sq_div_two_le ht hθ.1 hθ.2 k)
    exact hcontOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hhasSum : HasSum (fun k : ℤ => ∫ θ in Set.Ioc (0 : ℝ) Real.pi, F k θ)
      (∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∑' k : ℤ, F k θ) :=
    hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hg_int : Integrable g volume := by
    have h := integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))
    exact h.congr (Filter.Eventually.of_forall fun u => by
      simp only [g]; congr 1; field_simp [ht.ne'])
  have hg_eval : ∫ u : ℝ, g u = Real.sqrt (2 * Real.pi * t) := by
    have h := integral_gaussian (1 / (2 * t))
    have hrew : (fun u : ℝ => Real.exp (-(1 / (2 * t)) * u ^ 2)) = g := funext fun u => by
      simp only [g]; congr 1; field_simp [ht.ne']
    rw [hrew] at h
    rw [h]; congr 1; field_simp [ht.ne']
  have hshift_eq : ∀ k : ℤ,
      ∫ θ in Set.Ioc (0 : ℝ) Real.pi, F k θ =
        ∫ u in Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * (k : ℝ) + Real.pi), g u := fun k => by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_add_right g (2 * Real.pi * (k : ℝ)),
      zero_add, add_comm Real.pi (2 * Real.pi * (k : ℝ)),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ =>
      Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * (k : ℝ) + Real.pi)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      nlinarith [hx₁.2, hx₂.1, Real.pi_pos]
    · have h1 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      nlinarith [hx₂.2, hx₁.1, Real.pi_pos]
  have hfin_le : ∀ s : Finset ℤ,
      ∑ k ∈ s, (∫ θ in Set.Ioc (0 : ℝ) Real.pi, F k θ) ≤ Real.sqrt (2 * Real.pi * t) := fun s => by
    simp_rw [hshift_eq]
    rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc)
      (fun k₁ _ k₂ _ hne => hdisj hne) (fun _ _ => hg_int.integrableOn), ← hg_eval]
    exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  exact ⟨htsum_int, le_of_tendsto hhasSum (Filter.Eventually.of_forall hfin_le)⟩

/-! ### 2. All-Order `O(t^m)` Heat-Kernel Moment Bounds on `SU(2)` -/

private lemma su2_haar_weyl_real (f : CompactSU 2 → ℝ) (hc : Continuous f)
    (hcl : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g, f g ∂su2HaarMeasure =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * Real.sin θ ^ 2 := by
  have hC := su2_haar_weyl_integration_zero_pi su2HaarMeasure (fun g => (f g : ℂ))
    (Complex.continuous_ofReal.comp hc) (fun g h => by simp [hcl])
  have h1 : ∫ g, (f g : ℂ) ∂su2HaarMeasure = ((∫ g, f g ∂su2HaarMeasure : ℝ) : ℂ) := integral_ofReal
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, (f (su2Torus θ) : ℂ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) =
      ((∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact intervalIntegral.integral_ofReal
  rw [h1, h2, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

private lemma su2_brownian_all_moments_le_of_le_one (m : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure ≤ su2MomentConst m * t ^ m := by
  have hf_cont : Continuous (fun U : CompactSU 2 => (su2ChordalDistSq U) ^ m * heatKernel t U) :=
    ((continuous_const.sub (continuous_su2CharOnGroup 1)).pow m).mul (continuous_heatKernel ht)
  have hf_conj : ∀ U V : CompactSU 2,
      (su2ChordalDistSq (V * U * V⁻¹)) ^ m * heatKernel t (V * U * V⁻¹) =
        (su2ChordalDistSq U) ^ m * heatKernel t U := fun U V => by
    simp only [su2ChordalDistSq, su2CharOnGroup_conj, heatKernel_conj]
  rw [su2_haar_weyl_real _ hf_cont hf_conj, intervalIntegral.integral_of_le Real.pi_pos.le]
  let A : ℝ := (2 * t) ^ (m + 1) * ((m + 1).factorial : ℝ)
  let pref : ℝ := (4 * Real.exp (t / 4)) / (Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hpref_nn : 0 ≤ pref := by
    dsimp only [pref]
    have ht32 : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    positivity
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (2 / Real.pi) * ((su2ChordalDistSq (su2Torus θ)) ^ m * heatKernel t (su2Torus θ) * Real.sin θ ^ 2) ≤
        pref * A * ∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t)) := fun θ hθ => by
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have hch : su2ChordalDistSq (su2Torus θ) = 2 - 2 * Real.cos θ := by
      unfold su2ChordalDistSq; rw [su2CharOnGroup_torus_one]
    rw [hch, heatKernel_poisson_summation ht hθ.1 hθ.2]
    have halg : (2 / Real.pi) * ((2 - 2 * Real.cos θ) ^ m *
          (Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ)) *
            ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t)) *
          Real.sin θ ^ 2) =
        pref * ∑' k : ℤ, (2 - 2 * Real.cos θ) ^ m * Real.sin θ * (θ + 2 * Real.pi * (k : ℝ)) *
          Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by
      have hfactor : (2 / Real.pi) * ((2 - 2 * Real.cos θ) ^ m *
            (Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ))) *
            Real.sin θ ^ 2) =
          pref * ((2 - 2 * Real.cos θ) ^ m * Real.sin θ) := by
        dsimp only [pref]
        have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have ht32_ne : t ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        have hpi_div : (2 / Real.pi) * (2 * Real.sqrt Real.pi) = 4 / Real.sqrt Real.pi := by
          rw [div_mul_eq_mul_div, div_eq_div_iff Real.pi_ne_zero hspi_ne]
          have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
          linarith [show 2 * (2 * Real.sqrt Real.pi) * Real.sqrt Real.pi =
            4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) by ring]
        calc (2 / Real.pi) * ((2 - 2 * Real.cos θ) ^ m *
                (Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ))) *
                Real.sin θ ^ 2)
            = ((2 / Real.pi) * (2 * Real.sqrt Real.pi)) *
                (Real.exp (t / 4) / (t ^ (3 / 2 : ℝ) * Real.sin θ) * Real.sin θ ^ 2 *
                  (2 - 2 * Real.cos θ) ^ m) := by ring
          _ = (4 / Real.sqrt Real.pi) *
                (Real.exp (t / 4) / (t ^ (3 / 2 : ℝ) * Real.sin θ) * Real.sin θ ^ 2 *
                  (2 - 2 * Real.cos θ) ^ m) := by rw [hpi_div]
          _ = 4 * Real.exp (t / 4) / (Real.sqrt Real.pi * t ^ (3 / 2 : ℝ)) *
                ((2 - 2 * Real.cos θ) ^ m * Real.sin θ) := by
              field_simp [hspi_ne, ht32_ne, hsin]
      calc (2 / Real.pi) * ((2 - 2 * Real.cos θ) ^ m *
              (Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ)) *
                ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t)) *
              Real.sin θ ^ 2)
          = ((2 / Real.pi) * ((2 - 2 * Real.cos θ) ^ m *
              (Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ))) *
              Real.sin θ ^ 2)) *
            ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by ring
        _ = pref * ((2 - 2 * Real.cos θ) ^ m * Real.sin θ) *
            ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by
              rw [hfactor]
        _ = pref * ∑' k : ℤ, ((2 - 2 * Real.cos θ) ^ m * Real.sin θ) *
            ((θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t)) := by
              rw [mul_assoc, ← tsum_mul_left]
        _ = pref * ∑' k : ℤ, (2 - 2 * Real.cos θ) ^ m * Real.sin θ * (θ + 2 * Real.pi * (k : ℝ)) *
            Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t) := by
              congr 1; refine tsum_congr fun k => by ring
    rw [halg, mul_assoc pref A]
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    rw [← tsum_mul_left]
    have hs1 : Summable (fun k : ℤ => (2 - 2 * Real.cos θ) ^ m * Real.sin θ *
        (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t)) := by
      have h := (summable_instanton_terms ht θ).mul_left ((2 - 2 * Real.cos θ) ^ m * Real.sin θ)
      exact h.congr fun k => by ring
    have hs2 : Summable (fun k : ℤ => A * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t))) :=
      (shifted_gaussian_summable ht θ).mul_left A
    refine hs1.tsum_le_tsum (fun k => ?_) hs2
    set u : ℝ := θ + 2 * Real.pi * (k : ℝ)
    have hcos_per : Real.cos θ = Real.cos u := by
      dsimp only [u]; rw [show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
    have hsin_per : Real.sin θ = Real.sin u := by
      dsimp only [u]; rw [show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
    have hpow_le : (2 - 2 * Real.cos θ) ^ m ≤ u ^ (2 * m) := by
      rw [hcos_per, pow_mul]
      exact pow_le_pow_left₀ (two_sub_two_cos_nonneg u) (two_sub_two_cos_le_sq u) m
    have hsinu : Real.sin θ * u ≤ u ^ 2 := by rw [hsin_per]; exact sin_mul_le_sq u
    have hprod_le : (2 - 2 * Real.cos θ) ^ m * Real.sin θ * u ≤ u ^ (2 * m + 2) := by
      calc (2 - 2 * Real.cos θ) ^ m * Real.sin θ * u
          = (2 - 2 * Real.cos θ) ^ m * (Real.sin θ * u) := by ring
        _ ≤ (2 - 2 * Real.cos θ) ^ m * u ^ 2 :=
            mul_le_mul_of_nonneg_left hsinu (pow_nonneg (two_sub_two_cos_nonneg θ) m)
        _ ≤ u ^ (2 * m) * u ^ 2 := mul_le_mul_of_nonneg_right hpow_le (sq_nonneg u)
        _ = u ^ (2 * m + 2) := by rw [← pow_add]
    calc (2 - 2 * Real.cos θ) ^ m * Real.sin θ * u * Real.exp (-(u ^ 2) / t)
        ≤ u ^ (2 * m + 2) * Real.exp (-(u ^ 2) / t) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
      _ ≤ A * Real.exp (-(u ^ 2) / (2 * t)) := pow_two_mul_add_two_mul_exp_le m ht u
  obtain ⟨hG_int, hG_le⟩ := integrable_and_integral_tsum_shifted_gaussian_le ht
  have hLHS_int : Integrable (fun θ : ℝ => (2 / Real.pi) *
      ((su2ChordalDistSq (su2Torus θ)) ^ m * heatKernel t (su2Torus θ) * Real.sin θ ^ 2))
      (volume.restrict (Set.Ioc 0 Real.pi)) := by
    have hcont : Continuous (fun θ : ℝ => (2 / Real.pi) *
        ((su2ChordalDistSq (su2Torus θ)) ^ m * heatKernel t (su2Torus θ) * Real.sin θ ^ 2)) :=
      continuous_const.mul (((hf_cont.comp continuous_su2Torus_map)).mul (Real.continuous_sin.pow 2))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi),
      (2 / Real.pi) * ((su2ChordalDistSq (su2Torus θ)) ^ m * heatKernel t (su2Torus θ) * Real.sin θ ^ 2) ≤
        pref * A * ∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t)) := by
    have hmem : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi), θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi := by
        rw [ae_iff]; simp
      filter_upwards [hne] with θ hne hIoc
      exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne⟩
    filter_upwards [hmem] with θ hθ
    exact hpt θ hθ
  have hint_le : (2 / Real.pi) * ∫ θ in Set.Ioc (0 : ℝ) Real.pi,
        (su2ChordalDistSq (su2Torus θ)) ^ m * heatKernel t (su2Torus θ) * Real.sin θ ^ 2 ≤
      pref * A * Real.sqrt (2 * Real.pi * t) := by
    rw [← integral_const_mul]
    calc ∫ θ in Set.Ioc (0 : ℝ) Real.pi, (2 / Real.pi) *
            ((su2ChordalDistSq (su2Torus θ)) ^ m * heatKernel t (su2Torus θ) * Real.sin θ ^ 2)
        ≤ ∫ θ in Set.Ioc (0 : ℝ) Real.pi,
            pref * A * ∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t)) :=
          integral_mono_ae hLHS_int (hG_int.const_mul (pref * A)) hae
      _ = pref * A * ∫ θ in Set.Ioc (0 : ℝ) Real.pi,
            ∑' k : ℤ, Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / (2 * t)) :=
          integral_const_mul _ _
      _ ≤ pref * A * Real.sqrt (2 * Real.pi * t) :=
          mul_le_mul_of_nonneg_left hG_le (mul_nonneg hpref_nn hA_nn)
  refine hint_le.trans ?_
  have hsimplify : pref * A * Real.sqrt (2 * Real.pi * t) =
      (4 * Real.exp (t / 4) * Real.sqrt 2 * (2 : ℝ) ^ (m + 1)) * ((m + 1).factorial : ℝ) * t ^ m := by
    dsimp only [pref, A]
    have ht32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt (2 * Real.pi * t) = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt t := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_mul (by norm_num)]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    rw [ht32, hsqrt, mul_pow, pow_succ t m]
    field_simp [hspi, hst, ht.ne']
  rw [hsimplify]
  have hexp3 : Real.exp (t / 4) ≤ 3 :=
    (Real.exp_le_exp.mpr (show t / 4 ≤ 1 by linarith)).trans (by linarith [Real.exp_one_lt_d9])
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcoef : 4 * Real.exp (t / 4) * Real.sqrt 2 * (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 6) := by
    have h24 : 4 * Real.exp (t / 4) * Real.sqrt 2 ≤ 32 := by nlinarith [Real.exp_pos (t / 4), Real.sqrt_nonneg 2]
    have hpow : (2 : ℝ) ^ (m + 6) = 32 * (2 : ℝ) ^ (m + 1) := by
      rw [show m + 6 = 5 + (m + 1) by omega, pow_add]; norm_num
    rw [hpow]
    exact mul_le_mul_of_nonneg_right h24 (by positivity)
  unfold su2MomentConst
  have hfac_t : 0 ≤ ((m + 1).factorial : ℝ) * t ^ m := by positivity
  calc (4 * Real.exp (t / 4) * Real.sqrt 2 * (2 : ℝ) ^ (m + 1)) * ((m + 1).factorial : ℝ) * t ^ m
      = (4 * Real.exp (t / 4) * Real.sqrt 2 * (2 : ℝ) ^ (m + 1)) * (((m + 1).factorial : ℝ) * t ^ m) := by ring
    _ ≤ (2 : ℝ) ^ (m + 6) * (((m + 1).factorial : ℝ) * t ^ m) := mul_le_mul_of_nonneg_right hcoef hfac_t
    _ = (2 : ℝ) ^ (m + 6) * ((m + 1).factorial : ℝ) * t ^ m := by ring

/-- **All-Order `O(t^m)` Heat-Kernel Moment Bound on `SU(2)`:**
for EVERY `m : ℕ` and EVERY `t > 0`,
`∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure ≤ su2MomentConst m * t ^ m`. -/
theorem su2_brownian_all_moments_le (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure ≤ su2MomentConst m * t ^ m := by
  by_cases ht1 : t ≤ 1
  · exact su2_brownian_all_moments_le_of_le_one m ht ht1
  · push Not at ht1
    have hLHS_int : Integrable (fun U : CompactSU 2 => (su2ChordalDistSq U) ^ m * heatKernel t U)
        su2HaarMeasure :=
      (((continuous_const.sub (continuous_su2CharOnGroup 1)).pow m).mul
        (continuous_heatKernel ht)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hRHS_int : Integrable (fun U : CompactSU 2 => (4 : ℝ) ^ m * heatKernel t U) su2HaarMeasure :=
      (continuous_const.mul (continuous_heatKernel ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure ≤ (4 : ℝ) ^ m := by
      calc ∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure
          ≤ ∫ U, (4 : ℝ) ^ m * heatKernel t U ∂su2HaarMeasure :=
            integral_mono hLHS_int hRHS_int fun U =>
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (su2ChordalDistSq_nonneg U) (su2ChordalDistSq_le_four U) m)
                (heatKernel_pos ht U).le
        _ = (4 : ℝ) ^ m := by rw [integral_const_mul, integral_heatKernel_one ht, mul_one]
    have htm : (1 : ℝ) ≤ t ^ m := one_le_pow₀ ht1.le
    calc ∫ U, (su2ChordalDistSq U) ^ m * heatKernel t U ∂su2HaarMeasure
        ≤ (4 : ℝ) ^ m := h1
      _ ≤ su2MomentConst m := four_pow_le_su2MomentConst m
      _ ≤ su2MomentConst m * t ^ m := le_mul_of_one_le_right (su2MomentConst_pos m).le htm

/-! ### 3. Path-Space All-Order Moments, `IsKolmogorovProcess`, and Markov Tail Bounds -/

/-- **All-Order Path-Space Moment Bound under `su2PathMeasure`:**
for EVERY `m : ℕ` and ALL `s, t ∈ [0, ∞)`,
`E[su2ChordalDist(ω s, ω t)^(2m)] ≤ su2MomentConst m * |s - t|^m`. -/
theorem integral_su2PathMeasure_chordalDist_pow_two_mul (m : ℕ) (s t : Set.Ici (0 : ℝ)) :
    ∫ ω, su2ChordalDist (ω s) (ω t) ^ (2 * m) ∂su2PathMeasure ≤
      su2MomentConst m * |s.1 - t.1| ^ m := by
  have hψ_cont : Continuous (fun U : CompactSU 2 => (su2ChordalDistSq U) ^ m) :=
    (continuous_const.sub (continuous_su2CharOnGroup 1)).pow m
  rcases lt_trichotomy s.1 t.1 with hlt | heq | hgt
  · have hrew : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ (2 * m)) =
        fun ω => (su2ChordalDistSq ((ω s)⁻¹ * ω t)) ^ m := funext fun ω => by
      rw [pow_mul, su2ChordalDist_sq]
    rw [hrew, integral_su2PathMeasure_pair hlt (ψ := fun U => (su2ChordalDistSq U) ^ m) hψ_cont]
    have hcomm : (∫ X, heatKernel (t.1 - s.1) X * (su2ChordalDistSq X) ^ m ∂su2HaarMeasure) =
        ∫ X, (su2ChordalDistSq X) ^ m * heatKernel (t.1 - s.1) X ∂su2HaarMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => by ring)
    rw [hcomm, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact su2_brownian_all_moments_le m (sub_pos.mpr hlt)
  · have hst : s = t := Subtype.ext heq
    subst hst
    cases m with
    | zero =>
        simp only [mul_zero, pow_zero, integral_const, probReal_univ, one_smul, mul_one]
        unfold su2MomentConst; norm_num
    | succ m =>
        simp [su2ChordalDist_self]
  · have hcomm : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ (2 * m)) =
        fun ω => su2ChordalDist (ω t) (ω s) ^ (2 * m) := funext fun ω => by rw [su2ChordalDist_comm]
    rw [hcomm, abs_sub_comm]
    have hrew : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω t) (ω s) ^ (2 * m)) =
        fun ω => (su2ChordalDistSq ((ω t)⁻¹ * ω s)) ^ m := funext fun ω => by
      rw [pow_mul, su2ChordalDist_sq]
    rw [hrew, integral_su2PathMeasure_pair hgt (ψ := fun U => (su2ChordalDistSq U) ^ m) hψ_cont]
    have hcomm2 : (∫ X, heatKernel (s.1 - t.1) X * (su2ChordalDistSq X) ^ m ∂su2HaarMeasure) =
        ∫ X, (su2ChordalDistSq X) ^ m * heatKernel (s.1 - t.1) X ∂su2HaarMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => by ring)
    rw [hcomm2, abs_of_neg (sub_neg.mpr hgt), neg_sub]
    exact su2_brownian_all_moments_le m (sub_pos.mpr hgt)

private lemma measurable_chordalDist_pow (k : ℕ) (s t : Set.Ici (0 : ℝ)) :
    Measurable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ k) := by
  have hsu2S3_meas : Measurable (su2EquivS3 : CompactSU 2 → S3) := su2EquivS3.continuous.measurable
  have hrew : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ k) =
      fun ω => dist (su2EquivS3 (ω s)) (su2EquivS3 (ω t)) ^ k :=
    funext fun ω => by rw [su2ChordalDist_eq_s3_dist]
  rw [hrew]
  exact ((hsu2S3_meas.comp (measurable_pi_apply s)).dist
    (hsu2S3_meas.comp (measurable_pi_apply t))).pow_const k

private lemma integrable_chordalDist_pow_two_mul (m : ℕ) (s t : Set.Ici (0 : ℝ)) :
    Integrable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ (2 * m))
      su2PathMeasure :=
  Integrable.of_bound (measurable_chordalDist_pow (2 * m) s t).aestronglyMeasurable ((4 : ℝ) ^ m)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (su2ChordalDist_nonneg _ _) _),
        pow_mul, su2ChordalDist_sq]
      exact pow_le_pow_left₀ (su2ChordalDistSq_nonneg _) (su2ChordalDistSq_le_four _) m)

/-- **All-Order `ProbabilityTheory.IsKolmogorovProcess` on `SU(2) ≅ S³`:**
for EVERY `m ≥ 1`, the `S³`-valued coordinate process `t, ω ↦ su2EquivS3 (ω t)` under
`su2PathMeasure` satisfies Mathlib's `IsKolmogorovProcess` with `p = 2m`, `q = m`, and
`M = su2MomentConst m`. -/
theorem isKolmogorovProcess_su2PathMeasure_all_orders {m : ℕ} (hm : 1 ≤ m) :
    ProbabilityTheory.IsKolmogorovProcess
      (fun (t : Set.Ici (0 : ℝ)) (ω : Set.Ici (0 : ℝ) → CompactSU 2) => su2EquivS3 (ω t))
      su2PathMeasure (2 * (m : ℝ)) (m : ℝ) ⟨su2MomentConst m, (su2MomentConst_pos m).le⟩ := by
  have hsu2S3_meas : Measurable (su2EquivS3 : CompactSU 2 → S3) := su2EquivS3.continuous.measurable
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ProbabilityTheory.IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun s => hsu2S3_meas.comp (measurable_pi_apply s)) (fun s t => ?_)
    (by linarith) hm_pos
  have hint := integrable_chordalDist_pow_two_mul m s t
  have hlin : ∫⁻ ω, edist (su2EquivS3 (ω s)) (su2EquivS3 (ω t)) ^ (2 * (m : ℝ)) ∂su2PathMeasure =
      ENNReal.ofReal (∫ ω, su2ChordalDist (ω s) (ω t) ^ (2 * m) ∂su2PathMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => pow_nonneg (su2ChordalDist_nonneg _ _) _)]
    refine lintegral_congr fun ω => ?_
    rw [edist_dist, ← su2ChordalDist_eq_s3_dist,
      ENNReal.ofReal_rpow_of_nonneg (su2ChordalDist_nonneg _ _) (by linarith),
      show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [hlin]
  calc ENNReal.ofReal (∫ ω, su2ChordalDist (ω s) (ω t) ^ (2 * m) ∂su2PathMeasure)
      ≤ ENNReal.ofReal (su2MomentConst m * |s.1 - t.1| ^ m) :=
        ENNReal.ofReal_le_ofReal (integral_su2PathMeasure_chordalDist_pow_two_mul m s t)
    _ = ENNReal.ofNNReal ⟨su2MomentConst m, (su2MomentConst_pos m).le⟩ * edist s t ^ (m : ℝ) := by
        rw [ENNReal.ofReal_mul (su2MomentConst_pos m).le, edist_dist, Subtype.dist_eq, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_pos.le, Real.rpow_natCast]
        congr 1; exact ENNReal.ofReal_eq_coe_nnreal (su2MomentConst_pos m).le

/-- **All-Order Markov Tail Bound for Chordal Increments under `su2PathMeasure`:**
for EVERY `m : ℕ`, `s, t ∈ [0, ∞)`, and `ε > 0`,
`P(su2ChordalDist(ω s, ω t) ≥ ε) ≤ (su2MomentConst m * |s - t|^m) / ε^(2m)`. -/
theorem su2PathMeasure_markov_chordal_order (m : ℕ) {s t : Set.Ici (0 : ℝ)} {ε : ℝ} (hε : 0 < ε) :
    su2PathMeasure { ω | ε ≤ su2ChordalDist (ω s) (ω t) } ≤
      ENNReal.ofReal ((su2MomentConst m * |s.1 - t.1| ^ m) / ε ^ (2 * m)) := by
  have hmeas := measurable_chordalDist_pow (2 * m) s t
  have hint := integrable_chordalDist_pow_two_mul m s t
  have hsub : { ω : Set.Ici (0 : ℝ) → CompactSU 2 | ε ≤ su2ChordalDist (ω s) (ω t) } ⊆
      { ω | ENNReal.ofReal (ε ^ (2 * m)) ≤ ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ (2 * m)) } :=
    fun ω hω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω (2 * m))
  have hmul := mul_meas_ge_le_lintegral₀ (μ := su2PathMeasure)
    hmeas.ennreal_ofReal.aemeasurable (ENNReal.ofReal (ε ^ (2 * m)))
  have hlint : ∫⁻ ω, ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ (2 * m)) ∂su2PathMeasure ≤
      ENNReal.ofReal (su2MomentConst m * |s.1 - t.1| ^ m) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => pow_nonneg (su2ChordalDist_nonneg _ _) _)]
    exact ENNReal.ofReal_le_ofReal (integral_su2PathMeasure_chordalDist_pow_two_mul m s t)
  have hεp : ENNReal.ofReal (ε ^ (2 * m)) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε _)).ne'
  calc su2PathMeasure { ω | ε ≤ su2ChordalDist (ω s) (ω t) }
      ≤ su2PathMeasure { ω | ENNReal.ofReal (ε ^ (2 * m)) ≤ ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ (2 * m)) } :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ (2 * m)) ∂su2PathMeasure) /
          ENNReal.ofReal (ε ^ (2 * m)) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hεp) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hmul
    _ ≤ ENNReal.ofReal (su2MomentConst m * |s.1 - t.1| ^ m) / ENNReal.ofReal (ε ^ (2 * m)) :=
        ENNReal.div_le_div_right hlint _
    _ = ENNReal.ofReal ((su2MomentConst m * |s.1 - t.1| ^ m) / ε ^ (2 * m)) :=
        (ENNReal.ofReal_div_of_pos (pow_pos hε _)).symm

end
end EverythingIsALie.YangMills2D.DriverBrownian
