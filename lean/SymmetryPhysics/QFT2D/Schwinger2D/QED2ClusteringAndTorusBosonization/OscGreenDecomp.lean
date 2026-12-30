/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.TorusGreenKronecker
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.OscillatingModeExpectation

/-!
# Exact Decomposition of the 2D Schwinger Oscillating-Mode Green's Function `oscGreen`

Derives the exact finite-volume decomposition of the oscillating-mode two-point covariance
`oscGreen L₁ L₂ e d` on every rectangular torus `T²(L₁, L₂)` (`L₁, L₂ > 0`, `e ≠ 0`,
`d ∉ L₁ ℤ × L₂ ℤ`):
`4 e² oscGreen L₁ L₂ e d = 4π G₀^{T²}(L₁, L₂; d) - 4π G_{m_γ}^{T²}(L₁, L₂; d) + 4π² / (e² L₁ L₂)`.
Also proves the exact `Q = 0` opposite-chirality oscillating-mode Gaussian expectation
`𝔼[e^{2e(φ_N(x) - φ_N(y))}] → exp(4 e² (K - G(x - y)))`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-- **Exact Oscillating-Mode Green's Function Decomposition on `T²(L₁, L₂)`:**
for EVERY `L₁, L₂ > 0`, `e ≠ 0`, and `d ∉ L₁ ℤ × L₂ ℤ`,
`4 e² oscGreen L₁ L₂ e d = 4π G₀^{T²}(L₁, L₂; d) - 4π G_{m_γ}^{T²}(L₁, L₂; d) + 4π² / (e² L₁ L₂)`. -/
theorem four_mul_sq_mul_oscGreen_decomp {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {d : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ d) :
    4 * e ^ 2 * oscGreen L₁ L₂ e d =
      4 * Real.pi * torusMasslessGreen L₁ L₂ d -
        4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) d +
        4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) := by
  set m : ℝ := schwingerMass e
  have hm : 0 < m := schwingerMass_pos he
  have hmsq : m ^ 2 = e ^ 2 / Real.pi := by
    dsimp [m]; unfold schwingerMass; rw [div_pow, sq_abs, Real.sq_sqrt Real.pi_pos.le]
  let f : ℤ × ℤ → ℝ → ℝ := fun k t =>
    if k = (0, 0) then 0
    else (1 / (L₁ * L₂)) * ((1 - Real.exp (-(m ^ 2) * t)) * Real.exp (-lapEigRect L₁ L₂ k * t)) *
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))
  have hf_int : ∀ k : ℤ × ℤ, ∫ t in Set.Ioi (0 : ℝ), f k t =
      (m ^ 2 / (L₁ * L₂)) * ((schwingerHodgeVarRect L₁ L₂ e k : ℝ) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) := fun k => by
    by_cases hk : k = (0, 0)
    · subst hk; simp [f, schwingerHodgeVarRect_coe]
    · set lam : ℝ := lapEigRect L₁ L₂ k
      have hlam : 0 < lam := lapEigRect_pos hL₁ hL₂ hk
      have hlam_m : 0 < lam + m ^ 2 := by positivity
      have hrew : f k = fun t => ((1 / (L₁ * L₂)) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) *
          (Real.exp (-lam * t) - Real.exp (-(lam + m ^ 2) * t)) := funext fun t => by
        dsimp [f, lam]; rw [if_neg hk]
        have heq : Real.exp (-(m ^ 2) * t) * Real.exp (-lam * t) = Real.exp (-(lam + m ^ 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination -(1 / (L₁ * L₂)) * Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂)) * heq
      rw [hrew, integral_const_mul,
        integral_sub (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0)
          (integrableOn_exp_mul_Ioi (by linarith : -(lam + m ^ 2) < 0) 0),
        integral_exp_mul_Ioi (by linarith : -lam < 0) 0,
        integral_exp_mul_Ioi (by linarith : -(lam + m ^ 2) < 0) 0,
        schwingerHodgeVarRect_coe, if_neg hk]
      simp only [mul_zero, Real.exp_zero]
      have hpf : -1 / -lam - -1 / -(lam + m ^ 2) = m ^ 2 * (lam * (lam + m ^ 2))⁻¹ := by
        field_simp [hlam.ne', hlam_m.ne']; ring
      rw [hpf]; dsimp [lam, m]; ring
  have hf_ne_top : (∑' k : ℤ × ℤ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f k t‖ₑ) ≠ ⊤ := by
    have hle : ∀ k : ℤ × ℤ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f k t‖ₑ ≤
        ENNReal.ofReal ((m ^ 2 / (L₁ * L₂)) * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := fun k => by
      by_cases hk : k = (0, 0)
      · subst hk; simp [f, schwingerHodgeVarRect_coe]
      · set lam : ℝ := lapEigRect L₁ L₂ k
        have hlam : 0 < lam := lapEigRect_pos hL₁ hL₂ hk
        have hlam_m : 0 < lam + m ^ 2 := by positivity
        have hi : IntegrableOn (fun t : ℝ => (1 / (L₁ * L₂)) * (Real.exp (-lam * t) - Real.exp (-(lam + m ^ 2) * t)))
            (Set.Ioi 0) volume :=
          ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).sub
            (integrableOn_exp_mul_Ioi (by linarith : -(lam + m ^ 2) < 0) 0)).const_mul _
        have hpt_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-lam * t) - Real.exp (-(lam + m ^ 2) * t) := fun t ht => by
          have ht0 : 0 < t := ht
          linarith [Real.exp_le_exp.mpr (show -(lam + m ^ 2) * t ≤ -lam * t by nlinarith [sq_pos_of_pos hm])]
        calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖f k t‖ₑ
            ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ‖(1 / (L₁ * L₂)) * (Real.exp (-lam * t) - Real.exp (-(lam + m ^ 2) * t))‖ₑ := by
              refine setLIntegral_mono_ae (by fun_prop : Measurable _).aemeasurable (ae_of_all _ fun t ht => ?_)
              have hnn := hpt_nn t ht
              rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp [f, lam]; rw [if_neg hk]
              have heq : (1 - Real.exp (-(m ^ 2) * t)) * Real.exp (-lam * t) =
                  Real.exp (-lam * t) - Real.exp (-(lam + m ^ 2) * t) := by
                have := (Real.exp_add (-(m ^ 2) * t) (-lam * t)).symm
                have harg : -(m ^ 2) * t + -lam * t = -(lam + m ^ 2) * t := by ring
                rw [harg] at this; linarith
              rw [heq, abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
          _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), (1 / (L₁ * L₂)) *
                (Real.exp (-lam * t) - Real.exp (-(lam + m ^ 2) * t))) := by
              rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
              congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t ht =>
                Real.norm_of_nonneg (mul_nonneg (by positivity) (hpt_nn t ht))
          _ = ENNReal.ofReal ((m ^ 2 / (L₁ * L₂)) * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by
              congr 1
              rw [integral_const_mul,
                integral_sub (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0)
                  (integrableOn_exp_mul_Ioi (by linarith : -(lam + m ^ 2) < 0) 0),
                integral_exp_mul_Ioi (by linarith : -lam < 0) 0,
                integral_exp_mul_Ioi (by linarith : -(lam + m ^ 2) < 0) 0,
                schwingerHodgeVarRect_coe, if_neg hk]
              simp only [mul_zero, Real.exp_zero]
              have hpf : -1 / -lam - -1 / -(lam + m ^ 2) = m ^ 2 * (lam * (lam + m ^ 2))⁻¹ := by
                field_simp [hlam.ne', hlam_m.ne']; ring
              rw [hpf]; dsimp [lam, m]; ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (by positivity) (NNReal.coe_nonneg _))
      ((summable_schwingerHodgeVarRect hL₁ hL₂ e).mul_left (m ^ 2 / (L₁ * L₂)))]
    exact ENNReal.ofReal_ne_top
  have htsum_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' k : ℤ × ℤ, f k t) = (1 - Real.exp (-(m ^ 2) * t)) * (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) := fun t ht => by
    have ht_pos : 0 < t := ht
    have hsum_hk : Summable (fun k : ℤ × ℤ => Real.exp (-lapEigRect L₁ L₂ k * t) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) := by
      have ha : Summable (fun k₁ : ℤ => Real.exp (-(2 * Real.pi * (k₁ : ℝ) / L₁) ^ 2 * t)) :=
        (summable_exp_neg_quad_int (by positivity : 0 < (2 * Real.pi / L₁) ^ 2 * t)).congr fun k => by congr 1; ring
      have hb : Summable (fun k₂ : ℤ => Real.exp (-(2 * Real.pi * (k₂ : ℝ) / L₂) ^ 2 * t)) :=
        (summable_exp_neg_quad_int (by positivity : 0 < (2 * Real.pi / L₂) ^ 2 * t)).congr fun k => by congr 1; ring
      refine (ha.mul_of_nonneg hb (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).of_norm_bounded fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have heq : Real.exp (-lapEigRect L₁ L₂ k * t) =
          Real.exp (-(2 * Real.pi * (k.1 : ℝ) / L₁) ^ 2 * t) * Real.exp (-(2 * Real.pi * (k.2 : ℝ) / L₂) ^ 2 * t) := by
        unfold lapEigRect; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have h0_split : (∑' k : ℤ × ℤ, if k = (0, 0) then 0 else Real.exp (-lapEigRect L₁ L₂ k * t) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) =
        (∑' k : ℤ × ℤ, Real.exp (-lapEigRect L₁ L₂ k * t) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) - 1 := by
      have hsingle : Summable (fun k : ℤ × ℤ => if k = (0, 0) then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => if_neg (by simpa using hk)
      have hrest : Summable (fun k : ℤ × ℤ => if k = (0, 0) then 0 else Real.exp (-lapEigRect L₁ L₂ k * t) *
          Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) :=
        hsum_hk.norm.of_norm_bounded fun k => by
          by_cases hk : k = (0, 0)
          · simp [hk]; positivity
          · simp [hk]
      have hadd := hsingle.tsum_add hrest
      rw [tsum_eq_single (0, 0) (fun k hk => if_neg hk), if_pos rfl] at hadd
      have hfun : (fun k : ℤ × ℤ => (if k = (0, 0) then (1 : ℝ) else 0) +
          if k = (0, 0) then 0 else Real.exp (-lapEigRect L₁ L₂ k * t) *
            Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) =
          fun k => Real.exp (-lapEigRect L₁ L₂ k * t) *
            Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂)) :=
        funext fun k => by by_cases hk : k = (0, 0) <;> simp [hk, lapEigRect]
      rw [hfun] at hadd; linarith
    have hf_rew : (fun k : ℤ × ℤ => f k t) = fun k =>
        ((1 - Real.exp (-(m ^ 2) * t)) * (1 / (L₁ * L₂))) *
          (if k = (0, 0) then 0 else Real.exp (-lapEigRect L₁ L₂ k * t) *
            Real.cos (2 * Real.pi * ((k.1 : ℝ) * d.1 / L₁ + (k.2 : ℝ) * d.2 / L₂))) :=
      funext fun k => by dsimp [f]; split_ifs <;> ring
    rw [hf_rew, tsum_mul_left, h0_split]; unfold torusHeatKernel; ring
  have hint_main : ∫ t in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(m ^ 2) * t)) * (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) =
      m ^ 2 * oscGreen L₁ L₂ e d := by
    rw [← setIntegral_congr_fun measurableSet_Ioi htsum_pt,
      integral_tsum (fun k => (by dsimp [f]; split_ifs <;> fun_prop : Continuous _).aestronglyMeasurable) hf_ne_top]
    simp_rw [hf_int, tsum_mul_left]; unfold oscGreen; ring
  have hmassless := torusMasslessGreen_eq_heat_integral hL₁ hL₂ hd
  have hmassive_eq := torusMassiveGreen_eq_heat_integral hL₁ hL₂ hm hd
  have hmassive_int : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) * torusHeatKernel L₁ L₂ d t)
      (Set.Ioi (0 : ℝ)) volume := by
    by_contra hni; have h0 := integral_undef hni
    rw [← hmassive_eq] at h0
    have hpos : 0 < torusMassiveGreen L₁ L₂ m d :=
      lt_of_lt_of_le (yukawaGreen2D_pos hm (hd (0, 0)))
        ((summable_torusMassiveGreen_terms hL₁ hL₂ hm hd).le_tsum (0, 0) fun _ _ => yukawaGreen2D_nonneg _ _)
    exact hpos.ne' h0
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-(m ^ 2) * t) / (L₁ * L₂)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 0).div_const (L₁ * L₂)
  have hsplit_int : ∫ t in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(m ^ 2) * t)) * (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) =
      torusMasslessGreen L₁ L₂ d - torusMassiveGreen L₁ L₂ m d + 1 / (m ^ 2 * (L₁ * L₂)) := by
    have hpt : (fun t : ℝ => (1 - Real.exp (-(m ^ 2) * t)) * (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂))) =
        fun t => ((torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) - Real.exp (-(m ^ 2) * t) * torusHeatKernel L₁ L₂ d t) +
          Real.exp (-(m ^ 2) * t) / (L₁ * L₂) := funext fun t => by ring
    have hsub_int : IntegrableOn (fun t : ℝ => (torusHeatKernel L₁ L₂ d t - 1 / (L₁ * L₂)) -
        Real.exp (-(m ^ 2) * t) * torusHeatKernel L₁ L₂ d t) (Set.Ioi (0 : ℝ)) volume :=
      hmassless.1.sub hmassive_int
    rw [hpt, integral_add hsub_int hexp_int, integral_sub hmassless.1 hmassive_int,
      ← hmassless.2, ← hmassive_eq, integral_div, integral_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hm.ne', hL₁.ne', hL₂.ne']
  rw [hsplit_int] at hint_main
  have he2 : e ^ 2 = Real.pi * m ^ 2 := by rw [hmsq]; field_simp [Real.pi_ne_zero]
  calc 4 * e ^ 2 * oscGreen L₁ L₂ e d
      = 4 * Real.pi * (m ^ 2 * oscGreen L₁ L₂ e d) := by rw [he2]; ring
    _ = 4 * Real.pi * (torusMasslessGreen L₁ L₂ d - torusMassiveGreen L₁ L₂ m d + 1 / (m ^ 2 * (L₁ * L₂))) := by
        rw [← hint_main]
    _ = 4 * Real.pi * torusMasslessGreen L₁ L₂ d - 4 * Real.pi * torusMassiveGreen L₁ L₂ m d +
          4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) := by
        rw [he2]; field_simp [Real.pi_ne_zero, hm.ne', hL₁.ne', hL₂.ne']

/-- **Exact `Q = 0` Opposite-Chirality Oscillating-Field Expectation:**
`∫ exp(2 e (φ_N(x) - φ_N(y))) ∂schwingerMeasureRect = exp(4 e² (K_N - G_N(x - y)))`
and converges as `N → ∞` to `exp(4 e² (K(L₁, L₂, e) - G(L₁, L₂, e; x - y)))`. -/
theorem tendsto_integral_exp_oscFieldTrunc_twoPt_opp {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (x y : ℝ × ℝ) :
    (∀ N : ℕ, ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω - oscFieldTrunc L₁ L₂ N y ω))
        ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp (4 * e ^ 2 * (oscPointVarTrunc L₁ L₂ e N - oscGreenTrunc L₁ L₂ e N (x - y)))) ∧
    Tendsto (fun N : ℕ =>
      ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω - oscFieldTrunc L₁ L₂ N y ω))
        ∂(schwingerMeasureRect L₁ L₂ e))
      atTop (nhds (Real.exp (4 * e ^ 2 * (oscPointVar L₁ L₂ e - oscGreen L₁ L₂ e (x - y))))) := by
  have hfin : ∀ N : ℕ, ∫ ω, Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω - oscFieldTrunc L₁ L₂ N y ω))
      ∂(schwingerMeasureRect L₁ L₂ e) =
      Real.exp (4 * e ^ 2 * (oscPointVarTrunc L₁ L₂ e N - oscGreenTrunc L₁ L₂ e N (x - y))) := fun N => by
    let a : (ℤ × ℤ) → ℝ := fun k => 2 * e * (torusRealMode L₁ L₂ k x - torusRealMode L₁ L₂ k y)
    have hrew : (fun ω => Real.exp (2 * e * (oscFieldTrunc L₁ L₂ N x ω - oscFieldTrunc L₁ L₂ N y ω))) =
        fun ω => Real.exp (∑ k ∈ box2D N, a k * ω k) := funext fun ω => by
      unfold oscFieldTrunc
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by dsimp [a]; ring
    rw [hrew, integral_exp_linear_schwingerMeasureRect]
    congr 1
    have hpair_sum : ∀ u v : ℝ × ℝ,
        ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k u * torusRealMode L₁ L₂ k v) *
          (schwingerHodgeVarRect L₁ L₂ e k : ℝ) = oscGreenTrunc L₁ L₂ e N (u - v) := fun u v => by
      have hneg : ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k u * torusRealMode L₁ L₂ k v) *
          (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
          ∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) u * torusRealMode L₁ L₂ (-k) v) *
            (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
        refine Finset.sum_nbij' (fun k => -k) (fun k => -k) (fun _ hk => neg_mem_box2D hk)
          (fun _ hk => neg_mem_box2D hk) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun k _ => ?_)
        rw [neg_neg, schwingerHodgeVarRect_neg]
      have h2 : 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k u * torusRealMode L₁ L₂ k v) *
          (schwingerHodgeVarRect L₁ L₂ e k : ℝ) = 2 * oscGreenTrunc L₁ L₂ e N (u - v) := by
        calc 2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k u * torusRealMode L₁ L₂ k v) *
              (schwingerHodgeVarRect L₁ L₂ e k : ℝ)
            = (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k u * torusRealMode L₁ L₂ k v) *
                (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) +
              (∑ k ∈ box2D N, (torusRealMode L₁ L₂ (-k) u * torusRealMode L₁ L₂ (-k) v) *
                (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by rw [← hneg]; ring
          _ = ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k u * torusRealMode L₁ L₂ k v +
                torusRealMode L₁ L₂ (-k) u * torusRealMode L₁ L₂ (-k) v) *
                (schwingerHodgeVarRect L₁ L₂ e k : ℝ) := by
                rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ k ∈ box2D N, (2 / (L₁ * L₂)) * ((schwingerHodgeVarRect L₁ L₂ e k : ℝ) *
                Real.cos (2 * Real.pi * ((k.1 : ℝ) * (u - v).1 / L₁ + (k.2 : ℝ) * (u - v).2 / L₂))) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [torusRealMode_mul_pair hL₁ hL₂ k u v]
                by_cases hk : k = (0, 0)
                · subst hk; simp [schwingerHodgeVarRect_coe]
                · simp only [if_neg hk, Prod.fst_sub, Prod.snd_sub]; ring
          _ = 2 * oscGreenTrunc L₁ L₂ e N (u - v) := by
                rw [← Finset.mul_sum]; unfold oscGreenTrunc; ring
      linarith
    have hdiag : ∀ u : ℝ × ℝ,
        ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k u) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
          oscPointVarTrunc L₁ L₂ e N := fun u => by
      have h := hpair_sum u u
      simp_rw [← sq] at h
      rw [h, sub_self]; unfold oscGreenTrunc oscPointVarTrunc; simp
    have hexp_a : ∑ k ∈ box2D N, (a k) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
        4 * e ^ 2 * ((∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) +
          (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k y) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) -
          2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
            (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) := by
      have hinner :
          (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) +
            (∑ k ∈ box2D N, (torusRealMode L₁ L₂ k y) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ)) -
            2 * ∑ k ∈ box2D N, (torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
              (schwingerHodgeVarRect L₁ L₂ e k : ℝ) =
          ∑ k ∈ box2D N, ((torusRealMode L₁ L₂ k x) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) +
            (torusRealMode L₁ L₂ k y) ^ 2 * (schwingerHodgeVarRect L₁ L₂ e k : ℝ) -
            2 * ((torusRealMode L₁ L₂ k x * torusRealMode L₁ L₂ k y) *
              (schwingerHodgeVarRect L₁ L₂ e k : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      rw [hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [a]; ring
    rw [hexp_a, hdiag x, hdiag y, hpair_sum x y]
    ring
  refine ⟨hfin, ?_⟩
  simp_rw [hfin]
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_oscPointVarTrunc hL₁ hL₂ e).sub (tendsto_oscGreenTrunc hL₁ hL₂ e (x - y))).const_mul (4 * e ^ 2))

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
