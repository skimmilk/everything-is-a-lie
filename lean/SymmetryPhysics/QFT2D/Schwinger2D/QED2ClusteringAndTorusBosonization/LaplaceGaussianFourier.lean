/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.TorusMassiveGreen
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Massless Torus Green's Function `G₀^{T²}`, Cauchy–Schlömilch Integral & Theta-Log Product

Provides the analytic building blocks for the exact Kronecker formula of the 2D massless torus
Green's function on any rectangular torus `T²(L₁, L₂)`:

1. **Massless Torus Green's Function (`torusMasslessGreen`, `exp_neg_four_pi_torusMasslessGreen`,
   `torusMasslessGreen_eq_theta_eta`, `torusMasslessGreen_periodic`,
   `torusMasslessGreen_modular_S`):**
   defines `G₀^{T²}(L₁, L₂; d) = -(1/(4π)) log detFlat(L₁, L₂, (0, 0), (d₂/L₂, d₁/L₁))`,
   proving exact `(L₁, L₂)`-periodicity and `L₁ ↔ L₂` modular `S`-invariance.
2. **1D Proper-Time & Fourier Identities (`integral_inv_sqrt_exp_neg_quad`, `tsum_cos_div_sq`,
   `tsum_cos_exp_div_nat`):**
   proves the Cauchy–Schlömilch integral `∫₀^∞ (4π t)^{-1/2} e^{-a² t - b²/(4t)} dt = e^{-ab}/(2a)`,
   the Bernoulli-2 cosine series, and the complex log Fourier expansion.
3. **Exact Infinite-Product Log Expansion of `‖ϑ₁(x + iρ y | iρ) / η(iρ)‖`
   (`log_norm_jacobiTheta1Rect_div_eta`):**
   for every `ρ > 0`, `x ∈ ℝ`, and `y ∈ (0, 1)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Exact Massless Torus Green's Function `G₀^{T²}` via `detFlat` -/

/-- Exact 2D massless torus Green's function `G₀^{T²}(L₁, L₂; d)` on `T²(L₁, L₂)`:
`G₀^{T²}(d) = -(1 / (4π)) log(detFlat L₁ L₂ (0, 0) (d₂ / L₂, d₁ / L₁))`. -/
def torusMasslessGreen (L₁ L₂ : ℝ) (d : ℝ × ℝ) : ℝ :=
  -(1 / (4 * Real.pi)) * Real.log (detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁))

lemma detFlat_pos_of_notInTorusLattice {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {d : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ d) :
    0 < detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁) := by
  refine lt_of_le_of_ne (detFlat_nonneg _ _ _ _) (fun h0 => ?_)
  have hzero := (detFlat_eq_zero_iff hL₁ hL₂ (0, 0) (d.2 / L₂, d.1 / L₁)).mp h0.symm
  rcases hzero with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  simp only [zero_add] at hm hn
  refine hd (-n, -m) (Prod.ext ?_ ?_)
  · push_cast; have : d.1 = (n : ℝ) * L₁ := (div_eq_iff hL₁.ne').mp hn; linarith
  · push_cast; have : d.2 = (m : ℝ) * L₂ := (div_eq_iff hL₂.ne').mp hm; linarith

theorem exp_neg_four_pi_torusMasslessGreen {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {d : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ d) :
    Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ d) =
      detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁) := by
  unfold torusMasslessGreen
  have harg : -4 * Real.pi * (-(1 / (4 * Real.pi)) * Real.log (detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁))) =
      Real.log (detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁)) := by
    field_simp [Real.pi_ne_zero]
  rw [harg, Real.exp_log (detFlat_pos_of_notInTorusLattice hL₁ hL₂ hd)]

/-- **Exact Kronecker Formula for `4π G₀^{T²}(L₁, L₂; d)`:**
`4π G₀^{T²}(d) = 2π d₂² / (L₁ L₂) - 2 log |ϑ₁((d₁ + i d₂)/L₁ | i L₂/L₁) / η(i L₂/L₁)|`. -/
theorem torusMasslessGreen_eq_theta_eta {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {d : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ d) :
    4 * Real.pi * torusMasslessGreen L₁ L₂ d =
      2 * Real.pi * d.2 ^ 2 / (L₁ * L₂) -
        2 * Real.log ‖jacobiTheta1Rect (L₂ / L₁) (((d.1 : ℂ) + Complex.I * (d.2 : ℂ)) / (L₁ : ℂ)) /
          (dedekindEtaRect (L₂ / L₁) : ℂ)‖ := by
  have hpos := detFlat_pos_of_notInTorusLattice hL₁ hL₂ hd
  unfold torusMasslessGreen
  have h4 : 4 * Real.pi * (-(1 / (4 * Real.pi)) * Real.log (detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁))) =
      -Real.log (detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁)) := by
    field_simp [Real.pi_ne_zero]
  rw [h4]
  have harg : (((0 + d.1 / L₁ : ℝ) : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * ((0 + d.2 / L₂ : ℝ) : ℂ)) =
      ((d.1 : ℂ) + Complex.I * (d.2 : ℂ)) / (L₁ : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL₁.ne', Complex.ofReal_ne_zero.mpr hL₂.ne']; ring
  have hdet_eq : detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁) =
      Real.exp (-(2 * Real.pi * d.2 ^ 2 / (L₁ * L₂))) *
        ‖jacobiTheta1Rect (L₂ / L₁) (((d.1 : ℂ) + Complex.I * (d.2 : ℂ)) / (L₁ : ℂ)) /
          (dedekindEtaRect (L₂ / L₁) : ℂ)‖ ^ 2 := by
    dsimp only [detFlat]
    rw [harg]
    congr 2; field_simp [hL₁.ne', hL₂.ne']; ring
  have hnorm_pos : 0 < ‖jacobiTheta1Rect (L₂ / L₁) (((d.1 : ℂ) + Complex.I * (d.2 : ℂ)) / (L₁ : ℂ)) /
      (dedekindEtaRect (L₂ / L₁) : ℂ)‖ := by
    rw [hdet_eq] at hpos
    by_contra hle; push Not at hle
    have h0 : ‖jacobiTheta1Rect (L₂ / L₁) (((d.1 : ℂ) + Complex.I * (d.2 : ℂ)) / (L₁ : ℂ)) /
        (dedekindEtaRect (L₂ / L₁) : ℂ)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hpos; simp at hpos
  rw [hdet_eq, Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos hnorm_pos).ne',
    Real.log_exp, Real.log_pow]
  push_cast; ring

theorem torusMasslessGreen_periodic {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (d : ℝ × ℝ) :
    torusMasslessGreen L₁ L₂ (d.1 + L₁, d.2) = torusMasslessGreen L₁ L₂ d ∧
    torusMasslessGreen L₁ L₂ (d.1, d.2 + L₂) = torusMasslessGreen L₁ L₂ d := by
  unfold torusMasslessGreen
  constructor
  · have h1 : (d.1 + L₁) / L₁ = d.1 / L₁ + 1 := by field_simp [hL₁.ne']
    rw [h1, (detFlat_periodic hL₁ hL₂ (0, 0) (d.2 / L₂, d.1 / L₁)).2]
  · have h2 : (d.2 + L₂) / L₂ = d.2 / L₂ + 1 := by field_simp [hL₂.ne']
    rw [h2, (detFlat_periodic hL₁ hL₂ (0, 0) (d.2 / L₂, d.1 / L₁)).1]

theorem torusMasslessGreen_modular_S {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (d : ℝ × ℝ) :
    torusMasslessGreen L₁ L₂ (d.1, d.2) = torusMasslessGreen L₂ L₁ (d.2, d.1) := by
  unfold torusMasslessGreen
  rw [detFlat_modular_S_invariance hL₁ hL₂ (0, 0) (d.2 / L₂, d.1 / L₁)]

/-! ### 2. Cauchy–Schlömilch Integral, Bernoulli-2 Cosine Series & Complex Log Expansion -/

/-- **Cauchy–Schlömilch Proper-Time Integral:**
for every `a > 0` and `b > 0`,
`∫ t in Set.Ioi 0, (1 / √(4π t)) exp(-a² t - b² / (4 t)) = exp(-a b) / (2 a)`. -/
theorem integral_inv_sqrt_exp_neg_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ),
        (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(a ^ 2) * t - b ^ 2 / (4 * t)) =
      Real.exp (-(a * b)) / (2 * a) := by
  have hsq_img : (fun s : ℝ => s ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨s, hs, hst⟩ => by rw [← hst]; exact sq_pos_of_pos hs,
      fun ht => ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
  have hsq_inj : Set.InjOn (fun s : ℝ => s ^ 2) (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
    have := congrArg Real.sqrt hxy
    rwa [Real.sqrt_sq (Set.mem_Ioi.mp hx).le, Real.sqrt_sq (Set.mem_Ioi.mp hy).le] at this
  have hsq_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * s) (Set.Ioi 0) s :=
    fun s _ => by simpa [pow_one] using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have hstep1 : ∫ t in Set.Ioi (0 : ℝ),
        (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(a ^ 2) * t - b ^ 2 / (4 * t)) =
      (Real.exp (-(a * b)) / Real.sqrt Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((a * s - b / (2 * s)) ^ 2)) := by
    conv_lhs => rw [← hsq_img]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hsq_deriv hsq_inj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs_pos : 0 < s := hs
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * s)]
    have hsqrt : Real.sqrt (4 * Real.pi * s ^ 2) = 2 * s * Real.sqrt Real.pi := by
      rw [show 4 * Real.pi * s ^ 2 = (2 * s) ^ 2 * Real.pi by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hexp : -(a ^ 2) * s ^ 2 - b ^ 2 / (4 * s ^ 2) = -(a * b) + -((a * s - b / (2 * s)) ^ 2) := by
      field_simp [hs_pos.ne']; ring
    rw [hsqrt, hexp, Real.exp_add]
    field_simp [hs_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  set I : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((a * s - b / (2 * s)) ^ 2))
  let ψ : ℝ → ℝ := fun u => b / (2 * a * u)
  have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi, ψ]
    exact ⟨fun ⟨u, hu, hus⟩ => by rw [← hus]; positivity,
      fun hs => ⟨b / (2 * a * s), by positivity, by field_simp [ha.ne', hb.ne', hs.ne']⟩⟩
  have hψ_inj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := fun u hu v hv huv => by
    have hu_pos : 0 < u := hu; have hv_pos : 0 < v := hv
    dsimp [ψ] at huv
    have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp huv
    have h2 : (2 * a * b) * v = (2 * a * b) * u := by linarith
    exact (mul_left_cancel₀ (by positivity : 2 * a * b ≠ 0) h2).symm
  have hψ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (-(b / (2 * a * u ^ 2))) (Set.Ioi 0) u :=
    fun u hu => by
      have hu_pos : 0 < u := hu
      have h1 : HasDerivAt (fun x : ℝ => (b / (2 * a)) * x⁻¹) ((b / (2 * a)) * (-(u ^ 2)⁻¹)) u :=
        (hasDerivAt_inv hu_pos.ne').const_mul (b / (2 * a))
      have hfun : (fun x : ℝ => (b / (2 * a)) * x⁻¹) = ψ := funext fun x => by dsimp [ψ]; ring
      have hval : (b / (2 * a)) * (-(u ^ 2)⁻¹) = -(b / (2 * a * u ^ 2)) := by ring
      rw [hfun, hval] at h1
      exact h1.hasDerivWithinAt
  have hI_sym : I = ∫ u in Set.Ioi (0 : ℝ),
      (b / (2 * a * u ^ 2)) * Real.exp (-((a * u - b / (2 * u)) ^ 2)) := by
    dsimp only [I]
    conv_lhs => rw [← hψ_img]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ))) hψ_deriv hψ_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < b / (2 * a * u ^ 2))]
    congr 2; congr 1
    have harg : a * ψ u - b / (2 * ψ u) = -(a * u - b / (2 * u)) := by
      dsimp [ψ]; field_simp [ha.ne', hb.ne', hu_pos.ne']; ring
    rw [harg, neg_sq]
  let χ : ℝ → ℝ := fun s => a * s - b / (2 * s)
  have hχ_img : χ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext v; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true, χ]
    set s : ℝ := (v + Real.sqrt (v ^ 2 + 2 * a * b)) / (2 * a)
    have hrad : v ^ 2 < v ^ 2 + 2 * a * b := by linarith [mul_pos ha hb]
    have hlt : |v| < Real.sqrt (v ^ 2 + 2 * a * b) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad
    have hs_pos : 0 < s := by
      dsimp [s]; exact div_pos (by linarith [neg_abs_le v]) (by positivity)
    refine ⟨s, hs_pos, ?_⟩
    have hsq : Real.sqrt (v ^ 2 + 2 * a * b) ^ 2 = v ^ 2 + 2 * a * b := Real.sq_sqrt (by positivity)
    have hval : (a * s - b / (2 * s)) * (2 * s) = v * (2 * s) := by
      rw [sub_mul, div_mul_cancel₀ _ (by positivity : 2 * s ≠ 0)]
      dsimp [s]; field_simp [ha.ne']
      have hcomm : a * 2 * b = 2 * a * b := by ring
      rw [hcomm]; nlinarith [hsq]
    exact mul_right_cancel₀ (by positivity : 2 * s ≠ 0) hval
  have hχ_inj : Set.InjOn χ (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
    have hx_pos : 0 < x := hx; have hy_pos : 0 < y := hy
    dsimp [χ] at hxy
    have hdiff : (x - y) * (a + b / (2 * x * y)) = 0 := by
      have : a * x - b / (2 * x) - (a * y - b / (2 * y)) = 0 := by linarith
      field_simp [hx_pos.ne', hy_pos.ne'] at this ⊢; linarith
    have hpos : 0 < a + b / (2 * x * y) := by positivity
    linarith [(mul_eq_zero.mp hdiff).resolve_right hpos.ne']
  have hχ_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt χ (a + b / (2 * s ^ 2)) (Set.Ioi 0) s :=
    fun s hs => by
      have hs_pos : 0 < s := hs
      have h1 : HasDerivAt (fun x : ℝ => a * x) a s := by simpa using (hasDerivAt_id s).const_mul a
      have h2 : HasDerivAt (fun x : ℝ => (b / 2) * x⁻¹) ((b / 2) * (-(s ^ 2)⁻¹)) s :=
        (hasDerivAt_inv hs_pos.ne').const_mul (b / 2)
      have hfun : (fun x : ℝ => a * x - (b / 2) * x⁻¹) = χ := funext fun x => by dsimp [χ]; ring
      have hval : a - (b / 2) * (-(s ^ 2)⁻¹) = a + b / (2 * s ^ 2) := by ring
      have h3 : HasDerivAt (fun x : ℝ => a * x - (b / 2) * x⁻¹) (a - (b / 2) * (-(s ^ 2)⁻¹)) s := h1.sub h2
      rw [hfun, hval] at h3
      exact h3.hasDerivWithinAt
  have hgauss_pull : ∫ s in Set.Ioi (0 : ℝ), (a + b / (2 * s ^ 2)) * Real.exp (-((a * s - b / (2 * s)) ^ 2)) =
      Real.sqrt Real.pi := by
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := χ)
      (f' := fun s => a + b / (2 * s ^ 2)) (g := fun v : ℝ => Real.exp (-(v ^ 2)))
      (measurableSet_Ioi (a := (0 : ℝ))) hχ_deriv hχ_inj
    rw [hχ_img, setIntegral_univ] at h
    have hgauss : ∫ v : ℝ, Real.exp (-(v ^ 2)) = Real.sqrt Real.pi := by
      simpa [one_mul, div_one] using integral_gaussian (1 : ℝ)
    rw [hgauss] at h; rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs_pos : 0 < s := hs
    dsimp only [χ]; rw [smul_eq_mul, abs_of_pos (by positivity)]
  have hint_comb : IntegrableOn (fun s : ℝ => (a + b / (2 * s ^ 2)) * Real.exp (-((a * s - b / (2 * s)) ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hgauss_pull] at h0
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne' h0
  have hint1 : IntegrableOn (fun s : ℝ => Real.exp (-((a * s - b / (2 * s)) ^ 2))) (Set.Ioi (0 : ℝ)) volume := by
    refine (hint_comb.div_const a).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
      have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero (Set.mem_Ioi.mp hs).ne'
      exact (Real.continuous_exp.continuousAt.comp
        ((((continuousAt_const.mul continuousAt_id).sub
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h2s)).pow 2).neg)).continuousWithinAt
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s hs => ?_
      have hs_pos : 0 < s := hs
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀ ha]
      nlinarith [Real.exp_pos (-((a * s - b / (2 * s)) ^ 2)), show 0 < b / (2 * s ^ 2) by positivity]
  have hint2 : IntegrableOn (fun s : ℝ => (b / (2 * a * s ^ 2)) * Real.exp (-((a * s - b / (2 * s)) ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := by
    refine (hint_comb.div_const a).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
      have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs0
      have h2as2 : 2 * a * s ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') (pow_ne_zero 2 hs0)
      exact ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) h2as2).mul
        (Real.continuous_exp.continuousAt.comp
          ((((continuousAt_const.mul continuousAt_id).sub
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h2s)).pow 2).neg))).continuousWithinAt
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s hs => ?_
      have hs_pos : 0 < s := hs
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le), le_div_iff₀ ha]
      have heq : b / (2 * a * s ^ 2) * Real.exp (-((a * s - b / (2 * s)) ^ 2)) * a =
          (b / (2 * s ^ 2)) * Real.exp (-((a * s - b / (2 * s)) ^ 2)) := by field_simp [ha.ne']
      rw [heq]; nlinarith [Real.exp_pos (-((a * s - b / (2 * s)) ^ 2))]
  have h2I : 2 * I = Real.sqrt Real.pi / a := by
    have hadd : I + I = ∫ s in Set.Ioi (0 : ℝ),
        (1 + b / (2 * a * s ^ 2)) * Real.exp (-((a * s - b / (2 * s)) ^ 2)) := by
      conv_lhs => rhs; rw [hI_sym]
      rw [← integral_add hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
    have hscale : ∫ s in Set.Ioi (0 : ℝ), (1 + b / (2 * a * s ^ 2)) * Real.exp (-((a * s - b / (2 * s)) ^ 2)) =
        (1 / a) * ∫ s in Set.Ioi (0 : ℝ), (a + b / (2 * s ^ 2)) * Real.exp (-((a * s - b / (2 * s)) ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by field_simp [ha.ne']
    rw [two_mul, hadd, hscale, hgauss_pull]; ring
  rw [hstep1]
  have hI_val : I = Real.sqrt Real.pi / (2 * a) := by
    rw [show Real.sqrt Real.pi / (2 * a) = (Real.sqrt Real.pi / a) / 2 by ring, ← h2I]; ring
  change (Real.exp (-(a * b)) / Real.sqrt Real.pi) * I = Real.exp (-(a * b)) / (2 * a)
  rw [hI_val]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', ha.ne']

/-- Exact Bernoulli-2 cosine Fourier series:
`∑'_{n : ℕ} cos(2π n y) / n² = π² (y² - y + 1/6)` for all `y ∈ [0, 1]`. -/
theorem tsum_cos_div_sq {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∑' n : ℕ, Real.cos (2 * Real.pi * (n : ℝ) * y) / (n : ℝ) ^ 2) =
      Real.pi ^ 2 * (y ^ 2 - y + 1 / 6) := by
  have hs := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hy
  have hEq := hs.tsum_eq
  have hrew : (fun n : ℕ => 1 / (n : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * (n : ℝ) * y)) =
      fun n : ℕ => Real.cos (2 * Real.pi * (n : ℝ) * y) / (n : ℝ) ^ 2 := funext fun n => by ring
  rw [hrew] at hEq
  rw [hEq]
  have hb2 : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval y = y ^ 2 - y + 1 / 6 := by
    rw [Polynomial.eval_map, Polynomial.bernoulli_def]
    simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two, Nat.choose]
    ring
  rw [show (2 * 1 : ℕ) = 2 by rfl, hb2]
  have hcoef2 : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 2 / 2 / ((2 : ℕ).factorial : ℝ) = Real.pi ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hcoef2]

/-- Exact complex-log Fourier expansion: for every `x ∈ ℝ` and `c > 0`,
`∑'_{m : ℕ} (2 / (m + 1)) cos(2π (m + 1) x) exp(-c (m + 1)) = -2 log ‖1 - exp(2π i x - c)‖`. -/
theorem tsum_cos_exp_div_nat (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (∑' m : ℕ, (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        Real.exp (-c * ((m + 1 : ℕ) : ℝ))) =
      -2 * Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) - (c : ℂ))‖ := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) - (c : ℂ))
  have hw_norm : ‖w‖ < 1 := by
    dsimp [w]; rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (x : ℂ) - (c : ℂ)).re = -c := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hre]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs := Complex.hasSum_taylorSeries_neg_log' hw_norm
  have hre := (Complex.reCLM.hasSum hs).tsum_eq
  have hterm : ∀ m : ℕ, (w ^ (m + 1) / (((m : ℂ) + 1))).re =
      (1 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        Real.exp (-c * ((m + 1 : ℕ) : ℝ)) := fun m => by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have harg : ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (x : ℂ) - (c : ℂ)) =
        ((-c * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp,
      show ((m : ℂ) + 1) = (((m + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      div_eq_inv_mul, ← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  have hsum_eq : (∑' m : ℕ, (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
      Real.exp (-c * ((m + 1 : ℕ) : ℝ))) = 2 * (-Complex.log (1 - w)).re := by
    have hre' : (∑' m : ℕ, (w ^ (m + 1) / ((m : ℂ) + 1)).re) = (-Complex.log (1 - w)).re := hre
    rw [← hre', ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [hterm m]; ring
  rw [hsum_eq, Complex.neg_re, Complex.log_re]; ring

/-! ### 3. Exact Infinite-Product Log Expansion of `‖ϑ₁(x + iρ y | iρ) / η(iρ)‖` -/

/-- Exact log-product expansion of `‖ϑ₁(x + iρ y | iρ) / η(iρ)‖` for `ρ > 0`, `x ∈ ℝ`, `y ∈ (0, 1)`. -/
theorem log_norm_jacobiTheta1Rect_div_eta {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) :
    let z : ℂ := (x : ℂ) + Complex.I * (ρ : ℂ) * (y : ℂ)
    Real.log ‖jacobiTheta1Rect ρ z / (dedekindEtaRect ρ : ℂ)‖ =
      (-Real.pi * ρ / 6 + Real.pi * ρ * y) +
        (∑' n : ℕ, Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
            ((2 * Real.pi * ρ * ((n : ℝ) + y) : ℝ) : ℂ))‖) +
        (∑' n : ℕ, Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
            ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) : ℝ) : ℂ))‖) := by
  intro z
  set q : ℝ := Real.exp (-Real.pi * ρ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set g1 : ℕ → ℂ := fun n => 1 - Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((n + 1 : ℕ) : ℂ))
  set g2 : ℕ → ℂ := fun n => 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((n + 1 : ℕ) : ℂ))
  set g3 : ℕ → ℂ := fun n => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((n + 1 : ℕ) : ℂ))
  have hmp1 : Multipliable g1 := (multipliable_one_sub_qsq hq0 hq1).congr fun n => by
    dsimp [g1, q]; rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  have hmp2 : Multipliable g2 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)))).congr fun n => by
    dsimp [g2, q]; rw [neg_mul, mul_assoc (q : ℂ), mul_comm (Complex.exp _), ← mul_assoc, ← pow_succ',
      ← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp, ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmp3 : Multipliable g3 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * z))))).congr fun n => by
    dsimp [g3, q]; rw [neg_mul, mul_assoc (q : ℂ), mul_comm (Complex.exp _), ← mul_assoc, ← pow_succ',
      ← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp, ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmp1R : Multipliable (fun n : ℕ => 1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) :=
    multipliable_one_add_of_summable (f := fun n : ℕ => -Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) (by
      have hlt : Real.exp (-2 * Real.pi * ρ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
        (Real.exp (-2 * Real.pi * ρ))).congr fun n => ?_
      rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring)
  have hprod_cancel : (∏' n : ℕ, (g1 n * g2 n * g3 n)) /
      ((∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ) =
      ∏' n : ℕ, (g2 n * g3 n) := by
    have hcast : ((∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ) =
        ∏' n : ℕ, g1 n := by
      have ht := (hmp1R.hasProd.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal).tprod_eq.symm
      exact ht.trans (tprod_congr fun n => by
        change ((1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = g1 n
        dsimp [g1]; push_cast; rfl)
    have hne1 : (∏' n : ℕ, g1 n) ≠ 0 := by
      rw [← hcast]; exact Complex.ofReal_ne_zero.mpr (by
        have hpos := dedekindEtaRect_pos hρ; unfold dedekindEtaRect at hpos
        exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos |>.ne')
    rw [hcast, (hmp1.mul hmp2).tprod_mul hmp3, hmp1.tprod_mul hmp2, mul_assoc,
      mul_div_cancel_left₀ _ hne1, hmp2.tprod_mul hmp3]
  have hsin : ‖(2 : ℂ) * Complex.sin ((Real.pi : ℂ) * z)‖ =
      Real.exp (Real.pi * ρ * y) * ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * z)‖ := by
    have h2s : (2 : ℂ) * Complex.sin ((Real.pi : ℂ) * z) =
        Complex.I * Complex.exp (-((Real.pi : ℂ) * Complex.I * z)) *
          ((1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * z)) := by
      rw [Complex.sin, mul_sub, mul_one, mul_assoc Complex.I, ← Complex.exp_add]
      have h1 : -((Real.pi : ℂ) * Complex.I * z) + 2 * Real.pi * Complex.I * z = (Real.pi : ℂ) * z * Complex.I := by ring
      have h2 : -((Real.pi : ℂ) * Complex.I * z) = -((Real.pi : ℂ) * z) * Complex.I := by ring
      rw [h1, h2]; ring_nf
    rw [h2s, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    have hre : (-((Real.pi : ℂ) * Complex.I * z)).re = Real.pi * ρ * y := by
      dsimp [z]; simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre]
  have hratio_norm : ‖jacobiTheta1Rect ρ z / (dedekindEtaRect ρ : ℂ)‖ =
      Real.exp (-Real.pi * ρ / 6 + Real.pi * ρ * y) *
        ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * z)‖ *
        ∏' n : ℕ, (‖g2 n‖ * ‖g3 n‖) := by
    unfold jacobiTheta1Rect dedekindEtaRect
    have hrew_frac : (((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) *
          ∏' n : ℕ, (g1 n * g2 n * g3 n)) /
          (((Real.exp (-Real.pi * ρ / 12) *
            ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) =
        (((Real.exp (-Real.pi * ρ / 6) : ℝ) : ℂ)) * ((2 : ℂ) * Complex.sin ((Real.pi : ℂ) * z)) *
          ∏' n : ℕ, (g2 n * g3 n) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc (2 * ((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) *
              ∏' n : ℕ, (g1 n * g2 n * g3 n)) /
              (((Real.exp (-Real.pi * ρ / 12) : ℝ) : ℂ) *
                ((∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ))
          = (((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) / ((Real.exp (-Real.pi * ρ / 12) : ℝ) : ℂ)) *
              ((2 : ℂ) * Complex.sin ((Real.pi : ℂ) * z)) *
              ((∏' n : ℕ, (g1 n * g2 n * g3 n)) /
                ((∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) := by ring
        _ = (((Real.exp (-Real.pi * ρ / 6) : ℝ) : ℂ)) * ((2 : ℂ) * Complex.sin ((Real.pi : ℂ) * z)) *
              ∏' n : ℕ, (g2 n * g3 n) := by
            rw [hprod_cancel, ← Complex.ofReal_div, ← Real.exp_sub,
              show -Real.pi * ρ / 4 - -Real.pi * ρ / 12 = -Real.pi * ρ / 6 by ring]
    change ‖(((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) *
          ∏' n : ℕ, (g1 n * g2 n * g3 n)) /
          (((Real.exp (-Real.pi * ρ / 12) *
            ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ))‖ = _
    rw [hrew_frac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      hsin, ← mul_assoc, ← Real.exp_add]
    congr 1
    rw [← ((hmp2.mul hmp3).hasProd.norm).tprod_eq]
    exact tprod_congr fun n => norm_mul (g2 n) (g3 n)
  have h0_arg : 2 * Real.pi * Complex.I * z =
      2 * Real.pi * Complex.I * (x : ℂ) - ((2 * Real.pi * ρ * y : ℝ) : ℂ) := by
    dsimp [z]; push_cast
    linear_combination (2 * (Real.pi : ℂ) * (ρ : ℂ) * (y : ℂ)) * Complex.I_mul_I
  have hpos_arg : ∀ n : ℕ,
      2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((n + 1 : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * (x : ℂ) - ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) + y) : ℝ) : ℂ) := fun n => by
    dsimp [z]; push_cast
    linear_combination (2 * (Real.pi : ℂ) * (ρ : ℂ) * (y : ℂ)) * Complex.I_mul_I
  have hconj_norm : ∀ n : ℕ,
      ‖g3 n‖ = ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
        ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) : ℝ) : ℂ))‖ := fun n => by
    dsimp [g3]; rw [← Complex.norm_conj, map_sub, map_one, ← Complex.exp_conj]
    congr 3; dsimp [z]
    simp only [map_sub, map_neg, map_mul, map_add, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hlog_bd : ∀ {c : ℝ}, 0 < c →
      |Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) - (c : ℂ))‖| ≤
        Real.exp (-c) / (1 - Real.exp (-c)) := fun {c} hc => by
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) - (c : ℂ))
    have hwn : ‖w‖ = Real.exp (-c) := by
      dsimp [w]; rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (x : ℂ) - (c : ℂ)).re = -c := by
        simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hre]
    have hlt1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : 1 - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w; rwa [norm_one] at this
    have h2 : ‖(1 : ℂ) - w‖ ≤ 1 + ‖w‖ := by
      calc ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ := by rw [norm_one]
    have hup : Real.log ‖(1 : ℂ) - w‖ ≤ ‖w‖ / (1 - ‖w‖) := by
      have hlog1 : Real.log ‖(1 : ℂ) - w‖ ≤ Real.log (1 + ‖w‖) :=
        Real.log_le_log (by linarith) h2
      have hlog2 : Real.log (1 + ‖w‖) ≤ ‖w‖ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ‖w‖)]
      have hdiv : ‖w‖ ≤ ‖w‖ / (1 - ‖w‖) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [norm_nonneg w]
      linarith
    have hlo : -(‖w‖ / (1 - ‖w‖)) ≤ Real.log ‖(1 : ℂ) - w‖ := by
      have hlog1 : Real.log (1 - ‖w‖) ≤ Real.log ‖(1 : ℂ) - w‖ := Real.log_le_log (by linarith) h1
      have hlog2 : -(‖w‖ / (1 - ‖w‖)) ≤ Real.log (1 - ‖w‖) := by
        have hpos : 0 < 1 - ‖w‖ := by linarith
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at this
        have hsub : (1 - ‖w‖)⁻¹ - 1 = ‖w‖ / (1 - ‖w‖) := by field_simp [hpos.ne']; ring
        linarith
      linarith
    rw [abs_le, ← hwn]; exact ⟨hlo, hup⟩
  have hsum_log : ∀ {a : ℝ}, 0 < a → Summable (fun n : ℕ =>
      Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
        ((2 * Real.pi * ρ * ((n : ℝ) + a) : ℝ) : ℂ))‖) := fun {a} ha => by
    have hlt : Real.exp (-2 * Real.pi * ρ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hden0 : 0 < 1 - Real.exp (-2 * Real.pi * ρ * a) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi * ρ * a by positivity]))
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
      (Real.exp (-2 * Real.pi * ρ * a) / (1 - Real.exp (-2 * Real.pi * ρ * a)))).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs]
    have h1 := hlog_bd (show 0 < 2 * Real.pi * ρ * ((n : ℝ) + a) by positivity)
    have hden_le : 1 - Real.exp (-2 * Real.pi * ρ * a) ≤ 1 - Real.exp (-(2 * Real.pi * ρ * ((n : ℝ) + a))) := by
      have h2piρ : 0 < 2 * Real.pi * ρ := by positivity
      have := Real.exp_le_exp.mpr (show -(2 * Real.pi * ρ * ((n : ℝ) + a)) ≤ -2 * Real.pi * ρ * a by
        nlinarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hnum_eq : Real.exp (-(2 * Real.pi * ρ * ((n : ℝ) + a))) =
        Real.exp (-2 * Real.pi * ρ * a) * Real.exp (-2 * Real.pi * ρ) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    refine h1.trans ?_
    rw [hnum_eq, mul_div_right_comm]
    have hden_le' : 1 - Real.exp (-2 * Real.pi * ρ * a) ≤
        1 - Real.exp (-2 * Real.pi * ρ * a) * Real.exp (-2 * Real.pi * ρ) ^ n := by rwa [← hnum_eq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_pos _).le hden0 hden_le') (by positivity)
  have hs1 := hsum_log hy0
  have hs2 : Summable (fun n : ℕ => Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
      ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) : ℝ) : ℂ))‖) :=
    (hsum_log (by linarith : 0 < 1 - y)).congr fun n => by
      congr 4; congr 1; push_cast; ring
  have h1_pos : 0 < ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * z)‖ := by
    rw [h0_arg, norm_pos_iff, sub_ne_zero]
    intro h1; have := congrArg norm h1; rw [norm_one, Complex.norm_exp] at this
    have hre : (2 * Real.pi * Complex.I * (x : ℂ) - ((2 * Real.pi * ρ * y : ℝ) : ℂ)).re = -2 * Real.pi * ρ * y := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have hneg : -2 * Real.pi * ρ * y < 0 := by linarith [show 0 < 2 * Real.pi * ρ * y by positivity]
    rw [hre] at this; linarith [Real.exp_lt_one_iff.mpr hneg]
  have hg2_pos : ∀ n : ℕ, 0 < ‖g2 n‖ := fun n => by
    dsimp [g2]; rw [hpos_arg n, norm_pos_iff, sub_ne_zero]
    intro h1; have := congrArg norm h1; rw [norm_one, Complex.norm_exp] at this
    have hre : (2 * Real.pi * Complex.I * (x : ℂ) - ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) + y) : ℝ) : ℂ)).re =
        -2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) + y) := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have hneg : -2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) + y) < 0 := by
      linarith [show 0 < 2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) + y) by positivity]
    rw [hre] at this; linarith [Real.exp_lt_one_iff.mpr hneg]
  have hg3_pos : ∀ n : ℕ, 0 < ‖g3 n‖ := fun n => by
    rw [hconj_norm n, norm_pos_iff, sub_ne_zero]
    intro h1; have := congrArg norm h1; rw [norm_one, Complex.norm_exp] at this
    have hre : (2 * Real.pi * Complex.I * (x : ℂ) - ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) : ℝ) : ℂ)).re =
        -2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have hny : 0 < ((n + 1 : ℕ) : ℝ) - y := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hneg : -2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) < 0 := by
      linarith [show 0 < 2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) by positivity]
    rw [hre] at this; linarith [Real.exp_lt_one_iff.mpr hneg]
  have hsum_g2 : Summable (fun n : ℕ => Real.log ‖g2 n‖) :=
    ((summable_nat_add_iff 1).mpr hs1).congr fun n => by dsimp [g2]; rw [hpos_arg n]
  have hsum_g3 : Summable (fun n : ℕ => Real.log ‖g3 n‖) :=
    hs2.congr fun n => by rw [hconj_norm n]
  have hexp_tprod : Real.exp (∑' n : ℕ, (Real.log ‖g2 n‖ + Real.log ‖g3 n‖)) =
      ∏' n : ℕ, (‖g2 n‖ * ‖g3 n‖) := by
    have hlim1 : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (‖g2 n‖ * ‖g3 n‖)) atTop
        (nhds (Real.exp (∑' n : ℕ, (Real.log ‖g2 n‖ + Real.log ‖g3 n‖)))) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp (hsum_g2.add hsum_g3).hasSum.tendsto_sum_nat).congr fun N => ?_
      dsimp only [Function.comp_def]
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun n _ => by rw [Real.exp_add, Real.exp_log (hg2_pos n), Real.exp_log (hg3_pos n)]
    have hlim2 : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (‖g2 n‖ * ‖g3 n‖)) atTop
        (nhds (∏' n : ℕ, (‖g2 n‖ * ‖g3 n‖))) := by
      have hmpN : HasProd (fun n : ℕ => ‖g2 n‖ * ‖g3 n‖) (∏' n : ℕ, (‖g2 n‖ * ‖g3 n‖)) :=
        (((hmp2.mul hmp3).hasProd.norm).congr_fun fun n => (norm_mul (g2 n) (g3 n)).symm).multipliable.hasProd
      exact hmpN.tendsto_prod_nat
    exact tendsto_nhds_unique hlim1 hlim2
  rw [hratio_norm, ← hexp_tprod, Real.log_mul (mul_pos (Real.exp_pos _) h1_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' h1_pos.ne', Real.log_exp, Real.log_exp,
    hsum_g2.tsum_add hsum_g3, h0_arg, hs1.tsum_eq_zero_add]
  have heq2 : (∑' n : ℕ, Real.log ‖g2 n‖) =
      ∑' n : ℕ, Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
        ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) + y) : ℝ) : ℂ))‖ :=
    tsum_congr fun n => by dsimp [g2]; rw [hpos_arg n]
  have heq3 : (∑' n : ℕ, Real.log ‖g3 n‖) =
      ∑' n : ℕ, Real.log ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) -
        ((2 * Real.pi * ρ * (((n + 1 : ℕ) : ℝ) - y) : ℝ) : ℂ))‖ :=
    tsum_congr fun n => by rw [hconj_norm n]
  rw [heq2, heq3]; simp only [Nat.cast_zero, zero_add]; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
