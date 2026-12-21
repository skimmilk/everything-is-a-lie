/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.ContinuousSpinL2
import EverythingIsALie.Spacetime.Wigner.TachyonicAndZeroOrbits

/-!
# Complete 5-Family Wigner `L²` Pairwise Unitary Inequivalence

Establishes complete pairwise unitary inequivalence across all five constructed Wigner `L²`
unitary representation families of `PoincareCover`:

1. Massive spin-`n/2` (`wignerMassiveL2Rep hm n`, `m > 0`)
2. Massless finite-helicity `k/2` (`wignerMasslessL2Rep k`, `k : ℤ`)
3. Massless continuous-spin (`wignerContinuousSpinL2Rep ρ ε`, `ρ > 0`, `ε : Fin 2`)
4. Zero-momentum (`wignerZeroTrivialRep` and `wignerZeroPrincipalSeriesRep ν m₀`)
5. Tachyonic (`wignerTachyonicL2Rep μ`, `μ > 0`)

Main results:
- `not_continuousSpin_zeroTrivial_equiv` & `not_continuousSpin_zeroPrincipalSeries_equiv`:
  nontrivial vs. trivial spacetime translation action.
- `not_continuousSpin_tachyonic_equiv`: Gaussian time-translation spectral filter separating the
  negative-energy tachyonic branch from the forward light cone.
- `not_continuousSpin_massive_equiv`: Gaussian time-translation spectral filter separating a
  low-energy null-cone wavepacket (`0 < ‖q‖ ≤ m / 2`) from the massive energy gap (`E_m(q) ≥ m`).
- `not_continuousSpin_massless_poincareRepEquiv` & `not_continuousSpin_parity_equiv`:
  finite-helicity separation and bosonic (`ε = 0`) vs. fermionic (`ε = 1`) parity separation.
- `wigner_all_five_families_pairwise_inequivalent`: master theorem bundling all 10 unordered
  sector pairs (covering both zero-momentum subfamilies) and internal parity/zero separations.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Continuous-Spin Translations and Spectral-Gap Disjointness -/

private lemma wignerContinuousSpinL2Rep_timeTrans_coeFn (ρ : ℝ) (ε : Fin 2) (t : ℝ)
    (ψ : WignerContinuousSpinL2) :
    wignerContinuousSpinL2Rep ρ ε (poincareTrans ![t, 0, 0, 0]) ψ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * ((t * lightConeEnergy q : ℝ) : ℂ)) • ψ q := by
  filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (poincareTrans ![t, 0, 0, 0]) ψ,
    show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hq0
  change (wignerContinuousSpinL2Op ρ ε (poincareTrans ![t, 0, 0, 0]) ψ) q = _
  rw [hq]
  have hfib : wignerCSFiberOp ρ ε (poincareTrans ![t, 0, 0, 0]) q (ψ (boostSpatialNull (poincareTrans ![t, 0, 0, 0]).rot⁻¹ q)) =
      Complex.exp (I * (minkDot ![t, 0, 0, 0] (lightConeChart q hq0).1 : ℂ)) •
        iso2ContinuousSpinRep ρ ε (wignerISO2Spatial 1 (boostSpatialNull 1 q)) (ψ (boostSpatialNull 1 q)) := by
    dsimp only [wignerCSFiberOp, poincareTrans]
    rw [dif_neg hq0, inv_one]
    rfl
  rw [hfib]
  simp [wignerISO2Spatial, hq0, boostSpatialNull_one, masslessWignerISO2_one, minkDot, lightConeChart_zero]

private lemma wignerContinuousSpinL2Rep_trans_nontrivial (ρ : ℝ) (ε : Fin 2) :
    ∃ a : Momentum, wignerContinuousSpinL2Rep ρ ε (poincareTrans a) ≠ 1 := by
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  let B : Set (Fin 3 → ℝ) := Metric.ball ![1, 0, 0] (1 / 2)
  have hq0 (q : Fin 3 → ℝ) (hq : q ∈ B) : q ≠ 0 := fun h0 => by
    subst h0
    have := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (Metric.mem_ball.mp hq) 0
    simp [Real.dist_eq] at this; linarith
  let v : ContinuousSpinFiber := continuousSpinMode 0
  have hv : v ≠ 0 := fun h0 => by
    have := continuousSpinMode_orthonormal.1 0
    rw [show continuousSpinMode 0 = v from rfl, h0, norm_zero] at this
    exact zero_ne_one this
  have hmem : MemLp (B.indicator fun _ => v) 2 lorentzNullMeasure :=
    memLp_indicator_const 2 measurableSet_ball v
      (Or.inr ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne)
  have hB_pos : 0 < lorentzNullMeasure B := by
    rw [lorentzNullMeasure, withDensity_apply _ measurableSet_ball]
    exact (setLIntegral_pos_iff measurable_invNullEnergyDensity.ennreal_ofReal).mpr
      ((Metric.measure_ball_pos volume ![1, 0, 0] (by norm_num)).trans_le
        (measure_mono fun q hq => ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos (hq0 q hq))).ne', hq⟩))
  refine ⟨![1, 0, 0, 0], fun h1 => ?_⟩
  have heq : wignerContinuousSpinL2Rep ρ ε (poincareTrans ![1, 0, 0, 0]) (hmem.toLp _) = hmem.toLp _ := by
    rw [h1]; rfl
  have hae := (wignerContinuousSpinL2Rep_timeTrans_coeFn ρ ε 1 (hmem.toLp _)).and hmem.coeFn_toLp
  refine hB_pos.ne' (measure_mono_null (fun q hq => ?_) (ae_iff.mp hae))
  rintro ⟨hop, hψ⟩
  simp only [heq, hψ, Set.indicator_of_mem hq, one_mul] at hop
  have hexp : Complex.exp (I * (lightConeEnergy q : ℂ)) = 1 :=
    smul_left_injective ℂ hv (by simpa using hop.symm)
  have him := congr_arg Complex.im hexp
  rw [mul_comm, Complex.exp_ofReal_mul_I_im] at him
  have hd := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (Metric.mem_ball.mp hq)
  have h0 : |q 0 - 1| < 1 / 2 := by simpa [Real.dist_eq] using hd 0
  have h1' : |q 1| < 1 / 2 := by simpa [Real.dist_eq] using hd 1
  have h2' : |q 2| < 1 / 2 := by simpa [Real.dist_eq] using hd 2
  have hE_lt : lightConeEnergy q < 2 := by
    rw [lightConeEnergy, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by rw [Fin.sum_univ_three]; positivity)
      (by rw [Fin.sum_univ_three]; nlinarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2, (abs_lt.mp h1').1, (abs_lt.mp h1').2, (abs_lt.mp h2').1, (abs_lt.mp h2').2])
  exact (Real.sin_pos_of_pos_of_lt_pi (lightConeEnergy_pos (hq0 q hq)) (by linarith [Real.two_le_pi])).ne'
    (by simpa using him)

private lemma gaussFilter_bochner {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {μ : Measure X} [SFinite μ]
    (T : ℝ → (Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ)) (ω : X → ℝ) (hω : Measurable ω)
    (hT_cont : ∀ ψ, Continuous fun t => T t ψ)
    (hT_ae : ∀ t ψ, T t ψ =ᵐ[μ] fun x => Complex.exp (I * ((t * ω x : ℝ) : ℂ)) • ψ x) (ω₀ : ℝ) (ψ : Lp E 2 μ) :
    let gw : X → ℂ := fun x => ((Real.sqrt Real.pi * Real.exp (-((ω x - ω₀) ^ 2 / 4)) : ℝ) : ℂ)
    ∃ hmem : MemLp (fun x => gw x • ψ x) 2 μ,
      Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ) volume ∧
      (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ ∂volume) = hmem.toLp _ := by
  intro gw
  have hgw_meas : Measurable gw :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp ((((hω.sub measurable_const).pow_const 2).div_const 4).neg)))
  have hmem : MemLp (fun x => gw x • ψ x) 2 μ := by
    refine ((Lp.memLp ψ).norm.const_mul (Real.sqrt Real.pi)).mono'
      (hgw_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψ)) (ae_of_all _ fun x => ?_)
    rw [norm_smul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [gw, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hc_cont : Continuous fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) :=
    Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).neg).sub (continuous_const.mul Complex.continuous_ofReal))
  have hint_fn : Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • T t ψ) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_const ‖ψ‖).mono'
      (hc_cont.aestronglyMeasurable.smul (hT_cont ψ).aestronglyMeasurable)
      (ae_of_all _ fun t => by rw [norm_smul, (T t).norm_map, Complex.norm_exp]; simp [sq])
  refine ⟨hmem, hint_fn, ext_inner_left ℂ fun φ => ?_⟩
  rw [← innerSL_apply_apply (𝕜 := ℂ) φ, ← (innerSL ℂ φ).integral_comp_comm hint_fn]
  simp only [innerSL_apply_apply, inner_smul_right]
  have hinner_t (t : ℝ) : ⟪φ, T t ψ⟫_ℂ = ∫ x, Complex.exp (I * ((t * ω x : ℝ) : ℂ)) * ⟪φ x, ψ x⟫_ℂ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_; filter_upwards [hT_ae t ψ] with x hx; rw [hx, inner_smul_right]
  simp_rw [hinner_t, ← integral_const_mul]
  let G : ℝ → X → ℂ := fun t x => Complex.exp (I * (((ω x - ω₀ : ℝ) : ℂ)) * (t : ℂ)) * Complex.exp (-1 * (t : ℂ) ^ 2) * ⟪φ x, ψ x⟫_ℂ
  simp_rw [show ∀ (t : ℝ) x, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) *
      (Complex.exp (I * ((t * ω x : ℝ) : ℂ)) * ⟪φ x, ψ x⟫_ℂ) = G t x
    from fun t x => by dsimp only [G]; rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring]
  have hG_int : Integrable (Function.uncurry G) (volume.prod μ) := by
    have h1 : Measurable fun p : ℝ × X =>
        Complex.exp (I * (((ω p.2 - ω₀ : ℝ) : ℂ)) * (p.1 : ℂ)) * Complex.exp (-1 * (p.1 : ℂ) ^ 2) :=
      (Complex.continuous_exp.measurable.comp ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((hω.comp measurable_snd).sub measurable_const))).mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const 2)))
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).mul_prod (L2.integrable_inner (𝕜 := ℂ) φ ψ).norm).mono'
      (h1.aestronglyMeasurable.mul (L2.integrable_inner (𝕜 := ℂ) φ ψ).aestronglyMeasurable.comp_snd) (ae_of_all _ fun ⟨t, x⟩ => ?_)
    dsimp only [Function.uncurry, G]; rw [norm_mul, norm_mul,
      show ‖Complex.exp (I * (((ω x - ω₀ : ℝ) : ℂ)) * (t : ℂ))‖ = 1 by
        rw [show I * (((ω x - ω₀ : ℝ) : ℂ)) * (t : ℂ) = (((ω x - ω₀) * t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I],
      one_mul, show ‖Complex.exp (-1 * (t : ℂ) ^ 2)‖ = Real.exp (-1 * t ^ 2) by rw [Complex.norm_exp]; congr 1; simp [sq]]
  rw [integral_integral_swap hG_int]; dsimp only [G]; simp_rw [integral_mul_const]; rw [L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx, inner_smul_right]; congr 1; rw [fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (((ω x - ω₀ : ℝ) : ℂ))]
  simp only [gw, div_one, mul_one]
  rw [show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num,
    show Complex.exp (-(((ω x - ω₀ : ℝ) : ℂ) ^ 2) / 4) = (Real.exp (-((ω x - ω₀) ^ 2 / 4)) : ℂ) by rw [Complex.ofReal_exp]; congr 1; push_cast; ring]
  push_cast; rfl

/-- Any two `PoincareCover` representations whose time-translation energy spectra admit a
Gaussian-separable gap (`|ω₁ - ω₀| ≤ a` on a nonzero state of `ρ₁` vs. `b ≤ |ω₂ - ω₀|` everywhere
on `ρ₂`, with `0 ≤ a < b`) are unitarily inequivalent. -/
private lemma spectral_gap_disjoint {X₁ X₂ E₁ E₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} [SFinite μ₁] [SFinite μ₂]
    {ρ₁ : PoincareCover →* (Lp E₁ 2 μ₁ →ₗᵢ[ℂ] Lp E₁ 2 μ₁)}
    {ρ₂ : PoincareCover →* (Lp E₂ 2 μ₂ →ₗᵢ[ℂ] Lp E₂ 2 μ₂)}
    (ω₁ : X₁ → ℝ) (hω₁ : Measurable ω₁) (ω₂ : X₂ → ℝ) (hω₂ : Measurable ω₂)
    (hcont₁ : ∀ ψ, Continuous fun a : Momentum => ρ₁ (poincareTrans a) ψ)
    (hcont₂ : ∀ ψ, Continuous fun a : Momentum => ρ₂ (poincareTrans a) ψ)
    (hae₁ : ∀ (t : ℝ) ψ, ρ₁ (poincareTrans ![t, 0, 0, 0]) ψ =ᵐ[μ₁] fun x => Complex.exp (I * ((t * ω₁ x : ℝ) : ℂ)) • ψ x)
    (hae₂ : ∀ (t : ℝ) ψ, ρ₂ (poincareTrans ![t, 0, 0, 0]) ψ =ᵐ[μ₂] fun y => Complex.exp (I * ((t * ω₂ y : ℝ) : ℂ)) • ψ y)
    {ω₀ a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (ψ : Lp E₁ 2 μ₁) (hψ : ψ ≠ 0)
    (hsupp : ∀ᵐ x ∂μ₁, ψ x ≠ 0 → |ω₁ x - ω₀| ≤ a) (hgap : ∀ y, b ≤ |ω₂ y - ω₀|) :
    IsEmpty (PoincareRepEquiv ρ₁ ρ₂) := ⟨fun e => by
  have hcont_t : Continuous fun t : ℝ => (![t, 0, 0, 0] : Momentum) :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]
  obtain ⟨hm₁, hint₁, heq₁⟩ := gaussFilter_bochner (fun t => ρ₁ (poincareTrans ![t, 0, 0, 0])) ω₁ hω₁
    (fun φ => (hcont₁ φ).comp hcont_t) hae₁ ω₀ ψ
  obtain ⟨hm₂, _, heq₂⟩ := gaussFilter_bochner (fun t => ρ₂ (poincareTrans ![t, 0, 0, 0])) ω₂ hω₂
    (fun φ => (hcont₂ φ).comp hcont_t) hae₂ ω₀ (e.toEquiv ψ)
  have hnorm_sq {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : Measure X} (φ : Lp F 2 m) :
      ‖φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂m := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) φ φ)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) φ φ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
  have hint_sq {X F : Type} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℂ F] {m : Measure X} (φ : Lp F 2 m) :
      Integrable (fun x => ‖φ x‖ ^ 2) m := by
    simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) φ φ).re
  have hU_filt : e.toEquiv (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • ρ₁ (poincareTrans ![t, 0, 0, 0]) ψ ∂volume) =
      ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 - I * (ω₀ : ℂ) * (t : ℂ)) • ρ₂ (poincareTrans ![t, 0, 0, 0]) (e.toEquiv ψ) ∂volume := by
    have hcomm := e.toEquiv.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint₁
    change ∫ t : ℝ, e.toEquiv _ ∂volume = e.toEquiv (∫ t : ℝ, _ ∂volume) at hcomm
    rw [← hcomm]; exact integral_congr_ae (ae_of_all _ fun t => by simp [map_smul, e.intertwine])
  have hnorm_eq : ∫ x, ‖(hm₁.toLp _) x‖ ^ 2 ∂μ₁ = ∫ y, ‖(hm₂.toLp _) y‖ ^ 2 ∂μ₂ := by
    rw [← hnorm_sq, ← hnorm_sq, ← heq₁, ← heq₂, ← hU_filt, e.toEquiv.norm_map]
  have hlow : (Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 ≤ ∫ x, ‖(hm₁.toLp _) x‖ ^ 2 ∂μ₁ := by
    rw [hnorm_sq, ← integral_const_mul]; refine integral_mono_ae ((hint_sq ψ).const_mul _) (hint_sq _) ?_
    filter_upwards [hsupp, hm₁.coeFn_toLp] with x hx hto
    rw [hto, norm_smul, mul_pow (‖_‖)]; by_cases h0 : ψ x = 0
    · simp [h0]
    · have hle : (ω₁ x - ω₀) ^ 2 ≤ a ^ 2 := by rw [← sq_abs (ω₁ x - ω₀)]; exact pow_le_pow_left₀ (abs_nonneg _) (hx h0) 2
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)) 2) (sq_nonneg _)
  have hhigh : ∫ y, ‖(hm₂.toLp _) y‖ ^ 2 ∂μ₂ ≤ (Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4))) ^ 2 * ‖e.toEquiv ψ‖ ^ 2 := by
    rw [hnorm_sq, ← integral_const_mul]; refine integral_mono_ae (hint_sq _) ((hint_sq (e.toEquiv ψ)).const_mul _) ?_
    filter_upwards [hm₂.coeFn_toLp] with y hto
    rw [hto, norm_smul, mul_pow (‖_‖), Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    have hge : b ^ 2 ≤ (ω₂ y - ω₀) ^ 2 := by rw [← sq_abs (ω₂ y - ω₀)]; exact pow_le_pow_left₀ (by linarith) (hgap y) 2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)) 2) (sq_nonneg _)
  have hcmp : (Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 ≤
      (Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4))) ^ 2 * ‖ψ‖ ^ 2 := by
    have := hlow.trans (hnorm_eq.le.trans hhigh); rwa [e.toEquiv.norm_map] at this
  have hsq_le := le_of_mul_le_mul_right hcmp (sq_pos_of_pos (norm_pos_iff.mpr hψ))
  have hle1 : Real.sqrt Real.pi * Real.exp (-(a ^ 2 / 4)) ≤ Real.sqrt Real.pi * Real.exp (-(b ^ 2 / 4)) := by
    nlinarith [mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos (-(a ^ 2 / 4))),
      mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.exp_pos (-(b ^ 2 / 4)))]
  have hba : b ^ 2 ≤ a ^ 2 := by linarith [Real.exp_le_exp.mp (le_of_mul_le_mul_left hle1 (Real.sqrt_pos.mpr Real.pi_pos))]
  nlinarith⟩

/-! ### Section 2: Continuous-Spin Separation from Every Other Wigner Sector -/

/-- **Continuous-Spin vs. Zero-Momentum Vacuum:** No continuous-spin representation is unitarily
equivalent to `wignerZeroTrivialRep`. -/
theorem not_continuousSpin_zeroTrivial_equiv (ρ : ℝ) (ε : Fin 2) :
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) wignerZeroTrivialRep) := ⟨fun e => by
  obtain ⟨a, ha⟩ := wignerContinuousSpinL2Rep_trans_nontrivial ρ ε
  exact ha <| LinearIsometry.ext fun ψ => e.toEquiv.injective (e.intertwine (poincareTrans a) ψ)⟩

/-- **Continuous-Spin vs. Zero-Momentum Principal Series:** No continuous-spin representation is
unitarily equivalent to `wignerZeroPrincipalSeriesRep ν m₀`. -/
theorem not_continuousSpin_zeroPrincipalSeries_equiv (ρ : ℝ) (ε : Fin 2) (ν : ℝ) (m₀ : ℤ) :
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerZeroPrincipalSeriesRep ν m₀)) := ⟨fun e => by
  obtain ⟨a, ha⟩ := wignerContinuousSpinL2Rep_trans_nontrivial ρ ε
  exact ha <| LinearIsometry.ext fun ψ => by
    have h := e.intertwine (poincareTrans a) ψ
    rw [wignerZeroPrincipalSeriesRep_trans] at h
    exact e.toEquiv.injective (by simpa using h)⟩

/-- **Continuous-Spin vs. Tachyonic:** No continuous-spin representation is unitarily equivalent
to any tachyonic `L²` representation (`μ > 0`). -/
theorem not_continuousSpin_tachyonic_equiv (ρ : ℝ) (ε : Fin 2) {μ : ℝ} (hμ : 0 < μ) :
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerTachyonicL2Rep μ)) := by
  let ω₁ : TachyonChart → ℝ := fun x => tachyonSign x.1 * tachyonEnergy μ x.2
  have hω₁ : Measurable ω₁ :=
    (((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
      ((continuous_tachyonEnergy μ).comp continuous_snd)).measurable
  have hae₁ (t : ℝ) (ψ : WignerTachyonicL2 μ) :
      wignerTachyonicL2Rep μ (poincareTrans ![t, 0, 0, 0]) ψ =ᵐ[lorentzTachyonicMeasure μ]
        fun x => Complex.exp (I * ((t * ω₁ x : ℝ) : ℂ)) • ψ x := by
    filter_upwards [wignerTachyonicL2Rep_trans_coeFn μ ![t, 0, 0, 0] ψ] with x hx
    rw [hx]; simp [minkDot, tachyonVec, ω₁]
  set ω₀ : ℝ := -(μ + 2)
  set a : ℝ := (μ + 2) - Real.sqrt (μ + 1 / 4)
  have ha : 0 ≤ a := by
    have : Real.sqrt (μ + 1 / 4) ≤ μ + 2 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ μ + 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hab : a < μ + 2 := by linarith [Real.sqrt_pos.mpr (by linarith : 0 < μ + 1 / 4)]
  have hdisj : IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) (wignerContinuousSpinL2Rep ρ ε)) :=
    spectral_gap_disjoint ω₁ hω₁ lightConeEnergy continuous_lightConeEnergy.measurable
      (wignerTachyonicL2Rep_trans_continuous μ) (wignerContinuousSpinL2Rep_trans_continuous ρ ε)
      hae₁ (wignerContinuousSpinL2Rep_timeTrans_coeFn ρ ε)
      (ω₀ := ω₀) ha hab (tachyonWavepacket hμ false) (tachyonWavepacket_ne_zero hμ false)
      (by
        filter_upwards [(tachyonSheetPacket_memLp hμ false).coeFn_toLp] with x hx hne
        have hmem : x ∈ ({false} ×ˢ tachyonBall μ) := by
          by_contra hnot
          dsimp only [tachyonWavepacket] at hne
          rw [hx, Set.indicator_of_notMem hnot] at hne; exact hne rfl
        obtain ⟨hf, hq⟩ := hmem; obtain ⟨_, hlo, hhi⟩ := tachyonBall_bounds hμ hq
        simp only [ω₁, ω₀, Set.mem_singleton_iff.mp hf, tachyonSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, sub_neg_eq_add]
        rw [abs_of_nonneg (by linarith)]; linarith)
      (fun q => by
        simp only [ω₀, sub_neg_eq_add]
        rw [abs_of_nonneg (by linarith [lightConeEnergy_nonneg q])]; linarith [lightConeEnergy_nonneg q])
  exact ⟨fun e => hdisj.false e.symm⟩

/-- **Continuous-Spin vs. Massive:** No continuous-spin representation is unitarily equivalent
to any massive spin-`n/2` `L²` representation (`m > 0`). -/
theorem not_continuousSpin_massive_equiv (ρ : ℝ) (ε : Fin 2) {m : ℝ} (hm : 0 < m) (n : ℕ) :
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerMassiveL2Rep hm n)) := by
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  let B : Set (Fin 3 → ℝ) := Metric.ball (0 : Fin 3 → ℝ) (m / 4)
  let v : ContinuousSpinFiber := continuousSpinMode 0
  have hv : v ≠ 0 := fun h0 => by
    have := continuousSpinMode_orthonormal.1 0
    rw [show continuousSpinMode 0 = v from rfl, h0, norm_zero] at this
    exact zero_ne_one this
  have hmem : MemLp (B.indicator fun _ => v) 2 lorentzNullMeasure :=
    memLp_indicator_const 2 measurableSet_ball v
      (Or.inr ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne)
  let ψ : WignerContinuousSpinL2 := hmem.toLp _
  have hB_pos : 0 < lorentzNullMeasure B := by
    rw [lorentzNullMeasure, withDensity_apply _ measurableSet_ball]
    refine (setLIntegral_pos_iff measurable_invNullEnergyDensity.ennreal_ofReal).mpr ?_
    have hpos : (0 : ℝ≥0∞) < volume (B \ {0}) := by
      rw [measure_sdiff_null volume_singleton_zero]; exact Metric.measure_ball_pos volume 0 (by positivity)
    exact hpos.trans_le (measure_mono fun q hq => ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos hq.2)).ne', hq.1⟩)
  have hψ : ψ ≠ 0 := fun h0 => by
    have hae := hmem.coeFn_toLp.and (Lp.coeFn_zero ContinuousSpinFiber 2 lorentzNullMeasure)
    refine hB_pos.ne' (measure_mono_null (fun q hq => ?_) (ae_iff.mp hae))
    rintro ⟨h1, h2⟩
    have hψq : ψ q = 0 := by rw [h0]; exact h2
    rw [hψq, Set.indicator_of_mem hq] at h1
    exact hv h1.symm
  refine spectral_gap_disjoint lightConeEnergy continuous_lightConeEnergy.measurable
    (massShellEnergy m) (continuous_massShellEnergy m).measurable
    (wignerContinuousSpinL2Rep_trans_continuous ρ ε) (wignerMassiveL2Rep_trans_continuous hm n)
    (wignerContinuousSpinL2Rep_timeTrans_coeFn ρ ε)
    (fun t φ => by
      filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans ![t, 0, 0, 0]) φ] with q hq
      change (wignerMassiveL2Op hm n (poincareTrans ![t, 0, 0, 0]) φ) q = _
      rw [hq]; simp [wignerFiberUnitary, poincareTrans, wignerRotSU2_one, minkDot, massShellChart_zero])
    (ω₀ := 0) (a := m / 2) (b := m) (by positivity) (by linarith) ψ hψ ?_ ?_
  · filter_upwards [hmem.coeFn_toLp] with q hq hne
    have hqB : q ∈ B := by
      by_contra hnot; dsimp only [ψ] at hne; rw [hq, Set.indicator_of_notMem hnot] at hne; exact hne rfl
    have hc (i : Fin 3) : q i ^ 2 ≤ (m / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.dist_eq] using ((dist_pi_lt_iff (by positivity : 0 < m / 4)).mp (Metric.mem_ball.mp hqB) i).le) 2
    rw [sub_zero, abs_of_nonneg (lightConeEnergy_nonneg q), lightConeEnergy, ← Real.sqrt_sq (by positivity : 0 ≤ m / 2)]
    exact Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; nlinarith [hc 0, hc 1, hc 2])
  · intro q
    rw [sub_zero, abs_of_nonneg (massShellEnergy_pos hm q).le, massShellEnergy]
    exact (Real.sqrt_sq hm.le).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]))

/-- **Continuous-Spin vs. Massless Finite-Helicity** in terms of `PoincareRepEquiv`. -/
theorem not_continuousSpin_massless_poincareRepEquiv {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) (k : ℤ) :
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerMasslessL2Rep k)) :=
  ⟨fun e => (not_continuousSpin_massless_l2_equiv hρ ε k).false ⟨e.toEquiv, e.intertwine⟩⟩

/-- **Continuous-Spin Bosonic vs. Fermionic Parity Separation:** No bosonic (`ε = 0`)
continuous-spin representation is unitarily equivalent to any fermionic (`ε = 1`) one. -/
theorem not_continuousSpin_parity_equiv (ρ₁ ρ₂ : ℝ) :
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ₁ 0) (wignerContinuousSpinL2Rep ρ₂ 1)) := ⟨fun e => by
  have h := e.intertwine (poincareRot (-1)) continuousSpinWavepacket
  rw [wignerContinuousSpinL2Rep_neg_one, wignerContinuousSpinL2Rep_neg_one, map_smul] at h
  have hne : e.toEquiv continuousSpinWavepacket ≠ 0 := fun h0 =>
    continuousSpinWavepacket_ne_zero (e.toEquiv.injective (by simpa using h0))
  have hsc : ((-1 : ℂ) ^ (0 : Fin 2).1) = ((-1 : ℂ) ^ (1 : Fin 2).1) := smul_left_injective ℂ hne h
  norm_num at hsc⟩

/-! ### Section 3: Complete 5-Family Master Theorem & Concrete Sanity Check -/

/-- **Complete 5-Family Wigner `L²` Pairwise Unitary Inequivalence:**
Every pair among the five Wigner `PoincareCover` representation families — massive (`m > 0`, spin
`n/2`), massless finite-helicity (`k/2`), massless continuous-spin (`ρ > 0`, parity `ε`),
zero-momentum (both trivial vacuum and `SL(2, ℂ)` principal series `(ν, m₀)`), and tachyonic
(`μ > 0`) — is unitarily inequivalent, together with internal zero-momentum and continuous-spin
parity separations. -/
theorem wigner_all_five_families_pairwise_inequivalent {m μ ρ ν : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    (hρ : 0 < ρ) (n : ℕ) (k m₀ : ℤ) (ε : Fin 2) :
    -- 1. Massive vs. Massless finite-helicity
    IsEmpty (PoincareRepEquiv (wignerMassiveL2Rep hm n) (wignerMasslessL2Rep k)) ∧
    -- 2. Massive vs. Massless continuous-spin
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerMassiveL2Rep hm n)) ∧
    -- 3. Massive vs. Zero-momentum (trivial & principal series)
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMassiveL2Rep hm n)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerMassiveL2Rep hm n)) ∧
    -- 4. Massive vs. Tachyonic
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) (wignerMassiveL2Rep hm n)) ∧
    -- 5. Massless finite-helicity vs. Massless continuous-spin
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerMasslessL2Rep k)) ∧
    -- 6. Massless finite-helicity vs. Zero-momentum (trivial & principal series)
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMasslessL2Rep k)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerMasslessL2Rep k)) ∧
    -- 7. Massless finite-helicity vs. Tachyonic
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep μ) (wignerMasslessL2Rep k)) ∧
    -- 8. Massless continuous-spin vs. Zero-momentum (trivial & principal series)
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) wignerZeroTrivialRep) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerZeroPrincipalSeriesRep ν m₀)) ∧
    -- 9. Massless continuous-spin vs. Tachyonic
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ ε) (wignerTachyonicL2Rep μ)) ∧
    -- 10. Zero-momentum (trivial & principal series) vs. Tachyonic
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerTachyonicL2Rep μ)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep ν m₀) (wignerTachyonicL2Rep μ)) ∧
    -- Internal separations: zero-momentum trivial vs. principal series, and continuous-spin parity
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerZeroPrincipalSeriesRep ν m₀)) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep ρ 0) (wignerContinuousSpinL2Rep ρ 1)) :=
  let hz := zero_sector_disjoint (ν := ν) (m := m) (μ := μ) hm hμ n k m₀
  ⟨not_massive_massless_poincareRepEquiv hm n k,
   not_continuousSpin_massive_equiv ρ ε hm n,
   hz.1, hz.2.2.2.1,
   not_tachyonic_massive_l2_equiv hμ hm n,
   not_continuousSpin_massless_poincareRepEquiv hρ ε k,
   hz.2.1, hz.2.2.2.2.1,
   not_tachyonic_massless_l2_equiv hμ k,
   not_continuousSpin_zeroTrivial_equiv ρ ε,
   not_continuousSpin_zeroPrincipalSeries_equiv ρ ε ν m₀,
   not_continuousSpin_tachyonic_equiv ρ ε hμ,
   hz.2.2.1, hz.2.2.2.2.2.1,
   hz.2.2.2.2.2.2,
   not_continuousSpin_parity_equiv ρ ρ⟩

/-- Concrete sanity check at `m = 1, μ = 1, ρ = 1, n = 0, k = 0, ν = 1, m₀ = 0, ε = 0`. -/
example :
    IsEmpty (PoincareRepEquiv (wignerMassiveL2Rep zero_lt_one 0) (wignerMasslessL2Rep 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep 1 0) (wignerMassiveL2Rep zero_lt_one 0)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMassiveL2Rep zero_lt_one 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep 1 0) (wignerMassiveL2Rep zero_lt_one 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep 1) (wignerMassiveL2Rep zero_lt_one 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep 1 0) (wignerMasslessL2Rep 0)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerMasslessL2Rep 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep 1 0) (wignerMasslessL2Rep 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerTachyonicL2Rep 1) (wignerMasslessL2Rep 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep 1 0) wignerZeroTrivialRep) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep 1 0) (wignerZeroPrincipalSeriesRep 1 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep 1 0) (wignerTachyonicL2Rep 1)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerTachyonicL2Rep 1)) ∧
    IsEmpty (PoincareRepEquiv (wignerZeroPrincipalSeriesRep 1 0) (wignerTachyonicL2Rep 1)) ∧
    IsEmpty (PoincareRepEquiv wignerZeroTrivialRep (wignerZeroPrincipalSeriesRep 1 0)) ∧
    IsEmpty (PoincareRepEquiv (wignerContinuousSpinL2Rep 1 0) (wignerContinuousSpinL2Rep 1 1)) :=
  wigner_all_five_families_pairwise_inequivalent zero_lt_one zero_lt_one zero_lt_one 0 0 0 0

end
end EverythingIsALie.Spacetime.Wigner