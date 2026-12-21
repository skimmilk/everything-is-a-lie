/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Bridge.YangMills2DDouglasKazakovKernel

/-!
# Quantitative `H^{1/2}` Lower Bound for the Real-Line Logarithmic Energy

This module proves real-valued Parseval identities on `(-π, π]` and derives a
support-independent quantitative `H^{1/2}` lower bound on `-dkLogEnergy δ` for
any mean-zero compactly supported bounded function `δ` tested against a
compactly supported `C¹` function `g`:

`(2 * π * (∫ x, δ x * g x)^2) / (2 * (∫ x, g x^2) + ∫ x, g' x^2) ≤ -dkLogEnergy δ`.

Crucially, the right-hand denominator depends only on `g` and `g'` and is
completely independent of the support radius of `δ`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Bridge.GrossWittenWadia
open scoped Real

private lemma zero_mem_uIcc_neg_pi_pi' : (0 : ℝ) ∈ Set.uIcc (-Real.pi) Real.pi := by
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
  exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

private lemma abs_mul_le_weighted_sq {a b k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    |a * b| ≤ (t / 2) * (a ^ 2 / k) + (1 / (2 * t)) * (k * b ^ 2) := by
  have hsq : 0 ≤ (t * |a| / k - |b|) ^ 2 * (k / (2 * t)) := by positivity
  have h1 : (t * |a| / k - |b|) ^ 2 * (k / (2 * t)) =
      (t / 2) * (|a| ^ 2 / k) + (1 / (2 * t)) * (k * |b| ^ 2) - |a| * |b| := by
    field_simp [hk.ne', ht.ne']; ring
  rw [sq_abs, sq_abs] at h1
  rw [abs_mul]; linarith

private lemma fourierCoeffOn_real_eq' {f : ℝ → ℝ} (hf : BoundedOnCircle f) (k : ℤ) :
    fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < Real.pi) (fun θ => (f θ : ℂ)) k =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ θ in -Real.pi..Real.pi, Real.cos ((k : ℝ) * θ) * f θ : ℝ) -
          Complex.I * (∫ θ in -Real.pi..Real.pi, Real.sin ((k : ℝ) * θ) * f θ : ℝ)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hab : -Real.pi < Real.pi := by linarith
  have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  rw [fourierCoeffOn_eq_integral _ _ hab, hlen]
  have : Fact (0 < 2 * Real.pi) := ⟨by linarith⟩
  have hintegrand : ∀ θ : ℝ,
      fourier (-k) (θ : AddCircle (2 * Real.pi)) • (f θ : ℂ) =
        (((Real.cos ((k : ℝ) * θ) * f θ : ℝ) : ℂ) -
          Complex.I * ((Real.sin ((k : ℝ) * θ) * f θ : ℝ) : ℂ)) := by
    intro θ
    rw [smul_eq_mul, fourier_coe_apply]
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-k) * ↑θ / ↑(2 * Real.pi) =
        -((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (2 * Real.pi : ℝ) ≠ 0)
      push_cast; field_simp [h2pi]
    rw [hexp, Complex.exp_neg, Complex.exp_ofReal_mul_I]
    have hinv : (↑(Real.cos ((k : ℝ) * θ)) + ↑(Real.sin ((k : ℝ) * θ)) * Complex.I)⁻¹ =
        ↑(Real.cos ((k : ℝ) * θ)) - ↑(Real.sin ((k : ℝ) * θ)) * Complex.I := by
      refine inv_eq_of_mul_eq_one_right ?_
      have hscC : ((Real.cos ((k : ℝ) * θ) : ℂ) ^ 2 + (Real.sin ((k : ℝ) * θ) : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq ((k : ℝ) * θ)
      linear_combination hscC - (Real.sin ((k : ℝ) * θ) : ℂ) ^ 2 * Complex.I_sq
    rw [hinv]; push_cast; ring
  have hcos_int : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ) * f θ) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hf.cos_mul_integrableOn (k : ℝ))
  have hsin_int : IntervalIntegrable (fun θ => Real.sin ((k : ℝ) * θ) * f θ) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hf.sin_mul_integrableOn (k : ℝ))
  have hcosC : IntervalIntegrable (fun θ => ((Real.cos ((k : ℝ) * θ) * f θ : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (Complex.ofRealCLM.integrable_comp (hf.cos_mul_integrableOn (k : ℝ)))
  have hsinC : IntervalIntegrable (fun θ => ((Real.sin ((k : ℝ) * θ) * f θ : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (Complex.ofRealCLM.integrable_comp (hf.sin_mul_integrableOn (k : ℝ)))
  have hcomm_cos : (∫ θ in -Real.pi..Real.pi, ((Real.cos ((k : ℝ) * θ) * f θ : ℝ) : ℂ)) =
      ((∫ θ in -Real.pi..Real.pi, Real.cos ((k : ℝ) * θ) * f θ : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm hcos_int
  have hcomm_sin : (∫ θ in -Real.pi..Real.pi, ((Real.sin ((k : ℝ) * θ) * f θ : ℝ) : ℂ)) =
      ((∫ θ in -Real.pi..Real.pi, Real.sin ((k : ℝ) * θ) * f θ : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm hsin_int
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_sub hcosC (hsinC.const_mul Complex.I),
    intervalIntegral.integral_const_mul, hcomm_cos, hcomm_sin]
  simp [Complex.real_smul]

private lemma parseval_sq_real {f : ℝ → ℝ} (hf : BoundedOnCircle f) :
    (∫ θ in -Real.pi..Real.pi, f θ ^ 2) =
      (1 / (2 * Real.pi)) * (∫ θ in -Real.pi..Real.pi, f θ) ^ 2 +
        (1 / Real.pi) * ∑' k : ℕ, (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hp := hasSum_sq_fourierCoeffOn hab hf.memLp_two
  let c : ℤ → ℝ := fun n => ‖fourierCoeffOn hab (fun θ => (f θ : ℂ)) n‖ ^ 2
  have hc0 : c 0 = (1 / (2 * Real.pi) ^ 2) * (∫ θ in -Real.pi..Real.pi, f θ) ^ 2 := by
    dsimp only [c]
    rw [fourierCoeffOn_real_eq' hf 0, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, inv_pow, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hc_pos : ∀ k : ℕ, c ((k + 1 : ℕ) : ℤ) =
      (1 / (2 * Real.pi) ^ 2) * (fourierCosMode f (k + 1) ^ 2 + fourierSinMode f (k + 1) ^ 2) := fun k => by
    dsimp only [c]
    rw [fourierCoeffOn_real_eq' hf ((k + 1 : ℕ) : ℤ), norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, inv_pow, Complex.sq_norm, Complex.normSq_apply]
    simp [fourierCosMode, fourierSinMode]; ring
  have hc_neg : ∀ k : ℕ, c (Int.negSucc k) = c ((k + 1 : ℕ) : ℤ) := fun k => by
    dsimp only [c]
    rw [fourierCoeffOn_real_eq' hf (Int.negSucc k), fourierCoeffOn_real_eq' hf ((k + 1 : ℕ) : ℤ)]
    have hcos : (∫ θ in -Real.pi..Real.pi, Real.cos ((Int.negSucc k : ℝ) * θ) * f θ) =
        ∫ θ in -Real.pi..Real.pi, Real.cos (((k + 1 : ℕ) : ℝ) * θ) * f θ := by
      congr 1; funext θ
      rw [Int.cast_negSucc, neg_mul, Real.cos_neg]
    have hsin : (∫ θ in -Real.pi..Real.pi, Real.sin ((Int.negSucc k : ℝ) * θ) * f θ) =
        -(∫ θ in -Real.pi..Real.pi, Real.sin (((k + 1 : ℕ) : ℝ) * θ) * f θ) := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext θ
      rw [Int.cast_negSucc, neg_mul, Real.sin_neg, neg_mul]
    rw [hcos, hsin]
    simp only [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp
  have hsum_int : ∑' n : ℤ, c n = c 0 + 2 * ∑' k : ℕ, c ((k + 1 : ℕ) : ℤ) := by
    have hnat : Summable (fun k : ℕ => c (k : ℤ)) := hp.summable.comp_injective Int.ofNat_injective
    have hneg : Summable (fun k : ℕ => c (-(k + 1 : ℤ))) :=
      hp.summable.comp_injective fun a b h => by omega
    rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add]
    have hneg_eq : (∑' k : ℕ, c (-(k + 1 : ℤ))) = ∑' k : ℕ, c ((k + 1 : ℕ) : ℤ) := by
      congr 1; funext k
      simpa [Int.negSucc_eq] using hc_neg k
    have hpos_eq : (∑' k : ℕ, c ((k + 1 : ℕ) : ℤ)) = ∑' k : ℕ, c (((k + 1 : ℕ) : ℤ)) := rfl
    rw [hneg_eq]
    have h0eq : c ((0 : ℕ) : ℤ) = c 0 := rfl
    rw [h0eq]
    ring
  have htotal : (Real.pi - -Real.pi)⁻¹ * (∫ θ in -Real.pi..Real.pi, f θ ^ 2) =
      c 0 + 2 * ∑' k : ℕ, c ((k + 1 : ℕ) : ℤ) := by
    rw [← hsum_int, hp.tsum_eq, smul_eq_mul]
    congr 1; congr 1; funext θ
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hc_pos] at htotal
  rw [hc0, tsum_mul_left] at htotal
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [h2pi] at htotal
  field_simp [hpi] at htotal ⊢
  linarith

private lemma parseval_inner_real {f g : ℝ → ℝ} (hf : BoundedOnCircle f) (hg : BoundedOnCircle g)
    (hf0 : ∫ θ in -Real.pi..Real.pi, f θ = 0) :
    (∫ θ in -Real.pi..Real.pi, f θ * g θ) =
      (1 / Real.pi) * ∑' k : ℕ,
        (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
         fourierSinMode f (k + 1) * fourierSinMode g (k + 1)) := by
  have hadd : BoundedOnCircle (fun θ => f θ + g θ) := by
    obtain ⟨Mf, _, hMf⟩ := hf.bounded
    obtain ⟨Mg, _, hMg⟩ := hg.bounded
    exact ⟨hf.aestronglyMeasurable.add hg.aestronglyMeasurable,
      ⟨Mf + Mg, by linarith [abs_nonneg (f 0), abs_nonneg (g 0)],
        fun θ hθ => (abs_add_le _ _).trans (add_le_add (hMf θ hθ) (hMg θ hθ))⟩⟩
  have hsub : BoundedOnCircle (fun θ => f θ - g θ) := hf.sub hg
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmode_add : ∀ k : ℕ,
      fourierCosMode (fun θ => f θ + g θ) k = fourierCosMode f k + fourierCosMode g k ∧
      fourierSinMode (fun θ => f θ + g θ) k = fourierSinMode f k + fourierSinMode g k := fun k => by
    constructor
    · simp only [fourierCosMode, mul_add]
      exact intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hf.cos_mul_integrableOn (k : ℝ)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hg.cos_mul_integrableOn (k : ℝ)))
    · simp only [fourierSinMode, mul_add]
      exact intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hf.sin_mul_integrableOn (k : ℝ)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hg.sin_mul_integrableOn (k : ℝ)))
  have hmode_sub : ∀ k : ℕ,
      fourierCosMode (fun θ => f θ - g θ) k = fourierCosMode f k - fourierCosMode g k ∧
      fourierSinMode (fun θ => f θ - g θ) k = fourierSinMode f k - fourierSinMode g k := fun k => by
    constructor
    · simp only [fourierCosMode, mul_sub]
      exact intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hf.cos_mul_integrableOn (k : ℝ)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hg.cos_mul_integrableOn (k : ℝ)))
    · simp only [fourierSinMode, mul_sub]
      exact intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hf.sin_mul_integrableOn (k : ℝ)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr (hg.sin_mul_integrableOn (k : ℝ)))
  have hint_sq : ∀ {u : ℝ → ℝ}, BoundedOnCircle u →
      IntervalIntegrable (fun θ => u θ ^ 2) volume (-Real.pi) Real.pi := fun hu => by
    obtain ⟨M, _, hM⟩ := hu.bounded
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M ^ 2)).mono'
      (hu.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM θ hθ) 2
  have hlhs : (∫ θ in -Real.pi..Real.pi, (f θ + g θ) ^ 2) -
      (∫ θ in -Real.pi..Real.pi, (f θ - g θ) ^ 2) =
      4 * ∫ θ in -Real.pi..Real.pi, f θ * g θ := by
    rw [← intervalIntegral.integral_sub (hint_sq hadd) (hint_sq hsub),
      ← intervalIntegral.integral_const_mul]
    congr 1; funext θ; ring
  have hmean_add : ∫ θ in -Real.pi..Real.pi, (f θ + g θ) = ∫ θ in -Real.pi..Real.pi, g θ := by
    rw [intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable, hf0, zero_add]
  have hmean_sub : ∫ θ in -Real.pi..Real.pi, (f θ - g θ) = -(∫ θ in -Real.pi..Real.pi, g θ) := by
    rw [intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable, hf0, zero_sub]
  have hs1 : Summable (fun k : ℕ =>
      fourierCosMode (fun θ => f θ + g θ) (k + 1) ^ 2 +
        fourierSinMode (fun θ => f θ + g θ) (k + 1) ^ 2) :=
    (summable_fourierMode_sq hadd).comp_injective Nat.succ_injective
  have hs2 : Summable (fun k : ℕ =>
      fourierCosMode (fun θ => f θ - g θ) (k + 1) ^ 2 +
        fourierSinMode (fun θ => f θ - g θ) (k + 1) ^ 2) :=
    (summable_fourierMode_sq hsub).comp_injective Nat.succ_injective
  have hp1 := parseval_sq_real hadd
  have hp2 := parseval_sq_real hsub
  rw [hmean_add] at hp1
  rw [hmean_sub, neg_sq] at hp2
  have hdiff : 4 * ∫ θ in -Real.pi..Real.pi, f θ * g θ =
      (1 / Real.pi) * (∑' k : ℕ, ((fourierCosMode (fun θ => f θ + g θ) (k + 1) ^ 2 +
        fourierSinMode (fun θ => f θ + g θ) (k + 1) ^ 2) -
        (fourierCosMode (fun θ => f θ - g θ) (k + 1) ^ 2 +
        fourierSinMode (fun θ => f θ - g θ) (k + 1) ^ 2))) := by
    rw [← hlhs, hp1, hp2, hs1.tsum_sub hs2]; ring
  have hterm : (fun k : ℕ =>
      (fourierCosMode (fun θ => f θ + g θ) (k + 1) ^ 2 +
        fourierSinMode (fun θ => f θ + g θ) (k + 1) ^ 2) -
      (fourierCosMode (fun θ => f θ - g θ) (k + 1) ^ 2 +
        fourierSinMode (fun θ => f θ - g θ) (k + 1) ^ 2)) =
      fun k => 4 * (fourierCosMode f (k + 1) * fourierCosMode g (k + 1) +
        fourierSinMode f (k + 1) * fourierSinMode g (k + 1)) := by
    funext k; rw [(hmode_add (k + 1)).1, (hmode_add (k + 1)).2,
      (hmode_sub (k + 1)).1, (hmode_sub (k + 1)).2]; ring
  rw [hterm, tsum_mul_left] at hdiff
  linarith

/-- Support-independent quantitative `H^{1/2}` lower bound on `-dkLogEnergy δ`
    tested against any compactly supported `C¹` function `g`. -/
theorem dkLogEnergy_le_neg_sq_div {g g' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x) (hg'_cont : Continuous g')
    (hg_supp : ∀ x : ℝ, r ≤ |x| → g x = 0 ∧ g' x = 0)
    {δ : ℝ → ℝ} (hδ : CompactlySupportedBounded δ) (hδ0 : ∫ x : ℝ, δ x = 0) :
    (2 * Real.pi * (∫ x : ℝ, δ x * g x) ^ 2) /
      (2 * (∫ x : ℝ, g x ^ 2) + ∫ x : ℝ, g' x ^ 2) ≤ -dkLogEnergy δ := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt
  by_cases hI : ∫ x : ℝ, δ x * g x = 0
  · rw [hI, zero_pow two_ne_zero, mul_zero, zero_div]
    linarith [dkLogEnergy_nonpos hδ hδ0]
  obtain ⟨R₀, hR₀, hsupp₀⟩ := hδ.support_bound
  let R : ℝ := max R₀ (2 * r)
  have hR : 0 < R := lt_max_of_lt_left hR₀
  have hR_ge : 2 * r ≤ R := le_max_right _ _
  have hsupp_δ : ∀ x, R < |x| → δ x = 0 := fun x hx =>
    hsupp₀ x (lt_of_le_of_lt (le_max_left _ _) hx)
  let Δ : ℝ → ℝ := dkCosLift R δ
  let h : ℝ → ℝ := fun θ => g (R * Real.cos θ)
  let h' : ℝ → ℝ := fun θ => -(R * Real.sin θ) * g' (R * Real.cos θ)
  have hΔ : BoundedOnCircle Δ := dkCosLift_boundedOnCircle hR hδ
  have hh_cont : Continuous h := hg_cont.comp (continuous_const.mul Real.continuous_cos)
  have hh'_cont : Continuous h' :=
    (continuous_const.mul Real.continuous_sin).neg.mul
      (hg'_cont.comp (continuous_const.mul Real.continuous_cos))
  have hh : BoundedOnCircle h := BoundedOnCircle.of_continuousOn hh_cont.continuousOn
  have hh' : BoundedOnCircle h' := BoundedOnCircle.of_continuousOn hh'_cont.continuousOn
  have hΔ0 : ∫ θ in -Real.pi..Real.pi, Δ θ = 0 := by
    rw [integral_dkCosLift_circle hR hδ hsupp_δ, hδ0, mul_zero]
  have hlog_eq : -logEnergy Δ = -2 * dkLogEnergy δ := by
    have hE := dkCrossLogEnergy_eq_circle hR hδ hδ hsupp_δ hsupp_δ
    rw [hδ0, mul_zero, zero_add] at hE
    change -crossLogEnergy (dkCosLift R δ) (dkCosLift R δ) = -2 * dkCrossLogEnergy δ δ
    rw [hE]; ring
  have hsin_h : ∀ k : ℕ, fourierSinMode h (k + 1) = 0 := fun k => by
    have heq := intervalIntegral.integral_comp_neg
      (fun θ => Real.sin (((k + 1 : ℕ) : ℝ) * θ) * h θ) (a := -Real.pi) (b := Real.pi)
    have hodd : (fun θ => Real.sin (((k + 1 : ℕ) : ℝ) * -θ) * h (-θ)) =
        fun θ => -(Real.sin (((k + 1 : ℕ) : ℝ) * θ) * h θ) := by
      funext θ; dsimp only [h]; rw [mul_neg, Real.sin_neg, Real.cos_neg]; ring
    rw [hodd, neg_neg, intervalIntegral.integral_neg] at heq
    unfold fourierSinMode; linarith
  have hibp : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) = -fourierSinMode h' (k + 1) := by
    intro k
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t => Real.sin (((k + 1 : ℕ) : ℝ) * t) * h t)
          (((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * h θ +
            Real.sin (((k + 1 : ℕ) : ℝ) * θ) * h' θ) θ := by
      intro θ _
      have hs : HasDerivAt (fun t => Real.sin (((k + 1 : ℕ) : ℝ) * t))
          (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * ((k + 1 : ℕ) : ℝ)) θ :=
        (Real.hasDerivAt_sin _).comp θ (by simpa using (hasDerivAt_id θ).const_mul ((k + 1 : ℕ) : ℝ))
      have hhd : HasDerivAt h (h' θ) θ := by
        have hc : HasDerivAt (fun t => R * Real.cos t) (-(R * Real.sin θ)) θ :=
          ((Real.hasDerivAt_cos θ).const_mul R).congr_deriv (by ring)
        exact ((hg_deriv _).comp θ hc).congr_deriv (by dsimp only [h']; ring)
      exact (hs.mul hhd).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun θ =>
        ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * h θ +
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) * h' θ) volume (-Real.pi) Real.pi :=
      (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hh_cont).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hh'_cont)).intervalIntegrable _ _
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hsin_pi : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (k + 1)
    have hsin_npi : Real.sin (((k + 1 : ℕ) : ℝ) * -Real.pi) = 0 := by
      rw [mul_neg, Real.sin_neg, hsin_pi, neg_zero]
    rw [hsin_pi, hsin_npi, zero_mul, zero_mul, sub_self] at h0
    have h1 : IntervalIntegrable (fun θ => ((k + 1 : ℕ) : ℝ) * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * h θ))
        volume (-Real.pi) Real.pi :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hh_cont |>.intervalIntegrable _ _).const_mul _
    have h2 : IntervalIntegrable (fun θ => Real.sin (((k + 1 : ℕ) : ℝ) * θ) * h' θ)
        volume (-Real.pi) Real.pi :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hh'_cont).intervalIntegrable _ _
    have hrew : (fun θ => ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * h θ +
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) * h' θ) =
        fun θ => ((k + 1 : ℕ) : ℝ) * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) * h θ) +
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) * h' θ := funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul] at h0
    unfold fourierCosMode fourierSinMode; linarith
  have hpair : ∫ θ in -Real.pi..Real.pi, Δ θ * h θ = 2 * ∫ x : ℝ, δ x * g x := by
    have hsupp_prod : ∀ x, R < |x| → δ x * g x = 0 := fun x hx => by rw [hsupp_δ x hx, zero_mul]
    have h0pi : ∫ θ in (0 : ℝ)..Real.pi, Δ θ * h θ = ∫ x : ℝ, δ x * g x := by
      rw [integral_eq_setIntegral_Ioo_of_support hsupp_prod, integral_Ioo_eq_cos hR,
        intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      dsimp only [Δ, h, dkCosLift]; rw [abs_of_pos hsin]; ring
    have hi_full : IntervalIntegrable (fun θ => Δ θ * h θ) volume (-Real.pi) Real.pi :=
      hΔ.intervalIntegrable.mul_continuousOn hh_cont.continuousOn
    have hi_pos := hi_full.mono_set (uIcc_subset_uIcc zero_mem_uIcc_neg_pi_pi' right_mem_uIcc)
    have hi_neg := hi_full.mono_set (uIcc_subset_uIcc left_mem_uIcc zero_mem_uIcc_neg_pi_pi')
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos]
    have hleft : (∫ θ in -Real.pi..0, Δ θ * h θ) = ∫ θ in (0 : ℝ)..Real.pi, Δ θ * h θ := by
      have hc := intervalIntegral.integral_comp_neg (fun θ => Δ θ * h θ) (a := (0 : ℝ)) (b := Real.pi)
      have hev : ∀ θ, Δ (-θ) * h (-θ) = Δ θ * h θ := fun θ => by
        dsimp only [Δ, h]; rw [dkCosLift_even, Real.cos_neg]
      simp only [neg_zero, hev] at hc; exact hc.symm
    rw [hleft, h0pi]; ring
  have hL2_h : R * (∫ θ in -Real.pi..Real.pi, h θ ^ 2) ≤ 4 * ∫ x : ℝ, g x ^ 2 := by
    have hsupp_g2 : ∀ x, R < |x| → g x ^ 2 = 0 := fun x hx => by
      rw [(hg_supp x (by linarith)).1, zero_pow two_ne_zero]
    have hhalf : ∫ θ in -Real.pi..Real.pi, h θ ^ 2 = 2 * ∫ θ in Ioo (0 : ℝ) Real.pi, h θ ^ 2 := by
      have hi_full : IntervalIntegrable (fun θ => h θ ^ 2) volume (-Real.pi) Real.pi :=
        (hh_cont.pow 2).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi_full.mono_set (uIcc_subset_uIcc left_mem_uIcc zero_mem_uIcc_neg_pi_pi'))
        (hi_full.mono_set (uIcc_subset_uIcc zero_mem_uIcc_neg_pi_pi' right_mem_uIcc))]
      have hleft : (∫ θ in -Real.pi..0, h θ ^ 2) = ∫ θ in (0 : ℝ)..Real.pi, h θ ^ 2 := by
        have hc := intervalIntegral.integral_comp_neg (fun θ => h θ ^ 2) (a := (0 : ℝ)) (b := Real.pi)
        simp only [neg_zero, h, Real.cos_neg] at hc; exact hc.symm
      rw [hleft, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]; ring
    have hpt : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, R * h θ ^ 2 ≤ 2 * (R * Real.sin θ * g (R * Real.cos θ) ^ 2) := by
      intro θ hθ
      by_cases hcos : r ≤ |R * Real.cos θ|
      · simp [h, (hg_supp _ hcos).1]
      · have hlt : |R * Real.cos θ| < r := lt_of_not_ge hcos
        rw [abs_mul, abs_of_pos hR] at hlt
        have hcos_le : |Real.cos θ| ≤ 1 / 2 := by nlinarith [hR, hR_ge, hlt]
        have hsin_sq : (1 / 4 : ℝ) ≤ Real.sin θ ^ 2 := by
          have : Real.cos θ ^ 2 ≤ 1 / 4 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos θ)]
          linarith [Real.sin_sq_add_cos_sq θ]
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hsin_ge : 1 / 2 ≤ Real.sin θ := by nlinarith
        have hR_le : R ≤ 2 * (R * Real.sin θ) := by nlinarith
        dsimp only [h]
        have hmul := mul_le_mul_of_nonneg_right hR_le (sq_nonneg (g (R * Real.cos θ)))
        linarith
    have hmono : ∫ θ in Ioo (0 : ℝ) Real.pi, R * h θ ^ 2 ≤
        ∫ θ in Ioo (0 : ℝ) Real.pi, 2 * (R * Real.sin θ * g (R * Real.cos θ) ^ 2) :=
      setIntegral_mono_on
        ((continuous_const.mul (hh_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((continuous_const.mul ((continuous_const.mul Real.continuous_sin).mul
          (hh_cont.pow 2))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo hpt
    rw [integral_const_mul, integral_const_mul] at hmono
    rw [hhalf, integral_eq_setIntegral_Ioo_of_support hsupp_g2, integral_Ioo_eq_cos hR]
    linarith
  have hL2_h' : (1 / R) * (∫ θ in -Real.pi..Real.pi, h' θ ^ 2) ≤ 2 * ∫ x : ℝ, g' x ^ 2 := by
    have hsupp_g'2 : ∀ x, R < |x| → g' x ^ 2 = 0 := fun x hx => by
      rw [(hg_supp x (by linarith)).2, zero_pow two_ne_zero]
    have hhalf : ∫ θ in -Real.pi..Real.pi, h' θ ^ 2 = 2 * ∫ θ in Ioo (0 : ℝ) Real.pi, h' θ ^ 2 := by
      have hi_full : IntervalIntegrable (fun θ => h' θ ^ 2) volume (-Real.pi) Real.pi :=
        (hh'_cont.pow 2).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi_full.mono_set (uIcc_subset_uIcc left_mem_uIcc zero_mem_uIcc_neg_pi_pi'))
        (hi_full.mono_set (uIcc_subset_uIcc zero_mem_uIcc_neg_pi_pi' right_mem_uIcc))]
      have hleft : (∫ θ in -Real.pi..0, h' θ ^ 2) = ∫ θ in (0 : ℝ)..Real.pi, h' θ ^ 2 := by
        have hc := intervalIntegral.integral_comp_neg (fun θ => h' θ ^ 2) (a := (0 : ℝ)) (b := Real.pi)
        have hev : ∀ θ, h' (-θ) ^ 2 = h' θ ^ 2 := fun θ => by
          dsimp only [h']; rw [Real.sin_neg, Real.cos_neg]; ring
        simp only [neg_zero, hev] at hc; exact hc.symm
      rw [hleft, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]; ring
    have hpt : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, (1 / R) * h' θ ^ 2 ≤
        R * Real.sin θ * g' (R * Real.cos θ) ^ 2 := by
      intro θ hθ
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
      have hsq : Real.sin θ ^ 2 ≤ Real.sin θ := by nlinarith
      have heq : (1 / R) * h' θ ^ 2 = R * Real.sin θ ^ 2 * g' (R * Real.cos θ) ^ 2 := by
        dsimp only [h']; field_simp [hR.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hR.le) (sq_nonneg _)
    have hmono : ∫ θ in Ioo (0 : ℝ) Real.pi, (1 / R) * h' θ ^ 2 ≤
        ∫ θ in Ioo (0 : ℝ) Real.pi, R * Real.sin θ * g' (R * Real.cos θ) ^ 2 :=
      setIntegral_mono_on
        ((continuous_const.mul (hh'_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (((continuous_const.mul Real.continuous_sin).mul
          ((hg'_cont.comp (continuous_const.mul Real.continuous_cos)).pow 2)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
        measurableSet_Ioo hpt
    rw [integral_const_mul] at hmono
    rw [hhalf, integral_eq_setIntegral_Ioo_of_support hsupp_g'2, integral_Ioo_eq_cos hR]
    linarith
  let E_g : ℝ := 2 * (∫ x : ℝ, g x ^ 2) + ∫ x : ℝ, g' x ^ 2
  have hsum_h0 : Summable (fun k : ℕ => fourierCosMode h (k + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      ((summable_fourierMode_sq hh).comp_injective Nat.succ_injective)
    dsimp only [Function.comp_apply]
    linarith [sq_nonneg (fourierSinMode h (k + 1))]
  have hsum_h1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_fourierMode_sq hh').comp_injective Nat.succ_injective)
    dsimp only [Function.comp_apply]
    have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2 = fourierSinMode h' (k + 1) ^ 2 := by
      have := congrArg (fun z => z ^ 2) (hibp k); simp only [mul_pow, neg_sq] at this; exact this
    rw [hsq]; linarith [sq_nonneg (fourierCosMode h' (k + 1))]
  have hsum_Sh : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (((hsum_h0.mul_left R).add (hsum_h1.mul_left (1 / R))).mul_left (1 / 2 : ℝ))
    have ham : ((k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (R + (1 / R) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hsq : 0 ≤ (R - ((k + 1 : ℕ) : ℝ)) ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
      field_simp [hR.ne'] at hsq ⊢; linarith
    calc
      ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2
          ≤ (1 / 2 : ℝ) * (R + (1 / R) * ((k + 1 : ℕ) : ℝ) ^ 2) * fourierCosMode h (k + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right ham (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (R * fourierCosMode h (k + 1) ^ 2 +
            (1 / R) * (((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2)) := by ring
  have hSh_le : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2) ≤ Real.pi * E_g := by
    have hp_h : (∑' k : ℕ, fourierCosMode h (k + 1) ^ 2) ≤ Real.pi * ∫ θ in -Real.pi..Real.pi, h θ ^ 2 := by
      have hp := parseval_sq_real hh
      simp_rw [hsin_h, zero_pow two_ne_zero, add_zero] at hp
      have hmean0 : 0 ≤ (1 / (2 * Real.pi)) * (∫ θ in -Real.pi..Real.pi, h θ) ^ 2 := by positivity
      have : (1 / Real.pi) * ∑' k : ℕ, fourierCosMode h (k + 1) ^ 2 ≤
          ∫ θ in -Real.pi..Real.pi, h θ ^ 2 := by linarith
      rw [one_div, inv_mul_le_iff₀ Real.pi_pos] at this; exact this
    have hp_h' : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2) ≤
        Real.pi * ∫ θ in -Real.pi..Real.pi, h' θ ^ 2 := by
      have hp := parseval_sq_real hh'
      have hle_sum : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2) ≤
          ∑' k : ℕ, (fourierCosMode h' (k + 1) ^ 2 + fourierSinMode h' (k + 1) ^ 2) := by
        refine hsum_h1.tsum_le_tsum (fun k => ?_)
          ((summable_fourierMode_sq hh').comp_injective Nat.succ_injective)
        have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2 = fourierSinMode h' (k + 1) ^ 2 := by
          have := congrArg (fun z => z ^ 2) (hibp k); simp only [mul_pow, neg_sq] at this; exact this
        rw [hsq]; linarith [sq_nonneg (fourierCosMode h' (k + 1))]
      have hmean0 : 0 ≤ (1 / (2 * Real.pi)) * (∫ θ in -Real.pi..Real.pi, h' θ) ^ 2 := by positivity
      have : (1 / Real.pi) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2 ≤
          ∫ θ in -Real.pi..Real.pi, h' θ ^ 2 := by
        have h1 : (1 / Real.pi) * ∑' k : ℕ, (fourierCosMode h' (k + 1) ^ 2 + fourierSinMode h' (k + 1) ^ 2) ≤
            ∫ θ in -Real.pi..Real.pi, h' θ ^ 2 := by linarith
        exact (mul_le_mul_of_nonneg_left hle_sum (by positivity)).trans h1
      rw [one_div, inv_mul_le_iff₀ Real.pi_pos] at this; exact this
    have hstep1 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2) ≤
        (1 / 2 : ℝ) * (R * (∑' k : ℕ, fourierCosMode h (k + 1) ^ 2) +
          (1 / R) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_h0.mul_left R).tsum_add (hsum_h1.mul_left (1 / R)),
        ← tsum_mul_left]
      refine hsum_Sh.tsum_le_tsum (fun k => ?_)
        (((hsum_h0.mul_left R).add (hsum_h1.mul_left (1 / R))).mul_left (1 / 2 : ℝ))
      have ham : ((k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (R + (1 / R) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        have hsq : 0 ≤ (R - ((k + 1 : ℕ) : ℝ)) ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
        field_simp [hR.ne'] at hsq ⊢; linarith
      calc
        ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2
            ≤ (1 / 2 : ℝ) * (R + (1 / R) * ((k + 1 : ℕ) : ℝ) ^ 2) * fourierCosMode h (k + 1) ^ 2 :=
              mul_le_mul_of_nonneg_right ham (sq_nonneg _)
        _ = (1 / 2 : ℝ) * (R * fourierCosMode h (k + 1) ^ 2 +
              (1 / R) * (((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2)) := by ring
    have h1 : R * (∑' k : ℕ, fourierCosMode h (k + 1) ^ 2) ≤ Real.pi * (4 * ∫ x : ℝ, g x ^ 2) := by
      calc
        R * (∑' k : ℕ, fourierCosMode h (k + 1) ^ 2)
            ≤ R * (Real.pi * ∫ θ in -Real.pi..Real.pi, h θ ^ 2) :=
              mul_le_mul_of_nonneg_left hp_h hR.le
        _ = Real.pi * (R * ∫ θ in -Real.pi..Real.pi, h θ ^ 2) := by ring
        _ ≤ Real.pi * (4 * ∫ x : ℝ, g x ^ 2) := mul_le_mul_of_nonneg_left hL2_h Real.pi_pos.le
    have h2 : (1 / R) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2) ≤
        Real.pi * (2 * ∫ x : ℝ, g' x ^ 2) := by
      calc
        (1 / R) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * fourierCosMode h (k + 1) ^ 2)
            ≤ (1 / R) * (Real.pi * ∫ θ in -Real.pi..Real.pi, h' θ ^ 2) :=
              mul_le_mul_of_nonneg_left hp_h' (by positivity)
        _ = Real.pi * ((1 / R) * ∫ θ in -Real.pi..Real.pi, h' θ ^ 2) := by ring
        _ ≤ Real.pi * (2 * ∫ x : ℝ, g' x ^ 2) := mul_le_mul_of_nonneg_left hL2_h' Real.pi_pos.le
    dsimp only [E_g]; linarith
  have hEg_pos : 0 < E_g := by
    by_contra hle
    push Not at hle
    have hg2_0 : 0 ≤ ∫ x : ℝ, g x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hg'2_0 : 0 ≤ ∫ x : ℝ, g' x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hg2_eq : ∫ x : ℝ, g x ^ 2 = 0 := by dsimp only [E_g] at hle; linarith
    have hg2_csb : CompactlySupportedBounded (fun x => g x ^ 2) :=
      CompactlySupportedBounded.of_continuous (hg_cont.pow 2) hr fun x hx => by
        rw [(hg_supp x hx.le).1, zero_pow two_ne_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hg2_csb.integrable).mp hg2_eq
    have h0 : ∫ x : ℝ, δ x * g x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      have hgx : g x = 0 := sq_eq_zero_iff.mp hx
      simp [hgx]
    exact hI h0
  let I : ℝ := |∫ x : ℝ, δ x * g x|
  have hI_pos : 0 < I := abs_pos.mpr hI
  let t : ℝ := E_g / (2 * I)
  have ht_pos : 0 < t := by positivity
  have hinner := parseval_inner_real hΔ hh hΔ0
  simp_rw [hsin_h, mul_zero, add_zero] at hinner
  have hsum_Δ := summable_logEnergy_terms hΔ
  have hterm_le : ∀ k : ℕ, |fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)| ≤
      (t / 2) * ((fourierCosMode Δ (k + 1) ^ 2 + fourierSinMode Δ (k + 1) ^ 2) / (k + 1 : ℝ)) +
      (1 / (2 * t)) * (((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2) := fun k => by
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have h1 := abs_mul_le_weighted_sq (a := fourierCosMode Δ (k + 1)) (b := fourierCosMode h (k + 1))
      hk_pos ht_pos
    have hcast : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; rfl
    rw [hcast]
    have hle_Δ : fourierCosMode Δ (k + 1) ^ 2 / (k + 1 : ℝ) ≤
        (fourierCosMode Δ (k + 1) ^ 2 + fourierSinMode Δ (k + 1) ^ 2) / (k + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [sq_nonneg (fourierSinMode Δ (k + 1))]) hk_pos.le
    linarith [mul_le_mul_of_nonneg_left hle_Δ (by positivity : 0 ≤ t / 2)]
  have hsum_abs : Summable (fun k : ℕ => ‖fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)‖) := by
    simp_rw [Real.norm_eq_abs]
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le
      ((hsum_Δ.mul_left (t / 2)).add (hsum_Sh.mul_left (1 / (2 * t))))
  have h2I : 2 * I ≤ (t / Real.pi) * (-dkLogEnergy δ) + E_g / (2 * t) := by
    have hstep1 : 2 * I = (1 / Real.pi) * |∑' k : ℕ, fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)| := by
      have := congrArg abs (hpair.symm.trans hinner)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)] at this
      exact this
    have hstep2 : |∑' k : ℕ, fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)| ≤
        ∑' k : ℕ, |fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)| := by
      have hn := norm_tsum_le_tsum_norm hsum_abs
      simp only [Real.norm_eq_abs] at hn
      exact hn
    have hstep3 : (∑' k : ℕ, |fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)|) ≤
        (t / 2) * (-logEnergy Δ) +
          (1 / (2 * t)) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2) := by
      have hts : (t / 2) * (-logEnergy Δ) +
          (1 / (2 * t)) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2) =
          ∑' k : ℕ, ((t / 2) * ((fourierCosMode Δ (k + 1) ^ 2 + fourierSinMode Δ (k + 1) ^ 2) / (k + 1 : ℝ)) +
            (1 / (2 * t)) * (((k + 1 : ℕ) : ℝ) * fourierCosMode h (k + 1) ^ 2)) := by
        rw [logEnergy_eq_neg_tsum hΔ, neg_neg, ← tsum_mul_left, ← tsum_mul_left,
          ← (hsum_Δ.mul_left (t / 2)).tsum_add (hsum_Sh.mul_left (1 / (2 * t)))]
      rw [hts]
      have hsum_abs' : Summable (fun k : ℕ => |fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)|) := by
        simpa only [Real.norm_eq_abs] using hsum_abs
      exact hsum_abs'.tsum_le_tsum hterm_le
        ((hsum_Δ.mul_left (t / 2)).add (hsum_Sh.mul_left (1 / (2 * t))))
    have hstep4 : (1 / Real.pi) * |∑' k : ℕ, fourierCosMode Δ (k + 1) * fourierCosMode h (k + 1)| ≤
        (1 / Real.pi) * ((t / 2) * (-2 * dkLogEnergy δ) + (1 / (2 * t)) * (Real.pi * E_g)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcomb := hstep2.trans hstep3
      rw [hlog_eq] at hcomb
      have hmul2 := mul_le_mul_of_nonneg_left hSh_le (by positivity : 0 ≤ 1 / (2 * t))
      linarith
    have hsimp : (1 / Real.pi) * ((t / 2) * (-2 * dkLogEnergy δ) + (1 / (2 * t)) * (Real.pi * E_g)) =
        (t / Real.pi) * (-dkLogEnergy δ) + E_g / (2 * t) := by
      field_simp [Real.pi_ne_zero, ht_pos.ne']
    linarith
  have hE_t : E_g / (2 * t) = I := by dsimp only [t]; field_simp [hEg_pos.ne', hI_pos.ne']
  rw [hE_t] at h2I
  have hI_le : I ≤ (E_g / (2 * Real.pi * I)) * (-dkLogEnergy δ) := by
    have ht_eq : t / Real.pi = E_g / (2 * Real.pi * I) := by
      dsimp only [t]; field_simp [Real.pi_ne_zero, hI_pos.ne']
    rw [ht_eq] at h2I; linarith
  have hsq_eq : (∫ x : ℝ, δ x * g x) ^ 2 = I ^ 2 := by dsimp only [I]; rw [sq_abs]
  rw [hsq_eq]
  change (2 * Real.pi * I ^ 2) / E_g ≤ -dkLogEnergy δ
  rw [div_le_iff₀ hEg_pos]
  have hmul := mul_le_mul_of_nonneg_left hI_le (by positivity : 0 ≤ 2 * Real.pi * I)
  have hrhs : 2 * Real.pi * I * (E_g / (2 * Real.pi * I) * -dkLogEnergy δ) = -dkLogEnergy δ * E_g := by
    field_simp [Real.pi_ne_zero, hI_pos.ne']
  linarith

end EverythingIsALie.Bridge.YangMills2D
