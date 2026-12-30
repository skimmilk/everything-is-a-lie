/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.LandauQ2RectModes
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# General Rectangular-Torus `Q = +2` Landau Orthonormality, Slater Determinant & Two-Point Instantiation

Proves the `L²([0, L₁] × [0, L₂])` orthonormality, double-integral normalization, Pauli exclusion,
separated-point positivity, and `qed2ChiralTwoPtPlus` instantiation for the physical `Q = +2`
continuum Dirac Landau zero modes `(landauQ2HolModeRect0 L₁ L₂, landauQ2HolModeRect1 L₁ L₂)` on
EVERY rectangular Euclidean 2-torus `T²(L₁, L₂)` (`L₁, L₂ > 0`):

1. **Exact `L²([0, L₁] × [0, L₂])` Orthonormality (`landauQ2ModeRect_orthonormal_L2`,
   `landauQ2HolModesRect_orthonormal_L2`):** proves exact orthonormality for every `L₁, L₂ > 0`
   and every flat holonomy `α ∈ ℝ²`.
2. **Exact Double-Integral Normalization & Pauli Exclusion
   (`setIntegral_slaterDet2Avg_landauQ2HolRect`, `slaterDet2Avg_landauQ2HolRect_self`):**
   proves `∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, slaterDet2Avg ... x y = 2` and
   exact vanishing at coincidence `x = y`.
3. **Separated-Point Positivity & `qed2ChiralTwoPtPlus` Instantiation
   (`slaterDet2_landauQ2Rect_separated_pos`, `slaterDet2Avg_landauQ2HolRect_separated_pos`,
   `qed2ChiralTwoPtPlus_landauQ2HolRect`):** proves strict positivity at `(0, 0)` vs `(0, L₂ / 2)`
   for every `L₁, L₂ > 0` and instantiates `qed2ChiralTwoPtPlus L₁ L₂ e θ` for all `L₁, L₂ > 0`.

**Scope Note:** Proves finite-volume `L²`-orthonormality, Pauli exclusion, separated-point
positivity, and the `e^{2iθ}` phase law on every rectangular torus `T²(L₁, L₂)`. The infinite-
volume clustering limit of the `Q = +2` two-point correlator at large separation is left for
future work and is not claimed here.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Exact `L²([0, L₁] × [0, L₂])` Orthonormality for Every `L₁, L₂ > 0` -/

/-- Exact `L²([0, L₁] × [0, L₂])` orthonormality of `(landauQ2ModeRect L₁ L₂ 0, landauQ2ModeRect L₁ L₂ 1)`. -/
theorem landauQ2ModeRect_orthonormal_L2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (j l : Fin 2) :
    (∫ x₀ in (0 : ℝ)..L₁, ∫ x₁ in (0 : ℝ)..L₂,
      conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁)) * landauQ2ModeRect L₁ L₂ l (x₀, x₁)) =
      if j = l then (1 : ℂ) else 0 := by
  have hint_cexp : ∀ m : ℤ,
      (∫ x₁ in (0 : ℝ)..L₂, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x₁ : ℂ) / (L₂ : ℂ))) =
      if m = 0 then (L₂ : ℂ) else 0 := fun m => by
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]
      set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (L₂ : ℂ)
      have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm))
        (Complex.ofReal_ne_zero.mpr hL₂.ne')
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L₂,
          HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
      have hrew : (fun x₁ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x₁ : ℂ) / (L₂ : ℂ))) =
          fun x₁ : ℝ => Complex.exp (c * (x₁ : ℂ)) := funext fun x₁ => by dsimp [c]; congr 1; ring
      rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L₂)]
      have hL2 : c * (L₂ : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; field_simp [Complex.ofReal_ne_zero.mpr hL₂.ne']
      rw [hL2, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  have hinner : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..L₂, conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁)) * landauQ2ModeRect L₁ L₂ l (x₀, x₁)) =
      if j = l then
        ((L₂ * ∑' k : ℤ, landauQ2NormRect L₁ L₂ ^ 2 *
          Real.exp (-4 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) : ℝ) : ℂ)
      else 0 := fun x₀ => by
    let a : ℤ → ℝ := fun k => landauQ2NormRect L₁ L₂ *
      Real.exp (-2 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2)
    let b : ℤ → ℝ := fun k => landauQ2NormRect L₁ L₂ *
      Real.exp (-2 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (l.1 : ℝ) / 2) * L₁) ^ 2)
    have ha_nn : ∀ k, 0 ≤ a k := fun k => by dsimp [a]; exact mul_nonneg (landauQ2NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le
    have hb_nn : ∀ k, 0 ≤ b k := fun k => by dsimp [b]; exact mul_nonneg (landauQ2NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le
    have ha_sum : Summable a :=
      ((summable_landauQ2ModeRectTerm hL₁ hL₂ j (x₀, 0)).norm).congr fun k =>
        norm_landauQ2ModeRectTerm hL₁ hL₂ j k (x₀, 0)
    have hb_sum : Summable b :=
      ((summable_landauQ2ModeRectTerm hL₁ hL₂ l (x₀, 0)).norm).congr fun k =>
        norm_landauQ2ModeRectTerm hL₁ hL₂ l k (x₀, 0)
    have hprod_sum : Summable (fun p : ℤ × ℤ => a p.1 * b p.2) :=
      ha_sum.mul_of_nonneg hb_sum ha_nn hb_nn
    have hexpand : ∀ x₁ : ℝ, conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁)) * landauQ2ModeRect L₁ L₂ l (x₀, x₁) =
        ∑' p : ℤ × ℤ, conj (landauQ2ModeRectTerm L₁ L₂ j p.1 (x₀, x₁)) * landauQ2ModeRectTerm L₁ L₂ l p.2 (x₀, x₁) :=
      fun x₁ => by
        unfold landauQ2ModeRect; rw [Complex.conj_tsum]
        exact tsum_mul_tsum_of_summable_norm
          ((summable_landauQ2ModeRectTerm hL₁ hL₂ j (x₀, x₁)).norm.congr fun k => (Complex.norm_conj _).symm)
          (summable_landauQ2ModeRectTerm hL₁ hL₂ l (x₀, x₁)).norm
    simp_rw [hexpand]
    rw [intervalIntegral.integral_of_le hL₂.le,
      integral_tsum (f := fun (p : ℤ × ℤ) (x₁ : ℝ) =>
        conj (landauQ2ModeRectTerm L₁ L₂ j p.1 (x₀, x₁)) * landauQ2ModeRectTerm L₁ L₂ l p.2 (x₀, x₁))
        (fun p => (by unfold landauQ2ModeRectTerm; fun_prop : Continuous _).aestronglyMeasurable)
        (by
          have hpt : ∀ p : ℤ × ℤ, (∫⁻ x₁ in Set.Ioc (0 : ℝ) L₂,
              ‖conj (landauQ2ModeRectTerm L₁ L₂ j p.1 (x₀, x₁)) * landauQ2ModeRectTerm L₁ L₂ l p.2 (x₀, x₁)‖ₑ) =
              ENNReal.ofReal (L₂ * (a p.1 * b p.2)) := fun p => by
            have hconst : ∀ x₁ : ℝ,
                ‖conj (landauQ2ModeRectTerm L₁ L₂ j p.1 (x₀, x₁)) * landauQ2ModeRectTerm L₁ L₂ l p.2 (x₀, x₁)‖ₑ =
                ENNReal.ofReal (a p.1 * b p.2) := fun x₁ => by
              rw [← ofReal_norm, norm_mul, Complex.norm_conj,
                norm_landauQ2ModeRectTerm hL₁ hL₂ j p.1 (x₀, x₁),
                norm_landauQ2ModeRectTerm hL₁ hL₂ l p.2 (x₀, x₁)]
            simp_rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero,
              ← ENNReal.ofReal_mul (mul_nonneg (ha_nn _) (hb_nn _)), mul_comm]
          simp_rw [hpt]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg hL₂.le (mul_nonneg (ha_nn _) (hb_nn _)))
            (hprod_sum.mul_left L₂)]
          exact ENNReal.ofReal_ne_top)]
    have hterm : ∀ p : ℤ × ℤ,
        (∫ x₁ in Set.Ioc (0 : ℝ) L₂,
          conj (landauQ2ModeRectTerm L₁ L₂ j p.1 (x₀, x₁)) * landauQ2ModeRectTerm L₁ L₂ l p.2 (x₀, x₁)) =
        if p.1 = p.2 ∧ j = l then ((L₂ * (a p.1 * b p.2) : ℝ) : ℂ) else 0 := fun p => by
      rw [← intervalIntegral.integral_of_le hL₂.le]
      let freq : ℤ := (2 * p.1 + (j.1 : ℤ)) - (2 * p.2 + (l.1 : ℤ))
      have hrew : (fun x₁ : ℝ =>
          conj (landauQ2ModeRectTerm L₁ L₂ j p.1 (x₀, x₁)) * landauQ2ModeRectTerm L₁ L₂ l p.2 (x₀, x₁)) =
          fun x₁ : ℝ => ((a p.1 * b p.2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (freq : ℂ) * (x₁ : ℂ) / (L₂ : ℂ)) := funext fun x₁ => by
        unfold landauQ2ModeRectTerm
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg]
        rw [mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_mul]
        congr 2; dsimp [freq]; push_cast; ring
      rw [hrew, intervalIntegral.integral_const_mul, hint_cexp freq]
      have hfreq : freq = 0 ↔ p.1 = p.2 ∧ j = l := by
        dsimp [freq]
        have hj2 : j.1 < 2 := j.2
        have hl2 : l.1 < 2 := l.2
        constructor
        · intro h0; exact ⟨by omega, Fin.ext (by omega)⟩
        · rintro ⟨hp, hjl⟩; rw [hp, hjl]; ring
      by_cases h : p.1 = p.2 ∧ j = l
      · rw [if_pos (hfreq.mpr h), if_pos h]; push_cast; ring
      · rw [if_neg (mt hfreq.mp h), if_neg h, mul_zero]
    simp_rw [hterm]
    by_cases hjl : j = l
    · subst hjl; rw [if_pos rfl]
      have hdiag : (∑' p : ℤ × ℤ, if p.1 = p.2 ∧ j = j then ((L₂ * (a p.1 * b p.2) : ℝ) : ℂ) else 0) =
          ∑' k : ℤ, ((L₂ * (a k * b k) : ℝ) : ℂ) := by
        rw [(Summable.of_norm ((hprod_sum.mul_left L₂).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL₂.le (mul_nonneg (ha_nn _) (hb_nn _)))]
          · rw [norm_zero]; exact mul_nonneg hL₂.le (mul_nonneg (ha_nn _) (hb_nn _)))).tsum_prod'
          (fun k => summable_of_ne_finset_zero (s := {k}) fun r hr =>
            if_neg fun h => hr (Finset.mem_singleton.mpr h.1.symm))]
        refine tsum_congr fun k => ?_
        rw [tsum_eq_single k (fun r hr => if_neg fun h => hr h.1.symm), if_pos ⟨rfl, rfl⟩]
      rw [hdiag, ← Complex.ofReal_tsum, ← tsum_mul_left]
      congr 1
      exact tsum_congr fun k => by
        dsimp [a, b]
        have he : Real.exp (-2 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) *
            Real.exp (-2 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) =
            Real.exp (-4 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc L₂ * (landauQ2NormRect L₁ L₂ * Real.exp _ * (landauQ2NormRect L₁ L₂ * Real.exp _))
            = L₂ * (landauQ2NormRect L₁ L₂ ^ 2 * (Real.exp _ * Real.exp _)) := by ring
          _ = L₂ * (landauQ2NormRect L₁ L₂ ^ 2 * Real.exp _) := by rw [he]
    · rw [if_neg hjl]
      exact (tsum_congr fun p => if_neg fun h => hjl h.2).trans tsum_zero
  simp_rw [hinner]
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte]; rw [intervalIntegral.integral_ofReal]
    congr 1
    set b : ℝ := 4 * Real.pi / (L₁ * L₂)
    have hb : 0 < b := by dsimp [b]; positivity
    let g : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2)
    have hg_int : Integrable g volume := integrable_exp_neg_mul_sq hb
    have hconst_out : (∫ x₀ in (0 : ℝ)..L₁, L₂ * ∑' k : ℤ, landauQ2NormRect L₁ L₂ ^ 2 *
          Real.exp (-4 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2)) =
        (L₂ * landauQ2NormRect L₁ L₂ ^ 2) *
          ∫ x₀ in Set.Ioc (0 : ℝ) L₁, ∑' k : ℤ, g (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) := by
      have hrew : (fun x₀ : ℝ => L₂ * ∑' k : ℤ, landauQ2NormRect L₁ L₂ ^ 2 *
            Real.exp (-4 * Real.pi / (L₁ * L₂) * (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2)) =
          fun x₀ => (L₂ * landauQ2NormRect L₁ L₂ ^ 2) * ∑' k : ℤ, g (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) :=
        funext fun x₀ => by
          rw [tsum_mul_left, ← mul_assoc]
          congr 1; exact tsum_congr fun k => by dsimp [g, b]; congr 1; ring
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hL₁.le]
    rw [hconst_out]
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ =>
        Set.Ioc (((k : ℝ) + (j.1 : ℝ) / 2) * L₁) (((k : ℝ) + (j.1 : ℝ) / 2) * L₁ + L₁)) := by
      intro p q hpq; dsimp only [Function.onFun]; rw [Set.disjoint_iff]
      rintro u ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩⟩
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        nlinarith
      · have : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        nlinarith
    have hunion : (⋃ k : ℤ, Set.Ioc (((k : ℝ) + (j.1 : ℝ) / 2) * L₁)
        (((k : ℝ) + (j.1 : ℝ) / 2) * L₁ + L₁)) = Set.univ := by
      ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
      set c : ℝ := (j.1 : ℝ) / 2
      set N : ℤ := ⌈u / L₁ - c⌉
      refine ⟨N - 1, ?_, ?_⟩
      · have h1 : (N : ℝ) - 1 < u / L₁ - c := by dsimp [N]; linarith [Int.ceil_lt_add_one (u / L₁ - c)]
        push_cast; have := mul_lt_mul_of_pos_right h1 hL₁; field_simp [hL₁.ne'] at this; linarith
      · have h2 : u / L₁ - c ≤ (N : ℝ) := Int.le_ceil (u / L₁ - c)
        push_cast; have := mul_le_mul_of_nonneg_right h2 hL₁.le; field_simp [hL₁.ne'] at this; linarith
    have hshift : ∀ k : ℤ,
        (∫ x₀ in Set.Ioc (0 : ℝ) L₁, g (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) =
        ∫ u in Set.Ioc (((k : ℝ) + (j.1 : ℝ) / 2) * L₁) (((k : ℝ) + (j.1 : ℝ) / 2) * L₁ + L₁), g u := fun k => by
      set s : ℝ := ((k : ℝ) + (j.1 : ℝ) / 2) * L₁
      have h1 := intervalIntegral.integral_comp_add_right (f := g) (a := (0 : ℝ)) (b := L₁) s
      rw [zero_add, add_comm L₁ s] at h1
      rw [← intervalIntegral.integral_of_le hL₁.le,
        ← intervalIntegral.integral_of_le (by linarith : s ≤ s + L₁), ← h1]
    have htsum_eq : (∫ x₀ in Set.Ioc (0 : ℝ) L₁, ∑' k : ℤ, g (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) =
        ∑' k : ℤ, ∫ x₀ in Set.Ioc (0 : ℝ) L₁, g (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁) := by
      refine integral_tsum (fun k => (by dsimp [g]; fun_prop : Continuous _).aestronglyMeasurable) ?_
      have hlin : ∀ k : ℤ, (∫⁻ x₀ in Set.Ioc (0 : ℝ) L₁, ‖g (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)‖ₑ) =
          ∫⁻ u in Set.Ioc (((k : ℝ) + (j.1 : ℝ) / 2) * L₁) (((k : ℝ) + (j.1 : ℝ) / 2) * L₁ + L₁), ‖g u‖ₑ := fun k => by
        rw [← ofReal_integral_norm_eq_lintegral_enorm ((by dsimp [g]; fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self),
          ← ofReal_integral_norm_eq_lintegral_enorm hg_int.integrableOn]
        congr 1
        have hpos_g : ∀ t : ℝ, ‖g t‖ = g t := fun t => Real.norm_of_nonneg (Real.exp_pos _).le
        simp_rw [hpos_g]
        exact hshift k
      simp_rw [hlin]
      rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, hunion, Measure.restrict_univ]
      exact hg_int.2.ne
    have hunfold : (∫ x₀ in Set.Ioc (0 : ℝ) L₁, ∑' k : ℤ, g (x₀ + ((k : ℝ) + (j.1 : ℝ) / 2) * L₁)) =
        ∫ u : ℝ, g u := by
      rw [htsum_eq]
      simp_rw [hshift]
      have hiU := integral_iUnion (f := g) (μ := volume) (fun _ => measurableSet_Ioc) hdisj
        (by rw [hunion]; exact hg_int.integrableOn)
      rw [hunion, setIntegral_univ] at hiU
      exact hiU.symm
    rw [hunfold, integral_gaussian b]
    have hnorm_sq : landauQ2NormRect L₁ L₂ ^ 2 = (4 / (L₁ * L₂ ^ 3)) ^ (1 / 2 : ℝ) := by
      unfold landauQ2NormRect
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hsqrt_b : Real.sqrt (Real.pi / b) = (L₁ * L₂ / 4) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; congr 1
      dsimp [b]; field_simp [hL₁.ne', hL₂.ne', Real.pi_ne_zero]
    rw [hnorm_sq, hsqrt_b, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have hprod : 4 / (L₁ * L₂ ^ 3) * (L₁ * L₂ / 4) = (L₂⁻¹) ^ 2 := by
      field_simp [hL₁.ne', hL₂.ne']
    rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [hL₂.ne']
  · simp only [if_neg hjl, intervalIntegral.integral_zero]

private lemma landauQ2ModeRect_inner_periodic {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (j l : Fin 2) :
    (∀ x₀ x₁ : ℝ, conj (landauQ2ModeRect L₁ L₂ j (x₀ + L₁, x₁)) * landauQ2ModeRect L₁ L₂ l (x₀ + L₁, x₁) =
      conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁)) * landauQ2ModeRect L₁ L₂ l (x₀, x₁)) ∧
    (∀ x₀ x₁ : ℝ, conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁ + L₂)) * landauQ2ModeRect L₁ L₂ l (x₀, x₁ + L₂) =
      conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁)) * landauQ2ModeRect L₁ L₂ l (x₀, x₁)) := by
  constructor
  · intro x₀ x₁
    rw [landauQ2ModeRect_magnetic_x0 hL₂ j, landauQ2ModeRect_magnetic_x0 hL₂ l, map_mul]
    have hunit : conj (Complex.exp (Complex.I * ((4 * Real.pi * x₁ / L₂ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((4 * Real.pi * x₁ / L₂ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [show -Complex.I * ((4 * Real.pi * x₁ / L₂ : ℝ) : ℂ) +
          Complex.I * ((4 * Real.pi * x₁ / L₂ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
    calc conj (Complex.exp _) * conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁)) *
          (Complex.exp _ * landauQ2ModeRect L₁ L₂ l (x₀, x₁))
        = (conj (Complex.exp _) * Complex.exp _) *
          (conj (landauQ2ModeRect L₁ L₂ j (x₀, x₁)) * landauQ2ModeRect L₁ L₂ l (x₀, x₁)) := by ring
      _ = _ := by rw [hunit, one_mul]
  · intro x₀ x₁
    rw [landauQ2ModeRect_periodic_x1 hL₂ j, landauQ2ModeRect_periodic_x1 hL₂ l]

/-- **Exact `L²([0, L₁] × [0, L₂])` Orthonormality for EVERY `L₁, L₂ > 0` and EVERY Flat Holonomy `α ∈ ℝ²`:** -/
theorem landauQ2HolModesRect_orthonormal_L2 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (α : ℝ × ℝ) :
    (∫ x in torusRect L₁ L₂, ‖landauQ2HolModeRect0 L₁ L₂ α x‖ ^ 2 = 1) ∧
    (∫ x in torusRect L₁ L₂, ‖landauQ2HolModeRect1 L₁ L₂ α x‖ ^ 2 = 1) ∧
    (∫ x in torusRect L₁ L₂, conj (landauQ2HolModeRect0 L₁ L₂ α x) * landauQ2HolModeRect1 L₁ L₂ α x = 0) := by
  have hint_inner : ∀ (j l : Fin 2),
      ∫ x in torusRect L₁ L₂,
        conj (landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)) *
          landauQ2ModeRect L₁ L₂ l (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2) =
        if j = l then 1 else 0 := fun j l => by
    have hshift_cont : Continuous (fun x : ℝ × ℝ => (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)) :=
      (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
    have hcont : Continuous (fun x : ℝ × ℝ =>
        conj (landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)) *
          landauQ2ModeRect L₁ L₂ l (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)) :=
      (Complex.continuous_conj.comp ((continuous_landauQ2ModeRect hL₁ hL₂ j).comp hshift_cont)).mul
        ((continuous_landauQ2ModeRect hL₁ hL₂ l).comp hshift_cont)
    have hio : IntegrableOn _ (torusRect L₁ L₂) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [torusRect, Measure.volume_eq_prod, setIntegral_prod _ hio]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL₁.le,
      ← intervalIntegral.integral_of_le hL₂.le]
    have hper := landauQ2ModeRect_inner_periodic (L₁ := L₁) hL₂ j l
    have hshift1 : ∀ x₀ : ℝ,
        ∫ x₁ in (0 : ℝ)..L₂,
          conj (landauQ2ModeRect L₁ L₂ j (x₀ + α.1 * L₁ / 2, x₁ + α.2 * L₂ / 2)) *
            landauQ2ModeRect L₁ L₂ l (x₀ + α.1 * L₁ / 2, x₁ + α.2 * L₂ / 2) =
        ∫ x₁ in (0 : ℝ)..L₂,
          conj (landauQ2ModeRect L₁ L₂ j (x₀ + α.1 * L₁ / 2, x₁)) *
            landauQ2ModeRect L₁ L₂ l (x₀ + α.1 * L₁ / 2, x₁) := fun x₀ => by
      let g1 : ℝ → ℂ := fun t =>
        conj (landauQ2ModeRect L₁ L₂ j (x₀ + α.1 * L₁ / 2, t)) *
          landauQ2ModeRect L₁ L₂ l (x₀ + α.1 * L₁ / 2, t)
      have hp1 : Function.Periodic g1 L₂ := fun t => hper.2 (x₀ + α.1 * L₁ / 2) t
      change ∫ x₁ in (0 : ℝ)..L₂, g1 (x₁ + α.2 * L₂ / 2) = ∫ x₁ in (0 : ℝ)..L₂, g1 x₁
      rw [intervalIntegral.integral_comp_add_right g1 (α.2 * L₂ / 2), zero_add]
      have h1 := hp1.intervalIntegral_add_eq (α.2 * L₂ / 2) 0
      rw [show α.2 * L₂ / 2 + L₂ = L₂ + α.2 * L₂ / 2 by ring, zero_add] at h1
      exact h1
    simp_rw [hshift1]
    let g0 : ℝ → ℂ := fun t =>
      ∫ x₁ in (0 : ℝ)..L₂, conj (landauQ2ModeRect L₁ L₂ j (t, x₁)) * landauQ2ModeRect L₁ L₂ l (t, x₁)
    have hp0 : Function.Periodic g0 L₁ := fun t =>
      intervalIntegral.integral_congr fun x₁ _ => hper.1 t x₁
    change ∫ x₀ in (0 : ℝ)..L₁, g0 (x₀ + α.1 * L₁ / 2) = if j = l then 1 else 0
    rw [intervalIntegral.integral_comp_add_right g0 (α.1 * L₁ / 2), zero_add]
    have h0 := hp0.intervalIntegral_add_eq (α.1 * L₁ / 2) 0
    rw [show α.1 * L₁ / 2 + L₁ = L₁ + α.1 * L₁ / 2 by ring, zero_add] at h0
    rw [h0]
    exact landauQ2ModeRect_orthonormal_L2 hL₁ hL₂ j l
  have hnorm : ∀ j : Fin 2,
      ∫ x in torusRect L₁ L₂,
        ‖landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)‖ ^ 2 = 1 := fun j => by
    have hc := hint_inner j j
    rw [if_pos rfl] at hc
    have hpt : ∀ x : ℝ × ℝ,
        conj (landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)) *
          landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2) =
        ((‖landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hpt] at hc
    have hioR : IntegrableOn (fun x : ℝ × ℝ =>
        ‖landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)‖ ^ 2)
        (torusRect L₁ L₂) volume :=
      ((((continuous_landauQ2ModeRect hL₁ hL₂ j).comp
        ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))).norm).pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hioR
    change ∫ x in torusRect L₁ L₂,
        Complex.ofRealCLM (‖landauQ2ModeRect L₁ L₂ j (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)‖ ^ 2) =
      (1 : ℂ) at hc
    rw [hcomm] at hc
    exact Complex.ofReal_injective hc
  refine ⟨hnorm ⟨0, by decide⟩, hnorm ⟨1, by decide⟩, ?_⟩
  have h01 := hint_inner ⟨0, by decide⟩ ⟨1, by decide⟩
  rw [if_neg (by decide)] at h01
  exact h01

/-! ### 2. Slater Determinant Double-Integral Normalization, Pauli Exclusion & Positivity -/

/-- **Exact `L²(T²(L₁, L₂))` Double-Integral Normalization `= 2` for EVERY `L₁, L₂ > 0`:** -/
theorem setIntegral_slaterDet2Avg_landauQ2HolRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂,
      slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y) = 2 := by
  have hc0 : Continuous (Function.uncurry (landauQ2HolModeRect0 L₁ L₂)) :=
    (continuous_landauQ2ModeRect0 hL₁ hL₂).comp
      ((continuous_snd.fst.add ((continuous_fst.fst.mul continuous_const).div_const 2)).prodMk
        (continuous_snd.snd.add ((continuous_fst.snd.mul continuous_const).div_const 2)))
  have hc1 : Continuous (Function.uncurry (landauQ2HolModeRect1 L₁ L₂)) :=
    (continuous_landauQ2ModeRect1 hL₁ hL₂).comp
      ((continuous_snd.fst.add ((continuous_fst.fst.mul continuous_const).div_const 2)).prodMk
        (continuous_snd.snd.add ((continuous_fst.snd.mul continuous_const).div_const 2)))
  exact setIntegral_slaterDet2Avg_orthonormal hc0 hc1
    (fun α _ => (landauQ2HolModesRect_orthonormal_L2 hL₁ hL₂ α).1)
    (fun α _ => (landauQ2HolModesRect_orthonormal_L2 hL₁ hL₂ α).2.1)
    (fun α _ => (landauQ2HolModesRect_orthonormal_L2 hL₁ hL₂ α).2.2)

/-- Exact Pauli exclusion at coincidence `x = y` for every `L₁, L₂ > 0`. -/
theorem slaterDet2Avg_landauQ2HolRect_self (L₁ L₂ : ℝ) (x : ℝ × ℝ) :
    slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x x = 0 :=
  slaterDet2Avg_self _ _ x

/-- Strict positivity of the unaveraged `Q = +2` rectangular-torus Slater determinant at separated
points `(0, 0)` and `(0, L₂ / 2)` for every `L₁, L₂ > 0`. -/
theorem slaterDet2_landauQ2Rect_separated_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    0 < slaterDet2 (landauQ2ModeRect0 L₁ L₂) (landauQ2ModeRect1 L₁ L₂) (0, 0) (0, L₂ / 2) := by
  have hpos0 : ∀ j : Fin 2, 0 < (landauQ2ModeRect L₁ L₂ j (0, 0)).re := fun j => by
    have hterm : ∀ k : ℤ, landauQ2ModeRectTerm L₁ L₂ j k (0, 0) =
        ((landauQ2NormRect L₁ L₂ *
          Real.exp (-2 * Real.pi / (L₁ * L₂) * (((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) : ℝ) : ℂ) := fun k => by
      unfold landauQ2ModeRectTerm; simp
    have hsumR : Summable (fun k : ℤ => landauQ2NormRect L₁ L₂ *
        Real.exp (-2 * Real.pi / (L₁ * L₂) * (((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2)) :=
      ((summable_landauQ2ModeRectTerm hL₁ hL₂ j (0, 0)).norm).congr fun k => by
        rw [norm_landauQ2ModeRectTerm hL₁ hL₂ j k (0, 0)]; simp
    have heq : landauQ2ModeRect L₁ L₂ j (0, 0) =
        ((∑' k : ℤ, landauQ2NormRect L₁ L₂ *
          Real.exp (-2 * Real.pi / (L₁ * L₂) * (((k : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) : ℝ) : ℂ) := by
      unfold landauQ2ModeRect; simp_rw [hterm]; exact (Complex.ofReal_tsum _).symm
    rw [heq, Complex.ofReal_re]
    have h0 : 0 < landauQ2NormRect L₁ L₂ *
        Real.exp (-2 * Real.pi / (L₁ * L₂) * ((((0 : ℤ) : ℝ) + (j.1 : ℝ) / 2) * L₁) ^ 2) :=
      mul_pos (landauQ2NormRect_pos hL₁ hL₂) (Real.exp_pos _)
    exact lt_of_lt_of_le h0 (hsumR.le_tsum (0 : ℤ) fun k _ =>
      mul_nonneg (landauQ2NormRect_pos hL₁ hL₂).le (Real.exp_pos _).le)
  have hhalf0 : landauQ2ModeRect0 L₁ L₂ (0, L₂ / 2) = landauQ2ModeRect0 L₁ L₂ (0, 0) := by
    unfold landauQ2ModeRect0 landauQ2ModeRect
    refine tsum_congr fun k => ?_
    unfold landauQ2ModeRectTerm
    simp only [Nat.cast_zero, add_zero, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have harg : -Complex.I * ((2 * Real.pi * (2 * (k : ℝ)) * (L₂ / 2) / L₂ : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hL₂.ne']
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hhalf1 : landauQ2ModeRect1 L₁ L₂ (0, L₂ / 2) = -landauQ2ModeRect1 L₁ L₂ (0, 0) := by
    unfold landauQ2ModeRect1 landauQ2ModeRect
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    unfold landauQ2ModeRectTerm
    simp only [Nat.cast_one, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have harg : -Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + 1) * (L₂ / 2) / L₂ : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) := by
      push_cast; field_simp [hL₂.ne']; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_neg (Real.pi * Complex.I), Complex.exp_pi_mul_I]; ring
  rw [slaterDet2_pos_iff, hhalf0, hhalf1]
  intro heq
  have hprod : landauQ2ModeRect0 L₁ L₂ (0, 0) * landauQ2ModeRect1 L₁ L₂ (0, 0) = 0 := by
    linear_combination -heq / 2
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact (hpos0 ⟨0, by decide⟩).ne' (by simp [landauQ2ModeRect0] at h0; simp [h0])
  · exact (hpos0 ⟨1, by decide⟩).ne' (by simp [landauQ2ModeRect1] at h1; simp [h1])

/-- **Strict Positivity of the Flat-Holonomy-Averaged `Q = +2` Rectangular-Torus Slater Determinant
at `(0, 0)` vs `(0, L₂ / 2)` for EVERY `L₁, L₂ > 0`:** -/
theorem slaterDet2Avg_landauQ2HolRect_separated_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    0 < slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) (0, 0) (0, L₂ / 2) := by
  let g : ℝ × ℝ → ℝ := fun α =>
    slaterDet2 (landauQ2HolModeRect0 L₁ L₂ α) (landauQ2HolModeRect1 L₁ L₂ α) (0, 0) (0, L₂ / 2)
  have hg_cont : Continuous g := by
    unfold g slaterDet2 landauQ2HolModeRect0 landauQ2HolModeRect1
    have hc : ∀ x : ℝ × ℝ, Continuous (fun α : ℝ × ℝ => (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)) := fun x =>
      (continuous_const.add ((continuous_fst.mul continuous_const).div_const 2)).prodMk
        (continuous_const.add ((continuous_snd.mul continuous_const).div_const 2))
    exact (((((continuous_landauQ2ModeRect0 hL₁ hL₂).comp (hc (0, 0))).mul
      ((continuous_landauQ2ModeRect1 hL₁ hL₂).comp (hc (0, L₂ / 2)))).sub
      (((continuous_landauQ2ModeRect0 hL₁ hL₂).comp (hc (0, L₂ / 2))).mul
      ((continuous_landauQ2ModeRect1 hL₁ hL₂).comp (hc (0, 0))))).norm).pow 2
  have hg0 : 0 < g (0, 0) := by
    have h0eq : g (0, 0) = slaterDet2 (landauQ2ModeRect0 L₁ L₂) (landauQ2ModeRect1 L₁ L₂) (0, 0) (0, L₂ / 2) := by
      unfold g slaterDet2 landauQ2HolModeRect0 landauQ2HolModeRect1; simp
    rw [h0eq]; exact slaterDet2_landauQ2Rect_separated_pos hL₁ hL₂
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := (0, 0))) (g (0, 0) / 2) (by linarith)
  set δ : ℝ := min 1 (r / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  let B : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) δ
  have hB_sub : B ⊆ unitSquare := Set.prod_mono (Set.Icc_subset_Icc_right (min_le_left _ _))
    (Set.Icc_subset_Icc_right (min_le_left _ _))
  have hB_lb : ∀ α ∈ B, g (0, 0) / 2 ≤ g α := fun α hα => by
    have hd : dist α (0, 0) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hα.1.1, abs_of_nonneg hα.2.1]
      exact max_lt (lt_of_le_of_lt (hα.1.2.trans (min_le_right _ _)) (by linarith))
        (lt_of_le_of_lt (hα.2.2.trans (min_le_right _ _)) (by linarith))
    have hval := hball hd
    rw [Real.dist_eq] at hval; linarith [(abs_lt.mp hval).1]
  have hintU : IntegrableOn g unitSquare volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hvolB : volume.real B = δ ^ 2 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, sq]
  have hposB : 0 < ∫ _ in B, g (0, 0) / 2 := by
    rw [setIntegral_const, smul_eq_mul, hvolB]; positivity
  have hle1 : (∫ _ in B, g (0, 0) / 2) ≤ ∫ α in B, g α :=
    setIntegral_mono_on (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
      (hintU.mono_set hB_sub) (measurableSet_Icc.prod measurableSet_Icc) hB_lb
  have hle2 : (∫ α in B, g α) ≤ ∫ α in unitSquare, g α :=
    setIntegral_mono_set hintU (Eventually.of_forall fun α => slaterDet2_nonneg _ _ _ _)
      (Eventually.of_forall hB_sub)
  exact lt_of_lt_of_le hposB (hle1.trans hle2)

/-! ### 3. Instantiation of `qed2ChiralTwoPtPlus` for ALL `L₁, L₂ > 0` -/

/-- **Instantiation of `qed2ChiralTwoPtPlus` on the Physical `Q = +2` Continuum Landau Zero Modes
for EVERY Rectangular Torus `T²(L₁, L₂)` (`L₁, L₂ > 0`):**
establishes double-integral normalization `= 2`, Pauli exclusion at coincidence `x = y`, the exact
`e^{2iθ}` phase law, strict positivity of the two-point amplitude at `(0, 0)` vs `(0, L₂ / 2)`,
and strict `θ = π/2` vs `θ = 0` separation on every rectangular torus `T²(L₁, L₂)`. -/
theorem qed2ChiralTwoPtPlus_landauQ2HolRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) (x y : ℝ × ℝ) :
    (∫ u in torusRect L₁ L₂, ∫ v in torusRect L₁ L₂,
      slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) u v) = 2 ∧
    qed2ChiralTwoPtPlus L₁ L₂ e θ (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x x = 0 ∧
    qed2ChiralTwoPtPlus L₁ L₂ e θ (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y =
      Complex.exp (2 * Complex.I * (θ : ℂ)) *
        (chiralTwoPtDensity L₁ L₂ e (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y : ℂ) ∧
    0 < chiralTwoPtDensity L₁ L₂ e (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂)
      (0, 0) (0, L₂ / 2) ∧
    qed2ChiralTwoPtPlus L₁ L₂ e (Real.pi / 2) (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂)
      (0, 0) (0, L₂ / 2) ≠
    qed2ChiralTwoPtPlus L₁ L₂ e 0 (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂)
      (0, 0) (0, L₂ / 2) := by
  have hbase := massless_qed2_chiral_condensate_theta hL₁ hL₂ e θ
    (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y
  have hsep := massless_qed2_chiral_condensate_theta hL₁ hL₂ e θ
    (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) (0, 0) (0, L₂ / 2)
  have hpos_slater := slaterDet2Avg_landauQ2HolRect_separated_pos hL₁ hL₂
  exact ⟨setIntegral_slaterDet2Avg_landauQ2HolRect hL₁ hL₂,
    hbase.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.1,
    chiralTwoPtDensity_pos_of_slater_pos hL₁ hL₂ e hpos_slater,
    hsep.2.2.2.2.2.2.2.2.2.2.2 hpos_slater⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
