/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Real Orthonormal Fourier Basis on the 2-Torus `T²` and Massive Laplacian Eigenfunctions

Constructs the real trigonometric orthonormal Fourier basis `fourierBasis2D` on the unit square
`unitSquare = [0, 1]²` representing `T² = ℝ² / ℤ²`, indexed by `k ∈ ℤ × ℤ`:

1. **Positive half-lattice pairing (`isPosMode2D`):** partitions `(ℤ × ℤ) \ {(0, 0)}` into opposite
   pairs `{k, -k}`, pairing `√2 cos(2π k·x)` with `√2 sin(2π k·x)` and setting `e_{(0,0)}(x) = 1`.
2. **Pointwise bounds and pairing identities:** proves `|e_k(x)| ≤ √2`,
   `e_k(x) e_k(y) + e_{-k}(x) e_{-k}(y) = cos(2π k·(x - y)) + cos(2π (-k)·(x - y))`, and
   `e_k(x)² + e_{-k}(x)² = 2`.
3. **`L²([0, 1]²)` orthonormality and complex exponential orthogonality:** proves
   `∫_{[0,1]²} e_k(x) e_l(x) dx = δ_{kl}` and `∫_{[0,1]²} exp(2π i k·x) dx = δ_{k, 0}`.
4. **Massive Laplacian eigenfunctions:** defines `gffEig m k = (2π)² (k₁² + k₂²) + m²` and proves
   `(-Δ + m²) e_k = gffEig m k • e_k`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Topology

noncomputable section

/-- The unit square `[0, 1]² ⊆ ℝ²` representing a fundamental domain of `T² = ℝ² / ℤ²`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

theorem volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

instance instIsProbabilityMeasure_unitSquare :
    IsProbabilityMeasure ((volume : Measure (ℝ × ℝ)).restrict unitSquare) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_unitSquare]

/-- Strict lexicographic positive half-lattice partitioning `(ℤ × ℤ) \ {(0, 0)}` into `{k, -k}`. -/
def isPosMode2D (k : ℤ × ℤ) : Prop := 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)

instance : DecidablePred isPosMode2D := fun _ => inferInstanceAs (Decidable (_ ∨ _))

theorem isPosMode2D_trichotomy (k : ℤ × ℤ) :
    (k = (0, 0) ∧ ¬ isPosMode2D k ∧ ¬ isPosMode2D (-k)) ∨
    (isPosMode2D k ∧ ¬ isPosMode2D (-k)) ∨
    (¬ isPosMode2D k ∧ isPosMode2D (-k)) := by
  rcases k with ⟨a, b⟩
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · right; right; exact ⟨by simp [isPosMode2D]; omega, by simp [isPosMode2D]; omega⟩
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · right; right; exact ⟨by simp [isPosMode2D]; omega, by simp [isPosMode2D]; omega⟩
    · left; simp [isPosMode2D]
    · right; left; exact ⟨by simp [isPosMode2D, hb], by simp [isPosMode2D]; omega⟩
  · right; left; exact ⟨by simp [isPosMode2D, ha], by simp [isPosMode2D]; omega⟩

private lemma add_ne_zero_of_isPosMode2D {k l : ℤ × ℤ}
    (hk : isPosMode2D k) (hl : isPosMode2D l) : k + l ≠ (0, 0) := by
  intro h
  have h1 : k.1 + l.1 = 0 := congrArg Prod.fst h
  have h2 : k.2 + l.2 = 0 := congrArg Prod.snd h
  rcases hk with hk1 | ⟨hk1, hk2⟩ <;> rcases hl with hl1 | ⟨hl1, hl2⟩ <;> omega

/-- Real orthonormal trigonometric Fourier basis `e_k(x)` on `[0, 1]²` indexed by `k ∈ ℤ × ℤ`. -/
def fourierBasis2D (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ :=
  if isPosMode2D k then
    Real.sqrt 2 * Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))
  else if isPosMode2D (-k) then
    Real.sqrt 2 * Real.sin (2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2))
  else 1

theorem continuous_fourierBasis2D (k : ℤ × ℤ) : Continuous (fourierBasis2D k) := by
  unfold fourierBasis2D
  split_ifs <;> fun_prop

theorem abs_fourierBasis2D_le (k : ℤ × ℤ) (x : ℝ × ℝ) :
    |fourierBasis2D k x| ≤ Real.sqrt 2 := by
  unfold fourierBasis2D
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  split_ifs
  · rw [abs_mul, abs_of_nonneg hsq]
    exact mul_le_of_le_one_right hsq (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_of_nonneg hsq]
    exact mul_le_of_le_one_right hsq (Real.abs_sin_le_one _)
  · rw [abs_one]
    exact Real.le_sqrt_of_sq_le (by norm_num)

/-- Exact opposite-mode pairing identity:
`e_k(x) e_k(y) + e_{-k}(x) e_{-k}(y) = cos(2π k·(x - y)) + cos(2π (-k)·(x - y))`. -/
theorem fourierBasis2D_pair_mul (k : ℤ × ℤ) (x y : ℝ × ℝ) :
    fourierBasis2D k x * fourierBasis2D k y +
      fourierBasis2D (-k) x * fourierBasis2D (-k) y =
      Real.cos (2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) +
        Real.cos (2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2))) := by
  have hcos_neg : ∀ θ : ℝ, Real.cos (-θ) = Real.cos θ := Real.cos_neg
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hneg_phase :
      2 * Real.pi * (((-k).1 : ℝ) * (x.1 - y.1) + ((-k).2 : ℝ) * (x.2 - y.2)) =
        -(2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
    simp [Prod.fst_neg, Prod.snd_neg]; ring
  rw [hneg_phase, hcos_neg]
  rcases isPosMode2D_trichotomy k with ⟨rfl, h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h0 : -((0, 0) : ℤ × ℤ) = (0, 0) := rfl
    simp [fourierBasis2D, h1, h0]
  · have hnn : - -k = k := neg_neg k
    simp only [fourierBasis2D, h1, h2, hnn, ↓reduceIte]
    have hsub := Real.cos_sub
      (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))
      (2 * Real.pi * ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2))
    have harg : 2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) -
        2 * Real.pi * ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2) =
        2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2)) := by ring
    rw [harg] at hsub
    linear_combination 2 * hsub.symm +
      (Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) *
        Real.cos (2 * Real.pi * ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2)) +
       Real.sin (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) *
        Real.sin (2 * Real.pi * ((k.1 : ℝ) * y.1 + (k.2 : ℝ) * y.2))) * hsq2
  · simp only [fourierBasis2D, h1, h2, ↓reduceIte]
    have hsub := Real.cos_sub
      (2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2))
      (2 * Real.pi * (((-k).1 : ℝ) * y.1 + ((-k).2 : ℝ) * y.2))
    have harg : 2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2) -
        2 * Real.pi * (((-k).1 : ℝ) * y.1 + ((-k).2 : ℝ) * y.2) =
        -(2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))) := by
      simp [Prod.fst_neg, Prod.snd_neg]; ring
    rw [harg, hcos_neg] at hsub
    linear_combination 2 * hsub.symm +
      (Real.sin (2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2)) *
        Real.sin (2 * Real.pi * (((-k).1 : ℝ) * y.1 + ((-k).2 : ℝ) * y.2)) +
       Real.cos (2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2)) *
        Real.cos (2 * Real.pi * (((-k).1 : ℝ) * y.1 + ((-k).2 : ℝ) * y.2))) * hsq2

theorem fourierBasis2D_pair_sq (k : ℤ × ℤ) (x : ℝ × ℝ) :
    (fourierBasis2D k x) ^ 2 + (fourierBasis2D (-k) x) ^ 2 = 2 := by
  have h := fourierBasis2D_pair_mul k x x
  simp only [sub_self, mul_zero, add_zero, Real.cos_zero] at h
  linarith [sq (fourierBasis2D k x), sq (fourierBasis2D (-k) x)]

/-- Iterated interval-integral reduction for integrals over `unitSquare = [0, 1]²`. -/
theorem integral_unitSquare_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : IntegrableOn f unitSquare volume) :
    ∫ x in unitSquare, f x = ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, f (x₁, x₂) := by
  have hprod : ∫ x in unitSquare, f x =
      ∫ x₁ in Set.Icc (0 : ℝ) 1, ∫ x₂ in Set.Icc (0 : ℝ) 1, f (x₁, x₂) := by
    rw [unitSquare, Measure.volume_eq_prod]
    exact setIntegral_prod f (by rwa [← Measure.volume_eq_prod])
  rw [hprod]
  simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

theorem integral_cos_two_pi_int (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * t) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    have hc : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.sin (2 * Real.pi * (n : ℝ) * t) / (2 * Real.pi * (n : ℝ)))
      (f' := fun t => Real.cos (2 * Real.pi * (n : ℝ) * t)) (a := 0) (b := 1)
      (fun t _ => by
        have h1 : HasDerivAt (fun s => 2 * Real.pi * (n : ℝ) * s) (2 * Real.pi * (n : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (n : ℝ))
        have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (n : ℝ) * t)).comp t h1
        simpa [mul_div_cancel_right₀ _ hc] using h2.div_const (2 * Real.pi * (n : ℝ)))
      ((by fun_prop : Continuous fun t => Real.cos (2 * Real.pi * (n : ℝ) * t)).intervalIntegrable _ _)
    have hsin : Real.sin (2 * Real.pi * (n : ℝ) * 1) = 0 := by
      rw [mul_one, show 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * n)
    rw [hftc, hsin]; simp

theorem integral_sin_two_pi_int (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (n : ℝ) * t) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hc : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -Real.cos (2 * Real.pi * (n : ℝ) * t) / (2 * Real.pi * (n : ℝ)))
      (f' := fun t => Real.sin (2 * Real.pi * (n : ℝ) * t)) (a := 0) (b := 1)
      (fun t _ => by
        have h1 : HasDerivAt (fun s => 2 * Real.pi * (n : ℝ) * s) (2 * Real.pi * (n : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (n : ℝ))
        have h2 := ((Real.hasDerivAt_cos (2 * Real.pi * (n : ℝ) * t)).comp t h1).neg
        simpa [neg_neg, mul_div_cancel_right₀ _ hc] using h2.div_const (2 * Real.pi * (n : ℝ)))
      ((by fun_prop : Continuous fun t => Real.sin (2 * Real.pi * (n : ℝ) * t)).intervalIntegrable _ _)
    have hcos : Real.cos (2 * Real.pi * (n : ℝ) * 1) = 1 := by
      rw [mul_one, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_int_mul_two_pi n
    rw [hftc, hcos]; simp

theorem integral_unitSquare_cos (k : ℤ × ℤ) :
    ∫ x in unitSquare, Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) =
      if k = (0, 0) then 1 else 0 := by
  have hint : IntegrableOn
      (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)))
      unitSquare volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint]
  have hinner : ∀ x₁ : ℝ,
      ∫ x₂ in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂)) =
        Real.cos (2 * Real.pi * (k.1 : ℝ) * x₁) * (if k.2 = 0 then 1 else 0) := by
    intro x₁
    have hadd : (fun x₂ : ℝ => Real.cos (2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂))) =
        fun x₂ => Real.cos (2 * Real.pi * (k.1 : ℝ) * x₁) * Real.cos (2 * Real.pi * (k.2 : ℝ) * x₂) -
          Real.sin (2 * Real.pi * (k.1 : ℝ) * x₁) * Real.sin (2 * Real.pi * (k.2 : ℝ) * x₂) := by
      ext x₂; rw [show 2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂) =
        2 * Real.pi * (k.1 : ℝ) * x₁ + 2 * Real.pi * (k.2 : ℝ) * x₂ by ring, Real.cos_add]
    rw [hadd, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_two_pi_int, integral_sin_two_pi_int, mul_zero, sub_zero]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_cos_two_pi_int]
  rcases k with ⟨a, b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem integral_unitSquare_sin (k : ℤ × ℤ) :
    ∫ x in unitSquare, Real.sin (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) = 0 := by
  have hint : IntegrableOn
      (fun x : ℝ × ℝ => Real.sin (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)))
      unitSquare volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_unitSquare_eq hint]
  have hinner : ∀ x₁ : ℝ,
      ∫ x₂ in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂)) =
        Real.sin (2 * Real.pi * (k.1 : ℝ) * x₁) * (if k.2 = 0 then 1 else 0) := by
    intro x₁
    have hadd : (fun x₂ : ℝ => Real.sin (2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂))) =
        fun x₂ => Real.sin (2 * Real.pi * (k.1 : ℝ) * x₁) * Real.cos (2 * Real.pi * (k.2 : ℝ) * x₂) +
          Real.cos (2 * Real.pi * (k.1 : ℝ) * x₁) * Real.sin (2 * Real.pi * (k.2 : ℝ) * x₂) := by
      ext x₂; rw [show 2 * Real.pi * ((k.1 : ℝ) * x₁ + (k.2 : ℝ) * x₂) =
        2 * Real.pi * (k.1 : ℝ) * x₁ + 2 * Real.pi * (k.2 : ℝ) * x₂ by ring, Real.sin_add]
    rw [hadd, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_two_pi_int, integral_sin_two_pi_int, mul_zero, add_zero]
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_sin_two_pi_int, zero_mul]

/-- Exact 2D complex exponential orthogonality on `unitSquare = [0, 1]²`. -/
theorem integral_unitSquare_cexp (k : ℤ × ℤ) :
    ∫ x in unitSquare,
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2)) =
      if k = (0, 0) then 1 else 0 := by
  have heq : (fun x : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2))) =
      fun x =>
        (Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) : ℂ) +
          (Real.sin (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) : ℂ) * Complex.I := by
    ext x
    rw [show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2) =
      ((2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hci : IntegrableOn
      (fun x : ℝ × ℝ => (Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) : ℂ))
      unitSquare volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hsi : IntegrableOn
      (fun x : ℝ × ℝ => (Real.sin (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) : ℂ) * Complex.I)
      unitSquare volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hcos : (∫ a in unitSquare, (Real.cos (2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2)) : ℂ)) =
      ((∫ a in unitSquare, Real.cos (2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2)) : ℝ) : ℂ) :=
    integral_ofReal
  have hsin : (∫ a in unitSquare, (Real.sin (2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2)) : ℂ)) =
      ((∫ a in unitSquare, Real.sin (2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [heq, integral_add hci hsi, integral_mul_const, hcos, hsin,
    integral_unitSquare_cos, integral_unitSquare_sin]
  split_ifs <;> simp

/-- Exact `L²([0, 1]²)` orthonormality of the real Fourier basis `fourierBasis2D`. -/
theorem integral_unitSquare_fourierBasis2D_mul (k l : ℤ × ℤ) :
    ∫ x in unitSquare, fourierBasis2D k x * fourierBasis2D l x = if k = l then 1 else 0 := by
  have hci : ∀ m : ℤ × ℤ, IntegrableOn
      (fun x : ℝ × ℝ => Real.cos (2 * Real.pi * ((m.1 : ℝ) * x.1 + (m.2 : ℝ) * x.2)))
      unitSquare volume := fun m =>
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hsi : ∀ m : ℤ × ℤ, IntegrableOn
      (fun x : ℝ × ℝ => Real.sin (2 * Real.pi * ((m.1 : ℝ) * x.1 + (m.2 : ℝ) * x.2)))
      unitSquare volume := fun m =>
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have h0 : ((0 : ℤ × ℤ)) = (0, 0) := rfl
  have hcc : ∀ a b : ℤ × ℤ, isPosMode2D a → isPosMode2D b →
      ∫ x in unitSquare,
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2))) =
        if a = b then 1 else 0 := by
    intro a b ha hb
    have heq : (fun x : ℝ × ℝ =>
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2)))) =
        fun x => Real.cos (2 * Real.pi * (((a - b).1 : ℝ) * x.1 + ((a - b).2 : ℝ) * x.2)) +
          Real.cos (2 * Real.pi * (((a + b).1 : ℝ) * x.1 + ((a + b).2 : ℝ) * x.2)) := by
      ext x
      have h1 := Real.two_mul_cos_mul_cos
        (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))
        (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2))
      have hsub : 2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) -
          2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2) =
          2 * Real.pi * (((a - b).1 : ℝ) * x.1 + ((a - b).2 : ℝ) * x.2) := by
        simp [Prod.fst_sub, Prod.snd_sub]; ring
      have hadd : 2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) +
          2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2) =
          2 * Real.pi * (((a + b).1 : ℝ) * x.1 + ((a + b).2 : ℝ) * x.2) := by
        simp [Prod.fst_add, Prod.snd_add]; ring
      rw [hsub, hadd] at h1
      linear_combination h1 +
        Real.cos (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2)) *
        Real.cos (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2)) * hsq2
    rw [heq, integral_add (hci (a - b)) (hci (a + b)),
      integral_unitSquare_cos, integral_unitSquare_cos,
      if_neg (add_ne_zero_of_isPosMode2D ha hb), add_zero]
    by_cases hab : a = b
    · subst hab; simp [← h0]
    · simp [hab, ← h0, sub_eq_zero]
  have hss : ∀ a b : ℤ × ℤ, isPosMode2D a → isPosMode2D b →
      ∫ x in unitSquare,
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2))) =
        if a = b then 1 else 0 := by
    intro a b ha hb
    have heq : (fun x : ℝ × ℝ =>
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2)))) =
        fun x => Real.cos (2 * Real.pi * (((a - b).1 : ℝ) * x.1 + ((a - b).2 : ℝ) * x.2)) -
          Real.cos (2 * Real.pi * (((a + b).1 : ℝ) * x.1 + ((a + b).2 : ℝ) * x.2)) := by
      ext x
      have h1 := Real.two_mul_sin_mul_sin
        (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))
        (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2))
      have hsub : 2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) -
          2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2) =
          2 * Real.pi * (((a - b).1 : ℝ) * x.1 + ((a - b).2 : ℝ) * x.2) := by
        simp [Prod.fst_sub, Prod.snd_sub]; ring
      have hadd : 2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) +
          2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2) =
          2 * Real.pi * (((a + b).1 : ℝ) * x.1 + ((a + b).2 : ℝ) * x.2) := by
        simp [Prod.fst_add, Prod.snd_add]; ring
      rw [hsub, hadd] at h1
      linear_combination h1 +
        Real.sin (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2)) *
        Real.sin (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2)) * hsq2
    rw [heq, integral_sub (hci (a - b)) (hci (a + b)),
      integral_unitSquare_cos, integral_unitSquare_cos,
      if_neg (add_ne_zero_of_isPosMode2D ha hb), sub_zero]
    by_cases hab : a = b
    · subst hab; simp [← h0]
    · simp [hab, ← h0, sub_eq_zero]
  have hcs : ∀ a b : ℤ × ℤ,
      ∫ x in unitSquare,
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2))) = 0 := by
    intro a b
    have heq : (fun x : ℝ × ℝ =>
        (Real.sqrt 2 * Real.cos (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))) *
        (Real.sqrt 2 * Real.sin (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2)))) =
        fun x => Real.sin (2 * Real.pi * (((a + b).1 : ℝ) * x.1 + ((a + b).2 : ℝ) * x.2)) -
          Real.sin (2 * Real.pi * (((a - b).1 : ℝ) * x.1 + ((a - b).2 : ℝ) * x.2)) := by
      ext x
      have hs1 := Real.sin_add
        (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))
        (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2))
      have hs2 := Real.sin_sub
        (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2))
        (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2))
      have hsub : 2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) -
          2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2) =
          2 * Real.pi * (((a - b).1 : ℝ) * x.1 + ((a - b).2 : ℝ) * x.2) := by
        simp [Prod.fst_sub, Prod.snd_sub]; ring
      have hadd : 2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) +
          2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2) =
          2 * Real.pi * (((a + b).1 : ℝ) * x.1 + ((a + b).2 : ℝ) * x.2) := by
        simp [Prod.fst_add, Prod.snd_add]; ring
      rw [hadd] at hs1; rw [hsub] at hs2
      linear_combination hs2 - hs1 +
        Real.cos (2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2)) *
        Real.sin (2 * Real.pi * ((b.1 : ℝ) * x.1 + (b.2 : ℝ) * x.2)) * hsq2
    rw [heq, integral_sub (hsi (a + b)) (hsi (a - b)),
      integral_unitSquare_sin, integral_unitSquare_sin, sub_zero]
  rcases isPosMode2D_trichotomy k with ⟨rfl, hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
    rcases isPosMode2D_trichotomy l with ⟨rfl, hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
  · simp [fourierBasis2D, hk1, Measure.real_def]
  · have hne : (0, 0) ≠ l := fun h => by subst h; simp [isPosMode2D] at hl1
    simp only [fourierBasis2D, hk1, hk2, hl1, ↓reduceIte, one_mul, hne, integral_const_mul,
      integral_unitSquare_cos, if_neg hne.symm, mul_zero]
  · have hne : (0, 0) ≠ l := fun h => by subst h; simp [isPosMode2D] at hl2
    simp only [fourierBasis2D, hk1, hk2, hl1, hl2, ↓reduceIte, one_mul, hne, integral_const_mul,
      integral_unitSquare_sin, mul_zero]
  · have hne : k ≠ (0, 0) := fun h => by subst h; simp [isPosMode2D] at hk1
    simp only [fourierBasis2D, hk1, hl1, hl2, ↓reduceIte, mul_one, hne, integral_const_mul,
      integral_unitSquare_cos, mul_zero]
  · simp only [fourierBasis2D, hk1, hl1, ↓reduceIte]; exact hcc k l hk1 hl1
  · have hne : k ≠ l := fun h => by subst h; exact hl1 hk1
    simp only [fourierBasis2D, hk1, hl1, hl2, ↓reduceIte, hne]; exact hcs k (-l)
  · have hne : k ≠ (0, 0) := fun h => by subst h; simp [isPosMode2D] at hk2
    simp only [fourierBasis2D, hk1, hk2, hl1, hl2, ↓reduceIte, mul_one, hne, integral_const_mul,
      integral_unitSquare_sin, mul_zero]
  · have hne : k ≠ l := fun h => by subst h; exact hk1 hl1
    simp only [fourierBasis2D, hk1, hk2, hl1, ↓reduceIte, hne]
    simpa [mul_comm] using hcs l (-k)
  · simp only [fourierBasis2D, hk1, hk2, hl1, hl2, ↓reduceIte]
    rw [hss (-k) (-l) hk2 hl2]
    by_cases hkl : k = l <;> simp [hkl]

/-- Eigenvalue `(2π)² (k₁² + k₂²) + m²` of `-Δ + m²` on Fourier mode `k = (k₁, k₂) ∈ ℤ × ℤ`. -/
def gffEig (m : ℝ) (k : ℤ × ℤ) : ℝ :=
  (2 * Real.pi) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) + m ^ 2

theorem gffEig_pos {m : ℝ} (hm : 0 < m) (k : ℤ × ℤ) : 0 < gffEig m k := by
  unfold gffEig; positivity

theorem gffEig_neg (m : ℝ) (k : ℤ × ℤ) : gffEig m (-k) = gffEig m k := by
  unfold gffEig; simp [Prod.fst_neg, Prod.snd_neg]

private lemma deriv2_mul_cos (c a b t : ℝ) :
    deriv (fun u => deriv (fun s => c * Real.cos (a * s + b)) u) t =
      -(a ^ 2) * (c * Real.cos (a * t + b)) := by
  have h1 : ∀ u : ℝ, deriv (fun s => c * Real.cos (a * s + b)) u = -(c * a) * Real.sin (a * u + b) := by
    intro u
    have ha : HasDerivAt (fun s => a * s + b) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).add_const b
    have hc : HasDerivAt (fun s => c * Real.cos (a * s + b)) (c * (-Real.sin (a * u + b) * a)) u :=
      (ha.cos).const_mul c
    rw [hc.deriv]; ring
  simp_rw [h1]
  have ha : HasDerivAt (fun u => a * u + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hs : HasDerivAt (fun u => -(c * a) * Real.sin (a * u + b))
      (-(c * a) * (Real.cos (a * t + b) * a)) t :=
    (ha.sin).const_mul (-(c * a))
  rw [hs.deriv]; ring

private lemma deriv2_mul_sin (c a b t : ℝ) :
    deriv (fun u => deriv (fun s => c * Real.sin (a * s + b)) u) t =
      -(a ^ 2) * (c * Real.sin (a * t + b)) := by
  have h1 : ∀ u : ℝ, deriv (fun s => c * Real.sin (a * s + b)) u = (c * a) * Real.cos (a * u + b) := by
    intro u
    have ha : HasDerivAt (fun s => a * s + b) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).add_const b
    have hs : HasDerivAt (fun s => c * Real.sin (a * s + b)) (c * (Real.cos (a * u + b) * a)) u :=
      (ha.sin).const_mul c
    rw [hs.deriv]; ring
  simp_rw [h1]
  have ha : HasDerivAt (fun u => a * u + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hc : HasDerivAt (fun u => (c * a) * Real.cos (a * u + b))
      ((c * a) * (-Real.sin (a * t + b) * a)) t :=
    (ha.cos).const_mul (c * a)
  rw [hc.deriv]; ring

/-- Exact eigenfunction identity `(-Δ + m²) e_k = gffEig m k * e_k` on `ℝ²`. -/
theorem fourierBasis2D_eigenfunction (m : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    -(deriv (fun u => deriv (fun t => fourierBasis2D k (t, x.2)) u) x.1 +
      deriv (fun v => deriv (fun s => fourierBasis2D k (x.1, s)) v) x.2) +
      m ^ 2 * fourierBasis2D k x = gffEig m k * fourierBasis2D k x := by
  unfold fourierBasis2D gffEig
  rcases isPosMode2D_trichotomy k with ⟨rfl, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    have hx1 : (fun t => Real.sqrt 2 * Real.cos (2 * Real.pi * ((k.1 : ℝ) * t + (k.2 : ℝ) * x.2))) =
        fun t => Real.sqrt 2 * Real.cos ((2 * Real.pi * (k.1 : ℝ)) * t + 2 * Real.pi * (k.2 : ℝ) * x.2) :=
      funext fun t => by congr 2; ring
    have hx2 : (fun s => Real.sqrt 2 * Real.cos (2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * s))) =
        fun s => Real.sqrt 2 * Real.cos ((2 * Real.pi * (k.2 : ℝ)) * s + 2 * Real.pi * (k.1 : ℝ) * x.1) :=
      funext fun s => by congr 2; ring
    simp_rw [hx1, deriv2_mul_cos, hx2, deriv2_mul_cos]
    have ha1 : 2 * Real.pi * (k.1 : ℝ) * x.1 + 2 * Real.pi * (k.2 : ℝ) * x.2 =
        2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) := by ring
    have ha2 : 2 * Real.pi * (k.2 : ℝ) * x.2 + 2 * Real.pi * (k.1 : ℝ) * x.1 =
        2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) := by ring
    rw [ha1, ha2]; ring
  · simp only [h1, h2, ↓reduceIte]
    have hx1 : (fun t => Real.sqrt 2 * Real.sin (2 * Real.pi * (((-k).1 : ℝ) * t + ((-k).2 : ℝ) * x.2))) =
        fun t => Real.sqrt 2 * Real.sin ((2 * Real.pi * ((-k).1 : ℝ)) * t + 2 * Real.pi * ((-k).2 : ℝ) * x.2) :=
      funext fun t => by congr 2; ring
    have hx2 : (fun s => Real.sqrt 2 * Real.sin (2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * s))) =
        fun s => Real.sqrt 2 * Real.sin ((2 * Real.pi * ((-k).2 : ℝ)) * s + 2 * Real.pi * ((-k).1 : ℝ) * x.1) :=
      funext fun s => by congr 2; ring
    simp_rw [hx1, deriv2_mul_sin, hx2, deriv2_mul_sin]
    have ha1 : 2 * Real.pi * ((-k).1 : ℝ) * x.1 + 2 * Real.pi * ((-k).2 : ℝ) * x.2 =
        2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2) := by ring
    have ha2 : 2 * Real.pi * ((-k).2 : ℝ) * x.2 + 2 * Real.pi * ((-k).1 : ℝ) * x.1 =
        2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2) := by ring
    rw [ha1, ha2]; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

end

end EverythingIsALie.Bridge.Phi42D
