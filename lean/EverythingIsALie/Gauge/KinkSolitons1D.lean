/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# 1D Scalar BPS Kinks: Bogomolny Bound, Exact `φ⁴` and Sine-Gordon Solitons

First-principles formalization of one-dimensional scalar topological solitons on `ℝ`:

1. **General 1D Bogomolny bound:** For any superpotential `W : ℝ → ℝ` with potential
   `V(φ) = (1/2) (W'(φ))²`, pointwise bound `(1/2) (φ')² + (1/2) (W'(φ))² ≥ |W'(φ) φ'|` with
   exact saturation iff `φ' = ± W'(φ)`, Lebesgue integral bound `|W(φ_+) - W(φ_-)| ≤ E[φ]`,
   exact integrability and saturation on BPS solutions, and BPS ⇒ static Euler-Lagrange EOM.
2. **Exact `φ⁴` kink and anti-kink** (`λ > 0`, `v > 0`, center `x₀ : ℝ`): first-order BPS
   equations, second-order `φ⁴` EOM `φ'' = λ φ (φ² - v²)`, asymptotics `±v`, integrability,
   and exact Lebesgue mass `(4 / 3) v³ √(λ / 2)` independent of `x₀`.
3. **Exact Sine-Gordon kink and anti-kink** (`m > 0`, `x₀ : ℝ`): BPS equation
   `φ' = 2 m sin(φ / 2)`, second-order EOM `φ'' = m² sin φ`, asymptotics `0` and `2π`,
   integrability, and exact Lebesgue mass `8 m`.
-/

noncomputable section

namespace EverythingIsALie.Gauge.KinkSolitons1D

open scoped Topology
open MeasureTheory Real Filter Set

/-! ## Section 1: Hyperbolic & Improper-Integral Helpers -/

lemma one_sub_tanh_sq (u : ℝ) : 1 - (Real.tanh u) ^ 2 = 1 / (Real.cosh u) ^ 2 := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp [hc]
  linarith

/-- Derivative of `Real.tanh`: `d/du tanh(u) = 1 / cosh(u)²`. -/
theorem hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh u) ^ 2) u := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
    (Real.hasDerivAt_sinh u).fun_div (Real.hasDerivAt_cosh u) hc
  have heq : Real.tanh = fun t => Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  refine h.congr_deriv ?_
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp [hc]
  nlinarith [hcs]

lemma hasDerivAt_tanh_mul_sub (κ x₀ x : ℝ) :
    HasDerivAt (fun t => Real.tanh (κ * (t - x₀))) (κ / (Real.cosh (κ * (x - x₀))) ^ 2) x := by
  have hlin : HasDerivAt (fun t => κ * (t - x₀)) κ x := by
    simpa using ((hasDerivAt_id' x).sub_const x₀).const_mul κ
  have hc : HasDerivAt (Real.tanh ∘ fun t => κ * (t - x₀))
      ((1 / (Real.cosh (κ * (x - x₀))) ^ 2) * κ) x :=
    (hasDerivAt_tanh (κ * (x - x₀))).comp x hlin
  exact hc.congr_deriv (by ring)

lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 (1 : ℝ)) := by
  have hexp : Tendsto (fun u : ℝ => Real.exp (-(2 * u))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop zero_lt_two))
  have hrat : Tendsto (fun u : ℝ => (1 - Real.exp (-(2 * u))) / (1 + Real.exp (-(2 * u))))
      atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
    simpa [Pi.div_def] using h
  refine hrat.congr' (Filter.Eventually.of_forall fun u => ?_)
  have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hden : 1 + Real.exp (-(2 * u)) ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    show -(2 * u) = -u + -u by ring, Real.exp_add, Real.exp_neg]
  field_simp [he, hden]

lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1 : ℝ)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun u => by simp [Real.tanh_neg]

/-- A non-negative derivative `f` of an antiderivative `F` with finite limits at `±∞` is
Lebesgue integrable on `ℝ`, with exact integral `b - a`. -/
theorem integrable_and_integral_of_hasDerivAt_nonneg {F f : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x, HasDerivAt F (f x) x)
    (hnonneg : ∀ x, 0 ≤ f x)
    (hbot : Tendsto F atBot (𝓝 a))
    (htop : Tendsto F atTop (𝓝 b)) :
    Integrable f ∧ ∫ x : ℝ, f x = b - a := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hint_pos : IntegrableOn f (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
      (fun x _ => hderiv x) (fun x _ => hnonneg x) htop
  have hG_deriv : ∀ x, HasDerivAt (fun t => -F (-t)) (f (-x)) x := fun x => by
    have h1 : HasDerivAt (F ∘ Neg.neg) (f (-x) * (-1)) x :=
      (hderiv (-x)).comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun t => -(F (-t))) (-(f (-x) * (-1))) x := h1.fun_neg
    exact h2.congr_deriv (by ring)
  have hG_cont : Continuous (fun t => -F (-t)) := (hcont.comp continuous_neg).neg
  have hG_top : Tendsto (fun t => -F (-t)) atTop (𝓝 (-a)) :=
    (hbot.comp tendsto_neg_atTop_atBot).neg
  have hint_neg_pos : IntegrableOn (fun t => f (-t)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hG_cont.continuousWithinAt
      (fun x _ => hG_deriv x) (fun x _ => hnonneg (-x)) hG_top
  have hint_neg : IntegrableOn f (Iio 0) := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
    exact (hmp.integrableOn_comp_preimage hme).mp (by simpa [hpre, Function.comp_def] using hint_neg_pos)
  have hint_Iic : IntegrableOn f (Iic 0) := by
    rw [← Iio_union_right (a := (0 : ℝ))]
    exact hint_neg.union (integrableOn_singleton (f := f) (x := (0 : ℝ)) (hx := by simp))
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_pos
  exact ⟨hint, integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop⟩

/-! ## Section 2: General 1D Bogomolny Bound and BPS ⇒ Euler-Lagrange EOM -/

/-- Static 1D Bogomolny energy density `(1/2) (φ')² + (1/2) (W'(φ))²` for superpotential `W`. -/
def bogomolnyEnergyDensity (W φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv φ x) ^ 2 + (1 / 2 : ℝ) * (deriv W (φ x)) ^ 2

/-- Pointwise 1D Bogomolny inequality and exact saturation characterization. -/
theorem kink_bogomolny_pointwise (W φ : ℝ → ℝ) (x : ℝ) :
    |deriv W (φ x) * deriv φ x| ≤ bogomolnyEnergyDensity W φ x ∧
    (bogomolnyEnergyDensity W φ x = |deriv W (φ x) * deriv φ x| ↔
      deriv φ x = deriv W (φ x) ∨ deriv φ x = -deriv W (φ x)) := by
  unfold bogomolnyEnergyDensity
  set a := deriv φ x
  set b := deriv W (φ x)
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  · constructor
    · intro heq
      rcases le_or_gt 0 (b * a) with h | h
      · rw [abs_of_nonneg h] at heq
        left; nlinarith [sq_nonneg (a - b)]
      · rw [abs_of_neg h] at heq
        right; nlinarith [sq_nonneg (a + b)]
    · rintro (h | h)
      · rw [h, show b * b = b ^ 2 by ring, abs_of_nonneg (sq_nonneg b)]; ring
      · rw [h, show b * -b = -(b ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg b)]; ring

/-- Integral 1D Bogomolny bound `|W(φ_+) - W(φ_-)| ≤ ∫ E[φ] dx` on `ℝ`. -/
theorem kink_bogomolny_integral {W φ : ℝ → ℝ} {φMinus φPlus : ℝ}
    (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (hW : ∀ x, DifferentiableAt ℝ W (φ x))
    (hbot : Tendsto (W ∘ φ) atBot (𝓝 (W φMinus)))
    (htop : Tendsto (W ∘ φ) atTop (𝓝 (W φPlus)))
    (hIntE : Integrable (bogomolnyEnergyDensity W φ)) :
    |W φPlus - W φMinus| ≤ ∫ x : ℝ, bogomolnyEnergyDensity W φ x := by
  have hderiv : ∀ x, HasDerivAt (W ∘ φ) (deriv W (φ x) * deriv φ x) x := fun x =>
    (hW x).hasDerivAt.comp x (hφ x).hasDerivAt
  have hmeas : AEStronglyMeasurable (fun x => deriv W (φ x) * deriv φ x) volume := by
    have heq : (fun x => deriv W (φ x) * deriv φ x) = deriv (W ∘ φ) :=
      funext fun x => (hderiv x).deriv.symm
    rw [heq]
    exact (measurable_deriv (W ∘ φ)).aestronglyMeasurable
  have hIntTop : Integrable (fun x => deriv W (φ x) * deriv φ x) :=
    hIntE.mono' hmeas (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using (kink_bogomolny_pointwise W φ x).1)
  have hFTC : ∫ x : ℝ, deriv W (φ x) * deriv φ x = W φPlus - W φMinus :=
    integral_of_hasDerivAt_of_tendsto hderiv hIntTop hbot htop
  rw [← hFTC]
  calc |∫ x : ℝ, deriv W (φ x) * deriv φ x|
      ≤ ∫ x : ℝ, |deriv W (φ x) * deriv φ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, bogomolnyEnergyDensity W φ x :=
        integral_mono hIntTop.abs hIntE (fun x => (kink_bogomolny_pointwise W φ x).1)

/-- Exact integrability and Bogomolny saturation for any first-order BPS (`s = 1`) or
anti-BPS (`s = -1`) kink solution. -/
theorem kink_bogomolny_bps_exact {W φ : ℝ → ℝ} {φMinus φPlus s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hφ : ∀ x, HasDerivAt φ (s * deriv W (φ x)) x)
    (hW : ∀ x, DifferentiableAt ℝ W (φ x))
    (hbot : Tendsto (W ∘ φ) atBot (𝓝 (W φMinus)))
    (htop : Tendsto (W ∘ φ) atTop (𝓝 (W φPlus))) :
    Integrable (bogomolnyEnergyDensity W φ) ∧
    ∫ x : ℝ, bogomolnyEnergyDensity W φ x = s * (W φPlus - W φMinus) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hEd : ∀ x, bogomolnyEnergyDensity W φ x = (deriv W (φ x)) ^ 2 := fun x => by
    unfold bogomolnyEnergyDensity
    rw [(hφ x).deriv]
    calc (1 / 2 : ℝ) * (s * deriv W (φ x)) ^ 2 + (1 / 2 : ℝ) * (deriv W (φ x)) ^ 2
        = (1 / 2 : ℝ) * (s ^ 2 + 1) * (deriv W (φ x)) ^ 2 := by ring
      _ = (deriv W (φ x)) ^ 2 := by rw [hs2]; ring
  have hF : ∀ x, HasDerivAt (fun t => s * W (φ t)) (bogomolnyEnergyDensity W φ x) x := fun x => by
    have h1 := ((hW x).hasDerivAt.comp x (hφ x)).const_mul s
    refine h1.congr_deriv ?_
    rw [hEd x]
    calc s * (deriv W (φ x) * (s * deriv W (φ x))) = s ^ 2 * (deriv W (φ x)) ^ 2 := by ring
      _ = (deriv W (φ x)) ^ 2 := by rw [hs2, one_mul]
  have hnonneg : ∀ x, 0 ≤ bogomolnyEnergyDensity W φ x := fun x => by
    rw [hEd x]; exact sq_nonneg _
  have hres := integrable_and_integral_of_hasDerivAt_nonneg hF hnonneg
    (hbot.const_mul s) (htop.const_mul s)
  exact ⟨hres.1, by rw [hres.2]; ring⟩

/-- Any first-order BPS (`s = 1`) or anti-BPS (`s = -1`) kink solves the second-order static
Euler-Lagrange equation `φ''(x) = V'(φ(x)) = W'(φ(x)) W''(φ(x))`. -/
theorem bps_implies_euler_lagrange {W W' W'' φ : ℝ → ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hW : ∀ y, HasDerivAt W (W' y) y)
    (hW' : ∀ y, HasDerivAt W' (W'' y) y)
    (hbps : ∀ x, HasDerivAt φ (s * deriv W (φ x)) x) :
    ∀ x, HasDerivAt (deriv φ) (deriv (fun y => (1 / 2 : ℝ) * (deriv W y) ^ 2) (φ x)) x := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hW_eq : deriv W = W' := funext fun y => (hW y).deriv
  have hderivφ : deriv φ = fun t => s * W' (φ t) :=
    funext fun t => by rw [(hbps t).deriv, hW_eq]
  intro x
  have hV : HasDerivAt (fun y => (1 / 2 : ℝ) * (W' y) ^ 2) (W' (φ x) * W'' (φ x)) (φ x) := by
    have hsq := ((hW' (φ x)).pow 2).const_mul (1 / 2 : ℝ)
    refine hsq.congr_deriv ?_; norm_num; ring
  rw [hderivφ, hW_eq, hV.deriv]
  have hbps' : HasDerivAt φ (s * W' (φ x)) x := by simpa [hW_eq] using hbps x
  have h2 := ((hW' (φ x)).comp x hbps').const_mul s
  refine h2.congr_deriv ?_
  calc s * (W'' (φ x) * (s * W' (φ x))) = s ^ 2 * (W' (φ x) * W'' (φ x)) := by ring
    _ = W' (φ x) * W'' (φ x) := by rw [hs2, one_mul]

/-! ## Section 3: Exact `φ⁴` Kink and Anti-Kink -/

/-- Inverse kink half-width `κ = v √(λ / 2)` for the `φ⁴` double-well potential. -/
def phi4Kappa (lam v : ℝ) : ℝ := v * Real.sqrt (lam / 2)

lemma phi4Kappa_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) : 0 < phi4Kappa lam v :=
  mul_pos hv (Real.sqrt_pos.mpr (half_pos hlam))

lemma phi4Kappa_sq {lam v : ℝ} (hlam : 0 < lam) :
    (phi4Kappa lam v) ^ 2 = (lam / 2) * v ^ 2 := by
  unfold phi4Kappa
  rw [mul_pow, Real.sq_sqrt (le_of_lt (half_pos hlam))]; ring

/-- Double-well `φ⁴` potential `V(φ) = (λ / 4) (φ² - v²)²`. -/
def phi4Potential (lam v φ : ℝ) : ℝ := (lam / 4) * (φ ^ 2 - v ^ 2) ^ 2

/-- Superpotential `W(φ) = √(λ / 2) (v² φ - φ³ / 3)` generating `phi4Potential`. -/
def phi4Superpotential (lam v φ : ℝ) : ℝ :=
  Real.sqrt (lam / 2) * (v ^ 2 * φ - φ ^ 3 / 3)

/-- Static energy density `(1/2) (φ')² + (λ / 4) (φ² - v²)²` of a 1D `φ⁴` field. -/
def phi4EnergyDensity (lam v : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv φ x) ^ 2 + phi4Potential lam v (φ x)

/-- Exact `φ⁴` kink profile `φ_K(x) = v tanh(κ (x - x₀))`. -/
def phi4Kink (lam v x₀ x : ℝ) : ℝ := v * Real.tanh (phi4Kappa lam v * (x - x₀))

/-- Exact `φ⁴` anti-kink profile `φ_AK(x) = -v tanh(κ (x - x₀))`. -/
def phi4AntiKink (lam v x₀ x : ℝ) : ℝ := -phi4Kink lam v x₀ x

lemma hasDerivAt_phi4Superpotential (lam v y : ℝ) :
    HasDerivAt (phi4Superpotential lam v) (Real.sqrt (lam / 2) * (v ^ 2 - y ^ 2)) y := by
  unfold phi4Superpotential
  have h1 : HasDerivAt (fun t => v ^ 2 * t) (v ^ 2) y := by
    simpa using (hasDerivAt_id' y).const_mul (v ^ 2)
  have h2 : HasDerivAt (fun t => t ^ 3 / 3) (y ^ 2) y := by
    refine ((hasDerivAt_pow 3 y).div_const 3).congr_deriv ?_; norm_num
  exact (h1.sub h2).const_mul (Real.sqrt (lam / 2))

lemma phi4EnergyDensity_eq_bogomolny {lam v : ℝ} (hlam : 0 < lam) (φ : ℝ → ℝ) (x : ℝ) :
    phi4EnergyDensity lam v φ x = bogomolnyEnergyDensity (phi4Superpotential lam v) φ x := by
  unfold phi4EnergyDensity phi4Potential bogomolnyEnergyDensity
  rw [(hasDerivAt_phi4Superpotential lam v (φ x)).deriv, mul_pow,
    Real.sq_sqrt (le_of_lt (half_pos hlam))]
  ring

/-- Exact first-order BPS equation `φ_K'(x) = √(λ / 2) (v² - φ_K(x)²)` for the `φ⁴` kink. -/
theorem hasDerivAt_phi4Kink (lam v x₀ x : ℝ) :
    HasDerivAt (phi4Kink lam v x₀)
      (Real.sqrt (lam / 2) * (v ^ 2 - (phi4Kink lam v x₀ x) ^ 2)) x := by
  unfold phi4Kink
  refine ((hasDerivAt_tanh_mul_sub (phi4Kappa lam v) x₀ x).const_mul v).congr_deriv ?_
  have h1 := one_sub_tanh_sq (phi4Kappa lam v * (x - x₀))
  have hc : Real.cosh (phi4Kappa lam v * (x - x₀)) ≠ 0 := (Real.cosh_pos _).ne'
  calc v * (phi4Kappa lam v / Real.cosh (phi4Kappa lam v * (x - x₀)) ^ 2)
      = v * phi4Kappa lam v * (1 / Real.cosh (phi4Kappa lam v * (x - x₀)) ^ 2) := by ring
    _ = v * phi4Kappa lam v * (1 - Real.tanh (phi4Kappa lam v * (x - x₀)) ^ 2) := by rw [← h1]
    _ = Real.sqrt (lam / 2) * (v ^ 2 - (v * Real.tanh (phi4Kappa lam v * (x - x₀))) ^ 2) := by
        unfold phi4Kappa; ring

/-- Exact first-order anti-BPS equation `φ_AK'(x) = -√(λ / 2) (v² - φ_AK(x)²)` for the `φ⁴` anti-kink. -/
theorem hasDerivAt_phi4AntiKink (lam v x₀ x : ℝ) :
    HasDerivAt (phi4AntiKink lam v x₀)
      (-(Real.sqrt (lam / 2) * (v ^ 2 - (phi4AntiKink lam v x₀ x) ^ 2))) x := by
  unfold phi4AntiKink
  refine (hasDerivAt_phi4Kink lam v x₀ x).fun_neg.congr_deriv ?_; ring

/-- Exact second-order static `φ⁴` Euler-Lagrange equation `φ'' = λ φ (φ² - v²)` for the kink. -/
theorem phi4Kink_eom {lam v : ℝ} (hlam : 0 < lam) (x₀ x : ℝ) :
    deriv (deriv (phi4Kink lam v x₀)) x =
      lam * phi4Kink lam v x₀ x * ((phi4Kink lam v x₀ x) ^ 2 - v ^ 2) := by
  have hW' : ∀ y, HasDerivAt (fun t => Real.sqrt (lam / 2) * (v ^ 2 - t ^ 2))
      (Real.sqrt (lam / 2) * (-(2 * y))) y := fun y => by
    have h := (hasDerivAt_pow 2 y).const_sub (v ^ 2)
    refine (h.const_mul (Real.sqrt (lam / 2))).congr_deriv ?_; norm_num
  have hbps : ∀ t, HasDerivAt (phi4Kink lam v x₀)
      (1 * deriv (phi4Superpotential lam v) (phi4Kink lam v x₀ t)) t := fun t => by
    rw [one_mul, (hasDerivAt_phi4Superpotential lam v _).deriv]
    exact hasDerivAt_phi4Kink lam v x₀ t
  have h2 := bps_implies_euler_lagrange (Or.inl rfl) (hasDerivAt_phi4Superpotential lam v) hW' hbps x
  have hWeq : deriv (phi4Superpotential lam v) = fun t => Real.sqrt (lam / 2) * (v ^ 2 - t ^ 2) :=
    funext fun t => (hasDerivAt_phi4Superpotential lam v t).deriv
  have hV : HasDerivAt (fun y => (1 / 2 : ℝ) * (deriv (phi4Superpotential lam v) y) ^ 2)
      (lam * phi4Kink lam v x₀ x * ((phi4Kink lam v x₀ x) ^ 2 - v ^ 2)) (phi4Kink lam v x₀ x) := by
    rw [hWeq]
    have h := ((hW' (phi4Kink lam v x₀ x)).pow 2).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    have hsq : Real.sqrt (lam / 2) ^ 2 = lam / 2 := Real.sq_sqrt (le_of_lt (half_pos hlam))
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    calc (1 / 2 : ℝ) * (2 * (Real.sqrt (lam / 2) * (v ^ 2 - phi4Kink lam v x₀ x ^ 2)) *
          (Real.sqrt (lam / 2) * -(2 * phi4Kink lam v x₀ x)))
        = -2 * (Real.sqrt (lam / 2) ^ 2) * phi4Kink lam v x₀ x * (v ^ 2 - phi4Kink lam v x₀ x ^ 2) := by ring
      _ = lam * phi4Kink lam v x₀ x * (phi4Kink lam v x₀ x ^ 2 - v ^ 2) := by rw [hsq]; ring
  rw [h2.deriv, hV.deriv]

/-- Asymptotic vacua `φ_K(x) → ±v` as `x → ±∞` for the `φ⁴` kink. -/
theorem phi4Kink_asymptotics {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    Tendsto (phi4Kink lam v x₀) atBot (𝓝 (-v)) ∧ Tendsto (phi4Kink lam v x₀) atTop (𝓝 v) := by
  have hκ : 0 < phi4Kappa lam v := phi4Kappa_pos hlam hv
  have htop_lin : Tendsto (fun x : ℝ => phi4Kappa lam v * (x - x₀)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hκ
  have hbot_lin : Tendsto (fun x : ℝ => phi4Kappa lam v * (x - x₀)) atBot atBot :=
    (tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot hκ
  constructor
  · change Tendsto (fun x => v * Real.tanh (phi4Kappa lam v * (x - x₀))) atBot (𝓝 (-v))
    simpa [Function.comp_def] using (tendsto_tanh_atBot.comp hbot_lin).const_mul v
  · change Tendsto (fun x => v * Real.tanh (phi4Kappa lam v * (x - x₀))) atTop (𝓝 v)
    simpa [Function.comp_def] using (tendsto_tanh_atTop.comp htop_lin).const_mul v

/-- Exact integrability and Lebesgue mass `(4 / 3) v³ √(λ / 2)` of the `φ⁴` kink (independent of `x₀`). -/
theorem phi4Kink_integrable_and_energy {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    Integrable (phi4EnergyDensity lam v (phi4Kink lam v x₀)) ∧
    ∫ x : ℝ, phi4EnergyDensity lam v (phi4Kink lam v x₀) x =
      (4 / 3 : ℝ) * v ^ 3 * Real.sqrt (lam / 2) := by
  have hcontW : Continuous (phi4Superpotential lam v) := by unfold phi4Superpotential; fun_prop
  have hasy := phi4Kink_asymptotics hlam hv x₀
  have hbps : ∀ x, HasDerivAt (phi4Kink lam v x₀)
      (1 * deriv (phi4Superpotential lam v) (phi4Kink lam v x₀ x)) x := fun x => by
    rw [one_mul, (hasDerivAt_phi4Superpotential lam v _).deriv]
    exact hasDerivAt_phi4Kink lam v x₀ x
  have hres := kink_bogomolny_bps_exact (W := phi4Superpotential lam v) (φ := phi4Kink lam v x₀)
    (φMinus := -v) (φPlus := v) (Or.inl rfl) hbps
    (fun x => (hasDerivAt_phi4Superpotential lam v _).differentiableAt)
    ((hcontW.tendsto (-v)).comp hasy.1) ((hcontW.tendsto v).comp hasy.2)
  have heq : phi4EnergyDensity lam v (phi4Kink lam v x₀) =
      bogomolnyEnergyDensity (phi4Superpotential lam v) (phi4Kink lam v x₀) :=
    funext (phi4EnergyDensity_eq_bogomolny hlam (phi4Kink lam v x₀))
  rw [heq]
  refine ⟨hres.1, ?_⟩
  rw [hres.2]; unfold phi4Superpotential; ring

/-- Exact Lebesgue mass of the `φ⁴` kink: `∫ E[φ_K] = (4 / 3) v³ √(λ / 2)`. -/
theorem phi4Kink_energy_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    ∫ x : ℝ, phi4EnergyDensity lam v (phi4Kink lam v x₀) x =
      (4 / 3 : ℝ) * v ^ 3 * Real.sqrt (lam / 2) :=
  (phi4Kink_integrable_and_energy hlam hv x₀).2

/-- Exact integrability and Lebesgue mass of the `φ⁴` anti-kink. -/
theorem phi4AntiKink_energy_eq {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x₀ : ℝ) :
    Integrable (phi4EnergyDensity lam v (phi4AntiKink lam v x₀)) ∧
    ∫ x : ℝ, phi4EnergyDensity lam v (phi4AntiKink lam v x₀) x =
      (4 / 3 : ℝ) * v ^ 3 * Real.sqrt (lam / 2) := by
  have heq : phi4EnergyDensity lam v (phi4AntiKink lam v x₀) =
      phi4EnergyDensity lam v (phi4Kink lam v x₀) := by
    funext x
    unfold phi4EnergyDensity phi4Potential
    rw [(hasDerivAt_phi4AntiKink lam v x₀ x).deriv, (hasDerivAt_phi4Kink lam v x₀ x).deriv]
    unfold phi4AntiKink; ring
  rw [heq]
  exact phi4Kink_integrable_and_energy hlam hv x₀

/-! ## Section 4: Exact Sine-Gordon Kink and Anti-Kink -/

/-- Sine-Gordon potential `V(φ) = m² (1 - cos φ)`. -/
def sgPotential (m φ : ℝ) : ℝ := m ^ 2 * (1 - Real.cos φ)

/-- Sine-Gordon superpotential `W(φ) = -4 m cos(φ / 2)` generating `sgPotential`. -/
def sgSuperpotential (m φ : ℝ) : ℝ := -4 * m * Real.cos (φ / 2)

/-- Static Sine-Gordon energy density `(1/2) (φ')² + m² (1 - cos φ)`. -/
def sgEnergyDensity (m : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv φ x) ^ 2 + sgPotential m (φ x)

/-- Exact Sine-Gordon kink `φ_SG(x) = 4 arctan(exp(m (x - x₀)))`. -/
def sgKink (m x₀ x : ℝ) : ℝ := 4 * Real.arctan (Real.exp (m * (x - x₀)))

/-- Exact Sine-Gordon anti-kink `φ_ASG(x) = 2π - φ_SG(x) = 4 arctan(exp(-m (x - x₀)))`. -/
def sgAntiKink (m x₀ x : ℝ) : ℝ := 2 * Real.pi - sgKink m x₀ x

lemma hasDerivAt_sgSuperpotential (m y : ℝ) :
    HasDerivAt (sgSuperpotential m) (2 * m * Real.sin (y / 2)) y := by
  unfold sgSuperpotential
  have h1 : HasDerivAt (fun t => t / 2) (1 / 2 : ℝ) y := (hasDerivAt_id' y).div_const 2
  refine (((Real.hasDerivAt_cos (y / 2)).comp y h1).const_mul (-4 * m)).congr_deriv ?_; ring

lemma sgEnergyDensity_eq_bogomolny (m : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    sgEnergyDensity m φ x = bogomolnyEnergyDensity (sgSuperpotential m) φ x := by
  unfold sgEnergyDensity sgPotential bogomolnyEnergyDensity
  rw [(hasDerivAt_sgSuperpotential m (φ x)).deriv]
  have hcos : Real.cos (φ x) = 1 - 2 * Real.sin (φ x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (φ x / 2)
    rw [show 2 * (φ x / 2) = φ x by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (φ x / 2)]
  rw [hcos]; ring

/-- Exact first-order Sine-Gordon BPS equation `φ_SG'(x) = 2 m sin(φ_SG(x) / 2)`. -/
theorem hasDerivAt_sgKink (m x₀ x : ℝ) :
    HasDerivAt (sgKink m x₀) (2 * m * Real.sin (sgKink m x₀ x / 2)) x := by
  unfold sgKink
  set u := Real.exp (m * (x - x₀))
  have hlin : HasDerivAt (fun t => m * (t - x₀)) m x := by
    simpa using ((hasDerivAt_id' x).sub_const x₀).const_mul m
  have hexp : HasDerivAt (fun t => Real.exp (m * (t - x₀))) (u * m) x :=
    show HasDerivAt (Real.exp ∘ fun t => m * (t - x₀)) (u * m) x from
      (Real.hasDerivAt_exp (m * (x - x₀))).comp x hlin
  have harc : HasDerivAt (fun t => Real.arctan (Real.exp (m * (t - x₀))))
      ((1 / (1 + u ^ 2)) * (u * m)) x :=
    show HasDerivAt (Real.arctan ∘ fun t => Real.exp (m * (t - x₀))) ((1 / (1 + u ^ 2)) * (u * m)) x from
      (Real.hasDerivAt_arctan u).comp x hexp
  refine (harc.const_mul 4).congr_deriv ?_
  rw [show 4 * Real.arctan u / 2 = 2 * Real.arctan u by ring,
    Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne, hpos.ne']
  rw [show Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 from Real.sq_sqrt (le_of_lt hpos)]
  ring

/-- Exact first-order Sine-Gordon anti-BPS equation `φ_ASG'(x) = -2 m sin(φ_ASG(x) / 2)`. -/
theorem hasDerivAt_sgAntiKink (m x₀ x : ℝ) :
    HasDerivAt (sgAntiKink m x₀) (-(2 * m * Real.sin (sgAntiKink m x₀ x / 2))) x := by
  unfold sgAntiKink
  refine ((hasDerivAt_sgKink m x₀ x).const_sub (2 * Real.pi)).congr_deriv ?_
  rw [show (2 * Real.pi - sgKink m x₀ x) / 2 = Real.pi - sgKink m x₀ x / 2 by ring,
    Real.sin_pi_sub]

/-- Exact second-order static Sine-Gordon Euler-Lagrange equation `φ'' = m² sin φ`. -/
theorem sgKink_eom (m x₀ x : ℝ) :
    deriv (deriv (sgKink m x₀)) x = m ^ 2 * Real.sin (sgKink m x₀ x) := by
  have hW' : ∀ y, HasDerivAt (fun t => 2 * m * Real.sin (t / 2)) (m * Real.cos (y / 2)) y := fun y => by
    have h1 : HasDerivAt (fun t => t / 2) (1 / 2 : ℝ) y := (hasDerivAt_id' y).div_const 2
    refine (((Real.hasDerivAt_sin (y / 2)).comp y h1).const_mul (2 * m)).congr_deriv ?_; ring
  have hbps : ∀ t, HasDerivAt (sgKink m x₀) (1 * deriv (sgSuperpotential m) (sgKink m x₀ t)) t :=
    fun t => by rw [one_mul, (hasDerivAt_sgSuperpotential m _).deriv]; exact hasDerivAt_sgKink m x₀ t
  have h2 := bps_implies_euler_lagrange (Or.inl rfl) (hasDerivAt_sgSuperpotential m) hW' hbps x
  have hWeq : deriv (sgSuperpotential m) = fun t => 2 * m * Real.sin (t / 2) :=
    funext fun t => (hasDerivAt_sgSuperpotential m t).deriv
  have hV : HasDerivAt (fun y => (1 / 2 : ℝ) * (deriv (sgSuperpotential m) y) ^ 2)
      (m ^ 2 * Real.sin (sgKink m x₀ x)) (sgKink m x₀ x) := by
    rw [hWeq]
    have h := ((hW' (sgKink m x₀ x)).pow 2).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    have hs : Real.sin (sgKink m x₀ x) =
        2 * Real.sin (sgKink m x₀ x / 2) * Real.cos (sgKink m x₀ x / 2) := by
      have h := Real.sin_two_mul (sgKink m x₀ x / 2)
      rwa [show 2 * (sgKink m x₀ x / 2) = sgKink m x₀ x by ring] at h
    norm_num; rw [hs]; ring
  rw [h2.deriv, hV.deriv]

/-- Asymptotic vacua `φ_SG(x) → 0` (`x → -∞`) and `φ_SG(x) → 2π` (`x → +∞`). -/
theorem sgKink_asymptotics {m : ℝ} (hm : 0 < m) (x₀ : ℝ) :
    Tendsto (sgKink m x₀) atBot (𝓝 0) ∧ Tendsto (sgKink m x₀) atTop (𝓝 (2 * Real.pi)) := by
  have htop_exp : Tendsto (fun x : ℝ => Real.exp (m * (x - x₀))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hm)
  have hbot_exp : Tendsto (fun x : ℝ => Real.exp (m * (x - x₀))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot hm)
  constructor
  · change Tendsto (fun x => 4 * Real.arctan (Real.exp (m * (x - x₀)))) atBot (𝓝 0)
    have h := ((Real.continuous_arctan.tendsto 0).comp hbot_exp).const_mul 4
    simpa [Function.comp_def] using h
  · change Tendsto (fun x => 4 * Real.arctan (Real.exp (m * (x - x₀)))) atTop (𝓝 (2 * Real.pi))
    have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop_exp).const_mul 4
    have hval : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    simpa [Function.comp_def, hval] using h

/-- Exact integrability and Lebesgue mass `8 m` of the Sine-Gordon kink (independent of `x₀`). -/
theorem sgKink_integrable_and_energy {m : ℝ} (hm : 0 < m) (x₀ : ℝ) :
    Integrable (sgEnergyDensity m (sgKink m x₀)) ∧
    ∫ x : ℝ, sgEnergyDensity m (sgKink m x₀) x = 8 * m := by
  have hcontW : Continuous (sgSuperpotential m) := by unfold sgSuperpotential; fun_prop
  have hasy := sgKink_asymptotics hm x₀
  have hbps : ∀ x, HasDerivAt (sgKink m x₀)
      (1 * deriv (sgSuperpotential m) (sgKink m x₀ x)) x := fun x => by
    rw [one_mul, (hasDerivAt_sgSuperpotential m _).deriv]
    exact hasDerivAt_sgKink m x₀ x
  have hres := kink_bogomolny_bps_exact (W := sgSuperpotential m) (φ := sgKink m x₀)
    (φMinus := 0) (φPlus := 2 * Real.pi) (Or.inl rfl) hbps
    (fun x => (hasDerivAt_sgSuperpotential m _).differentiableAt)
    ((hcontW.tendsto 0).comp hasy.1) ((hcontW.tendsto (2 * Real.pi)).comp hasy.2)
  have heq : sgEnergyDensity m (sgKink m x₀) =
      bogomolnyEnergyDensity (sgSuperpotential m) (sgKink m x₀) :=
    funext (sgEnergyDensity_eq_bogomolny m (sgKink m x₀))
  rw [heq]
  refine ⟨hres.1, ?_⟩
  rw [hres.2]; unfold sgSuperpotential
  rw [show 2 * Real.pi / 2 = Real.pi by ring, zero_div, Real.cos_pi, Real.cos_zero]
  ring

/-- Exact Lebesgue mass `8 m` of the Sine-Gordon kink. -/
theorem sgKink_energy_eq {m : ℝ} (hm : 0 < m) (x₀ : ℝ) :
    ∫ x : ℝ, sgEnergyDensity m (sgKink m x₀) x = 8 * m :=
  (sgKink_integrable_and_energy hm x₀).2

/-- Exact integrability and Lebesgue mass `8 m` of the Sine-Gordon anti-kink. -/
theorem sgAntiKink_energy_eq {m : ℝ} (hm : 0 < m) (x₀ : ℝ) :
    Integrable (sgEnergyDensity m (sgAntiKink m x₀)) ∧
    ∫ x : ℝ, sgEnergyDensity m (sgAntiKink m x₀) x = 8 * m := by
  have heq : sgEnergyDensity m (sgAntiKink m x₀) = sgEnergyDensity m (sgKink m x₀) := by
    funext x
    unfold sgEnergyDensity sgPotential
    rw [(hasDerivAt_sgAntiKink m x₀ x).deriv, (hasDerivAt_sgKink m x₀ x).deriv]
    unfold sgAntiKink
    rw [show (2 * Real.pi - sgKink m x₀ x) / 2 = Real.pi - sgKink m x₀ x / 2 by ring,
      Real.sin_pi_sub, Real.cos_two_pi_sub]
    ring
  rw [heq]
  exact sgKink_integrable_and_energy hm x₀

end EverythingIsALie.Gauge.KinkSolitons1D
