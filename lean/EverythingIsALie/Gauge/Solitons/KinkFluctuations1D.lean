/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.Solitons.KinkSolitons1D

/-!
# Exact Pöschl-Teller Linearized Fluctuation Spectrum and SUSY Stability of the `φ⁴` Kink

First-principles formalization of linearized small oscillations around the 1D `φ⁴` kink:

1. Exact identification of the Pöschl-Teller fluctuation operator
   `L_κ f(x) = -f''(x) + κ² (4 - 6 sech²(κ x)) f(x)` with `-f'' + V''(φ_K) f`.
2. Exact supersymmetric quantum mechanics (SUSY QM) factorization `L_κ = A_κ† ∘ A_κ` with
   `A_κ f = f' + 2 κ tanh(κ x) f` and `A_κ† g = -g' + 2 κ tanh(κ x) g`, yielding unconditional
   linear stability `∫ f (L_κ f) = ∫ (A_κ f)² ≥ 0` via integration by parts.
3. Exact discrete bound-state spectrum below the continuum threshold `m² = 4 κ²`:
   - Translational zero mode `η₀(x) = 1 / cosh²(κ x)`: `A_κ η₀ = 0`, `L_κ η₀ = 0`, and
     exact `L²` norm squared `∫ η₀² = 4 / (3 κ)`.
   - Shape / breathing mode `η₁(x) = sinh(κ x) / cosh²(κ x)`: exact eigenvalue
     `L_κ η₁ = (3 κ²) η₁` (`ω₁² = (3 / 4) m²`), exact `L²` norm squared `∫ η₁² = 2 / (3 κ)`,
     and exact orthogonality `∫ η₀ η₁ = 0`.
4. Sanity checks applying `fluctOp_stability` directly to `η₀` and `η₁`.
-/

noncomputable section

namespace EverythingIsALie.Gauge.KinkSolitons1D

open scoped Topology
open MeasureTheory Real Filter Set

/-! ## Section 1: Pöschl-Teller Operator, `V''(φ_K)`, and SUSY Factorization -/

/-- Pöschl-Teller fluctuation operator `L_κ f = -f'' + κ² (4 - 6 sech²(κ x)) f` around the `φ⁴` kink. -/
def fluctOp (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv (deriv f) x) + κ ^ 2 * (4 - 6 / (Real.cosh (κ * x)) ^ 2) * f x

/-- First-order SUSY annihilation operator `(A_κ f)(x) = f'(x) + 2 κ tanh(κ x) f(x)`. -/
def susyA (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x + 2 * κ * Real.tanh (κ * x) * f x

/-- Formal adjoint SUSY creation operator `(A_κ† g)(x) = -g'(x) + 2 κ tanh(κ x) g(x)`. -/
def susyAdag (κ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv g x) + 2 * κ * Real.tanh (κ * x) * g x

lemma hasDerivAt_tanh_mul (κ x : ℝ) :
    HasDerivAt (fun t => Real.tanh (κ * t)) (κ / (Real.cosh (κ * x)) ^ 2) x := by
  simpa [sub_zero] using hasDerivAt_tanh_mul_sub κ 0 x

lemma hasDerivAt_cosh_mul (κ x : ℝ) :
    HasDerivAt (fun t => Real.cosh (κ * t)) (Real.sinh (κ * x) * κ) x := by
  have hlin : HasDerivAt (fun t => κ * t) κ x := by simpa using (hasDerivAt_id' x).const_mul κ
  exact show HasDerivAt (Real.cosh ∘ fun t => κ * t) (Real.sinh (κ * x) * κ) x from
    (Real.hasDerivAt_cosh (κ * x)).comp x hlin

lemma hasDerivAt_sinh_mul (κ x : ℝ) :
    HasDerivAt (fun t => Real.sinh (κ * t)) (Real.cosh (κ * x) * κ) x := by
  have hlin : HasDerivAt (fun t => κ * t) κ x := by simpa using (hasDerivAt_id' x).const_mul κ
  exact show HasDerivAt (Real.sinh ∘ fun t => κ * t) (Real.cosh (κ * x) * κ) x from
    (Real.hasDerivAt_sinh (κ * x)).comp x hlin

/-- The Pöschl-Teller potential `κ² (4 - 6 sech²(κ x))` equals `V''(φ_K(x))` at `x₀ = 0`. -/
theorem phi4Kink_second_deriv_potential {lam v : ℝ} (hlam : 0 < lam) (x : ℝ) :
    deriv (deriv (phi4Potential lam v)) (phi4Kink lam v 0 x) =
      (phi4Kappa lam v) ^ 2 * (4 - 6 / (Real.cosh (phi4Kappa lam v * x)) ^ 2) := by
  have hV1 : ∀ y, HasDerivAt (phi4Potential lam v) (lam * y * (y ^ 2 - v ^ 2)) y := fun y => by
    unfold phi4Potential
    have h1 := ((hasDerivAt_pow 2 y).sub_const (v ^ 2)).pow 2
    refine (h1.const_mul (lam / 4)).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
  have hV2 : ∀ y, HasDerivAt (deriv (phi4Potential lam v)) (lam * (3 * y ^ 2 - v ^ 2)) y := fun y => by
    have heq : deriv (phi4Potential lam v) = fun t => lam * t * (t ^ 2 - v ^ 2) :=
      funext fun t => (hV1 t).deriv
    rw [heq]
    have h1 := ((hasDerivAt_id' y).const_mul lam).fun_mul ((hasDerivAt_pow 2 y).sub_const (v ^ 2))
    refine h1.congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
  rw [(hV2 _).deriv]
  unfold phi4Kink
  rw [sub_zero, phi4Kappa_sq hlam]
  have ht : (Real.tanh (phi4Kappa lam v * x)) ^ 2 =
      1 - 1 / (Real.cosh (phi4Kappa lam v * x)) ^ 2 := by
    linarith [one_sub_tanh_sq (phi4Kappa lam v * x)]
  rw [mul_pow, ht]; ring

/-- Exact SUSY quantum mechanics factorization `L_κ f = (A_κ† ∘ A_κ) f`. -/
theorem fluctOp_eq_susyAdag_comp_susyA (κ : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (deriv f) x) :
    fluctOp κ f x = susyAdag κ (susyA κ f) x := by
  unfold fluctOp susyAdag
  have hA : HasDerivAt (susyA κ f)
      (deriv (deriv f) x + (2 * κ * (κ / (Real.cosh (κ * x)) ^ 2) * f x +
        2 * κ * Real.tanh (κ * x) * deriv f x)) x := by
    unfold susyA
    exact hf'.hasDerivAt.add (((hasDerivAt_tanh_mul κ x).const_mul (2 * κ)).fun_mul hf.hasDerivAt)
  rw [hA.deriv]
  unfold susyA
  have ht : (Real.tanh (κ * x)) ^ 2 = 1 - 1 / (Real.cosh (κ * x)) ^ 2 := by
    linarith [one_sub_tanh_sq (κ * x)]
  calc -(deriv (deriv f) x) + κ ^ 2 * (4 - 6 / (Real.cosh (κ * x)) ^ 2) * f x
      = -(deriv (deriv f) x) + κ ^ 2 * (4 * (1 - 1 / (Real.cosh (κ * x)) ^ 2) -
          2 * (1 / (Real.cosh (κ * x)) ^ 2)) * f x := by ring
    _ = -(deriv (deriv f) x) + κ ^ 2 * (4 * (Real.tanh (κ * x)) ^ 2 -
          2 * (1 / (Real.cosh (κ * x)) ^ 2)) * f x := by rw [← ht]
    _ = -(deriv (deriv f) x + (2 * κ * (κ / (Real.cosh (κ * x)) ^ 2) * f x +
          2 * κ * Real.tanh (κ * x) * deriv f x)) +
          2 * κ * Real.tanh (κ * x) * (deriv f x + 2 * κ * Real.tanh (κ * x) * f x) := by ring

/-- Exact integration-by-parts identity `∫ f (L_κ f) = ∫ (A_κ f)² ≥ 0` giving unconditional
linear stability of the `φ⁴` kink under rapidly decaying perturbations. -/
theorem fluctOp_stability (κ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x)
    (hf' : ∀ x, DifferentiableAt ℝ (deriv f) x)
    (hIntA : Integrable (fun x => (susyA κ f x) ^ 2))
    (hIntL : Integrable (fun x => f x * fluctOp κ f x))
    (hbot : Tendsto (fun x => f x * susyA κ f x) atBot (𝓝 0))
    (htop : Tendsto (fun x => f x * susyA κ f x) atTop (𝓝 0)) :
    ∫ x : ℝ, f x * fluctOp κ f x = ∫ x : ℝ, (susyA κ f x) ^ 2 ∧
    0 ≤ ∫ x : ℝ, f x * fluctOp κ f x := by
  have hderiv : ∀ x, HasDerivAt (fun t => f t * susyA κ f t)
      ((susyA κ f x) ^ 2 - f x * fluctOp κ f x) x := fun x => by
    have hA : HasDerivAt (susyA κ f)
        (deriv (deriv f) x + (2 * κ * (κ / (Real.cosh (κ * x)) ^ 2) * f x +
          2 * κ * Real.tanh (κ * x) * deriv f x)) x := by
      unfold susyA
      exact (hf' x).hasDerivAt.add
        (((hasDerivAt_tanh_mul κ x).const_mul (2 * κ)).fun_mul (hf x).hasDerivAt)
    refine ((hf x).hasDerivAt.fun_mul hA).congr_deriv ?_
    rw [fluctOp_eq_susyAdag_comp_susyA κ (hf x) (hf' x)]
    unfold susyAdag
    rw [hA.deriv]
    unfold susyA; ring
  have hzero : ∫ x : ℝ, ((susyA κ f x) ^ 2 - f x * fluctOp κ f x) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv (hIntA.sub hIntL) hbot htop
    simpa using h
  rw [integral_sub hIntA hIntL] at hzero
  have heq : ∫ x : ℝ, f x * fluctOp κ f x = ∫ x : ℝ, (susyA κ f x) ^ 2 := by linarith
  exact ⟨heq, by rw [heq]; exact integral_nonneg fun x => sq_nonneg _⟩

/-! ## Section 2: Exact Translational Zero Mode `η₀` and Shape/Breathing Mode `η₁` -/

/-- Translational zero mode `η₀(x) = sech²(κ x)` of the `φ⁴` kink. -/
def eta0 (κ x : ℝ) : ℝ := 1 / (Real.cosh (κ * x)) ^ 2

/-- Shape / breathing bound state `η₁(x) = sinh(κ x) / cosh²(κ x)` of the `φ⁴` kink. -/
def eta1 (κ x : ℝ) : ℝ := Real.sinh (κ * x) / (Real.cosh (κ * x)) ^ 2

lemma hasDerivAt_eta0 (κ x : ℝ) :
    HasDerivAt (eta0 κ) (-(2 * κ * Real.tanh (κ * x) * eta0 κ x)) x := by
  unfold eta0
  have hc : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
  have h := (hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_cosh_mul κ x).pow 2) (pow_ne_zero 2 hc)
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp [hc]; ring

/-- The translational zero mode is annihilated by `A_κ` and solves `L_κ η₀ = 0`. -/
theorem susyA_and_fluctOp_eta0 (κ x : ℝ) :
    susyA κ (eta0 κ) x = 0 ∧ fluctOp κ (eta0 κ) x = 0 := by
  have hA : ∀ t, susyA κ (eta0 κ) t = 0 := fun t => by
    unfold susyA; rw [(hasDerivAt_eta0 κ t).deriv]; ring
  have hd : DifferentiableAt ℝ (deriv (eta0 κ)) x := by
    have heq : deriv (eta0 κ) = fun t => -(2 * κ * Real.tanh (κ * t) * eta0 κ t) :=
      funext fun t => (hasDerivAt_eta0 κ t).deriv
    rw [heq]
    exact (((hasDerivAt_tanh_mul κ x).differentiableAt.const_mul (2 * κ)).mul
      (hasDerivAt_eta0 κ x).differentiableAt).neg
  rw [fluctOp_eq_susyAdag_comp_susyA κ (hasDerivAt_eta0 κ x).differentiableAt hd]
  refine ⟨hA x, ?_⟩
  unfold susyAdag
  have hfn : susyA κ (eta0 κ) = fun _ => 0 := funext hA
  rw [hfn]; simp

/-- Exact `L²` norm squared `∫ (η₀(x))² dx = 4 / (3 κ)` of the translational zero mode. -/
theorem integral_eta0_sq {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x => (eta0 κ x) ^ 2) ∧ ∫ x : ℝ, (eta0 κ x) ^ 2 = 4 / (3 * κ) := by
  let F : ℝ → ℝ := fun x => (1 / κ) * (Real.tanh (κ * x) - (1 / 3 : ℝ) * (Real.tanh (κ * x)) ^ 3)
  have hderiv : ∀ x, HasDerivAt F ((eta0 κ x) ^ 2) x := fun x => by
    have ht := hasDerivAt_tanh_mul κ x
    have hF := (ht.sub ((ht.pow 3).const_mul (1 / 3 : ℝ))).const_mul (1 / κ)
    refine hF.congr_deriv ?_
    have h1 := one_sub_tanh_sq (κ * x)
    unfold eta0
    have hne : κ ≠ 0 := hκ.ne'
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    calc (1 / κ) * (κ / Real.cosh (κ * x) ^ 2 -
          (1 / 3 : ℝ) * (3 * Real.tanh (κ * x) ^ 2 * (κ / Real.cosh (κ * x) ^ 2)))
        = (1 / Real.cosh (κ * x) ^ 2) * (1 - Real.tanh (κ * x) ^ 2) := by field_simp [hne]
      _ = (1 / Real.cosh (κ * x) ^ 2) ^ 2 := by rw [h1]; ring
  have htop : Tendsto F atTop (𝓝 (2 / (3 * κ))) := by
    have ht : Tendsto (fun x => Real.tanh (κ * x)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)
    have h := (ht.sub ((ht.pow 3).const_mul (1 / 3 : ℝ))).const_mul (1 / κ)
    rw [show (1 / κ) * ((1 : ℝ) - (1 / 3 : ℝ) * (1 : ℝ) ^ 3) = 2 / (3 * κ) by ring] at h
    exact h
  have hbot : Tendsto F atBot (𝓝 (-(2 / (3 * κ)))) := by
    have ht : Tendsto (fun x => Real.tanh (κ * x)) atBot (𝓝 (-1 : ℝ)) :=
      tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ)
    have h := (ht.sub ((ht.pow 3).const_mul (1 / 3 : ℝ))).const_mul (1 / κ)
    rw [show (1 / κ) * ((-1 : ℝ) - (1 / 3 : ℝ) * (-1 : ℝ) ^ 3) = -(2 / (3 * κ)) by ring] at h
    exact h
  have hres := integrable_and_integral_of_hasDerivAt_nonneg hderiv (fun x => sq_nonneg _) hbot htop
  exact ⟨hres.1, by rw [hres.2]; ring⟩

lemma hasDerivAt_eta1 (κ x : ℝ) :
    HasDerivAt (eta1 κ) (κ * (2 / (Real.cosh (κ * x)) ^ 3 - 1 / Real.cosh (κ * x))) x := by
  unfold eta1
  have hc : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
  refine ((hasDerivAt_sinh_mul κ x).fun_div ((hasDerivAt_cosh_mul κ x).pow 2)
    (pow_ne_zero 2 hc)).congr_deriv ?_
  have hcs : Real.sinh (κ * x) ^ 2 = Real.cosh (κ * x) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (κ * x)]
  simp only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp [hc]
  rw [hcs]; ring

/-- Exact eigenvalue equation `L_κ η₁ = (3 κ²) η₁` for the shape/breathing mode
(`ω₁² = 3 κ² = (3 / 4) m²` below the continuum threshold `m² = 4 κ²`). -/
theorem fluctOp_eta1 (κ x : ℝ) :
    fluctOp κ (eta1 κ) x = (3 * κ ^ 2) * eta1 κ x := by
  have hd2 : HasDerivAt (deriv (eta1 κ))
      (κ ^ 2 * Real.sinh (κ * x) * ((Real.cosh (κ * x)) ^ 2 - 6) / (Real.cosh (κ * x)) ^ 4) x := by
    have heq : deriv (eta1 κ) = fun t => κ * (2 / (Real.cosh (κ * t)) ^ 3 - 1 / Real.cosh (κ * t)) :=
      funext fun t => (hasDerivAt_eta1 κ t).deriv
    rw [heq]
    have hc : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 := (hasDerivAt_const x (2 : ℝ)).fun_div ((hasDerivAt_cosh_mul κ x).pow 3)
      (pow_ne_zero 3 hc)
    have h2 := (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_cosh_mul κ x) hc
    refine ((h1.sub h2).const_mul κ).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    field_simp [hc]; ring
  unfold fluctOp
  rw [hd2.deriv]
  unfold eta1
  have hc : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hc]; ring

/-- Exact `L²` norm squared `∫ (η₁(x))² dx = 2 / (3 κ)` of the shape/breathing mode. -/
theorem integral_eta1_sq {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x => (eta1 κ x) ^ 2) ∧ ∫ x : ℝ, (eta1 κ x) ^ 2 = 2 / (3 * κ) := by
  let F : ℝ → ℝ := fun x => (1 / (3 * κ)) * (Real.tanh (κ * x)) ^ 3
  have hderiv : ∀ x, HasDerivAt F ((eta1 κ x) ^ 2) x := fun x => by
    have ht := hasDerivAt_tanh_mul κ x
    refine ((ht.pow 3).const_mul (1 / (3 * κ))).congr_deriv ?_
    unfold eta1
    have hc : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
    have hne : κ ≠ 0 := hκ.ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    field_simp [hc, hne]
  have htop : Tendsto F atTop (𝓝 (1 / (3 * κ))) := by
    have ht : Tendsto (fun x => Real.tanh (κ * x)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)
    have h := (ht.pow 3).const_mul (1 / (3 * κ))
    rw [show (1 / (3 * κ)) * (1 : ℝ) ^ 3 = 1 / (3 * κ) by ring] at h
    exact h
  have hbot : Tendsto F atBot (𝓝 (-(1 / (3 * κ)))) := by
    have ht : Tendsto (fun x => Real.tanh (κ * x)) atBot (𝓝 (-1 : ℝ)) :=
      tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ)
    have h := (ht.pow 3).const_mul (1 / (3 * κ))
    rw [show (1 / (3 * κ)) * (-1 : ℝ) ^ 3 = -(1 / (3 * κ)) by ring] at h
    exact h
  have hres := integrable_and_integral_of_hasDerivAt_nonneg hderiv (fun x => sq_nonneg _) hbot htop
  exact ⟨hres.1, by rw [hres.2]; ring⟩

/-- Exact `L²` orthogonality `∫ η₀(x) η₁(x) dx = 0` of the two Pöschl-Teller bound states. -/
theorem integral_eta0_mul_eta1 {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x => eta0 κ x * eta1 κ x) ∧ ∫ x : ℝ, eta0 κ x * eta1 κ x = 0 := by
  have hint0 := (integral_eta0_sq hκ).1
  have hint1 := (integral_eta1_sq hκ).1
  have hcont : Continuous (fun x => eta0 κ x * eta1 κ x) := by
    unfold eta0 eta1
    exact ((continuous_const.div ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
      (fun x => pow_ne_zero 2 (Real.cosh_pos _).ne')).mul
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        (fun x => pow_ne_zero 2 (Real.cosh_pos _).ne')))
  have hint : Integrable (fun x => eta0 κ x * eta1 κ x) :=
    ((hint0.const_mul (1 / 2 : ℝ)).add (hint1.const_mul (1 / 2 : ℝ))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]
        change -(1 / 2 * eta0 κ x ^ 2 + 1 / 2 * eta1 κ x ^ 2) ≤ eta0 κ x * eta1 κ x ∧
          eta0 κ x * eta1 κ x ≤ 1 / 2 * eta0 κ x ^ 2 + 1 / 2 * eta1 κ x ^ 2
        constructor <;> nlinarith [sq_nonneg (eta0 κ x - eta1 κ x), sq_nonneg (eta0 κ x + eta1 κ x)])
  have hodd : ∀ x, eta0 κ (-x) * eta1 κ (-x) = -(eta0 κ x * eta1 κ x) := fun x => by
    unfold eta0 eta1; simp [Real.cosh_neg, Real.sinh_neg, neg_div]
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have hneg : ∫ x : ℝ, eta0 κ x * eta1 κ x = -(∫ x : ℝ, eta0 κ x * eta1 κ x) := by
    calc ∫ x : ℝ, eta0 κ x * eta1 κ x
        = ∫ x : ℝ, eta0 κ (-x) * eta1 κ (-x) :=
            (hmp.integral_comp hme (fun x => eta0 κ x * eta1 κ x)).symm
      _ = ∫ x : ℝ, -(eta0 κ x * eta1 κ x) := integral_congr_ae (Filter.Eventually.of_forall hodd)
      _ = -(∫ x : ℝ, eta0 κ x * eta1 κ x) := integral_neg _
  exact ⟨hint, by linarith⟩

/-- Sanity check: `fluctOp_stability` applies non-vacuously to `η₀`, giving `∫ η₀ (L η₀) = 0`. -/
theorem fluctOp_stability_eta0 (κ : ℝ) :
    ∫ x : ℝ, eta0 κ x * fluctOp κ (eta0 κ) x = 0 := by
  have h0 : ∀ x, eta0 κ x * fluctOp κ (eta0 κ) x = 0 := fun x => by
    rw [(susyA_and_fluctOp_eta0 κ x).2, mul_zero]
  have hA0 : ∀ x, susyA κ (eta0 κ) x = 0 := fun x => (susyA_and_fluctOp_eta0 κ x).1
  have hd : ∀ x, DifferentiableAt ℝ (deriv (eta0 κ)) x := fun x => by
    have heq : deriv (eta0 κ) = fun t => -(2 * κ * Real.tanh (κ * t) * eta0 κ t) :=
      funext fun t => (hasDerivAt_eta0 κ t).deriv
    rw [heq]
    exact (((hasDerivAt_tanh_mul κ x).differentiableAt.const_mul (2 * κ)).mul
      (hasDerivAt_eta0 κ x).differentiableAt).neg
  have hstab := fluctOp_stability κ (fun x => (hasDerivAt_eta0 κ x).differentiableAt) hd
    (by simp [hA0]) (by simp [h0])
    (by simp [hA0]) (by simp [hA0])
  rw [hstab.1]
  simp [hA0]

/-- Sanity check: the breathing mode `η₁` satisfies `∫ η₁ (L η₁) = 2 κ > 0`. -/
theorem fluctOp_eta1_quadratic_form {κ : ℝ} (hκ : 0 < κ) :
    ∫ x : ℝ, eta1 κ x * fluctOp κ (eta1 κ) x = 2 * κ := by
  have hfn : (fun x => eta1 κ x * fluctOp κ (eta1 κ) x) =
      fun x => (3 * κ ^ 2) * (eta1 κ x) ^ 2 := by
    funext x; rw [fluctOp_eta1 κ x]; ring
  rw [hfn, integral_const_mul, (integral_eta1_sq hκ).2]
  have hne : κ ≠ 0 := hκ.ne'
  field_simp [hne]

end EverythingIsALie.Gauge.KinkSolitons1D
