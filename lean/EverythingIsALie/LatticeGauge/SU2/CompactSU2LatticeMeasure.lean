/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Compact Non-Abelian Lie Group `SU(2)` Weyl Haar Measure, All-Spin Peter–Weyl Orthonormality & 2D Area Law

Formalizes the Weyl integration formula on the compact
non-Abelian Lie group `SU(2)` directly via Mathlib's `MeasureTheory.intervalIntegral`, with zero
axiomatized Haar functionals and zero closed-form shortcuts.

## Scope
This module formalizes:
1. **Normalized `SU(2)` Weyl Haar probability measure** on class functions of conjugacy-class angle
   `θ ∈ [0, π]` (`U ∈ SU(2)` with eigenvalues `e^{±iθ}`):
   `su2WeylHaar f = (2 / π) ∫ θ in 0..π, f θ * (sin θ)²`,
   proving normalization, linearity, monotonicity, strict positivity on nonnegative continuous class
   functions, and exact `ℤ₂` center conjugation invariance (`U ↦ -U`, i.e., `θ ↦ π - θ`).
2. **All-spin irreducible `SU(2)` characters `χ_n(θ)`** (`j = n / 2`, `dim = n + 1`), proving the
   exact Weyl character formula `χ_n(θ) sin θ = sin ((n + 1) θ)`, dimension `χ_n(0) = n + 1`,
   `ℤ₂` center charge `χ_n(π - θ) = (-1)^n χ_n(θ)`, Clebsch–Gordan recurrence, and **full all-spin
   Peter–Weyl character orthonormality** `su2WeylHaar (χ_m * χ_n) = δ_{mn}` for all `m, n : ℕ`.
3. **2D `SU(2)` Migdal–Witten single-plaquette / axial-gauge Boltzmann integrals and area law**:
   exact single-plaquette integrals `su2PlaqZ β` and `su2PlaqW β`, strict bounds
   `0 < su2PlaqW β < su2PlaqZ β` (`β > 0`), `1 ≤ su2PlaqZ β`, non-perturbative strong-coupling
   bound `su2PlaqW β ≤ (β / 4) * exp β`, exact multi-plaquette axial-gauge factorization, and the
   2D fundamental Wilson area law `su2WilsonLoop2D R T β = exp (-su2StringTension2D β * R * T)`
   with strictly positive string tension satisfying `log (4 / β) - β ≤ su2StringTension2D β`.

**Scope boundary:** This is not a proof of the 4D non-Abelian continuum Yang–Mills mass gap; in
2D axial gauge the plaquette variables decouple under Haar invariance and the model is exactly
solvable.
-/

namespace EverythingIsALie.LatticeGauge

open scoped BigOperators
open MeasureTheory intervalIntegral

/-! ### 1. Normalized `SU(2)` Weyl Haar Probability Measure via Mathlib `intervalIntegral` -/

/-- Normalized Weyl Haar probability integral for class functions on compact `SU(2)`:
`∫_{SU(2)} f(U) dU = (2 / π) ∫₀^π f(θ) sin²(θ) dθ`, where `θ ∈ [0, π]` is the conjugacy-class
eigenvalue angle (`Tr(U) = 2 cos θ`). -/
noncomputable def su2WeylHaar (f : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f θ * (Real.sin θ) ^ 2

private lemma su2_two_div_pi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
private lemma su2_pi_ne_zero : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'

private lemma su2_integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1).div_const (k : ℝ)
      simpa [mul_div_cancel_right₀ _ hkr] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      Real.sin_int_mul_pi, mul_zero, Real.sin_zero]
    ring

private lemma su2_integral_sin_sq :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 = Real.pi / 2 := by
  have hrew : (fun θ : ℝ => (Real.sin θ) ^ 2) =
      fun θ => (1 / 2 : ℝ) * (1 - Real.cos (((2 : ℤ) : ℝ) * θ)) := by
    funext θ
    have h2 : Real.cos (((2 : ℤ) : ℝ) * θ) = (Real.cos θ) ^ 2 - (Real.sin θ) ^ 2 := by
      rw [show (((2 : ℤ) : ℝ) * θ) = θ + θ by push_cast; ring, Real.cos_add]; ring
    rw [h2]; linarith [Real.sin_sq_add_cos_sq θ]
  have h20 : (2 : ℤ) ≠ 0 := by decide
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    su2_integral_cos_int_mul 2, if_neg h20]
  ring

/-- Normalization of the `SU(2)` Weyl Haar probability measure on constant class functions. -/
theorem su2WeylHaar_const (c : ℝ) : su2WeylHaar (fun _ => c) = c := by
  unfold su2WeylHaar
  rw [intervalIntegral.integral_const_mul, su2_integral_sin_sq]
  calc (2 / Real.pi) * (c * (Real.pi / 2)) = c * (Real.pi / Real.pi) := by ring
    _ = c := by rw [div_self su2_pi_ne_zero, mul_one]

/-- Additivity of `su2WeylHaar`. -/
theorem su2WeylHaar_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ => f θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ => g θ * (Real.sin θ) ^ 2) volume 0 Real.pi) :
    su2WeylHaar (fun θ => f θ + g θ) = su2WeylHaar f + su2WeylHaar g := by
  unfold su2WeylHaar
  have hrew : (fun θ => (f θ + g θ) * (Real.sin θ) ^ 2) =
      fun θ => f θ * (Real.sin θ) ^ 2 + g θ * (Real.sin θ) ^ 2 := by funext θ; ring
  rw [hrew, intervalIntegral.integral_add hf hg, mul_add]

/-- Subtractivity of `su2WeylHaar`. -/
theorem su2WeylHaar_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ => f θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ => g θ * (Real.sin θ) ^ 2) volume 0 Real.pi) :
    su2WeylHaar (fun θ => f θ - g θ) = su2WeylHaar f - su2WeylHaar g := by
  unfold su2WeylHaar
  have hrew : (fun θ => (f θ - g θ) * (Real.sin θ) ^ 2) =
      fun θ => f θ * (Real.sin θ) ^ 2 - g θ * (Real.sin θ) ^ 2 := by funext θ; ring
  rw [hrew, intervalIntegral.integral_sub hf hg, mul_sub]

/-- Scalar-multiplication linearity of `su2WeylHaar`. -/
theorem su2WeylHaar_smul (c : ℝ) (f : ℝ → ℝ) :
    su2WeylHaar (fun θ => c • f θ) = c • su2WeylHaar f := by
  unfold su2WeylHaar; simp only [smul_eq_mul, mul_assoc]; rw [intervalIntegral.integral_const_mul]; ring

theorem su2WeylHaar_const_mul (c : ℝ) (f : ℝ → ℝ) :
    su2WeylHaar (fun θ => c * f θ) = c * su2WeylHaar f := by
  simpa only [smul_eq_mul] using su2WeylHaar_smul c f

theorem su2WeylHaar_mul_const (f : ℝ → ℝ) (c : ℝ) :
    su2WeylHaar (fun θ => f θ * c) = su2WeylHaar f * c := by
  simp_rw [mul_comm _ c]; rw [su2WeylHaar_const_mul, mul_comm]

theorem su2WeylHaar_neg (f : ℝ → ℝ) : su2WeylHaar (fun θ => -f θ) = -su2WeylHaar f := by
  simpa using su2WeylHaar_const_mul (-1) f

/-- Monotonicity of `su2WeylHaar` on `[0, π]`. -/
theorem su2WeylHaar_mono {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun θ => f θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hg : IntervalIntegrable (fun θ => g θ * (Real.sin θ) ^ 2) volume 0 Real.pi)
    (hfg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ ≤ g θ) :
    su2WeylHaar f ≤ su2WeylHaar g :=
  mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on Real.pi_pos.le hf hg fun θ hθ =>
      mul_le_mul_of_nonneg_right (hfg θ hθ) (sq_nonneg _))
    su2_two_div_pi_pos.le

/-- Exact `ℤ₂` center-multiplication invariance (`U ↦ -U`, i.e., `θ ↦ π - θ`) of `su2WeylHaar`. -/
theorem su2WeylHaar_reflect_pi (f : ℝ → ℝ) :
    su2WeylHaar (fun θ => f (Real.pi - θ)) = su2WeylHaar f := by
  unfold su2WeylHaar; congr 1
  have hsin : (fun θ => f (Real.pi - θ) * (Real.sin θ) ^ 2) =
      fun θ => (fun t => f t * (Real.sin t) ^ 2) (Real.pi - θ) := by
    funext θ; dsimp only; rw [Real.sin_pi_sub]
  rw [hsin, intervalIntegral.integral_comp_sub_left (fun t => f t * (Real.sin t) ^ 2) Real.pi,
    sub_self, sub_zero]

/-- Strict positivity of `su2WeylHaar` on nonnegative continuous class functions with an interior
positive point `θ₀ ∈ (0, π)`. -/
theorem su2WeylHaar_pos_of_continuous_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ f θ)
    (hpos : ∃ θ₀ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < f θ₀) :
    0 < su2WeylHaar f := by
  rcases hpos with ⟨θ₀, hθ₀, hfθ₀⟩
  exact mul_pos su2_two_div_pi_pos
    (intervalIntegral.integral_pos Real.pi_pos (hf.mul (Real.continuous_sin.pow 2)).continuousOn
      (fun θ hθ => mul_nonneg (hnonneg θ ⟨hθ.1.le, hθ.2⟩) (sq_nonneg _))
      ⟨θ₀, ⟨hθ₀.1.le, hθ₀.2.le⟩,
        mul_pos hfθ₀ (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2))⟩)

/-! ### 2. All-Spin Irreducible `SU(2)` Characters & Full Peter–Weyl Orthonormality -/

/-- Spin-`n/2` irreducible character `χ_n(θ) = U_n(cos θ)` of `SU(2)` (dimension `n + 1`),
defined by the second-kind Chebyshev / Clebsch–Gordan recurrence. -/
noncomputable def su2Char : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, θ => 2 * Real.cos θ
  | n + 2, θ => 2 * Real.cos θ * su2Char (n + 1) θ - su2Char n θ

theorem su2Char_continuous : ∀ n : ℕ, Continuous (su2Char n)
  | 0 => continuous_const
  | 1 => continuous_const.mul Real.continuous_cos
  | n + 2 => ((continuous_const.mul Real.continuous_cos).mul (su2Char_continuous (n + 1))).sub
      (su2Char_continuous n)

/-- Explicit spin-1 (adjoint, 3-dimensional) `SU(2)` character `χ₂(θ) = 4 cos² θ - 1`. -/
theorem su2Char_two_eq (θ : ℝ) : su2Char 2 θ = 4 * (Real.cos θ) ^ 2 - 1 := by
  simp only [su2Char]; ring

/-- Clebsch–Gordan tensor decomposition `χ₁ ⊗ χ_{n+1} = χ_{n+2} ⊕ χ_n`. -/
theorem su2Char_clebsch_gordan (n : ℕ) (θ : ℝ) :
    su2Char 1 θ * su2Char (n + 1) θ = su2Char (n + 2) θ + su2Char n θ := by
  simp only [su2Char]; ring

/-- Exact Weyl character formula for every spin-`n/2` irreducible representation of `SU(2)`:
`χ_n(θ) sin θ = sin ((n + 1) θ)`. -/
theorem su2Char_mul_sin : ∀ (n : ℕ) (θ : ℝ),
    su2Char n θ * Real.sin θ = Real.sin (((n : ℝ) + 1) * θ)
  | 0, θ => by simp [su2Char]
  | 1, θ => by
      simp only [su2Char, Nat.cast_one]
      rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, Real.sin_two_mul]; ring
  | n + 2, θ => by
      have ih1 := su2Char_mul_sin (n + 1) θ
      have ih0 := su2Char_mul_sin n θ
      have hcalc : su2Char (n + 2) θ * Real.sin θ =
          2 * Real.cos θ * Real.sin (((n : ℝ) + 2) * θ) - Real.sin (((n : ℝ) + 1) * θ) := by
        calc su2Char (n + 2) θ * Real.sin θ
            = 2 * Real.cos θ * (su2Char (n + 1) θ * Real.sin θ) - su2Char n θ * Real.sin θ := by
              simp only [su2Char]; ring
          _ = 2 * Real.cos θ * Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * θ) -
                Real.sin (((n : ℝ) + 1) * θ) := by rw [ih1, ih0]
          _ = 2 * Real.cos θ * Real.sin (((n : ℝ) + 2) * θ) - Real.sin (((n : ℝ) + 1) * θ) := by
              rw [show ((((n + 1 : ℕ) : ℝ) + 1) * θ) = ((n : ℝ) + 2) * θ by push_cast; ring]
      rw [hcalc]
      have hplus : Real.sin ((((n + 2 : ℕ) : ℝ) + 1) * θ) =
          Real.sin (((n : ℝ) + 2) * θ) * Real.cos θ +
            Real.cos (((n : ℝ) + 2) * θ) * Real.sin θ := by
        rw [show ((((n + 2 : ℕ) : ℝ) + 1) * θ) = ((n : ℝ) + 2) * θ + θ by push_cast; ring,
          Real.sin_add]
      have hminus : Real.sin (((n : ℝ) + 1) * θ) =
          Real.sin (((n : ℝ) + 2) * θ) * Real.cos θ -
            Real.cos (((n : ℝ) + 2) * θ) * Real.sin θ := by
        rw [show (((n : ℝ) + 1) * θ) = ((n : ℝ) + 2) * θ - θ by ring, Real.sin_sub]
      linarith

/-- Irrep dimension `χ_n(0) = n + 1 = 2j + 1` at the identity element `I ∈ SU(2)`. -/
theorem su2Char_zero_angle : ∀ n : ℕ, su2Char n 0 = (n : ℝ) + 1
  | 0 => by simp [su2Char]
  | 1 => by simp [su2Char]; norm_num
  | n + 2 => by
      simp only [su2Char, Real.cos_zero, su2Char_zero_angle (n + 1), su2Char_zero_angle n]
      push_cast; ring

/-- Exact `ℤ₂` center charge of the spin-`n/2` irrep: `χ_n(π - θ) = (-1)^n χ_n(θ)`. -/
theorem su2Char_pi_sub : ∀ (n : ℕ) (θ : ℝ),
    su2Char n (Real.pi - θ) = (-1 : ℝ) ^ n * su2Char n θ
  | 0, _ => by simp [su2Char]
  | 1, θ => by simp [su2Char, Real.cos_pi_sub]
  | n + 2, θ => by
      simp only [su2Char, Real.cos_pi_sub, su2Char_pi_sub (n + 1) θ, su2Char_pi_sub n θ, pow_succ]
      ring

private lemma su2_sin_mul_sin (a b : ℝ) :
    Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
  linarith [Real.cos_sub a b, Real.cos_add a b]

/-- **Full All-Spin Peter–Weyl Character Orthonormality on Compact `SU(2)`**:
for all spins `m/2, n/2` (`m, n : ℕ`), `∫_{SU(2)} χ_m(U) χ_n(U) dU = δ_{mn}`. -/
theorem su2_peter_weyl_orthonormality (m n : ℕ) :
    su2WeylHaar (fun θ => su2Char m θ * su2Char n θ) = if m = n then 1 else 0 := by
  unfold su2WeylHaar
  have hrew : (fun θ => su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2) =
      fun θ => (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) -
        Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * θ)) := by
    funext θ
    have hprod : su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2 =
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by
      calc su2Char m θ * su2Char n θ * (Real.sin θ) ^ 2
          = (su2Char m θ * Real.sin θ) * (su2Char n θ * Real.sin θ) := by ring
        _ = Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by
          rw [su2Char_mul_sin, su2Char_mul_sin]
    rw [hprod, su2_sin_mul_sin]
    have hsub : ((m : ℝ) + 1) * θ - ((n : ℝ) + 1) * θ = ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ := by
      push_cast; ring
    have hadd : ((m : ℝ) + 1) * θ + ((n : ℝ) + 1) * θ =
        ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ)) * θ := by
      push_cast; ring
    rw [hsub, hadd]; ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    su2_integral_cos_int_mul ((m : ℤ) - (n : ℤ)),
    su2_integral_cos_int_mul ((m : ℤ) + (n : ℤ) + 2)]
  have hsum_ne : (m : ℤ) + (n : ℤ) + 2 ≠ 0 := by omega
  rw [if_neg hsum_ne, sub_zero]
  by_cases hmn : m = n
  · have hdiff : (m : ℤ) - (n : ℤ) = 0 := by omega
    rw [if_pos hmn, if_pos hdiff]
    calc (2 / Real.pi) * ((1 / 2 : ℝ) * Real.pi) = Real.pi / Real.pi := by ring
      _ = 1 := div_self su2_pi_ne_zero
  · have hdiff : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    rw [if_neg hmn, if_neg hdiff]; ring

/-- Every non-trivial irreducible character has zero `SU(2)` Haar average. -/
theorem su2WeylHaar_char_eq_zero {n : ℕ} (hn : n ≠ 0) : su2WeylHaar (su2Char n) = 0 := by
  simpa [su2Char, hn] using su2_peter_weyl_orthonormality n 0

theorem su2WeylHaar_fund_eq_zero : su2WeylHaar (su2Char 1) = 0 :=
  su2WeylHaar_char_eq_zero (by decide)

theorem su2WeylHaar_fund_sq_eq_one : su2WeylHaar (fun θ => (su2Char 1 θ) ^ 2) = 1 := by
  simpa [sq] using su2_peter_weyl_orthonormality 1 1

theorem su2WeylHaar_adj_eq_zero : su2WeylHaar (su2Char 2) = 0 :=
  su2WeylHaar_char_eq_zero (by decide)

theorem su2WeylHaar_adj_sq_eq_one : su2WeylHaar (fun θ => (su2Char 2 θ) ^ 2) = 1 := by
  simpa [sq] using su2_peter_weyl_orthonormality 2 2

theorem su2WeylHaar_fund_mul_adj_eq_zero :
    su2WeylHaar (fun θ => su2Char 1 θ * su2Char 2 θ) = 0 := by
  simpa using su2_peter_weyl_orthonormality 1 2

theorem su2WeylHaar_cos_eq_zero : su2WeylHaar Real.cos = 0 := by
  have h : 2 * su2WeylHaar Real.cos = 0 := by
    rw [← su2WeylHaar_const_mul]; exact su2WeylHaar_fund_eq_zero
  linarith

/-- Second moment of the normalized fundamental trace `(1/2) Tr(U) = cos θ` on `SU(2)`:
`∫_{SU(2)} cos²(θ) dU = 1/4` (half the `U(1)` moment `1/2`, doubling the strong-coupling factor). -/
theorem su2WeylHaar_cos_sq_eq_quarter : su2WeylHaar (fun θ => (Real.cos θ) ^ 2) = 1 / 4 := by
  have h : 4 * su2WeylHaar (fun θ => (Real.cos θ) ^ 2) = 1 := by
    rw [← su2WeylHaar_const_mul]
    have hrew : (fun θ => 4 * (Real.cos θ) ^ 2) = fun θ => (su2Char 1 θ) ^ 2 := by
      funext θ; simp only [su2Char]; ring
    rw [hrew]; exact su2WeylHaar_fund_sq_eq_one
  linarith

/-! ### 3. 2D Non-Abelian `SU(2)` Migdal–Witten Plaquette Integrals & Area Law -/

/-- Single-plaquette `SU(2)` Boltzmann partition integral `Z_p(β) = ∫_{SU(2)} exp(β cos θ) dU`. -/
noncomputable def su2PlaqZ (β : ℝ) : ℝ :=
  su2WeylHaar (fun θ => Real.exp (β * Real.cos θ))

/-- Single-plaquette `SU(2)` fundamental Wilson-loop numerator `W_p(β) = ∫_{SU(2)} cos θ · exp(β cos θ) dU`. -/
noncomputable def su2PlaqW (β : ℝ) : ℝ :=
  su2WeylHaar (fun θ => Real.cos θ * Real.exp (β * Real.cos θ))

/-- Spin-`n/2` character expansion coefficient `c_n(β) = ∫_{SU(2)} χ_n(U) exp(β cos θ) dU`. -/
noncomputable def su2BoltzmannCoeff (n : ℕ) (β : ℝ) : ℝ :=
  su2WeylHaar (fun θ => su2Char n θ * Real.exp (β * Real.cos θ))

theorem su2BoltzmannCoeff_zero (β : ℝ) : su2BoltzmannCoeff 0 β = su2PlaqZ β := by
  simp [su2BoltzmannCoeff, su2PlaqZ, su2Char]

theorem su2BoltzmannCoeff_one (β : ℝ) : su2BoltzmannCoeff 1 β = 2 * su2PlaqW β := by
  unfold su2BoltzmannCoeff su2PlaqW
  rw [← su2WeylHaar_const_mul]; congr 1; funext θ; simp only [su2Char]; ring

theorem su2PlaqZ_zero : su2PlaqZ 0 = 1 := by simp [su2PlaqZ, su2WeylHaar_const]
theorem su2PlaqW_zero : su2PlaqW 0 = 0 := by simpa [su2PlaqW] using su2WeylHaar_cos_eq_zero

theorem su2PlaqZ_pos (β : ℝ) : 0 < su2PlaqZ β :=
  su2WeylHaar_pos_of_continuous_nonneg (by fun_prop) (fun _ _ => (Real.exp_pos _).le)
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.exp_pos _⟩

private lemma su2_two_mul_plaqW (β : ℝ) :
    2 * su2PlaqW β =
      su2WeylHaar (fun θ => Real.cos θ * (Real.exp (β * Real.cos θ) - Real.exp (-β * Real.cos θ))) := by
  have hrefl : su2PlaqW β = su2WeylHaar (fun θ => -Real.cos θ * Real.exp (-β * Real.cos θ)) := by
    simpa [su2PlaqW, Real.cos_pi_sub, mul_neg, neg_mul] using
      (su2WeylHaar_reflect_pi (fun θ => Real.cos θ * Real.exp (β * Real.cos θ))).symm
  rw [two_mul]; nth_rw 2 [hrefl]; unfold su2PlaqW
  rw [← su2WeylHaar_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1; funext θ; ring

theorem su2PlaqW_pos_of_pos (β : ℝ) (hβ : 0 < β) : 0 < su2PlaqW β := by
  suffices h : 0 < 2 * su2PlaqW β by linarith
  rw [su2_two_mul_plaqW]
  refine su2WeylHaar_pos_of_continuous_nonneg (by fun_prop) (fun θ _ => ?_)
    ⟨Real.pi / 3, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  · rcases le_total 0 (Real.cos θ) with hc | hc
    · exact mul_nonneg hc (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  · rw [Real.cos_pi_div_three]
    exact mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))

theorem su2PlaqW_lt_su2PlaqZ (β : ℝ) : su2PlaqW β < su2PlaqZ β := by
  have hpos : 0 < su2PlaqZ β - su2PlaqW β := by
    rw [show su2PlaqZ β - su2PlaqW β =
        su2WeylHaar (fun θ => (1 - Real.cos θ) * Real.exp (β * Real.cos θ)) by
      unfold su2PlaqZ su2PlaqW
      rw [← su2WeylHaar_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      congr 1; funext θ; ring]
    exact su2WeylHaar_pos_of_continuous_nonneg (by fun_prop)
      (fun θ _ => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) (Real.exp_pos _).le)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
        rw [Real.cos_pi_div_two]; exact mul_pos (by norm_num) (Real.exp_pos _)⟩
  linarith

/-- Non-perturbative lower bound `1 ≤ Z_p(β)` from `ℤ₂` center pairing `θ ↔ π - θ`. -/
theorem su2PlaqZ_ge_one (β : ℝ) : 1 ≤ su2PlaqZ β := by
  have hrefl : su2PlaqZ β = su2WeylHaar (fun θ => Real.exp (-β * Real.cos θ)) := by
    simpa [su2PlaqZ, Real.cos_pi_sub, mul_neg, neg_mul] using
      (su2WeylHaar_reflect_pi (fun θ => Real.exp (β * Real.cos θ))).symm
  have hle : su2WeylHaar (fun _ => (2 : ℝ)) ≤ 2 * su2PlaqZ β := by
    rw [two_mul]; nth_rw 2 [hrefl]; unfold su2PlaqZ
    rw [← su2WeylHaar_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine su2WeylHaar_mono ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => ?_
    have hprod : Real.exp (β * Real.cos θ) * Real.exp (-β * Real.cos θ) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp (β * Real.cos θ) - 1), Real.exp_pos (β * Real.cos θ)]
  rw [su2WeylHaar_const] at hle; linarith

/-- Non-perturbative strong-coupling upper bound `W_p(β) ≤ (β / 4) * exp β` for all `β ≥ 0`,
derived from the `SU(2)` second moment `∫ cos² θ dU = 1 / 4`. -/
theorem su2PlaqW_le_quarter_beta_exp (β : ℝ) (hβ : 0 ≤ β) :
    su2PlaqW β ≤ (β / 4) * Real.exp β := by
  have hstep : 2 * su2PlaqW β ≤ su2WeylHaar (fun θ => (2 * β * Real.exp β) * (Real.cos θ) ^ 2) := by
    rw [su2_two_mul_plaqW]
    refine su2WeylHaar_mono ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => ?_
    set t := β * |Real.cos θ|
    have htβ : t ≤ β := by
      simpa [t] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hβ
    have h2 : Real.exp t - Real.exp (-t) ≤ 2 * t * Real.exp t := by
      have h1 : 1 - Real.exp (-2 * t) ≤ 2 * t := by linarith [Real.add_one_le_exp (-2 * t)]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      have hexp : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hsymm : Real.cos θ * (Real.exp (β * Real.cos θ) - Real.exp (-β * Real.cos θ)) =
        |Real.cos θ| * (Real.exp t - Real.exp (-t)) := by
      rcases le_total 0 (Real.cos θ) with hc | hc
      · simp [t, abs_of_nonneg hc]
      · simp [t, abs_of_nonpos hc, mul_neg, neg_mul]; ring
    have hsq : |Real.cos θ| * |Real.cos θ| = (Real.cos θ) ^ 2 := by rw [← sq, sq_abs]
    calc Real.cos θ * (Real.exp (β * Real.cos θ) - Real.exp (-β * Real.cos θ))
        ≤ |Real.cos θ| * (2 * t * Real.exp t) := by
          rw [hsymm]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = 2 * β * Real.exp t * (Real.cos θ) ^ 2 := by dsimp [t]; rw [← hsq]; ring
      _ ≤ 2 * β * Real.exp β * (Real.cos θ) ^ 2 := by gcongr
  rw [su2WeylHaar_const_mul, su2WeylHaar_cos_sq_eq_quarter] at hstep; linarith

/-! ### 4. 2D `SU(2)` Axial-Gauge Plaquette Factorization & Exact Wilson Area Law -/

/-- Exact `n`-fold independent `SU(2)` Weyl Haar probability integral over `[0, π]^n`
(modeling `n` decoupled plaquette class angles in 2D axial gauge). -/
noncomputable def su2WeylHaarN : ∀ (n : ℕ), ((Fin n → ℝ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n + 1, F => su2WeylHaar (fun θ => su2WeylHaarN n (fun xs => F (Fin.cons θ xs)))

private lemma su2_haarN_const_mul (n : ℕ) (c : ℝ) (F : (Fin n → ℝ) → ℝ) :
    su2WeylHaarN n (fun xs => c * F xs) = c * su2WeylHaarN n F := by
  induction n with | zero => rfl | succ n ih => simp [su2WeylHaarN, ih, su2WeylHaar_const_mul]

/-- Exact Fubini factorization of `su2WeylHaarN` on product class functions. -/
theorem su2WeylHaarN_prod {n : ℕ} (f : Fin n → ℝ → ℝ) :
    su2WeylHaarN n (fun xs => ∏ i : Fin n, f i (xs i)) = ∏ i : Fin n, su2WeylHaar (f i) := by
  induction n with
  | zero => simp [su2WeylHaarN]
  | succ n ih =>
      simp only [su2WeylHaarN, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp_rw [su2_haarN_const_mul, ih, su2WeylHaar_mul_const]

/-- 2D `SU(2)` axial-gauge partition function over `Lx × Ly` decoupled plaquettes. -/
noncomputable def su2AxialPartitionFn (Lx Ly : ℕ) (β : ℝ) : ℝ :=
  su2WeylHaarN (Lx * Ly) (fun θs => ∏ i : Fin (Lx * Ly), Real.exp (β * Real.cos (θs i)))

/-- Exact 2D `SU(2)` axial-gauge partition function `Z = Z_p(β)^(Lx * Ly)`. -/
theorem su2AxialPartitionFn_exact (Lx Ly : ℕ) (β : ℝ) :
    su2AxialPartitionFn Lx Ly β = (su2PlaqZ β) ^ (Lx * Ly) := by
  unfold su2AxialPartitionFn
  rw [su2WeylHaarN_prod (fun _ θ => Real.exp (β * Real.cos θ))]; simp [su2PlaqZ]

/-- 2D `SU(2)` fundamental string tension `σ_{SU(2)}(β) = -log (W_p(β) / Z_p(β))`. -/
noncomputable def su2StringTension2D (β : ℝ) : ℝ :=
  -Real.log (su2PlaqW β / su2PlaqZ β)

/-- 2D `SU(2)` Migdal–Witten axial-gauge fundamental Wilson loop expectation on an `R × T` rectangle:
`⟨(1/2) Tr(W_{R×T})⟩ = (W_p(β) / Z_p(β))^(R * T)`. -/
noncomputable def su2WilsonLoop2D (R T : ℕ) (β : ℝ) : ℝ :=
  (su2PlaqW β / su2PlaqZ β) ^ (R * T)

/-- Exact multi-plaquette axial-gauge fundamental Wilson expectation on any `S ⊆ Fin (Lx * Ly)`. -/
theorem su2AxialWilsonExpectation_exact (Lx Ly : ℕ) (β : ℝ) (S : Finset (Fin (Lx * Ly))) :
    su2WeylHaarN (Lx * Ly)
      (fun θs => (∏ i ∈ S, Real.cos (θs i)) * ∏ i : Fin (Lx * Ly), Real.exp (β * Real.cos (θs i))) /
      su2AxialPartitionFn Lx Ly β =
      (su2PlaqW β / su2PlaqZ β) ^ S.card := by
  have hprod : (fun θs : Fin (Lx * Ly) → ℝ =>
      (∏ i ∈ S, Real.cos (θs i)) * ∏ i : Fin (Lx * Ly), Real.exp (β * Real.cos (θs i))) =
      fun θs => ∏ i : Fin (Lx * Ly),
        (if i ∈ S then Real.cos (θs i) * Real.exp (β * Real.cos (θs i))
         else Real.exp (β * Real.cos (θs i))) := by
    funext θs
    have hsplit : ∏ i : Fin (Lx * Ly), (if i ∈ S then Real.cos (θs i) else 1) =
        ∏ i ∈ S, Real.cos (θs i) := by simp [Finset.prod_ite_mem]
    rw [← hsplit, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> ring
  rw [hprod, su2WeylHaarN_prod (fun i θ => if i ∈ S then Real.cos θ * Real.exp (β * Real.cos θ)
    else Real.exp (β * Real.cos θ)), su2AxialPartitionFn_exact]
  have hnum : (∏ i : Fin (Lx * Ly),
      su2WeylHaar (fun θ => if i ∈ S then Real.cos θ * Real.exp (β * Real.cos θ)
        else Real.exp (β * Real.cos θ))) =
      (su2PlaqW β) ^ S.card * (su2PlaqZ β) ^ (Lx * Ly - S.card) := by
    have heq : (∏ i : Fin (Lx * Ly),
        su2WeylHaar (fun θ => if i ∈ S then Real.cos θ * Real.exp (β * Real.cos θ)
          else Real.exp (β * Real.cos θ))) =
        ∏ i : Fin (Lx * Ly), (if i ∈ S then su2PlaqW β else su2PlaqZ β) :=
      Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
    rw [heq, Finset.prod_ite]
    have h1 : (Finset.univ.filter (fun i : Fin (Lx * Ly) => i ∈ S)) = S := by ext i; simp
    have h2 : (Finset.univ.filter (fun i : Fin (Lx * Ly) => i ∉ S)).card = Lx * Ly - S.card := by
      rw [show Finset.univ.filter (fun i : Fin (Lx * Ly) => i ∉ S) = Sᶜ by ext i; simp,
        Finset.card_compl, Fintype.card_fin]
    rw [Finset.prod_const, Finset.prod_const, h1, h2]
  rw [hnum]
  have hle : S.card ≤ Lx * Ly := by simpa using Finset.card_le_univ S
  have hZ : su2PlaqZ β ≠ 0 := (su2PlaqZ_pos β).ne'
  rw [div_pow, eq_div_iff (pow_ne_zero _ hZ), div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ hZ), mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

/-- **2D Non-Abelian `SU(2)` Migdal–Witten Wilson Area Law & Strict Strong-Coupling Confinement**:
for every inverse coupling `β > 0`:
`0 < W_p(β) / Z_p(β) < 1`, `0 < su2StringTension2D β`, exact area law
`su2WilsonLoop2D R T β = exp (-su2StringTension2D β * (R * T))`, and
`log (4 / β) - β ≤ su2StringTension2D β` (exceeding 2D `U(1)`'s `log (2 / β) - β` by `log 2`). -/
theorem su2_2d_wilson_area_law_and_string_tension {β : ℝ} (hβ : 0 < β) :
    (0 < su2PlaqW β / su2PlaqZ β ∧ su2PlaqW β / su2PlaqZ β < 1) ∧
    0 < su2StringTension2D β ∧
    (∀ R T : ℕ, su2WilsonLoop2D R T β = Real.exp (-su2StringTension2D β * (R * T : ℝ))) ∧
    Real.log (4 / β) - β ≤ su2StringTension2D β := by
  have hZ := su2PlaqZ_pos β
  have hW := su2PlaqW_pos_of_pos β hβ
  have hpos : 0 < su2PlaqW β / su2PlaqZ β := div_pos hW hZ
  have hlt : su2PlaqW β / su2PlaqZ β < 1 := (div_lt_one hZ).mpr (su2PlaqW_lt_su2PlaqZ β)
  have hsigma : 0 < su2StringTension2D β := by
    unfold su2StringTension2D; linarith [Real.log_neg hpos hlt]
  have harea : ∀ R T : ℕ,
      su2WilsonLoop2D R T β = Real.exp (-su2StringTension2D β * (R * T : ℝ)) := by
    intro R T; unfold su2WilsonLoop2D su2StringTension2D; rw [neg_neg]
    conv_lhs => rw [← Real.exp_log hpos]
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hratio : su2PlaqW β / su2PlaqZ β ≤ (β / 4) * Real.exp β :=
    (div_le_div_of_nonneg_left hW.le zero_lt_one (su2PlaqZ_ge_one β)).trans <| by
      simpa using su2PlaqW_le_quarter_beta_exp β hβ.le
  have hlog : Real.log (su2PlaqW β / su2PlaqZ β) ≤ Real.log (β / 4) + β := by
    calc Real.log (su2PlaqW β / su2PlaqZ β)
        ≤ Real.log ((β / 4) * Real.exp β) := Real.log_le_log hpos hratio
      _ = Real.log (β / 4) + β := by
          rw [Real.log_mul (by positivity) (Real.exp_pos β).ne', Real.log_exp]
  have hinv : Real.log (β / 4) = -Real.log (4 / β) := by rw [← Real.log_inv, inv_div]
  exact ⟨⟨hpos, hlt⟩, hsigma, harea, by unfold su2StringTension2D; linarith⟩

/-- The `SU(2)` strong-coupling string-tension lower bound exceeds the `U(1)` bound `log(2/β) - β`
by exactly `log 2 > 0`. -/
theorem su2_strong_coupling_bound_exceeds_u1 {β : ℝ} (hβ : 0 < β) :
    Real.log (4 / β) - β = (Real.log (2 / β) - β) + Real.log 2 := by
  have h : (4 : ℝ) / β = (2 / β) * 2 := by ring
  rw [h, Real.log_mul (by positivity) (by norm_num)]; ring

end EverythingIsALie.LatticeGauge
