/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import EverythingIsALie.Gauge.Solitons.ThooftTensorsAndBogomolny

/-!
# 4D Euclidean SU(2) Yang-Mills BPST Instantons and Anti-Instantons

First-principles analytic formalization of Belavin-Polyakov-Schwartz-Tyupkin (BPST)
instantons and anti-instantons on four-dimensional Euclidean space `Fin 4 → ℝ`:

1. Analytic Fréchet derivatives (`HasFDerivAt`) and coordinate partial derivatives
   of the BPST gauge potential `A_μ^a(x) = 2 (∑_ν η^a_{μν} x_ν) / (‖x‖² + ρ²)`
   (and anti-instanton `Ā_μ^a` with `η̄^a_{μν}`).
2. Exact closed-form curvature `F_{μν}^a(x) = -(4 ρ² / (‖x‖² + ρ²)²) η^a_{μν}`
   (and `η̄^a_{μν}`), exact self-duality / anti-self-duality, and exact Yang-Mills
   equations of motion `D_μ F_{μν}^a = 0` for all `x : Fin 4 → ℝ` and `ρ > 0`.
3. Exact 4D Lebesgue integration via Schwinger parametrization and Tonelli's theorem,
   proving `∫_{ℝ⁴} (‖x‖² + ρ²)⁻⁴ dx = π² / (6 ρ⁴)`, hence `S_YM = 8 π²` and `Q = ±1`
   independently of the instanton scale `ρ > 0`, saturating the 4D integral
   Bogomolny bound.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BPSTInstanton4D

open scoped BigOperators ENNReal
open MeasureTheory Real Set

/-! ## Section 1: BPST Potentials, Fréchet Derivatives, Curvature, and YM EOM -/

/-- Squared Euclidean norm `r²(x) = ∑_{μ : Fin 4} x_μ²`. -/
def r2 (x : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, (x μ) ^ 2

lemma r2_nonneg (x : Fin 4 → ℝ) : 0 ≤ r2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma r2_add_sq_pos {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) : 0 < r2 x + ρ ^ 2 :=
  add_pos_of_nonneg_of_pos (r2_nonneg x) (sq_pos_of_pos hρ)

private lemma continuous_r2 : Continuous r2 := by unfold r2; fun_prop
private lemma measurable_r2 : Measurable r2 := continuous_r2.measurable

/-- Coordinate partial derivative `∂_μ f(x)` along the `μ`-th Euclidean axis. -/
def partialDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x μ t)) (x μ)

lemma hasDerivAt_update (x : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => Function.update x μ t) (Pi.single μ (1 : ℝ)) (x μ) := by
  have heq : (fun t : ℝ => Function.update x μ t) =
      fun t : ℝ => x + (t - x μ) • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) := by
    funext t ν; by_cases h : ν = μ <;> simp [Function.update, h]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => (t - x μ) • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ))
      ((1 : ℝ) • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)) (x μ) :=
    ((hasDerivAt_id' (x μ)).sub_const (x μ)).smul_const (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)
  simpa using h1.const_add x

lemma partialDeriv_of_hasFDerivAt {f : (Fin 4 → ℝ) → ℝ}
    {f' : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ} (hf : HasFDerivAt f f' x) (μ : Fin 4) :
    partialDeriv μ f x = f' (Pi.single μ (1 : ℝ)) := by
  have hf' : HasFDerivAt f f' (Function.update x μ (x μ)) := by
    simpa [Function.update_eq_self] using hf
  exact (hf'.comp_hasDerivAt (x μ) (hasDerivAt_update x μ)).deriv

/-- Unified BPST gauge potential: `sd = true` is the instanton `A_μ^a`,
`sd = false` is the anti-instanton `Ā_μ^a`. -/
def bpstPotential (sd : Bool) (ρ : ℝ) (a : Fin 3) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  2 * (∑ ν : Fin 4, thooftTensor sd a μ ν * x ν) / (r2 x + ρ ^ 2)

/-- BPST 1-instanton gauge potential `A_μ^a(x) = 2 (∑_ν η^a_{μν} x_ν) / (r²(x) + ρ²)`. -/
def bpstA (ρ : ℝ) (a : Fin 3) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ := bpstPotential true ρ a μ x

/-- BPST 1-anti-instanton gauge potential `Ā_μ^a(x) = 2 (∑_ν η̄^a_{μν} x_ν) / (r²(x) + ρ²)`. -/
def bpstAntiA (ρ : ℝ) (a : Fin 3) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ := bpstPotential false ρ a μ x

/-- Non-abelian `SU(2)` Yang-Mills curvature tensor
`F_{μν}^a = ∂_μ A_ν^a - ∂_ν A_μ^a + ∑_{b,c} ε_{abc} A_μ^b A_ν^c`. -/
def ymCurvature (A : Fin 3 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  partialDeriv μ (A a ν) x - partialDeriv ν (A a μ) x +
    ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A b μ x * A c ν x

/-- BPST instanton curvature tensor `F_{μν}^a`. -/
def bpstF (ρ : ℝ) (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ := ymCurvature (bpstA ρ) a μ ν x

/-- BPST anti-instanton curvature tensor `F̄_{μν}^a`. -/
def bpstAntiF (ρ : ℝ) (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ymCurvature (bpstAntiA ρ) a μ ν x

/-- Left-hand side of the Yang-Mills equations of motion `(D_μ F_{μν})^a`. -/
def ymEOM (A : Fin 3 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (a : Fin 3) (ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, partialDeriv μ (ymCurvature A a μ ν) x +
    ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A b μ x * ymCurvature A c μ ν x

/-- Coordinate projection linear map `(Fin 4 → ℝ) →L[ℝ] ℝ`. -/
private abbrev coordProj (l : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) l

private lemma hasFDerivAt_div_real {f g : (Fin 4 → ℝ) → ℝ}
    {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      (f x • (-(g x ^ 2)⁻¹ • g') + (g x)⁻¹ • f') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
  have hdiv : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ :=
    funext fun y => div_eq_mul_inv _ _
  rw [hdiv]
  exact hf.fun_mul hinv

private lemma hasFDerivAt_r2 (x : Fin 4 → ℝ) :
    HasFDerivAt r2 (∑ l : Fin 4, (2 * x l) • coordProj l) x := by
  have hterm : ∀ l : Fin 4,
      HasFDerivAt (fun y : Fin 4 → ℝ => (y l) ^ 2) ((2 * x l) • coordProj l) x := fun l => by
    simpa [pow_one, two_mul, add_smul] using (coordProj l).hasFDerivAt.pow 2
  exact HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)

/-- Exact analytic Fréchet derivative of the BPST gauge potential on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_bpstPotential (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (a : Fin 3) (μ : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (bpstPotential sd ρ a μ)
      ((2 * ∑ l : Fin 4, thooftTensor sd a μ l * x l) •
          (-((r2 x + ρ ^ 2) ^ 2)⁻¹ • (∑ l : Fin 4, (2 * x l) • coordProj l)) +
        (r2 x + ρ ^ 2)⁻¹ •
          ((2 : ℝ) • ∑ l : Fin 4, thooftTensor sd a μ l • coordProj l)) x := by
  have hnum : HasFDerivAt (fun y : Fin 4 → ℝ => 2 * ∑ l : Fin 4, thooftTensor sd a μ l * y l)
      ((2 : ℝ) • ∑ l : Fin 4, thooftTensor sd a μ l • coordProj l) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun l _ => (coordProj l).hasFDerivAt.const_mul _)).const_mul 2
  exact hasFDerivAt_div_real hnum ((hasFDerivAt_r2 x).add_const (ρ ^ 2)) (r2_add_sq_pos hρ x).ne'

theorem partialDeriv_bpstPotential (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (bpstPotential sd ρ a ν) x =
      (2 * thooftTensor sd a ν μ * (r2 x + ρ ^ 2) -
        4 * x μ * (∑ l : Fin 4, thooftTensor sd a ν l * x l)) / (r2 x + ρ ^ 2) ^ 2 := by
  have hD : r2 x + ρ ^ 2 ≠ 0 := (r2_add_sq_pos hρ x).ne'
  rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_bpstPotential sd hρ a ν x) μ]
  simp [coordProj, Pi.single_apply]
  field_simp [hD]; ring

/-- Exact closed-form BPST curvature for both instanton (`sd = true`) and
anti-instanton (`sd = false`). -/
theorem bpstPotential_curvature_eq (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurvature (bpstPotential sd ρ) a μ ν x =
      -(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftTensor sd a μ ν := by
  have hD : r2 x + ρ ^ 2 ≠ 0 := (r2_add_sq_pos hρ x).ne'
  simp only [ymCurvature, partialDeriv_bpstPotential sd hρ]
  have hnl :
      ∑ b : Fin 3, ∑ c : Fin 3,
          eps3 a b c * bpstPotential sd ρ b μ x * bpstPotential sd ρ c ν x =
        4 * (∑ b : Fin 3, ∑ c : Fin 3,
          eps3 a b c * (∑ α : Fin 4, thooftTensor sd b μ α * x α) *
            (∑ β : Fin 4, thooftTensor sd c ν β * x β)) / (r2 x + ρ ^ 2) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [bpstPotential]
    field_simp [hD]
    ring
  rw [hnl, thooft_quadratic_cancel sd a μ ν x, thooftTensor_skew sd a μ ν]
  change (2 * -thooftTensor sd a μ ν * (r2 x + ρ ^ 2) -
        4 * x μ * ∑ l : Fin 4, thooftTensor sd a ν l * x l) / (r2 x + ρ ^ 2) ^ 2 -
      (2 * thooftTensor sd a μ ν * (r2 x + ρ ^ 2) -
        4 * x ν * ∑ l : Fin 4, thooftTensor sd a μ l * x l) / (r2 x + ρ ^ 2) ^ 2 +
      4 * (thooftTensor sd a μ ν * r2 x +
        x μ * ∑ α : Fin 4, thooftTensor sd a ν α * x α -
        x ν * ∑ α : Fin 4, thooftTensor sd a μ α * x α) / (r2 x + ρ ^ 2) ^ 2 = _
  field_simp [hD]
  ring

theorem bpstF_eq {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    bpstF ρ a μ ν x = -(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftEta a μ ν :=
  bpstPotential_curvature_eq true hρ a μ ν x

theorem bpstAntiF_eq {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    bpstAntiF ρ a μ ν x = -(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftEtaBar a μ ν :=
  bpstPotential_curvature_eq false hρ a μ ν x

theorem bpstF_skew {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (x : Fin 4 → ℝ) :
    IsSkew2Form (fun μ ν => bpstF ρ a μ ν x) := by
  intro μ ν
  dsimp only
  rw [bpstF_eq hρ, bpstF_eq hρ, thooftEta_skew a μ ν]; ring

theorem bpstAntiF_skew {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (x : Fin 4 → ℝ) :
    IsSkew2Form (fun μ ν => bpstAntiF ρ a μ ν x) := by
  intro μ ν
  dsimp only
  rw [bpstAntiF_eq hρ, bpstAntiF_eq hρ, thooftEtaBar_skew a μ ν]; ring

theorem hodgeStar2_bpstF {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (x : Fin 4 → ℝ) :
    hodgeStar2 (fun μ ν => bpstF ρ a μ ν x) = fun μ ν => bpstF ρ a μ ν x := by
  have heq : (fun μ ν => bpstF ρ a μ ν x) =
      fun μ ν => (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2)) * thooftEta a μ ν := by
    funext μ ν; exact bpstF_eq hρ a μ ν x
  rw [heq, hodgeStar2_smul, hodgeStar2_thooftEta]

theorem hodgeStar2_bpstAntiF {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (x : Fin 4 → ℝ) :
    hodgeStar2 (fun μ ν => bpstAntiF ρ a μ ν x) = -(fun μ ν => bpstAntiF ρ a μ ν x) := by
  have heq : (fun μ ν => bpstAntiF ρ a μ ν x) =
      fun μ ν => (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2)) * thooftEtaBar a μ ν := by
    funext μ ν; exact bpstAntiF_eq hρ a μ ν x
  rw [heq, hodgeStar2_smul, hodgeStar2_thooftEtaBar]
  funext μ ν; simp

/-- Exact Yang-Mills equations of motion `D_μ F_{μν}^a = 0` for both the BPST
instanton and anti-instanton at every `x : Fin 4 → ℝ` and scale `ρ > 0`. -/
theorem bpstPotential_ym_eom (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (a : Fin 3) (ν : Fin 4) (x : Fin 4 → ℝ) :
    ymEOM (bpstPotential sd ρ) a ν x = 0 := by
  have hD : r2 x + ρ ^ 2 ≠ 0 := (r2_add_sq_pos hρ x).ne'
  have hderiv : ∀ μ : Fin 4,
      partialDeriv μ (ymCurvature (bpstPotential sd ρ) a μ ν) x =
        (16 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 3) * (x μ * thooftTensor sd a μ ν) := by
    intro μ
    have hfun : ymCurvature (bpstPotential sd ρ) a μ ν =
        fun y => -(4 * ρ ^ 2 * thooftTensor sd a μ ν) / (r2 y + ρ ^ 2) ^ 2 := by
      funext y; rw [bpstPotential_curvature_eq sd hρ]; ring
    rw [hfun]
    have hden2 := ((hasFDerivAt_r2 x).add_const (ρ ^ 2)).pow 2
    have hf := hasFDerivAt_div_real
      (hasFDerivAt_const (-(4 * ρ ^ 2 * thooftTensor sd a μ ν)) x) hden2 (pow_ne_zero 2 hD)
    rw [partialDeriv_of_hasFDerivAt hf μ]
    simp [coordProj, Pi.single_apply]
    field_simp [hD]; ring
  have htr : ∀ l : Fin 4,
      ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
        eps3 a b c * thooftTensor sd b μ l * thooftTensor sd c μ ν =
      2 * thooftTensor sd a l ν := by
    intro l
    have hI : ∀ sd : Bool, ∀ a : Fin 3, ∀ l ν : Fin 4,
        ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
          eps3Int a b c * thooftInt sd b μ l * thooftInt sd c μ ν =
        2 * thooftInt sd a l ν := by decide
    have hR := congrArg (Int.cast (R := ℝ)) (hI sd a l ν)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hR
    exact hR
  have hswap :
      ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, ∑ l : Fin 4,
          x l * (eps3 a b c * thooftTensor sd b μ l * thooftTensor sd c μ ν) =
        ∑ l : Fin 4, x l * (2 * thooftTensor sd a l ν) := by
    calc ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, ∑ l : Fin 4,
            x l * (eps3 a b c * thooftTensor sd b μ l * thooftTensor sd c μ ν)
        = ∑ l : Fin 4, ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
            x l * (eps3 a b c * thooftTensor sd b μ l * thooftTensor sd c μ ν) := by
              trans ∑ μ : Fin 4, ∑ l : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
                  x l * (eps3 a b c * thooftTensor sd b μ l * thooftTensor sd c μ ν)
              · refine Finset.sum_congr rfl fun μ _ => ?_
                trans ∑ b : Fin 3, ∑ l : Fin 4, ∑ c : Fin 3,
                    x l * (eps3 a b c * thooftTensor sd b μ l * thooftTensor sd c μ ν)
                · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
                · exact Finset.sum_comm
              · exact Finset.sum_comm
      _ = ∑ l : Fin 4, x l * (2 * thooftTensor sd a l ν) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp_rw [← Finset.mul_sum]; rw [htr l]
  have hcomm :
      ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
          eps3 a b c * bpstPotential sd ρ b μ x * ymCurvature (bpstPotential sd ρ) c μ ν x =
        -(16 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 3) * ∑ l : Fin 4, x l * thooftTensor sd a l ν := by
    have hterm : ∀ μ : Fin 4, ∀ b c : Fin 3,
        eps3 a b c * bpstPotential sd ρ b μ x * ymCurvature (bpstPotential sd ρ) c μ ν x =
          -(8 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 3) *
            ∑ l : Fin 4, x l * (eps3 a b c * thooftTensor sd b μ l * thooftTensor sd c μ ν) := by
      intro μ b c
      rw [bpstPotential_curvature_eq sd hρ]
      simp only [bpstPotential]
      have hfac :
          eps3 a b c * (2 * (∑ l : Fin 4, thooftTensor sd b μ l * x l) / (r2 x + ρ ^ 2)) *
              (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftTensor sd c μ ν) =
            (-(8 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 3) * (eps3 a b c * thooftTensor sd c μ ν)) *
              ∑ l : Fin 4, thooftTensor sd b μ l * x l := by
        field_simp [hD]; ring
      rw [hfac, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hswap]
    have h2 : ∑ l : Fin 4, x l * (2 * thooftTensor sd a l ν) =
        2 * ∑ l : Fin 4, x l * thooftTensor sd a l ν := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h2]; ring
  simp only [ymEOM, hderiv, ← Finset.mul_sum, hcomm]
  ring

theorem bpst_ym_eom {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (ν : Fin 4) (x : Fin 4 → ℝ) :
    ymEOM (bpstA ρ) a ν x = 0 :=
  bpstPotential_ym_eom true hρ a ν x

theorem bpstAnti_ym_eom {ρ : ℝ} (hρ : 0 < ρ) (a : Fin 3) (ν : Fin 4) (x : Fin 4 → ℝ) :
    ymEOM (bpstAntiA ρ) a ν x = 0 :=
  bpstPotential_ym_eom false hρ a ν x

/-! ## Section 2: Exact 4D Lebesgue Integration (`S_YM = 8 π²`, `Q = ±1`) -/

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-(r * s))) (Ioi 0) := by
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (((n + 1 : ℕ) : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity)
  have hcomp : IntegrableOn
      (fun s : ℝ => Real.exp (-(r * s)) * (r * s) ^ (((n + 1 : ℕ) : ℝ) - 1)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => Real.exp (-t) * t ^ (((n + 1 : ℕ) : ℝ) - 1)) 0 hr).mpr (by simpa using hG)
    simpa [mul_zero] using this
  have hscaled : IntegrableOn
      (fun s : ℝ => (1 / r ^ n) * (Real.exp (-(r * s)) * (r * s) ^ (((n + 1 : ℕ) : ℝ) - 1)))
      (Ioi 0) := hcomp.const_mul (1 / r ^ n)
  refine hscaled.congr_fun (fun s _ => ?_) measurableSet_Ioi
  dsimp only
  have hpow : (r * s) ^ (((n + 1 : ℕ) : ℝ) - 1) = r ^ n * s ^ n := by
    rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow]
  rw [hpow]
  field_simp [hr.ne']

private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ s : ℝ in Ioi 0, s ^ n * Real.exp (-(r * s)) = (n.factorial : ℝ) / r ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n + 1 : ℕ) : ℝ)) (r := r)
    (by positivity) hr
  have hlhs : ∫ s : ℝ in Ioi 0, s ^ n * Real.exp (-(r * s)) =
      ∫ s : ℝ in Ioi 0, s ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(r * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hlhs, h, Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
    one_div_pow]
  ring

private lemma lintegral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s ^ n * Real.exp (-(r * s))) =
      ENNReal.ofReal ((n.factorial : ℝ) / r ^ (n + 1)) := by
  rw [← integral_pow_mul_exp_neg_mul_Ioi n hr]
  refine (ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_exp_neg_mul_Ioi n hr) ?_).symm
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
  exact mul_nonneg (pow_nonneg hs.le n) (Real.exp_pos _).le

private lemma lintegral_six_div_r2_add_sq_pow_four {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (6 / (r2 x + ρ ^ 2) ^ 4) =
      ENNReal.ofReal (Real.pi ^ 2 / ρ ^ 4) := by
  let μs : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : (Fin 4 → ℝ) → ℝ → ℝ≥0∞ :=
    fun x s => ENNReal.ofReal (s ^ 3 * Real.exp (-((r2 x + ρ ^ 2) * s)))
  have hg_meas : Measurable (Function.uncurry g) := by
    have hr2_fst : Measurable (fun p : (Fin 4 → ℝ) × ℝ => r2 p.1) :=
      measurable_r2.comp measurable_fst
    unfold g Function.uncurry
    fun_prop
  have hLHS : ∀ x : Fin 4 → ℝ,
      ∫⁻ s : ℝ, g x s ∂μs = ENNReal.ofReal (6 / (r2 x + ρ ^ 2) ^ 4) := by
    intro x
    have h := lintegral_pow_mul_exp_neg_mul_Ioi 3 (r2_add_sq_pos hρ x)
    simpa [g, μs, Nat.factorial] using h
  have hRHS_inner : ∀ s : ℝ, s ∈ Ioi (0 : ℝ) →
      ∫⁻ x : Fin 4 → ℝ, g x s =
        ENNReal.ofReal (Real.pi ^ 2 * (s * Real.exp (-(ρ ^ 2 * s)))) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hfactor : ∀ x : Fin 4 → ℝ,
        g x s = ENNReal.ofReal (s ^ 3 * Real.exp (-(ρ ^ 2 * s))) *
          ENNReal.ofReal (∏ μ : Fin 4, Real.exp (-s * (x μ) ^ 2)) := by
      intro x
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_sum]
      have hexp : -(ρ ^ 2 * s) + ∑ μ : Fin 4, -s * (x μ) ^ 2 = -((r2 x + ρ ^ 2) * s) := by
        simp only [r2, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      rw [mul_assoc, ← Real.exp_add, hexp]
    simp_rw [hfactor]
    rw [lintegral_const_mul _ (by fun_prop)]
    have hint_prod : Integrable (fun x : Fin 4 → ℝ => ∏ μ : Fin 4, Real.exp (-s * (x μ) ^ 2)) :=
      Integrable.fintype_prod (fun _ : Fin 4 => integrable_exp_neg_mul_sq hs0)
    have hlprod :
        ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (∏ μ : Fin 4, Real.exp (-s * (x μ) ^ 2)) =
          ENNReal.ofReal (∫ x : Fin 4 → ℝ, ∏ μ : Fin 4, Real.exp (-s * (x μ) ^ 2)) :=
      (ofReal_integral_eq_lintegral_ofReal hint_prod
        (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).symm
    rw [hlprod,
      integral_fintype_prod_volume_eq_pow (f := fun t : ℝ => Real.exp (-s * t ^ 2)),
      integral_gaussian, Fintype.card_fin]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : (√(Real.pi / s)) ^ 4 = Real.pi ^ 2 / s ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_pos Real.pi_pos hs0).le, div_pow]
    rw [hsq]
    field_simp [hs0.ne']
  calc ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (6 / (r2 x + ρ ^ 2) ^ 4)
      = ∫⁻ x : Fin 4 → ℝ, ∫⁻ s : ℝ, g x s ∂μs := by simp_rw [hLHS]
    _ = ∫⁻ s : ℝ, (∫⁻ x : Fin 4 → ℝ, g x s) ∂μs :=
        lintegral_lintegral_swap hg_meas.aemeasurable
    _ = ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (Real.pi ^ 2 * (s * Real.exp (-(ρ ^ 2 * s)))) :=
        setLIntegral_congr_fun measurableSet_Ioi (fun s hs => hRHS_inner s hs)
    _ = ENNReal.ofReal (Real.pi ^ 2) *
          ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s ^ 1 * Real.exp (-(ρ ^ 2 * s))) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
        rw [pow_one, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ENNReal.ofReal (Real.pi ^ 2 / ρ ^ 4) := by
        rw [lintegral_pow_mul_exp_neg_mul_Ioi 1 (sq_pos_of_pos hρ),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        simp only [Nat.factorial]
        ring_nf

/-- Integrability of `(r²(x) + ρ²)⁻⁴` on 4D Euclidean space for every scale `ρ > 0`. -/
theorem integrable_inv_r2_add_sq_pow_four {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x : Fin 4 → ℝ => 1 / (r2 x + ρ ^ 2) ^ 4) := by
  have hcont : Continuous (fun x : Fin 4 → ℝ => 1 / (r2 x + ρ ^ 2) ^ 4) :=
    continuous_const.div ((continuous_r2.add continuous_const).pow 4)
      (fun x => pow_ne_zero 4 (r2_add_sq_pos hρ x).ne')
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas6 : Measurable (fun x : Fin 4 → ℝ => ENNReal.ofReal (6 / (r2 x + ρ ^ 2) ^ 4)) :=
    (continuous_const.div ((continuous_r2.add continuous_const).pow 4)
      (fun x => pow_ne_zero 4 (r2_add_sq_pos hρ x).ne')).measurable.ennreal_ofReal
  have hle :
      ∫⁻ x : Fin 4 → ℝ, ‖1 / (r2 x + ρ ^ 2) ^ 4‖ₑ =
        ENNReal.ofReal (1 / 6) * ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (6 / (r2 x + ρ ^ 2) ^ 4) := by
    rw [← lintegral_const_mul _ hmeas6]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (by norm_num), Real.enorm_eq_ofReal (by positivity)]
    congr 1; ring
  rw [hle, lintegral_six_div_r2_add_sq_pow_four hρ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Exact 4D Lebesgue integral `∫_{ℝ⁴} 1 / (r²(x) + ρ²)⁴ dx = π² / (6 ρ⁴)`. -/
theorem integral_inv_r2_add_sq_pow_four {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 4 → ℝ, 1 / (r2 x + ρ ^ 2) ^ 4 = Real.pi ^ 2 / (6 * ρ ^ 4) := by
  have h1 :
      ∫ x : Fin 4 → ℝ, 6 / (r2 x + ρ ^ 2) ^ 4 = Real.pi ^ 2 / ρ ^ 4 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => by positivity)
      ((integrable_inv_r2_add_sq_pow_four hρ).const_mul 6 |>.aestronglyMeasurable.congr
        (ae_of_all _ fun x => by ring))]
    rw [lintegral_six_div_r2_add_sq_pow_four hρ, ENNReal.toReal_ofReal (by positivity)]
  have h6 : ∫ x : Fin 4 → ℝ, 6 / (r2 x + ρ ^ 2) ^ 4 =
      6 * ∫ x : Fin 4 → ℝ, 1 / (r2 x + ρ ^ 2) ^ 4 := by
    rw [← integral_const_mul]
    congr 1; funext x; ring
  rw [h6] at h1
  have hρne : ρ ≠ 0 := hρ.ne'
  field_simp [hρne] at h1 ⊢
  linarith

theorem integral_r2_add_sq_zpow_neg_four {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 4 → ℝ, (r2 x + ρ ^ 2) ^ (-4 : ℤ) = Real.pi ^ 2 / (6 * ρ ^ 4) := by
  simpa [zpow_neg, one_div] using integral_inv_r2_add_sq_pow_four hρ

private lemma bpstPotential_ymActionDensity_eq (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    ymActionDensity (fun a μ ν => ymCurvature (bpstPotential sd ρ) a μ ν x) =
      (48 * ρ ^ 4) * (1 / (r2 x + ρ ^ 2) ^ 4) := by
  have hD : r2 x + ρ ^ 2 ≠ 0 := (r2_add_sq_pos hρ x).ne'
  simp only [ymActionDensity, bpstPotential_curvature_eq sd hρ]
  have hfactor :
      ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftTensor sd a μ ν) ^ 2 =
        (4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) ^ 2 *
          ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftTensor sd a μ ν) ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by ring
  rw [hfactor, thooftTensor_sq_sum sd]
  field_simp [hD]
  ring

private lemma bpstPotential_topChargeDensity_eq (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    topChargeDensity (fun a μ ν => ymCurvature (bpstPotential sd ρ) a μ ν x) =
      ((if sd then (1 : ℝ) else -1) * (6 * ρ ^ 4 / Real.pi ^ 2)) *
        (1 / (r2 x + ρ ^ 2) ^ 4) := by
  have hD : r2 x + ρ ^ 2 ≠ 0 := (r2_add_sq_pos hρ x).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcurv : ∀ a : Fin 3,
      hodgeStar2 (fun μ ν => ymCurvature (bpstPotential sd ρ) a μ ν x) =
        fun μ ν => (if sd then (1 : ℝ) else -1) *
          (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftTensor sd a μ ν) := by
    intro a
    have heq : (fun μ ν => ymCurvature (bpstPotential sd ρ) a μ ν x) =
        fun μ ν => (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2)) * thooftTensor sd a μ ν := by
      funext μ ν; exact bpstPotential_curvature_eq sd hρ a μ ν x
    rw [heq, hodgeStar2_smul, hodgeStar2_thooftTensor]
    funext μ ν; ring
  unfold topChargeDensity
  simp_rw [hcurv, bpstPotential_curvature_eq sd hρ]
  have hfactor :
      ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftTensor sd a μ ν) *
            ((if sd then (1 : ℝ) else -1) *
              (-(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftTensor sd a μ ν)) =
        (if sd then (1 : ℝ) else -1) * (4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) ^ 2 *
          ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftTensor sd a μ ν) ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by ring
  rw [hfactor, thooftTensor_sq_sum sd]
  field_simp [hpi, hD]
  ring

theorem bpst_ymAction_integrable {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x : Fin 4 → ℝ => ymActionDensity (fun a μ ν => bpstF ρ a μ ν x)) := by
  have heq : (fun x : Fin 4 → ℝ => ymActionDensity (fun a μ ν => bpstF ρ a μ ν x)) =
      fun x => (48 * ρ ^ 4) * (1 / (r2 x + ρ ^ 2) ^ 4) :=
    funext (bpstPotential_ymActionDensity_eq true hρ)
  rw [heq]; exact (integrable_inv_r2_add_sq_pow_four hρ).const_mul (48 * ρ ^ 4)

theorem bpst_topCharge_integrable {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x : Fin 4 → ℝ => topChargeDensity (fun a μ ν => bpstF ρ a μ ν x)) := by
  have heq : (fun x : Fin 4 → ℝ => topChargeDensity (fun a μ ν => bpstF ρ a μ ν x)) =
      fun x => (6 * ρ ^ 4 / Real.pi ^ 2) * (1 / (r2 x + ρ ^ 2) ^ 4) := by
    funext x; have h := bpstPotential_topChargeDensity_eq true hρ x
    simp only [↓reduceIte, one_mul] at h; exact h
  rw [heq]; exact (integrable_inv_r2_add_sq_pow_four hρ).const_mul (6 * ρ ^ 4 / Real.pi ^ 2)

theorem bpstAnti_ymAction_integrable {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x : Fin 4 → ℝ => ymActionDensity (fun a μ ν => bpstAntiF ρ a μ ν x)) := by
  have heq : (fun x : Fin 4 → ℝ => ymActionDensity (fun a μ ν => bpstAntiF ρ a μ ν x)) =
      fun x => (48 * ρ ^ 4) * (1 / (r2 x + ρ ^ 2) ^ 4) :=
    funext (bpstPotential_ymActionDensity_eq false hρ)
  rw [heq]; exact (integrable_inv_r2_add_sq_pow_four hρ).const_mul (48 * ρ ^ 4)

theorem bpstAnti_topCharge_integrable {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x : Fin 4 → ℝ => topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x)) := by
  have heq : (fun x : Fin 4 → ℝ => topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x)) =
      fun x => (-(6 * ρ ^ 4 / Real.pi ^ 2)) * (1 / (r2 x + ρ ^ 2) ^ 4) := by
    funext x; have h := bpstPotential_topChargeDensity_eq false hρ x
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h; exact h
  rw [heq]; exact (integrable_inv_r2_add_sq_pow_four hρ).const_mul (-(6 * ρ ^ 4 / Real.pi ^ 2))

/-- Exact Yang-Mills action of the BPST 1-instanton: `S_YM = 8 π²` for every scale `ρ > 0`. -/
theorem bpst_ymAction_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 4 → ℝ, ymActionDensity (fun a μ ν => bpstF ρ a μ ν x) = 8 * Real.pi ^ 2 := by
  have heq : (fun x : Fin 4 → ℝ => ymActionDensity (fun a μ ν => bpstF ρ a μ ν x)) =
      fun x => (48 * ρ ^ 4) * (1 / (r2 x + ρ ^ 2) ^ 4) :=
    funext (bpstPotential_ymActionDensity_eq true hρ)
  rw [heq, integral_const_mul, integral_inv_r2_add_sq_pow_four hρ]
  field_simp [hρ.ne']; ring

/-- Exact topological charge of the BPST 1-instanton: `Q = +1` for every scale `ρ > 0`. -/
theorem bpst_topCharge_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstF ρ a μ ν x) = 1 := by
  have heq : (fun x : Fin 4 → ℝ => topChargeDensity (fun a μ ν => bpstF ρ a μ ν x)) =
      fun x => (6 * ρ ^ 4 / Real.pi ^ 2) * (1 / (r2 x + ρ ^ 2) ^ 4) := by
    funext x; have h := bpstPotential_topChargeDensity_eq true hρ x
    simp only [↓reduceIte, one_mul] at h; exact h
  rw [heq, integral_const_mul, integral_inv_r2_add_sq_pow_four hρ]
  field_simp [hρ.ne', Real.pi_ne_zero]

/-- Exact Yang-Mills action of the BPST 1-anti-instanton: `S_YM = 8 π²` for every scale `ρ > 0`. -/
theorem bpstAnti_ymAction_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 4 → ℝ, ymActionDensity (fun a μ ν => bpstAntiF ρ a μ ν x) = 8 * Real.pi ^ 2 := by
  have heq : (fun x : Fin 4 → ℝ => ymActionDensity (fun a μ ν => bpstAntiF ρ a μ ν x)) =
      fun x => (48 * ρ ^ 4) * (1 / (r2 x + ρ ^ 2) ^ 4) :=
    funext (bpstPotential_ymActionDensity_eq false hρ)
  rw [heq, integral_const_mul, integral_inv_r2_add_sq_pow_four hρ]
  field_simp [hρ.ne']; ring

/-- Exact topological charge of the BPST 1-anti-instanton: `Q = -1` for every scale `ρ > 0`. -/
theorem bpstAnti_topCharge_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x) = -1 := by
  have heq : (fun x : Fin 4 → ℝ => topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x)) =
      fun x => (-(6 * ρ ^ 4 / Real.pi ^ 2)) * (1 / (r2 x + ρ ^ 2) ^ 4) := by
    funext x; have h := bpstPotential_topChargeDensity_eq false hρ x
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h; exact h
  rw [heq, integral_const_mul, integral_inv_r2_add_sq_pow_four hρ]
  field_simp [hρ.ne', Real.pi_ne_zero]

/-- Master summary theorem for 4D Euclidean `SU(2)` BPST instantons and anti-instantons
for every scale `ρ > 0`: exact closed-form curvature, self-duality and anti-self-duality,
exact Yang-Mills equations of motion, exact scale-invariant action `S_YM = 8 π²`,
exact topological charge `Q = ±1`, and exact saturation of the 4D integral Bogomolny bound. -/
theorem bpst_instanton_4d_master {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ a μ ν x, bpstF ρ a μ ν x = -(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftEta a μ ν) ∧
    (∀ a μ ν x, bpstAntiF ρ a μ ν x = -(4 * ρ ^ 2 / (r2 x + ρ ^ 2) ^ 2) * thooftEtaBar a μ ν) ∧
    (∀ a x, hodgeStar2 (fun μ ν => bpstF ρ a μ ν x) = fun μ ν => bpstF ρ a μ ν x) ∧
    (∀ a x, hodgeStar2 (fun μ ν => bpstAntiF ρ a μ ν x) = -(fun μ ν => bpstAntiF ρ a μ ν x)) ∧
    (∀ a ν x, ymEOM (bpstA ρ) a ν x = 0) ∧
    (∀ a ν x, ymEOM (bpstAntiA ρ) a ν x = 0) ∧
    (∫ x : Fin 4 → ℝ, ymActionDensity (fun a μ ν => bpstF ρ a μ ν x) = 8 * Real.pi ^ 2) ∧
    (∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstF ρ a μ ν x) = 1) ∧
    (∫ x : Fin 4 → ℝ, ymActionDensity (fun a μ ν => bpstAntiF ρ a μ ν x) = 8 * Real.pi ^ 2) ∧
    (∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x) = -1) ∧
    (∫ x : Fin 4 → ℝ, ymActionDensity (fun a μ ν => bpstF ρ a μ ν x) =
      8 * Real.pi ^ 2 * |∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstF ρ a μ ν x)|) ∧
    (∫ x : Fin 4 → ℝ, ymActionDensity (fun a μ ν => bpstAntiF ρ a μ ν x) =
      8 * Real.pi ^ 2 * |∫ x : Fin 4 → ℝ, topChargeDensity (fun a μ ν => bpstAntiF ρ a μ ν x)|) := by
  refine ⟨fun a μ ν x => bpstF_eq hρ a μ ν x,
    fun a μ ν x => bpstAntiF_eq hρ a μ ν x,
    fun a x => hodgeStar2_bpstF hρ a x,
    fun a x => hodgeStar2_bpstAntiF hρ a x,
    fun a ν x => bpst_ym_eom hρ a ν x,
    fun a ν x => bpstAnti_ym_eom hρ a ν x,
    bpst_ymAction_eq hρ, bpst_topCharge_eq hρ,
    bpstAnti_ymAction_eq hρ, bpstAnti_topCharge_eq hρ, ?_, ?_⟩
  · rw [bpst_ymAction_eq hρ, bpst_topCharge_eq hρ]; simp
  · rw [bpstAnti_ymAction_eq hρ, bpstAnti_topCharge_eq hρ]; simp

end EverythingIsALie.Gauge.BPSTInstanton4D
