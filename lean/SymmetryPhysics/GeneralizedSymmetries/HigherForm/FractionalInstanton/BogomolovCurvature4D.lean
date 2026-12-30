/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSUNCoweightChernWeil

/-!
# 4D Levi-Civita Contraction and Non-Abelian `U(N)`-Lift Bogomolov Curvature Identity

This module establishes the 4D differential-form and matrix-trace foundations used in the
first-principles Chern–Weil derivation of fractional instantons:

1. **4D Levi-Civita Symbol & Four-Dimensional Unit Cube `[0, 1]⁴`:** Defines `leviCivita4 μ ν ρ σ ∈ {-1, 0, 1}`,
   verifies exact agreement with `Equiv.Perm.sign` on all `24` permutations of `Fin 4`, proves the
   skew-symmetric contraction identity
   `∑_{μνρσ} ε_{μνρσ} n_{μν} n_{ρσ} = 8 (n₀₁ n₂₃ - n₀₂ n₁₃ + n₀₃ n₁₂)`, and computes
   `volume [0, 1]⁴ = 1`.
2. **Exact Non-Abelian `U(N)`-Lift Bogomolov Identity (Pointwise & Integrated):** For every
   `N ≥ 1` and every (possibly non-abelian) `U(N)` curvature tensor `F_{μν} ∈ 𝔤𝔩(N, ℂ)` with
   traceless `PSU(N)` projection `F₀_{μν} = F_{μν} - (Tr(F_{μν}) / N) I_N`, proves both pointwise
   and under Lebesgue integration over `[0, 1]⁴`:
   `q_{PSU}(F₀) = c₂^{CW}(F) - ((N - 1) / (2N)) · c₁^{CW}(F)²`.

Scope: The algebraic Bogomolov identity holds unconditionally for arbitrary (possibly non-abelian)
`U(N)` curvature tensors. Integrality of `∫ c₂^{CW}(F)` for arbitrary non-split smooth non-abelian
`U(N)` bundles lies outside this module; proved integrality for maximal-torus (split) bundles and
constant-curvature `'t Hooft` bundles on `T⁴` is established in `THooftTorusBundle4D` and
`MaximalTorusChernWeil4D`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Complex Real MeasureTheory
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. 4D Levi-Civita Symbol and Four-Dimensional Unit Cube `[0, 1]⁴` -/

/-- The 4D Levi-Civita completely antisymmetric symbol `ε_{μνρσ} ∈ {-1, 0, 1}`, defined via the
exact Vandermonde sign product `∏_{i < j} sgn(x_j - x_i)`. -/
def leviCivita4 (μ ν ρ σ : Fin 4) : ℤ :=
  let s (a b : Fin 4) : ℤ := if a < b then 1 else if b < a then -1 else 0
  s μ ν * s μ ρ * s μ σ * s ν ρ * s ν σ * s ρ σ

/-- `leviCivita4` equals the permutation sign `Equiv.Perm.sign σ` on every permutation
`σ : Equiv.Perm (Fin 4)`. -/
theorem leviCivita4_perm (σ : Equiv.Perm (Fin 4)) :
    leviCivita4 (σ 0) (σ 1) (σ 2) (σ 3) = (Equiv.Perm.sign σ : ℤ) := by
  revert σ; decide

/-- `leviCivita4` vanishes whenever two indices coincide. -/
theorem leviCivita4_eq_zero_of_not_injective (μ ν ρ σ : Fin 4)
    (h : ¬ Function.Injective ![μ, ν, ρ, σ]) : leviCivita4 μ ν ρ σ = 0 := by
  revert μ ν ρ σ h; decide

private lemma leviCivita4_swap_last (μ ν ρ σ : Fin 4) :
    leviCivita4 μ ν σ ρ = -leviCivita4 μ ν ρ σ := by
  revert μ ν ρ σ; decide

private lemma leviCivita4_swap_first (μ ν ρ σ : Fin 4) :
    leviCivita4 ν μ ρ σ = -leviCivita4 μ ν ρ σ := by
  revert μ ν ρ σ; decide

private lemma leviCivita4_diag_last (μ ν ρ : Fin 4) :
    leviCivita4 μ ν ρ ρ = 0 := by
  revert μ ν ρ; decide

private lemma sum_pair_skew (f : Fin 4 → Fin 4 → ℤ) (hdiag : ∀ a, f a a = 0)
    (hsym : ∀ a b, f b a = f a b) :
    ∑ a : Fin 4, ∑ b : Fin 4, f a b =
      2 * (f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3) := by
  simp only [Fin.sum_univ_four, hdiag, add_zero, zero_add,
    hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
  ring

/-- Exact 4D Levi-Civita contraction of an antisymmetric integer 2-form `n_{μν}`:
`∑_{μνρσ} ε_{μνρσ} n_{μν} n_{ρσ} = 8 (n₀₁ n₂₃ - n₀₂ n₁₃ + n₀₃ n₁₂)`. -/
theorem sum_leviCivita4_skew (n : Fin 4 → Fin 4 → ℤ) (hskew : ∀ μ ν, n ν μ = -n μ ν) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν ρ σ * n μ ν * n ρ σ =
      8 * (n 0 1 * n 2 3 - n 0 2 * n 1 3 + n 0 3 * n 1 2) := by
  have hinner : ∀ μ ν : Fin 4,
      (∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * n μ ν * n ρ σ) =
        2 * (leviCivita4 μ ν 0 1 * n μ ν * n 0 1 + leviCivita4 μ ν 0 2 * n μ ν * n 0 2 +
          leviCivita4 μ ν 0 3 * n μ ν * n 0 3 + leviCivita4 μ ν 1 2 * n μ ν * n 1 2 +
          leviCivita4 μ ν 1 3 * n μ ν * n 1 3 + leviCivita4 μ ν 2 3 * n μ ν * n 2 3) := by
    intro μ ν
    exact sum_pair_skew (fun ρ σ => leviCivita4 μ ν ρ σ * n μ ν * n ρ σ)
      (fun ρ => by rw [leviCivita4_diag_last]; ring)
      (fun ρ σ => by rw [leviCivita4_swap_last, hskew ρ σ]; ring)
  simp_rw [hinner]
  have houter := sum_pair_skew
    (fun μ ν => 2 * (leviCivita4 μ ν 0 1 * n μ ν * n 0 1 + leviCivita4 μ ν 0 2 * n μ ν * n 0 2 +
      leviCivita4 μ ν 0 3 * n μ ν * n 0 3 + leviCivita4 μ ν 1 2 * n μ ν * n 1 2 +
      leviCivita4 μ ν 1 3 * n μ ν * n 1 3 + leviCivita4 μ ν 2 3 * n μ ν * n 2 3))
    (fun μ => by have h0 : n μ μ = 0 := by have := hskew μ μ; omega
                 simp [h0])
    (fun μ ν => by
      rw [leviCivita4_swap_first μ ν 0 1, leviCivita4_swap_first μ ν 0 2,
        leviCivita4_swap_first μ ν 0 3, leviCivita4_swap_first μ ν 1 2,
        leviCivita4_swap_first μ ν 1 3, leviCivita4_swap_first μ ν 2 3, hskew μ ν]
      ring)
  rw [houter]
  have hv :
      leviCivita4 0 1 0 1 = 0 ∧ leviCivita4 0 1 0 2 = 0 ∧ leviCivita4 0 1 0 3 = 0 ∧
      leviCivita4 0 1 1 2 = 0 ∧ leviCivita4 0 1 1 3 = 0 ∧ leviCivita4 0 1 2 3 = 1 ∧
      leviCivita4 0 2 0 1 = 0 ∧ leviCivita4 0 2 0 2 = 0 ∧ leviCivita4 0 2 0 3 = 0 ∧
      leviCivita4 0 2 1 2 = 0 ∧ leviCivita4 0 2 1 3 = -1 ∧ leviCivita4 0 2 2 3 = 0 ∧
      leviCivita4 0 3 0 1 = 0 ∧ leviCivita4 0 3 0 2 = 0 ∧ leviCivita4 0 3 0 3 = 0 ∧
      leviCivita4 0 3 1 2 = 1 ∧ leviCivita4 0 3 1 3 = 0 ∧ leviCivita4 0 3 2 3 = 0 ∧
      leviCivita4 1 2 0 1 = 0 ∧ leviCivita4 1 2 0 2 = 0 ∧ leviCivita4 1 2 0 3 = 1 ∧
      leviCivita4 1 2 1 2 = 0 ∧ leviCivita4 1 2 1 3 = 0 ∧ leviCivita4 1 2 2 3 = 0 ∧
      leviCivita4 1 3 0 1 = 0 ∧ leviCivita4 1 3 0 2 = -1 ∧ leviCivita4 1 3 0 3 = 0 ∧
      leviCivita4 1 3 1 2 = 0 ∧ leviCivita4 1 3 1 3 = 0 ∧ leviCivita4 1 3 2 3 = 0 ∧
      leviCivita4 2 3 0 1 = 1 ∧ leviCivita4 2 3 0 2 = 0 ∧ leviCivita4 2 3 0 3 = 0 ∧
      leviCivita4 2 3 1 2 = 0 ∧ leviCivita4 2 3 1 3 = 0 ∧ leviCivita4 2 3 2 3 = 0 := by decide
  simp only [hv]
  ring

/-- The unit 4-cube `[0, 1]⁴ ⊂ ℝ⁴`, fundamental domain of the 4-torus `T⁴ = ℝ⁴ / ℤ⁴`. -/
def unitCube4 : Set (Fin 4 → ℝ) :=
  Set.univ.pi (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1)

/-- The 4D Lebesgue measure of the unit 4-cube `[0, 1]⁴` equals `1`. -/
theorem volume_unitCube4 : (volume : Measure (Fin 4 → ℝ)) unitCube4 = 1 := by
  unfold unitCube4
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

/-- The Lebesgue integral of any constant over the unit 4-cube `[0, 1]⁴` equals that constant. -/
lemma setIntegral_const_unitCube4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) :
    ∫ _x in unitCube4, c = c := by
  rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, volume_unitCube4]
  simp

/-! ### 2. Exact Non-Abelian `U(N)`-Lift Bogomolov Curvature Identity -/

/-- Traceless `PSU(N)` projection `M₀ = M - (Tr(M) / N) I_N` of an arbitrary `N × N` matrix. -/
def tracelessProj (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  M - (Matrix.trace M / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- **Pointwise Non-Abelian Bogomolov Trace Identity:** For every `N ≥ 1` and ANY two (not
necessarily commuting) matrices `A, B ∈ 𝔤𝔩(N, ℂ)`,
`-(1/2) Tr(A₀ B₀) = (1/2) (Tr(A) Tr(B) - Tr(A B)) - ((N - 1)/(2N)) Tr(A) Tr(B)`. -/
theorem tracelessProj_trace_mul_eq {N : ℕ} (hN : 1 ≤ N)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    -(1 / 2 : ℂ) * Matrix.trace (tracelessProj N A * tracelessProj N B) =
      (1 / 2 : ℂ) * (Matrix.trace A * Matrix.trace B - Matrix.trace (A * B)) -
        (((N : ℂ) - 1) / (2 * (N : ℂ))) * (Matrix.trace A * Matrix.trace B) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : Matrix.trace (tracelessProj N A * tracelessProj N B) =
      Matrix.trace (A * B) - (Matrix.trace A * Matrix.trace B) / (N : ℂ) := by
    unfold tracelessProj
    rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, mul_one, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    field_simp [hN0]; ring
  rw [htr]
  field_simp [hN0]; ring

/-- Pointwise 4D `PSU(N)` Chern–Weil instanton density of the traceless projection of a `U(N)`
curvature tensor `F_{μν}`: `-(1 / (32 π²)) ∑ ε_{μνρσ} Tr(F₀_{μν} F₀_{ρσ})`. -/
def psuNInstantonDensity (N : ℕ) (F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  -(1 / (32 * (π : ℂ) ^ 2)) *
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        Matrix.trace (tracelessProj N (F μ ν) * tracelessProj N (F ρ σ))

/-- Pointwise 4D Chern–Weil `c₂(E)` density of an arbitrary (non-abelian) `U(N)` curvature tensor
`F_{μν}`: `(1 / (32 π²)) ∑ ε_{μνρσ} (Tr(F_{μν}) Tr(F_{ρσ}) - Tr(F_{μν} F_{ρσ}))`. -/
def c2ChernWeilDensity (N : ℕ) (F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (1 / (32 * (π : ℂ) ^ 2)) *
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ) - Matrix.trace (F μ ν * F ρ σ))

/-- Pointwise 4D Chern–Weil `c₁(E)²` density of an arbitrary (non-abelian) `U(N)` curvature tensor
`F_{μν}`: `(1 / (16 π²)) ∑ ε_{μνρσ} Tr(F_{μν}) Tr(F_{ρσ})`. -/
def c1SqChernWeilDensity (N : ℕ) (F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (1 / (16 * (π : ℂ) ^ 2)) *
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) * (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ))

/-- **Exact Non-Abelian `U(N)`-Lift Curvature-Form Bogomolov Identity (Pointwise):**
For EVERY `N ≥ 1` and EVERY (possibly non-abelian) `U(N)` curvature tensor `F_{μν}`,
`q_{PSU}(F₀) = c₂^{CW}(F) - ((N - 1) / (2N)) · c₁^{CW}(F)²`. -/
theorem nonabelian_uN_lift_bogomolov_density {N : ℕ} (hN : 1 ≤ N)
    (F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    psuNInstantonDensity N F =
      c2ChernWeilDensity N F - (((N : ℂ) - 1) / (2 * (N : ℂ))) * c1SqChernWeilDensity N F := by
  unfold psuNInstantonDensity c2ChernWeilDensity c1SqChernWeilDensity
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hterm : ∀ μ ν ρ σ : Fin 4,
      -(1 / (32 * (π : ℂ) ^ 2)) *
        ((leviCivita4 μ ν ρ σ : ℂ) *
          Matrix.trace (tracelessProj N (F μ ν) * tracelessProj N (F ρ σ))) =
      (1 / (32 * (π : ℂ) ^ 2)) *
        ((leviCivita4 μ ν ρ σ : ℂ) *
          (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ) - Matrix.trace (F μ ν * F ρ σ))) -
      (((N : ℂ) - 1) / (2 * (N : ℂ))) *
        ((1 / (16 * (π : ℂ) ^ 2)) *
          ((leviCivita4 μ ν ρ σ : ℂ) * (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ)))) := by
    intro μ ν ρ σ
    have hpt := tracelessProj_trace_mul_eq hN (F μ ν) (F ρ σ)
    have hscaled : ((leviCivita4 μ ν ρ σ : ℂ) / (16 * (π : ℂ) ^ 2)) *
        (-(1 / 2 : ℂ) * Matrix.trace (tracelessProj N (F μ ν) * tracelessProj N (F ρ σ))) =
      ((leviCivita4 μ ν ρ σ : ℂ) / (16 * (π : ℂ) ^ 2)) *
        ((1 / 2 : ℂ) * (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ) -
          Matrix.trace (F μ ν * F ρ σ)) -
        (((N : ℂ) - 1) / (2 * (N : ℂ))) * (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ))) :=
      congrArg (fun z : ℂ => ((leviCivita4 μ ν ρ σ : ℂ) / (16 * (π : ℂ) ^ 2)) * z) hpt
    calc -(1 / (32 * (π : ℂ) ^ 2)) *
          ((leviCivita4 μ ν ρ σ : ℂ) *
            Matrix.trace (tracelessProj N (F μ ν) * tracelessProj N (F ρ σ)))
        = ((leviCivita4 μ ν ρ σ : ℂ) / (16 * (π : ℂ) ^ 2)) *
            (-(1 / 2 : ℂ) * Matrix.trace (tracelessProj N (F μ ν) * tracelessProj N (F ρ σ))) := by
          field_simp [hpi]; ring
      _ = ((leviCivita4 μ ν ρ σ : ℂ) / (16 * (π : ℂ) ^ 2)) *
            ((1 / 2 : ℂ) * (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ) -
              Matrix.trace (F μ ν * F ρ σ)) -
            (((N : ℂ) - 1) / (2 * (N : ℂ))) * (Matrix.trace (F μ ν) * Matrix.trace (F ρ σ))) := hscaled
      _ = _ := by field_simp [hpi]; ring
  simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib]

/-- **Integrated Non-Abelian `U(N)`-Lift Bogomolov Identity over `[0, 1]⁴`:**
For any `U(N)` curvature field `F` whose `c₂^{CW}` and `(c₁^{CW})²` densities are Lebesgue
integrable on `[0, 1]⁴`,
`∫_{[0,1]⁴} q_{PSU}(F₀) = ∫_{[0,1]⁴} c₂^{CW}(F) - ((N - 1)/(2N)) ∫_{[0,1]⁴} (c₁^{CW}(F))²`. -/
theorem nonabelian_uN_lift_bogomolov_integral {N : ℕ} (hN : 1 ≤ N)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hc2 : IntegrableOn (fun x => c2ChernWeilDensity N (F x)) unitCube4 volume)
    (hc1 : IntegrableOn (fun x => c1SqChernWeilDensity N (F x)) unitCube4 volume) :
    ∫ x in unitCube4, psuNInstantonDensity N (F x) =
      (∫ x in unitCube4, c2ChernWeilDensity N (F x)) -
        (((N : ℂ) - 1) / (2 * (N : ℂ))) * (∫ x in unitCube4, c1SqChernWeilDensity N (F x)) := by
  have hfn : (fun x => psuNInstantonDensity N (F x)) =
      fun x => c2ChernWeilDensity N (F x) -
        (((N : ℂ) - 1) / (2 * (N : ℂ))) * c1SqChernWeilDensity N (F x) := by
    ext x; exact nonabelian_uN_lift_bogomolov_density hN (F x)
  rw [hfn, MeasureTheory.integral_sub hc2 (hc1.const_mul _), MeasureTheory.integral_const_mul]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
