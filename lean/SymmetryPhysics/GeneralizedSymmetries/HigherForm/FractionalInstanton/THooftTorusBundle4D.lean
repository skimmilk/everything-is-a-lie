/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.PSUNFractionalInstantons4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.BogomolovCurvature4D

/-!
# Explicit Constant-Curvature `'t Hooft` Twisted `PSU(N)` Bundles on `T⁴`

This module constructs explicit smooth constant-curvature `'t Hooft` twisted `PSU(N) = SU(N)/ℤ_N`
connections on the 4-torus `T⁴ = ℝ⁴ / ℤ⁴` and evaluates their exact 4D Chern–Weil instanton number
as a Mathlib Lebesgue integral over `[0, 1]⁴`:

1. **Linear Abelian Gauge Potential & Full Non-Abelian Yang–Mills Curvature:** For every `N ≥ 1`
   and every antisymmetric integer `'t Hooft` flux tensor `n_{μν} ∈ ℤ` (`n_{νμ} = -n_{μν}`),
   `A_ν(x) = -(π / N) (∑_μ n_{μν} x_μ) H_N ∈ i 𝔰𝔲(N)` has constant full Yang–Mills curvature
   `F_{μν}(x) = ∂_μ A_ν - ∂_ν A_μ + i [A_μ, A_ν] = -(2π / N) n_{μν} H_N`, verified directly via
   Mathlib differentiation (`deriv`).
2. **Periodic `SU(N)` Transition Functions & `'t Hooft` Twisted Cocycle:** The explicit transition
   matrices `Ω_μ(x) = exp((π i / N)(∑_ρ n_{μρ} x_ρ) H_N)` lie in `SU(N)`, satisfy the exact gauge
   transformation law `A_ν(x + e_μ) = Ω_μ(x) A_ν(x) Ω_μ(x)⁻¹ + i (∂_ν Ω_μ(x)) Ω_μ(x)⁻¹`, and obey
   the exact `'t Hooft` twisted cocycle identity
   `Ω_μ(x + e_ν) Ω_ν(x) = e^{2πi n_{μν} / N} Ω_ν(x + e_μ) Ω_μ(x)`.
3. **Exact 4D Lebesgue Chern–Weil Instanton Integral:** Both the real and complex 4D Lebesgue
   integrals `Q(A) = -(1 / (32 π²)) ∫_{[0,1]⁴} ∑_{μνρσ} ε_{μνρσ} Tr(F_{μν} F_{ρσ}) d⁴x` equal
   `-((N - 1) / (2N)) · (2 (n₀₁ n₂₃ - n₀₂ n₁₃ + n₀₃ n₁₂)) = psunFracInstanton N t4Form B`.

Scope: This construction applies to constant-curvature `'t Hooft` twisted `PSU(N)` bundles on `T⁴`.
Arbitrary maximal-torus (split / abelian) bundles on general 4-manifolds are treated in
`MaximalTorusChernWeil4D`, while general non-abelian `PSU(N)` bundle difference-integrality lies
outside this module.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Complex Real MeasureTheory SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. `'t Hooft` Flux Tensor, Gauge Potential, Curvature, and `SU(N)` Transition Functions -/

/-- Antisymmetric integer `'t Hooft` magnetic flux tensor `n_{μν} ∈ ℤ` (`n_{νμ} = -n_{μν}`) on `T⁴`. -/
structure THooftFluxTensor where
  val : Fin 4 → Fin 4 → ℤ
  skew : ∀ μ ν : Fin 4, val ν μ = -val μ ν

/-- Coordinate unit shift `x ↦ x + e_μ` on `ℝ⁴`. -/
def shiftCoord (x : Fin 4 → ℝ) (μ : Fin 4) : Fin 4 → ℝ :=
  Function.update x μ (x μ + 1)

/-- Entrywise directional coordinate derivative `(∂_μ M(x))_{ij} = d/dt|_{t=0} M(x + t e_μ)_{ij}`
for matrix-valued functions on `ℝ⁴`. -/
def coordDeriv {N : ℕ} (f : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => deriv (fun t : ℝ => f (Function.update x μ (x μ + t)) i j) 0

/-- Linear abelian `'t Hooft` gauge potential on `ℝ⁴`:
`A_ν(x) = -(π / N) (∑_μ n_{μν} x_μ) H_N ∈ i 𝔰𝔲(N)`. -/
def thooftPotential (N : ℕ) (n : THooftFluxTensor) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  -((π / (N : ℝ)) * (∑ μ : Fin 4, (n.val μ ν : ℝ) * x μ) : ℂ) • fundCocharacter N

/-- Full non-abelian Yang–Mills curvature `F_{μν}(x) = ∂_μ A_ν - ∂_ν A_μ + i [A_μ, A_ν]`. -/
def thooftCurvature (N : ℕ) (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  coordDeriv (thooftPotential N n ν) μ x - coordDeriv (thooftPotential N n μ) ν x +
    I • (thooftPotential N n μ x * thooftPotential N n ν x -
      thooftPotential N n ν x * thooftPotential N n μ x)

/-- Periodic `SU(N)` transition functions on `T⁴ = ℝ⁴ / ℤ⁴`:
`Ω_μ(x) = exp((π i / N) (∑_ρ n_{μρ} x_ρ) H_N)`. -/
def thooftTransition (N : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp
    (((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) • fundCocharacter N)

/-- Explicit inverse transition function `Ω_μ(x)⁻¹ = exp(-(π i / N) (∑_ρ n_{μρ} x_ρ) H_N)`. -/
def thooftTransitionInv (N : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp
    ((-((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)))) • fundCocharacter N)

private lemma sum_update_shift (a : Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) :
    (∑ ρ : Fin 4, a ρ * Function.update x μ (x μ + t) ρ) =
      (∑ ρ : Fin 4, a ρ * x ρ) + a μ * t := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun ρ : Fin 4 => a ρ * Function.update x μ (x μ + t) ρ) (Finset.mem_univ μ)
  have h2 := Finset.add_sum_erase Finset.univ (fun ρ : Fin 4 => a ρ * x ρ) (Finset.mem_univ μ)
  have hrest : ∑ ρ ∈ Finset.univ.erase μ, a ρ * Function.update x μ (x μ + t) ρ =
      ∑ ρ ∈ Finset.univ.erase μ, a ρ * x ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hρ)]
  rw [← h1, ← h2, hrest, Function.update_self]; ring

private lemma hasDerivAt_linear_complex (c₀ c₁ : ℂ) :
    HasDerivAt (fun t : ℝ => c₀ + c₁ * (t : ℂ)) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
  simpa [mul_one] using (h1.const_mul c₁).const_add c₀

/-- Exact coordinate derivative `∂_μ A_ν(x) = -(π / N) n_{μν} H_N` via Mathlib `deriv`. -/
theorem thooftPotential_coordDeriv (N : ℕ) (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    coordDeriv (thooftPotential N n ν) μ x =
      -((π / (N : ℝ)) * (n.val μ ν : ℝ) : ℂ) • fundCocharacter N := by
  ext i j
  unfold coordDeriv thooftPotential
  have hfn : (fun t : ℝ =>
      (-((π / (N : ℝ)) * (∑ ρ : Fin 4, (n.val ρ ν : ℝ) * Function.update x μ (x μ + t) ρ) : ℂ) •
        fundCocharacter N) i j) =
      fun t : ℝ =>
        (-((π / (N : ℝ)) * (∑ ρ : Fin 4, (n.val ρ ν : ℝ) * x ρ) : ℂ) * fundCocharacter N i j) +
        (-((π / (N : ℝ)) * (n.val μ ν : ℝ) : ℂ) * fundCocharacter N i j) * (t : ℂ) := by
    ext t
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [sum_update_shift]
    push_cast; ring
  rw [hfn, (hasDerivAt_linear_complex _ _).deriv]
  simp [Matrix.smul_apply, smul_eq_mul]

/-- **Constant Non-Abelian Yang–Mills Curvature:**
`F_{μν}(x) = ∂_μ A_ν - ∂_ν A_μ + i [A_μ, A_ν] = -(2π / N) n_{μν} H_N`. -/
theorem thooftCurvature_eq_const (N : ℕ) (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    thooftCurvature N n μ ν x =
      -((2 * π / (N : ℝ)) * (n.val μ ν : ℝ) : ℂ) • fundCocharacter N := by
  unfold thooftCurvature
  rw [thooftPotential_coordDeriv, thooftPotential_coordDeriv]
  have hcomm : thooftPotential N n μ x * thooftPotential N n ν x -
      thooftPotential N n ν x * thooftPotential N n μ x = 0 := by
    unfold thooftPotential
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm, sub_self]
  rw [hcomm, smul_zero, add_zero, n.skew μ ν, ← sub_smul]
  congr 1; push_cast; ring

/-- Every transition matrix `Ω_μ(x)` lies in `SU(N)` for all `N ≥ 1`, `μ`, and `x ∈ ℝ⁴`. -/
theorem thooftTransition_mem_SU {N : ℕ} (hN : 1 ≤ N) (n : THooftFluxTensor) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    thooftTransition N n μ x ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  let s : ℝ := (π / (N : ℝ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℝ) * x ρ)
  let θ : Fin N → ℝ := fun i => s * (fundCocharacterDiag N i : ℝ)
  have hsum : ∑ i : Fin N, θ i = 0 := by
    dsimp [θ]; rw [← Finset.mul_sum]
    have htr : Matrix.trace (fundCocharacterRat N) = 0 := fundCocharacterRat_trace hN
    unfold fundCocharacterRat at htr
    rw [Matrix.trace_diagonal] at htr
    have hR : (∑ i : Fin N, (fundCocharacterDiag N i : ℝ)) = 0 := by exact_mod_cast htr
    rw [hR, mul_zero]
  have harg : ((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) •
      fundCocharacter N = Matrix.diagonal (fun i => (θ i : ℂ) * I) := by
    unfold fundCocharacter
    rw [← Matrix.diagonal_smul]
    congr 1; ext i; dsimp [θ, s]; push_cast; ring
  unfold thooftTransition
  rw [harg]
  exact exp_diagonal_pureImag_mem_SU θ hsum

lemma thooftTransition_eq_diagonal (N : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    thooftTransition N n μ x = Matrix.diagonal (fun i =>
      Complex.exp (((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) *
        (fundCocharacterDiag N i : ℂ))) := by
  unfold thooftTransition fundCocharacter
  rw [← Matrix.diagonal_smul, exp_diagonal_complex]; rfl

lemma thooftTransitionInv_eq_diagonal (N : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    thooftTransitionInv N n μ x = Matrix.diagonal (fun i =>
      Complex.exp (-(((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) *
        (fundCocharacterDiag N i : ℂ)))) := by
  unfold thooftTransitionInv fundCocharacter
  rw [← Matrix.diagonal_smul, exp_diagonal_complex]
  congr 1; ext i; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma thooftTransition_mul_inv (N : ℕ) (n : THooftFluxTensor) (μ : Fin 4) (x : Fin 4 → ℝ) :
    thooftTransition N n μ x * thooftTransitionInv N n μ x = 1 := by
  rw [thooftTransition_eq_diagonal, thooftTransitionInv_eq_diagonal, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i => Complex.exp (((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) *
      (fundCocharacterDiag N i : ℂ)) *
      Complex.exp (-(((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) *
      (fundCocharacterDiag N i : ℂ)))) = fun _ => (1 : ℂ) := by
    ext i; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h1, Matrix.diagonal_one]

/-- Exact derivative of the transition function: `∂_ν Ω_μ(x) = ((π i / N) n_{μν} H_N) Ω_μ(x)`. -/
theorem thooftTransition_coordDeriv (N : ℕ) (n : THooftFluxTensor) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    coordDeriv (thooftTransition N n μ) ν x =
      (((π * I / (N : ℂ)) * (n.val μ ν : ℂ)) • fundCocharacter N) * thooftTransition N n μ x := by
  let a : Fin N → ℂ := fun i =>
    ((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) *
      (fundCocharacterDiag N i : ℂ)
  let b : Fin N → ℂ := fun i =>
    ((π * I / (N : ℂ)) * (n.val μ ν : ℂ)) * (fundCocharacterDiag N i : ℂ)
  ext i j
  unfold coordDeriv
  rw [thooftTransition_eq_diagonal]
  unfold fundCocharacter
  rw [← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    have hfn : (fun t : ℝ => thooftTransition N n μ (Function.update x ν (x ν + t)) i i) =
        fun t : ℝ => Complex.exp (a i + b i * (t : ℂ)) := by
      ext t
      rw [thooftTransition_eq_diagonal, Matrix.diagonal_apply_eq]
      congr 1
      have hsC : (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (Function.update x ν (x ν + t) ρ : ℂ)) =
          (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)) + (n.val μ ν : ℂ) * (t : ℂ) := by
        exact_mod_cast sum_update_shift (fun ρ => (n.val μ ρ : ℝ)) x ν t
      rw [hsC]; dsimp [a, b]; ring
    rw [hfn, Matrix.diagonal_apply_eq]
    have hexp := (Complex.hasDerivAt_exp (a i + b i * ((0 : ℝ) : ℂ))).comp (0 : ℝ)
      (hasDerivAt_linear_complex (a i) (b i))
    simpa [a, b, Function.comp_def, mul_comm] using hexp.deriv
  · have hfn : (fun t : ℝ => thooftTransition N n μ (Function.update x ν (x ν + t)) i j) =
        fun _ : ℝ => (0 : ℂ) := by
      ext t; rw [thooftTransition_eq_diagonal, Matrix.diagonal_apply_ne _ hij]
    rw [hfn, Matrix.diagonal_apply_ne _ hij, deriv_const]

/-- **Exact Gauge-Transformation Law on `T⁴`:** Shifting `x ↦ x + e_μ` transforms the gauge
potential by `A_ν(x + e_μ) = Ω_μ(x) A_ν(x) Ω_μ(x)⁻¹ + i (∂_ν Ω_μ(x)) Ω_μ(x)⁻¹`. -/
theorem thooftPotential_gauge_transform (N : ℕ) (n : THooftFluxTensor) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) :
    thooftPotential N n ν (shiftCoord x μ) =
      thooftTransition N n μ x * thooftPotential N n ν x * thooftTransitionInv N n μ x +
        I • (coordDeriv (thooftTransition N n μ) ν x * thooftTransitionInv N n μ x) := by
  have hcomm : thooftTransition N n μ x * thooftPotential N n ν x * thooftTransitionInv N n μ x =
      thooftPotential N n ν x := by
    rw [thooftTransition_eq_diagonal, thooftTransitionInv_eq_diagonal]
    unfold thooftPotential fundCocharacter
    rw [← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hcomm, thooftTransition_coordDeriv, Matrix.mul_assoc, thooftTransition_mul_inv, mul_one,
    smul_smul]
  unfold thooftPotential shiftCoord
  rw [sum_update_shift, ← add_smul]
  congr 1; push_cast
  have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
  calc -((π : ℂ) / (N : ℂ) * ((∑ ρ : Fin 4, (n.val ρ ν : ℂ) * (x ρ : ℂ)) + (n.val μ ν : ℂ) * 1))
      = -((π : ℂ) / (N : ℂ) * (∑ ρ : Fin 4, (n.val ρ ν : ℂ) * (x ρ : ℂ))) +
          (I * I) * ((π : ℂ) / (N : ℂ) * (n.val μ ν : ℂ)) := by rw [hI2]; ring
    _ = _ := by ring

/-- **Exact `'t Hooft` Twisted Cocycle Identity on `T⁴`:** For every `N ≥ 1`, `μ, ν : Fin 4`,
and `x ∈ ℝ⁴`,
`Ω_μ(x + e_ν) · Ω_ν(x) = e^{2πi n_{μν} / N} · Ω_ν(x + e_μ) · Ω_μ(x)`. -/
theorem thooftTransition_cocycle {N : ℕ} (hN : 1 ≤ N) (n : THooftFluxTensor) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) :
    thooftTransition N n μ (shiftCoord x ν) * thooftTransition N n ν x =
      Complex.exp (2 * π * I * (n.val μ ν : ℂ) / (N : ℂ)) •
        (thooftTransition N n ν (shiftCoord x μ) * thooftTransition N n μ x) := by
  have hcenter : psuNLoop N (n.val μ ν : ℝ) *
      (thooftTransition N n ν (shiftCoord x μ) * thooftTransition N n μ x) =
      Complex.exp (2 * π * I * (n.val μ ν : ℂ) / (N : ℂ)) •
        (thooftTransition N n ν (shiftCoord x μ) * thooftTransition N n μ x) := by
    rw [psuNLoop_at_int hN (n.val μ ν), Matrix.smul_mul, one_mul]
  rw [← hcenter, psuNLoop_eq_diagonal, thooftTransition_eq_diagonal, thooftTransition_eq_diagonal,
    thooftTransition_eq_diagonal, thooftTransition_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold shiftCoord
  have hs1 : (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (Function.update x ν (x ν + 1) ρ : ℂ)) =
      (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)) + (n.val μ ν : ℂ) := by
    have hR := sum_update_shift (fun ρ => (n.val μ ρ : ℝ)) x ν 1
    simpa [mul_one] using (show (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (Function.update x ν (x ν + 1) ρ : ℂ)) =
      (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)) + (n.val μ ν : ℂ) * (1 : ℂ) by exact_mod_cast hR)
  have hs2 : (∑ ρ : Fin 4, (n.val ν ρ : ℂ) * (Function.update x μ (x μ + 1) ρ : ℂ)) =
      (∑ ρ : Fin 4, (n.val ν ρ : ℂ) * (x ρ : ℂ)) + (n.val ν μ : ℂ) := by
    have hR := sum_update_shift (fun ρ => (n.val ν ρ : ℝ)) x μ 1
    simpa [mul_one] using (show (∑ ρ : Fin 4, (n.val ν ρ : ℂ) * (Function.update x μ (x μ + 1) ρ : ℂ)) =
      (∑ ρ : Fin 4, (n.val ν ρ : ℂ) * (x ρ : ℂ)) + (n.val ν μ : ℂ) * (1 : ℂ) by exact_mod_cast hR)
  rw [hs1, hs2, n.skew μ ν, Complex.ofReal_intCast]
  push_cast; ring

/-! ### 2. Exact 4D Lebesgue Chern–Weil Instanton Integral on `T⁴` -/

/-- Oriented hyperbolic `H ⊕ H ⊕ H` flux vector `B ∈ ℤ⁶` associated to an antisymmetric `'t Hooft`
flux tensor `n_{μν}`: `(n₀₁, n₂₃, n₀₂, n₃₁, n₀₃, n₁₂)` (with `n₃₁ = -n₁₃`, matching the positive
orientation `(dx⁰ ∧ dx²) ∧ (dx³ ∧ dx¹) = +d⁴x`). -/
def fluxVecOfTensor (n : THooftFluxTensor) : Fin 6 → ℤ :=
  ![n.val 0 1, n.val 2 3, n.val 0 2, n.val 3 1, n.val 0 3, n.val 1 2]

/-- Exact evaluation of `pontryaginSquareLift t4Form` on `fluxVecOfTensor n`:
`𝒫(B) = 2 (n₀₁ n₂₃ - n₀₂ n₁₃ + n₀₃ n₁₂)`. -/
theorem pontryaginSquareLift_t4Form_fluxVecOfTensor (n : THooftFluxTensor) :
    pontryaginSquareLift t4Form (fluxVecOfTensor n) =
      2 * (n.val 0 1 * n.val 2 3 - n.val 0 2 * n.val 1 3 + n.val 0 3 * n.val 1 2) := by
  have ht4 : t4Form =
      (![![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
        ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h31 : n.val 3 1 = -n.val 1 3 := n.skew 1 3
  unfold pontryaginSquareLift intersectionPairing fluxVecOfTensor
  rw [ht4]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  rw [h31]; ring

/-- Exact 4D Chern–Weil instanton number of the `'t Hooft` twisted `PSU(N)` gauge field on `T⁴`,
defined directly as a Mathlib Lebesgue integral over `[0, 1]⁴`:
`Q(A) = -(1 / (32 π²)) ∫_{[0,1]⁴} ∑_{μνρσ} ε_{μνρσ} Re(Tr(F_{μν} F_{ρσ})) d⁴x`. -/
def thooftChernWeilIntegral (N : ℕ) (n : THooftFluxTensor) : ℝ :=
  -(1 / (32 * π ^ 2)) *
    ∫ x in unitCube4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          (Matrix.trace (thooftCurvature N n μ ν x * thooftCurvature N n ρ σ x)).re

/-- Exact complex 4D Chern–Weil instanton integral `∫_{[0,1]⁴} q_{PSU}(F) d⁴x`. -/
def thooftChernWeilIntegralComplex (N : ℕ) (n : THooftFluxTensor) : ℂ :=
  ∫ x in unitCube4, psuNInstantonDensity N (fun μ ν => thooftCurvature N n μ ν x)

/-- Exact trace of `F_{μν}(x) F_{ρσ}(x)` for the constant-curvature `'t Hooft` connection. -/
lemma thooftCurvature_trace_mul {N : ℕ} (hN : 1 ≤ N) (n : THooftFluxTensor)
    (μ ν ρ σ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix.trace (thooftCurvature N n μ ν x * thooftCurvature N n ρ σ x) =
      ((4 * π ^ 2 * ((N : ℝ) - 1) / (N : ℝ) * (n.val μ ν : ℝ) * (n.val ρ σ : ℝ) : ℝ) : ℂ) := by
  rw [thooftCurvature_eq_const, thooftCurvature_eq_const, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, fundCocharacter_trace_sq hN]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [smul_eq_mul]
  push_cast; field_simp [hN0]; ring

/-- **First-Principles 4D Chern–Weil Integral Theorem on `T⁴` (Real Form):**
For every `N ≥ 1` and every antisymmetric integer `'t Hooft` flux tensor `n_{μν}`, the exact
4D Lebesgue integral `Q(A) = -(1 / (32 π²)) ∫_{[0,1]⁴} ∑ ε_{μνρσ} Tr(F_{μν} F_{ρσ}) d⁴x` equals
`psunFracInstanton N t4Form (fluxVecOfTensor n) = -((N - 1) / (2N)) · 𝒫(B)`. -/
theorem thooftChernWeilIntegral_eq_psunFracInstanton {N : ℕ} (hN : 1 ≤ N)
    (n : THooftFluxTensor) :
    thooftChernWeilIntegral N n =
      (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) := by
  unfold thooftChernWeilIntegral
  have hconst : ∀ x : Fin 4 → ℝ,
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          (Matrix.trace (thooftCurvature N n μ ν x * thooftCurvature N n ρ σ x)).re) =
      (4 * π ^ 2 * ((N : ℝ) - 1) / (N : ℝ)) *
        ((8 * (n.val 0 1 * n.val 2 3 - n.val 0 2 * n.val 1 3 + n.val 0 3 * n.val 1 2) : ℤ) : ℝ) := by
    intro x
    have hre : ∀ μ ν ρ σ : Fin 4,
        (Matrix.trace (thooftCurvature N n μ ν x * thooftCurvature N n ρ σ x)).re =
          4 * π ^ 2 * ((N : ℝ) - 1) / (N : ℝ) * (n.val μ ν : ℝ) * (n.val ρ σ : ℝ) := by
      intro μ ν ρ σ
      rw [thooftCurvature_trace_mul hN n μ ν ρ σ x, Complex.ofReal_re]
    simp_rw [hre]
    have hfac : ∀ μ ν ρ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          (4 * π ^ 2 * ((N : ℝ) - 1) / (N : ℝ) * (n.val μ ν : ℝ) * (n.val ρ σ : ℝ)) =
        (4 * π ^ 2 * ((N : ℝ) - 1) / (N : ℝ)) *
          ((leviCivita4 μ ν ρ σ * n.val μ ν * n.val ρ σ : ℤ) : ℝ) := by
      intro μ ν ρ σ; push_cast; ring
    simp_rw [hfac, ← Finset.mul_sum]
    congr 1
    exact_mod_cast sum_leviCivita4_skew n.val n.skew
  simp_rw [hconst]
  rw [setIntegral_const_unitCube4]
  unfold psunFracInstanton
  rw [pontryaginSquareLift_t4Form_fluxVecOfTensor]
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hpi, hN0]; ring

/-- **First-Principles 4D Chern–Weil Integral Theorem on `T⁴` (Complex Density Form):**
The complex Lebesgue integral `∫_{[0,1]⁴} psuNInstantonDensity N (F x) d⁴x` equals
`(psunFracInstanton N t4Form (fluxVecOfTensor n) : ℂ)`. -/
theorem thooftChernWeilIntegralComplex_eq_psunFracInstanton {N : ℕ} (hN : 1 ≤ N)
    (n : THooftFluxTensor) :
    thooftChernWeilIntegralComplex N n =
      (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℂ) := by
  unfold thooftChernWeilIntegralComplex psuNInstantonDensity
  have hproj : ∀ μ ν x, tracelessProj N (thooftCurvature N n μ ν x) = thooftCurvature N n μ ν x := by
    intro μ ν x
    unfold tracelessProj
    rw [thooftCurvature_eq_const, Matrix.trace_smul, fundCocharacter_trace hN, smul_zero, zero_div,
      zero_smul, sub_zero]
  simp_rw [hproj, thooftCurvature_trace_mul hN]
  rw [setIntegral_const_unitCube4]
  have hfac : ∀ μ ν ρ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : ℂ) *
        ((4 * π ^ 2 * ((N : ℝ) - 1) / (N : ℝ) * (n.val μ ν : ℝ) * (n.val ρ σ : ℝ) : ℝ) : ℂ) =
      (4 * (π : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ)) *
        ((leviCivita4 μ ν ρ σ * n.val μ ν * n.val ρ σ : ℤ) : ℂ) := by
    intro μ ν ρ σ; push_cast; ring
  simp_rw [hfac, ← Finset.mul_sum]
  have hZ : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      ((leviCivita4 μ ν ρ σ * n.val μ ν * n.val ρ σ : ℤ) : ℂ)) =
      ((8 * (n.val 0 1 * n.val 2 3 - n.val 0 2 * n.val 1 3 + n.val 0 3 * n.val 1 2) : ℤ) : ℂ) := by
    exact_mod_cast sum_leviCivita4_skew n.val n.skew
  rw [hZ]
  unfold psunFracInstanton
  rw [pontryaginSquareLift_t4Form_fluxVecOfTensor]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hpi, hN0]; ring

/-- Unit-flux `'t Hooft` tensor on `T⁴` with `n₀₁ = n₂₃ = 1` (and all other independent
components `0`), matching `t4UnitFlux = ![1, 1, 0, 0, 0, 0]`. -/
def t4UnitFluxTensor : THooftFluxTensor where
  val
    | 0, 1 => 1
    | 1, 0 => -1
    | 2, 3 => 1
    | 3, 2 => -1
    | _, _ => 0
  skew := by decide

theorem fluxVecOfTensor_t4UnitFluxTensor :
    fluxVecOfTensor t4UnitFluxTensor = t4UnitFlux := by
  decide

/-- Concrete witness: the unit-flux `'t Hooft` connection on `T⁴` has exact Lebesgue Chern–Weil
integral `-((N - 1) / N)` for every `N ≥ 1`. -/
theorem thooftChernWeilIntegral_unit {N : ℕ} (hN : 1 ≤ N) :
    thooftChernWeilIntegral N t4UnitFluxTensor = -(((N : ℝ) - 1) / (N : ℝ)) := by
  rw [thooftChernWeilIntegral_eq_psunFracInstanton hN, fluxVecOfTensor_t4UnitFluxTensor]
  unfold psunFracInstanton
  rw [t4_pontryagin_unit]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hN0]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
