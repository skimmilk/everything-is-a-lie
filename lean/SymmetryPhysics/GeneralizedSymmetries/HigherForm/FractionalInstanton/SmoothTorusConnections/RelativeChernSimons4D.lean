/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.CovariantBianchi4D

/-!
# Exact Non-Abelian 4D Relative Chern–Simons Transgression Identity

This module establishes the exact pointwise non-abelian Chern–Simons transgression identity on
`ℝ⁴ = Fin 4 → ℝ` uniformly over `[RCLike 𝕜]` (covering both `ℂ` for `PSU(N)` and `ℝ` for
`SO(N)` / `PSO(N)`):

1. **Relative Chern–Simons Current & Transgression Integral:** For any two `C²` matrix-valued
   1-forms `A₀, A₁` with difference `a = A₁ - A₀`, defines
   `J^μ(x) = ∑_{νρσ} ε_{μνρσ} Tr(a_ν (F₀_{ρσ} + D₀_ρ a_σ + (2/3) a_ρ a_σ))`
   and proves it equals the exact transgression integral `∫₀¹ ∑ ε_{μνρσ} Tr(a_ν F(t)_{ρσ}) dt`
   along `A(t) = A₀ + t a`.
2. **Exact Pointwise Non-Abelian Divergence Identity (`relChernSimonsCurrent_div_eq`):**
   `∑_μ ∂_μ J^μ(x) = (1/4) ∑_{μνρσ} ε_{μνρσ} (Tr(F₁_{μν} F₁_{ρσ}) - Tr(F₀_{μν} F₀_{ρσ}))`.
3. **Proved Adjoint Tensoriality & `T⁴`-Periodicity:** Proves directly from the twisted connection
   boundary conditions that `a = A₁ - A₀` transforms homogeneously in the adjoint representation
   `a_ν(x + e_τ) = Ω_τ(x) a_ν(x) Ω_τ(x)⁻¹`, and deduces that `J^μ` is `C¹`, gauge-invariant, and
   strictly `ℤ⁴`-periodic on `T⁴`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real MeasureTheory
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. Relative Chern–Simons Current and Exact Transgression Integral -/

/-- Exact relative Chern–Simons current (dual to the relative Chern–Simons 3-form) for any two
matrix-valued 1-forms `A₀, A₁`:
`J^μ(x) = ∑_{νρσ} ε_{μνρσ} Tr(a_ν (F₀_{ρσ} + D₀_ρ a_σ + (2/3) a_ρ a_σ))`, where `a = A₁ - A₀`. -/
def relChernSimonsCurrent {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜) (μ : Fin 4) (x : Fin 4 → ℝ) : 𝕜 :=
  ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) *
      Matrix.trace ((A₁ ν x - A₀ ν x) *
        (ymCurvature A₀ ρ σ x +
          covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ x +
          (2 / 3 : 𝕜) • ((A₁ ρ x - A₀ ρ x) * (A₁ σ x - A₀ σ x))))

/-- Regularity: for `C²` connections `A₀, A₁`, the relative Chern–Simons current `J^μ` is `C¹`. -/
theorem contDiff_one_relChernSimonsCurrent {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    (hA₀ : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (hA₁ : ∀ ν, ContDiff ℝ 2 (A₁ ν)) (μ : Fin 4) :
    ContDiff ℝ 1 (relChernSimonsCurrent A₀ A₁ μ) := by
  unfold relChernSimonsCurrent
  refine ContDiff.sum fun ν _ => ContDiff.sum fun ρ _ => ContDiff.sum fun σ _ => ?_
  have ha : ∀ α, ContDiff ℝ 2 (fun y => A₁ α y - A₀ α y) := fun α => (hA₁ α).sub (hA₀ α)
  have hDa : ContDiff ℝ 1 (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) := by
    unfold covDeriv
    exact (contDiff_one_partialDeriv4 (ha σ) ρ).add
      ((contDiff_mat_mul4 ((hA₀ ρ).of_le (by norm_num)) ((ha σ).of_le (by norm_num))).sub
       (contDiff_mat_mul4 ((ha σ).of_le (by norm_num)) ((hA₀ ρ).of_le (by norm_num))))
  have haa : ContDiff ℝ 1 (fun y => (2 / 3 : 𝕜) • ((A₁ ρ y - A₀ ρ y) * (A₁ σ y - A₀ σ y))) :=
    (contDiff_mat_mul4 ((ha ρ).of_le (by norm_num)) ((ha σ).of_le (by norm_num))).const_smul _
  have hinner : ContDiff ℝ 1 (fun y => (A₁ ν y - A₀ ν y) *
      (ymCurvature A₀ ρ σ y + covDeriv A₀ (fun z => A₁ σ z - A₀ σ z) ρ y +
        (2 / 3 : 𝕜) • ((A₁ ρ y - A₀ ρ y) * (A₁ σ y - A₀ σ y)))) :=
    contDiff_mat_mul4 ((ha ν).of_le (by norm_num))
      (((contDiff_one_ymCurvature hA₀ ρ σ).add hDa).add haa)
  exact contDiff_const.mul (contDiff_mat_trace4 hinner)

/-- Curvature along the linear interpolation `A(t) = A₀ + t (A₁ - A₀)` expands quadratically as
`F(t)_{ρσ} = F₀_{ρσ} + t (D₀_ρ a_σ - D₀_σ a_ρ) + t² [a_ρ, a_σ]`. -/
lemma ymCurvature_interp {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hA₀ : ∀ ν, DifferentiableAt ℝ (A₀ ν) x) (hA₁ : ∀ ν, DifferentiableAt ℝ (A₁ ν) x)
    (t : ℝ) (ρ σ : Fin 4) :
    ymCurvature (fun α y => A₀ α y + (t : 𝕜) • (A₁ α y - A₀ α y)) ρ σ x =
      ymCurvature A₀ ρ σ x +
      (t : 𝕜) • (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ x -
        covDeriv A₀ (fun y => A₁ ρ y - A₀ ρ y) σ x) +
      ((t : 𝕜) ^ 2) • ((A₁ ρ x - A₀ ρ x) * (A₁ σ x - A₀ σ x) -
        (A₁ σ x - A₀ σ x) * (A₁ ρ x - A₀ ρ x)) := by
  have ha : ∀ α, DifferentiableAt ℝ (fun y => A₁ α y - A₀ α y) x := fun α =>
    (hA₁ α).fun_sub (hA₀ α)
  have hts : ∀ α, DifferentiableAt ℝ (fun y => (t : 𝕜) • (A₁ α y - A₀ α y)) x := fun α =>
    (ha α).const_smul (t : 𝕜)
  unfold ymCurvature covDeriv
  change partialDeriv4 (fun y => A₀ σ y + (t : 𝕜) • (A₁ σ y - A₀ σ y)) ρ x -
      partialDeriv4 (fun y => A₀ ρ y + (t : 𝕜) • (A₁ ρ y - A₀ ρ y)) σ x + _ = _
  rw [partialDeriv4_add (hA₀ σ) (hts σ) ρ,
    partialDeriv4_const_smul (t : 𝕜) (ha σ) ρ,
    partialDeriv4_add (hA₀ ρ) (hts ρ) σ,
    partialDeriv4_const_smul (t : 𝕜) (ha ρ) σ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, pow_two]
  simp only [smul_add, smul_sub, smul_smul]
  abel

/-- **Exact Transgression Integral Representation:**
`J^μ(x) = ∫₀¹ ∑_{νρσ} ε_{μνρσ} Tr(a_ν(x) F(t)_{ρσ}(x)) dt` for `A(t) = A₀ + t (A₁ - A₀)`. -/
theorem relChernSimonsCurrent_eq_transgression_integral {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hA₀ : ∀ ν, DifferentiableAt ℝ (A₀ ν) x) (hA₁ : ∀ ν, DifferentiableAt ℝ (A₁ ν) x)
    (μ : Fin 4) :
    ∫ t in (0 : ℝ)..1,
      ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace ((A₁ ν x - A₀ ν x) *
            ymCurvature (fun α y => A₀ α y + (t : 𝕜) • (A₁ α y - A₀ α y)) ρ σ x) =
      relChernSimonsCurrent A₀ A₁ μ x := by
  let a : Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun α => A₁ α x - A₀ α x
  let F0 : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun ρ σ => ymCurvature A₀ ρ σ x
  let Da : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜 :=
    fun ρ σ => covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ x
  let c0 : 𝕜 := ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * F0 ρ σ).trace
  let c1 : 𝕜 := ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * Da ρ σ).trace
  let c2 : 𝕜 := ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * (a ρ * a σ)).trace
  let e34 : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.1, p.2.2, p.2.1), invFun := fun p => (p.1, p.2.2, p.2.1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hswap_Da :
      (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * Da σ ρ).trace) =
      -c1 := by
    rw [sum3_relabel e34]
    simp only [e34, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib, c1]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun σ _ => by rw [leviCivita4_swap34, Int.cast_neg, neg_mul]
  have hswap_aa :
      (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * (a σ * a ρ)).trace) = -c2 := by
    rw [sum3_relabel e34]
    simp only [e34, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib, c2]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun σ _ => by rw [leviCivita4_swap34, Int.cast_neg, neg_mul]
  have hpoly : ∀ t : ℝ,
      (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace ((A₁ ν x - A₀ ν x) *
            ymCurvature (fun α y => A₀ α y + (t : 𝕜) • (A₁ α y - A₀ α y)) ρ σ x)) =
      c0 + t • ((2 : 𝕜) * c1) + (t ^ 2) • ((2 : 𝕜) * c2) := by
    intro t
    have hpt : ∀ ν ρ σ,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          Matrix.trace ((A₁ ν x - A₀ ν x) *
            ymCurvature (fun α y => A₀ α y + (t : 𝕜) • (A₁ α y - A₀ α y)) ρ σ x) =
        (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * F0 ρ σ).trace +
        ((t : 𝕜) * ((leviCivita4 μ ν ρ σ : 𝕜) * (a ν * Da ρ σ).trace) -
         (t : 𝕜) * ((leviCivita4 μ ν ρ σ : 𝕜) * (a ν * Da σ ρ).trace)) +
        (((t : 𝕜) ^ 2) * ((leviCivita4 μ ν ρ σ : 𝕜) * (a ν * (a ρ * a σ)).trace) -
         ((t : 𝕜) ^ 2) * ((leviCivita4 μ ν ρ σ : 𝕜) * (a ν * (a σ * a ρ)).trace)) := by
      intro ν ρ σ
      rw [ymCurvature_interp hA₀ hA₁ t ρ σ]
      simp only [a, F0, Da, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hswap_Da, hswap_aa]
    simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_pow]
    ring
  simp_rw [hpoly]
  have hi0 : IntervalIntegrable (fun _ : ℝ => c0) volume 0 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun t : ℝ => t • ((2 : 𝕜) * c1)) volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ => (t ^ 2) • ((2 : 𝕜) * c2)) volume 0 1 :=
    ((continuous_pow 2).smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const,
    integral_id, integral_pow]
  have hJ : relChernSimonsCurrent A₀ A₁ μ x = c0 + c1 + (2 / 3 : 𝕜) * c2 := by
    unfold relChernSimonsCurrent
    simp only [c0, c1, c2, a, F0, Da, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun σ _ => by ring
  rw [hJ]; norm_num; simp only [RCLike.real_smul_eq_coe_mul]; push_cast; ring

/-! ### 2. Exact Pointwise Non-Abelian Divergence Identity -/

/-- **Exact Pointwise Non-Abelian Relative Chern–Simons Divergence Identity:**
For ANY two `C²` matrix-valued 1-forms `A₀, A₁` on `ℝ⁴` over `𝕜 ∈ {ℝ, ℂ}`,
`∑_μ ∂_μ J^μ(x) = (1/4) ∑_{μνρσ} ε_{μνρσ} (Tr(F₁_{μν} F₁_{ρσ}) - Tr(F₀_{μν} F₀_{ρσ}))`. -/
theorem relChernSimonsCurrent_div_eq {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hA₀ : ∀ ν, ContDiffAt ℝ 2 (A₀ ν) x) (hA₁ : ∀ ν, ContDiffAt ℝ 2 (A₁ ν) x) :
    ∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x =
      (1 / 4 : 𝕜) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          (Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x) -
           Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) := by
  have hA₀d : ∀ α, DifferentiableAt ℝ (A₀ α) x := fun α => (hA₀ α).differentiableAt (by norm_num)
  have hA₁d : ∀ α, DifferentiableAt ℝ (A₁ α) x := fun α => (hA₁ α).differentiableAt (by norm_num)
  have ha_c2 : ∀ α, ContDiffAt ℝ 2 (fun y => A₁ α y - A₀ α y) x := fun α => (hA₁ α).sub (hA₀ α)
  have ha_d : ∀ α, DifferentiableAt ℝ (fun y => A₁ α y - A₀ α y) x := fun α =>
    (hA₁d α).fun_sub (hA₀d α)
  have hF0_d : ∀ ρ σ, DifferentiableAt ℝ (ymCurvature A₀ ρ σ) x := fun ρ σ => by
    unfold ymCurvature
    exact ((differentiableAt_partialDeriv4_of_contDiffAt (hA₀ σ) ρ).fun_sub
      (differentiableAt_partialDeriv4_of_contDiffAt (hA₀ ρ) σ)).fun_add
      ((differentiableAt_mat_mul4 (hA₀d ρ) (hA₀d σ)).fun_sub
       (differentiableAt_mat_mul4 (hA₀d σ) (hA₀d ρ)))
  have hDa_d : ∀ ρ σ, DifferentiableAt ℝ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) x := fun ρ σ => by
    unfold covDeriv
    exact (differentiableAt_partialDeriv4_of_contDiffAt (ha_c2 σ) ρ).fun_add
      ((differentiableAt_mat_mul4 (hA₀d ρ) (ha_d σ)).fun_sub
       (differentiableAt_mat_mul4 (ha_d σ) (hA₀d ρ)))
  let a : Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun α => A₁ α x - A₀ α x
  let F0 : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun ρ σ => ymCurvature A₀ ρ σ x
  let Da : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜 :=
    fun ρ σ => covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ x
  let S_DaF0 : 𝕜 := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) * (Da μ ν * F0 ρ σ).trace
  let S_F0aa : 𝕜 := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) * (F0 μ ν * a ρ * a σ).trace
  let S_DaDa : 𝕜 := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) * (Da μ ν * Da ρ σ).trace
  let S_Daaa : 𝕜 := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    (leviCivita4 μ ν ρ σ : 𝕜) * (Da μ ν * a ρ * a σ).trace
  let e234 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1),
      invFun := fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e243 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1),
      invFun := fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e23 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2),
      invFun := fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hLHS : ∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x =
      S_DaF0 + S_DaDa + S_F0aa + (2 : 𝕜) * S_Daaa := by
    have haa_d : ∀ ρ σ, DifferentiableAt ℝ
        (fun y => (2 / 3 : 𝕜) • ((A₁ ρ y - A₀ ρ y) * (A₁ σ y - A₀ σ y))) x := fun ρ σ =>
      (differentiableAt_mat_mul4 (ha_d ρ) (ha_d σ)).const_smul (2 / 3 : 𝕜)
    have hsum_d : ∀ ρ σ, DifferentiableAt ℝ (fun y =>
        ymCurvature A₀ ρ σ y + covDeriv A₀ (fun z => A₁ σ z - A₀ σ z) ρ y +
          (2 / 3 : 𝕜) • ((A₁ ρ y - A₀ ρ y) * (A₁ σ y - A₀ σ y))) x := fun ρ σ =>
      ((hF0_d ρ σ).fun_add (hDa_d ρ σ)).fun_add (haa_d ρ σ)
    have hd_term : ∀ μ ν ρ σ, DifferentiableAt ℝ (fun y => (leviCivita4 μ ν ρ σ : 𝕜) *
        Matrix.trace ((A₁ ν y - A₀ ν y) *
          (ymCurvature A₀ ρ σ y + covDeriv A₀ (fun z => A₁ σ z - A₀ σ z) ρ y +
            (2 / 3 : 𝕜) • ((A₁ ρ y - A₀ ρ y) * (A₁ σ y - A₀ σ y))))) x := fun μ ν ρ σ =>
      (differentiableAt_const _).fun_mul
        (differentiableAt_mat_trace4 (differentiableAt_mat_mul4 (ha_d ν) (hsum_d ρ σ)))
    have hdiv_exp : ∀ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x =
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, (leviCivita4 μ ν ρ σ : 𝕜) *
          ((Da μ ν * F0 ρ σ).trace +
           (a ν * covDeriv A₀ (ymCurvature A₀ ρ σ) μ x).trace +
           (Da μ ν * Da ρ σ).trace +
           (a ν * covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) μ x).trace +
           (2 / 3 : 𝕜) * ((Da μ ν * a ρ * a σ).trace + (a ν * Da μ ρ * a σ).trace +
             (a ν * a ρ * Da μ σ).trace)) := by
      intro μ; unfold relChernSimonsCurrent
      rw [partialDeriv4_finset_sum Finset.univ
        (fun ν _ => DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
          hd_term μ ν ρ σ) μ]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDeriv4_finset_sum Finset.univ
        (fun ρ _ => DifferentiableAt.fun_sum fun σ _ => hd_term μ ν ρ σ) μ]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [partialDeriv4_finset_sum Finset.univ (fun σ _ => hd_term μ ν ρ σ) μ]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hM_d := differentiableAt_mat_mul4 (ha_d ν) (hsum_d ρ σ)
      rw [partialDeriv4_const_mul _ (differentiableAt_mat_trace4 hM_d) μ,
        ← trace_covDeriv hM_d μ]
      congr 1
      rw [covDeriv_mul (ha_d ν) (hsum_d ρ σ) μ]
      have hcov_sum : covDeriv A₀ (fun y =>
          ymCurvature A₀ ρ σ y + covDeriv A₀ (fun z => A₁ σ z - A₀ σ z) ρ y +
            (2 / 3 : 𝕜) • ((A₁ ρ y - A₀ ρ y) * (A₁ σ y - A₀ σ y))) μ x =
          covDeriv A₀ (ymCurvature A₀ ρ σ) μ x +
          covDeriv A₀ (covDeriv A₀ (fun z => A₁ σ z - A₀ σ z) ρ) μ x +
          (2 / 3 : 𝕜) • (Da μ ρ * a σ + a ρ * Da μ σ) := by
        have hcov_add : ∀ {X Y : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜},
            DifferentiableAt ℝ X x → DifferentiableAt ℝ Y x →
            covDeriv A₀ (fun y => X y + Y y) μ x = covDeriv A₀ X μ x + covDeriv A₀ Y μ x := by
          intro X Y hX hY; unfold covDeriv; rw [partialDeriv4_add hX hY μ]
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
        have h3 : covDeriv A₀ (fun y => (2 / 3 : 𝕜) • ((A₁ ρ y - A₀ ρ y) * (A₁ σ y - A₀ σ y))) μ x =
            (2 / 3 : 𝕜) • (Da μ ρ * a σ + a ρ * Da μ σ) := by
          rw [← covDeriv_mul (ha_d ρ) (ha_d σ) μ]
          unfold covDeriv
          rw [partialDeriv4_const_smul (2 / 3 : 𝕜) (differentiableAt_mat_mul4 (ha_d ρ) (ha_d σ)) μ]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
        rw [hcov_add ((hF0_d ρ σ).fun_add (hDa_d ρ σ)) (haa_d ρ σ),
          hcov_add (hF0_d ρ σ) (hDa_d ρ σ), h3]
      rw [hcov_sum]
      simp only [a, F0, Da, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      ring
    simp_rw [hdiv_exp, mul_add, Finset.sum_add_distrib]
    have hBianchi : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * covDeriv A₀ (ymCurvature A₀ ρ σ) μ x).trace = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ν _ => ?_
      have hb := bianchi_sum_eps4 (𝕜 := 𝕜) hA₀ ν
      have htr : (a ν * ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) • covDeriv A₀ (ymCurvature A₀ ρ σ) μ x).trace = 0 := by
        rw [hb, Matrix.mul_zero, Matrix.trace_zero]
      simpa [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
        using htr
    have hRicci : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          (a ν * covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) μ x).trace = S_F0aa := by
      let T : 𝕜 := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          (a ν * covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) μ x).trace
      have hswap := sum_eps4_flip13 (𝕜 := 𝕜) (fun μ ν ρ σ =>
        (a ν * covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) μ x).trace)
      have h2T : (2 : 𝕜) * T =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (leviCivita4 μ ν ρ σ : 𝕜) *
              ((a ν * F0 μ ρ * a σ).trace - (a ν * a σ * F0 μ ρ).trace) := by
        have hdiff : T - (-T) = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (leviCivita4 μ ν ρ σ : 𝕜) *
              (a ν * (covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) μ x -
                covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) μ) ρ x)).trace := by
          rw [← hswap]
          simp only [T, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib]
        have hric : ∀ μ ν ρ σ,
            (a ν * (covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ) μ x -
              covDeriv A₀ (covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) μ) ρ x)).trace =
            (a ν * F0 μ ρ * a σ).trace - (a ν * a σ * F0 μ ρ).trace := fun μ ν ρ σ => by
          rw [covDeriv_comm hA₀d (ha_c2 σ) μ ρ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc]
        simp_rw [hric] at hdiff; linear_combination hdiff
      have ht1 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * F0 μ ρ * a σ).trace = S_F0aa := by
        rw [sum4_relabel e234]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
        simp only [e234, Equiv.coe_fn_mk]
        rw [leviCivita4_cycle243, Matrix.mul_assoc (a σ), Matrix.trace_mul_comm, Matrix.mul_assoc]
      have ht2 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * a σ * F0 μ ρ).trace = -S_F0aa := by
        rw [sum4_relabel e23]
        simp only [e23, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib, S_F0aa]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [leviCivita4_swap23, Int.cast_neg, neg_mul, Matrix.trace_mul_comm, Matrix.mul_assoc]
      simp_rw [mul_sub, Finset.sum_sub_distrib] at h2T
      rw [ht1, ht2] at h2T
      apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0); linear_combination h2T
    have hc2 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * Da μ ρ * a σ).trace = S_Daaa := by
      rw [sum4_relabel e234]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [e234, Equiv.coe_fn_mk]
      rw [leviCivita4_cycle243, Matrix.mul_assoc (a σ), Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc3 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (a ν * a ρ * Da μ σ).trace = S_Daaa := by
      rw [sum4_relabel e243]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [e243, Equiv.coe_fn_mk]
      rw [leviCivita4_cycle234, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hCubic : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * ((2 / 3 : 𝕜) * ((Da μ ν * a ρ * a σ).trace +
          (a ν * Da μ ρ * a σ).trace + (a ν * a ρ * Da μ σ).trace)) = (2 : 𝕜) * S_Daaa := by
      have hpull : ∀ μ ν ρ σ,
          (leviCivita4 μ ν ρ σ : 𝕜) * ((2 / 3 : 𝕜) * ((Da μ ν * a ρ * a σ).trace +
            (a ν * Da μ ρ * a σ).trace + (a ν * a ρ * Da μ σ).trace)) =
          (2 / 3 : 𝕜) * ((leviCivita4 μ ν ρ σ : 𝕜) * (Da μ ν * a ρ * a σ).trace) +
          (2 / 3 : 𝕜) * ((leviCivita4 μ ν ρ σ : 𝕜) * (a ν * Da μ ρ * a σ).trace) +
          (2 / 3 : 𝕜) * ((leviCivita4 μ ν ρ σ : 𝕜) * (a ν * a ρ * Da μ σ).trace) := fun _ _ _ _ => by
        ring
      simp_rw [hpull, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hc2, hc3]; change (2 / 3 : 𝕜) * S_Daaa + (2 / 3 : 𝕜) * S_Daaa + (2 / 3 : 𝕜) * S_Daaa = _
      ring
    simp only [mul_add, Finset.sum_add_distrib] at hCubic
    rw [hBianchi, hRicci, hCubic]
    change S_DaF0 + 0 + S_DaDa + S_F0aa + (2 : 𝕜) * S_Daaa = _; ring
  have hRHS : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) *
        (Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x) -
         Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x)) =
      (4 : 𝕜) * (S_DaF0 + S_DaDa + S_F0aa + (2 : 𝕜) * S_Daaa) := by
    have hF1 : ∀ α β, ymCurvature A₁ α β x =
        F0 α β + (Da α β - Da β α) + (a α * a β - a β * a α) := fun α β => by
      have hi := ymCurvature_interp hA₀d hA₁d 1 α β
      have h1 : (fun γ y => A₀ γ y + ((1 : ℝ) : 𝕜) • (A₁ γ y - A₀ γ y)) = A₁ := by funext γ y; simp
      rw [h1] at hi; simpa [F0, Da, a] using hi
    let α : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun μ ν => Da μ ν - Da ν μ
    let β : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun μ ν => a μ * a ν - a ν * a μ
    have hpt : ∀ μ ν ρ σ,
        (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x).trace -
        (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x).trace =
        (α μ ν * F0 ρ σ).trace + (F0 μ ν * α ρ σ).trace +
        (F0 μ ν * β ρ σ).trace + (β μ ν * F0 ρ σ).trace +
        (α μ ν * α ρ σ).trace +
        (α μ ν * β ρ σ).trace + (β μ ν * α ρ σ).trace +
        (β μ ν * β ρ σ).trace := fun μ ν ρ σ => by
      rw [hF1 μ ν, hF1 ρ σ]
      change (((F0 μ ν + α μ ν) + β μ ν) * ((F0 ρ σ + α ρ σ) + β ρ σ)).trace -
        (F0 μ ν * F0 ρ σ).trace = _
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]; ring
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hαF0 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (α μ ν * F0 ρ σ).trace = (2 : 𝕜) * S_DaF0 := by
      simp_rw [α, Matrix.sub_mul, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib,
        sum_eps4_flip12 (fun μ ν ρ σ => (Da μ ν * F0 ρ σ).trace)]
      change S_DaF0 - -S_DaF0 = _; ring
    have hF0β : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (F0 μ ν * β ρ σ).trace = (2 : 𝕜) * S_F0aa := by
      simp_rw [β, Matrix.mul_sub, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib,
        sum_eps4_flip34 (fun μ ν ρ σ => (F0 μ ν * (a ρ * a σ)).trace)]
      have heq : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) * (F0 μ ν * (a ρ * a σ)).trace = S_F0aa := by
        simp only [S_F0aa, Matrix.mul_assoc]
      rw [heq]; ring
    have hquad : ∀ (X Y : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜),
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) * ((X μ ν - X ν μ) * (Y ρ σ - Y σ ρ)).trace) =
        (4 : 𝕜) * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) * (X μ ν * Y ρ σ).trace) := fun X Y => by
      have h1 : ∀ μ ν ρ σ, ((X μ ν - X ν μ) * (Y ρ σ - Y σ ρ)).trace =
          (X μ ν * Y ρ σ).trace - (X μ ν * Y σ ρ).trace -
          (X ν μ * Y ρ σ).trace + (X ν μ * Y σ ρ).trace := fun μ ν ρ σ => by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]; ring
      simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_eps4_flip34 (fun μ ν ρ σ => (X μ ν * Y ρ σ).trace),
        sum_eps4_flip12 (fun μ ν ρ σ => (X μ ν * Y ρ σ).trace),
        sum_eps4_flip12 (fun μ ν ρ σ => (X μ ν * Y σ ρ).trace),
        sum_eps4_flip34 (fun μ ν ρ σ => (X μ ν * Y ρ σ).trace)]
      ring
    have hαα : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (α μ ν * α ρ σ).trace = (4 : 𝕜) * S_DaDa := hquad Da Da
    have hαβ : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (α μ ν * β ρ σ).trace = (4 : 𝕜) * S_Daaa := by
      simpa only [S_Daaa, Matrix.mul_assoc] using hquad Da (fun r s => a r * a s)
    have hββ : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) * (β μ ν * β ρ σ).trace = 0 := by
      rw [hquad (fun r s => a r * a s) (fun r s => a r * a s)]
      have hq : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) * ((a μ * a ν) * (a ρ * a σ)).trace = 0 := by
        simpa only [Matrix.mul_assoc] using sum_eps4_trace_quartic a
      rw [hq, mul_zero]
    rw [sum_eps4_pair_symm F0 α, sum_eps4_pair_symm β F0, sum_eps4_pair_symm β α,
      hαF0, hF0β, hαα, hαβ, hββ]
    ring
  rw [hLHS, hRHS]; ring

/-! ### 3. Proved Adjoint Tensoriality, Gauge Invariance, and Exact `T⁴`-Periodicity -/

/-- **Proved Adjoint Tensoriality of the Difference 1-Form:**
If `A₀` and `A₁` satisfy the same twisted boundary condition `A_ν(x + e_τ) = Ω A_ν Ω⁻¹ - (∂_ν Ω) Ω⁻¹`,
then their difference `a_ν = A₁_ν - A₀_ν` transforms homogeneously in the adjoint bundle:
`a_ν(x + e_τ) = Ω(x) a_ν(x) Ω(x)⁻¹`. -/
theorem diff_adjoint_tensoriality {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Ω ΩInv : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {τ ν : Fin 4} {x : Fin 4 → ℝ}
    (hbc₀ : A₀ ν (shiftCoord x τ) = Ω x * A₀ ν x * ΩInv x - partialDeriv4 Ω ν x * ΩInv x)
    (hbc₁ : A₁ ν (shiftCoord x τ) = Ω x * A₁ ν x * ΩInv x - partialDeriv4 Ω ν x * ΩInv x) :
    A₁ ν (shiftCoord x τ) - A₀ ν (shiftCoord x τ) = Ω x * (A₁ ν x - A₀ ν x) * ΩInv x := by
  rw [hbc₁, hbc₀]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel

/-- **Exact Gauge Invariance of the Relative Chern–Simons Current:**
`J^μ(A₀^g, A₁^g) = J^μ(A₀, A₁)` for any `C²` invertible gauge transformation `g`. -/
theorem relChernSimonsCurrent_gaugeTransform {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {g gInv : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hg_inv : ∀ y, g y * gInv y = 1)
    (hg_c2 : ContDiffAt ℝ 2 g x) (hgInv_d : DifferentiableAt ℝ gInv x)
    (hA₀_d : ∀ ν, DifferentiableAt ℝ (A₀ ν) x) (hA₁_d : ∀ ν, DifferentiableAt ℝ (A₁ ν) x)
    (μ : Fin 4) :
    relChernSimonsCurrent (gaugeTransform4D g gInv A₀) (gaugeTransform4D g gInv A₁) μ x =
      relChernSimonsCurrent A₀ A₁ μ x := by
  have hg_d : DifferentiableAt ℝ g x := hg_c2.differentiableAt (by norm_num)
  have hRL : gInv x * g x = 1 := mul_eq_one_comm.mp (hg_inv x)
  have hdiff_eq : ∀ α, (fun y => gaugeTransform4D g gInv A₁ α y - gaugeTransform4D g gInv A₀ α y) =
      fun y => g y * (A₁ α y - A₀ α y) * gInv y := fun α => by
    funext y; unfold gaugeTransform4D; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  unfold relChernSimonsCurrent
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ => congrArg ((leviCivita4 μ ν ρ σ : 𝕜) * ·) ?_
  rw [ymCurvature_gaugeTransform hg_inv hg_c2 hgInv_d hA₀_d ρ σ,
    hdiff_eq σ, covDeriv_gaugeTransform hg_inv hg_d hgInv_d ((hA₁_d σ).fun_sub (hA₀_d σ)) ρ]
  rw [congrFun (hdiff_eq ν) x, congrFun (hdiff_eq ρ) x, congrFun (hdiff_eq σ) x]
  have haa : (g x * (A₁ ρ x - A₀ ρ x) * gInv x) * (g x * (A₁ σ x - A₀ σ x) * gInv x) =
      g x * ((A₁ ρ x - A₀ ρ x) * (A₁ σ x - A₀ σ x)) * gInv x := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (gInv x) (g x), hRL, Matrix.one_mul]
  rw [haa]
  set M := ymCurvature A₀ ρ σ x + covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ x +
    (2 / 3 : 𝕜) • ((A₁ ρ x - A₀ ρ x) * (A₁ σ x - A₀ σ x))
  have hinner : g x * ymCurvature A₀ ρ σ x * gInv x +
      g x * covDeriv A₀ (fun y => A₁ σ y - A₀ σ y) ρ x * gInv x +
      (2 / 3 : 𝕜) • (g x * ((A₁ ρ x - A₀ ρ x) * (A₁ σ x - A₀ σ x)) * gInv x) =
      g x * M * gInv x := by
    simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hinner]
  calc (g x * (A₁ ν x - A₀ ν x) * gInv x * (g x * M * gInv x)).trace
      = (g x * ((A₁ ν x - A₀ ν x) * (gInv x * g x) * M) * gInv x).trace := by
          simp only [Matrix.mul_assoc]
    _ = (g x * ((A₁ ν x - A₀ ν x) * M) * gInv x).trace := by rw [hRL, Matrix.mul_one]
    _ = (gInv x * g x * ((A₁ ν x - A₀ ν x) * M)).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((A₁ ν x - A₀ ν x) * M).trace := by rw [hRL, Matrix.one_mul]

/-- **Exact `T⁴`-Periodicity of the Relative Chern–Simons Current:**
Whenever `A₀, A₁` are `C²` connections obeying the same smooth invertible twisted boundary
condition `Ω` in direction `τ : Fin 4`, `J^μ(x + e_τ) = J^μ(x)` identically for all `μ, x`. -/
theorem relChernSimonsCurrent_periodic_of_same_bc {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Ω ΩInv : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {τ : Fin 4}
    (hΩ_inv : ∀ y, Ω y * ΩInv y = 1)
    (hΩ_c2 : ContDiff ℝ 2 Ω) (hΩInv_c2 : ContDiff ℝ 2 ΩInv)
    (hA₀_c2 : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (hA₁_c2 : ∀ ν, ContDiff ℝ 2 (A₁ ν))
    (hbc₀ : ∀ ν y, A₀ ν (shiftCoord y τ) = gaugeTransform4D Ω ΩInv A₀ ν y)
    (hbc₁ : ∀ ν y, A₁ ν (shiftCoord y τ) = gaugeTransform4D Ω ΩInv A₁ ν y)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    relChernSimonsCurrent A₀ A₁ μ (shiftCoord x τ) = relChernSimonsCurrent A₀ A₁ μ x := by
  have hshift : relChernSimonsCurrent A₀ A₁ μ (shiftCoord x τ) =
      relChernSimonsCurrent (fun ν y => A₀ ν (shiftCoord y τ))
        (fun ν y => A₁ ν (shiftCoord y τ)) μ x := by
    unfold relChernSimonsCurrent ymCurvature covDeriv
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    rw [partialDeriv4_shiftCoord (A₀ σ) τ ρ x, partialDeriv4_shiftCoord (A₀ ρ) τ σ x]
    have hpd : partialDeriv4 (fun y => A₁ σ (shiftCoord y τ) - A₀ σ (shiftCoord y τ)) ρ x =
        partialDeriv4 (fun y => A₁ σ y - A₀ σ y) ρ (shiftCoord x τ) :=
      partialDeriv4_shiftCoord (fun y => A₁ σ y - A₀ σ y) τ ρ x
    rw [hpd]
  have heq₀ : (fun ν y => A₀ ν (shiftCoord y τ)) = gaugeTransform4D Ω ΩInv A₀ := by
    funext ν y; exact hbc₀ ν y
  have heq₁ : (fun ν y => A₁ ν (shiftCoord y τ)) = gaugeTransform4D Ω ΩInv A₁ := by
    funext ν y; exact hbc₁ ν y
  rw [hshift, heq₀, heq₁]
  exact relChernSimonsCurrent_gaugeTransform hΩ_inv hΩ_c2.contDiffAt
    (hΩInv_c2.differentiable (by norm_num) x)
    (fun ν => (hA₀_c2 ν).differentiable (by norm_num) x)
    (fun ν => (hA₁_c2 ν).differentiable (by norm_num) x) μ

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
