/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.TwistedTorusConnection

/-!
# 4D Covariant Derivative Calculus, Ricci Commutator, and Non-Abelian Bianchi Identity

This helper module establishes the core 4D differential-algebraic identities used in the
non-abelian relative Chern–Simons transgression theorem over `[RCLike 𝕜]` (`ℂ` and `ℝ`):

1. 4D Levi-Civita permutation sign identities, index-relabeling lemmas on 3- and 4-fold `Fin 4`
   sums, and vanishing of the quartic antisymmetrized trace
   `∑_{μνρσ} ε_{μνρσ} Tr(a_μ a_ν a_ρ a_σ) = 0`.
2. Adjoint covariant derivative rules: `Tr(D_μ X) = ∂_μ Tr(X)` and the Leibniz rule
   `D_μ(X Y) = (D_μ X) Y + X (D_μ Y)`.
3. Exact Ricci commutator identity `[D_μ, D_ρ] X = [F_{μρ}, X]` and exact non-abelian 4D Bianchi
   identity `∑_{μ,ρ,σ} ε_{μνρσ} D_μ F_{ρσ} = 0` for arbitrary `C²` connections.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. 4D Levi-Civita Permutation and Sum-Relabeling Identities -/

lemma leviCivita4_swap12 (μ ν ρ σ : Fin 4) :
    leviCivita4 ν μ ρ σ = -leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_swap23 (μ ν ρ σ : Fin 4) :
    leviCivita4 μ ρ ν σ = -leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_swap34 (μ ν ρ σ : Fin 4) :
    leviCivita4 μ ν σ ρ = -leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_swap13 (μ ν ρ σ : Fin 4) :
    leviCivita4 ρ ν μ σ = -leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_swap14 (μ ν ρ σ : Fin 4) :
    leviCivita4 σ ν ρ μ = -leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_cycle234 (μ ν ρ σ : Fin 4) :
    leviCivita4 μ ρ σ ν = leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_cycle243 (μ ν ρ σ : Fin 4) :
    leviCivita4 μ σ ν ρ = leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_cycle134 (μ ν ρ σ : Fin 4) :
    leviCivita4 ρ ν σ μ = leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_cycle4 (μ ν ρ σ : Fin 4) :
    leviCivita4 ν ρ σ μ = -leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma leviCivita4_pairSwap (μ ν ρ σ : Fin 4) :
    leviCivita4 ρ σ μ ν = leviCivita4 μ ν ρ σ := by revert μ ν ρ σ; decide

lemma sum3_relabel {E : Type*} [AddCommMonoid E]
    (e : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4))
    (f : Fin 4 → Fin 4 → Fin 4 → E) :
    (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, f μ ρ σ) =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        let p := e (μ, ρ, σ); f p.1 p.2.1 p.2.2 := by
  have h1 : (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, f μ ρ σ) =
      ∑ p : Fin 4 × Fin 4 × Fin 4, f p.1 p.2.1 p.2.2 := by
    simp [Fintype.sum_prod_type]
  have h2 : (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      let p := e (μ, ρ, σ); f p.1 p.2.1 p.2.2) =
      ∑ p : Fin 4 × Fin 4 × Fin 4, f (e p).1 (e p).2.1 (e p).2.2 := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2]
  exact (Fintype.sum_equiv e (fun p => f (e p).1 (e p).2.1 (e p).2.2)
    (fun p => f p.1 p.2.1 p.2.2) fun _ => rfl).symm

lemma sum4_relabel {E : Type*} [AddCommMonoid E]
    (e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, f μ ν ρ σ) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        let p := e (μ, ν, ρ, σ); f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, f μ ν ρ σ) =
      ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp [Fintype.sum_prod_type]
  have h2 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      let p := e (μ, ν, ρ, σ); f p.1 p.2.1 p.2.2.1 p.2.2.2) =
      ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4, f (e p).1 (e p).2.1 (e p).2.2.1 (e p).2.2.2 := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2]
  exact (Fintype.sum_equiv e (fun p => f (e p).1 (e p).2.1 (e p).2.2.1 (e p).2.2.2)
    (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2) fun _ => rfl).symm

private lemma sum_eq_zero_of_eq_neg {E : Type*} [AddCommGroup E] [Module ℚ E] {x : E}
    (h : x = -x) : x = 0 := by
  have h2 : (2 : ℚ) • x = 0 := by
    rw [two_smul]; conv_rhs => rw [← add_neg_cancel x]
    rw [← h]
  have := congrArg ((2 : ℚ)⁻¹ • ·) h2
  simpa [smul_smul] using this

private lemma sum_eps4_symm13_vec {E : Type*} [AddCommGroup E] [Module ℚ E]
    {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E]
    {F : Fin 4 → Fin 4 → Fin 4 → E} (ν : Fin 4) (hF : ∀ μ ρ σ, F ρ μ σ = F μ ρ σ) :
    ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, (leviCivita4 μ ν ρ σ : 𝕜) • F μ ρ σ = 0 := by
  let e : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.2.1, p.1, p.2.2)
      invFun := fun p => (p.2.1, p.1, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply sum_eq_zero_of_eq_neg
  conv_lhs => rw [sum3_relabel e]
  simp only [e, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ => by rw [leviCivita4_swap13, Int.cast_neg, neg_smul, hF]

private lemma sum_eps4_symm14_vec {E : Type*} [AddCommGroup E] [Module ℚ E]
    {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E]
    {F : Fin 4 → Fin 4 → Fin 4 → E} (ν : Fin 4) (hF : ∀ μ ρ σ, F σ ρ μ = F μ ρ σ) :
    ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, (leviCivita4 μ ν ρ σ : 𝕜) • F μ ρ σ = 0 := by
  let e : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply sum_eq_zero_of_eq_neg
  conv_lhs => rw [sum3_relabel e]
  simp only [e, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ => by rw [leviCivita4_swap14, Int.cast_neg, neg_smul, hF]

private lemma sum_eps4_cycle134_sub_vec {E : Type*} [AddCommGroup E]
    {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E] (ν : Fin 4) (G : Fin 4 → Fin 4 → Fin 4 → E) :
    ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • (G μ ρ σ - G ρ σ μ) = 0 := by
  let e : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr ?_
  rw [sum3_relabel e]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ => by simp only [e, Equiv.coe_fn_mk]; rw [leviCivita4_cycle134]

lemma sum_eps4_flip12 {𝕜 : Type*} [RCLike 𝕜] (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → 𝕜) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * F ν μ ρ σ) =
    -(∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * F μ ν ρ σ) := by
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.2.1, p.1, p.2.2.1, p.2.2.2)
      invFun := fun p => (p.2.1, p.1, p.2.2.1, p.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum4_relabel e]
  simp only [e, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
      rw [leviCivita4_swap12, Int.cast_neg, neg_mul]

lemma sum_eps4_flip34 {𝕜 : Type*} [RCLike 𝕜] (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → 𝕜) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * F μ ν σ ρ) =
    -(∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * F μ ν ρ σ) := by
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1)
      invFun := fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum4_relabel e]
  simp only [e, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
      rw [leviCivita4_swap34, Int.cast_neg, neg_mul]

lemma sum_eps4_flip13 {𝕜 : Type*} [RCLike 𝕜] (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → 𝕜) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * F ρ ν μ σ) =
    -(∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * F μ ν ρ σ) := by
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.2.2.1, p.2.1, p.1, p.2.2.2)
      invFun := fun p => (p.2.2.1, p.2.1, p.1, p.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum4_relabel e]
  simp only [e, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
      rw [leviCivita4_swap13, Int.cast_neg, neg_mul]

lemma sum_eps4_pair_symm {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X Y : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) 𝕜) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * (X μ ν * Y ρ σ).trace) =
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * (Y μ ν * X ρ σ).trace := by
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum4_relabel e]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
      simp only [e, Equiv.coe_fn_mk]; rw [leviCivita4_pairSwap, Matrix.trace_mul_comm]

/-- Quartic antisymmetrized trace vanishes identically because a 4-cycle is an odd permutation:
`∑_{μνρσ} ε_{μνρσ} Tr(a_μ a_ν a_ρ a_σ) = 0`. -/
theorem sum_eps4_trace_quartic {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin 4 → Matrix (Fin N) (Fin N) 𝕜) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) * (a μ * a ν * a ρ * a σ).trace = 0 := by
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      invFun := fun p => (p.2.2.2, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply sum_eq_zero_of_eq_neg
  conv_lhs => rw [sum4_relabel e]
  simp only [e, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [leviCivita4_cycle4, Int.cast_neg, neg_mul]
  congr 2
  rw [Matrix.trace_mul_comm (a ν * a ρ * a σ) (a μ)]
  simp only [Matrix.mul_assoc]

/-! ### 2. Covariant Derivative Identities, Ricci Commutator, and Non-Abelian Bianchi Identity -/

/-- `Tr(D_μ X) = ∂_μ Tr(X)` because `Tr([A_μ, X]) = 0`. -/
lemma trace_covDeriv {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {X : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hX : DifferentiableAt ℝ X x) (μ : Fin 4) :
    (covDeriv A X μ x).trace = partialDeriv4 (fun y => (X y).trace) μ x := by
  unfold covDeriv
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm (A μ x) (X x), sub_self, add_zero,
    partialDeriv4_mat_trace hX μ]

/-- Leibniz rule for the adjoint covariant derivative: `D_μ(X Y) = (D_μ X) Y + X (D_μ Y)`. -/
lemma covDeriv_mul {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {X Y : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (μ : Fin 4) :
    covDeriv A (fun y => X y * Y y) μ x = covDeriv A X μ x * Y x + X x * covDeriv A Y μ x := by
  unfold covDeriv
  rw [partialDeriv4_mat_mul hX hY μ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **Ricci Commutator Identity:** `[D_μ, D_ρ] X = [F_{μρ}, X]` for `C²` fields `A, X`. -/
theorem covDeriv_comm {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {X : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hA : ∀ α, DifferentiableAt ℝ (A α) x) (hX : ContDiffAt ℝ 2 X x) (μ ρ : Fin 4) :
    covDeriv A (covDeriv A X ρ) μ x - covDeriv A (covDeriv A X μ) ρ x =
      ymCurvature A μ ρ x * X x - X x * ymCurvature A μ ρ x := by
  have hXd : DifferentiableAt ℝ X x := hX.differentiableAt (by norm_num)
  have hXd2 : ∀ α, DifferentiableAt ℝ (partialDeriv4 X α) x :=
    differentiableAt_partialDeriv4_of_contDiffAt hX
  have hexp : ∀ α β,
      covDeriv A (covDeriv A X β) α x =
        partialDeriv4 (partialDeriv4 X β) α x +
        partialDeriv4 (A β) α x * X x + A β x * partialDeriv4 X α x -
        partialDeriv4 X α x * A β x - X x * partialDeriv4 (A β) α x +
        A α x * partialDeriv4 X β x + A α x * A β x * X x - A α x * X x * A β x -
        partialDeriv4 X β x * A α x - A β x * X x * A α x + X x * A β x * A α x := by
    intro α β
    unfold covDeriv
    have hcomm_d : DifferentiableAt ℝ (fun y => A β y * X y - X y * A β y) x :=
      (differentiableAt_mat_mul4 (hA β) hXd).fun_sub (differentiableAt_mat_mul4 hXd (hA β))
    rw [partialDeriv4_add (hXd2 β) hcomm_d α,
      partialDeriv4_sub (differentiableAt_mat_mul4 (hA β) hXd)
        (differentiableAt_mat_mul4 hXd (hA β)) α,
      partialDeriv4_mat_mul (hA β) hXd α, partialDeriv4_mat_mul hXd (hA β) α]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hexp μ ρ, hexp ρ μ, partialDeriv4_comm_of_contDiffAt hX μ ρ]
  unfold ymCurvature
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **Exact Non-Abelian 4D Bianchi Identity:**
For every `C²` connection `A` and every fixed index `ν : Fin 4`,
`∑_{μ,ρ,σ} ε_{μνρσ} D_μ F_{ρσ}(x) = 0`. -/
theorem bianchi_sum_eps4 {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hA : ∀ α, ContDiffAt ℝ 2 (A α) x) (ν : Fin 4) :
    ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • covDeriv A (ymCurvature A ρ σ) μ x = 0 := by
  have hAd : ∀ α, DifferentiableAt ℝ (A α) x := fun α => (hA α).differentiableAt (by norm_num)
  have hAd2 : ∀ α β, DifferentiableAt ℝ (partialDeriv4 (A α) β) x := fun α =>
    differentiableAt_partialDeriv4_of_contDiffAt (hA α)
  have hterm : ∀ μ ρ σ,
      covDeriv A (ymCurvature A ρ σ) μ x =
        partialDeriv4 (partialDeriv4 (A σ) ρ) μ x -
        partialDeriv4 (partialDeriv4 (A ρ) σ) μ x +
        (partialDeriv4 (A ρ) μ x * A σ x + partialDeriv4 (A ρ) σ x * A μ x) +
        (A ρ x * partialDeriv4 (A σ) μ x + A μ x * partialDeriv4 (A σ) ρ x) -
        (partialDeriv4 (A σ) μ x * A ρ x + partialDeriv4 (A σ) ρ x * A μ x) -
        (A σ x * partialDeriv4 (A ρ) μ x + A μ x * partialDeriv4 (A ρ) σ x) +
        (A μ x * A ρ x * A σ x - A ρ x * A σ x * A μ x) -
        (A μ x * A σ x * A ρ x - A σ x * A ρ x * A μ x) := by
    intro μ ρ σ
    unfold covDeriv ymCurvature
    have h1 : DifferentiableAt ℝ (fun y => partialDeriv4 (A σ) ρ y - partialDeriv4 (A ρ) σ y) x :=
      (hAd2 σ ρ).fun_sub (hAd2 ρ σ)
    have h2 : DifferentiableAt ℝ (fun y => A ρ y * A σ y - A σ y * A ρ y) x :=
      (differentiableAt_mat_mul4 (hAd ρ) (hAd σ)).fun_sub
        (differentiableAt_mat_mul4 (hAd σ) (hAd ρ))
    rw [partialDeriv4_add h1 h2 μ, partialDeriv4_sub (hAd2 σ ρ) (hAd2 ρ σ) μ,
      partialDeriv4_sub (differentiableAt_mat_mul4 (hAd ρ) (hAd σ))
        (differentiableAt_mat_mul4 (hAd σ) (hAd ρ)) μ,
      partialDeriv4_mat_mul (hAd ρ) (hAd σ) μ, partialDeriv4_mat_mul (hAd σ) (hAd ρ) μ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  simp only [hterm, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h01 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • partialDeriv4 (partialDeriv4 (A σ) ρ) μ x = 0 :=
    sum_eps4_symm13_vec ν (fun μ ρ σ => partialDeriv4_comm_of_contDiffAt (hA σ) ρ μ)
  have h02 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • partialDeriv4 (partialDeriv4 (A ρ) σ) μ x = 0 :=
    sum_eps4_symm14_vec ν (fun μ ρ σ => partialDeriv4_comm_of_contDiffAt (hA ρ) σ μ)
  have h1 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • (partialDeriv4 (A ρ) μ x * A σ x +
        partialDeriv4 (A ρ) σ x * A μ x) = 0 :=
    sum_eps4_symm14_vec ν (fun μ ρ σ => add_comm _ _)
  have h2 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • (A ρ x * partialDeriv4 (A σ) μ x +
        A μ x * partialDeriv4 (A σ) ρ x) = 0 :=
    sum_eps4_symm13_vec ν (fun μ ρ σ => add_comm _ _)
  have h3 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • (partialDeriv4 (A σ) μ x * A ρ x +
        partialDeriv4 (A σ) ρ x * A μ x) = 0 :=
    sum_eps4_symm13_vec ν (fun μ ρ σ => add_comm _ _)
  have h4 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • (A σ x * partialDeriv4 (A ρ) μ x +
        A μ x * partialDeriv4 (A ρ) σ x) = 0 :=
    sum_eps4_symm14_vec ν (fun μ ρ σ => add_comm _ _)
  have h5 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • (A μ x * A ρ x * A σ x - A ρ x * A σ x * A μ x) = 0 :=
    sum_eps4_cycle134_sub_vec ν (fun μ ρ σ => A μ x * A ρ x * A σ x)
  have h6 : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      (leviCivita4 μ ν ρ σ : 𝕜) • (A μ x * A σ x * A ρ x - A σ x * A ρ x * A μ x) = 0 := by
    have hc := sum_eps4_cycle134_sub_vec (𝕜 := 𝕜) ν (fun μ ρ σ => A σ x * A ρ x * A μ x)
    have hneg : ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) • (A μ x * A σ x * A ρ x - A σ x * A ρ x * A μ x) =
      -(∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) • (A σ x * A ρ x * A μ x - A μ x * A σ x * A ρ x)) := by
      simp only [← Finset.sum_neg_distrib, ← smul_neg, neg_sub]
    rw [hneg, hc, neg_zero]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 h3 h4 h5 h6
  rw [h01, h02, h1, h2, h3, h4, h5, h6]
  simp

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
