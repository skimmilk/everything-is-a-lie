/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.MatrixDeriv4D

/-!
# Smooth (`C²`) Twisted Connections on `T⁴` for `PSU(N)` and `SO(N)` / `PSO(N)`

This module defines smooth (`C²`) connections on twisted `'t Hooft` `PSU(N)` and `SO(N)` / `PSO(N)`
bundles over `T⁴ = ℝ⁴ / ℤ⁴` and proves exact non-abelian gauge covariance:

1. **Non-Abelian Curvature & Covariant Derivative:** Defines
   `ymCurvature A μ ν x = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]` and
   `covDeriv A X μ x = ∂_μ X + [A_μ, X]` uniformly over `[RCLike 𝕜]` (`ℂ` and `ℝ`).
2. **Exact Non-Abelian Gauge Covariance:** Under any smooth (`C²`) invertible gauge transformation
   `A'_ν = g A_ν g⁻¹ - (∂_ν g) g⁻¹`, proves `ymCurvature A' μ ν = g (ymCurvature A μ ν) g⁻¹`
   and `covDeriv A' (g X g⁻¹) μ = g (covDeriv A X μ) g⁻¹`.
3. **Smooth Twisted Connection Structures:** Defines `SmoothTwistedSUNConnection N n` (skew-Hermitian,
   traceless `𝔰𝔲(N)` 1-forms satisfying the exact `thooftTransition N n` twisted boundary condition)
   and `SmoothTwistedSOConnection hM Φ` (skew-symmetric `𝔰𝔬(M)` 1-forms satisfying the exact
   `soCartanTransition hM Φ` boundary condition, instantiating `SO(3)`, `SO(2k + 1)`, `PSO(4k + 2)`,
   and `PSO(4k)`).
4. **Constant-Curvature Witnesses:** Verifies that `constTHooftConnection` (`I • thooftPotential`)
   and `constSOCartanConnection` (`soCartanPotential`) satisfy these structures and recover
   `I • thooftCurvature` and `soCartanCurvature`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. Non-Abelian Yang–Mills Curvature, Covariant Derivative, and Gauge Covariance -/

/-- Full non-abelian Yang–Mills curvature `F_{μν}(x) = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`. -/
def ymCurvature {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  partialDeriv4 (A ν) μ x - partialDeriv4 (A μ) ν x + (A μ x * A ν x - A ν x * A μ x)

/-- Adjoint covariant derivative `(D_μ X)(x) = ∂_μ X(x) + [A_μ(x), X(x)]`. -/
def covDeriv {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜)
    (X : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  partialDeriv4 X μ x + (A μ x * X x - X x * A μ x)

lemma ymCurvature_skew {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurvature A ν μ x = -ymCurvature A μ ν x := by
  unfold ymCurvature; abel

lemma contDiff_one_ymCurvature {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) (μ ν : Fin 4) :
    ContDiff ℝ 1 (ymCurvature A μ ν) := by
  unfold ymCurvature
  have h1 : ContDiff ℝ 1 (A μ) := (hA μ).of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (A ν) := (hA ν).of_le (by norm_num)
  exact ((contDiff_one_partialDeriv4 (hA ν) μ).sub (contDiff_one_partialDeriv4 (hA μ) ν)).add
    ((contDiff_mat_mul4 h1 h2).sub (contDiff_mat_mul4 h2 h1))

/-- General smooth gauge transformation `A^g_ν(x) = g(x) A_ν(x) g(x)⁻¹ - (∂_ν g(x)) g(x)⁻¹`. -/
def gaugeTransform4D {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (g gInv : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜)
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  g x * A ν x * gInv x - partialDeriv4 g ν x * gInv x

/-- **Exact Non-Abelian Gauge Covariance of Yang–Mills Curvature:**
If `A'_ν = g A_ν g⁻¹ - (∂_ν g) g⁻¹` for a `C²` invertible matrix field `g`, then
`F'_{μν}(x) = g(x) F_{μν}(x) g(x)⁻¹`. -/
theorem ymCurvature_gaugeTransform {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {g gInv : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hg_inv : ∀ y, g y * gInv y = 1)
    (hg_c2 : ContDiffAt ℝ 2 g x) (hgInv_d : DifferentiableAt ℝ gInv x)
    (hA_d : ∀ ν, DifferentiableAt ℝ (A ν) x) (μ ν : Fin 4) :
    ymCurvature (gaugeTransform4D g gInv A) μ ν x =
      g x * ymCurvature A μ ν x * gInv x := by
  have hg_d : DifferentiableAt ℝ g x := hg_c2.differentiableAt (by norm_num)
  have hg_d2 : ∀ ρ, DifferentiableAt ℝ (partialDeriv4 g ρ) x :=
    differentiableAt_partialDeriv4_of_contDiffAt hg_c2
  have hRL : gInv x * g x = 1 := mul_eq_one_comm.mp (hg_inv x)
  let B : Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun ρ => g x * A ρ x * gInv x
  let R : Fin 4 → Matrix (Fin N) (Fin N) 𝕜 := fun ρ => partialDeriv4 g ρ x * gInv x
  have hdInv : ∀ ρ, partialDeriv4 gInv ρ x = -gInv x * R ρ := fun ρ => by
    rw [partialDeriv4_inv_right hg_inv hg_d hgInv_d ρ]
    simp only [R, Matrix.mul_assoc, Matrix.neg_mul]
  have hdA' : ∀ α β,
      partialDeriv4 (gaugeTransform4D g gInv A β) α x =
        R α * B β + g x * partialDeriv4 (A β) α x * gInv x - B β * R α -
          partialDeriv4 (partialDeriv4 g β) α x * gInv x + R β * R α := by
    intro α β
    unfold gaugeTransform4D
    have h1 := differentiableAt_mat_mul4 (differentiableAt_mat_mul4 hg_d (hA_d β)) hgInv_d
    have h2 := differentiableAt_mat_mul4 (hg_d2 β) hgInv_d
    rw [partialDeriv4_sub h1 h2 α,
      partialDeriv4_mat_mul (differentiableAt_mat_mul4 hg_d (hA_d β)) hgInv_d α,
      partialDeriv4_mat_mul hg_d (hA_d β) α,
      partialDeriv4_mat_mul (hg_d2 β) hgInv_d α, hdInv α]
    have ht1 : partialDeriv4 g α x * A β x * gInv x = R α * B β := by
      simp only [R, B, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gInv x) (g x), hRL, Matrix.one_mul]
    have ht2 : g x * A β x * (-gInv x * R α) = -(B β * R α) := by
      simp only [B, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have ht3 : partialDeriv4 g β x * (-gInv x * R α) = -(R β * R α) := by
      simp only [R, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [Matrix.add_mul, ht1, ht2, ht3]
    abel
  unfold ymCurvature
  rw [hdA' μ ν, hdA' ν μ, partialDeriv4_comm_of_contDiffAt hg_c2 ν μ]
  change (R μ * B ν + g x * partialDeriv4 (A ν) μ x * gInv x - B ν * R μ -
      partialDeriv4 (partialDeriv4 g ν) μ x * gInv x + R ν * R μ) -
    (R ν * B μ + g x * partialDeriv4 (A μ) ν x * gInv x - B μ * R ν -
      partialDeriv4 (partialDeriv4 g ν) μ x * gInv x + R μ * R ν) +
    ((B μ - R μ) * (B ν - R ν) - (B ν - R ν) * (B μ - R μ)) =
    g x * (partialDeriv4 (A ν) μ x - partialDeriv4 (A μ) ν x +
      (A μ x * A ν x - A ν x * A μ x)) * gInv x
  have hBB : ∀ α β, B α * B β = g x * (A α x * A β x) * gInv x := fun α β => by
    simp only [B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gInv x) (g x), hRL, Matrix.one_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, hBB]
  abel

/-- **Exact Non-Abelian Gauge Covariance of Adjoint Covariant Derivative:**
If `A'_μ = g A_μ g⁻¹ - (∂_μ g) g⁻¹` and `X' = g X g⁻¹`, then
`D'_{A', μ} X' = g (D_{A, μ} X) g⁻¹`. -/
theorem covDeriv_gaugeTransform {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {g gInv : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {X : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hg_inv : ∀ y, g y * gInv y = 1)
    (hg_d : DifferentiableAt ℝ g x) (hgInv_d : DifferentiableAt ℝ gInv x)
    (hX_d : DifferentiableAt ℝ X x) (μ : Fin 4) :
    covDeriv (gaugeTransform4D g gInv A) (fun y => g y * X y * gInv y) μ x =
      g x * covDeriv A X μ x * gInv x := by
  have hRL : gInv x * g x = 1 := mul_eq_one_comm.mp (hg_inv x)
  let R : Matrix (Fin N) (Fin N) 𝕜 := partialDeriv4 g μ x * gInv x
  let B : Matrix (Fin N) (Fin N) 𝕜 := g x * A μ x * gInv x
  let Y : Matrix (Fin N) (Fin N) 𝕜 := g x * X x * gInv x
  have hdInv : partialDeriv4 gInv μ x = -gInv x * R := by
    rw [partialDeriv4_inv_right hg_inv hg_d hgInv_d μ]
    simp only [R, Matrix.mul_assoc, Matrix.neg_mul]
  unfold covDeriv gaugeTransform4D
  rw [partialDeriv4_mat_mul (differentiableAt_mat_mul4 hg_d hX_d) hgInv_d μ,
    partialDeriv4_mat_mul hg_d hX_d μ, hdInv]
  have ht1 : partialDeriv4 g μ x * X x * gInv x = R * Y := by
    simp only [R, Y, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gInv x) (g x), hRL, Matrix.one_mul]
  have ht2 : g x * X x * (-gInv x * R) = -(Y * R) := by
    simp only [Y, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hBY : B * Y = g x * (A μ x * X x) * gInv x := by
    simp only [B, Y, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gInv x) (g x), hRL, Matrix.one_mul]
  have hYB : Y * B = g x * (X x * A μ x) * gInv x := by
    simp only [B, Y, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gInv x) (g x), hRL, Matrix.one_mul]
  rw [Matrix.add_mul, ht1, ht2]
  change R * Y + g x * partialDeriv4 X μ x * gInv x + -(Y * R) +
    ((B - R) * Y - Y * (B - R)) =
    g x * (partialDeriv4 X μ x + (A μ x * X x - X x * A μ x)) * gInv x
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, hBY, hYB]
  abel

/-! ### 2. Smoothness of Transition Functions and Smooth Twisted Connection Structures -/

/-- Entrywise characterization of `ContDiff` for matrix-valued functions on `ℝ⁴`. -/
lemma contDiff_matrix {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] {n : WithTop ℕ∞}
    {f : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    (hf : ∀ i j : Fin N, ContDiff ℝ n (fun x => f x i j)) :
    ContDiff ℝ n f := by
  have heq : f = fun x => ∑ i : Fin N, ∑ j : Fin N,
      (f x i j) • Matrix.single i j (1 : 𝕜) := by
    funext x; ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hf i j).smul contDiff_const

lemma contDiff_thooftTransition (N : ℕ) (n : THooftFluxTensor) (μ : Fin 4) :
    ContDiff ℝ 2 (thooftTransition N n μ) := by
  apply contDiff_matrix; intro i j
  have hfn : (fun x : Fin 4 → ℝ => thooftTransition N n μ x i j) =
      fun x => if i = j then
        Complex.exp (((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) *
          (fundCocharacterDiag N i : ℂ))
      else 0 := by
    funext x; rw [thooftTransition_eq_diagonal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hfn]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    have hsum : ContDiff ℝ 2 (fun x : Fin 4 → ℝ =>
        ∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)) :=
      ContDiff.sum fun ρ _ =>
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ρ))
    exact Complex.contDiff_exp.comp ((contDiff_const.mul hsum).mul contDiff_const)
  · simp only [hij, ↓reduceIte]; exact contDiff_const

lemma contDiff_thooftTransitionInv (N : ℕ) (n : THooftFluxTensor) (μ : Fin 4) :
    ContDiff ℝ 2 (thooftTransitionInv N n μ) := by
  apply contDiff_matrix; intro i j
  have hfn : (fun x : Fin 4 → ℝ => thooftTransitionInv N n μ x i j) =
      fun x => if i = j then
        Complex.exp (-(((π * I / (N : ℂ)) * (∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ))) *
          (fundCocharacterDiag N i : ℂ)))
      else 0 := by
    funext x; rw [thooftTransitionInv_eq_diagonal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hfn]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    have hsum : ContDiff ℝ 2 (fun x : Fin 4 → ℝ =>
        ∑ ρ : Fin 4, (n.val μ ρ : ℂ) * (x ρ : ℂ)) :=
      ContDiff.sum fun ρ _ =>
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ρ))
    exact Complex.contDiff_exp.comp (((contDiff_const.mul hsum).mul contDiff_const).neg)
  · simp only [hij, ↓reduceIte]; exact contDiff_const

private lemma contDiff_so2Rot_entry {θ : (Fin 4 → ℝ) → ℝ} (hθ : ContDiff ℝ 2 θ) (p q : Fin 2) :
    ContDiff ℝ 2 (fun x => so2Rot (θ x) p q) := by
  fin_cases p <;> fin_cases q <;>
    simp only [so2Rot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact Real.contDiff_cos.comp hθ
  · exact (Real.contDiff_sin.comp hθ).neg
  · exact Real.contDiff_sin.comp hθ
  · exact Real.contDiff_cos.comp hθ

lemma contDiff_soCartanTransition {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (μ : Fin 4) :
    ContDiff ℝ 2 (soCartanTransition hM Φ μ) := by
  apply contDiff_matrix; intro i j
  have hfn : (fun x : Fin 4 → ℝ => soCartanTransition hM Φ μ x i j) =
      fun x => soBlockRot hM (fun a => (1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ a μ ρ * x ρ) i j := by
    funext x; rw [soCartanTransition_eq_rot]
  rw [hfn]
  unfold soBlockRot mkBlockDiag
  by_cases hi : i.1 / 2 < m
  · simp only [dif_pos hi]
    by_cases hdiv : j.1 / 2 = i.1 / 2
    · simp only [if_pos hdiv]
      have hθ : ContDiff ℝ 2 (fun x : Fin 4 → ℝ =>
          (1 / 2 : ℝ) * ∑ ρ : Fin 4, Φ ⟨i.1 / 2, hi⟩ μ ρ * x ρ) :=
        contDiff_const.mul (ContDiff.sum fun ρ _ => contDiff_const.mul (contDiff_apply ℝ ℝ ρ))
      exact contDiff_so2Rot_entry hθ _ _
    · simp only [if_neg hdiv]; exact contDiff_const
  · simp only [dif_neg hi]; exact contDiff_const

lemma contDiff_soCartanTransitionInv {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (μ : Fin 4) :
    ContDiff ℝ 2 (soCartanTransitionInv hM Φ μ) := by
  have heq : soCartanTransitionInv hM Φ μ =
      soCartanTransition hM (fun a α β => -Φ a α β) μ := by
    funext x; unfold soCartanTransitionInv soCartanTransition
    congr 1; ext i j
    simp [soCartanElem_eq_mkBlockDiag, mkBlockDiag, Finset.sum_neg_distrib]
  rw [heq]; exact contDiff_soCartanTransition hM _ μ

/-- A smooth (`C²`) skew-Hermitian, traceless `𝔰𝔲(N)` connection on the `'t Hooft` twisted
`PSU(N)` bundle `(N, n)` over `T⁴ = ℝ⁴ / ℤ⁴`, obeying the exact non-abelian gauge boundary
condition `A_ν(x + e_μ) = Ω_μ(x) A_ν(x) Ω_μ(x)⁻¹ - (∂_ν Ω_μ(x)) Ω_μ(x)⁻¹`. -/
structure SmoothTwistedSUNConnection (N : ℕ) (n : THooftFluxTensor) where
  A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ
  smooth : ∀ ν : Fin 4, ContDiff ℝ 2 (A ν)
  skewHerm : ∀ ν : Fin 4, ∀ x : Fin 4 → ℝ, (A ν x)ᴴ = -A ν x
  traceless : ∀ ν : Fin 4, ∀ x : Fin 4 → ℝ, Matrix.trace (A ν x) = 0
  twisted_bc : ∀ μ ν : Fin 4, ∀ x : Fin 4 → ℝ,
    A ν (shiftCoord x μ) =
      thooftTransition N n μ x * A ν x * thooftTransitionInv N n μ x -
        partialDeriv4 (thooftTransition N n μ) ν x * thooftTransitionInv N n μ x

/-- A smooth (`C²`) skew-symmetric `𝔰𝔬(M)` connection on the Cartan-twisted orthogonal bundle
`(hM, Φ)` over `T⁴ = ℝ⁴ / ℤ⁴`, obeying the exact non-abelian gauge boundary condition
`A_ν(x + e_μ) = Ω_μ(x) A_ν(x) Ω_μ(x)⁻¹ - (∂_ν Ω_μ(x)) Ω_μ(x)⁻¹`. -/
structure SmoothTwistedSOConnection {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) where
  A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin M) (Fin M) ℝ
  smooth : ∀ ν : Fin 4, ContDiff ℝ 2 (A ν)
  skewSymm : ∀ ν : Fin 4, ∀ x : Fin 4 → ℝ, (A ν x)ᵀ = -A ν x
  twisted_bc : ∀ μ ν : Fin 4, ∀ x : Fin 4 → ℝ,
    A ν (shiftCoord x μ) =
      soCartanTransition hM Φ μ x * A ν x * soCartanTransitionInv hM Φ μ x -
        partialDeriv4 (soCartanTransition hM Φ μ) ν x * soCartanTransitionInv hM Φ μ x

abbrev SmoothTwistedSO3Connection (n : THooftFluxTensor) :=
  SmoothTwistedSOConnection (by omega : 2 * 1 ≤ 3) (so3FluxPhi n)

abbrev SmoothTwistedSOOddConnection (k : ℕ) (n : THooftFluxTensor) :=
  SmoothTwistedSOConnection (by omega : 2 * k ≤ 2 * k + 1) (soOddFluxPhi k n)

abbrev SmoothTwistedPSO4kPlus2Connection (k : ℕ) (n : THooftFluxTensor) :=
  SmoothTwistedSOConnection (le_refl (2 * (2 * k + 1))) (pso4kPlus2FluxPhi k n)

abbrev SmoothTwistedPSO4kConnection (k : ℕ) (n_s n_c : THooftFluxTensor) :=
  SmoothTwistedSOConnection (le_refl (2 * (2 * k))) (pso4kFluxPhi k n_s n_c)

/-! ### 3. Constant-Curvature Connection Witnesses -/

/-- The skew-Hermitian constant-curvature `'t Hooft` `PSU(N)` connection `A_ν = i · A_ν^{THooft}`. -/
def constTHooftConnection {N : ℕ} (hN : 1 ≤ N) (n : THooftFluxTensor) :
    SmoothTwistedSUNConnection N n where
  A ν x := I • thooftPotential N n ν x
  smooth ν := by
    apply contDiff_matrix; intro i j
    have hfn : (fun x : Fin 4 → ℝ => (I • thooftPotential N n ν x) i j) =
        fun x => I * (-(Complex.ofRealCLM ((π / (N : ℝ)) *
          (∑ ρ : Fin 4, (n.val ρ ν : ℝ) * x ρ))) * fundCocharacter N i j) := by
      funext x; simp [thooftPotential, smul_eq_mul]
    rw [hfn]
    have hsum : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => ∑ ρ : Fin 4, (n.val ρ ν : ℝ) * x ρ) :=
      ContDiff.sum fun ρ _ => contDiff_const.mul (contDiff_apply ℝ ℝ ρ)
    exact contDiff_const.mul
      (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hsum)).neg).mul contDiff_const)
  skewHerm ν x := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      thooftPotential, fundCocharacter]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, star_mul', star_neg, Complex.star_def, Complex.conj_I,
        map_div₀, Complex.conj_ofReal, map_intCast]
      ring
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  traceless ν x := by
    rw [Matrix.trace_smul, thooftPotential, Matrix.trace_smul, fundCocharacter_trace hN,
      smul_zero, smul_zero]
  twisted_bc μ ν x := by
    have hgt := thooftPotential_gauge_transform N n μ ν x
    have hpd : partialDeriv4 (thooftTransition N n μ) ν x =
        coordDeriv (thooftTransition N n μ) ν x :=
      partialDeriv4_eq_coordDeriv ((contDiff_thooftTransition N n μ).differentiable (by norm_num) x) ν
    rw [hgt, hpd, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_eq_add_neg]

lemma ymCurvature_constTHooftConnection {N : ℕ} (hN : 1 ≤ N) (n : THooftFluxTensor)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurvature (constTHooftConnection hN n).A μ ν x = I • thooftCurvature N n μ ν x := by
  have hd : ∀ α, DifferentiableAt ℝ (thooftPotential N n α) x := fun α => by
    have hsm := (constTHooftConnection hN n).smooth α
    have heq : thooftPotential N n α = fun y => (-I) • (constTHooftConnection hN n).A α y := by
      funext y; simp [constTHooftConnection, smul_smul]
    rw [heq]
    exact (hsm.differentiable (by norm_num) x).const_smul (-I)
  unfold ymCurvature thooftCurvature
  change partialDeriv4 (fun y => I • thooftPotential N n ν y) μ x -
      partialDeriv4 (fun y => I • thooftPotential N n μ y) ν x +
      ((I • thooftPotential N n μ x) * (I • thooftPotential N n ν x) -
       (I • thooftPotential N n ν x) * (I • thooftPotential N n μ x)) = _
  rw [partialDeriv4_const_smul I (hd ν) μ, partialDeriv4_const_smul I (hd μ) ν,
    partialDeriv4_eq_coordDeriv (hd ν) μ, partialDeriv4_eq_coordDeriv (hd μ) ν,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    ← smul_sub, ← smul_sub, ← smul_smul, ← smul_add]

/-- The constant-curvature Cartan `𝔰𝔬(M)` connection `soCartanPotential hM Φ`. -/
def constSOCartanConnection {m M : ℕ} (hM : 2 * m ≤ M) (Φ : Fin m → Fin 4 → Fin 4 → ℝ) :
    SmoothTwistedSOConnection hM Φ where
  A := soCartanPotential hM Φ
  smooth ν := by
    apply contDiff_matrix; intro i j
    have hfn : (fun x : Fin 4 → ℝ => soCartanPotential hM Φ ν x i j) =
        fun x => -(1 / 2 : ℝ) *
          (mkBlockDiag hM 0 (fun a => (∑ ρ : Fin 4, Φ a ρ ν * x ρ) • so2Gen) i j) := by
      funext x; simp [soCartanPotential, soCartanElem_eq_mkBlockDiag]
    rw [hfn]
    unfold mkBlockDiag
    by_cases hi : i.1 / 2 < m
    · simp only [dif_pos hi]
      by_cases hdiv : j.1 / 2 = i.1 / 2
      · simp only [if_pos hdiv, Matrix.smul_apply, smul_eq_mul]
        exact contDiff_const.mul
          ((ContDiff.sum fun ρ _ => contDiff_const.mul (contDiff_apply ℝ ℝ ρ)).mul contDiff_const)
      · simp only [if_neg hdiv]; exact contDiff_const
    · simp only [dif_neg hi]; exact contDiff_const
  skewSymm := soCartanPotential_skew hM Φ
  twisted_bc μ ν x := by
    rw [partialDeriv4_eq_coordDerivReal
      ((contDiff_soCartanTransition hM Φ μ).differentiable (by norm_num) x) ν]
    exact soCartanPotential_gauge_transform hM Φ μ ν x

lemma ymCurvature_constSOCartanConnection {m M : ℕ} (hM : 2 * m ≤ M)
    (Φ : Fin m → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ymCurvature (constSOCartanConnection hM Φ).A μ ν x = soCartanCurvature hM Φ μ ν x := by
  unfold ymCurvature soCartanCurvature
  rw [partialDeriv4_eq_coordDerivReal
      ((constSOCartanConnection hM Φ).smooth ν |>.differentiable (by norm_num) x) μ,
    partialDeriv4_eq_coordDerivReal
      ((constSOCartanConnection hM Φ).smooth μ |>.differentiable (by norm_num) x) ν]
  rfl

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
