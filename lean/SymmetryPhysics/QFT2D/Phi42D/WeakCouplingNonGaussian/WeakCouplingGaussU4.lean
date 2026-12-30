/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingSingleSquare

/-!
# Exact Gaussian Wick Identity and Cauchy–Schwarz Lower Bound for the `O(lam)` `u₄` Derivative

Proves the exact Gaussian Wick identities and single-square Cauchy–Schwarz lower bound for the
first-order (`O(lam)`) coefficient of the connected 4-point function `u₄`:

1. `gaussian_smearedField_fourth`: for every PSD covariance `C`, `E_C[Φ⁴] = 3 (E_C[Φ²])²`.
2. `gaussian_wick4_u4_cov`: for every site `x` and EVERY shift parameter `a : ℝ`,
   `Cov_C(Φ⁴, wickPoly 4 a (φ x)) - 6 E_C[Φ²] Cov_C(Φ², wickPoly 4 a (φ x)) = 24 (E_C[φ x * Φ])⁴`.
   In particular, the Half-Dirichlet Wick shift cancels identically!
3. `gaussian_sqActionHD_u4_cov_sum`: summing over all unit squares `Δ ∈ Λ₀`,
   `∑ Δ ∈ Λ₀, (Cov₀(Φ⁴, V_Δ) - 6 E₀[Φ²] Cov₀(Φ², V_Δ)) = 24 δ² ∑ x, (E₀[φ x * Φ])⁴`.
4. `gaussian_u4_deriv_lower_bound`: for any `f` supported on `{Δ₀}` with `|f x| ≤ Mf` (`0 < Mf`),
   `24 (E₀[Φ²])⁴ / Mf⁴ ≤ ∑ Δ ∈ Λ₀, (Cov₀(Φ⁴, V_Δ) - 6 E₀[Φ²] Cov₀(Φ², V_Δ))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Bivariate Gaussian Stein Recursion for `(φ x, smearedField f)` -/

private theorem coordDeriv_pow_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x j : ι) (n : ℕ) (φ : ι → ℝ) :
    coordDeriv j (fun ψ : ι → ℝ => (ψ x) ^ n) φ =
      (n : ℝ) * (φ x) ^ (n - 1) * (if x = j then 1 else 0) := by
  have hdiff : DifferentiableAt ℝ (fun ψ : ι → ℝ => ψ x) φ :=
    ((isSmoothPoly_eval x).contDiff 1).differentiable (by decide) φ
  have hhd : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * (φ x) ^ (n - 1)) (φ x) :=
    hasDerivAt_pow n (φ x)
  have hcomp := hhd.hasFDerivAt.comp φ hdiff.hasFDerivAt
  unfold coordDeriv
  change fderiv ℝ ((fun t : ℝ => t ^ n) ∘ (fun ψ : ι → ℝ => ψ x)) φ (Pi.single j 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hcd : fderiv ℝ (fun ψ : ι → ℝ => ψ x) φ (Pi.single j 1) = if x = j then 1 else 0 :=
    coordDeriv_eval j x φ
  rw [hcd]; ring

private theorem coordDeriv_pow_smearedField {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) (j : ↥(unionUnitSquares M Λ₀)) (n : ℕ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv j (fun ψ => (smearedField M Λ₀ f ψ) ^ n) φ =
      (n : ℝ) * (smearedField M Λ₀ f φ) ^ (n - 1) * (((M : ℝ)⁻¹) ^ 2 * f j) := by
  let Φ := smearedField M Λ₀ f
  have hΦ_diff : DifferentiableAt ℝ Φ φ :=
    ((isSmoothPoly_smearedField M Λ₀ f).contDiff 1).differentiable (by decide) φ
  have hhd : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * (Φ φ) ^ (n - 1)) (Φ φ) :=
    hasDerivAt_pow n (Φ φ)
  have hcomp := hhd.hasFDerivAt.comp φ hΦ_diff.hasFDerivAt
  unfold coordDeriv
  change fderiv ℝ ((fun t : ℝ => t ^ n) ∘ Φ) φ (Pi.single j 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have heval_diff : ∀ z : ↥(unionUnitSquares M Λ₀), DifferentiableAt ℝ (fun ψ : ↥(unionUnitSquares M Λ₀) → ℝ => ψ z) φ :=
    fun z => ((isSmoothPoly_eval z).contDiff 1).differentiable (by decide) φ
  have hcd : fderiv ℝ Φ φ (Pi.single j 1) = ((M : ℝ)⁻¹) ^ 2 * f j := by
    change coordDeriv j (smearedField M Λ₀ f) φ = _
    unfold smearedField
    have hd_sum : DifferentiableAt ℝ (fun ψ : ↥(unionUnitSquares M Λ₀) → ℝ => ∑ z, f z * ψ z) φ :=
      DifferentiableAt.fun_sum fun z _ => (heval_diff z).const_mul (f z)
    rw [coordDeriv_const_mul hd_sum,
      coordDeriv_finsetSum Finset.univ (fun z ψ => f z * ψ z) (fun z _ => (heval_diff z).const_mul (f z))]
    congr 1
    simp only [fun z => coordDeriv_const_mul (heval_diff z) (f z) j,
      coordDeriv_eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcd]; ring

private theorem coordDeriv_eval_pow_mul_smearedField_pow {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) (x j : ↥(unionUnitSquares M Λ₀)) (a b : ℕ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    coordDeriv j (fun ψ => (ψ x) ^ a * (smearedField M Λ₀ f ψ) ^ b) φ =
      (a : ℝ) * (if x = j then 1 else 0) * ((φ x) ^ (a - 1) * (smearedField M Λ₀ f φ) ^ b) +
      (b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * f j) * ((φ x) ^ a * (smearedField M Λ₀ f φ) ^ (b - 1)) := by
  have h1 : DifferentiableAt ℝ (fun ψ : ↥(unionUnitSquares M Λ₀) → ℝ => (ψ x) ^ a) φ :=
    (((isSmoothPoly_eval x).pow a).contDiff 1).differentiable (by decide) φ
  have h2 : DifferentiableAt ℝ (fun ψ => (smearedField M Λ₀ f ψ) ^ b) φ :=
    (((isSmoothPoly_smearedField M Λ₀ f).pow b).contDiff 1).differentiable (by decide) φ
  rw [coordDeriv_mul h1 h2 j, coordDeriv_pow_eval, coordDeriv_pow_smearedField]
  ring

private theorem gaussian_stein_X_step {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) (x : ↥(unionUnitSquares M Λ₀)) (a b : ℕ) :
    let μ := gaussianMeasureOfCov C hC
    let Φ := smearedField M Λ₀ f
    let c_x := ((M : ℝ)⁻¹) ^ 2 * ∑ j : ↥(unionUnitSquares M Λ₀), C x j * f j
    ∫ φ, (φ x) * ((φ x) ^ a * (Φ φ) ^ b) ∂μ =
      (a : ℝ) * C x x * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ +
      (b : ℝ) * c_x * ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ := by
  intro μ Φ c_x
  have hsp : IsSmoothPoly (fun φ => (φ x) ^ a * (Φ φ) ^ b) :=
    ((isSmoothPoly_eval x).pow a).mul ((isSmoothPoly_smearedField M Λ₀ f).pow b)
  rw [gaussianMeasureOfCov_stein_ibp C hC (hsp.contDiff 1) hsp.hasPolyBound (fun j => (hsp.deriv j).hasPolyBound) x]
  have hsp1 : IsSmoothPoly (fun φ => (φ x) ^ (a - 1) * (Φ φ) ^ b) :=
    ((isSmoothPoly_eval x).pow (a - 1)).mul ((isSmoothPoly_smearedField M Λ₀ f).pow b)
  have hsp2 : IsSmoothPoly (fun φ => (φ x) ^ a * (Φ φ) ^ (b - 1)) :=
    ((isSmoothPoly_eval x).pow a).mul ((isSmoothPoly_smearedField M Λ₀ f).pow (b - 1))
  have hint1 := HasPolyBound.integrable (hsp1.contDiff 0).continuous hsp1.hasPolyBound C hC
  have hint2 := HasPolyBound.integrable (hsp2.contDiff 0).continuous hsp2.hasPolyBound C hC
  have hterm : ∀ j, C x j * ∫ φ, coordDeriv j (fun ψ => (ψ x) ^ a * (Φ ψ) ^ b) φ ∂μ =
      (if x = j then (a : ℝ) * C x j * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ else 0) +
      (b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * (C x j * f j)) * ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ := fun j => by
    have hcd_eq : (fun φ => coordDeriv j (fun ψ => (ψ x) ^ a * (Φ ψ) ^ b) φ) =
        fun φ => (a : ℝ) * (if x = j then 1 else 0) * ((φ x) ^ (a - 1) * (Φ φ) ^ b) +
          (b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * f j) * ((φ x) ^ a * (Φ φ) ^ (b - 1)) :=
      funext fun φ => coordDeriv_eval_pow_mul_smearedField_pow f x j a b φ
    rw [hcd_eq, integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ x)]
  congr 1
  dsimp only [c_x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

private theorem gaussian_stein_Y_step {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) (x : ↥(unionUnitSquares M Λ₀)) (a b : ℕ) :
    let μ := gaussianMeasureOfCov C hC
    let Φ := smearedField M Λ₀ f
    let c_x := ((M : ℝ)⁻¹) ^ 2 * ∑ j : ↥(unionUnitSquares M Λ₀), C x j * f j
    let w := ((M : ℝ)⁻¹) ^ 4 * ∑ z : ↥(unionUnitSquares M Λ₀), ∑ j : ↥(unionUnitSquares M Λ₀), f z * C z j * f j
    ∫ φ, (Φ φ) * ((φ x) ^ a * (Φ φ) ^ b) ∂μ =
      (a : ℝ) * c_x * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ +
      (b : ℝ) * w * ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ := by
  intro μ Φ c_x w
  have hsym : ∀ z j, C z j = C j z := fun z j => by
    have hh := congrFun (congrFun hC.isHermitian z) j
    simpa [Matrix.conjTranspose_apply] using hh.symm
  have hsp : IsSmoothPoly (fun φ => (φ x) ^ a * (Φ φ) ^ b) :=
    ((isSmoothPoly_eval x).pow a).mul ((isSmoothPoly_smearedField M Λ₀ f).pow b)
  have hsp1 : IsSmoothPoly (fun φ => (φ x) ^ (a - 1) * (Φ φ) ^ b) :=
    ((isSmoothPoly_eval x).pow (a - 1)).mul ((isSmoothPoly_smearedField M Λ₀ f).pow b)
  have hsp2 : IsSmoothPoly (fun φ => (φ x) ^ a * (Φ φ) ^ (b - 1)) :=
    ((isSmoothPoly_eval x).pow a).mul ((isSmoothPoly_smearedField M Λ₀ f).pow (b - 1))
  have hint1 := HasPolyBound.integrable (hsp1.contDiff 0).continuous hsp1.hasPolyBound C hC
  have hint2 := HasPolyBound.integrable (hsp2.contDiff 0).continuous hsp2.hasPolyBound C hC
  have hexp : (fun φ => Φ φ * ((φ x) ^ a * (Φ φ) ^ b)) =
      fun φ => ((M : ℝ)⁻¹) ^ 2 * ∑ z, f z * (φ z * ((φ x) ^ a * (Φ φ) ^ b)) := funext fun φ => by
    dsimp only [Φ, smearedField]; rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun z _ =>
    HasPolyBound.integrable ((((isSmoothPoly_eval z).mul hsp).const_mul (f z)).contDiff 0).continuous
      (((isSmoothPoly_eval z).mul hsp).const_mul (f z)).hasPolyBound C hC]
  have hinner : ∀ z, ∫ φ, f z * (φ z * ((φ x) ^ a * (Φ φ) ^ b)) ∂μ =
      f z * ((a : ℝ) * C z x * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ +
        (b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * ∑ j, C z j * f j) * ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ) := fun z => by
    rw [integral_const_mul,
      gaussianMeasureOfCov_stein_ibp C hC (hsp.contDiff 1) hsp.hasPolyBound (fun j => (hsp.deriv j).hasPolyBound) z]
    congr 1
    have htj : ∀ j, C z j * ∫ φ, coordDeriv j (fun ψ => (ψ x) ^ a * (Φ ψ) ^ b) φ ∂μ =
        (if x = j then (a : ℝ) * C z j * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ else 0) +
        (b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * (C z j * f j)) * ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ := fun j => by
      have hcd_eq : (fun φ => coordDeriv j (fun ψ => (ψ x) ^ a * (Φ ψ) ^ b) φ) =
          fun φ => (a : ℝ) * (if x = j then 1 else 0) * ((φ x) ^ (a - 1) * (Φ φ) ^ b) +
            (b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * f j) * ((φ x) ^ a * (Φ φ) ^ (b - 1)) :=
        funext fun φ => coordDeriv_eval_pow_mul_smearedField_pow f x j a b φ
      rw [hcd_eq, integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => htj j, Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ x)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun z _ => hinner z, Finset.sum_congr rfl fun z _ => mul_add ..,
    Finset.sum_add_distrib, mul_add]
  congr 1
  · dsimp only [c_x]
    calc ((M : ℝ)⁻¹) ^ 2 * ∑ z, f z * ((a : ℝ) * C z x * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ)
        = ∑ z, ((M : ℝ)⁻¹) ^ 2 * (f z * ((a : ℝ) * C z x * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ)) := Finset.mul_sum ..
      _ = ∑ z, (a : ℝ) * (((M : ℝ)⁻¹) ^ 2 * (C x z * f z)) * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ :=
          Finset.sum_congr rfl fun z _ => by rw [hsym z x]; ring
      _ = (a : ℝ) * (((M : ℝ)⁻¹) ^ 2 * ∑ z, C x z * f z) * ∫ φ, (φ x) ^ (a - 1) * (Φ φ) ^ b ∂μ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  · dsimp only [w]
    calc ((M : ℝ)⁻¹) ^ 2 * ∑ z, f z * ((b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * ∑ j, C z j * f j) *
            ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ)
        = ∑ z, ∑ j, ((M : ℝ)⁻¹) ^ 2 * (f z * ((b : ℝ) * (((M : ℝ)⁻¹) ^ 2 * (C z j * f j)) *
            ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ z, ∑ j, (b : ℝ) * (((M : ℝ)⁻¹) ^ 4 * (f z * C z j * f j)) *
            ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ :=
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (b : ℝ) * (((M : ℝ)⁻¹) ^ 4 * ∑ z, ∑ j, f z * C z j * f j) *
            ∫ φ, (φ x) ^ a * (Φ φ) ^ (b - 1) ∂μ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

/-! ### 2. Exact Gaussian Fourth Moment and `wickPoly 4` Connected-4 Derivative Identity -/

/-- Exact Gaussian Wick identity `E_C[Φ⁴] = 3 * (E_C[Φ²])²`. -/
theorem gaussian_smearedField_fourth {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) :
    let μ := gaussianMeasureOfCov C hC
    let Φ := smearedField M Λ₀ f
    ∫ φ, (Φ φ) ^ 4 ∂μ = 3 * (∫ φ, (Φ φ) ^ 2 ∂μ) ^ 2 := by
  intro μ Φ
  by_cases hne : Nonempty ↥(unionUnitSquares M Λ₀)
  · obtain ⟨x₀⟩ := hne
    have h00 : ∫ φ, (φ x₀) ^ 0 * (smearedField M Λ₀ f φ) ^ 0 ∂gaussianMeasureOfCov C hC = 1 := by simp
    have h02' : ∫ φ, (Φ φ) ^ 2 ∂μ =
        ((M : ℝ)⁻¹) ^ 4 * ∑ z, ∑ j, f z * C z j * f j := by
      have hl : ∫ φ, (Φ φ) ^ 2 ∂μ = ∫ φ, Φ φ * ((φ x₀) ^ 0 * (Φ φ) ^ 1) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun φ => by ring)
      rw [hl, gaussian_stein_Y_step C hC f x₀ 0 1]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, Nat.sub_self, h00, mul_one]
    have h04' : ∫ φ, (Φ φ) ^ 4 ∂μ = 3 * (∫ φ, (Φ φ) ^ 2 ∂μ) ^ 2 := by
      have hl : ∫ φ, (Φ φ) ^ 4 ∂μ = ∫ φ, Φ φ * ((φ x₀) ^ 0 * (Φ φ) ^ 3) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun φ => by ring)
      have h2eq : ∫ φ, (φ x₀) ^ 0 * (smearedField M Λ₀ f φ) ^ 2 ∂gaussianMeasureOfCov C hC =
          ∫ φ, (Φ φ) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun φ => by ring)
      rw [hl, gaussian_stein_Y_step C hC f x₀ 0 3]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl, h2eq]
      rw [← h02']; ring
    exact h04'
  · have hzero : ∀ φ, Φ φ = 0 := fun φ => by
      dsimp only [Φ, smearedField]
      rw [Finset.sum_eq_zero fun x _ => (hne ⟨x⟩).elim, mul_zero]
    simp_rw [hzero]; norm_num

/-- **Exact Gaussian `u₄` Wick Derivative Identity (Shift-Invariant):**
for every site `x` and EVERY shift parameter `a : ℝ`,
`Cov_C(Φ⁴, wickPoly 4 a (φ x)) - 6 E_C[Φ²] Cov_C(Φ², wickPoly 4 a (φ x)) = 24 (E_C[φ x * Φ])⁴`. -/
theorem gaussian_wick4_u4_cov {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) (x : ↥(unionUnitSquares M Λ₀)) (a : ℝ) :
    let μ := gaussianMeasureOfCov C hC
    let Φ := smearedField M Λ₀ f
    let W := fun φ => wickPoly 4 a (φ x)
    ((∫ φ, (Φ φ) ^ 4 * W φ ∂μ) - (∫ φ, (Φ φ) ^ 4 ∂μ) * (∫ φ, W φ ∂μ)) -
      6 * (∫ φ, (Φ φ) ^ 2 ∂μ) *
        ((∫ φ, (Φ φ) ^ 2 * W φ ∂μ) - (∫ φ, (Φ φ) ^ 2 ∂μ) * (∫ φ, W φ ∂μ)) =
      24 * (∫ φ, φ x * Φ φ ∂μ) ^ 4 := by
  intro μ Φ W
  set v : ℝ := C x x
  set c : ℝ := ((M : ℝ)⁻¹) ^ 2 * ∑ j, C x j * f j
  set w : ℝ := ((M : ℝ)⁻¹) ^ 4 * ∑ z, ∑ j, f z * C z j * f j
  let M_ := fun p q : ℕ => ∫ φ, (φ x) ^ p * (Φ φ) ^ q ∂μ
  have hM00 : M_ 0 0 = 1 := by simp [M_, μ]
  have hX : ∀ p q, M_ (p + 1) q = (p : ℝ) * v * M_ (p - 1) q + (q : ℝ) * c * M_ p (q - 1) := fun p q => by
    have h := gaussian_stein_X_step C hC f x p q
    have hl : M_ (p + 1) q = ∫ φ, φ x * ((φ x) ^ p * (Φ φ) ^ q) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun φ => by ring)
    rw [hl]; exact h
  have hY : ∀ p q, M_ p (q + 1) = (p : ℝ) * c * M_ (p - 1) q + (q : ℝ) * w * M_ p (q - 1) := fun p q => by
    have h := gaussian_stein_Y_step C hC f x p q
    have hl : M_ p (q + 1) = ∫ φ, Φ φ * ((φ x) ^ p * (Φ φ) ^ q) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun φ => by ring)
    rw [hl]; exact h
  have hM20 : M_ 2 0 = v := by have := hX 1 0; simp [hM00] at this; exact this
  have hM11 : M_ 1 1 = c := by have := hX 0 1; simp [hM00] at this; exact this
  have hM02 : M_ 0 2 = w := by have := hY 0 1; simp [hM00] at this; exact this
  have hM40 : M_ 4 0 = 3 * v ^ 2 := by have := hX 3 0; simp [hM20] at this; linarith
  have hM04 : M_ 0 4 = 3 * w ^ 2 := by have := hY 0 3; simp [hM02] at this; linarith
  have hM31 : M_ 3 1 = 3 * v * c := by have := hY 3 0; simp [hM20] at this; linarith
  have hM13 : M_ 1 3 = 3 * c * w := by have := hX 0 3; simp [hM02] at this; linarith
  have hM22 : M_ 2 2 = 2 * c ^ 2 + v * w := by have := hY 2 1; simp [hM11, hM20] at this; linarith
  have hM42 : M_ 4 2 = 12 * v * c ^ 2 + 3 * v ^ 2 * w := by
    have := hY 4 1; simp [hM31, hM40] at this; linarith
  have hM24 : M_ 2 4 = 3 * v * w ^ 2 + 12 * w * c ^ 2 := by
    have := hX 1 4; simp [hM04, hM13] at this; linarith
  have hM33 : M_ 3 3 = 6 * c ^ 3 + 9 * v * w * c := by
    have := hY 3 2; simp [hM22, hM31] at this; linarith
  have hM44 : M_ 4 4 = 9 * v ^ 2 * w ^ 2 + 72 * v * w * c ^ 2 + 24 * c ^ 4 := by
    have := hX 3 4; simp [hM24, hM33] at this; linarith
  -- Express all integrals in terms of `M_ p q`
  have hint : ∀ p q : ℕ, Integrable (fun φ => (φ x) ^ p * (Φ φ) ^ q) μ := fun p q =>
    HasPolyBound.integrable
      ((((isSmoothPoly_eval x).pow p).mul ((isSmoothPoly_smearedField M Λ₀ f).pow q)).contDiff 0).continuous
      (((isSmoothPoly_eval x).pow p).mul ((isSmoothPoly_smearedField M Λ₀ f).pow q)).hasPolyBound C hC
  have hEW : ∫ φ, W φ ∂μ = M_ 4 0 - 6 * a * M_ 2 0 + 3 * a ^ 2 := by
    have heq : W = fun φ => ((φ x) ^ 4 * (Φ φ) ^ 0 - 6 * a * ((φ x) ^ 2 * (Φ φ) ^ 0)) + 3 * a ^ 2 :=
      funext fun φ => by dsimp only [W]; rw [wickPoly_four]; ring
    have hsub : Integrable (fun φ => (φ x) ^ 4 * (Φ φ) ^ 0 - 6 * a * ((φ x) ^ 2 * (Φ φ) ^ 0)) μ :=
      (hint 4 0).sub ((hint 2 0).const_mul _)
    rw [heq, integral_add hsub (integrable_const _),
      integral_sub (hint 4 0) ((hint 2 0).const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hE2W : ∫ φ, (Φ φ) ^ 2 * W φ ∂μ = M_ 4 2 - 6 * a * M_ 2 2 + 3 * a ^ 2 * M_ 0 2 := by
    have heq : (fun φ => (Φ φ) ^ 2 * W φ) =
        fun φ => ((φ x) ^ 4 * (Φ φ) ^ 2 - 6 * a * ((φ x) ^ 2 * (Φ φ) ^ 2)) + 3 * a ^ 2 * ((φ x) ^ 0 * (Φ φ) ^ 2) :=
      funext fun φ => by dsimp only [W]; rw [wickPoly_four]; ring
    have hsub : Integrable (fun φ => (φ x) ^ 4 * (Φ φ) ^ 2 - 6 * a * ((φ x) ^ 2 * (Φ φ) ^ 2)) μ :=
      (hint 4 2).sub ((hint 2 2).const_mul _)
    rw [heq, integral_add hsub ((hint 0 2).const_mul _),
      integral_sub (hint 4 2) ((hint 2 2).const_mul _), integral_const_mul, integral_const_mul]
  have hE4W : ∫ φ, (Φ φ) ^ 4 * W φ ∂μ = M_ 4 4 - 6 * a * M_ 2 4 + 3 * a ^ 2 * M_ 0 4 := by
    have heq : (fun φ => (Φ φ) ^ 4 * W φ) =
        fun φ => ((φ x) ^ 4 * (Φ φ) ^ 4 - 6 * a * ((φ x) ^ 2 * (Φ φ) ^ 4)) + 3 * a ^ 2 * ((φ x) ^ 0 * (Φ φ) ^ 4) :=
      funext fun φ => by dsimp only [W]; rw [wickPoly_four]; ring
    have hsub : Integrable (fun φ => (φ x) ^ 4 * (Φ φ) ^ 4 - 6 * a * ((φ x) ^ 2 * (Φ φ) ^ 4)) μ :=
      (hint 4 4).sub ((hint 2 4).const_mul _)
    rw [heq, integral_add hsub ((hint 0 4).const_mul _),
      integral_sub (hint 4 4) ((hint 2 4).const_mul _), integral_const_mul, integral_const_mul]
  have hE2 : ∫ φ, (Φ φ) ^ 2 ∂μ = M_ 0 2 :=
    integral_congr_ae (Eventually.of_forall fun φ => by ring)
  have hE4 : ∫ φ, (Φ φ) ^ 4 ∂μ = M_ 0 4 :=
    integral_congr_ae (Eventually.of_forall fun φ => by ring)
  have hEc : ∫ φ, φ x * Φ φ ∂μ = M_ 1 1 :=
    integral_congr_ae (Eventually.of_forall fun φ => by ring)
  rw [hE4W, hE2W, hEW, hE4, hE2, hEc, hM44, hM24, hM42, hM22, hM40, hM20, hM04, hM02, hM11]
  ring

/-! ### 3. Summing Over `Λ₀` and Cauchy–Schwarz Lower Bound on `sqUnifMeasure` -/

/-- Exact sum over all unit squares `Δ ∈ Λ₀` of the Gaussian `O(lam)` connected 4-point derivative. -/
theorem gaussian_sqActionHD_u4_cov_sum {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) (f : ↥(unionUnitSquares M Λ₀) → ℝ) :
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1
    let Φ := smearedField M Λ₀ f
    (∑ Δ ∈ Λ₀,
      (((∫ φ, (Φ φ) ^ 4 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
          (∫ φ, (Φ φ) ^ 4 ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)) -
        6 * (∫ φ, (Φ φ) ^ 2 ∂μ₀) *
          ((∫ φ, (Φ φ) ^ 2 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
            (∫ φ, (Φ φ) ^ 2 ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)))) =
      24 * ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥(unionUnitSquares M Λ₀), (∫ φ, φ x * Φ φ ∂μ₀) ^ 4 := by
  intro μ₀ Φ
  let C := subCov M m Λ₀ Λ₀
  let hC := (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1
  let a := freeLatticeGreen (M : ℝ)⁻¹ m 0
  have hintW : ∀ x, Integrable (fun φ => wickPoly 4 a (φ x)) μ₀ := fun x =>
    HasPolyBound.integrable ((isSmoothPoly_wickPoly_eval 4 a x).contDiff 0).continuous
      (isSmoothPoly_wickPoly_eval 4 a x).hasPolyBound C hC
  have hint2W : ∀ x, Integrable (fun φ => (Φ φ) ^ 2 * wickPoly 4 a (φ x)) μ₀ := fun x =>
    HasPolyBound.integrable ((((isSmoothPoly_smearedField M Λ₀ f).pow 2).mul (isSmoothPoly_wickPoly_eval 4 a x)).contDiff 0).continuous
      (((isSmoothPoly_smearedField M Λ₀ f).pow 2).mul (isSmoothPoly_wickPoly_eval 4 a x)).hasPolyBound C hC
  have hint4W : ∀ x, Integrable (fun φ => (Φ φ) ^ 4 * wickPoly 4 a (φ x)) μ₀ := fun x =>
    HasPolyBound.integrable ((((isSmoothPoly_smearedField M Λ₀ f).pow 4).mul (isSmoothPoly_wickPoly_eval 4 a x)).contDiff 0).continuous
      (((isSmoothPoly_smearedField M Λ₀ f).pow 4).mul (isSmoothPoly_wickPoly_eval 4 a x)).hasPolyBound C hC
  have hsq_term : ∀ Δ ∈ Λ₀,
      (((∫ φ, (Φ φ) ^ 4 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
          (∫ φ, (Φ φ) ^ 4 ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)) -
        6 * (∫ φ, (Φ φ) ^ 2 ∂μ₀) *
          ((∫ φ, (Φ φ) ^ 2 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
            (∫ φ, (Φ φ) ^ 2 ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀))) =
      ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥(unionUnitSquares M Λ₀),
        if sqOf M x.1 = Δ then 24 * (∫ φ, φ x * Φ φ ∂μ₀) ^ 4 else 0 := fun Δ _ => by
    have hV : ∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀ =
        ((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then ∫ φ, wickPoly 4 a (φ x) ∂μ₀ else 0 := by
      unfold sqActionHD
      rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ => by
        by_cases hx : sqOf M x.1 = Δ
        · simp_rw [if_pos hx]; exact hintW x
        · simp_rw [if_neg hx]; exact integrable_zero _ _ _]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]; rfl
      · simp_rw [if_neg hx, integral_zero]
    have h2V : ∫ φ, (Φ φ) ^ 2 * sqActionHD M m Λ₀ Δ φ ∂μ₀ =
        ((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then ∫ φ, (Φ φ) ^ 2 * wickPoly 4 a (φ x) ∂μ₀ else 0 := by
      have hexp : (fun φ => (Φ φ) ^ 2 * sqActionHD M m Λ₀ Δ φ) =
          fun φ => ((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then (Φ φ) ^ 2 * wickPoly 4 a (φ x) else 0 :=
        funext fun φ => by
          unfold sqActionHD; rw [← mul_assoc, mul_comm ((Φ φ) ^ 2), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun x _ => by
        by_cases hx : sqOf M x.1 = Δ
        · simp_rw [if_pos hx]; exact hint2W x
        · simp_rw [if_neg hx]; exact integrable_zero _ _ _]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]
      · simp_rw [if_neg hx, integral_zero]
    have h4V : ∫ φ, (Φ φ) ^ 4 * sqActionHD M m Λ₀ Δ φ ∂μ₀ =
        ((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then ∫ φ, (Φ φ) ^ 4 * wickPoly 4 a (φ x) ∂μ₀ else 0 := by
      have hexp : (fun φ => (Φ φ) ^ 4 * sqActionHD M m Λ₀ Δ φ) =
          fun φ => ((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then (Φ φ) ^ 4 * wickPoly 4 a (φ x) else 0 :=
        funext fun φ => by
          unfold sqActionHD; rw [← mul_assoc, mul_comm ((Φ φ) ^ 4), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun x _ => by
        by_cases hx : sqOf M x.1 = Δ
        · simp_rw [if_pos hx]; exact hint4W x
        · simp_rw [if_neg hx]; exact integrable_zero _ _ _]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sqOf M x.1 = Δ
      · simp_rw [if_pos hx]
      · simp_rw [if_neg hx, integral_zero]
    rw [h4V, h2V, hV]
    have hpull : ∀ c₁ c₂ c₃ : ℝ,
        (((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then ∫ φ, (Φ φ) ^ 4 * wickPoly 4 a (φ x) ∂μ₀ else 0) -
          c₁ * (((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then ∫ φ, wickPoly 4 a (φ x) ∂μ₀ else 0) -
          c₂ * ((((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then ∫ φ, (Φ φ) ^ 2 * wickPoly 4 a (φ x) ∂μ₀ else 0) -
            c₃ * (((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then ∫ φ, wickPoly 4 a (φ x) ∂μ₀ else 0)) =
        ((M : ℝ)⁻¹) ^ 2 * ∑ x, if sqOf M x.1 = Δ then
          ((∫ φ, (Φ φ) ^ 4 * wickPoly 4 a (φ x) ∂μ₀) - c₁ * (∫ φ, wickPoly 4 a (φ x) ∂μ₀)) -
            c₂ * ((∫ φ, (Φ φ) ^ 2 * wickPoly 4 a (φ x) ∂μ₀) - c₃ * (∫ φ, wickPoly 4 a (φ x) ∂μ₀))
          else 0 := fun c₁ c₂ c₃ => by
      simp only [← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hpull]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact gaussian_wick4_u4_cov C hC f x a
    · rfl
  rw [Finset.sum_congr rfl hsq_term, ← Finset.mul_sum, Finset.sum_comm]
  have hpart : ∀ x : ↥(unionUnitSquares M Λ₀),
      (∑ Δ ∈ Λ₀, if sqOf M x.1 = Δ then 24 * (∫ φ, φ x * Φ φ ∂μ₀) ^ 4 else 0) =
      24 * (∫ φ, φ x * Φ φ ∂μ₀) ^ 4 := fun x => by
    rw [Finset.sum_ite_eq, if_pos (sqOf_mem_of_mem_unionUnitSquares hM x.2)]
  simp_rw [hpart, ← Finset.mul_sum]; ring

/-- **Single-Square Cauchy–Schwarz Lower Bound for the `O(lam)` `u₄` Derivative:**
for any `f` supported on `{Δ₀}` with `|f x| ≤ Mf` (`0 < Mf`),
`24 * (E₀[Φ²])⁴ / Mf⁴ ≤ ∑ Δ ∈ Λ₀, (Cov₀(Φ⁴, V_Δ) - 6 E₀[Φ²] Cov₀(Φ², V_Δ))`. -/
theorem gaussian_u4_deriv_lower_bound {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ) (hf_supp : ∀ x, sqOf M x.1 ≠ Δ₀ → f x = 0)
    {Mf : ℝ} (hMf : 0 < Mf) (hf_bd : ∀ x, |f x| ≤ Mf) :
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1
    let Φ := smearedField M Λ₀ f
    24 * (∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 4 / Mf ^ 4 ≤
      ∑ Δ ∈ Λ₀,
        (((∫ φ, (Φ φ) ^ 4 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
            (∫ φ, (Φ φ) ^ 4 ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)) -
          6 * (∫ φ, (Φ φ) ^ 2 ∂μ₀) *
            ((∫ φ, (Φ φ) ^ 2 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
              (∫ φ, (Φ φ) ^ 2 ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀))) := by
  intro μ₀ Φ
  rw [gaussian_sqActionHD_u4_cov_sum hM hm Λ₀ f]
  let u : ↥(unionUnitSquares M Λ₀) → ℝ := fun x => ∫ φ, φ x * Φ φ ∂μ₀
  let ν := sqUnifMeasure M Λ₀ Δ₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_sqUnifMeasure hM hΔ₀
  have hE2_eq : ∫ φ, (Φ φ) ^ 2 ∂μ₀ = ∫ x, f x * u x ∂ν := by
    dsimp only [ν]
    rw [integral_sqUnifMeasure M Λ₀ Δ₀ (fun x => f x * u x)]
    have hexp : (fun φ => (Φ φ) ^ 2) = fun φ => ((M : ℝ)⁻¹) ^ 2 * ∑ x, f x * (φ x * Φ φ) := funext fun φ => by
      dsimp only [Φ, smearedField]; rw [sq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun x _ =>
      HasPolyBound.integrable
        ((((isSmoothPoly_eval x).mul (isSmoothPoly_smearedField M Λ₀ f)).const_mul (f x)).contDiff 0).continuous
        (((isSmoothPoly_eval x).mul (isSmoothPoly_smearedField M Λ₀ f)).const_mul (f x)).hasPolyBound _ _]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : sqOf M x.1 = Δ₀
    · rw [if_pos hx, integral_const_mul]
    · simp only [if_neg hx, hf_supp x hx, zero_mul, integral_zero]
  have hf2 : ∫ x, (f x) ^ 2 ∂ν ≤ Mf ^ 2 := by
    calc ∫ x, (f x) ^ 2 ∂ν ≤ ∫ _x, Mf ^ 2 ∂ν :=
          integral_mono Integrable.of_finite (integrable_const _) fun x => by
            rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd x) 2
      _ = Mf ^ 2 := by simp
  have hu2_nn : 0 ≤ ∫ x, (u x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg (u x)
  have hu4_nn : 0 ≤ ∫ x, (u x) ^ 4 ∂ν := integral_nonneg fun x => pow_nonneg (sq_nonneg (u x)) 2 |>.trans_eq (by ring)
  have hcs1 := abs_integral_mul_le_of_sq_le (μ := ν) (A := f) (X := u)
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
    hMf.le (Real.sqrt_nonneg _) hf2 (le_of_eq (Real.sq_sqrt hu2_nn).symm)
  have hE2_sq : (∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 2 ≤ Mf ^ 2 * ∫ x, (u x) ^ 2 ∂ν := by
    rw [hE2_eq, ← sq_abs]
    calc |∫ x, f x * u x ∂ν| ^ 2 ≤ (Mf * Real.sqrt (∫ x, (u x) ^ 2 ∂ν)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs1 2
      _ = Mf ^ 2 * ∫ x, (u x) ^ 2 ∂ν := by rw [mul_pow, Real.sq_sqrt hu2_nn]
  have hcs2 := abs_integral_mul_le_of_sq_le (μ := ν) (A := fun x => (u x) ^ 2) (X := fun _ => (1 : ℝ))
    Integrable.of_finite (integrable_const _) Integrable.of_finite
    (Real.sqrt_nonneg _) zero_le_one
    (by
      have h4 : (fun x => ((u x) ^ 2) ^ 2) = fun x => (u x) ^ 4 := funext fun _ => by ring
      rw [h4, Real.sq_sqrt hu4_nn])
    (by simp)
  have hu2_sq : (∫ x, (u x) ^ 2 ∂ν) ^ 2 ≤ ∫ x, (u x) ^ 4 ∂ν := by
    have h1 : ∫ x, (u x) ^ 2 ∂ν ≤ Real.sqrt (∫ x, (u x) ^ 4 ∂ν) := by
      simpa only [mul_one] using (le_abs_self _).trans hcs2
    calc (∫ x, (u x) ^ 2 ∂ν) ^ 2 ≤ (Real.sqrt (∫ x, (u x) ^ 4 ∂ν)) ^ 2 :=
          pow_le_pow_left₀ hu2_nn h1 2
      _ = ∫ x, (u x) ^ 4 ∂ν := Real.sq_sqrt hu4_nn
  have hE2_pow4 : (∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 4 ≤ Mf ^ 4 * ∫ x, (u x) ^ 4 ∂ν := by
    calc (∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 4 = ((∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 2) ^ 2 := by ring
      _ ≤ (Mf ^ 2 * ∫ x, (u x) ^ 2 ∂ν) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hE2_sq 2
      _ = Mf ^ 4 * (∫ x, (u x) ^ 2 ∂ν) ^ 2 := by ring
      _ ≤ Mf ^ 4 * ∫ x, (u x) ^ 4 ∂ν := mul_le_mul_of_nonneg_left hu2_sq (pow_nonneg hMf.le 4)
  have hu4_le_sum : ∫ x, (u x) ^ 4 ∂ν ≤ ((M : ℝ)⁻¹) ^ 2 * ∑ x, (u x) ^ 4 := by
    rw [integral_sqUnifMeasure M Λ₀ Δ₀ (fun x => (u x) ^ 4)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (sq_nonneg (u x)) 2 |>.trans_eq (by ring)
  have hdiv : (∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 4 / Mf ^ 4 ≤ ((M : ℝ)⁻¹) ^ 2 * ∑ x, (u x) ^ 4 :=
    (div_le_iff₀ (pow_pos hMf 4)).mpr (hE2_pow4.trans (mul_le_mul_of_nonneg_left hu4_le_sum (pow_nonneg hMf.le 4)) |>.trans_eq (by ring))
  calc 24 * (∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 4 / Mf ^ 4
      = 24 * ((∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 4 / Mf ^ 4) := by ring
    _ ≤ 24 * (((M : ℝ)⁻¹) ^ 2 * ∑ x, (u x) ^ 4) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = 24 * ((M : ℝ)⁻¹) ^ 2 * ∑ x, (u x) ^ 4 := by ring

end

end SymmetryPhysics.QFT2D.Phi42D
