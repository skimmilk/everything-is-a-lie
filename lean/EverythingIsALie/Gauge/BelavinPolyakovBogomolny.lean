/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# 2D O(3) / CP¹ Nonlinear Sigma Model Kinematics, Bogomolny Bound, Stereographic Bridge, and EOM

First-principles formalization of the two-dimensional `O(3)` (`S²`-valued) nonlinear sigma model
on Euclidean space `ℝ² := Fin 2 → ℝ`:

1. Euclidean vector algebra on `ℝ³` (`dot3`, `normSq3`, `cross3`), 2D coordinate partial
   derivatives `partialDeriv2` / `partialDeriv2Vec` / `partialDeriv2C`, and Schwarz symmetry
   of mixed partials for `C²` maps.
2. Energy density `ε(n) = (1/2) (‖∂₀ n‖² + ‖∂₁ n‖²)`, topological degree (`π₂(S²)`) density
   `q(n) = (1 / 4π) n · (∂₀ n × ∂₁ n)`, pointwise and 2D Lebesgue-integral Bogomolny bounds
   `E ≥ 4π |Q|` with exact saturation iff `∂₁ n = ± (n × ∂₀ n)` (equivalently
   `∂₀ n = ∓ (n × ∂₁ n)`), plus a strict non-BPS witness.
3. Orientation-preserving stereographic projection `stereoInv : ℂ → S²`, closed-form pullback
   formulas in terms of Wirtinger derivatives `∂_z w`, `∂_z̄ w`, and exact equivalence between
   Belavin-Polyakov (anti-)self-duality and the (anti-)holomorphic Cauchy-Riemann equations.
4. Proof that any `C²` unit-sphere map satisfying the first-order Belavin-Polyakov equation
   `∂₁ n = ± (n × ∂₀ n)` near `x` satisfies the second-order nonlinear sigma-model
   Euler-Lagrange PDE `∂₀² n + ∂₁² n + (‖∂₀ n‖² + ‖∂₁ n‖²) n = 0`.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BelavinPolyakov2D

open scoped BigOperators Topology
open MeasureTheory Real Filter

/-! ## Section 1: 3D Euclidean Vector Algebra and 2D Coordinate Calculus -/

/-- Standard Euclidean dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := ∑ a : Fin 3, u a * v a
/-- Squared Euclidean norm `‖v‖² = dot3 v v` on `Fin 3 → ℝ`. -/
def normSq3 (v : Fin 3 → ℝ) : ℝ := dot3 v v
/-- Standard right-handed cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

lemma normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3; exact Finset.sum_nonneg fun a _ => mul_self_nonneg (v a)
lemma normSq3_zero : normSq3 0 = 0 := by simp [normSq3, dot3]
lemma cross3_skew (u v : Fin 3 → ℝ) : cross3 v u = -cross3 u v := by
  funext a; fin_cases a <;> simp [cross3] <;> ring
lemma cross3_smul_right (s : ℝ) (u v : Fin 3 → ℝ) : cross3 u (s • v) = s • cross3 u v := by
  funext a; fin_cases a <;> simp [cross3] <;> ring
lemma dot3_cross3_cyclic (u v w : Fin 3 → ℝ) : dot3 u (cross3 v w) = dot3 v (cross3 w u) := by
  simp [dot3, cross3, Fin.sum_univ_three]; ring
lemma cross3_cross3 (u v w : Fin 3 → ℝ) :
    cross3 u (cross3 v w) = (dot3 u w) • v - (dot3 u v) • w := by
  funext a; fin_cases a <;> simp [dot3, cross3, Fin.sum_univ_three] <;> ring

lemma normSq3_eq_zero_iff (v : Fin 3 → ℝ) : normSq3 v = 0 ↔ v = 0 := by
  constructor
  · intro h; unfold normSq3 dot3 at h; rw [Fin.sum_univ_three] at h
    funext a; fin_cases a <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · rintro rfl; exact normSq3_zero

lemma normSq3_cross3_of_unit_ortho {u v : Fin 3 → ℝ} (hu : dot3 u u = 1) (huv : dot3 u v = 0) :
    normSq3 (cross3 u v) = normSq3 v := by
  have hlag : normSq3 (cross3 u v) = dot3 u u * normSq3 v - (dot3 u v) ^ 2 := by
    simp [normSq3, dot3, cross3, Fin.sum_univ_three]; ring
  rw [hlag, hu, huv]; ring

lemma selfDual_vec_iff_alt {u v₀ v₁ : Fin 3 → ℝ} {s : ℝ}
    (hu : dot3 u u = 1) (hv0 : dot3 u v₀ = 0) (hv1 : dot3 u v₁ = 0) (hs : s ^ 2 = 1) :
    v₁ = s • cross3 u v₀ ↔ v₀ = (-s) • cross3 u v₁ := by
  constructor <;> intro h
  · rw [h, cross3_smul_right, cross3_cross3, hv0, hu]; funext a
    simp only [Pi.smul_apply, Pi.neg_apply, zero_smul, one_smul, zero_sub, smul_eq_mul]
    calc v₀ a = s ^ 2 * v₀ a := by rw [hs, one_mul]
      _ = -s * (s * -v₀ a) := by ring
  · rw [h, cross3_smul_right, cross3_cross3, hv1, hu]; funext a
    simp only [Pi.smul_apply, Pi.neg_apply, zero_smul, one_smul, zero_sub, smul_eq_mul]
    calc v₁ a = s ^ 2 * v₁ a := by rw [hs, one_mul]
      _ = s * (-s * -v₁ a) := by ring

/-- Coordinate partial derivative `∂_i f(x)` along the `i`-th Euclidean axis of `ℝ²`. -/
def partialDeriv2 (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)
/-- Componentwise coordinate partial derivative `∂_i n(x)` of an `ℝ³`-valued field on `ℝ²`. -/
def partialDeriv2Vec (i : Fin 2) (n : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun a => partialDeriv2 i (fun y => n y a) x
/-- Coordinate partial derivative `∂_i w(x)` of a `ℂ`-valued field on `ℝ²`. -/
def partialDeriv2C (i : Fin 2) (w : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  ⟨partialDeriv2 i (fun y => (w y).re) x, partialDeriv2 i (fun y => (w y).im) x⟩

lemma hasDerivAt_update2 (x : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  have heq : (fun t : ℝ => Function.update x i t) =
      fun t : ℝ => x + (t - x i) • (Pi.single i (1 : ℝ) : Fin 2 → ℝ) := by
    funext t j; by_cases h : j = i <;> simp [Function.update, h]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => (t - x i) • (Pi.single i (1 : ℝ) : Fin 2 → ℝ))
      ((1 : ℝ) • (Pi.single i (1 : ℝ) : Fin 2 → ℝ)) (x i) :=
    ((hasDerivAt_id' (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ) : Fin 2 → ℝ)
  simpa using h1.const_add x

lemma hasDerivAt_update2_comp {f : (Fin 2 → ℝ) → ℝ} {f' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {x : Fin 2 → ℝ} (hf : HasFDerivAt f f' x) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (f' (Pi.single i (1 : ℝ))) (x i) := by
  have hf' : HasFDerivAt f f' (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf
  exact hf'.comp_hasDerivAt (x i) (hasDerivAt_update2 x i)

lemma partialDeriv2_of_hasFDerivAt {f : (Fin 2 → ℝ) → ℝ}
    {f' : (Fin 2 → ℝ) →L[ℝ] ℝ} {x : Fin 2 → ℝ} (hf : HasFDerivAt f f' x) (i : Fin 2) :
    partialDeriv2 i f x = f' (Pi.single i (1 : ℝ)) := (hasDerivAt_update2_comp hf i).deriv
lemma partialDeriv2_eq_fderiv {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialDeriv2 i f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) := partialDeriv2_of_hasFDerivAt hf.hasFDerivAt i
lemma partialDeriv2C_of_hasFDerivAt {w : (Fin 2 → ℝ) → ℂ}
    {w' : (Fin 2 → ℝ) →L[ℝ] ℂ} {x : Fin 2 → ℝ} (hw : HasFDerivAt w w' x) (i : Fin 2) :
    partialDeriv2C i w x = w' (Pi.single i (1 : ℝ)) := by
  apply Complex.ext
  · exact partialDeriv2_of_hasFDerivAt (Complex.reCLM.hasFDerivAt.comp x hw) i
  · exact partialDeriv2_of_hasFDerivAt (Complex.imCLM.hasFDerivAt.comp x hw) i

lemma partialDeriv2_congr_of_eventuallyEq {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : Fin 2) : partialDeriv2 i f x = partialDeriv2 i g x := by
  have hcont := (hasDerivAt_update2 x i).continuousAt
  have hline : (fun t : ℝ => f (Function.update x i t)) =ᶠ[𝓝 (x i)]
      (fun t : ℝ => g (Function.update x i t)) := by
    have hmem : (fun t : ℝ => Function.update x i t) (x i) = x := Function.update_eq_self i x
    exact hcont.eventually (hmem.symm ▸ h)
  exact hline.deriv_eq

lemma partialDeriv2_sub {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialDeriv2 i (fun y => f y - g y) x = partialDeriv2 i f x - partialDeriv2 i g x := by
  rw [partialDeriv2_of_hasFDerivAt (hf.hasFDerivAt.fun_sub hg.hasFDerivAt) i,
    partialDeriv2_eq_fderiv hf i, partialDeriv2_eq_fderiv hg i]; rfl

lemma partialDeriv2_const_mul {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (c : ℝ) (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialDeriv2 i (fun y => c * f y) x = c * partialDeriv2 i f x := by
  rw [partialDeriv2_of_hasFDerivAt (hf.hasFDerivAt.const_mul c) i,
    partialDeriv2_eq_fderiv hf i]; simp

lemma partialDeriv2_mul {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialDeriv2 i (fun y => f y * g y) x =
      partialDeriv2 i f x * g x + f x * partialDeriv2 i g x := by
  rw [partialDeriv2_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt) i,
    partialDeriv2_eq_fderiv hf i, partialDeriv2_eq_fderiv hg i]
  change (f x • fderiv ℝ g x) (Pi.single i 1) + (g x • fderiv ℝ f x) (Pi.single i 1) = _
  simp only [smul_apply, smul_eq_mul]; ring

lemma partialDeriv2_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin 2) :
    partialDeriv2 i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv2 i (f k) x := by
  have hF := HasFDerivAt.fun_sum (fun k hk => (hf k hk).hasFDerivAt)
  rw [partialDeriv2_of_hasFDerivAt hF i, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk => (partialDeriv2_eq_fderiv (hf k hk) i).symm

lemma partialDeriv2_differentiableAt_of_contDiffAt {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) : DifferentiableAt ℝ (partialDeriv2 j f) x := by
  have heq : partialDeriv2 j f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Pi.single j (1 : ℝ)) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact partialDeriv2_eq_fderiv (hy.differentiableAt (by norm_num)) j
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x
        hfd.hasFDerivAt).differentiableAt
  exact hclm.congr_of_eventuallyEq heq

lemma partialDeriv2_comm_of_contDiffAt {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    partialDeriv2 i (partialDeriv2 j f) x = partialDeriv2 j (partialDeriv2 i f) x := by
  have hstep : ∀ a b : Fin 2, partialDeriv2 a (partialDeriv2 b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := fun a b => by
    have heq : partialDeriv2 b f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Pi.single b (1 : ℝ)) := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact partialDeriv2_eq_fderiv (hy.differentiableAt (by norm_num)) b
    rw [partialDeriv2_congr_of_eventuallyEq heq a]
    have hfd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact partialDeriv2_of_hasFDerivAt
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp x hfd) a
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

lemma dot3_self_partialDeriv2Vec_eq_zero {n : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x : Fin 2 → ℝ}
    (hdiff : ∀ a, DifferentiableAt ℝ (fun y => n y a) x)
    (hunit : ∀ᶠ y in 𝓝 x, dot3 (n y) (n y) = 1) (i : Fin 2) :
    dot3 (n x) (partialDeriv2Vec i n x) = 0 := by
  have h0 : partialDeriv2 i (fun y => dot3 (n y) (n y)) x = 0 := by
    rw [partialDeriv2_congr_of_eventuallyEq hunit i]; simp [partialDeriv2]
  have hprod : partialDeriv2 i (fun y => dot3 (n y) (n y)) x =
      2 * dot3 (n x) (partialDeriv2Vec i n x) := by
    unfold dot3 partialDeriv2Vec
    rw [partialDeriv2_sum Finset.univ (fun a _ => (hdiff a).fun_mul (hdiff a)) i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv2_mul (hdiff a) (hdiff a) i]; ring
  linarith

/-! ## Section 2: 2D O(3) Sigma-Model Densities and Pointwise/Integral Bogomolny Bounds -/

/-- 2D `O(3)` nonlinear sigma-model energy density `ε(n)(x) = (1/2) (‖∂₀ n(x)‖² + ‖∂₁ n(x)‖²)`. -/
def sigmaEnergyDensity (n : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (normSq3 (partialDeriv2Vec 0 n x) + normSq3 (partialDeriv2Vec 1 n x))
/-- 2D `O(3)` topological degree (`π₂(S²)`) density `q(n)(x) = (1 / 4π) n(x) · (∂₀ n(x) × ∂₁ n(x))`. -/
def sigmaTopDensity (n : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * dot3 (n x) (cross3 (partialDeriv2Vec 0 n x) (partialDeriv2Vec 1 n x))
/-- Second-order 2D `O(3)` nonlinear sigma-model Euler-Lagrange residual
`∂₀² n + ∂₁² n + (‖∂₀ n‖² + ‖∂₁ n‖²) n`. -/
def sigmaEOM (n : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  partialDeriv2Vec 0 (partialDeriv2Vec 0 n) x + partialDeriv2Vec 1 (partialDeriv2Vec 1 n) x +
    (normSq3 (partialDeriv2Vec 0 n x) + normSq3 (partialDeriv2Vec 1 n x)) • n x

/-- Signed pointwise Bogomolny identity on `T_u S²` for `s ∈ {-1, +1}`:
`(1/2)(‖v₀‖² + ‖v₁‖²) - s (u · (v₀ × v₁)) = (1/2) ‖v₁ - s (u × v₀)‖²`. -/
theorem belavin_polyakov_bogomolny_signed {u v₀ v₁ : Fin 3 → ℝ} {s : ℝ}
    (hu : dot3 u u = 1) (hv0 : dot3 u v₀ = 0) (hs : s ^ 2 = 1) :
    (1 / 2 : ℝ) * (normSq3 v₀ + normSq3 v₁) - s * dot3 u (cross3 v₀ v₁) =
      (1 / 2 : ℝ) * normSq3 (v₁ - s • cross3 u v₀) := by
  have hlag := normSq3_cross3_of_unit_ortho hu hv0
  have hcyc : dot3 v₁ (cross3 u v₀) = dot3 u (cross3 v₀ v₁) := dot3_cross3_cyclic v₁ u v₀
  have hexp : normSq3 (v₁ - s • cross3 u v₀) =
      normSq3 v₁ - 2 * s * dot3 v₁ (cross3 u v₀) + s ^ 2 * normSq3 (cross3 u v₀) := by
    simp [normSq3, dot3, Fin.sum_univ_three]; ring
  rw [hexp, hlag, hcyc, hs]; ring

/-- Equivalent signed form in terms of `v₀ + s (u × v₁)`. -/
theorem belavin_polyakov_bogomolny_signed_alt {u v₀ v₁ : Fin 3 → ℝ} {s : ℝ}
    (hu : dot3 u u = 1) (hv1 : dot3 u v₁ = 0) (hs : s ^ 2 = 1) :
    (1 / 2 : ℝ) * (normSq3 v₀ + normSq3 v₁) - s * dot3 u (cross3 v₀ v₁) =
      (1 / 2 : ℝ) * normSq3 (v₀ + s • cross3 u v₁) := by
  have hlag := normSq3_cross3_of_unit_ortho hu hv1
  have hcyc : dot3 v₀ (cross3 u v₁) = -dot3 u (cross3 v₀ v₁) := by
    simp [dot3, cross3, Fin.sum_univ_three]; ring
  have hexp : normSq3 (v₀ + s • cross3 u v₁) =
      normSq3 v₀ + 2 * s * dot3 v₀ (cross3 u v₁) + s ^ 2 * normSq3 (cross3 u v₁) := by
    simp [normSq3, dot3, Fin.sum_univ_three]; ring
  rw [hexp, hlag, hcyc, hs]; ring

/-- Exact pointwise Bogomolny identity and nonnegativity on `T_u S²`:
`(1/2)(‖v₀‖² + ‖v₁‖²) - |u · (v₀ × v₁)| ≥ 0`, with exact excess equal to
`(1/2) ‖v₁ ∓ (u × v₀)‖²` (equivalently `(1/2) ‖v₀ ± (u × v₁)‖²`). -/
theorem belavin_polyakov_bogomolny_pointwise {u v₀ v₁ : Fin 3 → ℝ}
    (hu : dot3 u u = 1) (hv0 : dot3 u v₀ = 0) (hv1 : dot3 u v₁ = 0) :
    (1 / 2 : ℝ) * (normSq3 v₀ + normSq3 v₁) - |dot3 u (cross3 v₀ v₁)| =
      (1 / 2 : ℝ) * (if 0 ≤ dot3 u (cross3 v₀ v₁) then normSq3 (v₁ - cross3 u v₀)
        else normSq3 (v₁ + cross3 u v₀)) ∧
    (1 / 2 : ℝ) * (normSq3 v₀ + normSq3 v₁) - |dot3 u (cross3 v₀ v₁)| =
      (1 / 2 : ℝ) * (if 0 ≤ dot3 u (cross3 v₀ v₁) then normSq3 (v₀ + cross3 u v₁)
        else normSq3 (v₀ - cross3 u v₁)) ∧
    |dot3 u (cross3 v₀ v₁)| ≤ (1 / 2 : ℝ) * (normSq3 v₀ + normSq3 v₁) := by
  by_cases h : 0 ≤ dot3 u (cross3 v₀ v₁)
  · have h1 := belavin_polyakov_bogomolny_signed (v₁ := v₁) (s := 1) hu hv0 (by norm_num)
    have h2 := belavin_polyakov_bogomolny_signed_alt (v₀ := v₀) (s := 1) hu hv1 (by norm_num)
    simp only [one_mul, one_smul] at h1 h2; rw [abs_of_nonneg h, if_pos h, if_pos h]
    exact ⟨h1, h2, by linarith [normSq3_nonneg (v₁ - cross3 u v₀)]⟩
  · have h1 := belavin_polyakov_bogomolny_signed (v₁ := v₁) (s := -1) hu hv0 (by norm_num)
    have h2 := belavin_polyakov_bogomolny_signed_alt (v₀ := v₀) (s := -1) hu hv1 (by norm_num)
    rw [show v₁ - (-1 : ℝ) • cross3 u v₀ = v₁ + cross3 u v₀ by funext a; simp [sub_eq_add_neg]] at h1
    rw [show v₀ + (-1 : ℝ) • cross3 u v₁ = v₀ - cross3 u v₁ by funext a; simp [sub_eq_add_neg]] at h2
    rw [abs_of_neg (lt_of_not_ge h), if_neg h, if_neg h]
    exact ⟨by linarith, by linarith, by linarith [normSq3_nonneg (v₁ + cross3 u v₀)]⟩

/-- Exact saturation characterization of the pointwise Bogomolny bound:
equality holds iff `v₁ = +(u × v₀)` or `v₁ = -(u × v₀)`
(equivalently `v₀ = -(u × v₁)` or `v₀ = +(u × v₁)`). -/
theorem belavin_polyakov_bogomolny_eq_iff {u v₀ v₁ : Fin 3 → ℝ}
    (hu : dot3 u u = 1) (hv0 : dot3 u v₀ = 0) (hv1 : dot3 u v₁ = 0) :
    (1 / 2 : ℝ) * (normSq3 v₀ + normSq3 v₁) = |dot3 u (cross3 v₀ v₁)| ↔
      (v₁ = cross3 u v₀ ∨ v₁ = -cross3 u v₀) := by
  have hpt := (belavin_polyakov_bogomolny_pointwise hu hv0 hv1).1
  constructor
  · intro heq
    have hzero : (if 0 ≤ dot3 u (cross3 v₀ v₁) then normSq3 (v₁ - cross3 u v₀)
        else normSq3 (v₁ + cross3 u v₀)) = 0 := by linarith
    by_cases h : 0 ≤ dot3 u (cross3 v₀ v₁)
    · rw [if_pos h, normSq3_eq_zero_iff, sub_eq_zero] at hzero; exact Or.inl hzero
    · rw [if_neg h, normSq3_eq_zero_iff, add_eq_zero_iff_eq_neg] at hzero; exact Or.inr hzero
  · rintro (rfl | rfl)
    · have h1 := belavin_polyakov_bogomolny_signed (v₁ := cross3 u v₀) (s := 1) hu hv0 (by norm_num)
      simp only [one_mul, one_smul, sub_self, normSq3_zero, mul_zero] at h1
      rw [abs_of_nonneg (by linarith [normSq3_nonneg v₀, normSq3_nonneg (cross3 u v₀)])]; linarith
    · have h1 := belavin_polyakov_bogomolny_signed (v₁ := -cross3 u v₀) (s := -1) hu hv0 (by norm_num)
      rw [show -cross3 u v₀ - (-1 : ℝ) • cross3 u v₀ = 0 by funext a; simp, normSq3_zero, mul_zero] at h1
      rw [abs_of_nonpos (by linarith [normSq3_nonneg v₀, normSq3_nonneg (-cross3 u v₀)])]; linarith

/-- Field-level pointwise Bogomolny bound `4π |q(n)(x)| ≤ ε(n)(x)` for any differentiable
`S²`-valued map on `ℝ²`. -/
theorem sigmaEnergyDensity_ge_bogomolny {n : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x : Fin 2 → ℝ}
    (hdiff : ∀ a, DifferentiableAt ℝ (fun y => n y a) x)
    (hunit : ∀ᶠ y in 𝓝 x, dot3 (n y) (n y) = 1) :
    4 * Real.pi * |sigmaTopDensity n x| ≤ sigmaEnergyDensity n x := by
  have hpt := (belavin_polyakov_bogomolny_pointwise hunit.self_of_nhds
    (dot3_self_partialDeriv2Vec_eq_zero hdiff hunit 0)
    (dot3_self_partialDeriv2Vec_eq_zero hdiff hunit 1)).2.2
  have hpi : 0 < 4 * Real.pi := by positivity
  unfold sigmaTopDensity sigmaEnergyDensity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi), ← mul_assoc, mul_one_div_cancel hpi.ne', one_mul]
  exact hpt

/-- 2D Lebesgue-integral Bogomolny bound `4π |∫ q(n)| ≤ ∫ ε(n)` for any everywhere
differentiable `S²`-valued map on `ℝ²` with integrable energy and topological densities. -/
theorem belavin_polyakov_bogomolny_integral {n : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hdiff : ∀ x a, DifferentiableAt ℝ (fun y => n y a) x)
    (hunit : ∀ x, dot3 (n x) (n x) = 1)
    (hE : Integrable (sigmaEnergyDensity n))
    (hQ : Integrable (sigmaTopDensity n)) :
    4 * Real.pi * |∫ x : Fin 2 → ℝ, sigmaTopDensity n x| ≤
      ∫ x : Fin 2 → ℝ, sigmaEnergyDensity n x := by
  calc 4 * Real.pi * |∫ x : Fin 2 → ℝ, sigmaTopDensity n x|
      ≤ 4 * Real.pi * ∫ x : Fin 2 → ℝ, |sigmaTopDensity n x| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    _ = ∫ x : Fin 2 → ℝ, 4 * Real.pi * |sigmaTopDensity n x| :=
        (integral_const_mul (4 * Real.pi) (fun x => |sigmaTopDensity n x|)).symm
    _ ≤ ∫ x : Fin 2 → ℝ, sigmaEnergyDensity n x :=
        integral_mono (hQ.abs.const_mul (4 * Real.pi)) hE fun x =>
          sigmaEnergyDensity_ge_bogomolny (hdiff x) (Filter.Eventually.of_forall hunit)

/-- Strict non-BPS sanity check: `u = e₂`, `v₀ = e₀`, `v₁ = 0` gives
`E = 1/2 > 0 = |u · (v₀ × v₁)|`. -/
theorem belavin_polyakov_strict_nonBPS_witness :
    let u : Fin 3 → ℝ := ![0, 0, 1]
    let v₀ : Fin 3 → ℝ := ![1, 0, 0]
    let v₁ : Fin 3 → ℝ := ![0, 0, 0]
    dot3 u u = 1 ∧ dot3 u v₀ = 0 ∧ dot3 u v₁ = 0 ∧
      |dot3 u (cross3 v₀ v₁)| < (1 / 2 : ℝ) * (normSq3 v₀ + normSq3 v₁) := by
  simp [dot3, normSq3, cross3, Fin.sum_univ_three]

/-! ## Section 3: Orientation-Preserving Stereographic Projection and Cauchy-Riemann Bridge -/

/-- Orientation-preserving inverse stereographic projection `ℂ → S² ⊂ ℝ³`
(projection from the south pole `(0, 0, -1)`, mapping `0 ↦ (0, 0, 1)`):
`stereoInv w = (2 Re w / (1 + |w|²), 2 Im w / (1 + |w|²), (1 - |w|²) / (1 + |w|²))`. -/
def stereoInv (w : ℂ) : Fin 3 → ℝ :=
  ![2 * w.re / (1 + Complex.normSq w),
    2 * w.im / (1 + Complex.normSq w),
    (1 - Complex.normSq w) / (1 + Complex.normSq w)]

lemma one_add_normSq_pos (w : ℂ) : 0 < 1 + Complex.normSq w :=
  add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg w)

lemma stereoInv_unit (w : ℂ) : dot3 (stereoInv w) (stereoInv w) = 1 := by
  have hD : 1 + Complex.normSq w ≠ 0 := (one_add_normSq_pos w).ne'
  simp only [dot3, stereoInv, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, Complex.normSq_apply]
  field_simp [hD]; ring

lemma contDiff_stereoInv_comp {w : (Fin 2 → ℝ) → ℂ} {m : WithTop ℕ∞}
    (hw : ContDiff ℝ m w) (a : Fin 3) :
    ContDiff ℝ m (fun y => stereoInv (w y) a) := by
  have hre : ContDiff ℝ m (fun y => (w y).re) := Complex.reCLM.contDiff.comp hw
  have him : ContDiff ℝ m (fun y => (w y).im) := Complex.imCLM.contDiff.comp hw
  have hnsq : ContDiff ℝ m (fun y => Complex.normSq (w y)) := by
    have heq : (fun y => Complex.normSq (w y)) = fun y => (w y).re * (w y).re + (w y).im * (w y).im :=
      funext fun y => Complex.normSq_apply (w y)
    rw [heq]; exact (hre.mul hre).add (him.mul him)
  have hden : ContDiff ℝ m (fun y => 1 + Complex.normSq (w y)) := contDiff_const.add hnsq
  have hne : ∀ y, 1 + Complex.normSq (w y) ≠ 0 := fun y => (one_add_normSq_pos (w y)).ne'
  fin_cases a
  · exact (contDiff_const.mul hre).div hden hne
  · exact (contDiff_const.mul him).div hden hne
  · exact (contDiff_const.sub hnsq).div hden hne

/-- Wirtinger holomorphic derivative `∂_z w = (1/2) (∂₀ w - i ∂₁ w)`. -/
def wirtingerZ (w : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (1 / 2 : ℂ) * (partialDeriv2C 0 w x - Complex.I * partialDeriv2C 1 w x)

/-- Wirtinger anti-holomorphic derivative `∂_z̄ w = (1/2) (∂₀ w + i ∂₁ w)`. -/
def wirtingerZBar (w : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (1 / 2 : ℂ) * (partialDeriv2C 0 w x + Complex.I * partialDeriv2C 1 w x)

private lemma partialDeriv2Vec_stereoInv_comp {w : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hw : DifferentiableAt ℝ w x) (i : Fin 2) :
    let u := (w x).re
    let v := (w x).im
    let du := (partialDeriv2C i w x).re
    let dv := (partialDeriv2C i w x).im
    let D := 1 + Complex.normSq (w x)
    partialDeriv2Vec i (fun y => stereoInv (w y)) x =
      ![(2 * (1 - u ^ 2 + v ^ 2) * du - 4 * u * v * dv) / D ^ 2,
        (-4 * u * v * du + 2 * (1 + u ^ 2 - v ^ 2) * dv) / D ^ 2,
        (-4 * u * du - 4 * v * dv) / D ^ 2] := by
  have hre : DifferentiableAt ℝ (fun y => (w y).re) x := Complex.reCLM.differentiableAt.comp x hw
  have him : DifferentiableAt ℝ (fun y => (w y).im) x := Complex.imCLM.differentiableAt.comp x hw
  have hline_re : HasDerivAt (fun t => (w (Function.update x i t)).re) (partialDeriv2C i w x).re (x i) := by
    simpa [partialDeriv2C, partialDeriv2_eq_fderiv hre i] using hasDerivAt_update2_comp hre.hasFDerivAt i
  have hline_im : HasDerivAt (fun t => (w (Function.update x i t)).im) (partialDeriv2C i w x).im (x i) := by
    simpa [partialDeriv2C, partialDeriv2_eq_fderiv him i] using hasDerivAt_update2_comp him.hasFDerivAt i
  have hline_nsq : HasDerivAt (fun t => Complex.normSq (w (Function.update x i t)))
      (2 * (w x).re * (partialDeriv2C i w x).re + 2 * (w x).im * (partialDeriv2C i w x).im) (x i) := by
    rw [show (fun t => Complex.normSq (w (Function.update x i t))) =
        fun t => (w (Function.update x i t)).re * (w (Function.update x i t)).re +
          (w (Function.update x i t)).im * (w (Function.update x i t)).im from funext fun _ => Complex.normSq_apply _]
    exact ((hline_re.mul hline_re).add (hline_im.mul hline_im)).congr_deriv
      (by simp only [Function.update_eq_self]; ring)
  have hline_D := hline_nsq.const_add 1
  have hD : 1 + Complex.normSq (w (Function.update x i (x i))) ≠ 0 := by
    rw [Function.update_eq_self]; exact (one_add_normSq_pos (w x)).ne'
  have hdiv : ∀ {f : ℝ → ℝ} {f' : ℝ} (_ : HasDerivAt f f' (x i)),
      deriv (fun t => f t / (1 + Complex.normSq (w (Function.update x i t)))) (x i) =
        (f' * (1 + Complex.normSq (w x)) - f (x i) *
          (2 * (w x).re * (partialDeriv2C i w x).re + 2 * (w x).im * (partialDeriv2C i w x).im)) /
          (1 + Complex.normSq (w x)) ^ 2 := fun {f _} hf => by
    have hd := (hf.div hline_D hD).deriv
    change deriv (fun t => f t / (1 + Complex.normSq (w (Function.update x i t)))) (x i) = _ at hd
    rw [hd, Function.update_eq_self]
  funext a; fin_cases a
  · change deriv (fun t => (2 * (w (Function.update x i t)).re) / _) (x i) =
      (2 * (1 - (w x).re ^ 2 + (w x).im ^ 2) * (partialDeriv2C i w x).re -
        4 * (w x).re * (w x).im * (partialDeriv2C i w x).im) / (1 + Complex.normSq (w x)) ^ 2
    rw [hdiv (hline_re.const_mul 2), Function.update_eq_self]; simp only [Complex.normSq_apply]; ring
  · change deriv (fun t => (2 * (w (Function.update x i t)).im) / _) (x i) =
      (-4 * (w x).re * (w x).im * (partialDeriv2C i w x).re +
        2 * (1 + (w x).re ^ 2 - (w x).im ^ 2) * (partialDeriv2C i w x).im) / (1 + Complex.normSq (w x)) ^ 2
    rw [hdiv (hline_im.const_mul 2), Function.update_eq_self]; simp only [Complex.normSq_apply]; ring
  · change deriv (fun t => (1 - Complex.normSq (w (Function.update x i t))) / _) (x i) =
      (-4 * (w x).re * (partialDeriv2C i w x).re - 4 * (w x).im * (partialDeriv2C i w x).im) /
        (1 + Complex.normSq (w x)) ^ 2
    rw [hdiv (hline_nsq.const_sub 1), Function.update_eq_self]; simp only [Complex.normSq_apply]; ring

/-- Closed-form pullback of the 2D `O(3)` energy density under stereographic projection:
`ε(stereoInv ∘ w) = 2 (‖∂₀ w‖² + ‖∂₁ w‖²) / (1 + ‖w‖²)² = 4 (‖∂_z w‖² + ‖∂_z̄ w‖²) / (1 + ‖w‖²)²`. -/
theorem sigmaEnergyDensity_stereoInv_comp {w : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hw : DifferentiableAt ℝ w x) :
    sigmaEnergyDensity (fun y => stereoInv (w y)) x =
      2 * (‖partialDeriv2C 0 w x‖ ^ 2 + ‖partialDeriv2C 1 w x‖ ^ 2) / (1 + ‖w x‖ ^ 2) ^ 2 ∧
    sigmaEnergyDensity (fun y => stereoInv (w y)) x =
      4 * (‖wirtingerZ w x‖ ^ 2 + ‖wirtingerZBar w x‖ ^ 2) / (1 + ‖w x‖ ^ 2) ^ 2 := by
  have hD : 1 + Complex.normSq (w x) ≠ 0 := (one_add_normSq_pos (w x)).ne'
  have hE1 : sigmaEnergyDensity (fun y => stereoInv (w y)) x =
      2 * (Complex.normSq (partialDeriv2C 0 w x) + Complex.normSq (partialDeriv2C 1 w x)) /
        (1 + Complex.normSq (w x)) ^ 2 := by
    unfold sigmaEnergyDensity
    rw [partialDeriv2Vec_stereoInv_comp hw 0, partialDeriv2Vec_stereoInv_comp hw 1]
    simp only [normSq3, dot3, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, Complex.normSq_apply]
    field_simp [hD]; ring
  have hE2 : Complex.normSq (partialDeriv2C 0 w x) + Complex.normSq (partialDeriv2C 1 w x) =
      2 * (Complex.normSq (wirtingerZ w x) + Complex.normSq (wirtingerZBar w x)) := by
    simp [wirtingerZ, wirtingerZBar, Complex.normSq_apply]; ring
  refine ⟨by simpa [Complex.normSq_eq_norm_sq] using hE1, ?_⟩
  rw [hE1, hE2]; simp only [Complex.normSq_eq_norm_sq]; ring

/-- Closed-form pullback of the topological density numerator under stereographic projection:
`n · (∂₀ n × ∂₁ n) = 4 (‖∂_z w‖² - ‖∂_z̄ w‖²) / (1 + ‖w‖²)²`. -/
theorem dot3_cross3_stereoInv_comp {w : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hw : DifferentiableAt ℝ w x) :
    dot3 (stereoInv (w x))
      (cross3 (partialDeriv2Vec 0 (fun y => stereoInv (w y)) x)
        (partialDeriv2Vec 1 (fun y => stereoInv (w y)) x)) =
      4 * (‖wirtingerZ w x‖ ^ 2 - ‖wirtingerZBar w x‖ ^ 2) / (1 + ‖w x‖ ^ 2) ^ 2 := by
  have hD : 1 + Complex.normSq (w x) ≠ 0 := (one_add_normSq_pos (w x)).ne'
  rw [partialDeriv2Vec_stereoInv_comp hw 0, partialDeriv2Vec_stereoInv_comp hw 1]
  simp only [← Complex.normSq_eq_norm_sq, stereoInv, dot3, cross3, wirtingerZ, wirtingerZBar,
    Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im]
  field_simp [hD]; ring

/-- Signed equivalence between Belavin-Polyakov (anti-)self-duality `∂₁ n = s (n × ∂₀ n)`
(`s² = 1`) of `n = stereoInv ∘ w` and `∂₁ w = s I ∂₀ w`. -/
theorem stereoInv_signed_selfDual_iff {w : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ} {s : ℝ}
    (hw : DifferentiableAt ℝ w x) (hs : s ^ 2 = 1) :
    partialDeriv2Vec 1 (fun y => stereoInv (w y)) x =
        s • cross3 (stereoInv (w x)) (partialDeriv2Vec 0 (fun y => stereoInv (w y)) x) ↔
      partialDeriv2C 1 w x = (s : ℂ) * (Complex.I * partialDeriv2C 0 w x) := by
  have hD : 1 + Complex.normSq (w x) ≠ 0 := (one_add_normSq_pos (w x)).ne'
  have hnorm : normSq3 (partialDeriv2Vec 1 (fun y => stereoInv (w y)) x -
      s • cross3 (stereoInv (w x)) (partialDeriv2Vec 0 (fun y => stereoInv (w y)) x)) =
      4 * Complex.normSq (partialDeriv2C 1 w x - (s : ℂ) * (Complex.I * partialDeriv2C 0 w x)) /
        (1 + Complex.normSq (w x)) ^ 2 := by
    rw [partialDeriv2Vec_stereoInv_comp hw 0, partialDeriv2Vec_stereoInv_comp hw 1]
    simp only [stereoInv, normSq3, dot3, cross3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hD]
    have hs2 : s ^ 2 = 1 := hs
    nlinarith [sq_nonneg (s ^ 2 - 1), hs2]
  rw [← sub_eq_zero, ← normSq3_eq_zero_iff, hnorm, div_eq_zero_iff]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    hD, or_false, Complex.normSq_eq_zero, sub_eq_zero]

/-- Exact equivalence between self-duality `∂₁ n = +(n × ∂₀ n)` of `n = stereoInv ∘ w`
and the holomorphic Cauchy-Riemann equation `∂₁ w = I * ∂₀ w`. -/
theorem stereoInv_selfDual_iff_cauchyRiemann {w : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hw : DifferentiableAt ℝ w x) :
    partialDeriv2Vec 1 (fun y => stereoInv (w y)) x =
        cross3 (stereoInv (w x)) (partialDeriv2Vec 0 (fun y => stereoInv (w y)) x) ↔
      partialDeriv2C 1 w x = Complex.I * partialDeriv2C 0 w x := by
  simpa using stereoInv_signed_selfDual_iff (s := 1) hw (by norm_num)

/-- Exact equivalence between anti-self-duality `∂₁ n = -(n × ∂₀ n)` of `n = stereoInv ∘ w`
and the anti-holomorphic Cauchy-Riemann equation `∂₁ w = -I * ∂₀ w`. -/
theorem stereoInv_antiSelfDual_iff_antiCauchyRiemann {w : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hw : DifferentiableAt ℝ w x) :
    partialDeriv2Vec 1 (fun y => stereoInv (w y)) x =
        -cross3 (stereoInv (w x)) (partialDeriv2Vec 0 (fun y => stereoInv (w y)) x) ↔
      partialDeriv2C 1 w x = -(Complex.I * partialDeriv2C 0 w x) := by
  simpa using stereoInv_signed_selfDual_iff (s := -1) hw (by norm_num)

/-! ## Section 4: First-Order Self-Duality Implies Second-Order Nonlinear Sigma-Model EOM -/

private lemma partialDeriv2Vec_cross3 {u v : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x : Fin 2 → ℝ}
    (hu : ∀ a, DifferentiableAt ℝ (fun y => u y a) x)
    (hv : ∀ a, DifferentiableAt ℝ (fun y => v y a) x) (i : Fin 2) :
    partialDeriv2Vec i (fun y => cross3 (u y) (v y)) x =
      cross3 (partialDeriv2Vec i u x) (v x) + cross3 (u x) (partialDeriv2Vec i v x) := by
  funext a; fin_cases a <;>
    (change partialDeriv2 i (fun y => u y _ * v y _ - u y _ * v y _) x = _
     rw [partialDeriv2_sub ((hu _).fun_mul (hv _)) ((hu _).fun_mul (hv _)) i,
       partialDeriv2_mul (hu _) (hv _) i, partialDeriv2_mul (hu _) (hv _) i]
     simp [partialDeriv2Vec, cross3]; ring)

private lemma diff_cross3_comp {u v : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x : Fin 2 → ℝ}
    (hu : ∀ a, DifferentiableAt ℝ (fun y => u y a) x)
    (hv : ∀ a, DifferentiableAt ℝ (fun y => v y a) x) (a : Fin 3) :
    DifferentiableAt ℝ (fun y => cross3 (u y) (v y) a) x := by
  fin_cases a
  · exact ((hu 1).fun_mul (hv 2)).sub ((hu 2).fun_mul (hv 1))
  · exact ((hu 2).fun_mul (hv 0)).sub ((hu 0).fun_mul (hv 2))
  · exact ((hu 0).fun_mul (hv 1)).sub ((hu 1).fun_mul (hv 0))

/-- Any `C²` unit-sphere map `n : ℝ² → S²` satisfying the first-order Belavin-Polyakov
(anti-)self-duality equation `∂₁ n = s (n × ∂₀ n)` (`s² = 1`) in a neighborhood of `x`
automatically satisfies the second-order nonlinear sigma-model Euler-Lagrange PDE
`∂₀² n + ∂₁² n + (‖∂₀ n‖² + ‖∂₁ n‖²) n = 0` at `x`. -/
theorem bogomolny_implies_sigmaEOM {n : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {x : Fin 2 → ℝ} {s : ℝ}
    (hs : s ^ 2 = 1)
    (hcd : ∀ a, ContDiffAt ℝ 2 (fun y => n y a) x)
    (hunit : ∀ᶠ y in 𝓝 x, dot3 (n y) (n y) = 1)
    (hsd : ∀ᶠ y in 𝓝 x, partialDeriv2Vec 1 n y = s • cross3 (n y) (partialDeriv2Vec 0 n y)) :
    sigmaEOM n x = 0 := by
  have hdiff : ∀ a, DifferentiableAt ℝ (fun y => n y a) x := fun a => (hcd a).differentiableAt (by norm_num)
  have hdiff_d0 : ∀ a, DifferentiableAt ℝ (fun y => partialDeriv2Vec 0 n y a) x :=
    fun a => partialDeriv2_differentiableAt_of_contDiffAt (hcd a) 0
  have hdiff_d1 : ∀ a, DifferentiableAt ℝ (fun y => partialDeriv2Vec 1 n y a) x :=
    fun a => partialDeriv2_differentiableAt_of_contDiffAt (hcd a) 1
  have hsd_alt : ∀ᶠ y in 𝓝 x, partialDeriv2Vec 0 n y = (-s) • cross3 (n y) (partialDeriv2Vec 1 n y) := by
    filter_upwards [(hcd 0).eventually (by simp), (hcd 1).eventually (by simp),
      (hcd 2).eventually (by simp), hunit.eventually_nhds, hsd] with y h0 h1 h2 hyu hysd
    have hydiff : ∀ a, DifferentiableAt ℝ (fun z => n z a) y := fun a => by
      fin_cases a <;> exact DifferentiableAt.congr_of_eventuallyEq
        ((by assumption : ContDiffAt ℝ 2 _ y).differentiableAt (by norm_num)) EventuallyEq.rfl
    exact (selfDual_vec_iff_alt hyu.self_of_nhds
      (dot3_self_partialDeriv2Vec_eq_zero hydiff hyu 0)
      (dot3_self_partialDeriv2Vec_eq_zero hydiff hyu 1) hs).mp hysd
  have hdiff_step : ∀ (i j : Fin 2) (c : ℝ)
      (hdj : ∀ a, DifferentiableAt ℝ (fun y => partialDeriv2Vec j n y a) x)
      (heq : ∀ᶠ y in 𝓝 x, partialDeriv2Vec i n y = c • cross3 (n y) (partialDeriv2Vec j n y)),
      partialDeriv2Vec i (partialDeriv2Vec i n) x =
        c • (cross3 (partialDeriv2Vec i n x) (partialDeriv2Vec j n x) +
          cross3 (n x) (partialDeriv2Vec i (partialDeriv2Vec j n) x)) := fun i j c hdj heq => by
    funext a
    have hcongr : (fun y => partialDeriv2Vec i n y a) =ᶠ[𝓝 x]
        fun y => c * cross3 (n y) (partialDeriv2Vec j n y) a := by
      filter_upwards [heq] with y hy; simp [hy]
    change partialDeriv2 i (fun y => partialDeriv2Vec i n y a) x = _
    rw [partialDeriv2_congr_of_eventuallyEq hcongr i, partialDeriv2_const_mul c (diff_cross3_comp hdiff hdj a) i]
    simpa [partialDeriv2Vec] using congrArg (c * ·) (congrFun (partialDeriv2Vec_cross3 hdiff hdj i) a)
  have hd11 := hdiff_step 1 0 s hdiff_d0 hsd
  have hd00 := hdiff_step 0 1 (-s) hdiff_d1 hsd_alt
  have hcomm : partialDeriv2Vec 1 (partialDeriv2Vec 0 n) x = partialDeriv2Vec 0 (partialDeriv2Vec 1 n) x := by
    funext a; exact partialDeriv2_comm_of_contDiffAt (hcd a) 1 0
  have hv0 := dot3_self_partialDeriv2Vec_eq_zero hdiff hunit 0
  have hsdx := hsd.self_of_nhds
  have hnorm1 : normSq3 (partialDeriv2Vec 1 n x) = normSq3 (partialDeriv2Vec 0 n x) := by
    rw [hsdx, show normSq3 (s • cross3 (n x) (partialDeriv2Vec 0 n x)) =
        s ^ 2 * normSq3 (cross3 (n x) (partialDeriv2Vec 0 n x)) by simp [normSq3, dot3, Fin.sum_univ_three]; ring,
      hs, one_mul, normSq3_cross3_of_unit_ortho hunit.self_of_nhds hv0]
  have hcross01 : cross3 (partialDeriv2Vec 0 n x) (partialDeriv2Vec 1 n x) =
      (s * normSq3 (partialDeriv2Vec 0 n x)) • n x := by
    rw [hsdx, cross3_smul_right, cross3_cross3,
      show dot3 (partialDeriv2Vec 0 n x) (n x) = 0 by unfold dot3 at hv0 ⊢; simp [Fin.sum_univ_three] at hv0 ⊢; linarith]
    funext a; simp [normSq3, smul_eq_mul]; ring
  unfold sigmaEOM
  rw [hd00, hd11, hcomm, cross3_skew (partialDeriv2Vec 0 n x) (partialDeriv2Vec 1 n x), hcross01, hnorm1]
  funext a; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
  have hcalc : (-s) * (s * normSq3 (partialDeriv2Vec 0 n x) * n x a +
        cross3 (n x) (partialDeriv2Vec 0 (partialDeriv2Vec 1 n) x) a) +
      s * (-(s * normSq3 (partialDeriv2Vec 0 n x) * n x a) +
        cross3 (n x) (partialDeriv2Vec 0 (partialDeriv2Vec 1 n) x) a) +
      (normSq3 (partialDeriv2Vec 0 n x) + normSq3 (partialDeriv2Vec 0 n x)) * n x a =
      2 * (1 - s ^ 2) * normSq3 (partialDeriv2Vec 0 n x) * n x a := by ring
  rw [hcalc, hs]; ring

end EverythingIsALie.Gauge.BelavinPolyakov2D
