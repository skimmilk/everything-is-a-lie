/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.PSONTorus.SONAndPSONTorus4D

/-!
# 4D Fréchet Partial Derivatives and Continuous Matrix Calculus

This module provides the differential calculus primitives on `ℝ⁴ = Fin 4 → ℝ` for matrix-valued
fields over `[RCLike 𝕜]` (uniformly covering `ℂ` and `ℝ`):

1. Directional Fréchet partial derivative `partialDeriv4 f μ x = fderiv ℝ f x (Pi.single μ 1)`.
2. Continuous `ℝ`-bilinear/linear matrix operators (`matMulBL4`, `matTraceCLM4`, `matEntryCLM4`,
   `matAdjCLM4`) under the elementwise sup-norm (`Matrix.Norms.Elementwise`).
3. Sum, product, trace, matrix-inverse, and coordinate-shift rules, plus Schwarz symmetry of mixed
   second partial derivatives for `C²` maps.
4. Exact agreement with the entrywise `deriv` formulas `coordDeriv` (`THooftTorusBundle4D`) and
   `coordDerivReal` (`SOCartanConnection4D`).
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-- Directional partial derivative `∂_μ f(x) = Df(x)(e_μ)` for a map on `Fin 4 → ℝ`. -/
def partialDeriv4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 4 → ℝ) → E) (μ : Fin 4) (x : Fin 4 → ℝ) : E :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Matrix multiplication on `Matrix (Fin N) (Fin N) 𝕜` as a continuous `ℝ`-bilinear map. -/
def matMulBL4 (N : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun A B : Matrix (Fin N) (Fin N) 𝕜 => A * B)
      (fun A₁ A₂ B => Matrix.add_mul A₁ A₂ B)
      (fun r A B => by
        ext a b; simp [Matrix.mul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum, mul_assoc])
      (fun A B₁ B₂ => Matrix.mul_add A B₁ B₂)
      (fun r A B => by
        ext a b; simp [Matrix.mul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum,
          mul_left_comm]))
    (N : ℝ) (fun A B => by
      rw [Matrix.norm_le_iff (by positivity)]
      intro a b
      calc ‖(A * B) a b‖ = ‖∑ c : Fin N, A a c * B c b‖ := by simp [Matrix.mul_apply]
        _ ≤ ∑ c : Fin N, ‖A a c * B c b‖ := norm_sum_le _ _
        _ ≤ ∑ _c : Fin N, ‖A‖ * ‖B‖ := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [norm_mul]
            exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
              (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
        _ = (N : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc])

/-- Matrix trace on `Matrix (Fin N) (Fin N) 𝕜` as a continuous `ℝ`-linear map. -/
def matTraceCLM4 (N : ℕ) (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun A => A.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r A => by
        simp [Matrix.trace, Matrix.diag, RCLike.real_smul_eq_coe_mul, Finset.mul_sum] }
    (N : ℝ) (fun A => by
      calc ‖A.trace‖ = ‖∑ a : Fin N, A a a‖ := rfl
        _ ≤ ∑ a : Fin N, ‖A a a‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin N, ‖A‖ :=
            Finset.sum_le_sum fun a _ => Matrix.norm_entry_le_entrywise_sup_norm A
        _ = (N : ℝ) * ‖A‖ := by simp)

/-- Matrix entry evaluation `(i, j)` as a continuous `ℝ`-linear map. -/
def matEntryCLM4 (N : ℕ) (𝕜 : Type*) [RCLike 𝕜] (i j : Fin N) :
    Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by rw [one_mul]; exact Matrix.norm_entry_le_entrywise_sup_norm A)

/-- Matrix conjugate transpose on `Matrix (Fin N) (Fin N) ℂ` as a continuous `ℝ`-linear map. -/
def matAdjCLM4 (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => Aᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by
        ext a b; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
    1 (fun A => by
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg _)]
      intro a b
      simpa [Matrix.conjTranspose_apply] using
        Matrix.norm_entry_le_entrywise_sup_norm A (i := b) (j := a))

lemma partialDeriv4_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 4 → ℝ) → E} {df : (Fin 4 → ℝ) →L[ℝ] E} {x : Fin 4 → ℝ}
    (hf : HasFDerivAt f df x) (μ : Fin 4) :
    partialDeriv4 f μ x = df (Pi.single μ 1) := by
  rw [partialDeriv4, hf.fderiv]

lemma partialDeriv4_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv4 (fun _ : Fin 4 → ℝ => c) μ x = 0 := by
  simp [partialDeriv4]

lemma partialDeriv4_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    partialDeriv4 (fun y => f y + g y) μ x = partialDeriv4 f μ x + partialDeriv4 g μ x := by
  simpa [partialDeriv4] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] E => L (Pi.single μ 1)) (fderiv_fun_add hf hg)

lemma partialDeriv4_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    partialDeriv4 (fun y => f y - g y) μ x = partialDeriv4 f μ x - partialDeriv4 g μ x := by
  simpa [partialDeriv4] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] E => L (Pi.single μ 1)) (fderiv_fun_sub hf hg)

lemma partialDeriv4_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (μ : Fin 4) :
    partialDeriv4 (fun y => -f y) μ x = -partialDeriv4 f μ x := by
  simp [partialDeriv4]

lemma partialDeriv4_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (c : 𝕜) {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv4 (fun y => c • f y) μ x = c • partialDeriv4 f μ x := by
  have hL : HasFDerivAt (fun y => c • f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_smul c
  rw [partialDeriv4_of_hasFDerivAt hL μ]; rfl

lemma partialDeriv4_const_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜)
    {f : (Fin 4 → ℝ) → 𝕜} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv4 (fun y => c * f y) μ x = c * partialDeriv4 f μ x :=
  partialDeriv4_const_smul c hf μ

lemma partialDeriv4_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (μ : Fin 4) :
    partialDeriv4 (fun y => ∑ a ∈ s, f a y) μ x = ∑ a ∈ s, partialDeriv4 (f a) μ x := by
  have hF : HasFDerivAt (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [partialDeriv4_of_hasFDerivAt hF μ]; simp [partialDeriv4]

lemma hasFDerivAt_mat_mul4 {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {df dg : (Fin 4 → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y => f y * g y)
      (((matMulBL4 N 𝕜).isBoundedBilinearMap.deriv (f x, g x)).comp (df.prod dg)) x := by
  change HasFDerivAt
    ((fun p : Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin N) (Fin N) 𝕜 => matMulBL4 N 𝕜 p.1 p.2) ∘
      fun y => (f y, g y)) _ x
  exact ((matMulBL4 N 𝕜).isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)

lemma differentiableAt_mat_mul4 {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x :=
  (hasFDerivAt_mat_mul4 hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

lemma contDiff_mat_mul4 {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] {n : WithTop ℕ∞}
    {f g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y => f y * g y) := by
  change ContDiff ℝ n
    ((fun p : Matrix (Fin N) (Fin N) 𝕜 × Matrix (Fin N) (Fin N) 𝕜 => matMulBL4 N 𝕜 p.1 p.2) ∘
      fun y => (f y, g y))
  exact ((matMulBL4 N 𝕜).isBoundedBilinearMap.contDiff.of_le le_top).comp (hf.prodMk hg)

lemma partialDeriv4_mat_mul {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    partialDeriv4 (fun y => f y * g y) μ x =
      partialDeriv4 f μ x * g x + f x * partialDeriv4 g μ x := by
  rw [partialDeriv4_of_hasFDerivAt (hasFDerivAt_mat_mul4 hf.hasFDerivAt hg.hasFDerivAt) μ]
  change matMulBL4 N 𝕜 (f x) (partialDeriv4 g μ x) +
    matMulBL4 N 𝕜 (partialDeriv4 f μ x) (g x) = _
  exact add_comm _ _

lemma differentiableAt_mat_trace4 {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).trace) x :=
  ((matTraceCLM4 N 𝕜).hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt

lemma contDiff_mat_trace4 {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] {n : WithTop ℕ∞}
    {f : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun y => (f y).trace) :=
  (matTraceCLM4 N 𝕜).contDiff.comp hf

lemma partialDeriv4_mat_trace {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv4 (fun y => (f y).trace) μ x = (partialDeriv4 f μ x).trace := by
  have h : HasFDerivAt (fun y => (f y).trace) ((matTraceCLM4 N 𝕜).comp (fderiv ℝ f x)) x :=
    (matTraceCLM4 N 𝕜).hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv4_of_hasFDerivAt h μ]; rfl

lemma partialDeriv4_inv_right {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {g gInv : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hLR : ∀ y, g y * gInv y = 1) (hg : DifferentiableAt ℝ g x)
    (hgInv : DifferentiableAt ℝ gInv x) (μ : Fin 4) :
    partialDeriv4 gInv μ x = -gInv x * partialDeriv4 g μ x * gInv x := by
  have hRL : gInv x * g x = 1 := mul_eq_one_comm.mp (hLR x)
  have hzero : partialDeriv4 (fun y => g y * gInv y) μ x = 0 := by
    rw [show (fun y => g y * gInv y) = fun _ => (1 : Matrix (Fin N) (Fin N) 𝕜) from funext hLR]
    exact partialDeriv4_const _ μ x
  rw [partialDeriv4_mat_mul hg hgInv μ] at hzero
  have hmul := congrArg (fun M => gInv x * M) hzero
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hRL, Matrix.one_mul, Matrix.mul_zero] at hmul
  have heq : partialDeriv4 gInv μ x = -(gInv x * partialDeriv4 g μ x * gInv x) :=
    eq_neg_of_add_eq_zero_right hmul
  rw [heq, Matrix.neg_mul, Matrix.neg_mul]

/-- Differentiability of each first partial derivative of a `C²` map on `ℝ⁴`. -/
lemma differentiableAt_partialDeriv4_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (μ : Fin 4) :
    DifferentiableAt ℝ (partialDeriv4 f μ) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ E (Pi.single μ 1)).hasFDerivAt.comp x
    hfd.hasFDerivAt).differentiableAt

/-- Every first partial derivative of a `C²` map is `C¹`. -/
lemma contDiff_one_partialDeriv4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 4 → ℝ) → E} (hf : ContDiff ℝ 2 f) (μ : Fin 4) :
    ContDiff ℝ 1 (partialDeriv4 f μ) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ E (Pi.single μ 1)).contDiff.comp hfd

/-- Schwarz symmetry of mixed second partial derivatives for a `C²` map on `ℝ⁴`. -/
lemma partialDeriv4_comm_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hf : ContDiffAt ℝ 2 f x) (μ ν : Fin 4) :
    partialDeriv4 (partialDeriv4 f ν) μ x = partialDeriv4 (partialDeriv4 f μ) ν x := by
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp : ∀ ρ : Fin 4,
      HasFDerivAt (partialDeriv4 f ρ)
        ((ContinuousLinearMap.apply ℝ E (Pi.single ρ 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    fun ρ => by
      change HasFDerivAt ((fun L : (Fin 4 → ℝ) →L[ℝ] E => L (Pi.single ρ 1)) ∘ fderiv ℝ f) _ x
      exact (ContinuousLinearMap.apply ℝ E (Pi.single ρ 1)).hasFDerivAt.comp x hfd.hasFDerivAt
  rw [partialDeriv4_of_hasFDerivAt (hcomp ν) μ, partialDeriv4_of_hasFDerivAt (hcomp μ) ν]
  exact hsym (Pi.single μ 1) (Pi.single ν 1)

/-- Coordinate shifts `x ↦ x + e_τ` commute with `partialDeriv4`. -/
lemma partialDeriv4_shiftCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 4 → ℝ) → E) (τ μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv4 (fun y => f (shiftCoord y τ)) μ x = partialDeriv4 f μ (shiftCoord x τ) := by
  have hsh : ∀ y : Fin 4 → ℝ, shiftCoord y τ = y + Pi.single τ (1 : ℝ) := by
    intro y; ext ρ
    by_cases h : ρ = τ
    · subst h; simp [shiftCoord]
    · simp [shiftCoord, Function.update_of_ne h, Pi.single_eq_of_ne h]
  simp_rw [hsh]
  unfold partialDeriv4
  rw [fderiv_comp_add_right]

/-- Bridge between Fréchet partial derivative `partialDeriv4` and the entrywise `deriv` formula
`coordDeriv` for differentiable complex matrix fields. -/
lemma partialDeriv4_eq_coordDeriv {N : ℕ}
    {f : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv4 f μ x = coordDeriv f μ x := by
  ext i j
  unfold coordDeriv
  have hline : HasDerivAt (fun t : ℝ => Function.update x μ (x μ + t)) (Pi.single μ (1 : ℝ)) (0 : ℝ) := by
    have heq : (fun t : ℝ => Function.update x μ (x μ + t)) =
        fun t => x + t • Pi.single μ (1 : ℝ) := by
      funext t; ext ρ
      by_cases h : ρ = μ
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun t : ℝ => f (Function.update x μ (x μ + t)) i j)
      ((matEntryCLM4 N ℂ i j) (fderiv ℝ f x (Pi.single μ 1))) (0 : ℝ) := by
    have hfd : HasFDerivAt (fun y => f y i j) ((matEntryCLM4 N ℂ i j).comp (fderiv ℝ f x)) x :=
      (matEntryCLM4 N ℂ i j).hasFDerivAt.comp x hf.hasFDerivAt
    have hfd' : HasFDerivAt (fun y => f y i j) ((matEntryCLM4 N ℂ i j).comp (fderiv ℝ f x))
        (Function.update x μ (x μ + (0 : ℝ))) := by
      rwa [add_zero, Function.update_eq_self]
    exact hfd'.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.deriv.symm

/-- Bridge between Fréchet partial derivative `partialDeriv4` and `coordDerivReal` for
differentiable real matrix fields. -/
lemma partialDeriv4_eq_coordDerivReal {M : ℕ}
    {f : (Fin 4 → ℝ) → Matrix (Fin M) (Fin M) ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv4 f μ x = coordDerivReal f μ x := by
  ext i j
  unfold coordDerivReal
  have hline : HasDerivAt (fun t : ℝ => Function.update x μ (x μ + t)) (Pi.single μ (1 : ℝ)) (0 : ℝ) := by
    have heq : (fun t : ℝ => Function.update x μ (x μ + t)) =
        fun t => x + t • Pi.single μ (1 : ℝ) := by
      funext t; ext ρ
      by_cases h : ρ = μ
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun t : ℝ => f (Function.update x μ (x μ + t)) i j)
      ((matEntryCLM4 M ℝ i j) (fderiv ℝ f x (Pi.single μ 1))) (0 : ℝ) := by
    have hfd : HasFDerivAt (fun y => f y i j) ((matEntryCLM4 M ℝ i j).comp (fderiv ℝ f x)) x :=
      (matEntryCLM4 M ℝ i j).hasFDerivAt.comp x hf.hasFDerivAt
    have hfd' : HasFDerivAt (fun y => f y i j) ((matEntryCLM4 M ℝ i j).comp (fderiv ℝ f x))
        (Function.update x μ (x μ + (0 : ℝ))) := by
      rwa [add_zero, Function.update_eq_self]
    exact hfd'.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.deriv.symm

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
