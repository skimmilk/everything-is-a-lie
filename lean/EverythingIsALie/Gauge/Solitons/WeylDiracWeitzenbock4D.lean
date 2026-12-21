/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Matrix.Basic
import EverythingIsALie.Gauge.Solitons.BPSTInstanton4D

/-!
# 4D Euclidean Weyl Dirac Operators, Exact Weitzenböck Identity, and Self-Dual Cancellation

First-principles formalization of the 4D Euclidean chiral Weyl Dirac operators coupled to an
arbitrary `SU(2)` gauge connection `A_μ^a` on `Fin 4 → ℝ`:

1. Explicit `2×2` Pauli matrices `pauliMat`, anti-Hermitian `su(2)` generators `su2Gen`, and
   4D Euclidean quaternionic matrices `weylE` (`e_μ = (-i σ_a, I₂)`) and `weylEBar`
   (`ē_μ = (i σ_a, I₂)`), proving exact Clifford anticommutation, adjointness `e_μᴴ = ē_μ`,
   and the exact 't Hooft commutator bridges `ē_μ e_ν - ē_ν e_μ = 2 i η^a_{μν} σ_a` and
   `e_μ ē_ν - e_ν ē_μ = 2 i η̄^a_{μν} σ_a`.
2. Fundamental `SU(2)` doublet Weyl spinors `Fin 2 → Fin 2 → ℂ`, Hermitian inner product,
   covariant derivatives `D_μ = ∂_μ + A_μ`, exact curvature commutator `[D_μ, D_ν] = F_{μν}`,
   and chiral Weyl Dirac operators `D_A = ∑_μ e_μ D_μ` and `D_A† = -∑_μ ē_μ D_μ`.
3. Exact pointwise Weitzenböck–Lichnerowicz identities for `D_A† ∘ D_A` and `D_A ∘ D_A†`,
   exact cancellation of the spin-curvature term in `D_A ∘ D_A†` for any self-dual field
   (`F = ⋆F`) and in `D_A† ∘ D_A` for any anti-self-dual field (`F = -⋆F`).
4. Pointwise covariant Leibniz rule `∂_μ Re ⟨φ, χ⟩ = Re ⟨D_μ φ, χ⟩ + Re ⟨φ, D_μ χ⟩` and
   pointwise formal adjointness of `D_A` and `D_A†` modulo a total 4-divergence.
-/

noncomputable section

namespace EverythingIsALie.Gauge.WeylDirac4D

open scoped BigOperators Matrix
open Real EverythingIsALie.Gauge.BPSTInstanton4D

/-! ## Section 1: 4D Euclidean Pauli / Quaternionic Matrices and 't Hooft Bridges -/

/-- `2×2` complex matrices. -/
abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

/-- Standard Hermitian Pauli matrices `σ_1, σ_2, σ_3` and anti-Hermitian `su(2)` generators `T_a = (-i/2) σ_a`. -/
def pauliMat : Fin 3 → Mat2C
  | 0 => !![0, 1; 1, 0] | 1 => !![0, -Complex.I; Complex.I, 0] | 2 => !![1, 0; 0, -1]
def su2Gen (a : Fin 3) : Mat2C := (-(Complex.I / 2)) • pauliMat a

/-- 4D Euclidean quaternionic Weyl matrices `e_μ = (-i σ_a, I₂)` and adjoints `ē_μ = (i σ_a, I₂)`. -/
def weylE : Fin 4 → Mat2C
  | 0 => (-Complex.I) • pauliMat 0 | 1 => (-Complex.I) • pauliMat 1
  | 2 => (-Complex.I) • pauliMat 2 | 3 => 1
def weylEBar : Fin 4 → Mat2C
  | 0 => Complex.I • pauliMat 0 | 1 => Complex.I • pauliMat 1
  | 2 => Complex.I • pauliMat 2 | 3 => 1

private def eps3Exp (a b c : Fin 3) : ℤ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
  else 0

private def thooftExp (sd : Bool) (a : Fin 3) (μ ν : Fin 4) : ℤ :=
  let s : ℤ := if sd then 1 else -1
  if hμ : μ.val < 3 then
    if hν : ν.val < 3 then eps3Exp a ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩ else if a.val = μ.val then s else 0
  else if ν.val < 3 then (if a.val = ν.val then -s else 0) else 0

lemma eps3Int_eq_exp (a b c : Fin 3) : eps3Int a b c = eps3Exp a b c := by decide +revert
lemma thooftInt_eq_exp (sd : Bool) (a : Fin 3) (μ ν : Fin 4) :
    thooftInt sd a μ ν = thooftExp sd a μ ν := by decide +revert

theorem pauliMat_hermitian (a : Fin 3) : (pauliMat a)ᴴ = pauliMat a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.conjTranspose_apply]
theorem su2Gen_antiHermitian (a : Fin 3) : (su2Gen a)ᴴ = -su2Gen a := by
  simp only [su2Gen, Matrix.conjTranspose_smul, pauliMat_hermitian, star_neg, star_div₀,
    Complex.star_def, Complex.conj_I, star_ofNat]; ext i j; simp [neg_div]
theorem su2Gen_comm (b c : Fin 3) :
    su2Gen b * su2Gen c - su2Gen c * su2Gen b = ∑ a : Fin 3, (eps3 a b c : ℂ) • su2Gen a := by
  fin_cases b <;> fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Gen, pauliMat, eps3, eps3Int_eq_exp, eps3Exp, Complex.ext_iff] <;> ring
theorem weylE_conjTranspose (μ : Fin 4) : (weylE μ)ᴴ = weylEBar μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weylE, weylEBar, pauliMat, Matrix.conjTranspose_apply]
theorem weylEBar_conjTranspose (μ : Fin 4) : (weylEBar μ)ᴴ = weylE μ := by
  rw [← weylE_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Exact 4D Euclidean Clifford anticommutation `ē_μ e_ν + ē_ν e_μ = 2 δ_{μν} I₂` and `e_μ ē_ν + e_ν ē_μ = 2 δ_{μν} I₂`. -/
theorem weylEBar_mul_weylE_anticomm (μ ν : Fin 4) :
    weylEBar μ * weylE ν + weylEBar ν * weylE μ = (if μ = ν then (2 : ℂ) else 0) • 1 := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weylE, weylEBar, pauliMat, Complex.ext_iff] <;> norm_num
theorem weylE_mul_weylEBar_anticomm (μ ν : Fin 4) :
    weylE μ * weylEBar ν + weylE ν * weylEBar μ = (if μ = ν then (2 : ℂ) else 0) • 1 := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weylE, weylEBar, pauliMat, Complex.ext_iff] <;> norm_num

/-- Exact 't Hooft commutator bridges: `ē_μ e_ν - ē_ν e_μ = 2 i η^a_{μν} σ_a` and `e_μ ē_ν - e_ν ē_μ = 2 i η̄^a_{μν} σ_a`. -/
theorem weylEBar_mul_weylE_comm_eq_thooftEta (μ ν : Fin 4) :
    weylEBar μ * weylE ν - weylEBar ν * weylE μ =
      (2 * Complex.I) • ∑ a : Fin 3, (thooftEta a μ ν : ℂ) • pauliMat a := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weylE, weylEBar, pauliMat, thooftEta, thooftTensor, thooftInt_eq_exp, thooftExp, eps3Exp,
      Fin.sum_univ_three, Complex.ext_iff] <;> ring
theorem weylE_mul_weylEBar_comm_eq_thooftEtaBar (μ ν : Fin 4) :
    weylE μ * weylEBar ν - weylE ν * weylEBar μ =
      (2 * Complex.I) • ∑ a : Fin 3, (thooftEtaBar a μ ν : ℂ) • pauliMat a := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [weylE, weylEBar, pauliMat, thooftEtaBar, thooftTensor, thooftInt_eq_exp, thooftExp,
      eps3Exp, Fin.sum_univ_three, Complex.ext_iff] <;> ring

/-! ## Section 2: Fundamental `SU(2)` Doublet Weyl Spinors and Covariant Dirac Operators -/

/-- Fundamental `SU(2)`-doublet Weyl spinor at a point (`row = spinor`, `col = color`). -/
abbrev Spinor2x2 := Mat2C
/-- `SU(2)` gauge connection `A_μ^a(x)` on `Fin 4 → ℝ`. -/
abbrev GaugeField4D := Fin 3 → Fin 4 → (Fin 4 → ℝ) → ℝ

/-- Left spinor action `M ψ` and left color action `(colorMul G ψ) α i = ∑_j G i j * ψ α j`. -/
def spinMul (M : Mat2C) (ψ : Spinor2x2) : Spinor2x2 := M * ψ
def colorMul (G : Mat2C) (ψ : Spinor2x2) : Spinor2x2 := ψ * Gᵀ

/-- Pointwise Hermitian inner product and squared Euclidean norm on `ℂ² ⊗ ℂ²`. -/
def spinorInner (φ ψ : Spinor2x2) : ℂ := ∑ α : Fin 2, ∑ i : Fin 2, star (φ α i) * ψ α i
def spinorNormSq (ψ : Spinor2x2) : ℝ := ∑ α : Fin 2, ∑ i : Fin 2, Complex.normSq (ψ α i)

lemma spinorInner_self_re (ψ : Spinor2x2) : (spinorInner ψ ψ).re = spinorNormSq ψ := by
  simp [spinorInner, spinorNormSq, Complex.normSq_apply, Complex.mul_re]
lemma spinorNormSq_nonneg (ψ : Spinor2x2) : 0 ≤ spinorNormSq ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
lemma spinorNormSq_eq_zero_iff (ψ : Spinor2x2) : spinorNormSq ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [spinorNormSq]⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ =>
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (ψ α i)).mp h
  ext α i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    Complex.normSq_nonneg (ψ α j)).mp (h1 α (Finset.mem_univ α)) i (Finset.mem_univ i))

lemma spinMul_colorMul_comm (M G ψ : Spinor2x2) : spinMul M (colorMul G ψ) = colorMul G (spinMul M ψ) := by
  simp [spinMul, colorMul, Matrix.mul_assoc]
lemma colorMul_add_left (G H ψ : Spinor2x2) : colorMul (G + H) ψ = colorMul G ψ + colorMul H ψ := by
  simp [colorMul, Matrix.transpose_add, Matrix.mul_add]
lemma colorMul_sub_left (G H ψ : Spinor2x2) : colorMul (G - H) ψ = colorMul G ψ - colorMul H ψ := by
  simp [colorMul, Matrix.transpose_sub, Matrix.mul_sub]
lemma spinorInner_add_left (φ₁ φ₂ ψ : Spinor2x2) :
    spinorInner (φ₁ + φ₂) ψ = spinorInner φ₁ ψ + spinorInner φ₂ ψ := by
  simp [spinorInner, add_mul, Finset.sum_add_distrib]
lemma spinorInner_add_right (φ ψ₁ ψ₂ : Spinor2x2) :
    spinorInner φ (ψ₁ + ψ₂) = spinorInner φ ψ₁ + spinorInner φ ψ₂ := by
  simp [spinorInner, mul_add, Finset.sum_add_distrib]
lemma spinorInner_neg_left (φ ψ : Spinor2x2) : spinorInner (-φ) ψ = -spinorInner φ ψ := by
  simp [spinorInner, Finset.sum_neg_distrib]; ring

lemma spinorInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Spinor2x2) (ψ : Spinor2x2) :
    spinorInner (∑ k ∈ s, f k) ψ = ∑ k ∈ s, spinorInner (f k) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinorInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, spinorInner_add_left, ih]
lemma spinorInner_sum_right {ι : Type*} (s : Finset ι) (φ : Spinor2x2) (f : ι → Spinor2x2) :
    spinorInner φ (∑ k ∈ s, f k) = ∑ k ∈ s, spinorInner φ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinorInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, spinorInner_add_right, ih]

lemma spinorInner_spinMul (M φ ψ : Spinor2x2) :
    spinorInner φ (spinMul M ψ) = spinorInner (spinMul Mᴴ φ) ψ := by
  simp [spinorInner, spinMul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
lemma spinorInner_colorMul (G φ ψ : Spinor2x2) :
    spinorInner φ (colorMul G ψ) = spinorInner (colorMul Gᴴ φ) ψ := by
  simp [spinorInner, colorMul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring

/-- Matrix-valued `su(2)` gauge potential `A_μ(x)` and curvature `F_{μν}(x)`. -/
def gaugePotMat (A : GaugeField4D) (μ : Fin 4) (x : Fin 4 → ℝ) : Mat2C :=
  ∑ a : Fin 3, (A a μ x : ℂ) • su2Gen a
def gaugeCurvMat (A : GaugeField4D) (μ ν : Fin 4) (x : Fin 4 → ℝ) : Mat2C :=
  ∑ a : Fin 3, (ymCurvature A a μ ν x : ℂ) • su2Gen a

theorem gaugePotMat_antiHermitian (A : GaugeField4D) (μ : Fin 4) (x : Fin 4 → ℝ) :
    (gaugePotMat A μ x)ᴴ = -gaugePotMat A μ x := by
  simp only [gaugePotMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    su2Gen_antiHermitian, Complex.star_def, Complex.conj_ofReal, smul_neg, Finset.sum_neg_distrib]

/-- Coordinate partial derivative `∂_μ ψ`, covariant derivative `D_μ ψ = ∂_μ ψ + A_μ ψ`,
chiral Weyl Dirac operators `D_A = ∑_μ e_μ D_μ` and `D_A† = -∑_μ ē_μ D_μ`, and covariant Laplacian. -/
def partialDerivSpinor (μ : Fin 4) (ψ : (Fin 4 → ℝ) → Spinor2x2) (x : Fin 4 → ℝ) : Spinor2x2 :=
  fun α i => deriv (fun t : ℝ => ψ (Function.update x μ t) α i) (x μ)
lemma partialDerivSpinor_zero (μ : Fin 4) (x : Fin 4 → ℝ) : partialDerivSpinor μ (fun _ => 0) x = 0 := by
  ext α i; simp [partialDerivSpinor]
def covDeriv (A : GaugeField4D) (μ : Fin 4) (ψ : (Fin 4 → ℝ) → Spinor2x2) (x : Fin 4 → ℝ) : Spinor2x2 :=
  partialDerivSpinor μ ψ x + colorMul (gaugePotMat A μ x) (ψ x)
def weylDiracOp (A : GaugeField4D) (ψ : (Fin 4 → ℝ) → Spinor2x2) (x : Fin 4 → ℝ) : Spinor2x2 :=
  ∑ μ : Fin 4, spinMul (weylE μ) (covDeriv A μ ψ x)
def weylDiracAdjOp (A : GaugeField4D) (ψ : (Fin 4 → ℝ) → Spinor2x2) (x : Fin 4 → ℝ) : Spinor2x2 :=
  -(∑ μ : Fin 4, spinMul (weylEBar μ) (covDeriv A μ ψ x))
def covLaplacian (A : GaugeField4D) (ψ : (Fin 4 → ℝ) → Spinor2x2) (x : Fin 4 → ℝ) : Spinor2x2 :=
  ∑ μ : Fin 4, covDeriv A μ (covDeriv A μ ψ) x

/-! ## Section 3: Exact Curvature Commutator and Pointwise Weitzenböck–Lichnerowicz Identities -/

/-- Coordinatewise differentiability of a scalar field and a spinor field, and `C²` spinor regularity. -/
def HasCoordDerivAt (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Prop :=
  ∀ μ : Fin 4, DifferentiableAt ℝ (fun t : ℝ => f (Function.update x μ t)) (x μ)
def SpinorCoordDiffAt (ψ : (Fin 4 → ℝ) → Spinor2x2) (x : Fin 4 → ℝ) : Prop :=
  ∀ μ : Fin 4, ∀ α i : Fin 2, DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x μ t) α i) (x μ)
structure SpinorC2At (ψ : (Fin 4 → ℝ) → Spinor2x2) (x : Fin 4 → ℝ) : Prop where
  diff1 : SpinorCoordDiffAt ψ x
  diff2 : ∀ ν : Fin 4, SpinorCoordDiffAt (partialDerivSpinor ν ψ) x
  symm : ∀ μ ν : Fin 4, partialDerivSpinor μ (partialDerivSpinor ν ψ) x =
    partialDerivSpinor ν (partialDerivSpinor μ ψ) x

lemma hasCoordDerivAt_of_hasFDerivAt {f : (Fin 4 → ℝ) → ℝ} {f' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {x : Fin 4 → ℝ} (hf : HasFDerivAt f f' x) : HasCoordDerivAt f x := fun μ =>
  ((show HasFDerivAt f f' (Function.update x μ (x μ)) by simpa [Function.update_eq_self] using hf).comp_hasDerivAt
    (x μ) (hasDerivAt_update x μ)).differentiableAt

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {t₀ : ℝ} (hf : DifferentiableAt ℝ f t₀) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) ((deriv f t₀ : ℝ) : ℂ) t₀ :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hf.hasDerivAt

private lemma partialDerivSpinor_add {φ ψ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hφ : SpinorCoordDiffAt φ x) (hψ : SpinorCoordDiffAt ψ x) (μ : Fin 4) :
    partialDerivSpinor μ (fun y => φ y + ψ y) x = partialDerivSpinor μ φ x + partialDerivSpinor μ ψ x := by
  ext α i; exact deriv_add (hφ μ α i) (hψ μ α i)

private lemma colorMul_gaugePot_entry (A : GaugeField4D) (ψ : (Fin 4 → ℝ) → Spinor2x2)
    (ν : Fin 4) (y : Fin 4 → ℝ) (α i : Fin 2) :
    colorMul (gaugePotMat A ν y) (ψ y) α i =
      ∑ j : Fin 2, ∑ a : Fin 3, (((A a ν y : ℂ) * su2Gen a i j) * ψ y α j) := by
  simp only [colorMul, gaugePotMat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

private lemma partialDerivSpinor_colorMul_gauge {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2}
    {x : Fin 4 → ℝ} (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorCoordDiffAt ψ x) (μ ν : Fin 4) :
    partialDerivSpinor μ (fun y => colorMul (gaugePotMat A ν y) (ψ y)) x =
      colorMul (∑ a : Fin 3, (partialDeriv μ (A a ν) x : ℂ) • su2Gen a) (ψ x) +
        colorMul (gaugePotMat A ν x) (partialDerivSpinor μ ψ x) := by
  ext α i
  have hterm : ∀ j : Fin 2, ∀ a : Fin 3,
      HasDerivAt (fun t : ℝ => ((A a ν (Function.update x μ t) : ℂ) * su2Gen a i j) *
          ψ (Function.update x μ t) α j)
        (((partialDeriv μ (A a ν) x : ℂ) * su2Gen a i j) * ψ x α j +
          ((A a ν x : ℂ) * su2Gen a i j) * partialDerivSpinor μ ψ x α j) (x μ) := fun j a => by
    have h1 : HasDerivAt (fun t : ℝ => (A a ν (Function.update x μ t) : ℂ) * su2Gen a i j)
        ((partialDeriv μ (A a ν) x : ℂ) * su2Gen a i j) (x μ) := by
      simpa [partialDeriv] using (hasDerivAt_ofReal_comp (hA a ν μ)).mul_const (su2Gen a i j)
    have h2 : HasDerivAt (fun t : ℝ => ψ (Function.update x μ t) α j)
        (partialDerivSpinor μ ψ x α j) (x μ) := by simpa [partialDerivSpinor] using (hψ μ α j).hasDerivAt
    simpa [Function.update_eq_self] using h1.fun_mul h2
  change deriv (fun t : ℝ => colorMul (gaugePotMat A ν (Function.update x μ t))
      (ψ (Function.update x μ t)) α i) (x μ) = _
  simp_rw [colorMul_gaugePot_entry]
  rw [(HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun a _ => hterm j a).deriv]
  simp only [Matrix.add_apply, colorMul, gaugePotMat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1 <;> (refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring)

private lemma colorMul_gaugePot_coordDiff {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2}
    {x : Fin 4 → ℝ} (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorCoordDiffAt ψ x) (ν : Fin 4) :
    SpinorCoordDiffAt (fun y => colorMul (gaugePotMat A ν y) (ψ y)) x := fun μ α i => by
  simp_rw [colorMul_gaugePot_entry]
  exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun a _ =>
    (((hasDerivAt_ofReal_comp (hA a ν μ)).differentiableAt.mul_const _).mul (hψ μ α j))

lemma covDeriv_coordDiffAt {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorC2At ψ x) (ν : Fin 4) :
    SpinorCoordDiffAt (covDeriv A ν ψ) x := fun μ α i =>
  (hψ.diff2 ν μ α i).add (colorMul_gaugePot_coordDiff hA hψ.diff1 ν μ α i)

private lemma gaugePotMat_comm_eq (A : GaugeField4D) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    gaugePotMat A μ x * gaugePotMat A ν x - gaugePotMat A ν x * gaugePotMat A μ x =
      ∑ a : Fin 3, ((∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A b μ x * A c ν x : ℝ) : ℂ) • su2Gen a := by
  calc gaugePotMat A μ x * gaugePotMat A ν x - gaugePotMat A ν x * gaugePotMat A μ x
      = ∑ b : Fin 3, ∑ c : Fin 3,
          ((A b μ x : ℂ) * (A c ν x : ℂ)) • (su2Gen b * su2Gen c - su2Gen c * su2Gen b) := by
        simp only [gaugePotMat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_sub, Finset.sum_sub_distrib]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring_nf
    _ = ∑ b : Fin 3, ∑ c : Fin 3, ∑ a : Fin 3,
          (((eps3 a b c * A b μ x * A c ν x : ℝ) : ℂ)) • su2Gen a :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
          rw [su2Gen_comm, Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]; congr 1; push_cast; ring
    _ = ∑ a : Fin 3, ((∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A b μ x * A c ν x : ℝ) : ℂ) • su2Gen a := by
        trans ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (((eps3 a b c * A b μ x * A c ν x : ℝ) : ℂ)) • su2Gen a
        · trans ∑ b : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3,
              (((eps3 a b c * A b μ x * A c ν x : ℝ) : ℂ)) • su2Gen a
          · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          · exact Finset.sum_comm
        · exact Finset.sum_congr rfl fun a _ => by simp only [Complex.ofReal_sum, Finset.sum_smul]

/-- **Exact Non-Abelian Curvature Commutator:** `[D_μ, D_ν] ψ = F_{μν} ψ`. -/
theorem covDeriv_comm_eq_curvature {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorC2At ψ x) (μ ν : Fin 4) :
    covDeriv A μ (covDeriv A ν ψ) x - covDeriv A ν (covDeriv A μ ψ) x =
      colorMul (gaugeCurvMat A μ ν x) (ψ x) := by
  have hexp : ∀ α β : Fin 4,
      covDeriv A α (covDeriv A β ψ) x =
        partialDerivSpinor α (partialDerivSpinor β ψ) x +
        colorMul (∑ a : Fin 3, (partialDeriv α (A a β) x : ℂ) • su2Gen a) (ψ x) +
        colorMul (gaugePotMat A β x) (partialDerivSpinor α ψ x) +
        colorMul (gaugePotMat A α x) (partialDerivSpinor β ψ x) +
        colorMul (gaugePotMat A α x * gaugePotMat A β x) (ψ x) := fun α β => by
    unfold covDeriv
    rw [partialDerivSpinor_add (hψ.diff2 β) (colorMul_gaugePot_coordDiff hA hψ.diff1 β) α,
      partialDerivSpinor_colorMul_gauge hA hψ.diff1 α β]
    simp only [colorMul, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]; abel
  rw [hexp μ ν, hexp ν μ, hψ.symm μ ν]
  have hcurv : gaugeCurvMat A μ ν x =
      (∑ a : Fin 3, (partialDeriv μ (A a ν) x : ℂ) • su2Gen a) -
      (∑ a : Fin 3, (partialDeriv ν (A a μ) x : ℂ) • su2Gen a) +
      (gaugePotMat A μ x * gaugePotMat A ν x - gaugePotMat A ν x * gaugePotMat A μ x) := by
    rw [gaugePotMat_comm_eq, gaugeCurvMat]
    simp only [ymCurvature, Complex.ofReal_add, Complex.ofReal_sub, add_smul, sub_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcurv, colorMul_add_left, colorMul_sub_left, colorMul_sub_left]; abel

private lemma partialDerivSpinor_spinMul (M : Mat2C) {ψ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hψ : SpinorCoordDiffAt ψ x) (μ : Fin 4) :
    partialDerivSpinor μ (fun y => spinMul M (ψ y)) x = spinMul M (partialDerivSpinor μ ψ x) := by
  ext α i
  have hfn : (fun t : ℝ => spinMul M (ψ (Function.update x μ t)) α i) =
      fun t : ℝ => ∑ β : Fin 2, M α β * ψ (Function.update x μ t) β i := by
    funext t; simp [spinMul, Matrix.mul_apply]
  have hsum : HasDerivAt (fun t : ℝ => ∑ β : Fin 2, M α β * ψ (Function.update x μ t) β i)
      (∑ β : Fin 2, M α β * partialDerivSpinor μ ψ x β i) (x μ) :=
    HasDerivAt.fun_sum fun β _ => by simpa [partialDerivSpinor] using (hψ μ β i).hasDerivAt.const_mul (M α β)
  change deriv (fun t : ℝ => spinMul M (ψ (Function.update x μ t)) α i) (x μ) = _
  rw [hfn, hsum.deriv]; simp [spinMul, Matrix.mul_apply]

private lemma covDeriv_spinMul (A : GaugeField4D) (M : Mat2C) {ψ : (Fin 4 → ℝ) → Spinor2x2}
    {x : Fin 4 → ℝ} (hψ : SpinorCoordDiffAt ψ x) (μ : Fin 4) :
    covDeriv A μ (fun y => spinMul M (ψ y)) x = spinMul M (covDeriv A μ ψ x) := by
  unfold covDeriv; dsimp only
  rw [partialDerivSpinor_spinMul M hψ μ, ← spinMul_colorMul_comm]
  simp [spinMul, Matrix.mul_add]

private lemma covDeriv_sum {ι : Type*} (s : Finset ι) (A : GaugeField4D)
    (F : ι → (Fin 4 → ℝ) → Spinor2x2) {x : Fin 4 → ℝ}
    (hF : ∀ k ∈ s, SpinorCoordDiffAt (F k) x) (μ : Fin 4) :
    covDeriv A μ (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, covDeriv A μ (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => ext α i; simp [covDeriv, partialDerivSpinor, colorMul]
  | insert a s ha ih =>
    have hsum_diff : SpinorCoordDiffAt (fun y => ∑ k ∈ s, F k y) x := fun ν α i => by
      have hfn : (fun t : ℝ => (∑ k ∈ s, F k (Function.update x ν t)) α i) =
          fun t : ℝ => ∑ k ∈ s, F k (Function.update x ν t) α i := by funext t; simp only [Matrix.sum_apply]
      rw [hfn]; exact DifferentiableAt.fun_sum fun k hk => hF k (Finset.mem_insert_of_mem hk) ν α i
    simp only [Finset.sum_insert ha]
    have hadd : covDeriv A μ (fun y => F a y + ∑ k ∈ s, F k y) x =
        covDeriv A μ (F a) x + covDeriv A μ (fun y => ∑ k ∈ s, F k y) x := by
      simp only [covDeriv, partialDerivSpinor_add (hF a (Finset.mem_insert_self a s)) hsum_diff μ,
        colorMul, Matrix.add_mul]; abel
    rw [hadd, ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))]

private lemma covDeriv_neg (A : GaugeField4D) {ψ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hψ : SpinorCoordDiffAt ψ x) (μ : Fin 4) :
    covDeriv A μ (fun y => -ψ y) x = -covDeriv A μ ψ x := by
  ext α i
  simp only [covDeriv, partialDerivSpinor, colorMul, Matrix.neg_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hd : deriv (fun t : ℝ => -ψ (Function.update x μ t) α i) (x μ) =
      -deriv (fun t : ℝ => ψ (Function.update x μ t) α i) (x μ) := ((hψ μ α i).hasDerivAt.fun_neg).deriv
  rw [hd]; simp [Finset.sum_neg_distrib]; ring

private lemma spinMul_coordDiffAt (M : Mat2C) {φ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hφ : SpinorCoordDiffAt φ x) : SpinorCoordDiffAt (fun y => spinMul M (φ y)) x := fun μ α i => by
  have hfn : (fun t : ℝ => spinMul M (φ (Function.update x μ t)) α i) =
      fun t : ℝ => ∑ β : Fin 2, M α β * φ (Function.update x μ t) β i := by
    funext t; simp [spinMul, Matrix.mul_apply]
  rw [hfn]; exact DifferentiableAt.fun_sum fun β _ => (hφ μ β i).const_mul _

private lemma weitzenbock_algebraic_core (M : Fin 4 → Fin 4 → Mat2C)
    (T : Fin 4 → Fin 4 → Spinor2x2) (η : Fin 3 → Fin 4 → Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Spinor2x2)
    (hanti : ∀ μ ν, M μ ν + M ν μ = (if μ = ν then (2 : ℂ) else 0) • 1)
    (hcomm : ∀ μ ν, M μ ν - M ν μ = (2 * Complex.I) • ∑ a : Fin 3, (η a μ ν : ℂ) • pauliMat a)
    (hskew : ∀ μ ν, T μ ν - T ν μ = F μ ν) :
    -(∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * T μ ν) = -(∑ μ : Fin 4, T μ μ) -
      (Complex.I / 2) • ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
        (η a μ ν : ℂ) • spinMul (pauliMat a) (F μ ν) := by
  have hsplit : (4 : ℂ) • ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * T μ ν =
      (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν + M ν μ) * (T μ ν + T ν μ)) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν - M ν μ) * (T μ ν - T ν μ)) := by
    have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν + M ν μ) * (T μ ν + T ν μ)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν - M ν μ) * (T μ ν - T ν μ)) =
        (2 : ℂ) • (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * T μ ν) +
        (2 : ℂ) • (∑ μ : Fin 4, ∑ ν : Fin 4, M ν μ * T ν μ) := by
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      ext i j; simp [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]; ring
    rw [h1, Finset.sum_comm (f := fun μ ν => M ν μ * T ν μ), ← add_smul]; norm_num
  have hsym : ∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν + M ν μ) * (T μ ν + T ν μ) =
      (4 : ℂ) • ∑ μ : Fin 4, T μ μ := by
    simp_rw [hanti]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Ne.symm hν]) (fun h => (h (Finset.mem_univ _)).elim)]
    ext i j; simp; ring
  have hsk : ∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν - M ν μ) * (T μ ν - T ν μ) =
      (2 * Complex.I) • ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
        (η a μ ν : ℂ) • spinMul (pauliMat a) (F μ ν) := by
    simp_rw [hcomm, hskew]; simp only [Matrix.smul_mul, Finset.sum_mul, Finset.smul_sum, spinMul]
  rw [hsym, hsk] at hsplit
  have hdiv : ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * T μ ν =
      (∑ μ : Fin 4, T μ μ) + (Complex.I / 2) • ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
        (η a μ ν : ℂ) • spinMul (pauliMat a) (F μ ν) := by
    apply smul_right_injective Spinor2x2 (by norm_num : (4 : ℂ) ≠ 0)
    dsimp only; rw [hsplit, smul_add, smul_smul]; congr 2; ring
  rw [hdiv, neg_add, sub_eq_add_neg]

/-- **Exact Pointwise Weitzenböck–Lichnerowicz Formula for `D_A† ∘ D_A`:**
`(D_A† ∘ D_A) ψ = -∑_μ D_μ² ψ - (i/2) ∑_{μ,ν,a} η^a_{μν} σ_a (F_{μν} ψ)`. -/
theorem weitzenbock_adj_comp_dirac {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorC2At ψ x) :
    weylDiracAdjOp A (weylDiracOp A ψ) x =
      -covLaplacian A ψ x - (Complex.I / 2) • ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
        (thooftEta a μ ν : ℂ) • spinMul (pauliMat a) (colorMul (gaugeCurvMat A μ ν x) (ψ x)) := by
  have hL : weylDiracAdjOp A (weylDiracOp A ψ) x =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, (weylEBar μ * weylE ν) * covDeriv A μ (covDeriv A ν ψ) x) := by
    unfold weylDiracAdjOp weylDiracOp; congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [covDeriv_sum Finset.univ A (fun ν y => spinMul (weylE ν) (covDeriv A ν ψ y))
      (fun ν _ => spinMul_coordDiffAt (weylE ν) (covDeriv_coordDiffAt hA hψ ν)) μ]
    change weylEBar μ * ∑ ν : Fin 4, covDeriv A μ (fun y => spinMul (weylE ν) (covDeriv A ν ψ y)) x = _
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by
      rw [covDeriv_spinMul A (weylE ν) (covDeriv_coordDiffAt hA hψ ν) μ, spinMul, Matrix.mul_assoc]
  rw [hL]
  exact weitzenbock_algebraic_core (fun μ ν => weylEBar μ * weylE ν)
    (fun μ ν => covDeriv A μ (covDeriv A ν ψ) x) thooftEta
    (fun μ ν => colorMul (gaugeCurvMat A μ ν x) (ψ x))
    weylEBar_mul_weylE_anticomm weylEBar_mul_weylE_comm_eq_thooftEta
    (covDeriv_comm_eq_curvature hA hψ)

/-- **Exact Pointwise Weitzenböck–Lichnerowicz Formula for `D_A ∘ D_A†`:**
`(D_A ∘ D_A†) ψ = -∑_μ D_μ² ψ - (i/2) ∑_{μ,ν,a} η̄^a_{μν} σ_a (F_{μν} ψ)`. -/
theorem weitzenbock_dirac_comp_adj {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2} {x : Fin 4 → ℝ}
    (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorC2At ψ x) :
    weylDiracOp A (weylDiracAdjOp A ψ) x =
      -covLaplacian A ψ x - (Complex.I / 2) • ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
        (thooftEtaBar a μ ν : ℂ) • spinMul (pauliMat a) (colorMul (gaugeCurvMat A μ ν x) (ψ x)) := by
  have hterm_diff : ∀ ν : Fin 4, SpinorCoordDiffAt (fun y => spinMul (weylEBar ν) (covDeriv A ν ψ y)) x :=
    fun ν => spinMul_coordDiffAt (weylEBar ν) (covDeriv_coordDiffAt hA hψ ν)
  have hsum_diff : SpinorCoordDiffAt (fun y => ∑ ν : Fin 4, spinMul (weylEBar ν) (covDeriv A ν ψ y)) x :=
    fun μ α i => by
      have hfn : (fun t : ℝ => (∑ ν : Fin 4, spinMul (weylEBar ν) (covDeriv A ν ψ (Function.update x μ t))) α i) =
          fun t : ℝ => ∑ ν : Fin 4, spinMul (weylEBar ν) (covDeriv A ν ψ (Function.update x μ t)) α i := by
        funext t; simp only [Matrix.sum_apply]
      rw [hfn]; exact DifferentiableAt.fun_sum fun ν _ => hterm_diff ν μ α i
  have hL : weylDiracOp A (weylDiracAdjOp A ψ) x =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, (weylE μ * weylEBar ν) * covDeriv A μ (covDeriv A ν ψ) x) := by
    unfold weylDiracOp weylDiracAdjOp; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [covDeriv_neg A hsum_diff μ, spinMul, Matrix.mul_neg]; congr 1
    rw [covDeriv_sum Finset.univ A (fun ν y => spinMul (weylEBar ν) (covDeriv A ν ψ y))
      (fun ν _ => hterm_diff ν) μ, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by
      rw [covDeriv_spinMul A (weylEBar ν) (covDeriv_coordDiffAt hA hψ ν) μ, spinMul, Matrix.mul_assoc]
  rw [hL]
  exact weitzenbock_algebraic_core (fun μ ν => weylE μ * weylEBar ν)
    (fun μ ν => covDeriv A μ (covDeriv A ν ψ) x) thooftEtaBar
    (fun μ ν => colorMul (gaugeCurvMat A μ ν x) (ψ x))
    weylE_mul_weylEBar_anticomm weylE_mul_weylEBar_comm_eq_thooftEtaBar
    (covDeriv_comm_eq_curvature hA hψ)

/-- Any self-dual 2-form `F = ⋆F` contracts to zero against the anti-self-dual 't Hooft tensor `η̄`. -/
theorem selfDual_thooftEtaBar_contract_zero (a : Fin 3) {F : Fin 4 → Fin 4 → ℝ} (hF : hodgeStar2 F = F) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEtaBar a μ ν * F μ ν = 0 := by
  have hneg : ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEtaBar a μ ν * F μ ν =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, thooftEtaBar a μ ν * F μ ν) := calc
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEtaBar a μ ν * hodgeStar2 F μ ν := by rw [hF]
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeStar2 (thooftEtaBar a) μ ν * F μ ν := hodgeStar2_inner_symm _ F
    _ = -(∑ μ : Fin 4, ∑ ν : Fin 4, thooftEtaBar a μ ν * F μ ν) := by
          rw [hodgeStar2_thooftEtaBar]; simp [Finset.sum_neg_distrib]
  linarith

/-- Any anti-self-dual 2-form `F = -⋆F` contracts to zero against the self-dual 't Hooft tensor `η`. -/
theorem antiSelfDual_thooftEta_contract_zero (a : Fin 3) {F : Fin 4 → Fin 4 → ℝ} (hF : hodgeStar2 F = -F) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEta a μ ν * F μ ν = 0 := by
  have hneg : ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEta a μ ν * F μ ν =
      -(∑ μ : Fin 4, ∑ ν : Fin 4, thooftEta a μ ν * F μ ν) := calc
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeStar2 (thooftEta a) μ ν * F μ ν := by rw [hodgeStar2_thooftEta]
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEta a μ ν * hodgeStar2 F μ ν := (hodgeStar2_inner_symm _ F).symm
    _ = -(∑ μ : Fin 4, ∑ ν : Fin 4, thooftEta a μ ν * F μ ν) := by rw [hF]; simp [Finset.sum_neg_distrib]
  linarith

private lemma spinCurvTerm_eq_zero_of_contract_zero (A : GaugeField4D) (ψ : Spinor2x2)
    (x : Fin 4 → ℝ) (η : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (h0 : ∀ a b : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, η a μ ν * ymCurvature A b μ ν x = 0) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
      (η a μ ν : ℂ) • spinMul (pauliMat a) (colorMul (gaugeCurvMat A μ ν x) ψ) = 0 := by
  have hexp : ∀ μ ν : Fin 4, ∀ a : Fin 3,
      (η a μ ν : ℂ) • spinMul (pauliMat a) (colorMul (gaugeCurvMat A μ ν x) ψ) =
        ∑ b : Fin 3, ((η a μ ν * ymCurvature A b μ ν x : ℝ) : ℂ) •
          spinMul (pauliMat a) (colorMul (su2Gen b) ψ) := fun μ ν a => by
    simp only [gaugeCurvMat, colorMul, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.mul_sum, Matrix.mul_smul, spinMul, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  simp_rw [hexp]
  trans ∑ a : Fin 3, ∑ b : Fin 3,
      (((∑ μ : Fin 4, ∑ ν : Fin 4, η a μ ν * ymCurvature A b μ ν x : ℝ) : ℂ)) •
        spinMul (pauliMat a) (colorMul (su2Gen b) ψ)
  · simp only [Complex.ofReal_sum, Finset.sum_smul]
    trans ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ b : Fin 3,
        ((η a μ ν * ymCurvature A b μ ν x : ℝ) : ℂ) • spinMul (pauliMat a) (colorMul (su2Gen b) ψ)
    · trans ∑ μ : Fin 4, ∑ a : Fin 3, ∑ ν : Fin 4, ∑ b : Fin 3,
          ((η a μ ν * ymCurvature A b μ ν x : ℝ) : ℂ) • spinMul (pauliMat a) (colorMul (su2Gen b) ψ)
      · exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ μ : Fin 4, ∑ b : Fin 3, ∑ ν : Fin 4,
          ((η a μ ν * ymCurvature A b μ ν x : ℝ) : ℂ) • spinMul (pauliMat a) (colorMul (su2Gen b) ψ)
      · exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      · exact Finset.sum_comm
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      rw [h0 a b, Complex.ofReal_zero, zero_smul]

/-- **Self-Dual / Anti-Self-Dual Curvature Cancellation:** For any self-dual connection (`F = ⋆F`),
`(D_A ∘ D_A†) ψ = -∑_μ D_μ² ψ`; for any anti-self-dual connection (`F = -⋆F`), `(D_A† ∘ D_A) ψ = -∑_μ D_μ² ψ`. -/
theorem weitzenbock_dirac_comp_adj_selfDual {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2}
    {x : Fin 4 → ℝ} (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorC2At ψ x)
    (hsd : ∀ b : Fin 3, hodgeStar2 (fun μ ν => ymCurvature A b μ ν x) = fun μ ν => ymCurvature A b μ ν x) :
    weylDiracOp A (weylDiracAdjOp A ψ) x = -covLaplacian A ψ x := by
  rw [weitzenbock_dirac_comp_adj hA hψ, spinCurvTerm_eq_zero_of_contract_zero A (ψ x) x thooftEtaBar
      (fun a b => selfDual_thooftEtaBar_contract_zero a (hsd b)), smul_zero, sub_zero]
theorem weitzenbock_adj_comp_dirac_antiSelfDual {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2}
    {x : Fin 4 → ℝ} (hA : ∀ a ν, HasCoordDerivAt (A a ν) x) (hψ : SpinorC2At ψ x)
    (hasd : ∀ b : Fin 3, hodgeStar2 (fun μ ν => ymCurvature A b μ ν x) = -(fun μ ν => ymCurvature A b μ ν x)) :
    weylDiracAdjOp A (weylDiracOp A ψ) x = -covLaplacian A ψ x := by
  rw [weitzenbock_adj_comp_dirac hA hψ, spinCurvTerm_eq_zero_of_contract_zero A (ψ x) x thooftEta
      (fun a b => antiSelfDual_thooftEta_contract_zero a (hasd b)), smul_zero, sub_zero]

/-! ## Section 4: Covariant Leibniz Rule and Pointwise Formal Adjointness -/

lemma hasDerivAt_star_mul_re {f g : ℝ → ℂ} {f' g' : ℂ} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t : ℝ => (star (f t) * g t).re)
      ((star f' * g t₀).re + (star (f t₀) * g').re) t₀ := by
  have h1 := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hf).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hg)).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hf).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hg))
  have heq : (fun t : ℝ => (star (f t) * g t).re) =
      fun t : ℝ => (f t).re * (g t).re + (f t).im * (g t).im := by funext t; simp [Complex.mul_re]
  rw [heq]; exact h1.congr_deriv (by simp [Complex.mul_re]; ring)

/-- Exact pointwise Leibniz rule `∂_μ Re ⟨φ, χ⟩ = Re ⟨D_μ φ, χ⟩ + Re ⟨φ, D_μ χ⟩`. -/
theorem partialDeriv_spinorInner_re (A : GaugeField4D) {φ χ : (Fin 4 → ℝ) → Spinor2x2}
    {x : Fin 4 → ℝ} (hφ : SpinorCoordDiffAt φ x) (hχ : SpinorCoordDiffAt χ x) (μ : Fin 4) :
    partialDeriv μ (fun y => (spinorInner (φ y) (χ y)).re) x =
      (spinorInner (covDeriv A μ φ x) (χ x)).re + (spinorInner (φ x) (covDeriv A μ χ x)).re := by
  have hfn : (fun t : ℝ => (spinorInner (φ (Function.update x μ t))
        (χ (Function.update x μ t))).re) =
      fun t : ℝ => ∑ α : Fin 2, ∑ i : Fin 2,
        (star (φ (Function.update x μ t) α i) * χ (Function.update x μ t) α i).re := by
    funext t; simp [spinorInner]
  have hd : HasDerivAt (fun t : ℝ => ∑ α : Fin 2, ∑ i : Fin 2,
        (star (φ (Function.update x μ t) α i) * χ (Function.update x μ t) α i).re)
      (∑ α : Fin 2, ∑ i : Fin 2, ((star (partialDerivSpinor μ φ x α i) * χ x α i).re +
        (star (φ x α i) * partialDerivSpinor μ χ x α i).re)) (x μ) :=
    HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun i _ => by
      simpa [Function.update_eq_self, partialDerivSpinor] using
        hasDerivAt_star_mul_re (hφ μ α i).hasDerivAt (hχ μ α i).hasDerivAt
  have hpart : partialDeriv μ (fun y => (spinorInner (φ y) (χ y)).re) x =
      (spinorInner (partialDerivSpinor μ φ x) (χ x)).re +
        (spinorInner (φ x) (partialDerivSpinor μ χ x)).re := by
    unfold partialDeriv; rw [hfn, hd.deriv]; simp [spinorInner, Fin.sum_univ_two]; ring
  have hcancel : (spinorInner (colorMul (gaugePotMat A μ x) (φ x)) (χ x)).re +
      (spinorInner (φ x) (colorMul (gaugePotMat A μ x) (χ x))).re = 0 := by
    rw [spinorInner_colorMul, gaugePotMat_antiHermitian]
    have hneg : colorMul (-gaugePotMat A μ x) (φ x) = -colorMul (gaugePotMat A μ x) (φ x) := by
      simp [colorMul, Matrix.transpose_neg]
    rw [hneg, spinorInner_neg_left, Complex.neg_re, add_neg_cancel]
  rw [hpart]; simp only [covDeriv, spinorInner_add_left, spinorInner_add_right, Complex.add_re]; linarith

/-- Pointwise formal adjointness `Re ⟨φ, D_A ψ⟩ - Re ⟨D_A† φ, ψ⟩ = ∑_μ ∂_μ Re ⟨ē_μ φ, ψ⟩`. -/
theorem weylDirac_formal_adjoint_pointwise (A : GaugeField4D) {φ ψ : (Fin 4 → ℝ) → Spinor2x2}
    {x : Fin 4 → ℝ} (hφ : SpinorCoordDiffAt φ x) (hψ : SpinorCoordDiffAt ψ x) :
    (spinorInner (φ x) (weylDiracOp A ψ x)).re - (spinorInner (weylDiracAdjOp A φ x) (ψ x)).re =
    ∑ μ : Fin 4, partialDeriv μ (fun y => (spinorInner (spinMul (weylEBar μ) (φ y)) (ψ y)).re) x := by
  have hsum : ∀ μ : Fin 4,
      partialDeriv μ (fun y => (spinorInner (spinMul (weylEBar μ) (φ y)) (ψ y)).re) x =
        (spinorInner (spinMul (weylEBar μ) (covDeriv A μ φ x)) (ψ x)).re +
          (spinorInner (φ x) (spinMul (weylE μ) (covDeriv A μ ψ x))).re := fun μ => by
    rw [partialDeriv_spinorInner_re A (spinMul_coordDiffAt (weylEBar μ) hφ) hψ μ,
      covDeriv_spinMul A (weylEBar μ) hφ μ, spinorInner_spinMul, weylE_conjTranspose]
  simp_rw [hsum, Finset.sum_add_distrib]
  simp only [weylDiracOp, weylDiracAdjOp, spinorInner_neg_left, spinorInner_sum_left,
    spinorInner_sum_right, Complex.neg_re, Complex.re_sum]; ring

end EverythingIsALie.Gauge.WeylDirac4D
