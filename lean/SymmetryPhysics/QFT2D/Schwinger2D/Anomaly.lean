/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Schwinger Model (`QED₂`): Dirac–Clifford Algebra, Chiral Decoupling, Vacuum Polarization, and Axial Anomaly

Formalizes the fermionic and gauge-anomaly foundations of the two-dimensional Schwinger model:

1. **2D Euclidean & Minkowski Dirac–Clifford Algebra (`γ2E`, `γ52E`, `γ2M`, `γ52M`):**
   Explicit `2 × 2` Pauli realization `γ₀ = σ₁`, `γ₁ = σ₂`, `γ₅ = -i γ₀ γ₁ = σ₃` in Euclidean
   signature and its Wick-rotated Minkowski counterpart (`η = diag(1, -1)`), proving the Clifford
   anticommutators, `γ₅² = I₂`, `{γ₅, γ_μ} = 0`, orthogonal chiral projectors `P_± = (1 ± γ₅)/2`,
   and exact 2D spinor duality `γ₅ γ_μ = i ε_{μν} γ_ν` (`j₅^μ = i ε_{μν} j_ν`).
2. **2D Hodge Gauge Decomposition & Exact Chiral Decoupling (`hodgeGaugeField`, `chiralGaugeMat`):**
   For `C²` potentials `χ, φ : (Fin 2 → ℝ) → ℝ` with `A_μ = ∂_μ χ + ε_{μν} ∂_ν φ`, proves
   `F_{01} = ∂₀ A₁ - ∂₁ A₀ = -Δφ` via Clairaut symmetry of second Fréchet derivatives, Lorentz
   gauge `∂_μ A_μ = 0` for `χ = 0`, and exact analytic chiral decoupling of the massless Dirac
   operator `γ_μ (∂_μ - i e A_μ) (e^{i e χ + e φ γ₅} ψ₀) = e^{i e χ - e φ γ₅} (γ_μ ∂_μ ψ₀)`.
3. **Exact 1-Loop Vacuum Polarization, Schwinger Mass & 2D Fujikawa Axial Anomaly:**
   Evaluates `Π(k², m) = (e² / π) ∫₀¹ x(1-x) / (m² + x(1-x) k²) dx`, proves the transverse Ward
   identity `k_μ Π_{μν}(k) = 0`, exact massless pole `Π(k², 0) = e² / (π k²)`, heavy-fermion limit
   `Π(0, m) = e² / (6π m²)`, exact Schwinger mass pole `k² + k² Π(k², 0) = k² + m_γ²`
   (`m_γ = |e| / √π`), exact Lichnerowicz coupling and `t → 0` heat-kernel trace limit
   `tr(γ₅ (4π t)⁻¹ exp(t e F γ₅)) → e F / (2π)`, torus flux quantization `Q ∈ ℤ`, and the exact
   Fujikawa action shift `ΔS_eff[φ] = (e² / (2π)) ∫ (∇φ)²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix
open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. 2D Euclidean & Minkowski Dirac–Clifford Algebra and Exact 2D Duality -/

/-- Two-dimensional Levi-Civita antisymmetric symbol `ε_{01} = 1`, `ε_{10} = -1` over `ℝ`. -/
def eps2DR : Fin 2 → Fin 2 → ℝ
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

/-- Two-dimensional Levi-Civita antisymmetric symbol over `ℂ`. -/
def eps2D (μ ν : Fin 2) : ℂ := (eps2DR μ ν : ℂ)

/-- Two-dimensional Minkowski metric `η = diag(1, -1)`. -/
def minkMetric2D : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1
  | 1, 1 => -1
  | _, _ => 0

/-- 2D Euclidean Hermitian Dirac matrices `γ₀ = σ₁`, `γ₁ = σ₂`. -/
def γ2E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]

/-- 2D Euclidean chirality matrix `γ₅ = -i γ₀ γ₁ = σ₃`. -/
def γ52E : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • (γ2E 0 * γ2E 1)

/-- 2D Minkowski Dirac matrices `γ⁰ = σ₁`, `γ¹ = -i σ₂` satisfying `{γ^μ, γ^ν} = 2 η^{μν} I₂`. -/
def γ2M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -1; 1, 0]

/-- 2D Minkowski chirality matrix `γ₅^M = γ⁰ γ¹ = σ₃`. -/
def γ52M : Matrix (Fin 2) (Fin 2) ℂ := γ2M 0 * γ2M 1

/-- 2D Euclidean chiral projectors `P_+ = (1 + γ₅)/2` and `P_- = (1 - γ₅)/2`. -/
def chiralProjPlus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • (1 + γ52E)
def chiralProjMinus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ)) • (1 - γ52E)

theorem eps2DR_antisymm (μ ν : Fin 2) : eps2DR μ ν = -eps2DR ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [eps2DR]
theorem γ2E_conjTranspose (μ : Fin 2) : (γ2E μ)ᴴ = γ2E μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [γ2E, Matrix.conjTranspose_apply]
theorem γ2E_sq (μ : Fin 2) : γ2E μ * γ2E μ = 1 := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [γ2E]

/-- Exact 2D Euclidean Clifford algebra `{γ_μ, γ_ν} = 2 δ_{μν} I₂`. -/
theorem γ2E_clifford (μ ν : Fin 2) :
    γ2E μ * γ2E ν + γ2E ν * γ2E μ =
      if μ = ν then (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [γ2E] <;> ring

theorem γ52E_eq : γ52E = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [γ52E, γ2E]
theorem γ52E_conjTranspose : γ52Eᴴ = γ52E := by
  rw [γ52E_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
theorem γ52E_sq : γ52E * γ52E = 1 := by
  rw [γ52E_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem γ52E_anticomm (μ : Fin 2) : γ52E * γ2E μ + γ2E μ * γ52E = 0 := by
  rw [γ52E_eq]; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [γ2E]
theorem γ52E_trace : Matrix.trace γ52E = 0 := by
  rw [γ52E_eq]; simp [Matrix.trace, Fin.sum_univ_two]

/-- Exact 2D Euclidean spinor duality identity `γ₅ γ_μ = i ∑_ν ε_{μν} γ_ν`. -/
theorem γ52E_mul_γ2E_duality (μ : Fin 2) :
    γ52E * γ2E μ = Complex.I • ∑ ν : Fin 2, eps2D μ ν • γ2E ν := by
  rw [γ52E_eq]; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ2E, eps2D, eps2DR, Fin.sum_univ_two]

/-- Exact 2D Euclidean spinor duality identity `γ_μ γ₅ = -i ∑_ν ε_{μν} γ_ν`. -/
theorem γ2E_mul_γ52E_duality (μ : Fin 2) :
    γ2E μ * γ52E = (-Complex.I) • ∑ ν : Fin 2, eps2D μ ν • γ2E ν := by
  rw [γ52E_eq]; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ2E, eps2D, eps2DR, Fin.sum_univ_two]

/-- Exact 2D Euclidean axial-vector current duality `uᵀ (γ₅ γ_μ) v = i ∑_ν ε_{μν} (uᵀ γ_ν v)`. -/
theorem axial_current_eq_dual_vector (u v : Fin 2 → ℂ) (μ : Fin 2) :
    dotProduct u ((γ52E * γ2E μ).mulVec v) =
      Complex.I * ∑ ν : Fin 2, eps2D μ ν * dotProduct u ((γ2E ν).mulVec v) := by
  rw [γ52E_mul_γ2E_duality, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- Exact 2D Euclidean Lichnerowicz commutator `[γ₀, γ₁] = 2 i γ₅`. -/
theorem γ2E_commutator : γ2E 0 * γ2E 1 - γ2E 1 * γ2E 0 = (2 * Complex.I) • γ52E := by
  rw [γ52E_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [γ2E] <;> ring

theorem chiralProj_identities :
    chiralProjPlus * chiralProjPlus = chiralProjPlus ∧
    chiralProjMinus * chiralProjMinus = chiralProjMinus ∧
    chiralProjPlus * chiralProjMinus = 0 ∧
    chiralProjPlus + chiralProjMinus = 1 ∧
    chiralProjPlus - chiralProjMinus = γ52E := by
  have hp : chiralProjPlus = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralProjPlus, γ52E_eq]; norm_num
  have hm : chiralProjMinus = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralProjMinus, γ52E_eq]; norm_num
  rw [hp, hm, γ52E_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

/-- Exact 2D Minkowski Clifford algebra `{γ^μ, γ^ν} = 2 η^{μν} I₂`. -/
theorem γ2M_clifford (μ ν : Fin 2) :
    γ2M μ * γ2M ν + γ2M ν * γ2M μ =
      (2 * minkMetric2D μ ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ2M, minkMetric2D] <;> ring

theorem γ52M_eq : γ52M = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [γ52M, γ2M]
theorem γ52M_sq : γ52M * γ52M = 1 := by
  rw [γ52M_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem γ52M_anticomm (μ : Fin 2) : γ52M * γ2M μ + γ2M μ * γ52M = 0 := by
  rw [γ52M_eq]; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [γ2M]

/-- Exact 2D Minkowski spinor duality `γ^μ γ₅ = -∑_ν ε^{μν} η_{νν} γ^ν`. -/
theorem γ2M_mul_γ52M_duality (μ : Fin 2) :
    γ2M μ * γ52M = -∑ ν : Fin 2, (eps2D μ ν * minkMetric2D ν ν) • γ2M ν := by
  rw [γ52M_eq]; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ2M, eps2D, eps2DR, minkMetric2D, Fin.sum_univ_two]

/-- Exact Wick rotation linking Euclidean and Minkowski 2D Dirac matrices. -/
theorem γ2M_wick_rotation :
    γ2M 0 = γ2E 0 ∧ γ2M 1 = (-Complex.I) • γ2E 1 ∧ γ52M = γ52E := by
  rw [γ52M_eq, γ52E_eq]
  refine ⟨rfl, ?_, rfl⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [γ2M, γ2E]

/-! ### 2. 2D Hodge Gauge Decomposition & Exact Analytic Chiral Decoupling -/

/-- Standard basis vector `e_μ` in `ℝ²` (`Fin 2 → ℝ`). -/
def eBasis2D (μ : Fin 2) : Fin 2 → ℝ := Pi.single μ 1

/-- Coordinate directional derivative `∂_μ f(x) = Df(x)(e_μ)` on `ℝ²`. -/
def pderiv2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Fin 2) (f : (Fin 2 → ℝ) → E) (x : Fin 2 → ℝ) : E :=
  fderiv ℝ f x (eBasis2D μ)

/-- 2D Laplacian `Δφ = ∂₀² φ + ∂₁² φ`. -/
def laplacian2D (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  pderiv2D 0 (pderiv2D 0 φ) x + pderiv2D 1 (pderiv2D 1 φ) x

/-- 2D Hodge gauge field `A_μ = ∂_μ χ + ∑_ν ε_{μν} ∂_ν φ`. -/
def hodgeGaugeField (χ φ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  pderiv2D μ χ x + ∑ ν : Fin 2, eps2DR μ ν * pderiv2D ν φ x

/-- 2D Abelian field strength `F_{01} = ∂₀ A₁ - ∂₁ A₀`. -/
def fieldStrength2D (A : Fin 2 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  pderiv2D 0 (A 1) x - pderiv2D 1 (A 0) x

private lemma pderiv2D_pderiv2D_eq {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (μ ν : Fin 2) :
    pderiv2D μ (pderiv2D ν f) x = fderiv ℝ (fderiv ℝ f) x (eBasis2D μ) (eBasis2D ν) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℝ ℝ (eBasis2D ν)) (fderiv ℝ f y))
      ((ContinuousLinearMap.apply ℝ ℝ (eBasis2D ν)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (eBasis2D ν)).hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ (fun y => (ContinuousLinearMap.apply ℝ ℝ (eBasis2D ν)) (fderiv ℝ f y)) x
    (eBasis2D μ) = _
  rw [hcomp.fderiv]; rfl

/-- Clairaut symmetry of mixed second directional derivatives `∂₀ ∂₁ f = ∂₁ ∂₀ f` for `C²` maps. -/
theorem pderiv2D_comm {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    pderiv2D 0 (pderiv2D 1 f) x = pderiv2D 1 (pderiv2D 0 f) x := by
  rw [pderiv2D_pderiv2D_eq hf 0 1, pderiv2D_pderiv2D_eq hf 1 0]
  exact hf.isSymmSndFDerivAt (by simp) (eBasis2D 0) (eBasis2D 1)

private lemma hodgeGaugeField_zero (χ φ : (Fin 2 → ℝ) → ℝ) :
    hodgeGaugeField χ φ 0 = fun x => pderiv2D 0 χ x + pderiv2D 1 φ x := by
  funext x; simp [hodgeGaugeField, Fin.sum_univ_two, eps2DR]

private lemma hodgeGaugeField_one (χ φ : (Fin 2 → ℝ) → ℝ) :
    hodgeGaugeField χ φ 1 = fun x => pderiv2D 1 χ x - pderiv2D 0 φ x := by
  funext x; simp [hodgeGaugeField, Fin.sum_univ_two, eps2DR, sub_eq_add_neg]

private lemma differentiableAt_pderiv2D {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (μ : Fin 2) : DifferentiableAt ℝ (pderiv2D μ f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (eBasis2D μ)).differentiableAt).comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- **Exact 2D Hodge Field Strength Identity (`F_{01} = -Δφ`):**
for `C²` potentials `χ, φ`, the pure-gauge part `∂_μ χ` cancels by Clairaut symmetry. -/
theorem fieldStrength2D_hodgeGaugeField {χ φ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hχ : ContDiffAt ℝ 2 χ x) (hφ : ContDiffAt ℝ 2 φ x) :
    fieldStrength2D (hodgeGaugeField χ φ) x = -laplacian2D φ x := by
  have hsub : pderiv2D 0 (hodgeGaugeField χ φ 1) x =
      pderiv2D 0 (pderiv2D 1 χ) x - pderiv2D 0 (pderiv2D 0 φ) x := by
    rw [hodgeGaugeField_one]
    change fderiv ℝ (pderiv2D 1 χ - pderiv2D 0 φ) x (eBasis2D 0) = _
    rw [fderiv_sub (differentiableAt_pderiv2D hχ 1) (differentiableAt_pderiv2D hφ 0)]; rfl
  have hadd : pderiv2D 1 (hodgeGaugeField χ φ 0) x =
      pderiv2D 1 (pderiv2D 0 χ) x + pderiv2D 1 (pderiv2D 1 φ) x := by
    rw [hodgeGaugeField_zero]
    change fderiv ℝ (pderiv2D 0 χ + pderiv2D 1 φ) x (eBasis2D 1) = _
    rw [fderiv_add (differentiableAt_pderiv2D hχ 0) (differentiableAt_pderiv2D hφ 1)]; rfl
  unfold fieldStrength2D laplacian2D
  rw [hsub, hadd, pderiv2D_comm hχ]; ring

/-- **Exact Lorentz / Landau Gauge Identity (`∂₀ A₀ + ∂₁ A₁ = 0`):**
when `χ = 0`, the transverse Hodge potential `A_μ = ε_{μν} ∂_ν φ` is divergence-free. -/
theorem hodgeGaugeField_lorentzGauge {φ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    pderiv2D 0 (hodgeGaugeField (fun _ => 0) φ 0) x +
      pderiv2D 1 (hodgeGaugeField (fun _ => 0) φ 1) x = 0 := by
  have hz : ∀ μ, pderiv2D μ (fun _ : Fin 2 → ℝ => (0 : ℝ)) = fun _ => 0 := fun μ => by
    funext y; simp [pderiv2D]
  rw [hodgeGaugeField_zero, hodgeGaugeField_one, hz 0, hz 1]
  simp only [zero_add, zero_sub]
  change pderiv2D 0 (pderiv2D 1 φ) x + fderiv ℝ (-pderiv2D 0 φ) x (eBasis2D 1) = 0
  rw [fderiv_neg]; change pderiv2D 0 (pderiv2D 1 φ) x - pderiv2D 1 (pderiv2D 0 φ) x = 0
  rw [pderiv2D_comm hφ, sub_self]

/-- Chiral gauge matrix `e^{i e χ + e φ γ₅} = e^{i e χ} (cosh(e φ) I₂ + sinh(e φ) γ₅)`. -/
def chiralGaugeMat (e χ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Complex.I * ((e * χ : ℝ) : ℂ)) •
    ((Real.cosh (e * φ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sinh (e * φ) : ℂ) • γ52E)

/-- Explicit diagonal form `chiralGaugeMat e χ φ = diag(e^{i e χ + e φ}, e^{i e χ - e φ})`. -/
theorem chiralGaugeMat_eq_diag (e χ φ : ℝ) :
    chiralGaugeMat e χ φ =
      !![Complex.exp (Complex.I * ((e * χ : ℝ) : ℂ) + ((e * φ : ℝ) : ℂ)), 0;
         0, Complex.exp (Complex.I * ((e * χ : ℝ) : ℂ) - ((e * φ : ℝ) : ℂ))] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chiralGaugeMat, γ52E_eq]
  · rw [← Complex.exp_add]
  · rw [← sub_eq_add_neg, Complex.cosh_sub_sinh, ← Complex.exp_add, sub_eq_add_neg]

theorem chiralGaugeMat_mul (e χ₁ φ₁ χ₂ φ₂ : ℝ) :
    chiralGaugeMat e χ₁ φ₁ * chiralGaugeMat e χ₂ φ₂ =
      chiralGaugeMat e (χ₁ + χ₂) (φ₁ + φ₂) := by
  rw [chiralGaugeMat_eq_diag, chiralGaugeMat_eq_diag, chiralGaugeMat_eq_diag]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [← Complex.exp_add]; congr 1; ring

theorem chiralGaugeMat_zero (e : ℝ) : chiralGaugeMat e 0 0 = 1 := by
  rw [chiralGaugeMat_eq_diag]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact chirality-flip commutation `γ_μ e^{i e χ + e φ γ₅} = e^{i e χ - e φ γ₅} γ_μ`. -/
theorem γ2E_mul_chiralGaugeMat (μ : Fin 2) (e χ φ : ℝ) :
    γ2E μ * chiralGaugeMat e χ φ = chiralGaugeMat e χ (-φ) * γ2E μ := by
  rw [chiralGaugeMat_eq_diag, chiralGaugeMat_eq_diag]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ2E, sub_eq_add_neg] <;> ring

/-- 2D Euclidean gauged massless Dirac operator `D_A ψ = ∑_μ γ_μ (∂_μ - i e A_μ) ψ`. -/
def diracOp2E (e : ℝ) (A : Fin 2 → (Fin 2 → ℝ) → ℝ)
    (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ∑ μ : Fin 2, (γ2E μ).mulVec (pderiv2D μ ψ x - (Complex.I * ((e * A μ x : ℝ) : ℂ)) • ψ x)

/-- 2D Euclidean free massless Dirac operator `D₀ ψ₀ = ∑_μ γ_μ ∂_μ ψ₀`. -/
def freeDiracOp2E (ψ₀ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ∑ μ : Fin 2, (γ2E μ).mulVec (pderiv2D μ ψ₀ x)

private lemma pderiv2D_spinor_component (μ i : Fin 2) (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ))
    {x : Fin 2 → ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    pderiv2D μ ψ x i = pderiv2D μ (fun y => ψ y i) x := by
  have hcomp : HasFDerivAt
      (fun y => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i) (ψ y))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i).comp (fderiv ℝ ψ x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp x hψ.hasFDerivAt
  change (fderiv ℝ ψ x (eBasis2D μ)) i =
    fderiv ℝ (fun y => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i) (ψ y)) x
      (eBasis2D μ)
  rw [hcomp.fderiv]; rfl

private lemma hasFDerivAt_chiral_component (e s : ℝ) {χ φ : (Fin 2 → ℝ) → ℝ}
    {f : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt
      (fun y => Complex.exp (Complex.I * ((e * χ y : ℝ) : ℂ) + s * ((e * φ y : ℝ) : ℂ)) * f y)
      (Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) + s * ((e * φ x : ℝ) : ℂ)) • fderiv ℝ f x +
        f x • (Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) + s * ((e * φ x : ℝ) : ℂ)) •
          ((Complex.I * (e : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ χ x)) +
            ((s * e : ℝ) : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))))) x := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt).const_mul (Complex.I * (e : ℂ))
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).const_mul ((s * e : ℝ) : ℂ)
  have hexp : HasFDerivAt
      (fun y => Complex.exp (Complex.I * ((e * χ y : ℝ) : ℂ) + s * ((e * φ y : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) + s * ((e * φ x : ℝ) : ℂ)) •
        ((Complex.I * (e : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ χ x)) +
          ((s * e : ℝ) : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ φ x)))) x := by
    have hce := (h1.add h2).cexp
    dsimp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply] at hce
    have hfeq : (fun y => Complex.exp ((Complex.I * (e : ℂ)) * (χ y : ℂ) +
        ((s * e : ℝ) : ℂ) * (φ y : ℂ))) =
        fun y => Complex.exp (Complex.I * ((e * χ y : ℝ) : ℂ) + s * ((e * φ y : ℝ) : ℂ)) := by
      funext y; congr 1; push_cast; ring
    rw [hfeq] at hce
    have heq : Complex.exp ((Complex.I * (e : ℂ)) * (χ x : ℂ) + ((s * e : ℝ) : ℂ) * (φ x : ℂ)) =
        Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) + s * ((e * φ x : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rwa [heq] at hce
  exact hexp.mul hf.hasFDerivAt

/-- **Exact 2D Chiral Gauge Decoupling of the Massless Dirac Operator:**
`γ_μ (∂_μ - i e A_μ) (e^{i e χ + e φ γ₅} ψ₀) = e^{i e χ - e φ γ₅} (γ_μ ∂_μ ψ₀)` for
`A_μ = ∂_μ χ + ε_{μν} ∂_ν φ` and differentiable `χ, φ, ψ₀`. -/
theorem diracOp2E_chiral_decoupling (e : ℝ) {χ φ : (Fin 2 → ℝ) → ℝ}
    {ψ₀ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} {x : Fin 2 → ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hφ : DifferentiableAt ℝ φ x) (hψ₀ : DifferentiableAt ℝ ψ₀ x) :
    diracOp2E e (hodgeGaugeField χ φ)
        (fun y => (chiralGaugeMat e (χ y) (φ y)).mulVec (ψ₀ y)) x =
      (chiralGaugeMat e (χ x) (-φ x)).mulVec (freeDiracOp2E ψ₀ x) := by
  let ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun y => (chiralGaugeMat e (χ y) (φ y)).mulVec (ψ₀ y)
  have hψ₀_comp : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => ψ₀ y i) x := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i).differentiableAt).comp x hψ₀
  have hψ_0 : (fun y => ψ y 0) = fun y =>
      Complex.exp (Complex.I * ((e * χ y : ℝ) : ℂ) + (1 : ℝ) * ((e * φ y : ℝ) : ℂ)) * ψ₀ y 0 := by
    funext y; simp [ψ, chiralGaugeMat_eq_diag, dotProduct, Fin.sum_univ_two]
  have hψ_1 : (fun y => ψ y 1) = fun y =>
      Complex.exp (Complex.I * ((e * χ y : ℝ) : ℂ) + (-1 : ℝ) * ((e * φ y : ℝ) : ℂ)) * ψ₀ y 1 := by
    funext y; simp [ψ, chiralGaugeMat_eq_diag, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hd0 := hasFDerivAt_chiral_component e 1 hχ hφ (hψ₀_comp 0)
  have hd1 := hasFDerivAt_chiral_component e (-1) hχ hφ (hψ₀_comp 1)
  have hψ_diff : DifferentiableAt ℝ ψ x := differentiableAt_pi.mpr fun i => by
    fin_cases i
    · change DifferentiableAt ℝ (fun y => ψ y 0) x; rw [hψ_0]; exact hd0.differentiableAt
    · change DifferentiableAt ℝ (fun y => ψ y 1) x; rw [hψ_1]; exact hd1.differentiableAt
  have hp0 : ∀ μ : Fin 2, pderiv2D μ ψ x 0 =
      Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) + ((e * φ x : ℝ) : ℂ)) *
        (pderiv2D μ ψ₀ x 0 + ψ₀ x 0 * (Complex.I * (e : ℂ) * ((pderiv2D μ χ x : ℝ) : ℂ) +
          (e : ℂ) * ((pderiv2D μ φ x : ℝ) : ℂ))) := fun μ => by
    rw [pderiv2D_spinor_component μ 0 ψ hψ_diff, hψ_0, pderiv2D, hd0.fderiv,
      pderiv2D_spinor_component μ 0 ψ₀ hψ₀]
    simp only [pderiv2D, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
    ring
  have hp1 : ∀ μ : Fin 2, pderiv2D μ ψ x 1 =
      Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) - ((e * φ x : ℝ) : ℂ)) *
        (pderiv2D μ ψ₀ x 1 + ψ₀ x 1 * (Complex.I * (e : ℂ) * ((pderiv2D μ χ x : ℝ) : ℂ) -
          (e : ℂ) * ((pderiv2D μ φ x : ℝ) : ℂ))) := fun μ => by
    rw [pderiv2D_spinor_component μ 1 ψ hψ_diff, hψ_1, pderiv2D, hd1.fderiv,
      pderiv2D_spinor_component μ 1 ψ₀ hψ₀]
    simp only [pderiv2D, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    rw [← sub_eq_add_neg]; push_cast; ring
  have hψ0val : ψ x 0 =
      Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) + ((e * φ x : ℝ) : ℂ)) * ψ₀ x 0 := by
    simpa using congrFun hψ_0 x
  have hψ1val : ψ x 1 =
      Complex.exp (Complex.I * ((e * χ x : ℝ) : ℂ) - ((e * φ x : ℝ) : ℂ)) * ψ₀ x 1 := by
    simpa [sub_eq_add_neg] using congrFun hψ_1 x
  change diracOp2E e (hodgeGaugeField χ φ) ψ x = _
  ext i; fin_cases i
  · simp [diracOp2E, freeDiracOp2E, Fin.sum_univ_two, γ2E, chiralGaugeMat_eq_diag,
      dotProduct, hodgeGaugeField_zero, hodgeGaugeField_one, hp1 0, hp1 1, hψ1val, sub_eq_add_neg]
    linear_combination Complex.exp (Complex.I * (e * χ x) + -(e * φ x)) * ψ₀ x 1 * e *
      ((pderiv2D 0 φ x : ℝ) : ℂ) * Complex.I_mul_I.symm
  · simp [diracOp2E, freeDiracOp2E, Fin.sum_univ_two, γ2E, chiralGaugeMat_eq_diag,
      dotProduct, hodgeGaugeField_zero, hodgeGaugeField_one, hp0 0, hp0 1, hψ0val, sub_eq_add_neg]
    linear_combination (-Complex.exp (Complex.I * (e * χ x) + e * φ x) * ψ₀ x 0 * e *
      ((pderiv2D 0 φ x : ℝ) : ℂ)) * Complex.I_mul_I.symm

/-! ### 3. Exact 1-Loop Vacuum Polarization, Schwinger Mass & 2D Fujikawa Axial Anomaly -/

/-- Exact Schwinger photon mass `m_γ = |e| / √π`. -/
def schwingerMass (e : ℝ) : ℝ := |e| / Real.sqrt Real.pi
theorem schwingerMass_nonneg (e : ℝ) : 0 ≤ schwingerMass e := by unfold schwingerMass; positivity
theorem schwingerMass_pos {e : ℝ} (he : e ≠ 0) : 0 < schwingerMass e :=
  div_pos (abs_pos.mpr he) (Real.sqrt_pos.mpr Real.pi_pos)
theorem schwingerMass_sq (e : ℝ) : schwingerMass e ^ 2 = e ^ 2 / Real.pi := by
  unfold schwingerMass; rw [div_pow, sq_abs, Real.sq_sqrt Real.pi_pos.le]

/-- Squared Euclidean 2-momentum norm `k² = k₀² + k₁²`. -/
def normSq2D (k : Fin 2 → ℝ) : ℝ := k 0 ^ 2 + k 1 ^ 2

/-- Exact gauge-invariant 1-loop 2D Euclidean scalar vacuum polarization from the Feynman-parameter
integral `Π(k², m) = (e² / π) ∫₀¹ x (1 - x) / (m² + x (1 - x) k²) dx`. -/
def vacuumPolScalar (e ksq m : ℝ) : ℝ :=
  (e ^ 2 / Real.pi) * ∫ x in (0 : ℝ)..1, (x * (1 - x)) / (m ^ 2 + x * (1 - x) * ksq)

/-- Exact gauge-invariant 1-loop 2D Euclidean vacuum polarization tensor
`Π_{μν}(k, m) = (k² δ_{μν} - k_μ k_ν) Π(k², m)`. -/
def vacuumPolTensor (e : ℝ) (k : Fin 2 → ℝ) (m : ℝ) (μ ν : Fin 2) : ℝ :=
  ((if μ = ν then normSq2D k else 0) - k μ * k ν) * vacuumPolScalar e (normSq2D k) m

/-- Exact 2D transverse Ward identity `∑_μ k_μ Π_{μν}(k, m) = 0`. -/
theorem vacuumPolTensor_ward_left (e : ℝ) (k : Fin 2 → ℝ) (m : ℝ) (ν : Fin 2) :
    ∑ μ : Fin 2, k μ * vacuumPolTensor e k m μ ν = 0 := by
  fin_cases ν <;> simp [vacuumPolTensor, normSq2D, Fin.sum_univ_two] <;> ring

/-- Exact 2D transverse Ward identity `∑_ν Π_{μν}(k, m) k_ν = 0`. -/
theorem vacuumPolTensor_ward_right (e : ℝ) (k : Fin 2 → ℝ) (m : ℝ) (μ : Fin 2) :
    ∑ ν : Fin 2, vacuumPolTensor e k m μ ν * k ν = 0 := by
  fin_cases μ <;> simp [vacuumPolTensor, normSq2D, Fin.sum_univ_two] <;> ring

theorem vacuumPolTensor_symm (e : ℝ) (k : Fin 2 → ℝ) (m : ℝ) (μ ν : Fin 2) :
    vacuumPolTensor e k m μ ν = vacuumPolTensor e k m ν μ := by
  unfold vacuumPolTensor
  by_cases h : μ = ν
  · subst h; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

/-- **Exact 1-Loop Massless 2D Vacuum Polarization (`Π(k², 0) = e² / (π k²)`).** -/
theorem vacuumPolScalar_massless (e : ℝ) {ksq : ℝ} (hk : ksq ≠ 0) :
    vacuumPolScalar e ksq 0 = e ^ 2 / (Real.pi * ksq) := by
  unfold vacuumPolScalar
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      (x * (1 - x)) / ((0 : ℝ) ^ 2 + x * (1 - x) * ksq) = ksq⁻¹ := by
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ (1 : ℝ) by rw [ae_iff]; simp] with x hx1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    rw [zero_pow two_ne_zero, zero_add]; field_simp [hx0, h1x, hk]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]; field_simp [Real.pi_ne_zero, hk]

/-- **Exact Schwinger Photon Mass Pole (`k² + k² Π(k², 0) = k² + m_γ²`).** -/
theorem dressed_photon_inv_prop_massless (e : ℝ) {ksq : ℝ} (hk : ksq ≠ 0) :
    ksq + ksq * vacuumPolScalar e ksq 0 = ksq + schwingerMass e ^ 2 := by
  rw [vacuumPolScalar_massless e hk, schwingerMass_sq]; field_simp [Real.pi_ne_zero, hk]

/-- **Exact Massive Zero-Momentum Limit (`Π(0, m) = e² / (6π m²)`).** -/
theorem vacuumPolScalar_zero_mom (e : ℝ) {m : ℝ} (hm : m ≠ 0) :
    vacuumPolScalar e 0 m = e ^ 2 / (6 * Real.pi * m ^ 2) := by
  unfold vacuumPolScalar
  have hrew : (fun x : ℝ => (x * (1 - x)) / (m ^ 2 + x * (1 - x) * 0)) =
      fun x : ℝ => (m ^ 2)⁻¹ * (x - x ^ 2) := by
    funext x; simp only [mul_zero, add_zero, div_eq_inv_mul]; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t ^ 3 / 3) (x - x ^ 2) x := fun x _ =>
    (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by simp)).sub
      (((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by simp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub (continuous_pow 2)).intervalIntegrable 0 1)]
  norm_num; field_simp [Real.pi_ne_zero, hm]

/-- Leading-order spin-curvature factor `(4π t)⁻¹ exp(t e F γ₅)` of the 2D heat kernel at the
diagonal (omitting the scalar orbital factor `t e F / sinh(t e F) = 1 + O((t e F)²)`). -/
def heatKernelDiag2D (t e F : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((4 * Real.pi * t : ℝ)⁻¹ : ℝ) : ℂ) •
    ((Real.cosh (t * e * F) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Real.sinh (t * e * F) : ℂ) • γ52E)

/-- Exact Lichnerowicz spin-curvature coupling `(1/2)(-i e F)[γ₀, γ₁] = (e F) γ₅`. -/
theorem lichnerowicz_spin_curvature_2D (e F : ℝ) :
    ((1 / 2 : ℂ) * (-Complex.I * ((e * F : ℝ) : ℂ))) • (γ2E 0 * γ2E 1 - γ2E 1 * γ2E 0) =
      ((e * F : ℝ) : ℂ) • γ52E := by
  rw [γ2E_commutator, smul_smul]; congr 1
  linear_combination ((e * F : ℝ) : ℂ) * Complex.I_mul_I.symm

/-- Chiral trace of the leading spin-curvature factor:
`tr(γ₅ (4π t)⁻¹ exp(t e F γ₅)) = sinh(t e F) / (2π t)`. -/
theorem trace_γ52E_heatKernelDiag2D (t e F : ℝ) :
    Matrix.trace (γ52E * heatKernelDiag2D t e F) =
      ((Real.sinh (t * e * F) / (2 * Real.pi * t) : ℝ) : ℂ) := by
  unfold heatKernelDiag2D; rw [γ52E_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero,
    one_mul, zero_mul, add_zero, zero_add, mul_neg, neg_mul]
  push_cast; field_simp [Real.pi_ne_zero]; ring

/-- **Small-Proper-Time Limit (`t → 0`) of the 2D Chiral Trace Density:**
`tr(γ₅ (4π t)⁻¹ exp(t e F γ₅)) → e F / (2π)`. -/
theorem tendsto_fujikawa_chiral_anomaly_2D (e F : ℝ) :
    Tendsto (fun t : ℝ => Real.sinh (t * e * F) / (2 * Real.pi * t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (e * F / (2 * Real.pi))) := by
  have hpos : HasDerivAt (fun t : ℝ => Real.exp (t * (e * F))) (e * F) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (e * F)).exp).congr_deriv (by simp)
  have hneg : HasDerivAt (fun t : ℝ => Real.exp (-(t * (e * F)))) (-(e * F)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (e * F)).neg).exp).congr_deriv (by simp)
  have hd : HasDerivAt (fun t : ℝ => Real.sinh (t * e * F)) (e * F) 0 := by
    have hsub : HasDerivAt (fun t : ℝ => (Real.exp (t * (e * F)) - Real.exp (-(t * (e * F)))) / 2)
        (e * F) 0 := ((hpos.sub hneg).div_const 2).congr_deriv (by ring)
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [Real.sinh_eq, mul_assoc])
  have hslope : Tendsto (fun t : ℝ => Real.sinh (t * e * F) / t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (e * F)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr'
      (eventually_nhdsWithin_of_forall fun t _ => by simp [slope_def_field, Real.sinh_zero])
  exact (hslope.div_const (2 * Real.pi)).congr'
    (eventually_nhdsWithin_of_forall fun t _ => by ring)

/-- Exact 1D periodic integration by parts `-∫₀^L f(x) f''(x) dx = ∫₀^L (f'(x))² dx`. -/
theorem integral_neg_mul_second_deriv_periodic {L : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt f' (f'' x) x)
    (hint1 : IntervalIntegrable (fun x => f' x ^ 2) volume 0 L)
    (hint2 : IntervalIntegrable (fun x => f x * f'' x) volume 0 L)
    (hper_f : f L = f 0) (hper_f' : f' L = f' 0) :
    -(∫ x in (0 : ℝ)..L, f x * f'' x) = ∫ x in (0 : ℝ)..L, f' x ^ 2 := by
  have hprod : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t => f t * f' t) (f' x ^ 2 + f x * f'' x) x := fun x hx =>
    ((hf x hx).mul (hf' x hx)).congr_deriv (by ring)
  have hzero : ∫ x in (0 : ℝ)..L, (f' x ^ 2 + f x * f'' x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2), hper_f, hper_f',
      sub_self]
  rw [intervalIntegral.integral_add hint1 hint2] at hzero; linarith

/-- Exact 1D periodic integral of a derivative vanishes: `∫₀^L f'(x) dx = 0`. -/
theorem integral_deriv_periodic_eq_zero {L : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 L) (hper : f L = f 0) :
    ∫ x in (0 : ℝ)..L, f' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hint, hper, sub_self]

/-- **Exact 2D Atiyah–Singer / Chiral Anomaly Flux Quantization on `T² = [0, L₀] × [0, L₁]`:**
for constant-curvature flux `F₀ = 2π Q / (e L₀ L₁)` (`Q : ℤ`) plus any zero-integral periodic
fluctuation `δF`, `(e / (2π)) ∫_{T²} (F₀ + δF) = Q`. -/
theorem torus_chiral_anomaly_quantized {L₀ L₁ e : ℝ} (hL₀ : L₀ ≠ 0) (hL₁ : L₁ ≠ 0) (he : e ≠ 0)
    (Q : ℤ) (δF : ℝ → ℝ → ℝ)
    (hδF_int : ∀ x₀, IntervalIntegrable (δF x₀) volume 0 L₁)
    (hδF_outer : IntervalIntegrable (fun x₀ => ∫ x₁ in (0 : ℝ)..L₁, δF x₀ x₁) volume 0 L₀)
    (hδF_zero : ∫ x₀ in (0 : ℝ)..L₀, ∫ x₁ in (0 : ℝ)..L₁, δF x₀ x₁ = 0) :
    (e / (2 * Real.pi)) *
      ∫ x₀ in (0 : ℝ)..L₀, ∫ x₁ in (0 : ℝ)..L₁,
        (2 * Real.pi * (Q : ℝ) / (e * L₀ * L₁) + δF x₀ x₁) = (Q : ℝ) := by
  have hinner : ∀ x₀, (∫ x₁ in (0 : ℝ)..L₁, (2 * Real.pi * (Q : ℝ) / (e * L₀ * L₁) + δF x₀ x₁)) =
      2 * Real.pi * (Q : ℝ) / (e * L₀) + ∫ x₁ in (0 : ℝ)..L₁, δF x₀ x₁ := fun x₀ => by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hδF_int x₀),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    congr 1; field_simp [hL₀, hL₁, he]
  simp_rw [hinner]
  rw [intervalIntegral.integral_add intervalIntegrable_const hδF_outer,
    intervalIntegral.integral_const, hδF_zero, add_zero, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero, hL₀, he]

/-- **Exact Fujikawa Chiral-Interpolation Integral:**
`∫₀¹ 2 (e / (2π)) (1 - s) (-e I_lap) ds = (e² / (2π)) I_grad` whenever `-I_lap = I_grad`. -/
theorem fujikawa_effective_action_shift (e I_lap I_grad : ℝ) (hgreen : -I_lap = I_grad) :
    (∫ s in (0 : ℝ)..1, 2 * (e / (2 * Real.pi)) * (1 - s) * (-(e * I_lap))) =
      (e ^ 2 / (2 * Real.pi)) * I_grad := by
  have hrew : (fun s : ℝ => 2 * (e / (2 * Real.pi)) * (1 - s) * (-(e * I_lap))) =
      fun s : ℝ => (e ^ 2 / Real.pi * (-I_lap)) * (1 - s) := by funext s; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - s) s :=
    fun s _ => (hasDerivAt_id s).sub (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by simp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1), hgreen]
  norm_num; ring

/-- Summary theorem for the 2D Schwinger model Dirac algebra, chiral decoupling, exact 1-loop
vacuum polarization, Schwinger photon mass, and 2D Fujikawa axial anomaly. -/
theorem schwinger_anomaly_master :
    (∀ μ ν : Fin 2, γ2E μ * γ2E ν + γ2E ν * γ2E μ =
      if μ = ν then (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) ∧
    (γ52E * γ52E = 1 ∧ ∀ μ : Fin 2, γ52E * γ2E μ + γ2E μ * γ52E = 0) ∧
    (∀ μ : Fin 2, γ52E * γ2E μ = Complex.I • ∑ ν : Fin 2, eps2D μ ν • γ2E ν) ∧
    (∀ (e : ℝ) (k : Fin 2 → ℝ) (m : ℝ) (ν : Fin 2),
      ∑ μ : Fin 2, k μ * vacuumPolTensor e k m μ ν = 0) ∧
    (∀ (e ksq : ℝ), ksq ≠ 0 →
      vacuumPolScalar e ksq 0 = e ^ 2 / (Real.pi * ksq) ∧
      ksq + ksq * vacuumPolScalar e ksq 0 = ksq + schwingerMass e ^ 2) ∧
    (∀ (e F : ℝ),
      Tendsto (fun t : ℝ => Real.sinh (t * e * F) / (2 * Real.pi * t))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (e * F / (2 * Real.pi)))) :=
  ⟨γ2E_clifford, ⟨γ52E_sq, γ52E_anticomm⟩, γ52E_mul_γ2E_duality, vacuumPolTensor_ward_left,
    fun e _ hk => ⟨vacuumPolScalar_massless e hk, dressed_photon_inv_prop_massless e hk⟩,
    tendsto_fujikawa_chiral_anomaly_2D⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D
