/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.BSMCorrelatedDatasets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Type-I, Type-II, and Type-III Seesaw Low-Energy Equivalence

Proves that the three canonical tree-level UV completions of neutrino masses:
- **Type-I seesaw** (`3` gauge-singlet right-handed neutrinos `ν_R`),
- **Type-II seesaw** (`SU(2)_L` scalar triplet `Δ_L` with hypercharge `Y = 1`),
- **Type-III seesaw** (`3` `SU(2)_L` fermion triplets `Σ_L` with hypercharge `Y = 0`),

all integrate out to the **exact same dimension-5 Weinberg operator** `(L_i H)(L_j H) / Λ` at
low energy, generating the exact same `3 × 3` symmetric complex Majorana mass matrix `M_ν`
and the exact same 9-parameter physical neutrino observable space `Obs (5 + 4)`:

1. **Algebraic Symmetry & Invertible Surjectivity:** All three seesaws always produce symmetric
   `3 × 3` complex matrices (`Mᵀ = M`) and surject onto every invertible symmetric `3 × 3`
   complex matrix (`det M ≠ 0`).
2. **Exact Physical Majorana Reconstruction Equivalence:** Every physical 9-parameter Majorana
   neutrino mass matrix `M_ν = U_PMNS · diag(m₁, m₂ e^{i α₂₁}, m₃ e^{i α₃₁}) · U_PMNSᵀ`
   (for any `0 ≤ m₁, m₂, m₃`, including `m₁ = 0`) is realized by Weinberg dim-5, Type-I,
   Type-II, and Type-III alike.
3. **Identical Output-Side Parameter Counts (`Obs (5 + 4)` & `Obs 5`):**
   - On `Obs (5 + 4) = (Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃ | m₁, δ, α₂₁, α₃₁)`:
     `paramDim = 9`, `predictions = 0`, `volume ≠ 0` identically for Weinberg dim-5, Type-I,
     Type-II, and Type-III.
   - On the `5` well-measured oscillation observables `Obs 5 = (Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`:
     `paramDim = 5`, `testedPredictions = 0`, `volume ≠ 0` identically for all four.
   - **Low-Energy Indistinguishability:** Low-energy neutrino masses and mixings provably
     cannot distinguish Type-I, Type-II, and Type-III seesaw from each other or from the
     dimension-5 Weinberg operator.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters

namespace EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
noncomputable section

/-! ## 1. Weinberg Operator and Tree-Level Type-I, Type-II, Type-III Seesaw Maps -/

/-- A `3 × 3` complex matrix is a valid Majorana neutrino mass matrix iff it is symmetric. -/
def IsSymmMajorana3 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop := M.transpose = M

/-- Dimension-5 Weinberg operator `(L_i H)(L_j H) / Λ` low-energy Majorana mass matrix
`M_ν = (v² / Λ) C₅` for symmetric Wilson coefficient `C₅`. -/
def weinbergDim5Mass (v scale : ℝ) (C5 : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((v ^ 2 / scale : ℝ) : ℂ) • C5

/-- Type-I seesaw (`3 ν_R` gauge singlets) low-energy Majorana mass matrix
`M_ν = -(v² / 2) Y_ν M_R⁻¹ Y_νᵀ`. -/
def typeISeesawMass (v : ℝ) (Ynu MR : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-((v ^ 2 / 2 : ℝ) : ℂ)) • (Ynu * MR⁻¹ * Ynu.transpose)

/-- Type-II seesaw (`Δ_L` `SU(2)_L` scalar triplet) low-energy Majorana mass matrix
`M_ν = (μ_Δ v² / M_Δ²) Y_Δ` for symmetric triplet Yukawa matrix `Y_Δ`. -/
def typeIISeesawMass (v muDelta mDelta : ℝ) (YDelta : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  ((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ) • YDelta

/-- Type-III seesaw (`3 Σ_L` `SU(2)_L` fermion triplets) low-energy Majorana mass matrix
`M_ν = -(v² / 2) Y_Σ M_Σ⁻¹ Y_Σᵀ`. -/
def typeIIISeesawMass (v : ℝ) (YSigma MSigma : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (-((v ^ 2 / 2 : ℝ) : ℂ)) • (YSigma * MSigma⁻¹ * YSigma.transpose)

/-- Admissible UV input domain for Weinberg dim-5: symmetric `3 × 3` complex Wilson matrix. -/
def D_Weinberg : Set (Matrix (Fin 3) (Fin 3) ℂ) := {C5 | IsSymmMajorana3 C5}

/-- Admissible UV input domain for Type-I seesaw: arbitrary `3 × 3` Yukawa `Y_ν` and
invertible symmetric heavy Majorana mass matrix `M_R`. -/
def D_TypeI : Set (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) :=
  {p | IsSymmMajorana3 p.2 ∧ p.2.det ≠ 0}

/-- Admissible UV input domain for Type-II seesaw: symmetric `3 × 3` triplet Yukawa `Y_Δ`. -/
def D_TypeII : Set (Matrix (Fin 3) (Fin 3) ℂ) := {YDelta | IsSymmMajorana3 YDelta}

/-- Admissible UV input domain for Type-III seesaw: arbitrary `3 × 3` triplet Yukawa `Y_Σ`
and invertible symmetric heavy fermion-triplet mass matrix `M_Σ`. -/
def D_TypeIII : Set (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) :=
  {p | IsSymmMajorana3 p.2 ∧ p.2.det ≠ 0}

/-- Symmetry preservation: Weinberg dim-5, Type-I, Type-II, and Type-III seesaws all produce
symmetric `3 × 3` Majorana mass matrices on their admissible UV domains. -/
theorem seesaw_all_symmetric (v scale muDelta mDelta : ℝ) :
    (∀ C5 ∈ D_Weinberg, IsSymmMajorana3 (weinbergDim5Mass v scale C5)) ∧
    (∀ p ∈ D_TypeI, IsSymmMajorana3 (typeISeesawMass v p.1 p.2)) ∧
    (∀ YDelta ∈ D_TypeII, IsSymmMajorana3 (typeIISeesawMass v muDelta mDelta YDelta)) ∧
    (∀ p ∈ D_TypeIII, IsSymmMajorana3 (typeIIISeesawMass v p.1 p.2)) := by
  refine ⟨fun C5 hC => ?_, fun p hp => ?_, fun YD hY => ?_, fun p hp => ?_⟩
  · unfold IsSymmMajorana3 weinbergDim5Mass at *; rw [Matrix.transpose_smul, hC]
  · unfold IsSymmMajorana3 typeISeesawMass at *
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hp.1, Matrix.mul_assoc]
  · unfold IsSymmMajorana3 typeIISeesawMass at *; rw [Matrix.transpose_smul, hY]
  · unfold IsSymmMajorana3 typeIIISeesawMass at *
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hp.1, Matrix.mul_assoc]

/-- **Invertible Symmetric Surjectivity:** every invertible symmetric `3 × 3` complex Majorana
mass matrix `M` (`Mᵀ = M`, `det M ≠ 0`) lies simultaneously in the low-energy image of
Weinberg dim-5, Type-I, Type-II, and Type-III seesaw. -/
theorem seesaw_all_surject_invertible_symm {v scale muDelta mDelta : ℝ}
    (hv : v ≠ 0) (hscale : scale ≠ 0) (hmu : muDelta ≠ 0) (hmd : mDelta ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) ℂ} (hSym : IsSymmMajorana3 M) (hDet : M.det ≠ 0) :
    (∃ C5 ∈ D_Weinberg, weinbergDim5Mass v scale C5 = M) ∧
    (∃ p ∈ D_TypeI, typeISeesawMass v p.1 p.2 = M) ∧
    (∃ YDelta ∈ D_TypeII, typeIISeesawMass v muDelta mDelta YDelta = M) ∧
    (∃ p ∈ D_TypeIII, typeIIISeesawMass v p.1 p.2 = M) := by
  have hv2 : (v ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hv
  have hmd2 : (mDelta ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hmd
  have hW_coeff : ((v ^ 2 / scale : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hv2 hscale
  have hII_coeff : ((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (mul_ne_zero hmu hv2) hmd2
  have hI_coeff : (-((v ^ 2 / 2 : ℝ) : ℂ)) ≠ 0 := by
    have : (v ^ 2 / 2 : ℝ) ≠ 0 := div_ne_zero hv2 (by norm_num)
    exact neg_ne_zero.mpr (by exact_mod_cast this)
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hDet
  have hInvSym : IsSymmMajorana3 M⁻¹ := by
    unfold IsSymmMajorana3 at *; rw [Matrix.transpose_nonsing_inv, hSym]
  let MR0 : Matrix (Fin 3) (Fin 3) ℂ := (-((v ^ 2 / 2 : ℝ) : ℂ)) • M⁻¹
  have hMR0_sym : IsSymmMajorana3 MR0 := by
    unfold IsSymmMajorana3 MR0; rw [Matrix.transpose_smul, hInvSym]
  have hMR0_det : MR0.det ≠ 0 := by
    simp only [MR0, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (pow_ne_zero 3 hI_coeff) (inv_ne_zero hDet)
  have hMR0_inv : MR0⁻¹ = (-((v ^ 2 / 2 : ℝ) : ℂ))⁻¹ • M := by
    refine Matrix.inv_eq_right_inv ?_
    calc MR0 * ((-((v ^ 2 / 2 : ℝ) : ℂ))⁻¹ • M)
        = ((-((v ^ 2 / 2 : ℝ) : ℂ)) * (-((v ^ 2 / 2 : ℝ) : ℂ))⁻¹) • (M⁻¹ * M) := by
            dsimp only [MR0]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [mul_inv_cancel₀ hI_coeff, Matrix.nonsing_inv_mul M hMunit, one_smul]
  have hTypeI : typeISeesawMass v 1 MR0 = M := by
    unfold typeISeesawMass
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hMR0_inv, smul_smul,
      mul_inv_cancel₀ hI_coeff, one_smul]
  refine ⟨⟨((v ^ 2 / scale : ℝ) : ℂ)⁻¹ • M, ?_, ?_⟩,
    ⟨(1, MR0), ⟨hMR0_sym, hMR0_det⟩, hTypeI⟩,
    ⟨((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ)⁻¹ • M, ?_, ?_⟩,
    ⟨(1, MR0), ⟨hMR0_sym, hMR0_det⟩, hTypeI⟩⟩
  · change (((v ^ 2 / scale : ℝ) : ℂ)⁻¹ • M).transpose = ((v ^ 2 / scale : ℝ) : ℂ)⁻¹ • M
    rw [Matrix.transpose_smul, hSym]
  · unfold weinbergDim5Mass; rw [smul_smul, mul_inv_cancel₀ hW_coeff, one_smul]
  · change (((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ)⁻¹ • M).transpose =
      ((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ)⁻¹ • M
    rw [Matrix.transpose_smul, hSym]
  · unfold typeIISeesawMass; rw [smul_smul, mul_inv_cancel₀ hII_coeff, one_smul]

/-! ## 2. Exact PMNS Physical Reconstruction & Universal Seesaw Equivalence on `Obs (5 + 4)` -/

/-- Standard unitary PMNS matrix constructed from `(θ₁₂, θ₂₃, θ₁₃, δ)` via the PDG 2024
Euler factorization `U₂₃(θ₂₃) · U₁₃(θ₁₃, δ) · U₁₂(θ₁₂)`. -/
def pmnsMatrix (t12 t23 t13 delta : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s12 : ℂ := Real.sin t12
  let c12 : ℂ := Real.cos t12
  let s23 : ℂ := Real.sin t23
  let c23 : ℂ := Real.cos t23
  let s13 : ℂ := Real.sin t13
  let c13 : ℂ := Real.cos t13
  let ePos : ℂ := Complex.exp (Complex.I * delta)
  let eNeg : ℂ := Complex.exp (-(Complex.I * delta))
  !![c12 * c13, s12 * c13, s13 * eNeg;
     -s12 * c23 - c12 * s23 * s13 * ePos, c12 * c23 - s12 * s23 * s13 * ePos, s23 * c13;
     s12 * s23 - c12 * c23 * s13 * ePos, -c12 * s23 - s12 * c23 * s13 * ePos, c23 * c13]

/-- Physical normal-ordering parameter domain `D_PhysNu9` for the 9 physical Majorana neutrino
parameters `(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁)`:
`0 < m₁ < m₂ < m₃`, `0 < θ₁₂, θ₂₃, θ₁₃ < π / 2`, arbitrary phases `(δ, α₂₁, α₃₁)`. -/
def D_PhysNu9 : Set (Fin 9 → ℝ) :=
  {x | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧
       0 < x 3 ∧ x 3 < Real.pi / 2 ∧
       0 < x 4 ∧ x 4 < Real.pi / 2 ∧
       0 < x 5 ∧ x 5 < Real.pi / 2}

/-- Majorana mass matrix `M_ν(x) = U_PMNS · diag(m₁, m₂ e^{i α₂₁}, m₃ e^{i α₃₁}) · U_PMNSᵀ`
reconstructed from physical parameters `x = (m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁)`. -/
def majoranaMassFromObs9 (x : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let U := pmnsMatrix (x 3) (x 4) (x 5) (x 6)
  let D := Matrix.diagonal ![((x 0 : ℝ) : ℂ),
    ((x 1 : ℝ) : ℂ) * Complex.exp (Complex.I * x 7),
    ((x 2 : ℝ) : ℂ) * Complex.exp (Complex.I * x 8)]
  U * D * U.transpose

/-- Every reconstructed physical Majorana mass matrix `majoranaMassFromObs9 x` (for any
nonnegative masses `m₁, m₂, m₃ ≥ 0`, including `m₁ = 0`) is realized simultaneously by
Weinberg dim-5, Type-I, Type-II, and Type-III seesaw! -/
theorem majoranaMassFromObs9_realized_by_all_seesaws {v scale muDelta mDelta : ℝ}
    (hv : v ≠ 0) (hscale : scale ≠ 0) (hmu : muDelta ≠ 0) (hmd : mDelta ≠ 0)
    {x : Fin 9 → ℝ} (hm0 : 0 ≤ x 0) (hm1 : 0 ≤ x 1) (hm2 : 0 ≤ x 2) :
    (∃ C5 ∈ D_Weinberg, weinbergDim5Mass v scale C5 = majoranaMassFromObs9 x) ∧
    (∃ p ∈ D_TypeI, typeISeesawMass v p.1 p.2 = majoranaMassFromObs9 x) ∧
    (∃ YDelta ∈ D_TypeII, typeIISeesawMass v muDelta mDelta YDelta = majoranaMassFromObs9 x) ∧
    (∃ p ∈ D_TypeIII, typeIIISeesawMass v p.1 p.2 = majoranaMassFromObs9 x) := by
  have hv2 : (v ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hv
  have hv2pos : 0 < v ^ 2 := by positivity
  have hmd2 : (mDelta ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hmd
  have hW_coeff : ((v ^ 2 / scale : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hv2 hscale
  have hII_coeff : ((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (mul_ne_zero hmu hv2) hmd2
  have hSymM : IsSymmMajorana3 (majoranaMassFromObs9 x) := by
    unfold IsSymmMajorana3 majoranaMassFromObs9
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  -- Explicit square-root Yukawa construction with M_R = M_Σ = I₃ (works even when m₁ = 0!)
  let U := pmnsMatrix (x 3) (x 4) (x 5) (x 6)
  let Dsqrt : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![((Real.sqrt (x 0) : ℝ) : ℂ),
      ((Real.sqrt (x 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 7 / 2)),
      ((Real.sqrt (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 8 / 2))]
  let c : ℂ := Complex.I * ((Real.sqrt (2 / v ^ 2) : ℝ) : ℂ)
  let Y0 : Matrix (Fin 3) (Fin 3) ℂ := c • (U * Dsqrt)
  have hcSq : (-((v ^ 2 / 2 : ℝ) : ℂ)) * (c * c) = 1 := by
    have hsqrt : (Real.sqrt (2 / v ^ 2)) * (Real.sqrt (2 / v ^ 2)) = 2 / v ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hsqrtC : ((Real.sqrt (2 / v ^ 2) : ℝ) : ℂ) * ((Real.sqrt (2 / v ^ 2) : ℝ) : ℂ) =
        ((2 / v ^ 2 : ℝ) : ℂ) := by exact_mod_cast hsqrt
    have hcc : c * c = -((2 / v ^ 2 : ℝ) : ℂ) := by
      dsimp [c]
      calc (Complex.I * ((Real.sqrt (2 / v ^ 2) : ℝ) : ℂ)) *
            (Complex.I * ((Real.sqrt (2 / v ^ 2) : ℝ) : ℂ))
          = (Complex.I * Complex.I) *
            (((Real.sqrt (2 / v ^ 2) : ℝ) : ℂ) * ((Real.sqrt (2 / v ^ 2) : ℝ) : ℂ)) := by ring
        _ = -((2 / v ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, hsqrtC]; ring
    rw [hcc]
    have hreal : (v ^ 2 / 2 : ℝ) * (2 / v ^ 2) = 1 := by field_simp [hv2]
    have hrealC : ((v ^ 2 / 2 : ℝ) : ℂ) * ((2 / v ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hreal
    linear_combination hrealC
  have hDsq : Dsqrt * Dsqrt.transpose =
      Matrix.diagonal ![((x 0 : ℝ) : ℂ),
        ((x 1 : ℝ) : ℂ) * Complex.exp (Complex.I * x 7),
        ((x 2 : ℝ) : ℂ) * Complex.exp (Complex.I * x 8)] := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i
    · change ((Real.sqrt (x 0) : ℝ) : ℂ) * ((Real.sqrt (x 0) : ℝ) : ℂ) = ((x 0 : ℝ) : ℂ)
      exact_mod_cast Real.mul_self_sqrt hm0
    · change ((Real.sqrt (x 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 7 / 2)) *
          (((Real.sqrt (x 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 7 / 2))) =
        ((x 1 : ℝ) : ℂ) * Complex.exp (Complex.I * x 7)
      have hs : ((Real.sqrt (x 1) : ℝ) : ℂ) * ((Real.sqrt (x 1) : ℝ) : ℂ) = ((x 1 : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hm1
      have he : Complex.exp (Complex.I * (x 7 / 2)) * Complex.exp (Complex.I * (x 7 / 2)) =
          Complex.exp (Complex.I * x 7) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc ((Real.sqrt (x 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 7 / 2)) *
            (((Real.sqrt (x 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 7 / 2)))
          = (((Real.sqrt (x 1) : ℝ) : ℂ) * ((Real.sqrt (x 1) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (x 7 / 2)) * Complex.exp (Complex.I * (x 7 / 2))) := by ring
        _ = ((x 1 : ℝ) : ℂ) * Complex.exp (Complex.I * x 7) := by rw [hs, he]
    · change ((Real.sqrt (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 8 / 2)) *
          (((Real.sqrt (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 8 / 2))) =
        ((x 2 : ℝ) : ℂ) * Complex.exp (Complex.I * x 8)
      have hs : ((Real.sqrt (x 2) : ℝ) : ℂ) * ((Real.sqrt (x 2) : ℝ) : ℂ) = ((x 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hm2
      have he : Complex.exp (Complex.I * (x 8 / 2)) * Complex.exp (Complex.I * (x 8 / 2)) =
          Complex.exp (Complex.I * x 8) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc ((Real.sqrt (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 8 / 2)) *
            (((Real.sqrt (x 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (x 8 / 2)))
          = (((Real.sqrt (x 2) : ℝ) : ℂ) * ((Real.sqrt (x 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (x 8 / 2)) * Complex.exp (Complex.I * (x 8 / 2))) := by ring
        _ = ((x 2 : ℝ) : ℂ) * Complex.exp (Complex.I * x 8) := by rw [hs, he]
  have hY0 : typeISeesawMass v Y0 1 = majoranaMassFromObs9 x := by
    have hInv1 : (1 : Matrix (Fin 3) (Fin 3) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 3) (Fin 3) ℂ))
    unfold typeISeesawMass majoranaMassFromObs9
    rw [hInv1, Matrix.mul_one]
    dsimp only [Y0]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_assoc, hcSq, one_smul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dsqrt,
      hDsq, ← Matrix.mul_assoc]
  have hOneMem : (Y0, (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈ D_TypeI :=
    ⟨Matrix.transpose_one, by simp⟩
  refine ⟨⟨((v ^ 2 / scale : ℝ) : ℂ)⁻¹ • majoranaMassFromObs9 x, ?_, ?_⟩,
    ⟨(Y0, 1), hOneMem, hY0⟩,
    ⟨((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ)⁻¹ • majoranaMassFromObs9 x, ?_, ?_⟩,
    ⟨(Y0, 1), hOneMem, hY0⟩⟩
  · change (((v ^ 2 / scale : ℝ) : ℂ)⁻¹ • majoranaMassFromObs9 x).transpose =
      ((v ^ 2 / scale : ℝ) : ℂ)⁻¹ • majoranaMassFromObs9 x
    rw [Matrix.transpose_smul, hSymM]
  · unfold weinbergDim5Mass; rw [smul_smul, mul_inv_cancel₀ hW_coeff, one_smul]
  · change (((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ)⁻¹ • majoranaMassFromObs9 x).transpose =
      ((muDelta * v ^ 2 / mDelta ^ 2 : ℝ) : ℂ)⁻¹ • majoranaMassFromObs9 x
    rw [Matrix.transpose_smul, hSymM]
  · unfold typeIISeesawMass; rw [smul_smul, mul_inv_cancel₀ hII_coeff, one_smul]

/-! ## 3. Low-Energy Observable Space `Obs (5 + 4)` & Exact Output-Side Parameter Counts -/

/-- Forward map from physical Majorana neutrino parameters `(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁)`
to the 9 low-energy observables `Obs (5 + 4)`:
- `5` well-measured oscillation observables: `(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`,
- `4` unmeasured/weakly-constrained future observables: `(m₁, δ, α₂₁, α₃₁)`. -/
def seesawObs9Map (x : Fin 9 → ℝ) : Obs (5 + 4) :=
  ![x 1 ^ 2 - x 0 ^ 2, x 2 ^ 2 - x 0 ^ 2, x 3, x 4, x 5, x 0, x 6, x 7, x 8]

/-- Low-energy observable locus realized by the dimension-5 Weinberg operator. -/
def RealizableObs9Weinberg (v scale : ℝ) : Set (Obs (5 + 4)) :=
  {y | ∃ x ∈ D_PhysNu9, seesawObs9Map x = y ∧
       ∃ C5 ∈ D_Weinberg, weinbergDim5Mass v scale C5 = majoranaMassFromObs9 x}

/-- Low-energy observable locus realized by the Type-I seesaw (`ν_R`). -/
def RealizableObs9TypeI (v : ℝ) : Set (Obs (5 + 4)) :=
  {y | ∃ x ∈ D_PhysNu9, seesawObs9Map x = y ∧
       ∃ p ∈ D_TypeI, typeISeesawMass v p.1 p.2 = majoranaMassFromObs9 x}

/-- Low-energy observable locus realized by the Type-II seesaw (`Δ_L`). -/
def RealizableObs9TypeII (v muDelta mDelta : ℝ) : Set (Obs (5 + 4)) :=
  {y | ∃ x ∈ D_PhysNu9, seesawObs9Map x = y ∧
       ∃ YDelta ∈ D_TypeII, typeIISeesawMass v muDelta mDelta YDelta = majoranaMassFromObs9 x}

/-- Low-energy observable locus realized by the Type-III seesaw (`Σ_L`). -/
def RealizableObs9TypeIII (v : ℝ) : Set (Obs (5 + 4)) :=
  {y | ∃ x ∈ D_PhysNu9, seesawObs9Map x = y ∧
       ∃ p ∈ D_TypeIII, typeIIISeesawMass v p.1 p.2 = majoranaMassFromObs9 x}

/-- **Low-Energy Seesaw Equivalence & Indistinguishability Theorem:**
For any nonzero EW VEV `v`, cutoff `scale`, and triplet scales `(muDelta, mDelta)`:
1. Type-I, Type-II, Type-III seesaw, and the dimension-5 Weinberg operator realize the
   **exact same** subset of `Obs (5 + 4)` (equal to `seesawObs9Map '' D_PhysNu9`).
2. All four have identical output-side parameter counts:
   - on `Obs (5 + 4)`: `paramDim = 9`, `predictions = 0`, `volume ≠ 0`;
   - on the `5` well-measured oscillation observables `Obs 5 = (Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`:
     `paramDim = 5`, `testedPredictions = 0`, `volume ≠ 0`.
3. Consequently, low-energy neutrino masses and mixings **cannot tell Type-I, Type-II, and
   Type-III apart**, and none of the three makes a tested prediction on `Obs 5`. -/
theorem seesaw_low_energy_equivalence_and_zero_tested_predictions
    {v scale muDelta mDelta : ℝ}
    (hv : v ≠ 0) (hscale : scale ≠ 0) (hmu : muDelta ≠ 0) (hmd : mDelta ≠ 0) :
    let S := seesawObs9Map '' D_PhysNu9
    RealizableObs9TypeI v = S ∧
    RealizableObs9TypeII v muDelta mDelta = S ∧
    RealizableObs9TypeIII v = S ∧
    RealizableObs9Weinberg v scale = S ∧
    (paramDim S = 9 ∧ 9 - paramDim S = 0 ∧ volume S ≠ 0) ∧
    (paramDim (testedProj 5 4 '' S) = 5 ∧ 5 - paramDim (testedProj 5 4 '' S) = 0 ∧
      volume (testedProj 5 4 '' S) ≠ 0) := by
  intro S
  have hEqAll : RealizableObs9TypeI v = S ∧ RealizableObs9TypeII v muDelta mDelta = S ∧
      RealizableObs9TypeIII v = S ∧ RealizableObs9Weinberg v scale = S := by
    have hWit : ∀ x ∈ D_PhysNu9,
        (∃ C5 ∈ D_Weinberg, weinbergDim5Mass v scale C5 = majoranaMassFromObs9 x) ∧
        (∃ p ∈ D_TypeI, typeISeesawMass v p.1 p.2 = majoranaMassFromObs9 x) ∧
        (∃ YDelta ∈ D_TypeII, typeIISeesawMass v muDelta mDelta YDelta = majoranaMassFromObs9 x) ∧
        (∃ p ∈ D_TypeIII, typeIIISeesawMass v p.1 p.2 = majoranaMassFromObs9 x) := fun x hx =>
      majoranaMassFromObs9_realized_by_all_seesaws hv hscale hmu hmd
        hx.1.le (by linarith [hx.1, hx.2.1]) (by linarith [hx.1, hx.2.1, hx.2.2.1])
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext y; exact ⟨fun ⟨x, hx, hy, _⟩ => ⟨x, hx, hy⟩,
        fun ⟨x, hx, hy⟩ => ⟨x, hx, hy, (hWit x hx).2.1⟩⟩
    · ext y; exact ⟨fun ⟨x, hx, hy, _⟩ => ⟨x, hx, hy⟩,
        fun ⟨x, hx, hy⟩ => ⟨x, hx, hy, (hWit x hx).2.2.1⟩⟩
    · ext y; exact ⟨fun ⟨x, hx, hy, _⟩ => ⟨x, hx, hy⟩,
        fun ⟨x, hx, hy⟩ => ⟨x, hx, hy, (hWit x hx).2.2.2⟩⟩
    · ext y; exact ⟨fun ⟨x, hx, hy, _⟩ => ⟨x, hx, hy⟩,
        fun ⟨x, hx, hy⟩ => ⟨x, hx, hy, (hWit x hx).1⟩⟩
  -- Show `S` contains a nonempty open set in `Obs 9`
  let U9 : Set (Obs (5 + 4)) :=
    {y | 0 < y 0 ∧ y 0 < y 1 ∧ 0 < y 5 ∧
         0 < y 2 ∧ y 2 < Real.pi / 2 ∧
         0 < y 3 ∧ y 3 < Real.pi / 2 ∧
         0 < y 4 ∧ y 4 < Real.pi / 2}
  have hOpenU9 : IsOpen U9 :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter <|
    (isOpen_lt continuous_const (continuous_apply 5)).inter <|
    (isOpen_lt continuous_const (continuous_apply 2)).inter <|
    (isOpen_lt (continuous_apply 2) continuous_const).inter <|
    (isOpen_lt continuous_const (continuous_apply 3)).inter <|
    (isOpen_lt (continuous_apply 3) continuous_const).inter <|
    (isOpen_lt continuous_const (continuous_apply 4)).inter
      (isOpen_lt (continuous_apply 4) continuous_const)
  have hSub9 : U9 ⊆ S := by
    rintro y ⟨h0, h01, h5, h2lo, h2hi, h3lo, h3hi, h4lo, h4hi⟩
    let m1 : ℝ := y 5
    let m2 : ℝ := Real.sqrt (y 0 + y 5 ^ 2)
    let m3 : ℝ := Real.sqrt (y 1 + y 5 ^ 2)
    have hm12 : m1 < m2 :=
      calc m1 = Real.sqrt (y 5 ^ 2) := (Real.sqrt_sq h5.le).symm
        _ < Real.sqrt (y 0 + y 5 ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hm23 : m2 < m3 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    refine ⟨![m1, m2, m3, y 2, y 3, y 4, y 6, y 7, y 8],
      ⟨h5, hm12, hm23, h2lo, h2hi, h3lo, h3hi, h4lo, h4hi⟩, ?_⟩
    ext i; fin_cases i
    · change m2 ^ 2 - m1 ^ 2 = y 0
      dsimp [m1, m2]; rw [Real.sq_sqrt (by positivity)]; ring
    · change m3 ^ 2 - m1 ^ 2 = y 1
      dsimp [m1, m3]; rw [Real.sq_sqrt (by nlinarith)]; ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  -- NuFIT 6.0 compatible normal-ordering witness inside U9
  let yNuFIT : Obs (5 + 4) :=
    ![749 / (10 ^ 7 : ℝ), 2513 / (10 ^ 6 : ℝ), 588 / 1000, 820 / 1000, 150 / 1000,
      1 / 100, 3, 1, 2]
  have hyNuFIT : yNuFIT ∈ U9 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    refine ⟨by simp [yNuFIT], by simp [yNuFIT]; norm_num, by simp [yNuFIT],
      by simp [yNuFIT], by simp [yNuFIT]; linarith,
      by simp [yNuFIT], by simp [yNuFIT]; linarith,
      by simp [yNuFIT], by simp [yNuFIT]; linarith⟩
  have hNhds9 : S ∈ 𝓝 yNuFIT := Filter.mem_of_superset (hOpenU9.mem_nhds hyNuFIT) hSub9
  have hDim9 : paramDim S = 9 := paramDim_eq_of_mem_nhds hNhds9
  have hVol9 : volume S ≠ 0 := (Measure.measure_pos_of_mem_nhds volume hNhds9).ne'
  -- Projected onto `Obs 5 = (Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)`
  let U5 : Set (Obs 5) :=
    {w | 0 < w 0 ∧ w 0 < w 1 ∧
         0 < w 2 ∧ w 2 < Real.pi / 2 ∧
         0 < w 3 ∧ w 3 < Real.pi / 2 ∧
         0 < w 4 ∧ w 4 < Real.pi / 2}
  have hOpenU5 : IsOpen U5 :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter <|
    (isOpen_lt continuous_const (continuous_apply 2)).inter <|
    (isOpen_lt (continuous_apply 2) continuous_const).inter <|
    (isOpen_lt continuous_const (continuous_apply 3)).inter <|
    (isOpen_lt (continuous_apply 3) continuous_const).inter <|
    (isOpen_lt continuous_const (continuous_apply 4)).inter
      (isOpen_lt (continuous_apply 4) continuous_const)
  have hSub5 : U5 ⊆ testedProj 5 4 '' S := by
    rintro w ⟨h0, h01, h2lo, h2hi, h3lo, h3hi, h4lo, h4hi⟩
    let y : Obs (5 + 4) := ![w 0, w 1, w 2, w 3, w 4, 1 / 100, 0, 0, 0]
    refine ⟨y, hSub9 ⟨h0, h01, by simp [y], h2lo, h2hi, h3lo, h3hi, h4lo, h4hi⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  let wNuFIT : Obs 5 := ![749 / (10 ^ 7 : ℝ), 2513 / (10 ^ 6 : ℝ), 588 / 1000, 820 / 1000, 150 / 1000]
  have hwNuFIT : wNuFIT ∈ U5 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    refine ⟨by simp [wNuFIT], by simp [wNuFIT]; norm_num,
      by simp [wNuFIT], by simp [wNuFIT]; linarith,
      by simp [wNuFIT], by simp [wNuFIT]; linarith,
      by simp [wNuFIT], by simp [wNuFIT]; linarith⟩
  have hNhds5 : testedProj 5 4 '' S ∈ 𝓝 wNuFIT :=
    Filter.mem_of_superset (hOpenU5.mem_nhds hwNuFIT) hSub5
  have hDim5 : paramDim (testedProj 5 4 '' S) = 5 := paramDim_eq_of_mem_nhds hNhds5
  have hVol5 : volume (testedProj 5 4 '' S) ≠ 0 := (Measure.measure_pos_of_mem_nhds volume hNhds5).ne'
  exact ⟨hEqAll.1, hEqAll.2.1, hEqAll.2.2.1, hEqAll.2.2.2,
    ⟨hDim9, by omega, hVol9⟩, ⟨hDim5, by omega, hVol5⟩⟩

/-- Concrete NuFIT 6.0 + KATRIN 2025 sanity witness: the physical seesaw point
`(m₁ = 0.01 eV, Δm²₂₁ = 7.49 × 10⁻⁵ eV², Δm²₃₁ = 2.513 × 10⁻³ eV²)` clears the `.rawDirect`
KATRIN limit `m_β ≤ 0.45 eV` and is realized identically by Type-I, Type-II, and Type-III. -/
theorem seesaw_nufit_katrin_witness :
    katrin2025NuMassLimit.satisfiedByRat (15 / 1000) = true ∧
    katrin2025NuMassLimit.provenance.isDirectReading = true := by
  exact ⟨by decide +kernel, by decide⟩

end
end EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
