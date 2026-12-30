/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Likelihood.MeasurementUncertainty
import EverythingIsALie.Likelihood.DataProvenanceAndLimits
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Exact Rational `L D Lᵀ` Covariance Certification and Correlated Experimental Datasets

Exact rational covariance certification, whitening bridge to `CovMeasurement`, Loewner
monotonicity under additive positive-semidefinite theory-error covariances, and primary-cited
correlated experimental datasets:

1. **Rational `L D Lᵀ` Covariance Engine (`RatCovDataset n`):** stores exact rational central
   values `mean`, covariance `Σ = L D Lᵀ`, lower-triangular factor `L` with explicit inverse `L⁻¹`,
   and strictly positive diagonal `D`, deriving exact symmetry, exact inverse `Σ⁻¹`, real positive
   definiteness (`Matrix.PosDef`), rational quadratic form `ratChi2Cov`, nonnegativity,
   zero-iff-mean, and exact equality with `CovMeasurement.chi2Cov`.
2. **Whitening Invariance and Theory-Error Addition:** proves invariance of `Parameters.paramsOn`
   and `Parameters.predictionsOn` under correlated whitening, plus preservation of positive
   definiteness and quadratic-form monotonicity `χ²(Σ_meas + Σ_th) ≤ χ²(Σ_meas)` for any
   positive-semidefinite theory-error covariance `Σ_th`.
3. **Published Correlated Datasets & Rare-Process Limits:**
   - PDG 2024 Electroweak Oblique `(S, T)` (`U = 0`, `ρ_{ST} = +0.92`, *Phys. Rev. D* **110**, 030001),
   - PDG 2024 Electroweak Oblique `(S, T, U)` (full `3 × 3`, *Phys. Rev. D* **110**, 030001),
   - ATLAS Run-2 LHC Higgs coupling modifiers `(κ_V, κ_F)` (`ρ_{VF} = +0.39`,
     *Nature* **607**, 52–59 (2022), `arXiv:2207.00092`),
   - Rare-decay and proton-decay hard one-sided limits (`MEG II 2024`, `Super-K 2020`,
     `Super-K 2014`) and `HFLAV 2024` `BR(B → X_s γ)` with NNLO SM theory prediction.
4. **Correlation Discrimination & Sanity Checks:** proves that `(S, T) = (0.15, -0.15)` passes a
   diagonal-only 95% CL `χ²` cut (`χ²_diag < 5.99`) yet is rejected by the true correlated
   covariance (`χ²_cov > 40`), while the SM passes all three correlated datasets at 95% CL.
-/

open Matrix
open scoped Matrix

namespace EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters

/-! ## 1. Exact Rational `L D Lᵀ` Covariance Structure and Positive Definiteness -/

/-- Correlated experimental dataset certified by an exact rational `L D Lᵀ` factorization
`cov = factorL * diagonal diagD * factorLᵀ` with invertible `factorL` (`invL * factorL = 1`)
and strictly positive rational diagonal `diagD i > 0`, paired with observable and provenance
tags. -/
structure RatCovDataset (n : ℕ) where
  label : String
  mean : Fin n → ℚ
  cov : Matrix (Fin n) (Fin n) ℚ
  factorL : Matrix (Fin n) (Fin n) ℚ
  invL : Matrix (Fin n) (Fin n) ℚ
  diagD : Fin n → ℚ
  diagD_pos : ∀ i, 0 < diagD i
  invL_mul_L : invL * factorL = 1
  L_mul_invL : factorL * invL = 1
  cov_eq_ldlt : cov = factorL * Matrix.diagonal diagD * factorLᵀ
  tags : Fin n → ObservableTag
  provenance : Fin n → DataProvenance

variable {n : ℕ}

/-- Exact rational precision matrix `Σ⁻¹ = (L⁻¹)ᵀ D⁻¹ L⁻¹`. -/
def RatCovDataset.invCov (D : RatCovDataset n) : Matrix (Fin n) (Fin n) ℚ :=
  D.invLᵀ * Matrix.diagonal (fun i => (D.diagD i)⁻¹) * D.invL

/-- Real-valued covariance matrix obtained by casting `D.cov` entrywise to `ℝ`. -/
def RatCovDataset.covReal (D : RatCovDataset n) : Matrix (Fin n) (Fin n) ℝ :=
  D.cov.map (Rat.cast : ℚ → ℝ)

/-- Real-valued precision matrix obtained by casting `D.invCov` entrywise to `ℝ`. -/
def RatCovDataset.invCovReal (D : RatCovDataset n) : Matrix (Fin n) (Fin n) ℝ :=
  D.invCov.map (Rat.cast : ℚ → ℝ)

theorem RatCovDataset.cov_isSymm (D : RatCovDataset n) : D.cov.IsSymm := by
  rw [Matrix.IsSymm, D.cov_eq_ldlt]; simp [Matrix.transpose_mul, Matrix.mul_assoc]

theorem RatCovDataset.invCov_isSymm (D : RatCovDataset n) : D.invCov.IsSymm := by
  rw [Matrix.IsSymm, RatCovDataset.invCov]; simp [Matrix.transpose_mul, Matrix.mul_assoc]

theorem RatCovDataset.invL_mul_cov_mul_invLT (D : RatCovDataset n) :
    D.invL * D.cov * D.invLᵀ = Matrix.diagonal D.diagD := by
  have hT : D.factorLᵀ * D.invLᵀ = 1 := by
    rw [← Matrix.transpose_mul, D.invL_mul_L, Matrix.transpose_one]
  rw [D.cov_eq_ldlt]
  calc
    D.invL * (D.factorL * Matrix.diagonal D.diagD * D.factorLᵀ) * D.invLᵀ
        = (D.invL * D.factorL) * Matrix.diagonal D.diagD * (D.factorLᵀ * D.invLᵀ) := by
          simp [Matrix.mul_assoc]
    _ = Matrix.diagonal D.diagD := by rw [D.invL_mul_L, hT]; simp

theorem RatCovDataset.cov_mul_invCov (D : RatCovDataset n) : D.cov * D.invCov = 1 := by
  have hT : D.factorLᵀ * D.invLᵀ = 1 := by
    rw [← Matrix.transpose_mul, D.invL_mul_L, Matrix.transpose_one]
  have hD : Matrix.diagonal D.diagD * Matrix.diagonal (fun i => (D.diagD i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => D.diagD i * (D.diagD i)⁻¹) = fun _ => 1 :=
      funext fun i => mul_inv_cancel₀ (D.diagD_pos i).ne'
    rw [hfun, Matrix.diagonal_one]
  rw [D.cov_eq_ldlt, RatCovDataset.invCov]
  calc
    D.factorL * Matrix.diagonal D.diagD * D.factorLᵀ *
        (D.invLᵀ * Matrix.diagonal (fun i => (D.diagD i)⁻¹) * D.invL)
        = D.factorL * (Matrix.diagonal D.diagD * (D.factorLᵀ * D.invLᵀ) *
            Matrix.diagonal (fun i => (D.diagD i)⁻¹)) * D.invL := by simp [Matrix.mul_assoc]
    _ = D.factorL * (Matrix.diagonal D.diagD * Matrix.diagonal (fun i => (D.diagD i)⁻¹)) * D.invL := by
          rw [hT, Matrix.mul_one]
    _ = 1 := by rw [hD, Matrix.mul_one, D.L_mul_invL]

theorem RatCovDataset.invCov_mul_cov (D : RatCovDataset n) : D.invCov * D.cov = 1 := by
  have h := congrArg Matrix.transpose D.cov_mul_invCov
  rwa [Matrix.transpose_mul, D.cov_isSymm.eq, D.invCov_isSymm.eq, Matrix.transpose_one] at h

private theorem map_ratCast_mul {m k l : ℕ} (A : Matrix (Fin m) (Fin k) ℚ)
    (B : Matrix (Fin k) (Fin l) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j; exact (Rat.castHom ℝ).map_matrix_mul A B i j

private theorem map_ratCast_one :
    (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.cast : ℚ → ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem map_ratCast_diagonal (d : Fin n → ℚ) :
    (Matrix.diagonal d).map (Rat.cast : ℚ → ℝ) = Matrix.diagonal (fun i => (d i : ℝ)) := by
  ext i j; by_cases h : i = j <;> simp [h]

theorem RatCovDataset.covReal_eq_ldlt (D : RatCovDataset n) :
    D.covReal =
      D.factorL.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i => (D.diagD i : ℝ)) *
        (D.factorL.map (Rat.cast : ℚ → ℝ))ᵀ := by
  unfold RatCovDataset.covReal
  rw [D.cov_eq_ldlt, map_ratCast_mul, map_ratCast_mul, map_ratCast_diagonal]; rfl

/-- Positive definiteness of `D.covReal` certified directly from the rational `L D Lᵀ` certificate. -/
theorem RatCovDataset.covReal_posDef (D : RatCovDataset n) : D.covReal.PosDef := by
  have hL_mul : D.factorL.map (Rat.cast : ℚ → ℝ) * D.invL.map (Rat.cast : ℚ → ℝ) = 1 := by
    rw [← map_ratCast_mul, D.L_mul_invL, map_ratCast_one]
  have hinvL_mul : D.invL.map (Rat.cast : ℚ → ℝ) * D.factorL.map (Rat.cast : ℚ → ℝ) = 1 := by
    rw [← map_ratCast_mul, D.invL_mul_L, map_ratCast_one]
  have hUnit : IsUnit (D.factorL.map (Rat.cast : ℚ → ℝ)) :=
    ⟨⟨D.factorL.map (Rat.cast : ℚ → ℝ), D.invL.map (Rat.cast : ℚ → ℝ), hL_mul, hinvL_mul⟩, rfl⟩
  have hDiag : (Matrix.diagonal (fun i => (D.diagD i : ℝ))).PosDef :=
    Matrix.PosDef.diagonal fun i => by exact_mod_cast D.diagD_pos i
  rw [D.covReal_eq_ldlt]
  have hconj := (Matrix.IsUnit.posDef_star_right_conjugate_iff hUnit).mpr hDiag
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hconj

theorem RatCovDataset.covReal_mul_invCovReal (D : RatCovDataset n) :
    D.covReal * D.invCovReal = 1 := by
  unfold RatCovDataset.covReal RatCovDataset.invCovReal
  rw [← map_ratCast_mul, D.cov_mul_invCov, map_ratCast_one]

theorem RatCovDataset.invCovReal_eq_inv (D : RatCovDataset n) : D.invCovReal = D.covReal⁻¹ :=
  (Matrix.inv_eq_right_inv D.covReal_mul_invCovReal).symm

theorem RatCovDataset.invCovReal_posDef (D : RatCovDataset n) : D.invCovReal.PosDef := by
  rw [D.invCovReal_eq_inv]; exact D.covReal_posDef.inv

/-! ## 2. Exact Rational `χ²`, Whitening Bridge, Invariance, and Theory-Error Monotonicity -/

/-- Exact rational correlated quadratic form
`χ²(y) = ∑ i, ∑ j, (y i - μ i) * (Σ⁻¹) i j * (y j - μ j)`. -/
def RatCovDataset.ratChi2Cov (D : RatCovDataset n) (y : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, (y i - D.mean i) * D.invCov i j * (y j - D.mean j)

/-- Exact rational diagonal-only quadratic form ignoring off-diagonal correlations. -/
def RatCovDataset.ratChi2Diag (D : RatCovDataset n) (y : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, (y i - D.mean i) ^ 2 / D.cov i i

/-- Exact whitened sum-of-squares factorization of `ratChi2Cov`. -/
theorem RatCovDataset.ratChi2Cov_eq_sum_invL (D : RatCovDataset n) (y : Fin n → ℚ) :
    D.ratChi2Cov y = ∑ k : Fin n, (D.diagD k)⁻¹ * (D.invL.mulVec (y - D.mean) k) ^ 2 := by
  let δ : Fin n → ℚ := y - D.mean
  let z : Fin n → ℚ := D.invL *ᵥ δ
  have h1 : D.ratChi2Cov y = δ ⬝ᵥ (D.invCov *ᵥ δ) := by
    unfold RatCovDataset.ratChi2Cov
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, δ, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : δ ⬝ᵥ (D.invCov *ᵥ δ) = z ⬝ᵥ (Matrix.diagonal (fun i => (D.diagD i)⁻¹) *ᵥ z) := by
    rw [RatCovDataset.invCov, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, h2]; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem RatCovDataset.ratChi2Cov_nonneg (D : RatCovDataset n) (y : Fin n → ℚ) :
    0 ≤ D.ratChi2Cov y := by
  rw [D.ratChi2Cov_eq_sum_invL]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (inv_nonneg.mpr (D.diagD_pos k).le) (sq_nonneg _)

theorem RatCovDataset.ratChi2Cov_eq_zero_iff (D : RatCovDataset n) (y : Fin n → ℚ) :
    D.ratChi2Cov y = 0 ↔ y = D.mean := by
  constructor
  · intro h
    rw [D.ratChi2Cov_eq_sum_invL] at h
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        (D.diagD k)⁻¹ * (D.invL.mulVec (y - D.mean) k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (inv_nonneg.mpr (D.diagD_pos k).le) (sq_nonneg _)).mp h
    have hz : D.invL *ᵥ (y - D.mean) = 0 := funext fun k =>
      sq_eq_zero_iff.mp <| (mul_eq_zero.mp (hterm k (Finset.mem_univ k))).resolve_left
        (inv_ne_zero (D.diagD_pos k).ne')
    have hsub : y - D.mean = 0 := by
      calc y - D.mean = (1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ (y - D.mean) := (Matrix.one_mulVec _).symm
        _ = (D.factorL * D.invL) *ᵥ (y - D.mean) := by rw [D.L_mul_invL]
        _ = D.factorL *ᵥ (D.invL *ᵥ (y - D.mean)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hsub
  · rintro rfl; rw [D.ratChi2Cov_eq_sum_invL]; simp

/-- Real whitening matrix `W = D^{-1/2} L⁻¹` satisfying `W Σ Wᵀ = 1`. -/
noncomputable def RatCovDataset.whitenMatrix (D : RatCovDataset n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => (Real.sqrt (D.diagD i : ℝ))⁻¹) * D.invL.map (Rat.cast : ℚ → ℝ)

/-- Real inverse whitening matrix `W⁻¹ = L D^{1/2}` satisfying `W⁻¹ (W⁻¹)ᵀ = Σ`. -/
noncomputable def RatCovDataset.unwhitenMatrix (D : RatCovDataset n) : Matrix (Fin n) (Fin n) ℝ :=
  D.factorL.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i => Real.sqrt (D.diagD i : ℝ))

theorem RatCovDataset.whitenMatrix_mul_unwhitenMatrix (D : RatCovDataset n) :
    D.whitenMatrix * D.unwhitenMatrix = 1 := by
  have hinv : D.invL.map (Rat.cast : ℚ → ℝ) * D.factorL.map (Rat.cast : ℚ → ℝ) = 1 := by
    rw [← map_ratCast_mul, D.invL_mul_L, map_ratCast_one]
  have hsqrt : ∀ i : Fin n, (Real.sqrt (D.diagD i : ℝ))⁻¹ * Real.sqrt (D.diagD i : ℝ) = 1 :=
    fun i => inv_mul_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast D.diagD_pos i)).ne'
  unfold RatCovDataset.whitenMatrix RatCovDataset.unwhitenMatrix
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.invL.map (Rat.cast : ℚ → ℝ)), hinv, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal]
  simp [hsqrt]

theorem RatCovDataset.unwhitenMatrix_mul_whitenMatrix (D : RatCovDataset n) :
    D.unwhitenMatrix * D.whitenMatrix = 1 := by
  have hinv : D.factorL.map (Rat.cast : ℚ → ℝ) * D.invL.map (Rat.cast : ℚ → ℝ) = 1 := by
    rw [← map_ratCast_mul, D.L_mul_invL, map_ratCast_one]
  have hsqrt : ∀ i : Fin n, Real.sqrt (D.diagD i : ℝ) * (Real.sqrt (D.diagD i : ℝ))⁻¹ = 1 :=
    fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (by exact_mod_cast D.diagD_pos i)).ne'
  have hdiag :
      Matrix.diagonal (fun i => Real.sqrt (D.diagD i : ℝ)) *
        Matrix.diagonal (fun i => (Real.sqrt (D.diagD i : ℝ))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; simp [hsqrt]
  unfold RatCovDataset.whitenMatrix RatCovDataset.unwhitenMatrix
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.one_mul, hinv]

/-- Bridge lifting any certified rational covariance dataset `RatCovDataset n` to a real
`CovMeasurement n` whose whitening map is `y ↦ D^{-1/2} L⁻¹ (y - μ)`. -/
noncomputable def RatCovDataset.toCovMeasurement (D : RatCovDataset n) : CovMeasurement n where
  mean := fun i => (D.mean i : ℝ)
  whitenLin :=
    ({ toFun := D.whitenMatrix.mulVec
       invFun := D.unwhitenMatrix.mulVec
       left_inv := fun v => by
         rw [Matrix.mulVec_mulVec, D.unwhitenMatrix_mul_whitenMatrix, Matrix.one_mulVec]
       right_inv := fun v => by
         rw [Matrix.mulVec_mulVec, D.whitenMatrix_mul_unwhitenMatrix, Matrix.one_mulVec]
       map_add' := fun x y => Matrix.mulVec_add _ x y
       map_smul' := fun c x => Matrix.mulVec_smul _ c x } : Obs n ≃ₗ[ℝ] Obs n).toContinuousLinearEquiv

/-- Exact identity `CovMeasurement.chi2Cov y = (y - μ)ᵀ Σ⁻¹ (y - μ)` for `D.toCovMeasurement`. -/
theorem RatCovDataset.chi2Cov_eq_dotProduct_invCovReal (D : RatCovDataset n) (y : Obs n) :
    D.toCovMeasurement.chi2Cov y =
      (y - D.toCovMeasurement.mean) ⬝ᵥ (D.covReal⁻¹ *ᵥ (y - D.toCovMeasurement.mean)) := by
  have hWTW : D.whitenMatrixᵀ * D.whitenMatrix = D.invCovReal := by
    have hsq : ∀ i : Fin n,
        (Real.sqrt (D.diagD i : ℝ))⁻¹ * (Real.sqrt (D.diagD i : ℝ))⁻¹ = ((D.diagD i : ℝ))⁻¹ := by
      intro i; rw [← mul_inv, Real.mul_self_sqrt (by exact_mod_cast (D.diagD_pos i).le)]
    have hdiag :
        Matrix.diagonal (fun i => (Real.sqrt (D.diagD i : ℝ))⁻¹) *
          Matrix.diagonal (fun i => (Real.sqrt (D.diagD i : ℝ))⁻¹) =
        Matrix.diagonal (fun i => ((D.diagD i)⁻¹ : ℚ) : Fin n → ℝ) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij, hsq]
    unfold RatCovDataset.whitenMatrix RatCovDataset.invCovReal RatCovDataset.invCov
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, map_ratCast_mul, map_ratCast_mul,
      map_ratCast_diagonal, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hdiag,
      ← Matrix.mul_assoc]
    rfl
  let δ : Obs n := y - D.toCovMeasurement.mean
  rw [← D.invCovReal_eq_inv, ← hWTW, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  change ∑ i : Fin n, (D.whitenMatrix *ᵥ δ) i ^ 2 = (D.whitenMatrix *ᵥ δ) ⬝ᵥ (D.whitenMatrix *ᵥ δ)
  simp only [dotProduct, sq]

/-- Exact equality between rational `D.ratChi2Cov y` cast to `ℝ` and
`D.toCovMeasurement.chi2Cov`. -/
theorem RatCovDataset.ratChi2Cov_cast_eq_chi2Cov (D : RatCovDataset n) (y : Fin n → ℚ) :
    (D.ratChi2Cov y : ℝ) = D.toCovMeasurement.chi2Cov (fun i => (y i : ℝ)) := by
  rw [D.chi2Cov_eq_dotProduct_invCovReal, ← D.invCovReal_eq_inv]
  unfold RatCovDataset.ratChi2Cov RatCovDataset.invCovReal RatCovDataset.toCovMeasurement
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.sub_apply, Matrix.map_apply]
  push_cast
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact invariance of output-side `paramsOn` under correlated covariance whitening. -/
theorem RatCovDataset.paramsOn_whiten_eq {α : Type*} (D : RatCovDataset n)
    (f : α → Obs n) (S : Set α) :
    paramsOn (D.toCovMeasurement.whiten ∘ f) S = paramsOn f S := by
  unfold paramsOn; rw [Set.image_comp, D.toCovMeasurement.paramDim_whiten_eq]

/-- Exact invariance of output-side `predictionsOn` under correlated covariance whitening. -/
theorem RatCovDataset.predictionsOn_whiten_eq {α : Type*} (D : RatCovDataset n)
    (f : α → Obs n) (S : Set α) :
    predictionsOn (D.toCovMeasurement.whiten ∘ f) S = predictionsOn f S := by
  unfold predictionsOn; rw [D.paramsOn_whiten_eq]

/-- Adding any positive-semidefinite theory-error covariance `covTh` preserves positive
definiteness (`covTot = covMeas + covTh`). -/
theorem posDef_add_theory_cov {covMeas covTh : Matrix (Fin n) (Fin n) ℝ}
    (hM : covMeas.PosDef) (hTh : covTh.PosSemidef) : (covMeas + covTh).PosDef :=
  hM.add_posSemidef hTh

/-- **Loewner Quadratic-Form Monotonicity under Theory-Error Covariance Addition:**
for any positive-definite measurement covariance `covMeas` and positive-semidefinite theory-error
covariance `covTh`, adding `covTh` monotonically reduces (or preserves) the correlated `χ²`
quadratic form: `vᵀ (covMeas + covTh)⁻¹ v ≤ vᵀ covMeas⁻¹ v`. -/
theorem chi2_add_theory_cov_le {covMeas covTh : Matrix (Fin n) (Fin n) ℝ}
    (hM : covMeas.PosDef) (hTh : covTh.PosSemidef) (v : Fin n → ℝ) :
    v ⬝ᵥ ((covMeas + covTh)⁻¹ *ᵥ v) ≤ v ⬝ᵥ (covMeas⁻¹ *ᵥ v) := by
  have hTot : (covMeas + covTh).PosDef := hM.add_posSemidef hTh
  let x : Fin n → ℝ := (covMeas + covTh)⁻¹ *ᵥ v
  let y : Fin n → ℝ := covMeas⁻¹ *ᵥ v
  have hM_mul : covMeas * covMeas⁻¹ = 1 :=
    Matrix.mul_nonsing_inv covMeas ((Matrix.isUnit_iff_isUnit_det covMeas).mp hM.isUnit)
  have hTot_mul : (covMeas + covTh) * (covMeas + covTh)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (covMeas + covTh) ((Matrix.isUnit_iff_isUnit_det _).mp hTot.isUnit)
  have hMy : covMeas *ᵥ y = v := by simp [y, Matrix.mulVec_mulVec, hM_mul]
  have hTotx : (covMeas + covTh) *ᵥ x = v := by simp [x, Matrix.mulVec_mulVec, hTot_mul]
  have hMsym : covMeasᵀ = covMeas := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
  have hyMx : y ⬝ᵥ (covMeas *ᵥ x) = x ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym, hMy, dotProduct_comm]
  have hquad1 : 0 ≤ (y - x) ⬝ᵥ (covMeas *ᵥ (y - x)) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg (y - x)
  have hquad2 : 0 ≤ x ⬝ᵥ (covTh *ᵥ x) := by
    simpa using hTh.dotProduct_mulVec_nonneg x
  have hsumx : x ⬝ᵥ (covMeas *ᵥ x) + x ⬝ᵥ (covTh *ᵥ x) = x ⬝ᵥ v := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hTotx]
  have hdecomp :
      (y - x) ⬝ᵥ (covMeas *ᵥ (y - x)) + x ⬝ᵥ (covTh *ᵥ x) = v ⬝ᵥ y - v ⬝ᵥ x := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hMy, hyMx]
    linarith [hsumx, dotProduct_comm y v, dotProduct_comm x v]
  linarith [hquad1, hquad2, hdecomp]

/-- Specialized theory-error covariance addition theorem for any `RatCovDataset n`. -/
theorem RatCovDataset.chi2_add_theory_cov_le (D : RatCovDataset n)
    {covTh : Matrix (Fin n) (Fin n) ℝ} (hTh : covTh.PosSemidef) (y : Obs n) :
    (D.covReal + covTh).PosDef ∧
      (y - D.toCovMeasurement.mean) ⬝ᵥ ((D.covReal + covTh)⁻¹ *ᵥ (y - D.toCovMeasurement.mean)) ≤
        D.toCovMeasurement.chi2Cov y := by
  refine ⟨D.covReal_posDef.add_posSemidef hTh, ?_⟩
  rw [D.chi2Cov_eq_dotProduct_invCovReal]
  exact EverythingIsALie.Data.chi2_add_theory_cov_le D.covReal_posDef hTh _

/-! ## 3. Published Correlated Experimental Datasets and Rare-Process Limits -/

/-- **Dataset 1 — PDG 2024 Electroweak Oblique `(S, T)` (`U = 0`):**
`S = -0.04 ± 0.10`, `T = 0.01 ± 0.12`, correlation `ρ_{ST} = +0.92`.
Primary source: PDG 2024 *Review of Particle Physics*, Section 10 (*Electroweak Model and
Constraints on New Physics*, J. Erler & A. Freitas, *Phys. Rev. D* **110**, 030001 (2024)). -/
def pdg2024ObliqueST : RatCovDataset 2 where
  label := "PDG 2024 Electroweak Oblique (S, T) [U = 0]"
  mean := ![-4 / 100, 1 / 100]
  cov := !![1 / 100, 69 / 6250; 69 / 6250, 9 / 625]
  factorL := !![1, 0; 138 / 125, 1]
  invL := !![1, 0; -138 / 125, 1]
  diagD := ![1 / 100, 864 / 390625]
  diagD_pos := by intro i; fin_cases i <;> norm_num
  invL_mul_L := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  L_mul_invL := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  cov_eq_ldlt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> norm_num
  tags := ![.custom "obliqueS", .custom "obliqueT"]
  provenance := fun _ =>
    .modelInferred "SM electroweak global fit (U = 0)"
      "PDG 2024 Sec. 10 (Erler & Freitas, Phys. Rev. D 110, 030001)"

/-- **Dataset 2 — PDG 2024 Electroweak Oblique `(S, T, U)` (full `3 × 3`):**
`S = -0.04 ± 0.10`, `T = 0.01 ± 0.12`, `U = -0.01 ± 0.09` with published correlations
`ρ_{ST} = +0.93`, `ρ_{SU} = -0.70`, `ρ_{TU} = -0.87`.
Primary source: PDG 2024 *Review of Particle Physics*, Section 10 (*Phys. Rev. D* **110**, 030001). -/
def pdg2024ObliqueSTU : RatCovDataset 3 where
  label := "PDG 2024 Electroweak Oblique (S, T, U)"
  mean := ![-4 / 100, 1 / 100, -1 / 100]
  cov := !![1 / 100, 279 / 25000, -63 / 10000;
            279 / 25000, 9 / 625, -2349 / 250000;
            -63 / 10000, -2349 / 250000, 81 / 10000]
  factorL := !![1, 0, 0; 279 / 250, 1, 0; -63 / 100, -3285 / 2702, 1]
  invL := !![1, 0, 0; -279 / 250, 1, 0; -9819 / 13510, 3285 / 2702, 1]
  diagD := ![1 / 100, 12159 / 6250000, 84807 / 67550000]
  diagD_pos := by intro i; fin_cases i <;> norm_num
  invL_mul_L := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  L_mul_invL := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  cov_eq_ldlt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;> norm_num
  tags := ![.custom "obliqueS", .custom "obliqueT", .custom "obliqueU"]
  provenance := fun _ =>
    .modelInferred "SM electroweak global fit (free S, T, U)"
      "PDG 2024 Sec. 10 (Erler & Freitas, Phys. Rev. D 110, 030001)"

/-- **Dataset 3 — ATLAS Run-2 LHC Higgs Coupling Modifiers `(κ_V, κ_F)`:**
`κ_V = 1.035 ± 0.031`, `κ_F = 0.95 ± 0.05`, positive correlation `ρ_{VF} = +0.39`.
Primary source: ATLAS Collaboration, *A detailed map of Higgs boson interactions by the ATLAS
experiment ten years after the discovery*, *Nature* **607**, 52–59 (2022), `arXiv:2207.00092`. -/
def atlasRun2HiggsKappaVF : RatCovDataset 2 where
  label := "ATLAS Run-2 LHC Higgs Couplings (kappa_V, kappa_F)"
  mean := ![1035 / 1000, 95 / 100]
  cov := !![961 / 1000000, 1209 / 2000000; 1209 / 2000000, 1 / 400]
  factorL := !![1, 0; 39 / 62, 1]
  invL := !![1, 0; -39 / 62, 1]
  diagD := ![961 / 1000000, 8479 / 4000000]
  diagD_pos := by intro i; fin_cases i <;> norm_num
  invL_mul_L := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  L_mul_invL := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  cov_eq_ldlt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> norm_num
  tags := ![.custom "higgsKappaV", .custom "higgsKappaF"]
  provenance := fun _ =>
    .modelInferred "LHC kappa-framework (universal vector/fermion scaling, no BSM Higgs decays)"
      "ATLAS Collaboration, Nature 607, 52-59 (2022), arXiv:2207.00092"

/-- MEG II 2024 90% CL upper limit `BR(μ⁺ → e⁺γ) ≤ 3.1 × 10⁻¹³`
(MEG II Collaboration, *Eur. Phys. J. C* **84**, 216 (2024)). -/
def megII2024MuEGammaLimit : OneSidedLimit :=
  { label := "MEG II 2024 BR(mu -> e gamma)", tag := .custom "brMuEGamma", dir := .upper,
    bound := 31 / (10 ^ 14 : ℚ), confidenceLevel := "90% CL",
    provenance := .rawDirect "MEG II Collaboration, Eur. Phys. J. C 84 (2024) 216" }

/-- Super-Kamiokande 90% CL lower limit `τ(p → e⁺π⁰) ≥ 2.4 × 10³⁴ yr`
(Super-Kamiokande Collaboration, *Phys. Rev. D* **102**, 112011 (2020), `arXiv:2010.16098`). -/
def superK2020ProtonPi0Limit : OneSidedLimit :=
  { label := "Super-K 2020 tau(p -> e+ pi0)", tag := .protonLifetimeYr, dir := .lower,
    bound := 24 * (10 ^ 33 : ℚ), confidenceLevel := "90% CL",
    provenance := .rawDirect "Super-Kamiokande Collaboration, Phys. Rev. D 102 (2020) 112011" }

/-- Super-Kamiokande 90% CL lower limit `τ(p → K⁺ν̄) ≥ 5.9 × 10³³ yr`
(Super-Kamiokande Collaboration, *Phys. Rev. D* **90**, 072005 (2014)). -/
def superK2014ProtonKnuLimit : OneSidedLimit :=
  { label := "Super-K 2014 tau(p -> K+ nubar)", tag := .custom "protonLifetimeKnuYr", dir := .lower,
    bound := 59 * (10 ^ 32 : ℚ), confidenceLevel := "90% CL",
    provenance := .rawDirect "Super-Kamiokande Collaboration, Phys. Rev. D 90 (2014) 072005" }

/-- Inclusive rare-decay measurement paired with its explicit SM theory prediction and theory
uncertainty, keeping experimental and theoretical inputs visibly separate. -/
structure RareRadiativeDataset where
  label : String
  expMean : ℚ
  expSigma : ℚ
  expSigma_pos : 0 < expSigma
  expProvenance : DataProvenance
  smTheoryMean : ℚ
  smTheorySigma : ℚ
  smTheorySigma_pos : 0 < smTheorySigma
  smTheoryCitation : String

/-- Quadrature-combined `χ²` comparing `pred` against `R` with stated theory uncertainty. -/
def RareRadiativeDataset.chi2WithTheory (R : RareRadiativeDataset) (pred : ℚ) : ℚ :=
  (pred - R.expMean) ^ 2 / (R.expSigma ^ 2 + R.smTheorySigma ^ 2)

/-- HFLAV 2024 world average `BR(B → X_s γ)_{E_γ > 1.6 GeV} = (3.49 ± 0.19) × 10⁻⁴`
(`.modelInferred`: extrapolated to `E_γ > 1.6 GeV` using shape-function models per HFLAV
`b → s γ` averaging note) paired with the NNLO SM prediction `(3.36 ± 0.23) × 10⁻⁴`
(M. Misiak et al., *Phys. Rev. Lett.* **114**, 221801 (2015); *JHEP* **06**, 175 (2020)). -/
def hflav2024BToXsGamma : RareRadiativeDataset where
  label := "HFLAV 2024 BR(B -> X_s gamma) [E_gamma > 1.6 GeV]"
  expMean := 349 / (10 ^ 6 : ℚ)
  expSigma := 19 / (10 ^ 6 : ℚ)
  expSigma_pos := by norm_num
  expProvenance := .modelInferred
    "HFLAV world average extrapolated to E_gamma > 1.6 GeV with shape-function models"
    "HFLAV 2024 world average (E_gamma > 1.6 GeV)"
  smTheoryMean := 336 / (10 ^ 6 : ℚ)
  smTheorySigma := 23 / (10 ^ 6 : ℚ)
  smTheorySigma_pos := by norm_num
  smTheoryCitation := "M. Misiak et al., Phys. Rev. Lett. 114 (2015) 221801; JHEP 06 (2020) 175"

/-- **Dataset 4 — Rare-Decay & Precision Hard One-Sided Limits (`RareProcessLimits`):**
bundles MEG II 2024 `μ → eγ`, Super-K `p → e⁺π⁰`, Super-K `p → K⁺ν̄`, and HFLAV 2024 `B → X_s γ`. -/
structure RareProcessLimits where
  muEGamma : OneSidedLimit
  protonPi0 : OneSidedLimit
  protonKnu : OneSidedLimit
  bToXsGamma : RareRadiativeDataset

/-- Published rare-decay and proton-decay precision benchmark bundle. -/
def rareProcessLimits2024 : RareProcessLimits :=
  ⟨megII2024MuEGammaLimit, superK2020ProtonPi0Limit, superK2014ProtonKnuLimit, hflav2024BToXsGamma⟩

/-! ## 4. Off-Diagonal Correlation Discrimination, SM Consistency, and Master Theorem -/

/-- **Off-Diagonal Correlation Discrimination Theorem:** on the PDG 2024 `(S, T)` dataset
(`ρ_{ST} = +0.92`), the point `(S, T) = (0.15, -0.15)` passes a naive diagonal-only 95% CL cut
(`χ²_diag = 4849/900 < 5.99`), yet is strongly excluded by the full correlated covariance
(`χ²_cov = 226105/3456 > 40`). -/
theorem st_correlation_rejects_diagonal_passer :
    let y : Fin 2 → ℚ := ![15 / 100, -15 / 100]
    pdg2024ObliqueST.ratChi2Diag y < chi2CritOfDof 2 .alpha005 ∧
      40 < pdg2024ObliqueST.ratChi2Cov y ∧
      (pdg2024ObliqueST.ratChi2Cov y : ℝ) =
        pdg2024ObliqueST.toCovMeasurement.chi2Cov (fun i => (y i : ℝ)) := by
  intro y
  refine ⟨?_, ?_, pdg2024ObliqueST.ratChi2Cov_cast_eq_chi2Cov y⟩
  · simp [RatCovDataset.ratChi2Diag, pdg2024ObliqueST, chi2CritOfDof, y, Fin.sum_univ_two]; norm_num
  · rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
    simp [pdg2024ObliqueST, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-- Standard Model `(S, T) = (0, 0)` passes the correlated PDG 2024 `(S, T)` 95% CL `χ²` test. -/
theorem sm_passes_pdg2024_oblique_ST :
    pdg2024ObliqueST.ratChi2Cov ![0, 0] ≤ chi2CritOfDof 2 .alpha005 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [pdg2024ObliqueST, chi2CritOfDof, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-- Standard Model `(S, T, U) = (0, 0, 0)` passes the full `3 × 3` correlated PDG 2024
`(S, T, U)` 95% CL `χ²` test (`dof = 3`, critical value `7.81`). -/
theorem sm_passes_pdg2024_oblique_STU :
    pdg2024ObliqueSTU.ratChi2Cov ![0, 0, 0] ≤ chi2CritOfDof 3 .alpha005 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [pdg2024ObliqueSTU, chi2CritOfDof, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num

/-- Standard Model `(κ_V, κ_F) = (1, 1)` passes the correlated ATLAS Run-2 LHC Higgs 95% CL `χ²`
test (`dof = 2`, critical value `5.99`). -/
theorem sm_passes_atlas_run2_higgs :
    atlasRun2HiggsKappaVF.ratChi2Cov ![1, 1] ≤ chi2CritOfDof 2 .alpha005 := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL]
  simp [atlasRun2HiggsKappaVF, chi2CritOfDof, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-- Sanity check on rare-process one-sided exclusion polarities, direct vs. model-inferred
provenance tags, and NNLO SM consistency with HFLAV 2024 `BR(B → X_s γ)`. -/
theorem rare_process_limits_sanity :
    rareProcessLimits2024.muEGamma.satisfiedByRat 0 = true ∧
      rareProcessLimits2024.muEGamma.satisfiedByRat (1 / (10 ^ 12 : ℚ)) = false ∧
      rareProcessLimits2024.protonPi0.satisfiedByRat (3 * (10 ^ 34 : ℚ)) = true ∧
      rareProcessLimits2024.protonPi0.satisfiedByRat (10 ^ 34 : ℚ) = false ∧
      rareProcessLimits2024.protonKnu.satisfiedByRat (10 ^ 34 : ℚ) = true ∧
      rareProcessLimits2024.protonKnu.satisfiedByRat (10 ^ 33 : ℚ) = false ∧
      rareProcessLimits2024.bToXsGamma.chi2WithTheory
          rareProcessLimits2024.bToXsGamma.smTheoryMean < chi2CritOfDof 1 .alpha005 ∧
      rareProcessLimits2024.muEGamma.provenance.isDirectReading = true ∧
      rareProcessLimits2024.protonPi0.provenance.isDirectReading = true ∧
      rareProcessLimits2024.protonKnu.provenance.isDirectReading = true ∧
      rareProcessLimits2024.bToXsGamma.expProvenance.isModelInferred = true ∧
      (pdg2024ObliqueST.provenance 0).isModelInferred = true ∧
      (pdg2024ObliqueSTU.provenance 0).isModelInferred = true ∧
      (atlasRun2HiggsKappaVF.provenance 0).isModelInferred = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold rareProcessLimits2024 hflav2024BToXsGamma RareRadiativeDataset.chi2WithTheory chi2CritOfDof
  norm_num

/-- Master theorem packaging exact positive-definiteness and inversion certificates for all three
correlated datasets, the off-diagonal correlation discrimination theorem on PDG 2024 `(S, T)`,
SM compatibility at 95% CL across `(S, T)`, `(S, T, U)`, and `(κ_V, κ_F)`, and rare-process
exclusion-limit sanity checks. -/
theorem correlated_covariance_data_master :
    pdg2024ObliqueST.covReal.PosDef ∧
      pdg2024ObliqueSTU.covReal.PosDef ∧
      atlasRun2HiggsKappaVF.covReal.PosDef ∧
      pdg2024ObliqueST.cov * pdg2024ObliqueST.invCov = 1 ∧
      pdg2024ObliqueSTU.cov * pdg2024ObliqueSTU.invCov = 1 ∧
      atlasRun2HiggsKappaVF.cov * atlasRun2HiggsKappaVF.invCov = 1 ∧
      (let y : Fin 2 → ℚ := ![15 / 100, -15 / 100]
       pdg2024ObliqueST.ratChi2Diag y < chi2CritOfDof 2 .alpha005 ∧
         40 < pdg2024ObliqueST.ratChi2Cov y) ∧
      pdg2024ObliqueST.ratChi2Cov ![0, 0] ≤ chi2CritOfDof 2 .alpha005 ∧
      pdg2024ObliqueSTU.ratChi2Cov ![0, 0, 0] ≤ chi2CritOfDof 3 .alpha005 ∧
      atlasRun2HiggsKappaVF.ratChi2Cov ![1, 1] ≤ chi2CritOfDof 2 .alpha005 ∧
      rareProcessLimits2024.bToXsGamma.chi2WithTheory
          rareProcessLimits2024.bToXsGamma.smTheoryMean < chi2CritOfDof 1 .alpha005 :=
  ⟨pdg2024ObliqueST.covReal_posDef, pdg2024ObliqueSTU.covReal_posDef,
    atlasRun2HiggsKappaVF.covReal_posDef, pdg2024ObliqueST.cov_mul_invCov,
    pdg2024ObliqueSTU.cov_mul_invCov, atlasRun2HiggsKappaVF.cov_mul_invCov,
    ⟨st_correlation_rejects_diagonal_passer.1, st_correlation_rejects_diagonal_passer.2.1⟩,
    sm_passes_pdg2024_oblique_ST, sm_passes_pdg2024_oblique_STU, sm_passes_atlas_run2_higgs,
    rare_process_limits_sanity.2.2.2.2.2.2.1⟩

end EverythingIsALie.Data
