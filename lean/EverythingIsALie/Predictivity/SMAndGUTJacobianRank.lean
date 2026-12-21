/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import EverythingIsALie.Predictivity.ConstrainedSeesawPredictivity
import EverythingIsALie.Data.PDG2024

/-!
# Exact `HasFDerivAt` + Mathlib `Matrix.rank` Jacobian Predictivity Atlas

Computes exact Jacobian ranks across SM electroweak, 1-loop `SU(5)` / Flipped `SU(5)` gauge, and
`SU(5)` / `SO(10)` Yukawa sectors directly from explicit observable maps and `Matrix.rank`. For any map
`F : (Fin n → ℝ) → (Fin m → ℝ)` with exact Fréchet derivative `HasFDerivAt F (ratJacobianCLM J) x`,
`sectorJacobianPredCount J := (m : ℤ) - (Matrix.rank J : ℤ)`.

1. **SM Gauge (`smGauge_jacobian_rank_eq_three`):** nonlinear `(α₁⁻¹, α₂⁻¹, α₃⁻¹) ↦ (α_em⁻¹, sin²θ_W, α_s⁻¹)`
   at `(59, 30, 8)` has `det = 1/77 ≠ 0`, `rank = 3`, `predCount = 0`.
2. **GUT Gauge (`gutGauge_jacobian_predCount_vs_pdg_box`):** single-scale `SU(5)` (`2 → 3`) has
   `rank = 2`, `predCount = +1`, image disjoint from `InPDG2024GaugeBox`; split-threshold `24_F`
   (`det = 4/15`) and Flipped `SU(5) × U(1)_X` (`det = 92/25`) restore `rank = 3`, `predCount = 0`.
3. **`SU(5)` Yukawa (`su5Yukawa_jacobian_rank_and_falsification`):** minimal `5_H` (`3 → 6`) has
   `rank = 3`, `predCount = +3` (falsified `> 8×` by PDG 2024); `5_H + 45_H` Georgi–Jarlskog
   (`6 → 6`) has `det = (-4)³ = -64`, `rank = 6`, `predCount = 0`, achieving `R_{ds/eμ} = 9`.
4. **`SO(10)` 3rd-Gen Yukawa (`so10Yukawa_jacobian_rank_and_falsification`):** minimal `10_H`
   (`1 → 4`) has `rank = 1`, `predCount = +3` (falsified by PDG 2024 `m_t / m_b > 40`);
   3-param `10_H + 126_H` (`3 → 4`) has `rank = 3`, `predCount = +1`; full `10_H + 126_H` (`4 → 4`)
   has `det = (-4)² = 16`, `rank = 4`, `predCount = 0`.
5. **Master Atlas (`sm_and_gut_jacobian_predictivity_atlas`):** packages all verified results.
-/

namespace EverythingIsALie.Predictivity
open SymmetryPhysics.Gauge.RG EverythingIsALie.Likelihood
open Matrix EverythingIsALie.Data

/-! ### 0. Intrinsic Jacobian Prediction Count & Rank Helpers -/

/-- Intrinsic Jacobian prediction count of a sector map `ℝ^n → ℝ^m` with rational Jacobian
`J : Matrix (Fin m) (Fin n) ℚ`: `#observables - rank(J) = m - Matrix.rank J`.
Zero hand-entered parameter counts: both the observable dimension `m` and the effective parameter
rank `Matrix.rank J` are determined directly from the Jacobian matrix of the map. -/
noncomputable def sectorJacobianPredCount {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) : ℤ :=
  (m : ℤ) - (Matrix.rank J : ℤ)

/-- Lift a rational Jacobian `J : Matrix (Fin m) (Fin n) ℚ` to the continuous linear map
`(Fin n → ℝ) →L[ℝ] (Fin m → ℝ)` acting as `v ↦ (J.map Rat.cast) *ᵥ v`. -/
noncomputable def ratJacobianCLM {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J.map (Rat.cast : ℚ → ℝ)))

private lemma hasFDerivAt_of_eq_ratMulVec {m n : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (J : Matrix (Fin m) (Fin n) ℚ)
    (hf : ∀ x, f x = (J.map (Rat.cast : ℚ → ℝ)) *ᵥ x) (x : Fin n → ℝ) :
    HasFDerivAt f (ratJacobianCLM J) x := by
  have hfun : f = fun y => ratJacobianCLM J y := funext hf
  rw [hfun]
  exact (ratJacobianCLM J).hasFDerivAt

private lemma rank_eq_card_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : M.det ≠ 0) : M.rank = n := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have h1 : (M * M⁻¹).rank = n := by rw [hmul, Matrix.rank_one]; simp
  have h2 : (M * M⁻¹).rank ≤ M.rank := Matrix.rank_mul_le_left M M⁻¹
  have h3 : M.rank ≤ n := by simpa using Matrix.rank_le_card_height M
  omega

private lemma rank_eq_cols_of_left_inv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ)
    (L : Matrix (Fin n) (Fin m) ℚ) (hLJ : L * J = 1) : J.rank = n := by
  have h1 : (L * J).rank = n := by rw [hLJ, Matrix.rank_one]; simp
  have h2 : (L * J).rank ≤ J.rank := Matrix.rank_mul_le_right L J
  have h3 : J.rank ≤ n := by simpa using Matrix.rank_le_card_width J
  omega

/-! ### 1. SM Gauge Sector: `(α₁⁻¹, α₂⁻¹, α₃⁻¹) ↦ (α_em⁻¹, sin²θ_W, α_s⁻¹)` -/

/-- Exact SM electroweak + strong coupling observable map from GUT-normalized inverse couplings
`(α₁^{GUT -1}, α₂⁻¹, α₃⁻¹)` to `(α_em⁻¹, sin²θ_W, α_s⁻¹)`:
`α_em⁻¹ = (5/3) α₁⁻¹ + α₂⁻¹`, `sin²θ_W = α₂⁻¹ / α_em⁻¹`, `α_s⁻¹ = α₃⁻¹`. -/
noncomputable def smGaugeObsMap (a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(5 / 3 : ℝ) * a 0 + a 1, a 1 / ((5 / 3 : ℝ) * a 0 + a 1), a 2]

/-- Rational PDG-like electroweak witness point `a₀ = (59, 30, 8)` (`α_em⁻¹ = 385/3 ≈ 128.33`,
`sin²θ_W = 90/385 ≈ 0.2338`, `α_s⁻¹ = 8`). -/
def smGaugeWitness : Fin 3 → ℝ := ![59, 30, 8]

/-- Exact rational Jacobian of `smGaugeObsMap` evaluated at `smGaugeWitness = ![59, 30, 8]`. -/
def smGaugeJacobian : Matrix (Fin 3) (Fin 3) ℚ :=
  !![5 / 3,       1,           0;
     -(18 / 5929), 177 / 29645, 0;
     0,           0,           1]

/-- **SM Gauge Sector Exact Fréchet Derivative, Rank `3`, and Zero Predictions:**
At `a₀ = ![59, 30, 8]`, `smGaugeObsMap` has exact Mathlib Fréchet derivative `smGaugeJacobian`
with `det = 1/77 ≠ 0`, `Matrix.rank = 3`, and `sectorJacobianPredCount = 0`. -/
theorem smGauge_jacobian_rank_eq_three :
    HasFDerivAt smGaugeObsMap (ratJacobianCLM smGaugeJacobian) smGaugeWitness ∧
    smGaugeJacobian.det = 1 / 77 ∧
    smGaugeJacobian.det ≠ 0 ∧
    Matrix.rank smGaugeJacobian = 3 ∧
    sectorJacobianPredCount smGaugeJacobian = 0 := by
  have hfderiv : HasFDerivAt smGaugeObsMap (ratJacobianCLM smGaugeJacobian) smGaugeWitness := by
    have hpi : ratJacobianCLM smGaugeJacobian =
        ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L ratJacobianCLM smGaugeJacobian) := by
      ext v i; rfl
    rw [hpi, hasFDerivAt_pi]
    intro i
    have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (ContinuousLinearMap.proj 0) smGaugeWitness :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1) (ContinuousLinearMap.proj 1) smGaugeWitness :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => y 2) (ContinuousLinearMap.proj 2) smGaugeWitness :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
    have hE := (h0.const_mul (5 / 3 : ℝ)).add h1
    fin_cases i
    · refine hE.congr_fderiv ?_
      ext v; simp [ratJacobianCLM, smGaugeJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have hEne : (5 / 3 : ℝ) * smGaugeWitness 0 + smGaugeWitness 1 ≠ 0 := by
        simp [smGaugeWitness]; norm_num
      have hInv := (hasFDerivAt_inv hEne).comp smGaugeWitness hE
      have hProd := h1.mul hInv
      have hEq : (fun y : Fin 3 → ℝ => smGaugeObsMap y 1) =
          (fun y : Fin 3 → ℝ => y 1 * ((5 / 3 : ℝ) * y 0 + y 1)⁻¹) := by
        funext y; simp [smGaugeObsMap, div_eq_mul_inv]
      change HasFDerivAt (fun y : Fin 3 → ℝ => smGaugeObsMap y 1) _ smGaugeWitness
      rw [hEq]
      refine hProd.congr_fderiv ?_
      ext v
      simp [ratJacobianCLM, smGaugeJacobian, smGaugeWitness, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    · refine h2.congr_fderiv ?_
      ext v; simp [ratJacobianCLM, smGaugeJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet : smGaugeJacobian.det = 1 / 77 := by
    rw [Matrix.det_fin_three]; simp [smGaugeJacobian]; norm_num
  have hdet_ne : smGaugeJacobian.det ≠ 0 := by rw [hdet]; norm_num
  have hrk : Matrix.rank smGaugeJacobian = 3 := rank_eq_card_of_det_ne_zero _ hdet_ne
  exact ⟨hfderiv, hdet, hdet_ne, hrk, by simp [sectorJacobianPredCount, hrk]⟩

/-! ### 2. Canonical Single-Scale `SU(5)` vs. Split-Threshold `SU(5)` vs. Flipped `SU(5)` -/

/-- Canonical single-scale 1-loop `SU(5)` map `(α_G⁻¹, t) ↦ (α₁⁻¹, α₂⁻¹, α₃⁻¹)` with SM slopes
`b = (41/10, -19/6, -7)` (`t = ln(M_G / M_Z) / (2π)`). -/
noncomputable def gutSingleScaleMap (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0 + (41 / 10 : ℝ) * p 1, p 0 - (19 / 6 : ℝ) * p 1, p 0 - 7 * p 1]

/-- Exact `3 × 2` rational Jacobian of `gutSingleScaleMap`. -/
def gutSingleScaleJacobian : Matrix (Fin 3) (Fin 2) ℚ :=
  !![1, 41 / 10; 1, -(19 / 6); 1, -7]

/-- Split-threshold `SU(5)` (`24_F` octet/triplet shift `Δb = (0, 4/3, 2)`) map
`(α_G⁻¹, t_G, t_T) ↦ (α₁⁻¹, α₂⁻¹, α₃⁻¹)`. -/
noncomputable def gutSplitThresholdMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 + (41 / 10 : ℝ) * p 1, p 0 - (19 / 6 : ℝ) * p 1 + (4 / 3 : ℝ) * p 2,
    p 0 - 7 * p 1 + 2 * p 2]

/-- Exact `3 × 3` rational Jacobian of `gutSplitThresholdMap`. -/
def gutSplitThresholdJacobian : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 41 / 10, 0; 1, -(19 / 6), 4 / 3; 1, -7, 2]

/-- Flipped `SU(5) × U(1)_X` map `(α₅⁻¹, α_X⁻¹, t) ↦ (α₁⁻¹, α₂⁻¹, α₃⁻¹)` using exact matching
`α₁^{GUT -1}(M_{23}) = (1/25) α₅⁻¹ + (24/25) α_X⁻¹` (`TwoLoopGUTAndFlipped.lean`). -/
noncomputable def flippedSU5Map (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 25 : ℝ) * p 0 + (24 / 25 : ℝ) * p 1 + (41 / 10 : ℝ) * p 2,
    p 0 - (19 / 6 : ℝ) * p 2, p 0 - 7 * p 2]

/-- Exact `3 × 3` rational Jacobian of `flippedSU5Map`. -/
def flippedSU5Jacobian : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 / 25, 24 / 25, 41 / 10; 1, 0, -(19 / 6); 1, 0, -7]

/-- **Canonical Single-Scale `SU(5)` vs. Split-Threshold `SU(5)` & Flipped `SU(5)` Jacobian Atlas:**
1. Single-scale `SU(5)` has `Matrix.rank = 2` and `sectorJacobianPredCount = +1 > 0`, AND its
   image is **disjoint** from both rational `InPDG2024GaugeBox` (via
   `canonical_gut_pdg_alpha_box_forces_split_threshold`) and real `InPDG2024GaugeBoxReal`.
2. Split-threshold `SU(5)` (`24_F`, `Δb = (0, 4/3, 2)`) has `det = 4/15 ≠ 0`, `Matrix.rank = 3`,
   and `sectorJacobianPredCount = 0` (the data-forced threshold consumes the `+1` prediction).
3. Flipped `SU(5) × U(1)_X` has `det = 92/25 ≠ 0`, `Matrix.rank = 3`, and
   `sectorJacobianPredCount = 0`. -/
theorem gutGauge_jacobian_predCount_vs_pdg_box :
    ((∀ p : Fin 2 → ℝ, HasFDerivAt gutSingleScaleMap (ratJacobianCLM gutSingleScaleJacobian) p) ∧
      Matrix.rank gutSingleScaleJacobian = 2 ∧
      sectorJacobianPredCount gutSingleScaleJacobian = 1 ∧
      (∀ aG t : ℚ, ¬ InPDG2024GaugeBox (aG - 7 * t) (aG - (19 / 6) * t) (aG + (41 / 10) * t)) ∧
      (∀ p : Fin 2 → ℝ, ¬ InPDG2024GaugeBoxReal (gutSingleScaleMap p))) ∧
    ((∀ p : Fin 3 → ℝ,
        HasFDerivAt gutSplitThresholdMap (ratJacobianCLM gutSplitThresholdJacobian) p) ∧
      gutSplitThresholdJacobian.det = 4 / 15 ∧
      gutSplitThresholdJacobian.det ≠ 0 ∧
      Matrix.rank gutSplitThresholdJacobian = 3 ∧
      sectorJacobianPredCount gutSplitThresholdJacobian = 0) ∧
    ((∀ p : Fin 3 → ℝ, HasFDerivAt flippedSU5Map (ratJacobianCLM flippedSU5Jacobian) p) ∧
      flippedSU5Jacobian.det = 92 / 25 ∧
      flippedSU5Jacobian.det ≠ 0 ∧
      Matrix.rank flippedSU5Jacobian = 3 ∧
      sectorJacobianPredCount flippedSU5Jacobian = 0) := by
  have hSingleFD : ∀ p : Fin 2 → ℝ,
      HasFDerivAt gutSingleScaleMap (ratJacobianCLM gutSingleScaleJacobian) p :=
    hasFDerivAt_of_eq_ratMulVec gutSingleScaleMap gutSingleScaleJacobian (fun p => by
      ext i; fin_cases i <;>
        simp [gutSingleScaleMap, gutSingleScaleJacobian, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring)
  have hSingleRk : Matrix.rank gutSingleScaleJacobian = 2 := by
    let L : Matrix (Fin 2) (Fin 3) ℚ := !![70 / 111, 0, 41 / 111; 10 / 111, 0, -(10 / 111)]
    refine rank_eq_cols_of_left_inv gutSingleScaleJacobian L ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, gutSingleScaleJacobian, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hSingleDisjQ : ∀ aG t : ℚ,
      ¬ InPDG2024GaugeBox (aG - 7 * t) (aG - (19 / 6) * t) (aG + (41 / 10) * t) := by
    intro aG t hBox
    have ht_pos : (0 : ℚ) < t := by
      rcases hBox with ⟨⟨_, h3hi⟩, ⟨h2lo, _⟩, _⟩
      linarith
    have hMatch : (GaugeSectorSpec.canonicalGUT ⟨0, 0, 0⟩ 0).matchesPDG2024AlphaBox := by
      refine ⟨fun _ => ⟨0, rfl⟩, aG - 7 * t, aG - (19 / 6) * t, aG + (41 / 10) * t, hBox, ?_⟩
      unfold bRatio expBRatio smB3 smB2 smB1GUT
      have hnum : (aG + 41 / 10 * t) - (aG - 19 / 6 * t) = (109 / 15) * t := by ring
      have hden : (aG - 19 / 6 * t) - (aG - 7 * t) = (23 / 6) * t := by ring
      rw [hnum, hden, mul_div_mul_right _ _ (ne_of_gt ht_pos)]
      norm_num
    exact canonical_gut_pdg_alpha_box_forces_split_threshold.1 0 hMatch
  have hSingleDisjR : ∀ p : Fin 2 → ℝ, ¬ InPDG2024GaugeBoxReal (gutSingleScaleMap p) := by
    intro p hBox
    rcases hBox with ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩, ⟨h3lo, h3hi⟩⟩
    simp only [gutSingleScaleMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h1lo h1hi h2lo h2hi h3lo h3hi
    linarith
  have hSplitFD : ∀ p : Fin 3 → ℝ,
      HasFDerivAt gutSplitThresholdMap (ratJacobianCLM gutSplitThresholdJacobian) p :=
    hasFDerivAt_of_eq_ratMulVec gutSplitThresholdMap gutSplitThresholdJacobian (fun p => by
      ext i; fin_cases i <;>
        simp [gutSplitThresholdMap, gutSplitThresholdJacobian, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring)
  have hSplitDet : gutSplitThresholdJacobian.det = 4 / 15 := by
    rw [Matrix.det_fin_three]; simp [gutSplitThresholdJacobian]; norm_num
  have hSplitDetNe : gutSplitThresholdJacobian.det ≠ 0 := by rw [hSplitDet]; norm_num
  have hSplitRk : Matrix.rank gutSplitThresholdJacobian = 3 :=
    rank_eq_card_of_det_ne_zero _ hSplitDetNe
  have hFlipFD : ∀ p : Fin 3 → ℝ,
      HasFDerivAt flippedSU5Map (ratJacobianCLM flippedSU5Jacobian) p :=
    hasFDerivAt_of_eq_ratMulVec flippedSU5Map flippedSU5Jacobian (fun p => by
      ext i; fin_cases i <;>
        simp [flippedSU5Map, flippedSU5Jacobian, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring)
  have hFlipDet : flippedSU5Jacobian.det = 92 / 25 := by
    rw [Matrix.det_fin_three]; simp [flippedSU5Jacobian]; norm_num
  have hFlipDetNe : flippedSU5Jacobian.det ≠ 0 := by rw [hFlipDet]; norm_num
  have hFlipRk : Matrix.rank flippedSU5Jacobian = 3 :=
    rank_eq_card_of_det_ne_zero _ hFlipDetNe
  exact ⟨⟨hSingleFD, hSingleRk, by simp [sectorJacobianPredCount, hSingleRk],
      hSingleDisjQ, hSingleDisjR⟩,
    ⟨hSplitFD, hSplitDet, hSplitDetNe, hSplitRk, by simp [sectorJacobianPredCount, hSplitRk]⟩,
    ⟨hFlipFD, hFlipDet, hFlipDetNe, hFlipRk, by simp [sectorJacobianPredCount, hFlipRk]⟩⟩

/-! ### 3. Minimal `SU(5)` `5_H` Down/Lepton Yukawa vs. `5_H + 45_H` Georgi–Jarlskog -/

/-- RG-invariant first/second-generation ratio `R_{ds/eμ} = (m_d / m_s) / (m_e / m_μ)`. -/
def lightDownLeptonRatio (m_d m_s m_e m_mu : ℚ) : ℚ :=
  (m_d / m_s) / (m_e / m_mu)

/-- For PDG 2024 `m_d / m_s ∈ [1/25, 1/17]` and `m_e / m_μ ∈ [48/10000, 49/10000]`,
`R_{ds/eμ} ∈ [400/49, 625/51]` (`> 8`), falsifying minimal `SU(5)` `m_d = m_e ∧ m_s = m_μ`. -/
theorem pdg2024_light_lepton_quark_ratio_falsifies_minimal_su5
    (m_d m_s m_e m_mu : ℚ)
    (hd_lo : (1 / 25 : ℚ) ≤ m_d / m_s) (hd_hi : m_d / m_s ≤ (1 / 17 : ℚ))
    (he_lo : (48 / 10000 : ℚ) ≤ m_e / m_mu) (he_hi : m_e / m_mu ≤ (49 / 10000 : ℚ)) :
    (400 / 49 : ℚ) ≤ lightDownLeptonRatio m_d m_s m_e m_mu ∧
    (8 : ℚ) < lightDownLeptonRatio m_d m_s m_e m_mu ∧
    lightDownLeptonRatio m_d m_s m_e m_mu ≤ (625 / 51 : ℚ) ∧
    lightDownLeptonRatio m_d m_s m_e m_mu ≠ 1 ∧
    ¬ (m_d = m_e ∧ m_s = m_mu) := by
  have hl_pos : (0 : ℚ) < m_e / m_mu := by linarith
  have hlo : (400 / 49 : ℚ) ≤ lightDownLeptonRatio m_d m_s m_e m_mu := by
    unfold lightDownLeptonRatio; rw [le_div_iff₀ hl_pos]; nlinarith
  have hgt8 : (8 : ℚ) < lightDownLeptonRatio m_d m_s m_e m_mu := by linarith
  have hhi : lightDownLeptonRatio m_d m_s m_e m_mu ≤ (625 / 51 : ℚ) := by
    unfold lightDownLeptonRatio; rw [div_le_iff₀ hl_pos]; nlinarith
  have hne1 : lightDownLeptonRatio m_d m_s m_e m_mu ≠ 1 := by linarith
  refine ⟨hlo, hgt8, hhi, hne1, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact hne1 (by unfold lightDownLeptonRatio; exact div_self (ne_of_gt hl_pos))

/-- Minimal `SU(5)` `5_H` down-quark/charged-lepton mass map
`(y₁, y₂, y₃) ↦ (m_d, m_s, m_b, m_e, m_μ, m_τ) = (y₁, y₂, y₃, y₁, y₂, y₃)`. -/
def su5Min5HYukawaMap (y : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![y 0, y 1, y 2, y 0, y 1, y 2]

/-- Exact `6 × 3` rational Jacobian of `su5Min5HYukawaMap`. -/
def su5Min5HJacobian : Matrix (Fin 6) (Fin 3) ℚ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Georgi–Jarlskog `5_H + 45_H` mass map `(y₅,₁..₃, y₄₅,₁..₃) ↦ (y₅ + y₄₅, y₅ - 3 y₄₅)`. -/
def su5GJ45HYukawaMap (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![y 0 + y 3, y 1 + y 4, y 2 + y 5,
    y 0 - 3 * y 3, y 1 - 3 * y 4, y 2 - 3 * y 5]

/-- Exact `6 × 6` rational Jacobian of `su5GJ45HYukawaMap` (`[[I₃, I₃], [I₃, -3 I₃]]`). -/
def su5GJ45HJacobian : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0,  1,  0,  0;
     0, 1, 0,  0,  1,  0;
     0, 0, 1,  0,  0,  1;
     1, 0, 0, -3,  0,  0;
     0, 1, 0,  0, -3,  0;
     0, 0, 1,  0,  0, -3]

/-- **Minimal `SU(5)` `5_H` vs. Georgi–Jarlskog `5_H + 45_H` Jacobian Rank & PDG Falsification:**
1. Minimal `5_H` has `Matrix.rank = 3`, `sectorJacobianPredCount = +3 > 0`, and every rational
   point in its image is falsified `> 8×` by PDG 2024 `m_d/m_s` vs. `m_e/m_μ`
   (`pdg2024_light_lepton_quark_ratio_falsifies_minimal_su5`).
2. Adding `45_H` raises the Jacobian to `6 × 6` with `det = (-4)^3 = -64 ≠ 0`,
   `Matrix.rank = 6`, and `sectorJacobianPredCount = 0`, hitting the PDG 2024 Georgi–Jarlskog
   ratio `R_{ds/eμ} = 9`. -/
theorem su5Yukawa_jacobian_rank_and_falsification :
    ((∀ y : Fin 3 → ℝ, HasFDerivAt su5Min5HYukawaMap (ratJacobianCLM su5Min5HJacobian) y) ∧
      Matrix.rank su5Min5HJacobian = 3 ∧
      sectorJacobianPredCount su5Min5HJacobian = 3 ∧
      (∀ y : Fin 3 → ℚ,
        let m : Fin 6 → ℚ := ![y 0, y 1, y 2, y 0, y 1, y 2]
        ¬ ((1 / 25 : ℚ) ≤ m 0 / m 1 ∧ m 0 / m 1 ≤ 1 / 17 ∧
           (48 / 10000 : ℚ) ≤ m 3 / m 4 ∧ m 3 / m 4 ≤ 49 / 10000))) ∧
    ((∀ y : Fin 6 → ℝ, HasFDerivAt su5GJ45HYukawaMap (ratJacobianCLM su5GJ45HJacobian) y) ∧
      su5GJ45HJacobian.det = -64 ∧
      su5GJ45HJacobian.det ≠ 0 ∧
      Matrix.rank su5GJ45HJacobian = 6 ∧
      sectorJacobianPredCount su5GJ45HJacobian = 0 ∧
      (let m_e : ℚ := 511 / 1000000
       let m_mu : ℚ := 10566 / 100000
       let y : Fin 6 → ℚ := ![(5 / 2) * m_e, (1 / 2) * m_mu, 4183 / 1000,
                              (1 / 2) * m_e, -(1 / 6) * m_mu, 0]
       let m := su5GJ45HJacobian *ᵥ y
       m 0 = 3 * m_e ∧ m 1 = m_mu / 3 ∧ m 3 = m_e ∧ m 4 = m_mu ∧
       lightDownLeptonRatio (m 0) (m 1) (m 3) (m 4) = 9)) := by
  have h5FD : ∀ y : Fin 3 → ℝ,
      HasFDerivAt su5Min5HYukawaMap (ratJacobianCLM su5Min5HJacobian) y :=
    hasFDerivAt_of_eq_ratMulVec su5Min5HYukawaMap su5Min5HJacobian (fun y => by
      ext i; fin_cases i <;>
        simp [su5Min5HYukawaMap, su5Min5HJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have h5Rk : Matrix.rank su5Min5HJacobian = 3 := by
    let L : Matrix (Fin 3) (Fin 6) ℚ :=
      !![1, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0]
    refine rank_eq_cols_of_left_inv su5Min5HJacobian L ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, su5Min5HJacobian, Matrix.mul_apply, Fin.sum_univ_six]
  have h5Fals : ∀ y : Fin 3 → ℚ,
      let m : Fin 6 → ℚ := ![y 0, y 1, y 2, y 0, y 1, y 2]
      ¬ ((1 / 25 : ℚ) ≤ m 0 / m 1 ∧ m 0 / m 1 ≤ 1 / 17 ∧
         (48 / 10000 : ℚ) ≤ m 3 / m 4 ∧ m 3 / m 4 ≤ 49 / 10000) := by
    intro y; dsimp only; rintro ⟨hd_lo, hd_hi, he_lo, he_hi⟩
    exact (pdg2024_light_lepton_quark_ratio_falsifies_minimal_su5
      (y 0) (y 1) (y 0) (y 1) hd_lo hd_hi he_lo he_hi).2.2.2.2 ⟨rfl, rfl⟩
  have h45FD : ∀ y : Fin 6 → ℝ,
      HasFDerivAt su5GJ45HYukawaMap (ratJacobianCLM su5GJ45HJacobian) y :=
    hasFDerivAt_of_eq_ratMulVec su5GJ45HYukawaMap su5GJ45HJacobian (fun y => by
      ext i; fin_cases i <;>
        simp [su5GJ45HYukawaMap, su5GJ45HJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring)
  have h45Det : su5GJ45HJacobian.det = -64 := by
    let I3 : Matrix (Fin 3) (Fin 3) ℚ := 1
    let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℚ :=
      Matrix.fromBlocks I3 I3 I3 ((-3 : ℚ) • I3)
    have hRe : su5GJ45HJacobian = Matrix.reindex finSumFinEquiv finSumFinEquiv B := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su5GJ45HJacobian, B, I3, Matrix.reindex_apply, Matrix.submatrix_apply,
          finSumFinEquiv, Fin.addCases, Fin.subNat, Matrix.fromBlocks]
    rw [hRe, Matrix.det_reindex_self]
    let : Invertible I3 := invertibleOne
    have hB := Matrix.det_fromBlocks₁₁ I3 I3 I3 ((-3 : ℚ) • I3)
    rw [show B = Matrix.fromBlocks I3 I3 I3 ((-3 : ℚ) • I3) from rfl, hB,
      mul_invOf_self, Matrix.one_mul]
    have hI : I3 = 1 := rfl
    rw [hI, Matrix.det_one, one_mul]
    have hsub : (-3 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) - 1 = (-4 : ℚ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hsub, Matrix.det_smul, Matrix.det_one]; norm_num
  have h45DetNe : su5GJ45HJacobian.det ≠ 0 := by rw [h45Det]; norm_num
  have h45Rk : Matrix.rank su5GJ45HJacobian = 6 := rank_eq_card_of_det_ne_zero _ h45DetNe
  have hGJWit :
      let m_e : ℚ := 511 / 1000000
      let m_mu : ℚ := 10566 / 100000
      let y : Fin 6 → ℚ := ![(5 / 2) * m_e, (1 / 2) * m_mu, 4183 / 1000,
                             (1 / 2) * m_e, -(1 / 6) * m_mu, 0]
      let m := su5GJ45HJacobian *ᵥ y
      m 0 = 3 * m_e ∧ m 1 = m_mu / 3 ∧ m 3 = m_e ∧ m 4 = m_mu ∧
      lightDownLeptonRatio (m 0) (m 1) (m 3) (m 4) = 9 := by
    dsimp only; unfold lightDownLeptonRatio
    simp [su5GJ45HJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_six]; norm_num
  exact ⟨⟨h5FD, h5Rk, by simp [sectorJacobianPredCount, h5Rk], h5Fals⟩,
    ⟨h45FD, h45Det, h45DetNe, h45Rk, by simp [sectorJacobianPredCount, h45Rk], hGJWit⟩⟩

/-! ### 4. Minimal `SO(10)` `10_H` Third-Generation Yukawa vs. `10_H + 126_H` -/

/-- Minimal single-VEV `SO(10)` `10_H` third-generation Yukawa map
`y₁₀ ↦ (y_t, y_b, y_τ, y_{ν3}) = (y₁₀, y₁₀, y₁₀, y₁₀)`.
(Tier-3 scope: assumes a single real `10_H` or equal VEVs `v_u = v_d`; adding `tan β = v_u/v_d`
still leaves `y_b = y_τ` and `y_t = y_{ν3}`.) -/
def so10Min10HYukawaMap (y : Fin 1 → ℝ) : Fin 4 → ℝ :=
  ![y 0, y 0, y 0, y 0]

/-- Exact `4 × 1` rational Jacobian of `so10Min10HYukawaMap`. -/
def so10Min10HJacobian : Matrix (Fin 4) (Fin 1) ℚ :=
  !![1; 1; 1; 1]

/-- Intermediate `SO(10)` `10_H + 126_H` map with `v_u^{126} = 0` (`3` parameters
`(y₁₀ v_u, y₁₀ v_d, y₁₂₆ v_d)` → `(m_t, m_b, m_τ, m_{ν3}^D) = (a, b + d, b - 3 d, a)`). -/
def so10ThreeParam126HMap (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![p 0, p 1 + p 2, p 1 - 3 * p 2, p 0]

/-- Exact `4 × 3` rational Jacobian of `so10ThreeParam126HMap`. -/
def so10ThreeParam126HJacobian : Matrix (Fin 4) (Fin 3) ℚ :=
  !![1, 0,  0;
     0, 1,  1;
     0, 1, -3;
     1, 0,  0]

/-- Full `SO(10)` `10_H + 126_H` third-generation mass map with all four bi-doublet VEVs
`(a, b, d, c) = (y₁₀ v_u^{10}, y₁₀ v_d^{10}, y₁₂₆ v_d^{126}, y₁₂₆ v_u^{126})`:
`(m_t, m_b, m_τ, m_{ν3}^D) = (a + c, b + d, b - 3 d, a - 3 c)`. -/
def so10Ext126HYukawaMap (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 + p 3, p 1 + p 2, p 1 - 3 * p 2, p 0 - 3 * p 3]

/-- Exact `4 × 4` rational Jacobian of `so10Ext126HYukawaMap` (`det = (-4)² = 16`). -/
def so10Ext126HJacobian : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0,  0,  1;
     0, 1,  1,  0;
     0, 1, -3,  0;
     1, 0,  0, -3]

/-- **Minimal `SO(10)` `10_H` vs. `10_H + 126_H` Jacobian Rank & PDG Falsification:**
1. Single-VEV `10_H` (`1 → 4`) has `Matrix.rank = 1`, `sectorJacobianPredCount = +3 > 0`, and
   predicts `m_t = m_b`, falsified by PDG 2024 `m_t / m_b = 172.57 / 4.183 > 40`.
2. Three-parameter `10_H + 126_H` (`v_u^{126} = 0`, `3 → 4`) has `Matrix.rank = 3`,
   `sectorJacobianPredCount = +1` (retaining `m_{ν3}^D = m_t`).
3. Full `10_H + 126_H` (`4 → 4`) has `det = (-4)² = 16 ≠ 0`, `Matrix.rank = 4`, and
   `sectorJacobianPredCount = 0`. -/
theorem so10Yukawa_jacobian_rank_and_falsification :
    ((∀ y : Fin 1 → ℝ, HasFDerivAt so10Min10HYukawaMap (ratJacobianCLM so10Min10HJacobian) y) ∧
      Matrix.rank so10Min10HJacobian = 1 ∧
      sectorJacobianPredCount so10Min10HJacobian = 3 ∧
      (40 : ℚ) < pdg2024TopMassGeV / pdg2024BottomMassGeV ∧
      (∀ y : Fin 1 → ℚ,
        ¬ (y 0 = pdg2024TopMassGeV ∧ y 0 = pdg2024BottomMassGeV))) ∧
    ((∀ p : Fin 3 → ℝ,
        HasFDerivAt so10ThreeParam126HMap (ratJacobianCLM so10ThreeParam126HJacobian) p) ∧
      Matrix.rank so10ThreeParam126HJacobian = 3 ∧
      sectorJacobianPredCount so10ThreeParam126HJacobian = 1) ∧
    ((∀ p : Fin 4 → ℝ,
        HasFDerivAt so10Ext126HYukawaMap (ratJacobianCLM so10Ext126HJacobian) p) ∧
      so10Ext126HJacobian.det = 16 ∧
      so10Ext126HJacobian.det ≠ 0 ∧
      Matrix.rank so10Ext126HJacobian = 4 ∧
      sectorJacobianPredCount so10Ext126HJacobian = 0) := by
  have h10FD : ∀ y : Fin 1 → ℝ,
      HasFDerivAt so10Min10HYukawaMap (ratJacobianCLM so10Min10HJacobian) y :=
    hasFDerivAt_of_eq_ratMulVec so10Min10HYukawaMap so10Min10HJacobian (fun y => by
      ext i; fin_cases i <;>
        simp [so10Min10HYukawaMap, so10Min10HJacobian, Matrix.mulVec, dotProduct])
  have h10Rk : Matrix.rank so10Min10HJacobian = 1 := by
    let L : Matrix (Fin 1) (Fin 4) ℚ := !![1, 0, 0, 0]
    refine rank_eq_cols_of_left_inv so10Min10HJacobian L ?_
    ext i j; fin_cases i; fin_cases j
    simp [L, so10Min10HJacobian, Matrix.mul_apply, Fin.sum_univ_four]
  have hmtmb : (40 : ℚ) < pdg2024TopMassGeV / pdg2024BottomMassGeV := by
    unfold pdg2024TopMassGeV pdg2024BottomMassGeV; norm_num
  have h10Fals : ∀ y : Fin 1 → ℚ,
      ¬ (y 0 = pdg2024TopMassGeV ∧ y 0 = pdg2024BottomMassGeV) := by
    intro y ⟨ht, hb⟩
    rw [ht] at hb
    unfold pdg2024TopMassGeV pdg2024BottomMassGeV at hb
    norm_num at hb
  have h3FD : ∀ p : Fin 3 → ℝ,
      HasFDerivAt so10ThreeParam126HMap (ratJacobianCLM so10ThreeParam126HJacobian) p :=
    hasFDerivAt_of_eq_ratMulVec so10ThreeParam126HMap so10ThreeParam126HJacobian (fun p => by
      ext i; fin_cases i <;>
        (simp [so10ThreeParam126HMap, so10ThreeParam126HJacobian, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; try ring))
  have h3Rk : Matrix.rank so10ThreeParam126HJacobian = 3 := by
    let L : Matrix (Fin 3) (Fin 4) ℚ :=
      !![1, 0,     0,      0;
         0, 3 / 4, 1 / 4,  0;
         0, 1 / 4, -(1 / 4), 0]
    refine rank_eq_cols_of_left_inv so10ThreeParam126HJacobian L ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, so10ThreeParam126HJacobian, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have h4FD : ∀ p : Fin 4 → ℝ,
      HasFDerivAt so10Ext126HYukawaMap (ratJacobianCLM so10Ext126HJacobian) p :=
    hasFDerivAt_of_eq_ratMulVec so10Ext126HYukawaMap so10Ext126HJacobian (fun p => by
      ext i; fin_cases i <;>
        simp [so10Ext126HYukawaMap, so10Ext126HJacobian, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four] <;> ring)
  have h4Det : so10Ext126HJacobian.det = 16 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, so10Ext126HJacobian, Fin.succAbove]
    norm_num
  have h4DetNe : so10Ext126HJacobian.det ≠ 0 := by rw [h4Det]; norm_num
  have h4Rk : Matrix.rank so10Ext126HJacobian = 4 := rank_eq_card_of_det_ne_zero _ h4DetNe
  exact ⟨⟨h10FD, h10Rk, by simp [sectorJacobianPredCount, h10Rk], hmtmb, h10Fals⟩,
    ⟨h3FD, h3Rk, by simp [sectorJacobianPredCount, h3Rk]⟩,
    ⟨h4FD, h4Det, h4DetNe, h4Rk, by simp [sectorJacobianPredCount, h4Rk]⟩⟩

/-! ### 5. Master Comparative Jacobian Predictivity Atlas -/

/-- **Master SM & GUT Exact Jacobian Predictivity Atlas:**
Packages every Mathlib `HasFDerivAt` + `Matrix.rank` prediction count and PDG 2024 empirical comparison:
- SM electroweak gauge map (`3 → 3`): `rank = 3`, `predCount = 0`.
- Every minimal GUT unification mechanism with strictly positive Jacobian predictivity
  (`+1` single-scale `SU(5)` gauge, `+3` minimal `SU(5)` `5_H` Yukawa, `+3` minimal `SO(10)`
  `10_H` 3rd-gen Yukawa) is empirically falsified by PDG 2024 data.
- Every minimal data-restoring extension (`24_F` split-threshold `SU(5)`, Flipped `SU(5) × U(1)_X`,
  `5_H + 45_H` Georgi–Jarlskog, and `10_H + 126_H` `SO(10)`) raises `Matrix.rank J` to full
  observable dimension (`predCount = 0`). -/
theorem sm_and_gut_jacobian_predictivity_atlas :
    -- 1. SM Gauge sector
    (Matrix.rank smGaugeJacobian = 3 ∧ sectorJacobianPredCount smGaugeJacobian = 0) ∧
    -- 2. Positive-prediction minimal GUT sectors & their PDG 2024 falsifications
    (Matrix.rank gutSingleScaleJacobian = 2 ∧
      sectorJacobianPredCount gutSingleScaleJacobian = 1 ∧
      (∀ p : Fin 2 → ℝ, ¬ InPDG2024GaugeBoxReal (gutSingleScaleMap p))) ∧
    (Matrix.rank su5Min5HJacobian = 3 ∧
      sectorJacobianPredCount su5Min5HJacobian = 3 ∧
      (∀ y : Fin 3 → ℚ,
        let m : Fin 6 → ℚ := ![y 0, y 1, y 2, y 0, y 1, y 2]
        ¬ ((1 / 25 : ℚ) ≤ m 0 / m 1 ∧ m 0 / m 1 ≤ 1 / 17 ∧
           (48 / 10000 : ℚ) ≤ m 3 / m 4 ∧ m 3 / m 4 ≤ 49 / 10000))) ∧
    (Matrix.rank so10Min10HJacobian = 1 ∧
      sectorJacobianPredCount so10Min10HJacobian = 3 ∧
      (40 : ℚ) < pdg2024TopMassGeV / pdg2024BottomMassGeV) ∧
    -- 3. Data-restoring extensions: full observable rank & zero Jacobian prediction count
    (Matrix.rank gutSplitThresholdJacobian = 3 ∧
      sectorJacobianPredCount gutSplitThresholdJacobian = 0) ∧
    (Matrix.rank flippedSU5Jacobian = 3 ∧
      sectorJacobianPredCount flippedSU5Jacobian = 0) ∧
    (Matrix.rank su5GJ45HJacobian = 6 ∧
      sectorJacobianPredCount su5GJ45HJacobian = 0) ∧
    (Matrix.rank so10Ext126HJacobian = 4 ∧
      sectorJacobianPredCount so10Ext126HJacobian = 0) := by
  have hSM := smGauge_jacobian_rank_eq_three
  have hGUT := gutGauge_jacobian_predCount_vs_pdg_box
  have hSU5 := su5Yukawa_jacobian_rank_and_falsification
  have hSO10 := so10Yukawa_jacobian_rank_and_falsification
  exact ⟨⟨hSM.2.2.2.1, hSM.2.2.2.2⟩,
    ⟨hGUT.1.2.1, hGUT.1.2.2.1, hGUT.1.2.2.2.2⟩,
    ⟨hSU5.1.2.1, hSU5.1.2.2.1, hSU5.1.2.2.2⟩,
    ⟨hSO10.1.2.1, hSO10.1.2.2.1, hSO10.1.2.2.2.1⟩,
    ⟨hGUT.2.1.2.2.2.1, hGUT.2.1.2.2.2.2⟩,
    ⟨hGUT.2.2.2.2.2.1, hGUT.2.2.2.2.2.2⟩,
    ⟨hSU5.2.2.2.2.1, hSU5.2.2.2.2.2.1⟩,
    ⟨hSO10.2.2.2.2.2.1, hSO10.2.2.2.2.2.2⟩⟩

end EverythingIsALie.Predictivity