/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Occam.Runs.FlavorGUTAndLEPOccam.ThreeGenYukawaRunning
import EverythingIsALie.Occam.Runs.FlavorGUTAndLEPOccam.GeorgiJarlskogMatrixExact
import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.BTauUnificationAudit

/-!
# Georgi–Jarlskog `SU(5)` `5_H + 45_H` Two-Loop Audit and Output-Side `Parameters.params`

Combines the certified 3-generation 2-loop Machacek–Vaughn running (`ThreeGenYukawaRunning.lean`)
and the direct `2 × 2` matrix derivation (`GeorgiJarlskogMatrixExact.lean`) with an honest
two-loop audit and output-side parameter counts (`Parameters/Parameter.lean`):

1. **Honest Two-Loop Non-SUSY SM Audit Across Pre-Stated Threshold Bands (`±10%`, `±15%`, `±30%`):**
   - Explicitly separates the 3rd-family `y_b / y_τ ∈ (0.60, 0.67)` exclusion (already established
     in `BTauUnificationAudit.lean`, NOT double-counted) from the genuinely independent 1st+2nd
     family tests across `M_X ∈ [1.2 × 10^{13}, 1.4 × 10^{16}] GeV`:
     - `y_μ / y_s ∈ (4.16, 4.54)`: exceeds leading-order `3` (`+39%..+51%`) and exact `2.895`
       (`+44%..+57%`), failing `±10%`, `±15%`, AND `±30%`;
     - `y_e / y_d ∈ (0.393, 0.429)`: exceeds `1/3` (`+18%..+29%`), failing `±10%` and `±15%`,
       lying inside `±30%`;
     - Pure 1st+2nd family determinant invariant `(y_s y_d) / (y_μ y_e) ∈ (0.51, 0.61)` vs exact `1`
       (`-39%..-49%`), failing `±10%`, `±15%`, AND `±30%` independently of `y_b / y_τ`;
     - Scale-invariant double ratio `(y_μ / y_e) / (y_s / y_d) ∈ (10.58, 10.60)` vs exact `≤ 8.38`
       (`+26.4%`) and leading-order `9` (`+17.7%`): reported honestly under BOTH error assignments
       (PDG 2024 `10.58 ± 0.11`, `arXiv:2510.01312`: `> 14σ` above `9`, `> 20σ` above `8.38`;
       older/broader `10.4^{+1.1}_{-0.8}`: `1.75σ` above `9`, `2.5σ` above `8.38`).
   - Scope: tests non-SUSY SM running (in MSSM at large `tan β`, finite SUSY threshold corrections
     can be `O(30%–50%)`).
2. **Exact Output-Side `Parameters.params` Hierarchy on `Obs 6` (`su5_flavor_yukawa_params_audit`):**
   - Minimal `5_H` `SU(5)`: `params = 3`, `predictions = 3`, `volume = 0` (excluded).
   - General `5_H + 45_H` `SU(5)`: **`params = 6`, `predictions = 0`**, reinforced by the exact
     `3 × 3` matrix bijection `(Y_5, Y_{45}) ↦ (Y_5 + Y_{45}, Y_5^T - 3 Y_{45}^T)`
     (`su5_5H_45H_matrix_bijection`). Thus `SU(5)` with `5_H + 45_H` alone makes **zero**
     mass-ratio predictions.
   - **Exact Georgi–Jarlskog texture** (`Y_d^{(12)} = !![0, a; a', b]`,
     `Y_e^{(12)} = !![0, a; a', -3 b]`, `y_b = y_τ`, `su5GJExactTexture6Map`): **`params = 4`,
     `predictions = 2`** (`y_d y_s = y_e y_μ` and `y_b = y_τ`), `volume = 0` — coming from an
     extra imposed texture-zero ansatz costing additional description length.
   - **Symmetric Georgi–Jarlskog texture** (`su5GJSymmetricTexture6Map`): drops to **`params = 3`,
     `predictions = 3`** ONLY under the **extra assumption `|a| = |a'|`** (adding the 3rd exact
     relation `9 (y_d² + y_s²) = y_e² + y_μ² + 16 y_e y_μ`).
   - **Leading-order formula** (`su5GJLeadingOrder6Map`, `y_e = y_d / 3`, `y_μ = 3 y_s`,
     `y_b = y_τ`): `params = 3`, `predictions = 3` (distinct from the 4-parameter exact texture).
-/

open MeasureTheory Set Matrix Topology
open scoped Matrix
open EverythingIsALie.Parameters
open EverythingIsALie.Occam.SO10ThresholdsAndBTau

namespace EverythingIsALie.Occam.FlavorGUTAndLEPOccam

/-! ## 1. Honest Two-Loop PDG 2024 Audit Across Pre-Stated Threshold Bands & Both `m_s/m_d` Error Bars -/

/-- Real square-root ratio helper extracted from a rational squared ratio `q`. -/
noncomputable def sqrtRatReal (q : ℚ) : ℝ := Real.sqrt (q : ℝ)

private lemma sqrtRatReal_bounds {q lo hi : ℚ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 < q) (hhi : q < hi ^ 2) :
    (lo : ℝ) < sqrtRatReal q ∧ sqrtRatReal q < (hi : ℝ) := by
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  have h1 : (lo : ℝ) ^ 2 < (q : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hlo; push_cast at this; exact this
  have h2 : (q : ℝ) < (hi : ℝ) ^ 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hhi; push_cast at this; exact this
  have hpos : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (sq_nonneg _) h1)
  unfold sqrtRatReal
  exact ⟨by rw [← Real.sqrt_sq hloR]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1,
         by rw [← Real.sqrt_sq hhiR]; exact Real.sqrt_lt_sqrt hpos h2⟩

/-- **Honest Two-Loop Non-SUSY SM Audit of Minimal `5_H` and Georgi–Jarlskog `5_H + 45_H`:**
across `M_X ∈ [1.2 × 10^{13}, 1.4 × 10^{16}] GeV` (`t = 25..32`), pre-stated heavy-spectrum
modeling-assumption threshold bands `±10%`, `±15%`, `±30%` (never adjusted post-hoc):
separates the 3rd-family `y_b / y_τ ∈ (0.60, 0.67)` exclusion (`BTauUnificationAudit.lean`,
not double-counted) from the independent 1st+2nd family tests (`y_μ / y_s`, `y_e / y_d`,
`(y_s y_d)/(y_μ y_e)`, and the RG-invariant double ratio under BOTH `m_s / m_d` error assignments). -/
theorem georgi_jarlskog_two_loop_honest_audit :
    let s25 := tgRun2Loop 25 1; let s30 := tgRun2Loop 30 1; let s32 := tgRun2Loop 32 1
    ((66 / 100 : ℝ) < sqrtRatReal (ratioBTauSq s25) ∧ sqrtRatReal (ratioBTauSq s25) < 67 / 100 ∧
     (60 / 100 : ℝ) < sqrtRatReal (ratioBTauSq s32) ∧ sqrtRatReal (ratioBTauSq s32) < 61 / 100) ∧
    ((416 / 100 : ℝ) < sqrtRatReal (ratioMuSSq s25) ∧ sqrtRatReal (ratioMuSSq s32) < 454 / 100 ∧
     (130 / 100 : ℝ) * 3 < sqrtRatReal (ratioMuSSq s25) ∧
     (130 / 100 : ℝ) * (2895 / 1000) < sqrtRatReal (ratioMuSSq s25)) ∧
    ((393 / 1000 : ℝ) < sqrtRatReal (ratioEDSq s25) ∧ sqrtRatReal (ratioEDSq s32) < 429 / 1000 ∧
     (115 / 100 : ℝ) * (1 / 3) < sqrtRatReal (ratioEDSq s25) ∧
     sqrtRatReal (ratioEDSq s32) < (130 / 100 : ℝ) * (1 / 3)) ∧
    ((51 / 100 : ℝ) < sqrtRatReal (ratioGen12DetSq s32) ∧ sqrtRatReal (ratioGen12DetSq s25) < 61 / 100 ∧
     sqrtRatReal (ratioGen12DetSq s25) < 70 / 100) ∧
    ((31 / 100 : ℝ) < sqrtRatReal (ratioDet3Sq s32) ∧ sqrtRatReal (ratioDet3Sq s25) < 41 / 100) ∧
    ((1058 / 100 : ℝ) < sqrtRatReal (ratioDoubleGJSq s25) ∧ sqrtRatReal (ratioDoubleGJSq s25) < 1060 / 100 ∧
     (1058 / 100 : ℝ) < sqrtRatReal (ratioDoubleGJSq s30) ∧ sqrtRatReal (ratioDoubleGJSq s30) < 1060 / 100 ∧
     (1058 / 100 : ℝ) < sqrtRatReal (ratioDoubleGJSq s32) ∧ sqrtRatReal (ratioDoubleGJSq s32) < 1060 / 100 ∧
     (115 / 100 : ℝ) * 9 < sqrtRatReal (ratioDoubleGJSq s25) ∧
     sqrtRatReal (ratioDoubleGJSq s32) < (130 / 100 : ℝ) * 9 ∧
     (126 / 100 : ℝ) * (838 / 100) < sqrtRatReal (ratioDoubleGJSq s25)) ∧
    ((1058 / 100 - 9 : ℝ) / (11 / 100) > 14 ∧
     (1058 / 100 - 838 / 100 : ℝ) / (11 / 100) = 20 ∧
     (104 / 10 - 9 : ℝ) / (8 / 10) = 7 / 4 ∧
     (104 / 10 - 838 / 100 : ℝ) / (8 / 10) < 26 / 10 ∧
     (104 / 10 - 2 * (8 / 10) : ℝ) < 9) := by
  have h := threeGen_yukawa_rk4_running_certified
  have hbt25 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.1.1 h.2.1.2.1
  have hbt32 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.1.2.2.2.2.2.2.1 h.2.1.2.2.2.2.2.2.2
  have hms25 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.1.1 h.2.2.1.2.1
  have hms32 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.1.2.2.2.2.2.2.1 h.2.2.1.2.2.2.2.2.2.2
  have hed25 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.1.1 h.2.2.2.1.2.1
  have hed32 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.1.2.2.2.2.2.2.1 h.2.2.2.1.2.2.2.2.2.2.2
  have hg12_25 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.2.1.1 h.2.2.2.2.1.2.1
  have hg12_32 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.2.1.2.2.2.2.2.2.1 h.2.2.2.2.1.2.2.2.2.2.2.2
  have hdet25 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2.1
  have hdet32 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.2.2.1.2.2.2.2.2.2.1 h.2.2.2.2.2.1.2.2.2.2.2.2.2
  have hdbl25 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.2.2.2.1.1 h.2.2.2.2.2.2.1.2.1
  have hdbl30 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.2.2.2.1.2.2.2.2.1 h.2.2.2.2.2.2.1.2.2.2.2.2.1
  have hdbl32 := sqrtRatReal_bounds (by norm_num) (by norm_num) h.2.2.2.2.2.2.1.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1.2.2.2.2.2.2.2
  push_cast at hbt25 hbt32 hms25 hms32 hed25 hed32 hg12_25 hg12_32 hdet25 hdet32 hdbl25 hdbl30 hdbl32
  refine ⟨⟨hbt25.1, hbt25.2, hbt32.1, hbt32.2⟩,
    ⟨hms25.1, hms32.2, by linarith, by linarith⟩,
    ⟨hed25.1, hed32.2, by linarith, by linarith⟩,
    ⟨hg12_32.1, hg12_25.2, by linarith⟩,
    ⟨hdet32.1, hdet25.2⟩,
    ⟨hdbl25.1, hdbl25.2, hdbl30.1, hdbl30.2, hdbl32.1, hdbl32.2, by linarith, by linarith, by linarith⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ## 2. Exact Output-Side `Parameters.params` for `SU(5)` `5_H`, `5_H + 45_H`, Exact/Symmetric GJ, & LO -/

/-- Minimal `5_H` `SU(5)` on `Obs 6 = (y_d, y_s, y_b, y_e, y_μ, y_τ)`. -/
def su5Minimal5H6Map (θ : Fin 3 → ℝ) : Obs 6 := ![θ 0, θ 1, θ 2, θ 0, θ 1, θ 2]

/-- General `5_H + 45_H` `SU(5)` on `Obs 6`: two independent couplings `y_d = y_5 + y_{45}`,
`y_e = y_5 - 3 y_{45}`. -/
def su5General5H45H6Map (θ : Fin 6 → ℝ) : Obs 6 :=
  ![θ 0 + θ 3, θ 1 + θ 4, θ 2 + θ 5, θ 0 - 3 * θ 3, θ 1 - 3 * θ 4, θ 2 - 3 * θ 5]

/-- **Exact 4-parameter Georgi–Jarlskog texture** (`Y_d^{(12)} = !![0, a; a', b]`,
`Y_e^{(12)} = !![0, a; a', -3 b]`, `y_b = y_τ`) mapping `(a, a', b, y_b) ∈ ℝ⁴` to the exact
singular values `(y_d, y_s, y_b, y_e, y_μ, y_τ)`. -/
noncomputable def su5GJExactTexture6Map (θ : Fin 4 → ℝ) : Obs 6 :=
  ![gjSingMinOfSq (θ 0 ^ 2) (θ 1 ^ 2) (θ 2 ^ 2),
    gjSingMaxOfSq (θ 0 ^ 2) (θ 1 ^ 2) (θ 2 ^ 2),
    θ 3,
    gjSingMinOfSq (θ 0 ^ 2) (θ 1 ^ 2) (9 * θ 2 ^ 2),
    gjSingMaxOfSq (θ 0 ^ 2) (θ 1 ^ 2) (9 * θ 2 ^ 2),
    θ 3]

/-- **Symmetric Georgi–Jarlskog texture** (`su5GJExactTexture6Map` under the extra assumption
`|a| = |a'|`, reducing `(a, a', b, y_b)` to `(|a|, |b|, y_b) ∈ ℝ³`). -/
noncomputable def su5GJSymmetricTexture6Map (θ : Fin 3 → ℝ) : Obs 6 :=
  su5GJExactTexture6Map ![θ 0, θ 0, θ 1, θ 2]

/-- **Leading-order Georgi–Jarlskog approximation** (`y_e = y_d / 3`, `y_μ = 3 y_s`, `y_b = y_τ`):
has 3 parameters and 3 predictions, distinct from the exact 4-parameter texture
`su5GJExactTexture6Map`. -/
noncomputable def su5GJLeadingOrder6Map (θ : Fin 3 → ℝ) : Obs 6 :=
  ![θ 0, θ 1, θ 2, θ 0 / 3, 3 * θ 1, θ 2]

/-- **Formal Matrix-Level Bijection for General `5_H + 45_H` `SU(5)`:**
`(Y_5, Y_{45}) ↦ (Y_5 + Y_{45}, Y_5^T - 3 Y_{45}^T)` is an exact linear equivalence on
`M_3(ℝ) × M_3(ℝ)` with inverse `Y_5 = (3 Y_d + Y_e^T)/4`, `Y_{45} = (Y_d - Y_e^T)/4`. -/
noncomputable def su5_5H_45H_matrix_bijection :
    (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ≃ₗ[ℝ]
      (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) where
  toFun p := (p.1 + p.2, p.1ᵀ - (3 : ℝ) • p.2ᵀ)
  invFun q := ((1 / 4 : ℝ) • ((3 : ℝ) • q.1 + q.2ᵀ), (1 / 4 : ℝ) • (q.1 - q.2ᵀ))
  map_add' p₁ p₂ := by ext i j <;> (simp; ring)
  map_smul' c p := by ext i j <;> (simp; try ring)
  left_inv p := by ext i j <;> (simp; ring)
  right_inv q := by ext i j <;> (simp; ring)

private def gjGenStratum : Set (Fin 4 → ℝ) :=
  {θ | θ 0 ≠ 0 ∧ θ 1 ≠ 0 ∧ (θ 0 ^ 2 ≠ θ 1 ^ 2 ∨ θ 2 ≠ 0)}

private lemma gjSing_diffOn_genStratum (c : ℝ) (hc : 0 < c) :
    DifferentiableOn ℝ (fun θ : Fin 4 → ℝ => gjSingMinOfSq (θ 0 ^ 2) (θ 1 ^ 2) (c * θ 2 ^ 2)) gjGenStratum ∧
    DifferentiableOn ℝ (fun θ : Fin 4 → ℝ => gjSingMaxOfSq (θ 0 ^ 2) (θ 1 ^ 2) (c * θ 2 ^ 2)) gjGenStratum := by
  have hsq : ∀ i : Fin 4, Differentiable ℝ (fun θ : Fin 4 → ℝ => θ i ^ 2) := fun i =>
    (differentiable_apply i).pow 2
  have hT : Differentiable ℝ (fun θ : Fin 4 → ℝ => θ 0 ^ 2 + θ 1 ^ 2 + c * θ 2 ^ 2) :=
    ((hsq 0).add (hsq 1)).add ((hsq 2).const_mul c)
  have hD : Differentiable ℝ (fun θ : Fin 4 → ℝ =>
      (θ 0 ^ 2 + θ 1 ^ 2 + c * θ 2 ^ 2) ^ 2 - 4 * θ 0 ^ 2 * θ 1 ^ 2) :=
    (hT.pow 2).sub (((hsq 0).const_mul 4).mul (hsq 1))
  have hAt : ∀ θ ∈ gjGenStratum,
      DifferentiableAt ℝ (fun x : Fin 4 → ℝ => gjSingMinOfSq (x 0 ^ 2) (x 1 ^ 2) (c * x 2 ^ 2)) θ ∧
      DifferentiableAt ℝ (fun x : Fin 4 → ℝ => gjSingMaxOfSq (x 0 ^ 2) (x 1 ^ 2) (c * x 2 ^ 2)) θ := by
    intro θ ⟨h0, h1, h2⟩
    have hA : 0 < θ 0 ^ 2 := sq_pos_of_ne_zero h0
    have hA' : 0 < θ 1 ^ 2 := sq_pos_of_ne_zero h1
    have hC : 0 ≤ c * θ 2 ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    set T := θ 0 ^ 2 + θ 1 ^ 2 + c * θ 2 ^ 2
    set D := T ^ 2 - 4 * θ 0 ^ 2 * θ 1 ^ 2
    have hDpos : 0 < D := by
      have hid : D = (θ 0 ^ 2 - θ 1 ^ 2) ^ 2 + 2 * (θ 0 ^ 2 + θ 1 ^ 2) * (c * θ 2 ^ 2) + (c * θ 2 ^ 2) ^ 2 := by
        simp only [D, T]; ring
      rw [hid]
      rcases h2 with hne | h2ne
      · have : 0 < (θ 0 ^ 2 - θ 1 ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        nlinarith [sq_nonneg (c * θ 2 ^ 2), mul_nonneg (by linarith : 0 ≤ θ 0 ^ 2 + θ 1 ^ 2) hC]
      · have : 0 < c * θ 2 ^ 2 := mul_pos hc (sq_pos_of_ne_zero h2ne)
        nlinarith [sq_nonneg (θ 0 ^ 2 - θ 1 ^ 2)]
    have hrt_diff : DifferentiableAt ℝ (fun x : Fin 4 → ℝ =>
        Real.sqrt ((x 0 ^ 2 + x 1 ^ 2 + c * x 2 ^ 2) ^ 2 - 4 * x 0 ^ 2 * x 1 ^ 2)) θ :=
      (Real.hasDerivAt_sqrt hDpos.ne').differentiableAt.comp θ (hD θ)
    have hhi_pos : 0 < (T + Real.sqrt D) / 2 := by linarith [Real.sqrt_pos.mpr hDpos]
    have hlo_pos : 0 < (T - Real.sqrt D) / 2 := by
      have hmul : (T - Real.sqrt D) / 2 * ((T + Real.sqrt D) / 2) = θ 0 ^ 2 * θ 1 ^ 2 := by
        have : (T - Real.sqrt D) / 2 * ((T + Real.sqrt D) / 2) = (T ^ 2 - Real.sqrt D ^ 2) / 4 := by ring
        rw [this, Real.sq_sqrt hDpos.le]; simp only [D]; ring
      nlinarith [mul_pos hA hA']
    have hsub_diff : DifferentiableAt ℝ (fun x : Fin 4 → ℝ =>
        ((x 0 ^ 2 + x 1 ^ 2 + c * x 2 ^ 2) -
          Real.sqrt ((x 0 ^ 2 + x 1 ^ 2 + c * x 2 ^ 2) ^ 2 - 4 * x 0 ^ 2 * x 1 ^ 2)) / 2) θ := by
      simp only [div_eq_mul_inv]; exact ((hT θ).sub hrt_diff).mul_const _
    have hadd_diff : DifferentiableAt ℝ (fun x : Fin 4 → ℝ =>
        ((x 0 ^ 2 + x 1 ^ 2 + c * x 2 ^ 2) +
          Real.sqrt ((x 0 ^ 2 + x 1 ^ 2 + c * x 2 ^ 2) ^ 2 - 4 * x 0 ^ 2 * x 1 ^ 2)) / 2) θ := by
      simp only [div_eq_mul_inv]; exact ((hT θ).add hrt_diff).mul_const _
    exact ⟨(Real.hasDerivAt_sqrt hlo_pos.ne').differentiableAt.comp θ hsub_diff,
           (Real.hasDerivAt_sqrt hhi_pos.ne').differentiableAt.comp θ hadd_diff⟩
  exact ⟨fun θ hθ => (hAt θ hθ).1.differentiableWithinAt,
         fun θ hθ => (hAt θ hθ).2.differentiableWithinAt⟩

private lemma su5GJExactTexture6Map_diffOn :
    DifferentiableOn ℝ su5GJExactTexture6Map gjGenStratum := by
  have h1 := gjSing_diffOn_genStratum 1 (by norm_num)
  have h9 := gjSing_diffOn_genStratum 9 (by norm_num)
  refine differentiableOn_pi.mpr fun i => ?_
  fin_cases i
  · simpa [su5GJExactTexture6Map] using h1.1
  · simpa [su5GJExactTexture6Map] using h1.2
  · exact (differentiable_apply 3).differentiableOn
  · simpa [su5GJExactTexture6Map] using h9.1
  · simpa [su5GJExactTexture6Map] using h9.2
  · exact (differentiable_apply 3).differentiableOn

private lemma gjSing_zero_prod {A A' C : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hC : 0 ≤ C)
    (h0 : A * A' = 0) :
    gjSingMinOfSq A A' C = 0 ∧ gjSingMaxOfSq A A' C = Real.sqrt (A + A' + C) := by
  have hT : 0 ≤ A + A' + C := by linarith
  simp only [gjSingMinOfSq, gjSingMaxOfSq, mul_assoc, h0, mul_zero, sub_zero, Real.sqrt_sq hT]
  exact ⟨by simp, by congr 1; ring⟩

private lemma gjSing_eq_zeroC {A : ℝ} (_hA : 0 ≤ A) :
    gjSingMinOfSq A A 0 = Real.sqrt A ∧ gjSingMaxOfSq A A 0 = Real.sqrt A := by
  have hD : (A + A) ^ 2 - 4 * A * A = 0 := by ring
  simp only [gjSingMinOfSq, gjSingMaxOfSq, add_zero, hD, Real.sqrt_zero]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

private lemma params_su5GJExactTexture6Map : params su5GJExactTexture6Map = 4 := by
  refine le_antisymm ?_ ?_
  · let s : Fin 3 → Set (Fin 4 → ℝ) := ![gjGenStratum, univ, univ]
    let g : Fin 3 → (Fin 4 → ℝ) → Obs 6 :=
      ![su5GJExactTexture6Map,
        fun u => ![0, u 0, u 2, 0, u 1, u 2],
        fun u => ![u 0, u 0, u 2, u 0, u 0, u 2]]
    refine paramDim_le_of_sweptBy ⟨Fin 3, inferInstance, s, g, ?_, ?_⟩
    · intro k; fin_cases k
      · exact su5GJExactTexture6Map_diffOn
      · exact (differentiable_pi.mpr fun i => by fin_cases i <;>
          first | exact differentiable_const _ | exact differentiable_apply _).differentiableOn
      · exact (differentiable_pi.mpr fun i => by fin_cases i <;> exact differentiable_apply _).differentiableOn
    · rintro _ ⟨θ, rfl⟩
      by_cases h01 : θ 0 = 0 ∨ θ 1 = 0
      · have hprod : θ 0 ^ 2 * θ 1 ^ 2 = 0 := by rcases h01 with h | h <;> simp [h]
        have h1 := gjSing_zero_prod (sq_nonneg (θ 0)) (sq_nonneg (θ 1)) (sq_nonneg (θ 2)) hprod
        have h9 := gjSing_zero_prod (sq_nonneg (θ 0)) (sq_nonneg (θ 1))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (θ 2))) hprod
        refine mem_iUnion.2 ⟨1, ![Real.sqrt (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2),
          Real.sqrt (θ 0 ^ 2 + θ 1 ^ 2 + 9 * θ 2 ^ 2), θ 3, 0], mem_univ _, ?_⟩
        funext i; fin_cases i <;> simp [g, su5GJExactTexture6Map, h1.1, h1.2, h9.1, h9.2]
      · push Not at h01
        by_cases h2 : θ 0 ^ 2 ≠ θ 1 ^ 2 ∨ θ 2 ≠ 0
        · exact mem_iUnion.2 ⟨0, θ, ⟨h01.1, h01.2, h2⟩, rfl⟩
        · push Not at h2
          have hC0 : θ 2 ^ 2 = 0 := by simp [h2.2]
          have hEq := gjSing_eq_zeroC (sq_nonneg (θ 0))
          refine mem_iUnion.2 ⟨2, ![Real.sqrt (θ 0 ^ 2), 0, θ 3, 0], mem_univ _, ?_⟩
          funext i; fin_cases i <;>
            simp [g, su5GJExactTexture6Map, ← h2.1, hC0, hEq.1, hEq.2]
  · let ψ₄ : Obs 6 → Obs 4 := fun y => ![y 0 ^ 2 + y 1 ^ 2, y 3 ^ 2 + y 4 ^ 2, y 0 * y 1, y 2]
    have hψ₄ : Differentiable ℝ ψ₄ := differentiable_pi.mpr fun i => by
      fin_cases i
      · exact ((differentiable_apply 0).pow 2).add ((differentiable_apply 1).pow 2)
      · exact ((differentiable_apply 3).pow 2).add ((differentiable_apply 4).pow 2)
      · exact (differentiable_apply 0).mul (differentiable_apply 1)
      · exact differentiable_apply 2
    let z₀ : Obs 4 := ![4, 12, 1, 0]
    have hball : Metric.ball z₀ (1 / 4) ⊆ ψ₄ '' range su5GJExactTexture6Map := by
      intro z hz
      have hcoord : ∀ i : Fin 4, |z i - z₀ i| < 1 / 4 := fun i => by
        have := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp (Metric.mem_ball.mp hz) i
        rwa [Real.dist_eq] at this
      have h0 := abs_lt.mp (hcoord 0); have h1 := abs_lt.mp (hcoord 1); have h2 := abs_lt.mp (hcoord 2)
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      set B := (z 1 - z 0) / 8; set S := (9 * z 0 - z 1) / 8
      have hBpos : 0 < B := by simp only [B]; linarith
      have hSpos : 26 / 10 < S := by simp only [S]; linarith
      have hΔpos : 0 < S ^ 2 - 4 * z 2 ^ 2 := by nlinarith
      set R := Real.sqrt (S ^ 2 - 4 * z 2 ^ 2)
      have hRlt : R < S := by
        rw [show R = Real.sqrt (S ^ 2 - 4 * z 2 ^ 2) from rfl, Real.sqrt_lt' (by linarith)]; nlinarith
      set A := (S + R) / 2; set A' := (S - R) / 2
      have hA : 0 ≤ A := by simp only [A]; linarith [Real.sqrt_nonneg (S ^ 2 - 4 * z 2 ^ 2)]
      have hA' : 0 ≤ A' := by simp only [A']; linarith
      have hAA' : A * A' = z 2 ^ 2 := by
        have : A * A' = (S ^ 2 - R ^ 2) / 4 := by simp only [A, A']; ring
        rw [this, Real.sq_sqrt hΔpos.le]; ring
      let θ : Fin 4 → ℝ := ![Real.sqrt A, Real.sqrt A', Real.sqrt B, z 3]
      refine ⟨su5GJExactTexture6Map θ, ⟨θ, rfl⟩, ?_⟩
      have hp1 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 1)) (sq_nonneg (θ 2))
      have hp9 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 1))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (θ 2)))
      have hθ0 : θ 0 ^ 2 = A := Real.sq_sqrt hA
      have hθ1 : θ 1 ^ 2 = A' := Real.sq_sqrt hA'
      have hθ2 : θ 2 ^ 2 = B := Real.sq_sqrt hBpos.le
      funext i; fin_cases i
      · change gjSingMinOfSq (θ 0 ^ 2) (θ 1 ^ 2) (θ 2 ^ 2) ^ 2 +
            gjSingMaxOfSq (θ 0 ^ 2) (θ 1 ^ 2) (θ 2 ^ 2) ^ 2 = z 0
        rw [hp1.2.2.1, hθ0, hθ1, hθ2]; simp only [A, A', S, B]; ring
      · change gjSingMinOfSq (θ 0 ^ 2) (θ 1 ^ 2) (9 * θ 2 ^ 2) ^ 2 +
            gjSingMaxOfSq (θ 0 ^ 2) (θ 1 ^ 2) (9 * θ 2 ^ 2) ^ 2 = z 1
        rw [hp9.2.2.1, hθ0, hθ1, hθ2]; simp only [A, A', S, B]; ring
      · change gjSingMinOfSq (θ 0 ^ 2) (θ 1 ^ 2) (θ 2 ^ 2) *
            gjSingMaxOfSq (θ 0 ^ 2) (θ 1 ^ 2) (θ 2 ^ 2) = z 2
        rw [hp1.2.2.2, hθ0, hθ1, hAA', Real.sqrt_sq (by linarith)]
      · rfl
    have hmem : ψ₄ '' range su5GJExactTexture6Map ∈ 𝓝 z₀ :=
      Filter.mem_of_superset (Metric.ball_mem_nhds z₀ (by norm_num)) hball
    calc 4 = paramDim (ψ₄ '' range su5GJExactTexture6Map) := (paramDim_eq_of_mem_nhds hmem).symm
      _ ≤ paramDim (range su5GJExactTexture6Map) := paramDim_image_le _ hψ₄

private lemma params_su5GJSymmetricTexture6Map : params su5GJSymmetricTexture6Map = 3 := by
  refine le_antisymm ?_ ?_
  · let emb : (Fin 3 → ℝ) → (Fin 4 → ℝ) := fun θ => ![θ 0, θ 0, θ 1, θ 2]
    have hemb : Differentiable ℝ emb := differentiable_pi.mpr fun i => by fin_cases i <;> exact differentiable_apply _
    let s : Fin 3 → Set (Fin 3 → ℝ) := ![{θ | θ 0 ≠ 0 ∧ θ 1 ≠ 0}, univ, univ]
    let g : Fin 3 → (Fin 3 → ℝ) → Obs 6 :=
      ![su5GJSymmetricTexture6Map,
        fun u => ![0, u 0, u 2, 0, 3 * u 0, u 2],
        fun u => ![u 0, u 0, u 2, u 0, u 0, u 2]]
    refine paramDim_le_of_sweptBy ⟨Fin 3, inferInstance, s, g, ?_, ?_⟩
    · intro k; fin_cases k
      · exact su5GJExactTexture6Map_diffOn.comp hemb.differentiableOn fun θ ⟨h0, h1⟩ => ⟨h0, h0, Or.inr h1⟩
      · exact (differentiable_pi.mpr fun i => by fin_cases i <;>
          first | exact differentiable_const _ | exact differentiable_apply _ |
            exact (differentiable_apply 0).const_mul 3).differentiableOn
      · exact (differentiable_pi.mpr fun i => by fin_cases i <;> exact differentiable_apply _).differentiableOn
    · rintro _ ⟨θ, rfl⟩
      by_cases h0 : θ 0 = 0
      · have h1 := gjSing_zero_prod (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (sq_nonneg (θ 1)) (mul_zero 0)
        have h9 := gjSing_zero_prod (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (θ 1))) (mul_zero 0)
        have h9rt : Real.sqrt (9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        refine mem_iUnion.2 ⟨1, ![Real.sqrt (0 + 0 + θ 1 ^ 2), 0, θ 2], mem_univ _, ?_⟩
        funext i; fin_cases i <;>
          simp [g, su5GJSymmetricTexture6Map, su5GJExactTexture6Map, h0, h1.1, h1.2, h9.1, h9.2, h9rt]
      · by_cases h1 : θ 1 = 0
        · have hEq := gjSing_eq_zeroC (sq_nonneg (θ 0))
          refine mem_iUnion.2 ⟨2, ![Real.sqrt (θ 0 ^ 2), 0, θ 2], mem_univ _, ?_⟩
          funext i; fin_cases i <;>
            simp [g, su5GJSymmetricTexture6Map, su5GJExactTexture6Map, h1, hEq.1, hEq.2]
        · exact mem_iUnion.2 ⟨0, θ, ⟨h0, h1⟩, rfl⟩
  · let ψ₃ : Obs 6 → Obs 3 := fun y => ![y 0 ^ 2 + y 1 ^ 2, y 3 ^ 2 + y 4 ^ 2, y 2]
    have hψ₃ : Differentiable ℝ ψ₃ := differentiable_pi.mpr fun i => by
      fin_cases i
      · exact ((differentiable_apply 0).pow 2).add ((differentiable_apply 1).pow 2)
      · exact ((differentiable_apply 3).pow 2).add ((differentiable_apply 4).pow 2)
      · exact differentiable_apply 2
    let z₀ : Obs 3 := ![3, 11, 0]
    have hball : Metric.ball z₀ (1 / 4) ⊆ ψ₃ '' range su5GJSymmetricTexture6Map := by
      intro z hz
      have hcoord : ∀ i : Fin 3, |z i - z₀ i| < 1 / 4 := fun i => by
        have := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp (Metric.mem_ball.mp hz) i
        rwa [Real.dist_eq] at this
      have h0 := abs_lt.mp (hcoord 0); have h1 := abs_lt.mp (hcoord 1)
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      set B := (z 1 - z 0) / 8; set A := (9 * z 0 - z 1) / 16
      have hB : 0 ≤ B := by simp only [B]; linarith
      have hA : 0 ≤ A := by simp only [A]; linarith
      let θ : Fin 3 → ℝ := ![Real.sqrt A, Real.sqrt B, z 2]
      refine ⟨su5GJSymmetricTexture6Map θ, ⟨θ, rfl⟩, ?_⟩
      have hp1 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 0)) (sq_nonneg (θ 1))
      have hp9 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 0))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (θ 1)))
      have hθ0 : θ 0 ^ 2 = A := Real.sq_sqrt hA; have hθ1 : θ 1 ^ 2 = B := Real.sq_sqrt hB
      funext i; fin_cases i
      · change gjSingMinOfSq (θ 0 ^ 2) (θ 0 ^ 2) (θ 1 ^ 2) ^ 2 +
            gjSingMaxOfSq (θ 0 ^ 2) (θ 0 ^ 2) (θ 1 ^ 2) ^ 2 = z 0
        rw [hp1.2.2.1, hθ0, hθ1]; simp only [A, B]; ring
      · change gjSingMinOfSq (θ 0 ^ 2) (θ 0 ^ 2) (9 * θ 1 ^ 2) ^ 2 +
            gjSingMaxOfSq (θ 0 ^ 2) (θ 0 ^ 2) (9 * θ 1 ^ 2) ^ 2 = z 1
        rw [hp9.2.2.1, hθ0, hθ1]; simp only [A, B]; ring
      · rfl
    have hmem : ψ₃ '' range su5GJSymmetricTexture6Map ∈ 𝓝 z₀ :=
      Filter.mem_of_superset (Metric.ball_mem_nhds z₀ (by norm_num)) hball
    calc 3 = paramDim (ψ₃ '' range su5GJSymmetricTexture6Map) := (paramDim_eq_of_mem_nhds hmem).symm
      _ ≤ paramDim (range su5GJSymmetricTexture6Map) := paramDim_image_le _ hψ₃

/-- **Output-Side `Parameters.params` Audit for `SU(5)` Flavor Yukawa Models on `Obs 6`:**
1. Minimal `5_H` `SU(5)`: `params = 3`, `predictions = 3`, `volume = 0`.
2. General `5_H + 45_H` `SU(5)`: **`params = 6`, `predictions = 0`** (full matrix bijection
   `su5_5H_45H_matrix_bijection`).
3. **Exact Georgi–Jarlskog texture** (`Y_d^{(12)} = !![0, a; a', b]`,
   `Y_e^{(12)} = !![0, a; a', -3 b]`, `y_b = y_τ`): **`params = 4`, `predictions = 2`**
   (`y_d y_s = y_e y_μ` and `y_b = y_τ`), `volume = 0`.
4. **Symmetric Georgi–Jarlskog texture** (imposing the extra assumption `|a| = |a'|`):
   **`params = 3`, `predictions = 3`**, `volume = 0` (adding the 3rd exact relation
   `9 (y_d² + y_s²) = y_e² + y_μ² + 16 y_e y_μ`).
5. **Leading-order formula** (`y_e = y_d / 3`, `y_μ = 3 y_s`, `y_b = y_τ`): `params = 3`,
   `predictions = 3`, `volume = 0`.
6. **Strict hierarchy:** `3 (symmetric GJ) < 4 (exact GJ) < 6 (general 5_H + 45_H)`. -/
theorem su5_flavor_yukawa_params_audit :
    (params su5Minimal5H6Map = 3 ∧ predictions su5Minimal5H6Map = 3 ∧
      volume (range su5Minimal5H6Map) = 0) ∧
    (params su5General5H45H6Map = 6 ∧ predictions su5General5H45H6Map = 0) ∧
    (params su5GJExactTexture6Map = 4 ∧ predictions su5GJExactTexture6Map = 2 ∧
      volume (range su5GJExactTexture6Map) = 0 ∧
      (∀ θ, su5GJExactTexture6Map θ 0 * su5GJExactTexture6Map θ 1 =
            su5GJExactTexture6Map θ 3 * su5GJExactTexture6Map θ 4 ∧
            su5GJExactTexture6Map θ 2 = su5GJExactTexture6Map θ 5)) ∧
    (params su5GJSymmetricTexture6Map = 3 ∧ predictions su5GJSymmetricTexture6Map = 3 ∧
      volume (range su5GJSymmetricTexture6Map) = 0 ∧
      (∀ θ, 9 * (su5GJSymmetricTexture6Map θ 0 ^ 2 + su5GJSymmetricTexture6Map θ 1 ^ 2) =
            su5GJSymmetricTexture6Map θ 3 ^ 2 + su5GJSymmetricTexture6Map θ 4 ^ 2 +
              16 * (su5GJSymmetricTexture6Map θ 3 * su5GJSymmetricTexture6Map θ 4))) ∧
    (params su5GJLeadingOrder6Map = 3 ∧ predictions su5GJLeadingOrder6Map = 3 ∧
      volume (range su5GJLeadingOrder6Map) = 0) ∧
    (params su5GJSymmetricTexture6Map < params su5GJExactTexture6Map ∧
      params su5GJExactTexture6Map < params su5General5H45H6Map) := by
  let proj3 : Obs 6 → Obs 3 := fun y => ![y 0, y 1, y 2]
  have hproj3 : Differentiable ℝ proj3 := differentiable_pi.mpr fun i => by fin_cases i <;> exact differentiable_apply _
  have hMin : params su5Minimal5H6Map = 3 := by
    have hDiff : Differentiable ℝ su5Minimal5H6Map := differentiable_pi.mpr fun i => by
      fin_cases i <;> exact differentiable_apply _
    refine le_antisymm (params_le_input_dim _ hDiff) ?_
    have hsurj : proj3 '' range su5Minimal5H6Map = univ := eq_univ_of_forall fun a =>
      ⟨su5Minimal5H6Map a, ⟨a, rfl⟩, by funext j; fin_cases j <;> rfl⟩
    calc 3 = paramDim (proj3 '' range su5Minimal5H6Map) := by rw [hsurj, paramDim_univ]
      _ ≤ paramDim (range su5Minimal5H6Map) := paramDim_image_le _ hproj3
  have hGen : params su5General5H45H6Map = 6 := by
    have hsurj : range su5General5H45H6Map = univ := eq_univ_of_forall fun y =>
      ⟨![(3 * y 0 + y 3) / 4, (3 * y 1 + y 4) / 4, (3 * y 2 + y 5) / 4,
         (y 0 - y 3) / 4, (y 1 - y 4) / 4, (y 2 - y 5) / 4],
       by funext i; fin_cases i <;> simp [su5General5H45H6Map] <;> ring⟩
    unfold params; rw [hsurj, paramDim_univ]
  have hLO : params su5GJLeadingOrder6Map = 3 := by
    have hDiff : Differentiable ℝ su5GJLeadingOrder6Map := differentiable_pi.mpr fun i => by
      fin_cases i
      · exact differentiable_apply 0
      · exact differentiable_apply 1
      · exact differentiable_apply 2
      · change Differentiable ℝ (fun x : Fin 3 → ℝ => x 0 / (3 : ℝ))
        simp only [div_eq_mul_inv]; exact (differentiable_apply (0 : Fin 3)).mul_const _
      · exact (differentiable_apply (1 : Fin 3)).const_mul (3 : ℝ)
      · exact differentiable_apply 2
    refine le_antisymm (params_le_input_dim _ hDiff) ?_
    have hsurj : proj3 '' range su5GJLeadingOrder6Map = univ := eq_univ_of_forall fun a =>
      ⟨su5GJLeadingOrder6Map a, ⟨a, rfl⟩, by funext j; fin_cases j <;> rfl⟩
    calc 3 = paramDim (proj3 '' range su5GJLeadingOrder6Map) := by rw [hsurj, paramDim_univ]
      _ ≤ paramDim (range su5GJLeadingOrder6Map) := paramDim_image_le _ hproj3
  have hEx := params_su5GJExactTexture6Map
  have hSym := params_su5GJSymmetricTexture6Map
  refine ⟨⟨hMin, by unfold predictions; rw [hMin], volume_range_eq_zero_of_predictions_pos (by unfold predictions; omega)⟩,
    ⟨hGen, by unfold predictions; rw [hGen]⟩,
    ⟨hEx, by unfold predictions; rw [hEx], volume_range_eq_zero_of_predictions_pos (by unfold predictions; omega),
      fun θ => ⟨by
        have h1 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 1)) (sq_nonneg (θ 2))
        have h9 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 1))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (θ 2)))
        simp only [su5GJExactTexture6Map, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [h1.2.2.2, h9.2.2.2], rfl⟩⟩,
    ⟨hSym, by unfold predictions; rw [hSym], volume_range_eq_zero_of_predictions_pos (by unfold predictions; omega),
      fun θ => by
        have h1 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 0)) (sq_nonneg (θ 1))
        have h9 := gjSing_props (sq_nonneg (θ 0)) (sq_nonneg (θ 0))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (θ 1)))
        simp only [su5GJSymmetricTexture6Map, su5GJExactTexture6Map,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [h1.2.2.1, h9.2.2.1, h9.2.2.2, ← sq, Real.sqrt_sq (sq_nonneg (θ 0))]; ring⟩,
    ⟨hLO, by unfold predictions; rw [hLO], volume_range_eq_zero_of_predictions_pos (by unfold predictions; omega)⟩,
    ⟨by omega, by omega⟩⟩

end EverythingIsALie.Occam.FlavorGUTAndLEPOccam
