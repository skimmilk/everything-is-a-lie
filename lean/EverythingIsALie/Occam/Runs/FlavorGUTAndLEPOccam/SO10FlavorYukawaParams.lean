/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.FlavorGUTAndLEPOccam.SO10JetCert
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Output-Side `Parameters.params` for Minimal `SO(10)` `10_H` and `10_H + 126̄_H` Yukawa Sectors

Computes exact output-side `Parameters.params` and `predictions` (directly via
`Parameters/Parameter.lean`, never hand-typed) for renormalizable `SO(10)` charged-fermion
mass and CKM sectors (`16 ⊗ 16 = 10_s ⊕ 120_a ⊕ 126_s`):

1. **Exact Babu–Mohapatra Matrix Sum Rule (`so10_babu_mohapatra_sum_rule`):**
   From `M_d = H + F`, `M_e = H - 3 F`, `M_u = r₁ H + r₂ F` (`H, F` complex symmetric `3 × 3`),
   proves `M_u = ((3 r₁ + r₂) / 4) M_d + ((r₁ - r₂) / 4) M_e`.
2. **Diagonal (Zero-Mixing) `10_H + 126̄_H` on `Obs 9` (`so10_diagonal_10_126_obs9_params`):**
   `8` real parameters `(h₁, h₂, h₃, f₁, f₂, f₃, r₁, r₂)` give `params = 8`, `predictions = 1`,
   `volume = 0`, and `det !![m_u, m_c, m_t; m_d, m_s, m_b; m_e, m_μ, m_τ] = 0`.
3. **Full `Obs 13` Charged-Fermion + CKM Weak-Basis Invariant Hierarchy (`so10_obs13_yukawa_params_hierarchy`):**
   - Single complex `10_H` (`4` inputs): `params = 4`, `predictions = 9`, `volume = 0`;
   - Real / CP-conserving `10_H + 126̄_H` (`11` inputs): `params ≤ 11`, `predictions ≥ 2`, `volume = 0`;
   - Spontaneous-CP `10_H + 126̄_H` (`12` inputs): `params ≤ 12`, `predictions ≥ 1`, `volume = 0`;
   - General complex `10_H + 126̄_H` (`18` inputs): **`params = 13`, `predictions = 0`** (from
     `SO10JetCert.so10Complex10And126Obs13_params_eq_13`), proving zero tested predictions on
     charged-fermion masses and CKM alone (predictivity requires neutrino/PMNS observables or
     extra CP/texture restrictions cutting `18` below `13`).
-/

open MeasureTheory Set Matrix
open scoped Matrix
open EverythingIsALie.Parameters

namespace EverythingIsALie.Occam.FlavorGUTAndLEPOccam

/-! ## 1. Babu–Mohapatra Matrix Sum Rule & Diagonal `Obs 9` Parameter Count -/

/-- **Exact Babu–Mohapatra `SO(10)` Yukawa Sum Rule:**
`M_d = H + F`, `M_e = H - 3 F`, `M_u = r₁ H + r₂ F` satisfy
`M_u = ((3 r₁ + r₂) / 4) M_d + ((r₁ - r₂) / 4) M_e`. -/
theorem so10_babu_mohapatra_sum_rule (H F : Matrix (Fin 3) (Fin 3) ℂ) (r₁ r₂ : ℂ) :
    let Md := H + F
    let Me := H - (3 : ℂ) • F
    let Mu := r₁ • H + r₂ • F
    Mu = ((3 * r₁ + r₂) / 4) • Md + ((r₁ - r₂) / 4) • Me := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Diagonal (zero-mixing) `10_H + 126̄_H` `SO(10)` mass map on `Obs 9 = (m_u, m_c, m_t, m_d,
m_s, m_b, m_e, m_μ, m_τ)` from `8` real couplings `(h₁, h₂, h₃, f₁, f₂, f₃, r₁, r₂)`. -/
def so10Diag10And126Obs9 (θ : Fin 8 → ℝ) : Obs 9 :=
  ![θ 6 * θ 0 + θ 7 * θ 3, θ 6 * θ 1 + θ 7 * θ 4, θ 6 * θ 2 + θ 7 * θ 5,
    θ 0 + θ 3, θ 1 + θ 4, θ 2 + θ 5,
    θ 0 - 3 * θ 3, θ 1 - 3 * θ 4, θ 2 - 3 * θ 5]

/-- **Diagonal `10_H + 126̄_H` `SO(10)` on `Obs 9`:**
`params = 8`, `predictions = 1`, `volume = 0`, and every image point satisfies the exact
determinantal mass relation `det !![m_u, m_c, m_t; m_d, m_s, m_b; m_e, m_μ, m_τ] = 0`. -/
theorem so10_diagonal_10_126_obs9_params :
    params so10Diag10And126Obs9 = 8 ∧
    predictions so10Diag10And126Obs9 = 1 ∧
    volume (range so10Diag10And126Obs9) = 0 ∧
    (∀ θ : Fin 8 → ℝ,
      let y := so10Diag10And126Obs9 θ
      Matrix.det !![y 0, y 1, y 2; y 3, y 4, y 5; y 6, y 7, y 8] = 0) := by
  have hDiff : Differentiable ℝ so10Diag10And126Obs9 := differentiable_pi.mpr fun i => by
    fin_cases i <;> dsimp [so10Diag10And126Obs9] <;>
      first
      | exact ((differentiable_apply (6 : Fin 8)).mul (differentiable_apply _)).add
          ((differentiable_apply 7).mul (differentiable_apply _))
      | exact (differentiable_apply _).add (differentiable_apply _)
      | exact (differentiable_apply _).sub ((differentiable_apply _).const_mul 3)
  have hUp : params so10Diag10And126Obs9 ≤ 8 := params_le_input_dim _ hDiff
  let π8 : Obs 9 → Obs 8 := fun y => ![y 0, y 1, y 3, y 4, y 5, y 6, y 7, y 8]
  have hπ8 : Differentiable ℝ π8 := differentiable_pi.mpr fun i => by
    fin_cases i <;> exact differentiable_apply _
  let U8 : Set (Obs 8) := {z | z 2 * z 6 - z 3 * z 5 ≠ 0}
  have hU8Open : IsOpen U8 :=
    isOpen_ne_fun (((continuous_apply 2).mul (continuous_apply 6)).sub
      ((continuous_apply 3).mul (continuous_apply 5))) continuous_const
  have hU8Sub : U8 ⊆ π8 '' range so10Diag10And126Obs9 := by
    intro z hz
    let h0 := (3 * z 2 + z 5) / 4; let f0 := (z 2 - z 5) / 4
    let h1 := (3 * z 3 + z 6) / 4; let f1 := (z 3 - z 6) / 4
    let h2 := (3 * z 4 + z 7) / 4; let f2 := (z 4 - z 7) / 4
    let det2 := h0 * f1 - h1 * f0
    have hdet2 : det2 ≠ 0 := by
      have heq : det2 = (z 3 * z 5 - z 2 * z 6) / 4 := by unfold det2 h0 f0 h1 f1; ring
      rw [heq]; intro h; apply hz; linarith
    let r1 := (z 0 * f1 - z 1 * f0) / det2; let r2 := (h0 * z 1 - h1 * z 0) / det2
    refine ⟨so10Diag10And126Obs9 ![h0, h1, h2, f0, f1, f2, r1, r2], ⟨_, rfl⟩, ?_⟩
    funext i; fin_cases i
    · change r1 * h0 + r2 * f0 = z 0; dsimp only [r1, r2]; field_simp [hdet2]; unfold det2; ring
    · change r1 * h1 + r2 * f1 = z 1; dsimp only [r1, r2]; field_simp [hdet2]; unfold det2; ring
    · change h0 + f0 = z 2; dsimp only [h0, f0]; ring
    · change h1 + f1 = z 3; dsimp only [h1, f1]; ring
    · change h2 + f2 = z 4; dsimp only [h2, f2]; ring
    · change h0 - 3 * f0 = z 5; dsimp only [h0, f0]; ring
    · change h1 - 3 * f1 = z 6; dsimp only [h1, f1]; ring
    · change h2 - 3 * f2 = z 7; dsimp only [h2, f2]; ring
  have hmem : (![0, 0, 1, 0, 0, 0, 1, 0] : Obs 8) ∈ U8 := by
    change (1 : ℝ) * 1 - 0 * 0 ≠ 0; norm_num
  have hLow : 8 ≤ params so10Diag10And126Obs9 := by
    have hnhds : π8 '' range so10Diag10And126Obs9 ∈ nhds (![0, 0, 1, 0, 0, 0, 1, 0] : Obs 8) :=
      Filter.mem_of_superset (hU8Open.mem_nhds hmem) hU8Sub
    calc 8 = paramDim (π8 '' range so10Diag10And126Obs9) := (paramDim_eq_of_mem_nhds hnhds).symm
      _ ≤ paramDim (range so10Diag10And126Obs9) := paramDim_image_le _ hπ8
  have hPar : params so10Diag10And126Obs9 = 8 := le_antisymm hUp hLow
  have hPred : predictions so10Diag10And126Obs9 = 1 := by unfold predictions; rw [hPar]
  refine ⟨hPar, hPred, volume_range_eq_zero_of_predictions_pos (by omega), fun θ => ?_⟩
  simp only [so10Diag10And126Obs9, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ## 2. Full `Obs 13` Charged-Fermion & CKM Hierarchy (`10_H` vs. `10_H + 126̄_H`) -/

/-- Single complex `10_H` `SO(10)` (`F = 0`, `4` real parameters `(h₀, h₁, h₂, r₁)`) on `Obs 13`. -/
def so10Single10Obs13 (θ : Fin 4 → ℝ) : Obs 13 :=
  so10Complex10And126Obs13 ![θ 0, θ 1, θ 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, θ 3, 0, 0]

/-- Real / CP-conserving `10_H + 126̄_H` `SO(10)` (`11` real parameters: real `H, F, r₁, r₂`) on `Obs 13`. -/
def so10Real10And126Obs13 (θ : Fin 11 → ℝ) : Obs 13 :=
  so10Complex10And126Obs13
    ![θ 0, θ 1, θ 2, θ 3, 0, θ 4, 0, θ 5, 0, θ 6, 0, θ 7, 0, θ 8, 0, θ 9, θ 10, 0]

/-- Spontaneous-CP `10_H + 126̄_H` `SO(10)` (`12` real parameters: real `Y_{10}, Y_{126}` +
complex VEV ratio `r₂ ∈ ℂ`) on `Obs 13`. -/
def so10SpontCP10And126Obs13 (θ : Fin 12 → ℝ) : Obs 13 :=
  so10Complex10And126Obs13
    ![θ 0, θ 1, θ 2, θ 3, 0, θ 4, 0, θ 5, 0, θ 6, 0, θ 7, 0, θ 8, 0, θ 9, θ 10, θ 11]

private lemma diff_matMul3 {p : ℕ} {A B : (Fin p → ℝ) → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ i j, Differentiable ℝ fun x => A x i j) (hB : ∀ i j, Differentiable ℝ fun x => B x i j) :
    ∀ i j, Differentiable ℝ fun x => (A x * B x) i j := fun i j => by
  have heq : (fun x => (A x * B x) i j) = fun x =>
      A x i 0 * B x 0 j + A x i 1 * B x 1 j + A x i 2 * B x 2 j := by
    funext x; simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [heq]; exact (((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).add ((hA i 2).mul (hB 2 j))

private lemma diff_matDag3 {p : ℕ} {A : (Fin p → ℝ) → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ i j, Differentiable ℝ fun x => A x i j) :
    ∀ i j, Differentiable ℝ fun x => (A x)ᴴ i j := fun i j => Complex.conjCLE.differentiable.comp (hA j i)

private lemma diff_matTrace3 {p : ℕ} {A : (Fin p → ℝ) → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ i j, Differentiable ℝ fun x => A x i j) : Differentiable ℝ fun x => Matrix.trace (A x) := by
  have heq : (fun x => Matrix.trace (A x)) = fun x => A x 0 0 + A x 1 1 + A x 2 2 := by
    funext x; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  rw [heq]; exact ((hA 0 0).add (hA 1 1)).add (hA 2 2)

private lemma diff_so10Complex10And126Obs13 : Differentiable ℝ so10Complex10And126Obs13 := by
  have hc : ∀ k : Fin 18, Differentiable ℝ (fun x : Fin 18 → ℝ => (x k : ℂ)) := fun k =>
    Complex.ofRealCLM.differentiable.comp (differentiable_apply k)
  have hmk : ∀ a b : Fin 18, Differentiable ℝ (fun x : Fin 18 → ℝ => (⟨x a, x b⟩ : ℂ)) := fun a b => by
    have heq : (fun x : Fin 18 → ℝ => (⟨x a, x b⟩ : ℂ)) =
        fun x => (x a : ℂ) + (x b : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [heq]; exact (hc a).add ((hc b).mul_const Complex.I)
  have hH : ∀ i j : Fin 3, Differentiable ℝ (fun x : Fin 18 → ℝ =>
      (!![(x 0 : ℂ), 0, 0; 0, (x 1 : ℂ), 0; 0, 0, (x 2 : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ) i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hc, differentiable_const]
  have hF : ∀ i j : Fin 3, Differentiable ℝ (fun x : Fin 18 → ℝ =>
      (!![⟨x 3, x 4⟩, ⟨x 5, x 6⟩, ⟨x 7, x 8⟩; ⟨x 5, x 6⟩, ⟨x 9, x 10⟩, ⟨x 11, x 12⟩;
          ⟨x 7, x 8⟩, ⟨x 11, x 12⟩, ⟨x 13, x 14⟩] : Matrix (Fin 3) (Fin 3) ℂ) i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hmk]
  have hMd := fun i j => (hH i j).add (hF i j)
  have hMe := fun i j => (hH i j).sub ((hF i j).const_mul (3 : ℂ))
  have hMu := fun i j => ((hc 15).mul (hH i j)).add ((hmk 16 17).mul (hF i j))
  have hHu := diff_matMul3 (diff_matDag3 hMu) hMu; have hHd := diff_matMul3 (diff_matDag3 hMd) hMd
  have hHe := diff_matMul3 (diff_matDag3 hMe) hMe
  have hHu2 := diff_matMul3 hHu hHu; have hHd2 := diff_matMul3 hHd hHd; have hHe2 := diff_matMul3 hHe hHe
  refine differentiable_pi.mpr fun i => ?_
  fin_cases i
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 hHu)
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 hHu2)
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 (diff_matMul3 hHu2 hHu))
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 hHd)
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 hHd2)
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 (diff_matMul3 hHd2 hHd))
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 hHe)
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 hHe2)
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 (diff_matMul3 hHe2 hHe))
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 (diff_matMul3 hHu hHd))
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 (diff_matMul3 hHu2 hHd))
  · exact Complex.reCLM.differentiable.comp (diff_matTrace3 (diff_matMul3 hHu hHd2))
  · exact Complex.imCLM.differentiable.comp
      (diff_matTrace3 (diff_matMul3 (diff_matMul3 (diff_matMul3 hHu2 hHd2) hHu) hHd))

private def single10Jac4Q : Matrix (Fin 4) (Fin 4) ℚ :=
  !![2, 4, 6, 0; 4, 32, 108, 0; 6, 192, 1458, 0; 2, 4, 6, 28]

private theorem single10Jac4Q_mul_inv : single10Jac4Q * gaussInvQ 4 single10Jac4Q = 1 := by
  decide +kernel

/-- **Complete Output-Side `Parameters.params` Hierarchy for `SO(10)` Charged-Fermion & CKM Models (`Obs 13`):**
1. Single complex `10_H` (`4` inputs): `params = 4`, `predictions = 9`, `volume = 0`;
2. Real / CP-conserving `10_H + 126̄_H` (`11` inputs): `params ≤ 11`, `predictions ≥ 2`, `volume = 0`;
3. Spontaneous-CP `10_H + 126̄_H` (`12` inputs): `params ≤ 12`, `predictions ≥ 1`, `volume = 0`;
4. General complex `10_H + 126̄_H` (`18` inputs): **`params = 13`, `predictions = 0`** (from
   `so10Complex10And126Obs13_params_eq_13`). -/
theorem so10_obs13_yukawa_params_hierarchy :
    (params so10Single10Obs13 = 4 ∧ predictions so10Single10Obs13 = 9 ∧
      volume (range so10Single10Obs13) = 0) ∧
    (params so10Real10And126Obs13 ≤ 11 ∧ 2 ≤ predictions so10Real10And126Obs13 ∧
      volume (range so10Real10And126Obs13) = 0) ∧
    (params so10SpontCP10And126Obs13 ≤ 12 ∧ 1 ≤ predictions so10SpontCP10And126Obs13 ∧
      volume (range so10SpontCP10And126Obs13) = 0) ∧
    (params so10Complex10And126Obs13 = 13 ∧ predictions so10Complex10And126Obs13 = 0) := by
  have hDiff10 : Differentiable ℝ so10Single10Obs13 :=
    diff_so10Complex10And126Obs13.comp (differentiable_pi.mpr fun i => by
      fin_cases i <;> simp [differentiable_apply, differentiable_const])
  have hUp10 : params so10Single10Obs13 ≤ 4 := params_le_input_dim _ hDiff10
  let π4 : Obs 13 → Obs 4 := fun y => ![y 3, y 4, y 5, y 0]
  have hπ4 : Differentiable ℝ π4 := differentiable_pi.mpr fun i => by fin_cases i <;> exact differentiable_apply _
  let g4 : (Fin 4 → ℝ) → Obs 4 := fun θ =>
    ![θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2, θ 0 ^ 4 + θ 1 ^ 4 + θ 2 ^ 4,
      θ 0 ^ 6 + θ 1 ^ 6 + θ 2 ^ 6, θ 3 ^ 2 * (θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2)]
  have hg4Eq : π4 ∘ so10Single10Obs13 = g4 := by
    funext θ i; fin_cases i <;>
      simp [π4, g4, so10Single10Obs13, so10Complex10And126Obs13, weakBasisObs13OfMatrices,
        Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three] <;> ring
  have hLow10 : 4 ≤ params so10Single10Obs13 := by
    let θ₀ : Fin 4 → ℝ := ![1, 2, 3, 1]
    let J4 : Matrix (Fin 4) (Fin 4) ℝ := single10Jac4Q.map (Rat.cast : ℚ → ℝ)
    have hD4 : HasStrictFDerivAt g4 (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)) θ₀ := by
      have hpPow : ∀ (k : Fin 4) (m : ℕ), HasStrictFDerivAt (fun x : Fin 4 → ℝ => x k ^ m)
          (((m : ℝ) * θ₀ k ^ (m - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) θ₀ :=
        fun k m => (hasStrictDerivAt_pow m (θ₀ k)).comp_hasStrictFDerivAt θ₀
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasStrictFDerivAt
      let rowL : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4))
      have hPi4 : HasStrictFDerivAt g4 (ContinuousLinearMap.pi rowL) θ₀ := by
        refine hasStrictFDerivAt_pi.mpr fun i => ?_
        have hEval : ∀ (f : (Fin 4 → ℝ) → ℝ) (L : (Fin 4 → ℝ) →L[ℝ] ℝ),
            HasStrictFDerivAt f L θ₀ → (∀ v, L v = (J4 *ᵥ v) i) → HasStrictFDerivAt f (rowL i) θ₀ := by
          intro f L hf hEq
          have hLE : L = rowL i := ContinuousLinearMap.ext fun v => hEq v
          rwa [← hLE]
        fin_cases i
        · exact hEval _ _ (((hpPow 0 2).add (hpPow 1 2)).add (hpPow 2 2)) fun v => by
            simp [J4, single10Jac4Q, θ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
        · exact hEval _ _ (((hpPow 0 4).add (hpPow 1 4)).add (hpPow 2 4)) fun v => by
            simp [J4, single10Jac4Q, θ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
        · exact hEval _ _ (((hpPow 0 6).add (hpPow 1 6)).add (hpPow 2 6)) fun v => by
            simp [J4, single10Jac4Q, θ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
        · exact hEval _ _ ((hpPow 3 2).mul (((hpPow 0 2).add (hpPow 1 2)).add (hpPow 2 2))) fun v => by
            simp [J4, single10Jac4Q, θ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have hEqL : ContinuousLinearMap.pi rowL = LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4) :=
        ContinuousLinearMap.ext fun v => funext fun i => rfl
      rwa [hEqL] at hPi4
    have hRk4 : 4 ≤ Matrix.rank J4 :=
      rank_ge_of_right_inv_rat single10Jac4Q (gaussInvQ 4 single10Jac4Q) single10Jac4Q_mul_inv
    have hPar4 : 4 ≤ params g4 := by
      have hS := matrix_rank_le_paramsOn hD4 (Filter.univ_mem : (univ : Set (Fin 4 → ℝ)) ∈ nhds θ₀)
      simpa [paramsOn, params] using le_trans hRk4 hS
    calc 4 ≤ paramDim (range (π4 ∘ so10Single10Obs13)) := by rwa [hg4Eq]
      _ = paramDim (π4 '' range so10Single10Obs13) := by rw [Set.range_comp]
      _ ≤ paramDim (range so10Single10Obs13) := paramDim_image_le _ hπ4
  have hPar10 : params so10Single10Obs13 = 4 := le_antisymm hUp10 hLow10
  have hUp11 : params so10Real10And126Obs13 ≤ 11 :=
    params_le_input_dim _ (diff_so10Complex10And126Obs13.comp (differentiable_pi.mpr fun i => by
      fin_cases i <;> simp [differentiable_apply, differentiable_const]))
  have hUp12 : params so10SpontCP10And126Obs13 ≤ 12 :=
    params_le_input_dim _ (diff_so10Complex10And126Obs13.comp (differentiable_pi.mpr fun i => by
      fin_cases i <;> simp [differentiable_apply, differentiable_const]))
  have hPred10 : predictions so10Single10Obs13 = 9 := by unfold predictions; rw [hPar10]
  have hPred11 : 2 ≤ predictions so10Real10And126Obs13 := by
    unfold predictions; exact Nat.sub_le_sub_left hUp11 13
  have hPred12 : 1 ≤ predictions so10SpontCP10And126Obs13 := by
    unfold predictions; exact Nat.sub_le_sub_left hUp12 13
  exact ⟨⟨hPar10, hPred10, volume_range_eq_zero_of_predictions_pos (hPred10 ▸ Nat.zero_lt_succ 8)⟩,
    ⟨hUp11, hPred11, volume_range_eq_zero_of_predictions_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hPred11)⟩,
    ⟨hUp12, hPred12, volume_range_eq_zero_of_predictions_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hPred12)⟩,
    so10Complex10And126Obs13_params_eq_13⟩

end EverythingIsALie.Occam.FlavorGUTAndLEPOccam
