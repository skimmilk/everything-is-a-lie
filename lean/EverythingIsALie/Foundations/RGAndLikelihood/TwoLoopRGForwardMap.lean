/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Translators.TwoLoopBetaCompiler

/-!
# Smooth 2-Loop Machacek–Vaughn RG Forward Map & Floating-Threshold Scale-Window Predictor

1. **Smooth Two-Segment 2-Loop Forward Map (`gutTwoLoopFloatingMap`) & Exact Parameter Counts:**
   Maps `![aG, tG, tS] ↦ (α₁⁻¹(M_Z), α₂⁻¹(M_Z), α₃⁻¹(M_Z), t_G, t_S) ∈ Obs (3 + 2)` over
   `FloatingTwoLoopDomain` with one-sided LHC direct-search gluino lower floor
   `lhc2TeVFloor = 49/100` (`M_BSM ≥ 2 TeV`, `(2π)⁻¹ ln(2000 / 91.188) ≈ 0.4915`; PDG 2024 /
   ATLAS & CMS). *Physics scope:* `twoLoopShift` includes the full 2-loop pure-gauge
   Machacek–Vaughn matrix `B_{ab}` (and exact gaugino Yukawas in `DR̄` for `compileSusyBeta2`);
   2-loop matter Yukawas (dominated by `y_t`) and 1-loop mass-splitting threshold corrections are
   omitted from the analytic map and tracked explicitly in `sigmaResidualTh`. Proves smoothness
   (`gutTwoLoopFloatingMap_differentiableOn`), upper bounds (`gutTwoLoopFloating_paramsOn_le`),
   and exact Jacobian-rank counts (`gutTwoLoopFloating_exact_counts_of_jacobian`:
   `testedParamsOn = 3`, `testedPredictionsOn = 0`, `paramsOn = 3`, `futurePredictionsOn = 2`,
   `volume = 0` on `Obs 5`), unconditionally instantiated on 2-loop MSSM and Minimal Split-SUSY.
2. **Certified PDG 2024 2-Loop Shift Enclosures & Falsifiable Future Scale Windows:**
   Certifies tight rational enclosures of the analytic `twoLoopShift` for MSSM and Minimal
   Split-SUSY and extracts falsifiable future windows `[tS_lo, tS_hi]` and `[tG_lo, tG_hi]`
   above `lhc2TeVFloor = 49/100` and dim-6 proton-decay floor `tP = 5`.
3. **Labeled Fixed-2 TeV Illustration (`gutTwoLoopFixed2TeV_illustration`):**
   Explicitly labeled as an *illustration only* (fixing `t_S = 49/100` as an unmotivated point
   choice rather than floating over `[tFloor, tG]`), proving `paramsOn = 2`,
   `testedPredictionsOn = 1`, `futurePredictionsOn = 1`, and measure-zero tested and full images.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Data

namespace EverythingIsALie.Foundations.AutomatedTheorySearch
open EverythingIsALie.Foundations.Parameters

/-! ### 1. Unified Strict Fréchet Derivative of `segLogTerm` -/

/-- Unified strict Fréchet derivative of `y ↦ segLogTerm (aHi y) bVal (dt y)` (identical
algebraic formula whether `bVal = 0` or `bVal ≠ 0`). -/
theorem segLogTerm_hasStrictFDerivAt {p : ℕ} {aHi dt : (Fin p → ℝ) → ℝ}
    {daHi ddt : (Fin p → ℝ) →L[ℝ] ℝ} {x : Fin p → ℝ} (bVal : ℝ)
    (ha : HasStrictFDerivAt aHi daHi x) (hd : HasStrictFDerivAt dt ddt x)
    (haPos : 0 < aHi x) (hloPos : 0 < aHi x + bVal * dt x) :
    HasStrictFDerivAt (fun y => segLogTerm (aHi y) bVal (dt y))
      ((-dt x / (aHi x * (aHi x + bVal * dt x))) • daHi +
        (1 / (aHi x + bVal * dt x)) • ddt) x := by
  have haInv : HasStrictFDerivAt (fun y => (aHi y)⁻¹) ((-(aHi x ^ 2)⁻¹) • daHi) x :=
    (hasStrictDerivAt_inv haPos.ne').comp_hasStrictFDerivAt x ha
  by_cases hb : bVal = 0
  · subst hb
    have hfun : (fun y => segLogTerm (aHi y) 0 (dt y)) = fun y => dt y * (aHi y)⁻¹ := by
      funext y; simp [segLogTerm, div_eq_mul_inv]
    rw [hfun]
    have hEq : dt x • (-(aHi x ^ 2)⁻¹ • daHi) + (aHi x)⁻¹ • ddt =
        (-dt x / (aHi x * (aHi x + 0 * dt x))) • daHi + (1 / (aHi x + 0 * dt x)) • ddt := by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [haPos.ne']; ring
    exact hEq ▸ hd.mul haInv
  · have hfun : (fun y => segLogTerm (aHi y) bVal (dt y)) =
        fun y => bVal⁻¹ * Real.log ((aHi y + bVal * dt y) * (aHi y)⁻¹) := by
      funext y; simp [segLogTerm, hb, div_eq_mul_inv, mul_comm]
    rw [hfun]
    have hq := (ha.add (hd.const_mul bVal)).mul haInv
    have hfinal := (hq.log (mul_pos hloPos (inv_pos.mpr haPos)).ne').const_mul bVal⁻¹
    have hEq :
        bVal⁻¹ • (((aHi x + bVal * dt x) * (aHi x)⁻¹)⁻¹ •
            ((aHi x + bVal * dt x) • (-(aHi x ^ 2)⁻¹ • daHi) + (aHi x)⁻¹ • (daHi + bVal • ddt))) =
        (-dt x / (aHi x * (aHi x + bVal * dt x))) • daHi + (1 / (aHi x + bVal * dt x)) • ddt := by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]
      field_simp [hb, haPos.ne', hloPos.ne']; ring
    exact hEq ▸ hfinal

/-! ### 2. Floating-Threshold 2-Loop Forward Map, Physical Domain & Exact Parameter Counts -/

/-- One-sided LHC direct-search gluino lower floor `M_BSM ≥ 2 TeV` (`(2π)⁻¹ ln(2000 / 91.188) ≈
0.4915`; PDG 2024 / ATLAS & CMS), treated as a lower bound rather than a fixed point. -/
def lhc2TeVFloor : ℚ := 49 / 100

/-- Tested 3-observable two-segment 2-loop gauge-coupling forward map
`![aG, tG, tS] ↦ (α₁⁻¹(M_Z), α₂⁻¹(M_Z), α₃⁻¹(M_Z))`. -/
noncomputable def gutTwoLoopTested (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Obs 3 :=
  fun a =>
    x 0 + bUV a * (x 1 - x 2) + bSM a * x 2 +
      twoLoopShift bUV BUV (fun _ => x 0) (x 1 - x 2) a +
      twoLoopShift bSM BSM (fun j => x 0 + bUV j * (x 1 - x 2)) (x 2) a

/-- Full `3 + 2` floating-threshold 2-loop forward observable map
`![aG, tG, tS] ↦ (α₁⁻¹(M_Z), α₂⁻¹(M_Z), α₃⁻¹(M_Z), t_G, t_S)`. -/
noncomputable def gutTwoLoopFloatingMap (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Obs (3 + 2) :=
  ![gutTwoLoopTested bSM bUV BSM BUV x 0,
    gutTwoLoopTested bSM bUV BSM BUV x 1,
    gutTwoLoopTested bSM bUV BSM BUV x 2, x 1, x 2]

theorem gutTwoLoopFloatingMap_testedProj (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ) :
    testedProj 3 2 ∘ gutTwoLoopFloatingMap bSM bUV BSM BUV = gutTwoLoopTested bSM bUV BSM BUV := by
  funext x i; fin_cases i <;> rfl

/-- Physical parameter domain requiring positive couplings across both segments, perturbative
floor `aGMin ≤ aG`, one-sided direct-search floor `tFloor ≤ tS`, `tS ≤ tG`, and dim-6
proton-decay floor `tP ≤ tG`. -/
def FloatingTwoLoopDomain (bSM bUV : Fin 3 → ℝ) (tFloor tP aGMin : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ aGMin ≤ x 0 ∧ tFloor ≤ x 2 ∧ x 2 ≤ x 1 ∧ tP ≤ x 1 ∧
       (∀ j : Fin 3, 0 < x 0 + bUV j * (x 1 - x 2)) ∧
       (∀ j : Fin 3, 0 < x 0 + bUV j * (x 1 - x 2) + bSM j * x 2)}

theorem floatingTwoLoopDomain_mem_nhds {bSM bUV : Fin 3 → ℝ} {tFloor tP aGMin : ℝ}
    {x₀ : Fin 3 → ℝ} (h0 : 0 < x₀ 0) (haG : aGMin < x₀ 0) (htF : tFloor < x₀ 2)
    (htSG : x₀ 2 < x₀ 1) (htP : tP < x₀ 1)
    (haS : ∀ j : Fin 3, 0 < x₀ 0 + bUV j * (x₀ 1 - x₀ 2))
    (haMZ : ∀ j : Fin 3, 0 < x₀ 0 + bUV j * (x₀ 1 - x₀ 2) + bSM j * x₀ 2) :
    FloatingTwoLoopDomain bSM bUV tFloor tP aGMin ∈ 𝓝 x₀ := by
  let U : Set (Fin 3 → ℝ) :=
    {x | 0 < x 0} ∩ {x | aGMin < x 0} ∩ {x | tFloor < x 2} ∩ {x | x 2 < x 1} ∩
    {x | tP < x 1} ∩ (⋂ j : Fin 3, {x | 0 < x 0 + bUV j * (x 1 - x 2)}) ∩
    (⋂ j : Fin 3, {x | 0 < x 0 + bUV j * (x 1 - x 2) + bSM j * x 2})
  have hU_open : IsOpen U := by
    refine ((((((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 0))).inter
      (isOpen_lt continuous_const (continuous_apply 2))).inter
      (isOpen_lt (continuous_apply 2) (continuous_apply 1))).inter
      (isOpen_lt continuous_const (continuous_apply 1))).inter ?_).inter ?_
    · exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
        ((continuous_apply 0).add (continuous_const.mul ((continuous_apply 1).sub (continuous_apply 2))))
    · exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
        (((continuous_apply 0).add (continuous_const.mul ((continuous_apply 1).sub (continuous_apply 2)))).add
          (continuous_const.mul (continuous_apply 2)))
  refine Filter.mem_of_superset
    (hU_open.mem_nhds ⟨⟨⟨⟨⟨⟨h0, haG⟩, htF⟩, htSG⟩, htP⟩, mem_iInter.mpr haS⟩, mem_iInter.mpr haMZ⟩)
    fun x ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ =>
      ⟨h1, le_of_lt h2, le_of_lt h3, le_of_lt h4, le_of_lt h5, mem_iInter.mp h6, mem_iInter.mp h7⟩

/-- Exact analytic `3 × 3` tested Jacobian matrix `∂(α_a⁻¹(M_Z)) / ∂(aG, tG, tS)`. -/
noncomputable def gutTwoLoopTestedJacobian (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let aS : Fin 3 → ℝ := fun j => x 0 + bUV j * (x 1 - x 2)
  let aMZ : Fin 3 → ℝ := fun j => aS j + bSM j * x 2
  Matrix.of fun a k => match k with
    | ⟨0, _⟩ => 1 + ∑ j : Fin 3, ((BUV a j / (4 * Real.pi)) * (-(x 1 - x 2) / (x 0 * aS j)) +
         (BSM a j / (4 * Real.pi)) * (-(x 2) / (aS j * aMZ j)))
    | ⟨1, _⟩ => bUV a + ∑ j : Fin 3, ((BUV a j / (4 * Real.pi)) * (1 / aS j) +
         (BSM a j / (4 * Real.pi)) * (-(x 2) * bUV j / (aS j * aMZ j)))
    | ⟨2, _⟩ => (bSM a - bUV a) + ∑ j : Fin 3, ((BUV a j / (4 * Real.pi)) * (-(1 / aS j)) +
         (BSM a j / (4 * Real.pi)) * ((x 2 * bUV j + aS j) / (aS j * aMZ j)))

/-- Exact strict Fréchet derivative of `gutTwoLoopTested` at any positive-coupling point `x`. -/
theorem gutTwoLoopTested_hasStrictFDerivAt (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    {x : Fin 3 → ℝ} (hx0 : 0 < x 0)
    (haS : ∀ j : Fin 3, 0 < x 0 + bUV j * (x 1 - x 2))
    (haMZ : ∀ j : Fin 3, 0 < x 0 + bUV j * (x 1 - x 2) + bSM j * x 2) :
    HasStrictFDerivAt (gutTwoLoopTested bSM bUV BSM BUV)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (gutTwoLoopTestedJacobian bSM bUV BSM BUV x))) x := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have dp0 : HasStrictFDerivAt (fun y : Fin 3 → ℝ => y 0) p0 x := p0.hasStrictFDerivAt
  have dp2 : HasStrictFDerivAt (fun y : Fin 3 → ℝ => y 2) p2 x := p2.hasStrictFDerivAt
  have ddtUV : HasStrictFDerivAt (fun y : Fin 3 → ℝ => y 1 - y 2) (p1 - p2) x :=
    p1.hasStrictFDerivAt.sub dp2
  let aS : Fin 3 → ℝ := fun j => x 0 + bUV j * (x 1 - x 2)
  let aMZ : Fin 3 → ℝ := fun j => aS j + bSM j * x 2
  let rowCLM : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun a =>
    (p0 + bUV a • (p1 - p2) + bSM a • p2) +
    (∑ j : Fin 3, (BUV a j / (4 * Real.pi)) •
      ((-(x 1 - x 2) / (x 0 * aS j)) • p0 + (1 / aS j) • (p1 - p2))) +
    (∑ j : Fin 3, (BSM a j / (4 * Real.pi)) •
      ((-(x 2) / (aS j * aMZ j)) • (p0 + bUV j • (p1 - p2)) + (1 / aMZ j) • p2))
  have hpi : HasStrictFDerivAt (gutTwoLoopTested bSM bUV BSM BUV) (ContinuousLinearMap.pi rowCLM) x := by
    rw [hasStrictFDerivAt_pi]; intro a
    exact (((dp0.add (ddtUV.const_mul (bUV a))).add (dp2.const_mul (bSM a))).add
      (HasStrictFDerivAt.sum (u := Finset.univ) fun j _ =>
        (segLogTerm_hasStrictFDerivAt (bUV j) dp0 ddtUV hx0 (haS j)).const_mul (BUV a j / (4 * Real.pi)))).add
      (HasStrictFDerivAt.sum (u := Finset.univ) fun j _ =>
        (segLogTerm_hasStrictFDerivAt (bSM j) (dp0.add (ddtUV.const_mul (bUV j))) dp2 (haS j)
          (haMZ j)).const_mul (BSM a j / (4 * Real.pi)))
  have hCLM : ContinuousLinearMap.pi rowCLM =
      LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (gutTwoLoopTestedJacobian bSM bUV BSM BUV x)) := by
    ext v a
    have hterm : ∀ j : Fin 3,
        (BUV a j / (4 * Real.pi)) * ((-(x 1 - x 2) / (x 0 * aS j)) * v 0 + (1 / aS j) * (v 1 - v 2)) +
        (BSM a j / (4 * Real.pi)) * ((-(x 2) / (aS j * aMZ j)) * (v 0 + bUV j * (v 1 - v 2)) + (1 / aMZ j) * v 2) =
        ((BUV a j / (4 * Real.pi)) * (-(x 1 - x 2) / (x 0 * aS j)) +
         (BSM a j / (4 * Real.pi)) * (-(x 2) / (aS j * aMZ j))) * v 0 +
        ((BUV a j / (4 * Real.pi)) * (1 / aS j) +
         (BSM a j / (4 * Real.pi)) * (-(x 2) * bUV j / (aS j * aMZ j))) * v 1 +
        ((BUV a j / (4 * Real.pi)) * (-(1 / aS j)) +
         (BSM a j / (4 * Real.pi)) * ((x 2 * bUV j + aS j) / (aS j * aMZ j))) * v 2 := fun j => by
      have hsj : aS j ≠ 0 := (haS j).ne'; have hmj : aMZ j ≠ 0 := (haMZ j).ne'
      field_simp [hx0.ne', hsj, hmj]; ring
    simp only [ContinuousLinearMap.pi_apply, rowCLM, p0, p1, p2, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, gutTwoLoopTestedJacobian, Matrix.of_apply, add_apply, sub_apply,
      smul_apply, smul_eq_mul]
    have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
    dsimp only [aS, aMZ] at h0 h1 h2; linarith
  exact hCLM ▸ hpi

/-- Smoothness (`DifferentiableOn ℝ`) of `gutTwoLoopFloatingMap` on `FloatingTwoLoopDomain`. -/
theorem gutTwoLoopFloatingMap_differentiableOn (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (tFloor tP aGMin : ℝ) :
    DifferentiableOn ℝ (gutTwoLoopFloatingMap bSM bUV BSM BUV)
      (FloatingTwoLoopDomain bSM bUV tFloor tP aGMin) := fun x hx => by
  have ht := (gutTwoLoopTested_hasStrictFDerivAt bSM bUV BSM BUV hx.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2).differentiableAt
  exact (differentiableAt_pi.mpr fun i => by
    fin_cases i; exacts [(differentiableAt_pi.mp ht) 0, (differentiableAt_pi.mp ht) 1,
      (differentiableAt_pi.mp ht) 2, differentiableAt_apply 1 x, differentiableAt_apply 2 x]).differentiableWithinAt

/-- Parameter-count upper bounds for `gutTwoLoopFloatingMap` on `D ⊆ FloatingTwoLoopDomain`. -/
theorem gutTwoLoopFloating_paramsOn_le (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    {tFloor tP aGMin : ℝ} {D : Set (Fin 3 → ℝ)} (hD : D ⊆ FloatingTwoLoopDomain bSM bUV tFloor tP aGMin) :
    paramsOn (gutTwoLoopFloatingMap bSM bUV BSM BUV) D ≤ 3 ∧
      testedParamsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D ≤ 3 ∧
      (testedParamsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 3 →
        paramsOn (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 3 ∧
        testedPredictionsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 0 ∧
        futurePredictionsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 2 ∧
        volume (gutTwoLoopFloatingMap bSM bUV BSM BUV '' D) = 0) := by
  have hup : paramsOn (gutTwoLoopFloatingMap bSM bUV BSM BUV) D ≤ 3 :=
    paramsOn_le_of_factorOn _ ((gutTwoLoopFloatingMap_differentiableOn bSM bUV BSM BUV tFloor tP aGMin).mono hD) id (fun _ h => h)
  have hle := testedParamsOn_le_paramsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D
  refine ⟨hup, hle.trans hup, fun ht3 => ?_⟩
  have hp3 : paramsOn (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 3 := by omega
  obtain ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hp3 ht3
  have htot : predictionsOn (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 2 := by
    rw [predictionsOn_eq_tested_add_future 3 2 _ D, htp, hfp]
  exact ⟨hp3, htp, hfp, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-- **Exact Floating-Threshold 2-Loop Parameter & Future-Prediction Theorem:**
At any interior regular point `x₀` with nonzero `3 × 3` tested Jacobian determinant,
`testedParamsOn = 3`, **`testedPredictionsOn = 0`**, `paramsOn = 3`, **`futurePredictionsOn = 2`**
(predicting both `t_G` and `t_S`), and `volume = 0` in `Obs 5`. -/
theorem gutTwoLoopFloating_exact_counts_of_jacobian (bSM bUV : Fin 3 → ℝ)
    (BSM BUV : Fin 3 → Fin 3 → ℝ) {tFloor tP aGMin : ℝ} {D : Set (Fin 3 → ℝ)}
    (hD : D ⊆ FloatingTwoLoopDomain bSM bUV tFloor tP aGMin) {x₀ : Fin 3 → ℝ} (hx₀ : D ∈ 𝓝 x₀)
    (hdet : (gutTwoLoopTestedJacobian bSM bUV BSM BUV x₀).det ≠ 0) :
    testedParamsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 3 ∧
      testedPredictionsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 0 ∧
      paramsOn (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 3 ∧
      futurePredictionsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 2 ∧
      predictionsOn (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 2 ∧
      volume (gutTwoLoopFloatingMap bSM bUV BSM BUV '' D) = 0 := by
  have hx₀D := hD (mem_of_mem_nhds hx₀); set J := gutTwoLoopTestedJacobian bSM bUV BSM BUV x₀
  have hrank_le : Matrix.rank J ≤ testedParamsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D := by
    unfold testedParamsOn; rw [gutTwoLoopFloatingMap_testedProj]
    exact matrix_rank_le_paramsOn (gutTwoLoopTested_hasStrictFDerivAt bSM bUV BSM BUV hx₀D.1 hx₀D.2.2.2.2.2.1 hx₀D.2.2.2.2.2.2) hx₀
  have hinj : Function.Injective (Matrix.mulVecLin J) := fun u v huv => by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet)] using congrArg (J⁻¹ *ᵥ ·) huv
  have hrank3 : Matrix.rank J = 3 := by
    rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj]; simp
  have hbounds := gutTwoLoopFloating_paramsOn_le bSM bUV BSM BUV hD
  have ht3 : testedParamsOn 3 2 (gutTwoLoopFloatingMap bSM bUV BSM BUV) D = 3 := by omega
  obtain ⟨hp3, htp, hfp, hvol⟩ := hbounds.2.2 ht3
  exact ⟨ht3, htp, hp3, hfp, by rw [predictionsOn_eq_tested_add_future 3 2 _ D, htp, hfp], hvol⟩

/-! ### 3. Rational Jacobian Checker & Unconditional MSSM / Split-SUSY Parameter Counts -/

private lemma inv_four_pi_bounds : (795 / 10000 : ℝ) < 1 / (4 * Real.pi) ∧ 1 / (4 * Real.pi) < (796 / 10000 : ℝ) := by
  have hlo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hhi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith), (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩

def gutTwoLoopJacRat0 (bSM bUV : Fin 3 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun a k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => bUV a | ⟨2, _⟩ => bSM a - bUV a

def gutTwoLoopJacRat1 (bSM bUV : Fin 3 → ℚ) (BSM BUV : Matrix (Fin 3) (Fin 3) ℚ) (aG tG tS : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  let aS : Fin 3 → ℚ := fun j => aG + bUV j * (tG - tS)
  let aMZ : Fin 3 → ℚ := fun j => aS j + bSM j * tS
  Matrix.of fun a k => match k with
    | ⟨0, _⟩ => ∑ j : Fin 3, (BUV a j * (-(tG - tS) / (aG * aS j)) + BSM a j * (-tS / (aS j * aMZ j)))
    | ⟨1, _⟩ => ∑ j : Fin 3, (BUV a j * (1 / aS j) + BSM a j * (-tS * bUV j / (aS j * aMZ j)))
    | ⟨2, _⟩ => ∑ j : Fin 3, (BUV a j * (-(1 / aS j)) + BSM a j * ((tS * bUV j + aS j) / (aS j * aMZ j)))

private lemma gutTwoLoopTestedJacobian_eq_rat (bSM bUV : Fin 3 → ℚ) (BSM BUV : Matrix (Fin 3) (Fin 3) ℚ) (aG tG tS : ℚ) :
    gutTwoLoopTestedJacobian (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) (matToReal BSM) (matToReal BUV) ![(aG : ℝ), (tG : ℝ), (tS : ℝ)] =
    Matrix.of fun a k => (gutTwoLoopJacRat0 bSM bUV a k : ℝ) + (1 / (4 * Real.pi)) * (gutTwoLoopJacRat1 bSM bUV BSM BUV aG tG tS a k : ℝ) := by
  ext a k; fin_cases k <;> (simp only [gutTwoLoopTestedJacobian, gutTwoLoopJacRat0, gutTwoLoopJacRat1,
    matToReal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three]; push_cast; ring)

def detCubicCoeffs (A B : Matrix (Fin 3) (Fin 3) ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let c0 := A.det; let c3 := B.det; let d1 := (A + B).det; let dm1 := (A - B).det
  (c0, (d1 - dm1) / 2 - c3, (d1 + dm1) / 2 - c0, c3)

def cubicUpperOnEps (c : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  c.1 + (if 0 ≤ c.2.1 then c.2.1 * (796 / 10000) else c.2.1 * (795 / 10000)) +
    (if 0 ≤ c.2.2.1 then c.2.2.1 * (796 / 10000) ^ 2 else c.2.2.1 * (795 / 10000) ^ 2) +
    (if 0 ≤ c.2.2.2 then c.2.2.2 * (796 / 10000) ^ 3 else c.2.2.2 * (795 / 10000) ^ 3)

private lemma det_add_smul_eq_cubic (A B : Matrix (Fin 3) (Fin 3) ℚ) (ε : ℝ) :
    (Matrix.of fun i j => (A i j : ℝ) + ε * (B i j : ℝ)).det =
      ((detCubicCoeffs A B).1 : ℝ) + ((detCubicCoeffs A B).2.1 : ℝ) * ε +
      ((detCubicCoeffs A B).2.2.1 : ℝ) * ε ^ 2 + ((detCubicCoeffs A B).2.2.2 : ℝ) * ε ^ 3 := by
  simp only [Matrix.det_fin_three, detCubicCoeffs, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply]; push_cast; ring

theorem gutTwoLoopTestedJacobian_det_ne_zero_of_cubic (bSM bUV : Fin 3 → ℚ)
    (BSM BUV : Matrix (Fin 3) (Fin 3) ℚ) (aG tG tS : ℚ)
    (hneg : cubicUpperOnEps (detCubicCoeffs (gutTwoLoopJacRat0 bSM bUV) (gutTwoLoopJacRat1 bSM bUV BSM BUV aG tG tS)) < 0) :
    (gutTwoLoopTestedJacobian (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ))
      (matToReal BSM) (matToReal BUV) ![(aG : ℝ), (tG : ℝ), (tS : ℝ)]).det ≠ 0 := by
  rw [gutTwoLoopTestedJacobian_eq_rat, det_add_smul_eq_cubic]
  set c := detCubicCoeffs (gutTwoLoopJacRat0 bSM bUV) (gutTwoLoopJacRat1 bSM bUV BSM BUV aG tG tS)
  set ε : ℝ := 1 / (4 * Real.pi); have ⟨h1, h2⟩ := inv_four_pi_bounds
  have hb : ∀ (q lo hi : ℚ) (x : ℝ), (lo : ℝ) ≤ x → x ≤ (hi : ℝ) →
      (q : ℝ) * x ≤ ((if 0 ≤ q then q * hi else q * lo : ℚ) : ℝ) := fun q lo hi x hax hxb => by
    by_cases hq : 0 ≤ q
    · simp only [hq, ↓reduceIte, Rat.cast_mul]; exact mul_le_mul_of_nonneg_left hxb (by exact_mod_cast hq)
    · simp only [hq, ↓reduceIte, Rat.cast_mul]; exact mul_le_mul_of_nonpos_left hax (by exact_mod_cast (le_of_not_ge hq))
  have t1 := hb c.2.1 (795 / 10000) (796 / 10000) ε (by push_cast; exact h1.le) (by push_cast; exact h2.le)
  have t2 := hb c.2.2.1 ((795 / 10000) ^ 2) ((796 / 10000) ^ 2) (ε ^ 2) (by push_cast; nlinarith) (by push_cast; nlinarith)
  have t3 := hb c.2.2.2 ((795 / 10000) ^ 3) ((796 / 10000) ^ 3) (ε ^ 3) (by push_cast; nlinarith) (by push_cast; nlinarith)
  have hnegR : (cubicUpperOnEps c : ℝ) < 0 := by exact_mod_cast hneg
  unfold cubicUpperOnEps at hnegR; rw [Rat.cast_add, Rat.cast_add, Rat.cast_add] at hnegR
  exact ne_of_lt (by linarith)

private theorem twoLoop_floating_exact_counts_of_rat
    {bSM bUV : Fin 3 → ℚ} {BSM BUV : Matrix (Fin 3) (Fin 3) ℚ} {tFloor tP aGMin aG tG tS : ℚ}
    (h0 : 0 < aG) (haG : aGMin < aG) (htF : tFloor < tS) (htSG : tS < tG) (htP : tP < tG)
    (haS : ∀ j, 0 < aG + bUV j * (tG - tS)) (haMZ : ∀ j, 0 < aG + bUV j * (tG - tS) + bSM j * tS)
    (hneg : cubicUpperOnEps (detCubicCoeffs (gutTwoLoopJacRat0 bSM bUV) (gutTwoLoopJacRat1 bSM bUV BSM BUV aG tG tS)) < 0) :
    let D := FloatingTwoLoopDomain (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) (tFloor : ℝ) (tP : ℝ) (aGMin : ℝ)
    let f := gutTwoLoopFloatingMap (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) (matToReal BSM) (matToReal BUV)
    testedParamsOn 3 2 f D = 3 ∧ testedPredictionsOn 3 2 f D = 0 ∧ paramsOn f D = 3 ∧
      futurePredictionsOn 3 2 f D = 2 ∧ predictionsOn f D = 2 ∧ volume (f '' D) = 0 :=
  gutTwoLoopFloating_exact_counts_of_jacobian _ _ _ _ subset_rfl
    (floatingTwoLoopDomain_mem_nhds (x₀ := ![(aG : ℝ), (tG : ℝ), (tS : ℝ)])
      (by dsimp; exact_mod_cast h0) (by dsimp; exact_mod_cast haG)
      (by dsimp; exact_mod_cast htF) (by dsimp; exact_mod_cast htSG) (by dsimp; exact_mod_cast htP)
      (fun j => by dsimp; exact_mod_cast haS j) (fun j => by dsimp; exact_mod_cast haMZ j))
    (gutTwoLoopTestedJacobian_det_ne_zero_of_cubic bSM bUV BSM BUV aG tG tS hneg)

private lemma bVec_eq_cast (a b c : ℚ) :
    bVec (a, b, c) = fun j => ((![a, b, c] : Fin 3 → ℚ) j : ℝ) := by
  funext j; fin_cases j <;> simp [bVec]

/-- **Unconditional 2-Loop MSSM & Split-SUSY Floating-Threshold Parameter & Prediction Counts:**
On `FloatingTwoLoopDomain` with LHC gluino floor `lhc2TeVFloor = 49/100`, dim-6 proton-decay
floor `tP = 5`, and `aGMin = 1`, both models have `testedParamsOn = 3`, **`testedPredictionsOn = 0`**,
`paramsOn = 3`, **`futurePredictionsOn = 2`**, and measure zero in `Obs 5`. -/
theorem mssm_twoLoop_floating_exact_counts :
    let bSM := bVec (compileBeta1 smTheory); let bUV := bVec (compileBeta1 mssmTheory)
    let D := FloatingTwoLoopDomain bSM bUV (lhc2TeVFloor : ℝ) 5 1
    let f := gutTwoLoopFloatingMap bSM bUV (matToReal (compileBeta2 smTheory)) (matToReal mssmSusyBeta2Matrix)
    testedParamsOn 3 2 f D = 3 ∧ testedPredictionsOn 3 2 f D = 0 ∧ paramsOn f D = 3 ∧
      futurePredictionsOn 3 2 f D = 2 ∧ predictionsOn f D = 2 ∧ volume (f '' D) = 0 := by
  dsimp only
  have hbSM : compileBeta1 smTheory = (41 / 10, -(19 / 6), -7) := by decide +kernel
  have hbUV : compileBeta1 mssmTheory = (33 / 5, 1, -3) := by decide +kernel
  rw [hbSM, hbUV, compileBeta2_sm, bVec_eq_cast, bVec_eq_cast]
  simpa using twoLoop_floating_exact_counts_of_rat (bSM := ![41 / 10, -(19 / 6), -7])
    (bUV := ![33 / 5, 1, -3]) (BSM := smBeta2Matrix) (BUV := mssmSusyBeta2Matrix)
    (tFloor := lhc2TeVFloor) (tP := 5) (aGMin := 1) (aG := 26) (tG := 52 / 10) (tS := 6 / 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) (by decide +kernel)

theorem splitSusy_twoLoop_floating_exact_counts :
    let bSM := bVec (compileBeta1 smTheory); let bUV := bVec (compileBeta1 splitSusyTheory)
    let D := FloatingTwoLoopDomain bSM bUV (lhc2TeVFloor : ℝ) 5 1
    let f := gutTwoLoopFloatingMap bSM bUV (matToReal (compileBeta2 smTheory))
      (matToReal (compileBeta2 splitSusyTheory))
    testedParamsOn 3 2 f D = 3 ∧ testedPredictionsOn 3 2 f D = 0 ∧ paramsOn f D = 3 ∧
      futurePredictionsOn 3 2 f D = 2 ∧ predictionsOn f D = 2 ∧ volume (f '' D) = 0 := by
  dsimp only
  have hbSM : compileBeta1 smTheory = (41 / 10, -(19 / 6), -7) := by decide +kernel
  have hbUV : compileBeta1 splitSusyTheory = (9 / 2, -(7 / 6), -5) := by decide +kernel
  rw [hbSM, hbUV, compileBeta2_sm, compileBeta2_splitSusy, bVec_eq_cast, bVec_eq_cast]
  simpa using twoLoop_floating_exact_counts_of_rat (bSM := ![41 / 10, -(19 / 6), -7])
    (bUV := ![9 / 2, -(7 / 6), -5]) (BSM := smBeta2Matrix) (BUV := splitSusyBeta2Matrix)
    (tFloor := lhc2TeVFloor) (tP := 5) (aGMin := 1) (aG := 36) (tG := 52 / 10) (tS := 6 / 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) (by decide +kernel)

/-! ### 4. Certified PDG 2024 2-Loop Shift Enclosures & Falsifiable Future Scale Windows -/

/-- Total 2-loop pure-gauge RG shift across the UV and SM segments at `(aG, tG, tS)`. -/
noncomputable def totalTwoLoopShift (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (aG tG tS : ℝ) (a : Fin 3) : ℝ :=
  twoLoopShift bUV BUV (fun _ => aG) (tG - tS) a +
    twoLoopShift bSM BSM (fun j => aG + bUV j * (tG - tS)) tS a

private lemma totalTwoLoopShift_abs_le {bSM bUV : Fin 3 → ℚ}
    {BSM BUV : Matrix (Fin 3) (Fin 3) ℚ} {aG tG tS : ℚ}
    (haG : 0 < aG) (haS : ∀ j, 0 < aG + bUV j * (tG - tS))
    (haMZ : ∀ j, 0 < aG + bUV j * (tG - tS) + bSM j * tS)
    (hnnUV : ∀ j, 0 ≤ segLogLoRat aG (bUV j) (tG - tS))
    (hnnSM : ∀ j, 0 ≤ segLogLoRat (aG + bUV j * (tG - tS)) (bSM j) tS) (a : Fin 3) (center err : ℚ)
    (hlo : center - err ≤ twoLoopShiftLoRat bUV BUV (fun _ => aG) (tG - tS) a +
      twoLoopShiftLoRat bSM BSM (fun j => aG + bUV j * (tG - tS)) tS a)
    (hhi : twoLoopShiftHiRat bUV BUV (fun _ => aG) (tG - tS) a +
      twoLoopShiftHiRat bSM BSM (fun j => aG + bUV j * (tG - tS)) tS a ≤ center + err) :
    |totalTwoLoopShift (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ))
      (matToReal BSM) (matToReal BUV) (aG : ℝ) (tG : ℝ) (tS : ℝ) a - (center : ℝ)| ≤ (err : ℝ) := by
  have h1 := twoLoopShift_mem_ratBounds (b := bUV) (B := BUV) (aHi := fun _ => aG) (dt := tG - tS) (fun _ => haG) haS hnnUV a
  have h2 := twoLoopShift_mem_ratBounds (b := bSM) (B := BSM) (aHi := fun j => aG + bUV j * (tG - tS)) (dt := tS) haS haMZ hnnSM a
  have hloR : (center : ℝ) - (err : ℝ) ≤ (twoLoopShiftLoRat bUV BUV (fun _ => aG) (tG - tS) a : ℝ) +
      (twoLoopShiftLoRat bSM BSM (fun j => aG + bUV j * (tG - tS)) tS a : ℝ) := by exact_mod_cast hlo
  have hhiR : (twoLoopShiftHiRat bUV BUV (fun _ => aG) (tG - tS) a : ℝ) +
      (twoLoopShiftHiRat bSM BSM (fun j => aG + bUV j * (tG - tS)) tS a : ℝ) ≤ (center : ℝ) + (err : ℝ) := by exact_mod_cast hhi
  have heq : totalTwoLoopShift (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ)) (matToReal BSM) (matToReal BUV) (aG : ℝ) (tG : ℝ) (tS : ℝ) a =
      twoLoopShift (fun j => (bUV j : ℝ)) (matToReal BUV) (fun _ => (aG : ℝ)) ((tG - tS : ℚ) : ℝ) a +
      twoLoopShift (fun j => (bSM j : ℝ)) (matToReal BSM) (fun j => ((aG + bUV j * (tG - tS) : ℚ) : ℝ)) (tS : ℝ) a := by
    unfold totalTwoLoopShift; congr 1; · congr 1; push_cast; rfl
    · congr 1; funext j; push_cast; rfl
  rw [heq]; exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

private lemma floating_window_of_eq {bSM bUV : ℚ × ℚ × ℚ} (hdet : floatingThresholdDet bSM bUV ≠ 0)
    {box : GaugeObsBox} {d2 e2 s : ℚ × ℚ × ℚ} {tF tP sLo sHi gLo gHi : ℚ}
    (hw : floatingFutureWindow bSM bUV box d2 e2 s tF tP = (sLo, sHi, gLo, gHi))
    {aG tG tS : ℝ} {δ : Fin 3 → ℝ} (hf : FitsFloatingTwoLoopBox bSM bUV box d2 e2 s tF tP aG tG tS δ) :
    (sLo : ℝ) ≤ tS ∧ tS ≤ (sHi : ℝ) ∧ (gLo : ℝ) ≤ tG ∧ tG ≤ (gHi : ℝ) := by
  have hs := floating_threshold_future_window_sound hdet box d2 e2 s tF tP hf
  dsimp only at hs; rw [hw] at hs; exact hs

/-- **Certified PDG 2024 2-Loop MSSM Shift Enclosure & Falsifiable Future Scale Windows:**
1. At `(25.8, 5.16, 0.54)`, `δ_MSSM` lies within `±0.005` of `(0.550, 0.896, 0.320)`.
2. At `sigmaResidualTh = (1/10, 1/10, 1/10)`: `t_S ∈ [49/100, 2308/2375]` (`M_BSM ∈ [~2, ~41] TeV`)
   and `t_G ∈ [115703/22800, 39821/7600]` (`[5.075, 5.240]`).
3. At `sigmaResidualTh = (1/4, 1/4, 1/4)`: `t_S ∈ [49/100, 3208/2375]` and
   `t_G ∈ [114203/22800, 40321/7600]`. -/
theorem mssm_twoLoop_pdg2024_future_window :
    let δ := totalTwoLoopShift (fun j => ((![41 / 10, -(19 / 6), -7] : Fin 3 → ℚ) j : ℝ))
      (fun j => ((![33 / 5, 1, -3] : Fin 3 → ℚ) j : ℝ))
      (matToReal smBeta2Matrix) (matToReal mssmSusyBeta2Matrix)
      ((258 / 10 : ℚ) : ℝ) ((516 / 100 : ℚ) : ℝ) ((54 / 100 : ℚ) : ℝ)
    let delta2 : ℚ × ℚ × ℚ := (55 / 100, 896 / 1000, 32 / 100)
    let err2 : ℚ × ℚ × ℚ := (1 / 200, 1 / 200, 1 / 200)
    (|δ 0 - ((55 / 100 : ℚ) : ℝ)| ≤ ((1 / 200 : ℚ) : ℝ) ∧
     |δ 1 - ((896 / 1000 : ℚ) : ℝ)| ≤ ((1 / 200 : ℚ) : ℝ) ∧
     |δ 2 - ((32 / 100 : ℚ) : ℝ)| ≤ ((1 / 200 : ℚ) : ℝ)) ∧
    (∀ aG tG tS : ℝ, ∀ δ' : Fin 3 → ℝ,
      FitsFloatingTwoLoopBox (compileBeta1 smTheory) (compileBeta1 mssmTheory)
        pdg2024GaugeBox delta2 err2 (1 / 10, 1 / 10, 1 / 10) lhc2TeVFloor 5 aG tG tS δ' →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((2308 / 2375 : ℚ) : ℝ) ∧
      ((115703 / 22800 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((39821 / 7600 : ℚ) : ℝ)) ∧
    (∀ aG tG tS : ℝ, ∀ δ' : Fin 3 → ℝ,
      FitsFloatingTwoLoopBox (compileBeta1 smTheory) (compileBeta1 mssmTheory)
        pdg2024GaugeBox delta2 err2 (1 / 4, 1 / 4, 1 / 4) lhc2TeVFloor 5 aG tG tS δ' →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((3208 / 2375 : ℚ) : ℝ) ∧
      ((114203 / 22800 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((40321 / 7600 : ℚ) : ℝ)) := by
  dsimp only
  have hsh := fun a c e h1 h2 => totalTwoLoopShift_abs_le (bSM := ![41 / 10, -(19 / 6), -7])
    (bUV := ![33 / 5, 1, -3]) (BSM := smBeta2Matrix) (BUV := mssmSusyBeta2Matrix)
    (aG := 258 / 10) (tG := 516 / 100) (tS := 54 / 100) (by decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) a c e h1 h2
  exact ⟨⟨hsh 0 (55 / 100) (1 / 200) (by decide +kernel) (by decide +kernel),
    hsh 1 (896 / 1000) (1 / 200) (by decide +kernel) (by decide +kernel),
    hsh 2 (32 / 100) (1 / 200) (by decide +kernel) (by decide +kernel)⟩,
    fun _ _ _ _ hf => floating_window_of_eq (by decide +kernel) (by decide +kernel) hf,
    fun _ _ _ _ hf => floating_window_of_eq (by decide +kernel) (by decide +kernel) hf⟩

/-- **Certified PDG 2024 2-Loop Minimal Split-SUSY Shift Enclosure, Tight-Budget Falsification &
Broad-Threshold Future Scale Window:**
1. At `(35.5, 5.20, 0.49)`, `δ_Split` lies within `±0.01` of `(0.268, 0.678, 0.348)`.
2. At tight `sigmaResidualTh = (1/10, 1/10, 1/10)`, degenerate Minimal Split-SUSY is **falsified**
   above `lhc2TeVFloor = 49/100` (`tS_hi = -3/736 < 49/100`).
3. At broad `sigmaResidualTh = (1/2, 1/2, 1/2)`: `t_S ∈ [49/100, 909/736]` and
   `t_G ∈ [588/115, 6591/1150]`. -/
theorem splitSusy_twoLoop_pdg2024_future_window :
    let δ := totalTwoLoopShift (fun j => ((![41 / 10, -(19 / 6), -7] : Fin 3 → ℚ) j : ℝ))
      (fun j => ((![9 / 2, -(7 / 6), -5] : Fin 3 → ℚ) j : ℝ))
      (matToReal smBeta2Matrix) (matToReal splitSusyBeta2Matrix)
      ((355 / 10 : ℚ) : ℝ) ((52 / 10 : ℚ) : ℝ) ((49 / 100 : ℚ) : ℝ)
    let delta2 : ℚ × ℚ × ℚ := (268 / 1000, 678 / 1000, 348 / 1000)
    let err2 : ℚ × ℚ × ℚ := (1 / 100, 1 / 100, 1 / 100)
    (|δ 0 - ((268 / 1000 : ℚ) : ℝ)| ≤ ((1 / 100 : ℚ) : ℝ) ∧
     |δ 1 - ((678 / 1000 : ℚ) : ℝ)| ≤ ((1 / 100 : ℚ) : ℝ) ∧
     |δ 2 - ((348 / 1000 : ℚ) : ℝ)| ≤ ((1 / 100 : ℚ) : ℝ)) ∧
    (∀ aG tG tS : ℝ, ∀ δ' : Fin 3 → ℝ,
      ¬ FitsFloatingTwoLoopBox (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
          pdg2024GaugeBox delta2 err2 (1 / 10, 1 / 10, 1 / 10) lhc2TeVFloor 5 aG tG tS δ') ∧
    (∀ aG tG tS : ℝ, ∀ δ' : Fin 3 → ℝ,
      FitsFloatingTwoLoopBox (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
        pdg2024GaugeBox delta2 err2 (1 / 2, 1 / 2, 1 / 2) lhc2TeVFloor 5 aG tG tS δ' →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((909 / 736 : ℚ) : ℝ) ∧
      ((588 / 115 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((6591 / 1150 : ℚ) : ℝ)) := by
  dsimp only
  have hsh := fun a c e h1 h2 => totalTwoLoopShift_abs_le (bSM := ![41 / 10, -(19 / 6), -7])
    (bUV := ![9 / 2, -(7 / 6), -5]) (BSM := smBeta2Matrix) (BUV := splitSusyBeta2Matrix)
    (aG := 355 / 10) (tG := 52 / 10) (tS := 49 / 100) (by decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) a c e h1 h2
  exact ⟨⟨hsh 0 (268 / 1000) (1 / 100) (by decide +kernel) (by decide +kernel),
    hsh 1 (678 / 1000) (1 / 100) (by decide +kernel) (by decide +kernel),
    hsh 2 (348 / 1000) (1 / 100) (by decide +kernel) (by decide +kernel)⟩,
    floating_threshold_falsified_of_empty_window (by decide +kernel) _ _ _ _ _ _ (by decide +kernel),
    fun _ _ _ _ hf => floating_window_of_eq (by decide +kernel) (by decide +kernel) hf⟩

/-! ### 5. Labeled Fixed-2 TeV Illustration (Point-Choice Slice `t_S = 49/100`) -/

/-- **Illustration only** (fixing `t_S = 49/100` as an unmotivated point choice rather than
floating over `[tFloor, tG]`): 2-parameter slice `![aG, tG] ↦ (α₁⁻¹, α₂⁻¹, α₃⁻¹, t_G)`. -/
noncomputable def gutTwoLoopFixed2TeVMap (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (x : Fin 2 → ℝ) : Obs (3 + 1) :=
  let y := gutTwoLoopTested bSM bUV BSM BUV ![x 0, x 1, (lhc2TeVFloor : ℝ)]
  ![y 0, y 1, y 2, x 1]

/-- **Labeled Fixed-2 TeV Illustration Theorem (`gutTwoLoopFixed2TeV_illustration`):**
*Illustration only:* fixing `t_S = 49/100` (rather than floating over `[tFloor, tG]`) yields
`paramsOn = 2`, `testedParamsOn = 2`, `testedPredictionsOn = 1`, `futurePredictionsOn = 1`,
`predictionsOn = 2`, and measure-zero tested and full images. -/
theorem gutTwoLoopFixed2TeV_illustration (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    {tP aGMin : ℝ} {D : Set (Fin 2 → ℝ)}
    (hD : ∀ x ∈ D, (![x 0, x 1, (lhc2TeVFloor : ℝ)] : Fin 3 → ℝ) ∈
      FloatingTwoLoopDomain bSM bUV (lhc2TeVFloor : ℝ) tP aGMin)
    {x₀ : Fin 2 → ℝ} (hx₀ : D ∈ 𝓝 x₀)
    (hminor : let J := gutTwoLoopTestedJacobian bSM bUV BSM BUV ![x₀ 0, x₀ 1, (lhc2TeVFloor : ℝ)]
      J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0) :
    paramsOn (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 2 ∧
      testedParamsOn 3 1 (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 2 ∧
      testedPredictionsOn 3 1 (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 1 ∧
      futurePredictionsOn 3 1 (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 1 ∧
      predictionsOn (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 2 ∧
      volume ((testedProj 3 1 ∘ gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) '' D) = 0 ∧
      volume (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV '' D) = 0 := by
  let emb : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x => ![x 0, x 1, (lhc2TeVFloor : ℝ)]
  let embL : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i =>
    match i with | ⟨0, _⟩ => ContinuousLinearMap.proj 0 | ⟨1, _⟩ => ContinuousLinearMap.proj 1 | ⟨2, _⟩ => 0
  have hemb : ∀ x, HasStrictFDerivAt emb embL x := fun x => by
    rw [hasStrictFDerivAt_pi]; intro i; fin_cases i
    exacts [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasStrictFDerivAt,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasStrictFDerivAt,
      hasStrictFDerivAt_const (lhc2TeVFloor : ℝ) x]
  have hdiff : DifferentiableOn ℝ (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D := fun x hx => by
    have hd := hD x hx
    have hc := ((gutTwoLoopTested_hasStrictFDerivAt bSM bUV BSM BUV hd.1
      hd.2.2.2.2.2.1 hd.2.2.2.2.2.2).comp x (hemb x)).differentiableAt
    exact (differentiableAt_pi.mpr fun i => by
      fin_cases i
      exacts [(differentiableAt_pi.mp hc) 0, (differentiableAt_pi.mp hc) 1,
        (differentiableAt_pi.mp hc) 2, differentiableAt_apply 1 x]).differentiableWithinAt
  have hup : paramsOn (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D ≤ 2 :=
    paramsOn_le_of_factorOn _ hdiff id (fun _ hx => hx)
  have hdom0 := hD x₀ (mem_of_mem_nhds hx₀)
  set J := gutTwoLoopTestedJacobian bSM bUV BSM BUV (emb x₀)
  set J2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j => J i (Fin.castSucc j)
  have htest_eq : testedProj 3 1 ∘ gutTwoLoopFixed2TeVMap bSM bUV BSM BUV =
      fun x => gutTwoLoopTested bSM bUV BSM BUV (emb x) := by funext x i; fin_cases i <;> rfl
  have hCLM : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)).comp embL =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin J2) := by
    ext v i; simp [J2, embL, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  have hcomp0 : HasStrictFDerivAt (fun x => gutTwoLoopTested bSM bUV BSM BUV (emb x))
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J2)) x₀ :=
    hCLM ▸ (gutTwoLoopTested_hasStrictFDerivAt bSM bUV BSM BUV hdom0.1
      hdom0.2.2.2.2.2.1 hdom0.2.2.2.2.2.2).comp x₀ (hemb x₀)
  have hinj : Function.Injective (Matrix.mulVecLin J2) := fun u v huv => by
    have e0 : J 0 0 * (u 0 - v 0) + J 0 1 * (u 1 - v 1) = 0 := by
      have := congrFun huv 0; simp [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; linarith
    have e1 : J 1 0 * (u 0 - v 0) + J 1 1 * (u 1 - v 1) = 0 := by
      have := congrFun huv 1; simp [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; linarith
    have hu0 : u 0 = v 0 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (J 0 0 * J 1 1 - J 0 1 * J 1 0) * (u 0 - v 0) = 0 by linear_combination J 1 1 * e0 - J 0 1 * e1)).resolve_left hminor)
    have hu1 : u 1 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (J 0 0 * J 1 1 - J 0 1 * J 1 0) * (u 1 - v 1) = 0 by linear_combination J 0 0 * e1 - J 1 0 * e0)).resolve_left hminor)
    funext i; fin_cases i <;> assumption
  have hlow : 2 ≤ testedParamsOn 3 1 (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D := by
    unfold testedParamsOn; rw [htest_eq]
    have hr := matrix_rank_le_paramsOn hcomp0 hx₀
    have hr2 : Matrix.rank J2 = 2 := by
      rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj]; simp
    omega
  have hle := testedParamsOn_le_paramsOn 3 1 (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D
  have hp2 : paramsOn (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 2 := by omega
  have ht2 : testedParamsOn 3 1 (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 2 := by omega
  obtain ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hp2 ht2
  have htot : predictionsOn (gutTwoLoopFixed2TeVMap bSM bUV BSM BUV) D = 2 := by
    rw [predictionsOn_eq_tested_add_future 3 1 _ D, htp, hfp]
  exact ⟨hp2, ht2, htp, hfp, htot,
    volume_tested_eq_zero_of_testedPredictionsOn_pos (by omega),
    volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

end EverythingIsALie.Foundations.AutomatedTheorySearch
