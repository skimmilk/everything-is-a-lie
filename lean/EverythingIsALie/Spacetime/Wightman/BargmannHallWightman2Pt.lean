/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.WightmanAxioms4D
import EverythingIsALie.Spacetime.Wightman.TubeHolomorphy4D
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# First-Principles 2-Point Bargmann–Hall–Wightman Theorem

1. Holomorphic spinor representations (`IsHolomorphicSpinorRep`) on `SL(2, ℂ) × SL(2, ℂ)` via
   `vecOfMat2 : Mat₂(ℂ) → ℂ⁴`, together with forward/extended-tube geometry and `-z² ∈ slitPlane`.
2. Explicit rational `SL(2, ℂ)²` chart around `(1, 1)` mapping `ℝ⁶` into `realSL2CEmbed`, uniform
   local complex covariance via real-open identity, and global diagonal stabilizer invariance on
   `pureImagTimeC w` via Bruhat generators.
3. 2-Point BHW theorem (`bargmann_hall_wightman_2pt`): any function `W` holomorphic on `ForwardTube`
   and covariant under real `SL(2, ℂ)` extends uniquely to `bhwExtend2Pt` on `ExtendedTube` with
   full complex `SL(2, ℂ) × SL(2, ℂ)` covariance.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

lemma diffOn_div_c {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    {f g : E → ℂ} (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (hg0 : ∀ x ∈ s, g x ≠ 0) :
    DifferentiableOn ℂ (fun x => f x / g x) s := fun x hx => by
  simpa [div_eq_mul_inv] using (hf x hx).fun_mul ((differentiableAt_inv (hg0 x hx)).comp_differentiableWithinAt x (hg x hx))

lemma diffOn_unhermC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    {M : E → Matrix (Fin 2) (Fin 2) ℂ} (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => unhermC (M x)) s :=
  differentiableOn_pi.mpr fun μ => by
    fin_cases μ
    · simpa [unhermC] using diffOn_div_c ((hM 0 0).add (hM 1 1)) (differentiableOn_const 2) (fun _ _ => two_ne_zero)
    · simpa [unhermC] using diffOn_div_c ((hM 0 1).add (hM 1 0)) (differentiableOn_const 2) (fun _ _ => two_ne_zero)
    · simpa [unhermC] using diffOn_div_c (((hM 0 1).sub (hM 1 0)).const_mul I) (differentiableOn_const 2) (fun _ _ => two_ne_zero)
    · simpa [unhermC] using diffOn_div_c ((hM 0 0).sub (hM 1 1)) (differentiableOn_const 2) (fun _ _ => two_ne_zero)

/-! ### Section 1: Holomorphic Spinor Representations and Tube Geometry -/

/-- Flattening `Mat₂(ℂ) ↔ ℂ⁴` and the `2 × 2` adjugate on `ℂ⁴` (agreeing with `A⁻¹` on `SL(2, ℂ)`). -/
def vecOfMat2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ := ![M 0 0, M 0 1, M 1 0, M 1 1]
def mat2OfVec (v : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, v 1; v 2, v 3]
def vecAdjugate (v : Fin 4 → ℂ) : Fin 4 → ℂ := ![v 3, -v 1, -v 2, v 0]

lemma mat2OfVec_vecOfMat2 (M : Matrix (Fin 2) (Fin 2) ℂ) : mat2OfVec (vecOfMat2 M) = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma vecAdjugate_eq_inv (A : SL2C) : vecAdjugate (vecOfMat2 A.1) = vecOfMat2 (A⁻¹).1 := by
  have hmul : A.1 * mat2OfVec (vecAdjugate (vecOfMat2 A.1)) = 1 := by
    have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have := A.2; rwa [Matrix.det_fin_two] at this
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat2OfVec, vecAdjugate, vecOfMat2, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hd | ring
  have h := congr_arg ((A⁻¹).1 * ·) hmul
  rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one] at h
  ext k; fin_cases k
  exacts [congr_fun (congr_fun h 0) 0, congr_fun (congr_fun h 0) 1,
    congr_fun (congr_fun h 1) 0, congr_fun (congr_fun h 1) 1]

lemma differentiable_vecAdjugate : Differentiable ℂ vecAdjugate :=
  differentiable_pi.mpr fun k => by fin_cases k <;> first | exact differentiable_apply _ | exact (differentiable_apply _).neg

/-- A spinor representation is holomorphic if `ρ.holoRep` extends to an entire map on `ℂ⁴ × ℂ⁴`. -/
def IsHolomorphicSpinorRep {d : ℕ} (ρ : SpinorRep d) : Prop :=
  ∃ F : (Fin 4 → ℂ) → (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ,
    (∀ i j, Differentiable ℂ (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => F p.1 p.2 i j)) ∧
    (∀ A B : SL2C, ρ.holoRep (A, B) = F (vecOfMat2 A.1) (vecOfMat2 B.1))

lemma isOpen_forwardTube_w4d : IsOpen ForwardTube := by
  rw [show ForwardTube = (fun z : Fin 4 → ℂ => fun μ : Fin 4 => -(z μ).im) ⁻¹' Spacetime.WightmanTube.ForwardCone by
    ext z; simp [ForwardTube, openForwardCone_eq]]
  exact isOpen_forwardCone.preimage (continuous_pi fun μ => (Complex.continuous_im.comp (continuous_apply μ)).neg)

lemma convex_forwardTube_w4d : Convex ℝ ForwardTube := by
  intro z hz w hw a b ha hb hab
  change (fun μ => -(z μ).im) ∈ OpenForwardCone at hz; change (fun μ => -(w μ).im) ∈ OpenForwardCone at hw
  change (fun μ => -((a • z + b • w) μ).im) ∈ OpenForwardCone; rw [openForwardCone_eq] at hz hw ⊢
  rw [show (fun μ => -((a • z + b • w) μ).im) = a • (fun μ => -(z μ).im) + b • (fun μ => -(w μ).im) by ext μ; simp; ring]
  exact convex_forwardCone hz hw ha hb hab

lemma continuous_complexLorentzAct (A B : SL2C) : Continuous (complexLorentzAct A B) := by
  rw [show complexLorentzAct A B = fun z => complexLorentzMat A B *ᵥ z from funext fun z => (complexLorentzMat_mulVec A B z).symm]
  exact continuous_pi fun μ => by simp only [Matrix.mulVec, dotProduct]; exact continuous_finsetSum _ fun ν _ => continuous_const.mul (continuous_apply ν)

lemma isOpen_extendedTube_w4d : IsOpen ExtendedTube := by
  rw [show ExtendedTube = ⋃ p : SL2C × SL2C, (complexLorentzAct p.1⁻¹ p.2⁻¹) ⁻¹' ForwardTube by
    ext w; simp only [ExtendedTube, Set.mem_iUnion, Set.mem_preimage, Prod.exists]
    exact ⟨fun ⟨A, B, z, hz, h⟩ => ⟨A, B, by rw [h, ← complexLorentzAct_mul, inv_mul_cancel, inv_mul_cancel, complexLorentzAct_one]; exact hz⟩,
      fun ⟨A, B, hw⟩ => ⟨A, B, complexLorentzAct A⁻¹ B⁻¹ w, hw, by rw [← complexLorentzAct_mul, mul_inv_cancel, mul_inv_cancel, complexLorentzAct_one]⟩⟩]
  exact isOpen_iUnion fun p => isOpen_forwardTube_w4d.preimage (continuous_complexLorentzAct p.1⁻¹ p.2⁻¹)

lemma complexLorentzAct_real_parts (A : SL2C) (z : Fin 4 → ℂ) :
    (fun μ => (complexLorentzAct A (sl2cAdjInv A) z μ).re) = sl2Act A (fun μ => (z μ).re) ∧
    (fun μ => -(complexLorentzAct A (sl2cAdjInv A) z μ).im) = sl2Act A (fun μ => -(z μ).im) := by
  rw [← complexLorentzMat_mulVec, complexLorentzMat_real]
  constructor <;> (rw [← lorentzMat_mulVec_eq_sl2Act]; ext μ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four])

lemma forwardTube_real_sl2c_invariant (A : SL2C) {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    complexLorentzAct A (sl2cAdjInv A) z ∈ ForwardTube := by
  change (fun μ => -(complexLorentzAct A (sl2cAdjInv A) z μ).im) ∈ OpenForwardCone
  rw [(complexLorentzAct_real_parts A z).2, openForwardCone_eq]
  exact forwardCone_sl2Act_invariant A (by rwa [← openForwardCone_eq])

/-- On `ForwardTube`, `-z²` lies in the complex slit plane `ℂ \ (-∞, 0]`. -/
theorem neg_minkQuadC_mem_slitPlane_of_forwardTube {z : Fin 4 → ℂ} (hz : z ∈ ForwardTube) :
    -minkQuadC z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (-minkQuadC z).im = 0
  · left; set x : Momentum := fun μ => (z μ).re; set y : Momentum := fun μ => -(z μ).im
    have hz_eq (μ : Fin 4) : z μ = (x μ : ℂ) - I * (y μ : ℂ) := by apply Complex.ext <;> simp [x, y]
    have hre : (-minkQuadC z).re = minkNormSq y - minkNormSq x := by
      simp only [Complex.neg_re, minkQuadC, hz_eq, minkNormSq_eq, sq]; simp [Complex.mul_re, Complex.mul_im]; ring
    have horth : x 0 * y 0 = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
      simp only [Complex.neg_im, neg_eq_zero, minkQuadC, hz_eq, sq] at him; simp [Complex.mul_re, Complex.mul_im] at him; linarith
    have hx_le : minkNormSq x ≤ 0 := by
      have hcs : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
        nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
      have hy2 := hz.2; rw [minkNormSq_eq] at hy2 ⊢
      have h1 : (x 0 * y 0) ^ 2 ≤ (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * y 0 ^ 2 := by
        rw [horth]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      nlinarith [sq_pos_of_pos hz.1]
    rw [hre]; linarith [hz.2]
  · exact Or.inr him

/-- On `ExtendedTube`, `-z²` lies in the complex slit plane `ℂ \ (-∞, 0]`. -/
theorem neg_minkQuadC_mem_slitPlane_of_extendedTube {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) :
    -minkQuadC z ∈ Complex.slitPlane := by
  rcases hz with ⟨A, B, w, hw, rfl⟩
  rw [complexLorentzAct_preserves_minkQuadC]; exact neg_minkQuadC_mem_slitPlane_of_forwardTube hw

/-! ### Section 2: Rational `SL(2, ℂ)²` Chart, Local Complex Covariance, and Stabilizer Invariance -/

/-- Complexified imaginary-time vector `(-i w, 0, 0, 0) ∈ ℂ⁴`, lying in `ForwardTube` for `Re w > 0`. -/
def pureImagTimeC (w : ℂ) : Fin 4 → ℂ := fun μ => if μ = 0 then -I * w else 0
lemma pureImagTimeC_mem_forwardTube {w : ℂ} (hw : 0 < w.re) : pureImagTimeC w ∈ ForwardTube :=
  ⟨by simp [pureImagTimeC, hw], by simp [minkNormSq_eq, pureImagTimeC]; positivity⟩
lemma hermMatC_pureImagTimeC (w : ℂ) : hermMatC (pureImagTimeC w) = (-I * w) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hermMatC, pureImagTimeC]
lemma complexLorentzAct_diag_pureImagTimeC (C : SL2C) (w : ℂ) :
    complexLorentzAct C C (pureImagTimeC w) = pureImagTimeC w := by
  have h : hermMatC (complexLorentzAct C C (pureImagTimeC w)) = hermMatC (pureImagTimeC w) := by
    rw [hermMatC_complexLorentzAct, hermMatC_pureImagTimeC, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  simpa [unhermC_hermMatC] using congr_arg unhermC h

private def chartAVec (v : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![1 + (v 0 + I * v 3), v 1 + I * v 4, v 2 + I * v 5, (1 + (v 1 + I * v 4) * (v 2 + I * v 5)) / (1 + (v 0 + I * v 3))]
private def chartBVec (v : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![(1 + (v 1 - I * v 4) * (v 2 - I * v 5)) / (1 + (v 0 - I * v 3)), -(v 2 - I * v 5), -(v 1 - I * v 4), 1 + (v 0 - I * v 3)]

private lemma chart_denom_ne_zero {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) (s : ℂ) (hs : ‖s‖ = 1) :
    1 + (v 0 + s * v 3) ≠ 0 := by
  have h0 : ‖v 0‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm v 0) (by simpa using Metric.mem_ball.mp hv)
  have h3 : ‖v 3‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm v 3) (by simpa using Metric.mem_ball.mp hv)
  intro h; have h1 : ‖(1 : ℂ)‖ = ‖-(v 0 + s * v 3)‖ := congr_arg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_one, norm_neg] at h1
  linarith [show ‖v 0 + s * v 3‖ ≤ ‖v 0‖ + ‖v 3‖ by simpa [norm_mul, hs] using norm_add_le (v 0) (s * v 3)]
private lemma chartA_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : 1 + (v 0 + I * v 3) ≠ 0 := chart_denom_ne_zero hv I Complex.norm_I
private lemma chartB_ne0 {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : 1 + (v 0 - I * v 3) ≠ 0 := by simpa [sub_eq_add_neg, neg_mul] using chart_denom_ne_zero hv (-I) (by simp)
private def chartA {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : SL2C :=
  ⟨mat2OfVec (chartAVec v), by rw [mat2OfVec, Matrix.det_fin_two]; simp [chartAVec]; have h := chartA_ne0 hv; field_simp [h]; ring⟩
private def chartB {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : SL2C :=
  ⟨mat2OfVec (chartBVec v), by rw [mat2OfVec, Matrix.det_fin_two]; simp [chartBVec]; have h := chartB_ne0 hv; field_simp [h]; ring⟩
private lemma vec_chartA {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : vecOfMat2 (chartA hv).1 = chartAVec v := by ext k; fin_cases k <;> rfl
private lemma vec_chartB {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) : vecOfMat2 (chartB hv).1 = chartBVec v := by ext k; fin_cases k <;> rfl
private lemma chart_real_eq {r : Fin 6 → ℝ} (hv : (fun k => (r k : ℂ)) ∈ Metric.ball 0 (1 / 4 : ℝ)) :
    chartB hv = sl2cAdjInv (chartA hv) := by
  apply Subtype.ext; change mat2OfVec (chartBVec _) = ((chartA hv)⁻¹).1ᴴ
  rw [show ((chartA hv)⁻¹).1 = mat2OfVec (vecAdjugate (chartAVec (fun k => (r k : ℂ)))) by rw [← vec_chartA hv, vecAdjugate_eq_inv, mat2OfVec_vecOfMat2]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfVec, chartBVec, chartAVec, vecAdjugate, Matrix.conjTranspose_apply] <;> ring
private def chartInv (P Q : SL2C) : Fin 6 → ℂ :=
  let a := P.1 0 0 - 1; let a' := Q.1 1 1 - 1
  ![(a + a') / 2, (P.1 0 1 - Q.1 1 0) / 2, (P.1 1 0 - Q.1 0 1) / 2,
    (a - a') / (2 * I), (P.1 0 1 + Q.1 1 0) / (2 * I), (P.1 1 0 + Q.1 0 1) / (2 * I)]
private lemma chartInv_recover {P Q : SL2C} (hv : chartInv P Q ∈ Metric.ball 0 (1 / 4 : ℝ)) : chartA hv = P ∧ chartB hv = Q := by
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have ha : chartInv P Q 0 + I * chartInv P Q 3 = P.1 0 0 - 1 := by simp [chartInv]; field_simp [hI]; ring
  have ha' : chartInv P Q 0 - I * chartInv P Q 3 = Q.1 1 1 - 1 := by simp [chartInv]; field_simp [hI]; ring
  have hb : chartInv P Q 1 + I * chartInv P Q 4 = P.1 0 1 := by simp [chartInv]; field_simp [hI]; ring
  have hb' : chartInv P Q 1 - I * chartInv P Q 4 = -Q.1 1 0 := by simp [chartInv]; field_simp [hI]; ring
  have hc : chartInv P Q 2 + I * chartInv P Q 5 = P.1 1 0 := by simp [chartInv]; field_simp [hI]; ring
  have hc' : chartInv P Q 2 - I * chartInv P Q 5 = -Q.1 0 1 := by simp [chartInv]; field_simp [hI]; ring
  have hP00 : P.1 0 0 ≠ 0 := by have := chartA_ne0 hv; rw [ha] at this; simpa using this
  have hQ11 : Q.1 1 1 ≠ 0 := by have := chartB_ne0 hv; rw [ha'] at this; simpa using this
  have hdetP : P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0 = 1 := by have := P.2; rwa [Matrix.det_fin_two] at this
  have hdetQ : Q.1 0 0 * Q.1 1 1 - Q.1 0 1 * Q.1 1 0 = 1 := by have := Q.2; rwa [Matrix.det_fin_two] at this
  constructor <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chartA, chartB, mat2OfVec, chartAVec, chartBVec, ha, ha', hb, hb', hc, hc']
  · field_simp [hP00]; linear_combination -hdetP
  · field_simp [hQ11]; linear_combination -hdetQ
private lemma chartInv_norm_le (P Q : SL2C) {η : ℝ} (hη : 0 < η)
    (hP : dist (vecOfMat2 P.1) (vecOfMat2 1) < η) (hQ : dist (vecOfMat2 Q.1) (vecOfMat2 1) < η) : chartInv P Q ∈ Metric.ball 0 η := by
  have hp (k : Fin 4) : ‖vecOfMat2 P.1 k - vecOfMat2 1 k‖ < η := by simpa [dist_eq_norm] using lt_of_le_of_lt (dist_le_pi_dist (vecOfMat2 P.1) (vecOfMat2 1) k) hP
  have hq (k : Fin 4) : ‖vecOfMat2 Q.1 k - vecOfMat2 1 k‖ < η := by simpa [dist_eq_norm] using lt_of_le_of_lt (dist_le_pi_dist (vecOfMat2 Q.1) (vecOfMat2 1) k) hQ
  have h2I : ‖(2 * I : ℂ)‖ = 2 := by simp
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; intro k
  fin_cases k <;> (change ‖_ / _‖ < η; rw [norm_div]; first | rw [norm_ofNat] | rw [h2I])
  · linarith [norm_add_le (P.1 0 0 - 1) (Q.1 1 1 - 1), show ‖P.1 0 0 - 1‖ < η by simpa [vecOfMat2] using hp 0, show ‖Q.1 1 1 - 1‖ < η by simpa [vecOfMat2] using hq 3]
  · linarith [norm_sub_le (P.1 0 1) (Q.1 1 0), show ‖P.1 0 1‖ < η by simpa [vecOfMat2] using hp 1, show ‖Q.1 1 0‖ < η by simpa [vecOfMat2] using hq 2]
  · linarith [norm_sub_le (P.1 1 0) (Q.1 0 1), show ‖P.1 1 0‖ < η by simpa [vecOfMat2] using hp 2, show ‖Q.1 0 1‖ < η by simpa [vecOfMat2] using hq 1]
  · linarith [norm_sub_le (P.1 0 0 - 1) (Q.1 1 1 - 1), show ‖P.1 0 0 - 1‖ < η by simpa [vecOfMat2] using hp 0, show ‖Q.1 1 1 - 1‖ < η by simpa [vecOfMat2] using hq 3]
  · linarith [norm_add_le (P.1 0 1) (Q.1 1 0), show ‖P.1 0 1‖ < η by simpa [vecOfMat2] using hp 1, show ‖Q.1 1 0‖ < η by simpa [vecOfMat2] using hq 2]
  · linarith [norm_add_le (P.1 1 0) (Q.1 0 1), show ‖P.1 1 0‖ < η by simpa [vecOfMat2] using hp 2, show ‖Q.1 0 1‖ < η by simpa [vecOfMat2] using hq 1]
private lemma chartAVec_diff : DifferentiableOn ℂ chartAVec (Metric.ball 0 (1 / 4 : ℝ)) :=
  differentiableOn_pi.mpr fun k => by
    fin_cases k
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => 1 + (v 0 + I * v 3)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => v 1 + I * v 4) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => v 2 + I * v 5) _; fun_prop
    · exact diffOn_div_c (by fun_prop) (by fun_prop) (fun _ hv => chartA_ne0 hv)
private lemma chartBVec_diff : DifferentiableOn ℂ chartBVec (Metric.ball 0 (1 / 4 : ℝ)) :=
  differentiableOn_pi.mpr fun k => by
    fin_cases k
    · exact diffOn_div_c (by fun_prop) (by fun_prop) (fun _ hv => chartB_ne0 hv)
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => -(v 2 - I * v 5)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => -(v 1 - I * v 4)) _; fun_prop
    · change DifferentiableOn ℂ (fun v : Fin 6 → ℂ => 1 + (v 0 - I * v 3)) _; fun_prop
private def actVec (a b z : Fin 4 → ℂ) : Fin 4 → ℂ := unhermC (mat2OfVec a * hermMatC z * mat2OfVec (vecAdjugate b))
private lemma actVec_chart_eq {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ)) (w : Fin 4 → ℂ) :
    actVec (chartAVec v) (chartBVec v) w = complexLorentzAct (chartA hv) (chartB hv) w := by
  have hBinv : ((chartB hv)⁻¹).1 = mat2OfVec (vecAdjugate (chartBVec v)) := by rw [← vec_chartB hv, vecAdjugate_eq_inv, mat2OfVec_vecOfMat2]
  simp only [actVec, complexLorentzAct, hBinv]; rfl

private lemma real_open_vanishing_ball6 {η : ℝ} (hη : 0 < η) {G : (Fin 6 → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 η))
    (hreal : ∀ r : Fin 6 → ℝ, (fun k => (r k : ℂ)) ∈ Metric.ball 0 η → G (fun k => (r k : ℂ)) = 0) :
    ∀ v ∈ Metric.ball 0 η, G v = 0 := by
  let proj6 : (Fin 2 → (Fin 4 → ℂ)) → (Fin 6 → ℂ) := fun u k => u ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩
  have hproj_diff : Differentiable ℂ proj6 := differentiable_pi.mpr fun k =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) ⟨k.1 % 3, by omega⟩).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 4 → ℂ) ⟨k.1 / 3, by omega⟩)).differentiable
  have hproj_ball : ∀ u ∈ Metric.ball (0 : Fin 2 → (Fin 4 → ℂ)) η, proj6 u ∈ Metric.ball 0 η := fun u hu => by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; have hu' := Metric.mem_ball.mp hu; rw [dist_zero_right] at hu'
    exact fun k => lt_of_le_of_lt ((norm_le_pi_norm (u _) _).trans (norm_le_pi_norm u _)) hu'
  have hreal_ball {ξ : Fin 2 → (Fin 4 → ℝ)} (hξ : ξ ∈ Metric.ball 0 η) : ofRealConfig ξ ∈ Metric.ball 0 η := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; intro k; rw [pi_norm_lt_iff hη]; intro μ
    have hξ' := Metric.mem_ball.mp hξ; rw [dist_zero_right] at hξ'
    simpa [ofRealConfig, ofRealVec] using lt_of_le_of_lt ((norm_le_pi_norm (ξ k) μ).trans (norm_le_pi_norm ξ k)) hξ'
  have hzero_all := eqOn_zero_of_differentiableOn_real_open (n := 2) Metric.isOpen_ball
    (convex_ball (0 : Fin 2 → (Fin 4 → ℂ)) η).isPreconnected (hG.comp hproj_diff.differentiableOn hproj_ball)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hη⟩ (fun _ ⟨ξ, hξ, hx⟩ => hx ▸ hreal_ball hξ)
    (fun ξ hξ => hreal (fun k => ξ ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩) (hproj_ball _ (hreal_ball hξ)))
  intro v hv
  let u₀ : Fin 2 → (Fin 4 → ℂ) := fun i j => if hj : j.1 < 3 then v ⟨3 * i.1 + j.1, by omega⟩ else 0
  have hu₀ : u₀ ∈ Metric.ball (0 : Fin 2 → (Fin 4 → ℂ)) η := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hη]; intro k; rw [pi_norm_lt_iff hη]; intro μ
    have hv' := Metric.mem_ball.mp hv; rw [dist_zero_right] at hv'; dsimp only [u₀]; split_ifs
    · exact lt_of_le_of_lt (norm_le_pi_norm v _) hv'
    · simpa using hη
  have hp : proj6 u₀ = v := by
    ext k; dsimp only [proj6, u₀]; rw [dif_pos (Nat.mod_lt _ (by omega))]; congr 1; apply Fin.ext; dsimp only; omega
  simpa [hp] using hzero_all u₀ hu₀

private lemma diffOn_mat2OfVec_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    {f : E → Fin 4 → ℂ} (hf : DifferentiableOn ℂ f s) (i j : Fin 2) :
    DifferentiableOn ℂ (fun x => mat2OfVec (f x) i j) s := by
  fin_cases i <;> fin_cases j
  exacts [(differentiable_apply (0 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
    (differentiable_apply (1 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
    (differentiable_apply (2 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
    (differentiable_apply (3 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _)]

private lemma actChart_diffOn {η : ℝ} (hη4 : η ≤ 1 / 4) (z : Fin 4 → ℂ) :
    DifferentiableOn ℂ (fun v : Fin 6 → ℂ => actVec (chartAVec v) (chartBVec v) z) (Metric.ball 0 η) := by
  have hAe := diffOn_mat2OfVec_entry (chartAVec_diff.mono (Metric.ball_subset_ball hη4))
  have hBe := diffOn_mat2OfVec_entry (differentiable_vecAdjugate.differentiableOn.comp
    (chartBVec_diff.mono (Metric.ball_subset_ball hη4)) (Set.mapsTo_univ _ _))
  exact diffOn_unhermC fun i j => by
    simp only [Matrix.mul_apply]; exact DifferentiableOn.fun_sum fun k _ =>
      (DifferentiableOn.fun_sum fun l _ => (hAe i l).fun_mul (differentiableOn_const _)).fun_mul (hBe k j)

private lemma chart_open_ball_subset_forwardTube {z₀ : Fin 4 → ℂ} (hz₀ : z₀ ∈ ForwardTube) :
    ∃ (η r : ℝ), 0 < η ∧ η ≤ 1 / 4 ∧ 0 < r ∧ Metric.ball z₀ r ⊆ ForwardTube ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ v ∈ Metric.ball (0 : Fin 6 → ℂ) η, actVec (chartAVec v) (chartBVec v) z ∈ ForwardTube := by
  obtain ⟨r₀, hr₀, hball_ft⟩ := Metric.isOpen_iff.mp isOpen_forwardTube_w4d z₀ hz₀
  let r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  let ε : ℝ := r / (4 * (‖z₀‖ + r + 1)); have hε : 0 < ε := div_pos hr (by positivity)
  have hcol0 (ν : Fin 4) : actVec (chartAVec 0) (chartBVec 0) (Pi.single ν 1) = Pi.single ν 1 := by
    have hA0 : mat2OfVec (chartAVec 0) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfVec, chartAVec]
    have hB0 : mat2OfVec (vecAdjugate (chartBVec 0)) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfVec, vecAdjugate, chartBVec]
    simp [actVec, hA0, hB0, unhermC_hermMatC]
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr fun ν : Fin 4 =>
    ((actChart_diffOn le_rfl (Pi.single ν 1)).continuousOn.continuousAt (Metric.ball_mem_nhds 0 (by norm_num))).preimage_mem_nhds
      (by rw [hcol0 ν]; exact Metric.ball_mem_nhds _ hε))
  refine ⟨min η₁ (1 / 4), r, lt_min hη₁ (by norm_num), min_le_right _ _, hr,
    (Metric.ball_subset_ball (half_le_self hr₀.le)).trans hball_ft, fun z hz v hv => ?_⟩
  have hv4 : v ∈ Metric.ball 0 (1 / 4 : ℝ) := Metric.ball_subset_ball (min_le_right _ _) hv
  have hM : actVec (chartAVec v) (chartBVec v) z = (fun μ ν => actVec (chartAVec v) (chartBVec v) (Pi.single ν 1) μ) *ᵥ z := by
    rw [actVec_chart_eq hv4 z, ← complexLorentzMat_mulVec]; congr 1; ext μ ν; exact (actVec_chart_eq hv4 (Pi.single ν 1)).symm ▸ rfl
  apply hball_ft; rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₀]; intro μ
  have hz_lt : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  have hz_bd : ‖z‖ ≤ ‖z₀‖ + r := by have := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at this; linarith
  have hdiff_eq : actVec (chartAVec v) (chartBVec v) z μ - z₀ μ =
      (∑ ν : Fin 4, (actVec (chartAVec v) (chartBVec v) (Pi.single ν 1) μ - (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) μ) * z ν) + (z μ - z₀ μ) := by
    rw [hM]; simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  rw [Pi.sub_apply, hdiff_eq]
  have hterm (ν : Fin 4) : ‖(actVec (chartAVec v) (chartBVec v) (Pi.single ν 1) μ - (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) μ) * z ν‖ ≤
      ε * (‖z₀‖ + r) := by
    rw [norm_mul]
    have h1 : ‖actVec (chartAVec v) (chartBVec v) (Pi.single ν 1) μ - (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) μ‖ ≤ ε := le_of_lt
      (lt_of_le_of_lt (by simpa [dist_eq_norm] using dist_le_pi_dist (actVec (chartAVec v) (chartBVec v) (Pi.single ν 1)) (Pi.single ν (1 : ℂ)) μ)
        (Metric.mem_ball.mp (hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _)) ν)))
    exact mul_le_mul h1 ((norm_le_pi_norm z ν).trans hz_bd) (norm_nonneg _) hε.le
  have hsum : ‖∑ ν : Fin 4, (actVec (chartAVec v) (chartBVec v) (Pi.single ν 1) μ - (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) μ) * z ν‖ ≤
      4 * ε * (‖z₀‖ + r) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => hterm ν).trans_eq (by simp [mul_assoc]))
  have h4ε : 4 * ε * (‖z₀‖ + r) < r := by
    have hden : (0 : ℝ) < ‖z₀‖ + r + 1 := by positivity
    have : 4 * ε * (‖z₀‖ + r + 1) = r := by dsimp only [ε]; field_simp [hden.ne']
    nlinarith [hε]
  have hμ : ‖z μ - z₀ μ‖ < r := lt_of_le_of_lt (norm_le_pi_norm (z - z₀) μ) hz_lt
  linarith [norm_add_le (∑ ν : Fin 4, (actVec (chartAVec v) (chartBVec v) (Pi.single ν 1) μ - (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) μ) * z ν) (z μ - z₀ μ),
    show r + r = r₀ by dsimp only [r]; ring]

private lemma local_complex_covariance_uniform {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hholo : ∀ α β, DifferentiableOn ℂ (fun z => W z α β) ForwardTube)
    (hreal : ∀ (A : SL2C) {z : Fin 4 → ℂ}, z ∈ ForwardTube →
      W (complexLorentzAct A (sl2cAdjInv A) z) = ρ.toRealRep A * W z * (ρ.toRealRep A)ᴴ)
    {z₀ : Fin 4 → ℂ} (hz₀ : z₀ ∈ ForwardTube) :
    ∃ (η r : ℝ), 0 < η ∧ 0 < r ∧ Metric.ball z₀ r ⊆ ForwardTube ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ P Q : SL2C,
        dist (vecOfMat2 P.1) (vecOfMat2 1) < η → dist (vecOfMat2 Q.1) (vecOfMat2 1) < η →
        complexLorentzAct P Q z ∈ ForwardTube ∧
        W (complexLorentzAct P Q z) = ρ.holoRep (P, Q) * W z * ρ.adjHoloRep P Q := by
  obtain ⟨η, r, hη, hη4, hr, hsub, hmem⟩ := chart_open_ball_subset_forwardTube hz₀
  rcases hρ with ⟨Fρ, hFρ_diff, hFρ_eq⟩
  have hsubq : Metric.ball (0 : Fin 6 → ℂ) η ⊆ Metric.ball 0 (1 / 4 : ℝ) := Metric.ball_subset_ball hη4
  have hA_d := chartAVec_diff.mono hsubq; have hB_d := chartBVec_diff.mono hsubq
  have hAadj_d := differentiable_vecAdjugate.differentiableOn.comp hA_d (Set.mapsTo_univ _ _)
  have hBadj_d := differentiable_vecAdjugate.differentiableOn.comp hB_d (Set.mapsTo_univ _ _)
  refine ⟨η, r, hη, hr, hsub, fun z hz P Q hP hQ => ?_⟩
  have hv_mem := chartInv_norm_le P Q hη hP hQ; have hv_q := hsubq hv_mem; have hPQ := chartInv_recover hv_q
  refine ⟨by have h := actVec_chart_eq hv_q z; rw [hPQ.1, hPQ.2] at h; rw [← h]; exact hmem z hz _ hv_mem, ?_⟩
  ext α β
  let G : (Fin 6 → ℂ) → ℂ := fun v => W (actVec (chartAVec v) (chartBVec v) z) α β -
    (Fρ (chartAVec v) (chartBVec v) * W z * Fρ (vecAdjugate (chartBVec v)) (vecAdjugate (chartAVec v))) α β
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 η) :=
    ((hholo α β).comp (actChart_diffOn hη4 z) (hmem z hz)).fun_sub (by
      simp only [Matrix.mul_apply]; exact DifferentiableOn.fun_sum fun δ _ => DifferentiableOn.fun_mul
        (DifferentiableOn.fun_sum fun γ _ => DifferentiableOn.fun_mul
          ((hFρ_diff α γ).differentiableOn.comp (hA_d.prodMk hB_d) (Set.mapsTo_univ _ _)) (differentiableOn_const _))
        ((hFρ_diff δ β).differentiableOn.comp (hBadj_d.prodMk hAadj_d) (Set.mapsTo_univ _ _)))
  have h := sub_eq_zero.mp (real_open_vanishing_ball6 hη hG_diff (fun rv hrv_η => by
    have hrv := hsubq hrv_η; dsimp only [G]; set A₀ : SL2C := chartA hrv
    rw [actVec_chart_eq hrv, ← vec_chartA hrv, ← vec_chartB hrv, vecAdjugate_eq_inv, vecAdjugate_eq_inv,
      ← hFρ_eq, ← hFρ_eq, chart_real_eq hrv, show ρ.holoRep (A₀, sl2cAdjInv A₀) = ρ.toRealRep A₀ from rfl,
      show ρ.holoRep ((sl2cAdjInv A₀)⁻¹, A₀⁻¹) = (ρ.toRealRep A₀)ᴴ from (ρ.adj_compat A₀).symm,
      hreal A₀ (hsub hz), sub_self]) (chartInv P Q) hv_mem)
  rw [actVec_chart_eq hv_q, ← vec_chartA hv_q, ← vec_chartB hv_q, hPQ.1, hPQ.2,
    vecAdjugate_eq_inv, vecAdjugate_eq_inv, ← hFρ_eq, ← hFρ_eq] at h; exact h

private lemma sl2c_stabilizer_diag_invariant {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hholo : ∀ α β, DifferentiableOn ℂ (fun z => W z α β) ForwardTube)
    (hreal : ∀ (A : SL2C) {z : Fin 4 → ℂ}, z ∈ ForwardTube →
      W (complexLorentzAct A (sl2cAdjInv A) z) = ρ.toRealRep A * W z * (ρ.toRealRep A)ᴴ)
    {w : ℂ} (hw : 0 < w.re) (C : SL2C) :
    ρ.holoRep (C, C) * W (pureImagTimeC w) * ρ.adjHoloRep C C = W (pureImagTimeC w) := by
  let z₀ := pureImagTimeC w; have hz₀ : z₀ ∈ ForwardTube := pureImagTimeC_mem_forwardTube hw
  let S : Set SL2C := { X | ρ.holoRep (X, X) * W z₀ * ρ.adjHoloRep X X = W z₀ }
  have hS_mul {X Y : SL2C} (hX : X ∈ S) (hY : Y ∈ S) : X * Y ∈ S := by
    have hL : ρ.holoRep (X * Y, X * Y) = ρ.holoRep (X, X) * ρ.holoRep (Y, Y) := by rw [← map_mul]; rfl
    have hR : ρ.adjHoloRep (X * Y) (X * Y) = ρ.adjHoloRep Y Y * ρ.adjHoloRep X X := by
      simp only [SpinorRep.adjHoloRep, _root_.mul_inv_rev, ← map_mul]; rfl
    change ρ.holoRep (X * Y, X * Y) * W z₀ * ρ.adjHoloRep (X * Y) (X * Y) = W z₀
    rw [hL, hR, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (ρ.holoRep (Y, Y)),
      ← Matrix.mul_assoc (ρ.holoRep (Y, Y) * W z₀), hY, ← Matrix.mul_assoc, hX]
  obtain ⟨η, r, hη, hr, _, hloc⟩ := local_complex_covariance_uniform hρ hholo hreal hz₀
  rcases hρ with ⟨Fρ, hFρ_diff, hFρ_eq⟩
  have hS_entire {γ : ℂ → SL2C} (hγ0 : γ 0 = 1) (hγ_d : Differentiable ℂ (fun t => vecOfMat2 (γ t).1)) (c : ℂ) : γ c ∈ S := by
    have hγinv_d := differentiable_vecAdjugate.comp hγ_d
    have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), vecOfMat2 (γ t).1 ∈ Metric.ball (vecOfMat2 1) η :=
      hγ_d.continuous.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact Metric.ball_mem_nhds _ hη)
    ext α β
    have hg1 : Differentiable ℂ (fun t => (Fρ (vecOfMat2 (γ t).1) (vecOfMat2 (γ t).1) * W z₀ *
        Fρ (vecAdjugate (vecOfMat2 (γ t).1)) (vecAdjugate (vecOfMat2 (γ t).1))) α β) := by
      simp only [Matrix.mul_apply]; exact Differentiable.fun_sum fun δ _ => Differentiable.mul
        (Differentiable.fun_sum fun κ _ => Differentiable.mul ((hFρ_diff α κ).comp (hγ_d.prodMk hγ_d)) (differentiable_const _))
        ((hFρ_diff δ β).comp (hγinv_d.prodMk hγinv_d))
    have hval := sub_eq_zero.mp (((hg1.sub (differentiable_const _)).differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0)
      (hnear.mono fun t ht => by
        have h := (hloc z₀ (Metric.mem_ball_self hr) (γ t) (γ t) (Metric.mem_ball.mp ht) (Metric.mem_ball.mp ht)).2
        rw [complexLorentzAct_diag_pureImagTimeC] at h
        change (Fρ (vecOfMat2 (γ t).1) (vecOfMat2 (γ t).1) * W z₀ *
          Fρ (vecAdjugate (vecOfMat2 (γ t).1)) (vecAdjugate (vecOfMat2 (γ t).1))) α β - W z₀ α β = 0
        rw [vecAdjugate_eq_inv, ← hFρ_eq, ← hFρ_eq]
        change (ρ.holoRep (γ t, γ t) * W z₀ * ρ.adjHoloRep (γ t) (γ t)) α β - W z₀ α β = 0; rw [← h, sub_self])
      (Set.mem_univ c))
    dsimp only at hval; rw [vecAdjugate_eq_inv, ← hFρ_eq, ← hFρ_eq] at hval; exact hval
  let upper : ℂ → SL2C := fun c => ⟨!![1, c; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
  let lower : ℂ → SL2C := fun c => ⟨!![1, 0; c, 1], by rw [Matrix.det_fin_two]; simp⟩
  let rot90 : SL2C := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two]; simp⟩
  let rotM90 : SL2C := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; simp⟩
  have hUpper (c : ℂ) : upper c ∈ S := hS_entire (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [upper]))
    (differentiable_pi.mpr fun k => by fin_cases k <;> simp [vecOfMat2, upper]) c
  have hLower (c : ℂ) : lower c ∈ S := hS_entire (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [lower]))
    (differentiable_pi.mpr fun k => by fin_cases k <;> simp [vecOfMat2, lower]) c
  have hDiag (u : ℂ) : sl2cDiagExp u ∈ S := hS_entire sl2cDiagExp_zero
    (differentiable_pi.mpr fun k => by fin_cases k <;> (simp [vecOfMat2, sl2cDiagExp]; try fun_prop)) u
  have hRotM90 : rotM90 ∈ S := by
    have hadj : sl2cAdjInv rotM90 = rotM90 := by
      apply Subtype.ext; change (rotM90⁻¹).1ᴴ = rotM90.1; rw [← mat2OfVec_vecOfMat2 (rotM90⁻¹).1, ← vecAdjugate_eq_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotM90, mat2OfVec, vecAdjugate, vecOfMat2, Matrix.conjTranspose_apply]
    have h := hreal rotM90 hz₀; rw [hadj, complexLorentzAct_diag_pureImagTimeC] at h
    change ρ.holoRep (rotM90, rotM90) * W z₀ * ρ.adjHoloRep rotM90 rotM90 = W z₀
    rw [show ρ.holoRep (rotM90, rotM90) = ρ.toRealRep rotM90 by
      change ρ.holoRep (rotM90, rotM90) = ρ.holoRep (rotM90, sl2cAdjInv rotM90); rw [hadj],
      show ρ.adjHoloRep rotM90 rotM90 = (ρ.toRealRep rotM90)ᴴ by rw [← ρ.adjHoloRep_real, hadj]]; exact h.symm
  have hof_ne0 {X : SL2C} (h00 : X.1 0 0 ≠ 0) : X ∈ S := by
    let u := Complex.log (X.1 0 0); have ha : Complex.exp u = X.1 0 0 := Complex.exp_log h00
    have hfac : X = lower (X.1 1 0 / X.1 0 0) * sl2cDiagExp u * upper (X.1 0 1 / X.1 0 0) := by
      apply Subtype.ext; change X.1 = (lower _).1 * (sl2cDiagExp u).1 * (upper _).1
      have hdet : X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 := by have := X.2; rwa [Matrix.det_fin_two] at this
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lower, sl2cDiagExp, upper, ha, Complex.exp_neg, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [h00]
      · field_simp [h00]
      · field_simp [h00]; linear_combination hdet
    rw [hfac]; exact hS_mul (hS_mul (hLower _) (hDiag u)) (hUpper _)
  by_cases h00 : C.1 0 0 ≠ 0
  · exact hof_ne0 h00
  · push Not at h00
    have h10 : C.1 1 0 ≠ 0 := fun h10 => by have hd := C.2; rw [Matrix.det_fin_two, h00, h10] at hd; simp at hd
    have hR00 : (rot90 * C).1 0 0 ≠ 0 := by change (rot90.1 * C.1) 0 0 ≠ 0; simp [rot90, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
    have hinv : rotM90 * rot90 = 1 := Subtype.ext (by
      change rotM90.1 * rot90.1 = 1; ext i j; fin_cases i <;> fin_cases j <;> simp [rotM90, rot90, Matrix.mul_apply, Fin.sum_univ_two])
    rw [show C = rotM90 * (rot90 * C) by rw [← mul_assoc, hinv, one_mul]]; exact hS_mul hRotM90 (hof_ne0 hR00)

/-! ### Section 3: First-Principles 2-Point Bargmann–Hall–Wightman Theorem -/

/-- Principal square root `w(z) = exp(log(-z²) / 2)` and `SL(2, ℂ)` orbit lift `M(z) = (i / w(z)) • hermMatC z`. -/
def bhwScale (z : Fin 4 → ℂ) : ℂ := Complex.exp (Complex.log (-minkQuadC z) / 2)
def bhwMat (z : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (I / bhwScale z) • hermMatC z
lemma bhwScale_sq_of_extendedTube {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) : bhwScale z ^ 2 = -minkQuadC z := by
  rw [bhwScale, sq, ← Complex.exp_add, add_halves, Complex.exp_log (neg_ne_zero.mpr (minkQuadC_ne_zero_of_mem_extendedTube hz))]
lemma bhwScale_re_pos_of_extendedTube {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) : 0 < (bhwScale z).re := by
  have hslit := neg_minkQuadC_mem_slitPlane_of_extendedTube hz; set u := -minkQuadC z
  have hne_pi : u.arg ≠ Real.pi := fun hpi => by
    have hre : u.re = -‖u‖ := by have := Complex.norm_mul_cos_arg u; rw [hpi, Real.cos_pi] at this; linarith
    have him : u.im = 0 := by have := Complex.norm_mul_sin_arg u; rw [hpi, Real.sin_pi, mul_zero] at this; exact this.symm
    exact (Complex.mem_slitPlane_iff.mp hslit).elim (fun hpos => by linarith [norm_nonneg u]) (fun him0 => him0 him)
  have hmem := Complex.arg_mem_Ioc u
  rw [bhwScale, Complex.exp_re, show (Complex.log u / 2).im = u.arg / 2 by simp [Complex.log_im]]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hne_pi]⟩)
lemma bhwScale_pureImagTime {r : ℝ} (hr : 0 < r) : bhwScale (pureImagTime r) = (r : ℂ) := by
  rw [bhwScale, minkQuadC_pureImagTime, neg_neg, show ((r : ℂ) ^ 2) = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (sq_nonneg r), Real.log_pow]
  push_cast; rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), ← Complex.ofReal_exp, Real.exp_log hr]
lemma bhwScale_complexLorentzAct (A B : SL2C) (z : Fin 4 → ℂ) : bhwScale (complexLorentzAct A B z) = bhwScale z := by simp only [bhwScale, complexLorentzAct_preserves_minkQuadC]
lemma bhwMat_det_one_of_extendedTube {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) : (bhwMat z).det = 1 := by
  have hsq := bhwScale_sq_of_extendedTube hz; have hne : bhwScale z ≠ 0 := Complex.exp_ne_zero _
  rw [bhwMat, Matrix.det_smul, Fintype.card_fin, det_hermMatC, div_pow, Complex.I_sq, hsq]; field_simp [hne, minkQuadC_ne_zero_of_mem_extendedTube hz]
/-- Canonical `SL(2, ℂ)` element mapping `pureImagTimeC (bhwScale z)` to `z ∈ ExtendedTube`. -/
def bhwSL2C {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) : SL2C := ⟨bhwMat z, bhwMat_det_one_of_extendedTube hz⟩
lemma bhwSL2C_act_pureImagTimeC {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) :
    complexLorentzAct (bhwSL2C hz) 1 (pureImagTimeC (bhwScale z)) = z := by
  have hne : bhwScale z ≠ 0 := Complex.exp_ne_zero _
  have h : hermMatC (complexLorentzAct (bhwSL2C hz) 1 (pureImagTimeC (bhwScale z))) = hermMatC z := by
    rw [hermMatC_complexLorentzAct, hermMatC_pureImagTimeC]
    simp only [bhwSL2C, bhwMat, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    rw [show (-I * bhwScale z) * (I / bhwScale z) = 1 by field_simp [hne]; linear_combination -Complex.I_sq, one_smul]
  simpa [unhermC_hermMatC] using congr_arg unhermC h
lemma bhwSL2C_complexLorentzAct (A B : SL2C) {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) :
    bhwSL2C (extendedTube_invariant hz A B) = A * bhwSL2C hz * B⁻¹ := by
  apply Subtype.ext; change bhwMat (complexLorentzAct A B z) = A.1 * bhwMat z * (B⁻¹).1
  rw [bhwMat, bhwScale_complexLorentzAct, hermMatC_complexLorentzAct, bhwMat, Matrix.mul_smul, Matrix.smul_mul]
/-- Explicit single-valued holomorphic extension of a forward-tube kernel `W` to `ExtendedTube`. -/
def bhwExtend2Pt {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (W : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ) (z : Fin 4 → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  let Fρ := Classical.choose hρ
  Fρ (vecOfMat2 (bhwMat z)) (vecOfMat2 1) * W (pureImagTimeC (bhwScale z)) *
    Fρ (vecOfMat2 1) (vecAdjugate (vecOfMat2 (bhwMat z)))
lemma bhwExtend2Pt_eq_on_extendedTube {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (W : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ) {z : Fin 4 → ℂ} (hz : z ∈ ExtendedTube) :
    bhwExtend2Pt hρ W z = ρ.holoRep (bhwSL2C hz, 1) * W (pureImagTimeC (bhwScale z)) * ρ.adjHoloRep (bhwSL2C hz) 1 := by
  have hspec := Classical.choose_spec hρ; dsimp only [bhwExtend2Pt]
  change Classical.choose hρ (vecOfMat2 (bhwSL2C hz).1) (vecOfMat2 (1 : SL2C).1) * W (pureImagTimeC (bhwScale z)) *
    Classical.choose hρ (vecOfMat2 (1 : SL2C).1) (vecAdjugate (vecOfMat2 (bhwSL2C hz).1)) = _
  rw [vecAdjugate_eq_inv, ← hspec.2, ← hspec.2]; simp only [SpinorRep.adjHoloRep, inv_one]

/-- **First-Principles 2-Point Bargmann–Hall–Wightman Theorem:** Any `W` holomorphic on `ForwardTube`
and covariant under real `SL(2, ℂ)` extends uniquely to a single-valued holomorphic function
`bhwExtend2Pt hρ W` on all of `ExtendedTube` with full complex `SL(2, ℂ) × SL(2, ℂ)` covariance. -/
theorem bargmann_hall_wightman_2pt {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ}
    (hholo : ∀ α β, DifferentiableOn ℂ (fun z => W z α β) ForwardTube)
    (hreal : ∀ (A : SL2C) {z : Fin 4 → ℂ}, z ∈ ForwardTube →
      W (complexLorentzAct A (sl2cAdjInv A) z) = ρ.toRealRep A * W z * (ρ.toRealRep A)ᴴ) :
    (∀ α β, DifferentiableOn ℂ (fun z => bhwExtend2Pt hρ W z α β) ExtendedTube) ∧
    (∀ z ∈ ForwardTube, bhwExtend2Pt hρ W z = W z) ∧
    (∀ (A B : SL2C) {z : Fin 4 → ℂ}, z ∈ ExtendedTube →
      bhwExtend2Pt hρ W (complexLorentzAct A B z) =
        ρ.holoRep (A, B) * bhwExtend2Pt hρ W z * ρ.adjHoloRep A B) ∧
    (∀ W' : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ,
      (∀ z ∈ ForwardTube, W' z = W z) →
      (∀ (A B : SL2C) {z : Fin 4 → ℂ}, z ∈ ExtendedTube →
        W' (complexLorentzAct A B z) = ρ.holoRep (A, B) * W' z * ρ.adjHoloRep A B) →
      ∀ z ∈ ExtendedTube, W' z = bhwExtend2Pt hρ W z) := by
  have hspec := Classical.choose_spec hρ
  have hscale_diff : DifferentiableOn ℂ bhwScale ExtendedTube := fun z hz => by
    have hq : DifferentiableAt ℂ (fun u : Fin 4 → ℂ => -minkQuadC u) z := by unfold minkQuadC; fun_prop
    exact (Complex.differentiableAt_exp.comp z (((Complex.differentiableAt_log
      (neg_minkQuadC_mem_slitPlane_of_extendedTube hz)).comp z hq).mul_const ((2 : ℂ)⁻¹))).differentiableWithinAt
  have hvec_diff : DifferentiableOn ℂ (fun z => vecOfMat2 (bhwMat z)) ExtendedTube :=
    differentiableOn_pi.mpr fun k => by
      have hsc := diffOn_div_c (differentiableOn_const (I : ℂ)) hscale_diff fun _ _ => Complex.exp_ne_zero _
      fin_cases k <;> (simp only [vecOfMat2, bhwMat, hermMatC, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hsc.mul (by fun_prop))
  have hadj_diff := differentiable_vecAdjugate.differentiableOn.comp hvec_diff (Set.mapsTo_univ _ _)
  have hpi_diff : DifferentiableOn ℂ (fun z => pureImagTimeC (bhwScale z)) ExtendedTube :=
    differentiableOn_pi.mpr fun μ => by
      by_cases hμ : μ = 0
      · subst hμ; simp only [pureImagTimeC, ↓reduceIte]; exact hscale_diff.const_mul (-I)
      · simp only [pureImagTimeC, hμ, ↓reduceIte]; exact differentiableOn_const 0
  have hExt_diff : ∀ α β, DifferentiableOn ℂ (fun z => bhwExtend2Pt hρ W z α β) ExtendedTube := fun α β => by
    dsimp only [bhwExtend2Pt]; simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun δ _ => DifferentiableOn.mul
      (DifferentiableOn.fun_sum fun γ _ => DifferentiableOn.mul
        ((hspec.1 α γ).differentiableOn.comp (hvec_diff.prodMk (differentiableOn_const _)) (Set.mapsTo_univ _ _))
        ((hholo γ δ).comp hpi_diff (fun _ hz => pureImagTimeC_mem_forwardTube (bhwScale_re_pos_of_extendedTube hz))))
      ((hspec.1 δ β).differentiableOn.comp ((differentiableOn_const _).prodMk hadj_diff) (Set.mapsTo_univ _ _))
  have hExt_eq_FT : ∀ z ∈ ForwardTube, bhwExtend2Pt hρ W z = W z := by
    let z₀ := pureImagTime 1; have hz₀ : z₀ ∈ ForwardTube := pureImagTime_mem_forwardTube zero_lt_one
    obtain ⟨η, r, hη, hr, _, hloc⟩ := local_complex_covariance_uniform hρ hholo hreal hz₀
    have hz₀_ext := forwardTube_subset_extendedTube hz₀
    have hsc0 : bhwScale z₀ = 1 := by simpa [z₀] using bhwScale_pureImagTime zero_lt_one
    have hnhds_z : ForwardTube ∩ (((fun z => pureImagTimeC (bhwScale z)) ⁻¹' Metric.ball z₀ r) ∩
        ((fun z => vecOfMat2 (bhwMat z)) ⁻¹' Metric.ball (vecOfMat2 1) η)) ∈ 𝓝 z₀ :=
      Filter.inter_mem (isOpen_forwardTube_w4d.mem_nhds hz₀)
        (Filter.inter_mem ((hpi_diff.continuousOn.continuousAt (isOpen_extendedTube_w4d.mem_nhds hz₀_ext)).preimage_mem_nhds
            (by rw [show pureImagTimeC (bhwScale z₀) = z₀ by rw [hsc0]; rfl]; exact Metric.ball_mem_nhds z₀ hr))
          ((hvec_diff.continuousOn.continuousAt (isOpen_extendedTube_w4d.mem_nhds hz₀_ext)).preimage_mem_nhds
            (by rw [show bhwMat z₀ = 1 by rw [bhwMat, hsc0, hermMatC_pureImagTime]; simp [smul_smul]]; exact Metric.ball_mem_nhds _ hη)))
    intro z hz; ext α β
    exact sub_eq_zero.mp (eqOn_zero_of_differentiableOn_convex_open isOpen_forwardTube_w4d convex_forwardTube_w4d
      (((hExt_diff α β).mono forwardTube_subset_extendedTube).sub (hholo α β)) hz₀
      (Filter.mem_of_superset hnhds_z fun u ⟨hu_ft, hu_ball, hu_vec⟩ => by
        have hu_ext := forwardTube_subset_extendedTube hu_ft
        have hloc_u := (hloc (pureImagTimeC (bhwScale u)) hu_ball (bhwSL2C hu_ext) 1 (Metric.mem_ball.mp hu_vec) (by simpa using hη)).2
        rw [bhwSL2C_act_pureImagTimeC hu_ext] at hloc_u
        change bhwExtend2Pt hρ W u α β - W u α β = 0
        rw [bhwExtend2Pt_eq_on_extendedTube hρ W hu_ext, ← hloc_u, sub_self]) z hz)
  have hExt_cov : ∀ (A B : SL2C) {z : Fin 4 → ℂ}, z ∈ ExtendedTube →
      bhwExtend2Pt hρ W (complexLorentzAct A B z) = ρ.holoRep (A, B) * bhwExtend2Pt hρ W z * ρ.adjHoloRep A B := by
    intro A B z hz; have hz' := extendedTube_invariant hz A B
    rw [bhwExtend2Pt_eq_on_extendedTube hρ W hz', bhwExtend2Pt_eq_on_extendedTube hρ W hz,
      bhwScale_complexLorentzAct, bhwSL2C_complexLorentzAct A B hz]
    set M := bhwSL2C hz; set W₀ := W (pureImagTimeC (bhwScale z))
    have hL : ρ.holoRep (A * M * B⁻¹, 1) = ρ.holoRep (A, B) * ρ.holoRep (M, 1) * ρ.holoRep (B⁻¹, B⁻¹) := by
      rw [← map_mul, ← map_mul]; congr 1; ext <;> simp [mul_assoc]
    have hR : ρ.adjHoloRep (A * M * B⁻¹) 1 = ρ.adjHoloRep B⁻¹ B⁻¹ * ρ.adjHoloRep M 1 * ρ.adjHoloRep A B := by
      simp only [SpinorRep.adjHoloRep, ← map_mul]; congr 1; ext <;> simp [mul_assoc]
    calc ρ.holoRep (A * M * B⁻¹, 1) * W₀ * ρ.adjHoloRep (A * M * B⁻¹) 1
        = ρ.holoRep (A, B) * (ρ.holoRep (M, 1) * (ρ.holoRep (B⁻¹, B⁻¹) * W₀ * ρ.adjHoloRep B⁻¹ B⁻¹) *
            ρ.adjHoloRep M 1) * ρ.adjHoloRep A B := by rw [hL, hR]; simp only [Matrix.mul_assoc]
      _ = ρ.holoRep (A, B) * (ρ.holoRep (M, 1) * W₀ * ρ.adjHoloRep M 1) * ρ.adjHoloRep A B := by
            rw [sl2c_stabilizer_diag_invariant hρ hholo hreal (bhwScale_re_pos_of_extendedTube hz) B⁻¹]
  refine ⟨hExt_diff, hExt_eq_FT, hExt_cov, fun W' hW'_ft hW'_cov w ⟨A, B, z, hz, hw⟩ => ?_⟩
  subst hw; rw [hW'_cov A B (forwardTube_subset_extendedTube hz), hExt_cov A B (forwardTube_subset_extendedTube hz),
    hW'_ft z hz, hExt_eq_FT z hz]

end
end EverythingIsALie.Spacetime.Wightman
