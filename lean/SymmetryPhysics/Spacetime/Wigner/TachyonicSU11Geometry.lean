/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicOrbit
import SymmetryPhysics.Spacetime.Wigner.FullExhaustiveness
import SymmetryPhysics.Spacetime.Wigner.OtherOrbitsStrongContinuity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `SU(1, 1)` Möbius Geometry on `S¹` and `𝔻`, Smooth Circle Jacobian & Trivial Representation

Provides the analytic geometric foundation for all unitary representations of `SU(1, 1) ≅ SL(2, ℝ)`:
1. Matrix structure of `SU(1, 1)`, conjugation outer automorphism `su11Conj`, rotation subgroup
   `su11Rot`, and hyperbolic boost subgroup `su11Boost`.
2. Möbius fractional-linear action `su11Act` on the unit disk `𝔻` and circle `S¹`, preserving
   both `𝔻` and `S¹` via the exact identity `1 - |su11Act A z|² = (1 - |z|²) / |su11Denom A z|²`.
3. Branch-cut-free smooth ODE lift `su11AngleLift`, circle diffeomorphism `su11CircleMap` on
   `SU11Circle = AddCircle (2π)`, exact Haar Jacobian `lintegral_su11CircleMap`, and quasi-measure-
   preserving property `qmp_su11CircleMap`.
4. The trivial 1D unitary representation `su11TrivialRep` (strongly continuous, irreducible).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real
noncomputable section

/-! ### Section 1: `SU(1, 1)` Matrix Structure, Subgroups & Möbius Geometry on `S¹` and `𝔻` -/

lemma su11_entries_eq (A : SU11) :
    A.1.1 1 1 = star (A.1.1 0 0) ∧ A.1.1 1 0 = star (A.1.1 0 1) := by
  have heta2 : etaSU11 * etaSU11 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [etaSU11, Matrix.mul_apply, Fin.sum_univ_two]
  have hH : A.1.1ᴴ = etaSU11 * A.1⁻¹.1 * etaSU11 := by
    have h1 : A.1⁻¹.1 * A.1.1 = 1 := congr_arg Subtype.val (inv_mul_cancel A.1)
    calc A.1.1ᴴ = etaSU11 * (A.1⁻¹.1 * A.1.1) * etaSU11 * A.1.1ᴴ := by rw [h1, Matrix.mul_one, heta2, Matrix.one_mul]
      _ = etaSU11 * A.1⁻¹.1 * (A.1.1 * etaSU11 * A.1.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = etaSU11 * A.1⁻¹.1 * etaSU11 := by rw [A.2]
  have h00 := congr_fun (congr_fun hH 0) 0; have h01 := congr_fun (congr_fun hH 0) 1
  simp only [conjTranspose_apply, sl2c_inv_val, etaSU11, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
  exact ⟨by simpa using h00.symm, by have := congr_arg star h01; simpa using this⟩

lemma su11_norm_sq_sub (A : SU11) : ‖A.1.1 0 0‖ ^ 2 - ‖A.1.1 0 1‖ ^ 2 = 1 := by
  have hdet := A.1.2; rw [Matrix.det_fin_two, (su11_entries_eq A).1, (su11_entries_eq A).2] at hdet
  have hre := congr_arg Complex.re hdet
  have h1 (w : ℂ) : (w * star w).re = ‖w‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.sub_re, h1, h1, Complex.one_re] at hre; exact hre

lemma su11_norm_01_lt_00 (A : SU11) : ‖A.1.1 0 1‖ < ‖A.1.1 0 0‖ := by
  have h := su11_norm_sq_sub A; nlinarith [norm_nonneg (A.1.1 0 0), norm_nonneg (A.1.1 0 1)]

lemma su11_one_le_norm_00 (A : SU11) : 1 ≤ ‖A.1.1 0 0‖ := by
  have h := su11_norm_sq_sub A; nlinarith [norm_nonneg (A.1.1 0 0), sq_nonneg ‖A.1.1 0 1‖]

/-- Complex conjugation outer automorphism `A ↦ Ā` of `SU(1, 1)` (exchanging `D_k^+ ↔ D_k^-`). -/
def su11Conj : SU11 ≃* SU11 :=
  let conjMat (A : SU11) : SU11 :=
    ⟨⟨A.1.1.map (starRingEnd ℂ), by
      have h := congr_arg (starRingEnd ℂ) A.1.2
      rw [Matrix.det_fin_two] at h ⊢; simpa [map_sub, map_mul] using h⟩, by
      have h := congr_arg (Matrix.map · (starRingEnd ℂ)) A.2
      ext i j; have hij := congr_fun (congr_fun h i) j
      fin_cases i <;> fin_cases j <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_two, etaSU11, conjTranspose_apply, map_add, map_mul] using hij⟩
  { toFun := conjMat, invFun := conjMat
    left_inv := fun A => Subtype.ext <| Subtype.ext <| by ext i j; simp [conjMat]
    right_inv := fun A => Subtype.ext <| Subtype.ext <| by ext i j; simp [conjMat]
    map_mul' := fun A B => Subtype.ext <| Subtype.ext <| by
      ext i j; change (A.1.1 * B.1.1).map (starRingEnd ℂ) i j = (A.1.1.map (starRingEnd ℂ) * B.1.1.map (starRingEnd ℂ)) i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] }

/-- Compact `U(1)` rotation subgroup `diag(e^{i θ/2}, e^{-i θ/2}) ∈ SU(1, 1)`. -/
def su11Rot (θ : ℝ) : SU11 :=
  ⟨⟨!![Complex.exp (((θ / 2 : ℝ) : ℂ) * I), 0; 0, Complex.exp (((-(θ / 2) : ℝ) : ℂ) * I)], by
    rw [Matrix.det_fin_two]; simp [← Complex.exp_add]⟩, by
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [etaSU11, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, ← Complex.exp_conj, ← Complex.exp_add, h2]⟩

/-- Non-compact hyperbolic boost subgroup `[[cosh t, sinh t], [sinh t, cosh t]] ∈ SU(1, 1)`. -/
def su11Boost (t : ℝ) : SU11 :=
  ⟨⟨!![((Real.cosh t : ℝ) : ℂ), ((Real.sinh t : ℝ) : ℂ); ((Real.sinh t : ℝ) : ℂ), ((Real.cosh t : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq, Complex.ofReal_one]⟩, by
    have hcs : ((Real.cosh t : ℝ) : ℂ) * ((Real.cosh t : ℝ) : ℂ) - ((Real.sinh t : ℝ) : ℂ) * ((Real.sinh t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq, Complex.ofReal_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [etaSU11, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
        -Complex.ofReal_cosh, -Complex.ofReal_sinh]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination -hcs⟩

/-- Möbius denominator `β̄ z + ᾱ` and fractional linear action `(α z + β) / (β̄ z + ᾱ)` of `SU(1, 1)`. -/
def su11Denom (A : SU11) (z : ℂ) : ℂ := mobiusDenom A.1 z
def su11Act (A : SU11) (z : ℂ) : ℂ := mobiusAct A.1 z

lemma su11Denom_ne_zero (A : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) : su11Denom A z ≠ 0 := by
  intro h0
  have h1 : A.1.1 1 1 = -(A.1.1 1 0 * z) := eq_neg_of_add_eq_zero_right h0
  have h2 : ‖A.1.1 1 1‖ = ‖A.1.1 1 0‖ * ‖z‖ := by rw [h1, norm_neg, norm_mul]
  rw [(su11_entries_eq A).1, (su11_entries_eq A).2, norm_star, norm_star] at h2
  nlinarith [su11_norm_01_lt_00 A, norm_nonneg (A.1.1 0 1)]

lemma su11Act_one_sub_norm_sq (A : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖su11Act A z‖ ^ 2 = (1 - ‖z‖ ^ 2) / ‖su11Denom A z‖ ^ 2 := by
  have hd : su11Denom A z ≠ 0 := su11Denom_ne_zero A hz
  have hdn : ‖su11Denom A z‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  set α : ℂ := A.1.1 0 0; set β : ℂ := A.1.1 0 1
  have h11 : A.1.1 1 1 = star α := (su11_entries_eq A).1
  have h10 : A.1.1 1 0 = star β := (su11_entries_eq A).2
  have hden_eq : su11Denom A z = star β * z + star α := by simp [su11Denom, mobiusDenom, h10, h11]
  have hact_eq : su11Act A z = (α * z + β) / (star β * z + star α) := by
    change (α * z + β) / su11Denom A z = _; rw [hden_eq]
  have hdn' : ‖star β * z + star α‖ ≠ 0 := by rwa [← hden_eq]
  rw [hact_eq, hden_eq, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hdn')]
  congr 1
  have hnorm (w : ℂ) : ‖w‖ ^ 2 = (w * star w).re := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsub : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := su11_norm_sq_sub A
  have h1 : α * star α - β * star β = 1 := by
    rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, hsub, Complex.ofReal_one]
  have halg : (star β * z + star α) * star (star β * z + star α) - (α * z + β) * star (α * z + β) =
      (α * star α - β * star β) * (1 - z * star z) := by
    rw [star_add, star_mul, star_star, star_star, star_add, star_mul]; ring
  have hre := congr_arg Complex.re halg
  rw [h1, one_mul, Complex.sub_re, Complex.sub_re, Complex.one_re] at hre
  rw [hnorm, hnorm, hnorm]; exact hre

lemma su11Act_norm_eq_one (A : SU11) {z : ℂ} (hz : ‖z‖ = 1) : ‖su11Act A z‖ = 1 := by
  have h := su11Act_one_sub_norm_sq A hz.le
  rw [hz, one_pow, sub_self, zero_div] at h; nlinarith [norm_nonneg (su11Act A z)]

lemma su11Act_norm_lt_one (A : SU11) {z : ℂ} (hz : ‖z‖ < 1) : ‖su11Act A z‖ < 1 := by
  have h := su11Act_one_sub_norm_sq A hz.le
  have hpos : 0 < 1 - ‖su11Act A z‖ ^ 2 := by
    rw [h]; exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_ne_zero A hz.le)))
  nlinarith [norm_nonneg (su11Act A z)]

lemma su11Act_norm_le_one (A : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖su11Act A z‖ ≤ 1 :=
  (eq_or_lt_of_le hz).elim (fun h => (su11Act_norm_eq_one A h).le) (fun h => (su11Act_norm_lt_one A h).le)

lemma su11Denom_mul (A B : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    su11Denom (A * B) z = su11Denom A (su11Act B z) * su11Denom B z := by
  have hne : B.1.1 1 0 * z + B.1.1 1 1 ≠ 0 := su11Denom_ne_zero B hz
  change (A.1.1 * B.1.1) 1 0 * z + (A.1.1 * B.1.1) 1 1 = _
  simp only [su11Denom, su11Act, mobiusDenom, mobiusAct, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hne]; ring

lemma su11Act_mul (A B : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    su11Act (A * B) z = su11Act A (su11Act B z) := by
  have hne1 : B.1.1 1 0 * z + B.1.1 1 1 ≠ 0 := su11Denom_ne_zero B hz
  have hne2 : su11Denom A (su11Act B z) ≠ 0 := su11Denom_ne_zero A (su11Act_norm_le_one B hz)
  change ((A.1.1 * B.1.1) 0 0 * z + (A.1.1 * B.1.1) 0 1) / su11Denom (A * B) z = _
  rw [su11Denom_mul A B hz]
  simp only [su11Act, su11Denom, mobiusAct, mobiusDenom, Matrix.mul_apply, Fin.sum_univ_two] at hne2 ⊢
  field_simp [hne1, hne2]; ring

lemma su11Act_one (z : ℂ) : su11Act 1 z = z := by simp [su11Act, mobiusAct, mobiusDenom]
lemma su11Denom_one (z : ℂ) : su11Denom 1 z = 1 := by simp [su11Denom, mobiusDenom]
lemma su11Act_inv (A : SU11) {z : ℂ} (hz : ‖z‖ ≤ 1) : su11Act A⁻¹ (su11Act A z) = z := by
  rw [← su11Act_mul A⁻¹ A hz, inv_mul_cancel, su11Act_one]

/-! ### Section 2: Circle Parametrization `AddCircle (2π) ≃ S¹` & Smooth ODE-Lift Jacobian -/

instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The circle `S¹ = ℝ / (2π ℤ)` with its normalized Haar probability measure. -/
abbrev SU11Circle := AddCircle (2 * Real.pi)
abbrev SU11CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))

/-- Unimodular parametrization `θ ↦ e^{i θ}` of `S¹ ⊂ ℂ`. -/
def circleParam (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

lemma circleParam_norm (θ : ℝ) : ‖circleParam θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
lemma circleParam_periodic : Function.Periodic circleParam (2 * Real.pi) := fun θ => by
  simp only [circleParam, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]

/-- Continuous map `AddCircle (2π) → ℂ` sending `θ mod 2π ↦ e^{i θ}`. -/
def circleToℂ : SU11Circle → ℂ :=
  Quotient.lift circleParam fun a b hab => by
    have hmem : -a + b ∈ AddSubgroup.zmultiples (2 * Real.pi) := QuotientAddGroup.leftRel_apply.mp hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hb : b = a + k * (2 * Real.pi) := by simp [zsmul_eq_mul] at hk; linarith
    rw [hb]; exact (circleParam_periodic.int_mul k a).symm

lemma circleToℂ_coe (θ : ℝ) : circleToℂ (θ : SU11Circle) = circleParam θ := rfl

lemma circleToℂ_norm (x : SU11Circle) : ‖circleToℂ x‖ = 1 :=
  QuotientAddGroup.induction_on x fun θ => circleParam_norm θ

lemma continuous_circleToℂ : Continuous circleToℂ :=
  continuous_quot_lift _ (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

lemma circleToℂ_injective : Function.Injective circleToℂ := fun x y h => by
  refine QuotientAddGroup.induction_on x (fun θ₁ => QuotientAddGroup.induction_on y (fun θ₂ => ?_)) h
  intro hc; simp only [circleToℂ_coe, circleParam] at hc
  have hdiv : Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv
  have hkr : θ₂ - θ₁ = k * (2 * Real.pi) :=
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring))
  exact QuotientAddGroup.eq.mpr (by rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨k, by simp [zsmul_eq_mul]; linarith⟩)

/-- Smooth real angular lift `ψ_A(θ)` of `θ ↦ su11Act A e^{i θ}` via the exact ODE
`ψ_A'(θ) = ‖su11Denom A e^{i θ}‖^{-2}`, with `e^{i ψ_A(θ)} = su11Act A e^{i θ}` everywhere. -/
def su11AngleLift (A : SU11) (θ : ℝ) : ℝ :=
  Complex.arg (su11Act A 1) + ∫ t in (0 : ℝ)..θ, (‖su11Denom A (circleParam t)‖ ^ 2)⁻¹

lemma hasDerivAt_su11AngleLift (A : SU11) (θ : ℝ) :
    HasDerivAt (su11AngleLift A) ((‖su11Denom A (circleParam θ)‖ ^ 2)⁻¹) θ := by
  have hc : Continuous fun t : ℝ => (‖su11Denom A (circleParam t)‖ ^ 2)⁻¹ :=
    ((continuous_norm.comp ((continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).add continuous_const)).pow 2).inv₀
      fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (su11Denom_ne_zero A (circleParam_norm t).le))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (Complex.arg (su11Act A 1))

lemma continuous_su11AngleLift (A : SU11) : Continuous (su11AngleLift A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_su11AngleLift A t).continuousAt

lemma circleParam_su11AngleLift (A : SU11) (θ : ℝ) :
    circleParam (su11AngleLift A θ) = su11Act A (circleParam θ) := by
  let g : ℝ → ℂ := fun t => su11Act A (circleParam t) * Complex.exp (-((su11AngleLift A t : ℂ) * I))
  have hg0 : g 0 = 1 := by
    have h0 : g 0 = su11Act A 1 * Complex.exp (-((Complex.arg (su11Act A 1) : ℂ) * I)) := by
      simp [g, su11AngleLift, circleParam]
    rw [h0]
    have hn : ‖su11Act A 1‖ = 1 := su11Act_norm_eq_one A norm_one
    have harg := Complex.norm_mul_exp_arg_mul_I (su11Act A 1)
    rw [hn, Complex.ofReal_one, one_mul] at harg
    calc su11Act A 1 * Complex.exp (-((Complex.arg (su11Act A 1) : ℂ) * I))
        = Complex.exp ((Complex.arg (su11Act A 1) : ℂ) * I) *
            Complex.exp (-((Complex.arg (su11Act A 1) : ℂ) * I)) := by rw [harg]
      _ = Complex.exp ((Complex.arg (su11Act A 1) : ℂ) * I + -((Complex.arg (su11Act A 1) : ℂ) * I)) :=
          (Complex.exp_add _ _).symm
      _ = 1 := by rw [add_neg_cancel, Complex.exp_zero]
  have hderiv_g (t : ℝ) : HasDerivAt g 0 t := by
    have hz : HasDerivAt circleParam (I * circleParam t) t := by
      have h1 : HasDerivAt circleParam (circleParam t * (1 * I)) t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp
      rwa [one_mul, mul_comm] at h1
    have hdet : A.1.1 0 0 * A.1.1 1 1 - A.1.1 0 1 * A.1.1 1 0 = 1 := by
      have h := A.1.2; rwa [Matrix.det_fin_two] at h
    have hnum : HasDerivAt (fun s => A.1.1 0 0 * circleParam s + A.1.1 0 1) (A.1.1 0 0 * (I * circleParam t)) t :=
      (hz.const_mul _).add_const _
    have hden : HasDerivAt (fun s => su11Denom A (circleParam s)) (A.1.1 1 0 * (I * circleParam t)) t :=
      (hz.const_mul _).add_const _
    have hdne : su11Denom A (circleParam t) ≠ 0 := su11Denom_ne_zero A (circleParam_norm t).le
    have hact : HasDerivAt (fun s => su11Act A (circleParam s))
        ((I * circleParam t) / (su11Denom A (circleParam t)) ^ 2) t := by
      have hdiv := hnum.div hden hdne
      have heq : (A.1.1 0 0 * (I * circleParam t) * su11Denom A (circleParam t) -
          (A.1.1 0 0 * circleParam t + A.1.1 0 1) * (A.1.1 1 0 * (I * circleParam t))) /
          (su11Denom A (circleParam t)) ^ 2 = (I * circleParam t) / (su11Denom A (circleParam t)) ^ 2 := by
        have hdne' : A.1.1 1 0 * circleParam t + A.1.1 1 1 ≠ 0 := hdne
        change (A.1.1 0 0 * (I * circleParam t) * (A.1.1 1 0 * circleParam t + A.1.1 1 1) -
          (A.1.1 0 0 * circleParam t + A.1.1 0 1) * (A.1.1 1 0 * (I * circleParam t))) /
          (A.1.1 1 0 * circleParam t + A.1.1 1 1) ^ 2 = (I * circleParam t) / (A.1.1 1 0 * circleParam t + A.1.1 1 1) ^ 2
        congr 1; linear_combination I * circleParam t * hdet
      rw [heq] at hdiv; exact hdiv
    have hexp : HasDerivAt (fun s => Complex.exp (-((su11AngleLift A s : ℂ) * I)))
        (Complex.exp (-((su11AngleLift A t : ℂ) * I)) *
          (-((((‖su11Denom A (circleParam t)‖ ^ 2)⁻¹ : ℝ) : ℂ) * I))) t := by
      have h1 : HasDerivAt (fun s : ℝ => (su11AngleLift A s : ℂ)) (((‖su11Denom A (circleParam t)‖ ^ 2)⁻¹ : ℝ) : ℂ) t :=
        (hasDerivAt_su11AngleLift A t).ofReal_comp
      exact ((h1.mul_const I).neg).cexp
    have hprod := hact.mul hexp
    have hmul_id : (A.1.1 0 0 * circleParam t + A.1.1 0 1) * su11Denom A (circleParam t) =
        circleParam t * ((‖su11Denom A (circleParam t)‖ ^ 2 : ℝ) : ℂ) := by
      have hcz : star (circleParam t) = (circleParam t)⁻¹ := by
        rw [circleParam, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg, Complex.exp_neg]
      have hz_ne : circleParam t ≠ 0 := Complex.exp_ne_zero _
      set α : ℂ := A.1.1 0 0; set β : ℂ := A.1.1 0 1
      have hden_eq : su11Denom A (circleParam t) = star β * circleParam t + star α := by
        simp [su11Denom, mobiusDenom, (su11_entries_eq A).1, (su11_entries_eq A).2, α, β]
      have hbar : circleParam t * star (su11Denom A (circleParam t)) = α * circleParam t + β := by
        rw [hden_eq, star_add, star_mul, star_star, star_star, hcz]; field_simp [hz_ne]; ring
      rw [← hbar, mul_assoc, mul_comm (star (su11Denom A (circleParam t))), Complex.star_def,
        Complex.mul_conj', ← Complex.ofReal_pow]
    have hdn2 : ((‖su11Denom A (circleParam t)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdne))
    have hzero : I * circleParam t / (su11Denom A (circleParam t)) ^ 2 * Complex.exp (-((su11AngleLift A t : ℂ) * I)) +
        su11Act A (circleParam t) * (Complex.exp (-((su11AngleLift A t : ℂ) * I)) *
          (-((((‖su11Denom A (circleParam t)‖ ^ 2)⁻¹ : ℝ) : ℂ) * I))) = 0 := by
      have hact_def : su11Act A (circleParam t) = (A.1.1 0 0 * circleParam t + A.1.1 0 1) / su11Denom A (circleParam t) := rfl
      rw [hact_def, Complex.ofReal_inv]
      set E := Complex.exp (-((su11AngleLift A t : ℂ) * I))
      field_simp [hdne, hdn2]
      linear_combination -I * E * hmul_id
    rwa [hzero] at hprod
  have hg_const : g θ = g 0 := is_const_of_deriv_eq_zero (fun t => (hderiv_g t).differentiableAt)
    (fun t => (hderiv_g t).deriv) θ 0
  rw [hg0] at hg_const
  calc circleParam (su11AngleLift A θ) = g θ * Complex.exp ((su11AngleLift A θ : ℂ) * I) := by
        rw [hg_const, one_mul]; rfl
    _ = su11Act A (circleParam θ) := by
        simp only [g, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma su11AngleLift_add_two_pi (A : SU11) (θ : ℝ) :
    su11AngleLift A (θ + 2 * Real.pi) = su11AngleLift A θ + 2 * Real.pi := by
  have hper : ∀ t : ℝ, (‖su11Denom A (circleParam (t + 2 * Real.pi))‖ ^ 2)⁻¹ = (‖su11Denom A (circleParam t)‖ ^ 2)⁻¹ :=
    fun t => by rw [circleParam_periodic t]
  have hstep : su11AngleLift A (θ + 2 * Real.pi) - su11AngleLift A θ = su11AngleLift A (2 * Real.pi) - su11AngleLift A 0 := by
    have hd : ∀ t, HasDerivAt (fun s => su11AngleLift A (s + 2 * Real.pi) - su11AngleLift A s) 0 t := fun t => by
      have h1 : HasDerivAt (fun s => su11AngleLift A (s + 2 * Real.pi)) ((‖su11Denom A (circleParam t)‖ ^ 2)⁻¹) t := by
        have hcomp := (hasDerivAt_su11AngleLift A (t + 2 * Real.pi)).comp t ((hasDerivAt_id t).add_const (2 * Real.pi))
        simpa [Function.comp_def, hper t] using hcomp
      have hsub := h1.sub (hasDerivAt_su11AngleLift A t)
      rw [sub_self] at hsub; exact hsub
    simpa [zero_add] using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) θ 0
  have hdiff : su11AngleLift A (2 * Real.pi) - su11AngleLift A 0 = 2 * Real.pi := by
    have hsm : StrictMono (su11AngleLift A) := strictMono_of_deriv_pos fun t => by
      rw [(hasDerivAt_su11AngleLift A t).deriv]
      exact inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_ne_zero A (circleParam_norm t).le)))
    have hcexp : Complex.exp (((su11AngleLift A (2 * Real.pi) - su11AngleLift A 0 : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      change circleParam (su11AngleLift A (2 * Real.pi)) / circleParam (su11AngleLift A 0) = 1
      rw [circleParam_su11AngleLift, circleParam_su11AngleLift,
        show circleParam (2 * Real.pi) = circleParam 0 by simpa using circleParam_periodic 0,
        div_self (by intro h0; have := su11Act_norm_eq_one A (circleParam_norm 0); rw [h0, norm_zero] at this; norm_num at this)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hcexp
    have hk_real : su11AngleLift A (2 * Real.pi) - su11AngleLift A 0 = k * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring))
    have hk_pos : (0 : ℤ) < k := by
      have hpos : 0 < su11AngleLift A (2 * Real.pi) - su11AngleLift A 0 := sub_pos.mpr (hsm Real.two_pi_pos)
      rw [hk_real] at hpos; exact_mod_cast (pos_of_mul_pos_left hpos Real.two_pi_pos.le)
    have hk_le : k ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
      have h2 : (2 : ℝ) * (2 * Real.pi) ≤ su11AngleLift A (2 * Real.pi) - su11AngleLift A 0 := by
        rw [hk_real]; nlinarith [Real.two_pi_pos]
      have hmem : su11AngleLift A 0 + 2 * Real.pi ∈ Set.Icc (su11AngleLift A 0) (su11AngleLift A (2 * Real.pi)) :=
        ⟨by linarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩
      obtain ⟨t, ⟨ht0, ht2⟩, ht_eq⟩ := intermediate_value_Icc Real.two_pi_pos.le (continuous_su11AngleLift A).continuousOn hmem
      have ht_ne0 : t ≠ 0 := fun h0 => by subst h0; linarith [Real.two_pi_pos]
      have ht_lt : t < 2 * Real.pi := (eq_or_lt_of_le ht2).elim (fun h => by subst h; linarith [Real.two_pi_pos]) id
      have hact_eq : su11Act A (circleParam t) = su11Act A (circleParam 0) := by
        rw [← circleParam_su11AngleLift A t, ← circleParam_su11AngleLift A 0, ht_eq, circleParam_periodic]
      have hcp_eq : circleParam t = circleParam 0 := by
        have := congr_arg (su11Act A⁻¹) hact_eq
        rwa [su11Act_inv A (circleParam_norm t).le, su11Act_inv A (circleParam_norm 0).le] at this
      simp only [circleParam, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hcp_eq
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hcp_eq
      have ht_m : t = m * (2 * Real.pi) := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by rw [hm]; push_cast; ring))
      have hm0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith [lt_of_le_of_ne ht0 ht_ne0.symm, Real.two_pi_pos])
      have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [ht_lt, Real.two_pi_pos])
      omega
    have hk1 : k = 1 := by omega
    rw [hk_real, hk1]; simp
  linarith

lemma su11AngleLift_add_int_two_pi (A : SU11) (k : ℤ) (x : ℝ) :
    su11AngleLift A (x + (k : ℝ) * (2 * Real.pi)) = su11AngleLift A x + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) = (x + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, su11AngleLift_add_two_pi]; push_cast at ih ⊢; rw [ih]; ring
  | pred n ih =>
    have h1 := su11AngleLift_add_two_pi A (x + (((-(n : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi))
    have h2 : x + (((-(n : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi) + 2 * Real.pi = x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h2, ih] at h1; push_cast at h1 ⊢; linarith

/-- Smooth diffeomorphism of `SU11Circle = AddCircle (2π)` induced by `A ∈ SU(1, 1)`. -/
def su11CircleMap (A : SU11) : SU11Circle → SU11Circle :=
  Quotient.lift (fun θ : ℝ => (su11AngleLift A θ : SU11Circle)) fun a b hab => by
    have hmem : -a + b ∈ AddSubgroup.zmultiples (2 * Real.pi) := QuotientAddGroup.leftRel_apply.mp hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hb : b = a + (k : ℝ) * (2 * Real.pi) := by simp [zsmul_eq_mul] at hk; linarith
    rw [hb, su11AngleLift_add_int_two_pi]
    exact QuotientAddGroup.eq.mpr (by rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨k, by simp [zsmul_eq_mul]⟩)

lemma circleToℂ_su11CircleMap (A : SU11) (x : SU11Circle) :
    circleToℂ (su11CircleMap A x) = su11Act A (circleToℂ x) :=
  QuotientAddGroup.induction_on x fun θ => by
    change circleToℂ (su11AngleLift A θ : SU11Circle) = su11Act A (circleToℂ (θ : SU11Circle))
    rw [circleToℂ_coe, circleToℂ_coe]; exact circleParam_su11AngleLift A θ

lemma continuous_su11CircleMap (A : SU11) : Continuous (su11CircleMap A) :=
  continuous_quot_lift _ (continuous_quotient_mk'.comp (continuous_su11AngleLift A))

lemma su11CircleMap_mul (A B : SU11) (x : SU11Circle) :
    su11CircleMap (A * B) x = su11CircleMap A (su11CircleMap B x) :=
  circleToℂ_injective (by rw [circleToℂ_su11CircleMap, circleToℂ_su11CircleMap, circleToℂ_su11CircleMap, su11Act_mul A B (circleToℂ_norm x).le])

lemma su11CircleMap_one (x : SU11Circle) : su11CircleMap 1 x = x :=
  circleToℂ_injective (by rw [circleToℂ_su11CircleMap, su11Act_one])

/-- **Exact `SU(1, 1)` Jacobian on `AddCircle (2π)` with normalized Haar measure:**
`∫⁻ x, ‖su11Denom A (e^{i x})‖⁻² · g (A · x) dμ = ∫⁻ y, g y dμ`. -/
theorem lintegral_su11CircleMap (A : SU11) (g : SU11Circle → ℝ≥0∞) :
    ∫⁻ x : SU11Circle, ENNReal.ofReal ((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹) * g (su11CircleMap A x)
      ∂AddCircle.haarAddCircle = ∫⁻ y : SU11Circle, g y ∂AddCircle.haarAddCircle := by
  have h1 := AddCircle.lintegral_preimage (T := 2 * Real.pi) (0 : ℝ)
    (fun x : SU11Circle => ENNReal.ofReal ((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹) * g (su11CircleMap A x))
  have h2 := AddCircle.lintegral_preimage (T := 2 * Real.pi) (su11AngleLift A 0) g
  have hsm : StrictMono (su11AngleLift A) := strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_su11AngleLift A t).deriv]
    exact inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_ne_zero A (circleParam_norm t).le)))
  have himg : su11AngleLift A '' Set.Ioc 0 (0 + 2 * Real.pi) = Set.Ioc (su11AngleLift A 0) (su11AngleLift A 0 + 2 * Real.pi) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioc, zero_add]
    constructor
    · rintro ⟨t, ⟨ht0, ht2⟩, rfl⟩
      exact ⟨hsm ht0, (hsm.monotone ht2).trans_eq (by simpa using su11AngleLift_add_two_pi A 0)⟩
    · rintro ⟨hy0, hy2⟩
      have hmem : y ∈ Set.Icc (su11AngleLift A 0) (su11AngleLift A (2 * Real.pi)) :=
        ⟨hy0.le, hy2.trans_eq (by simpa using (su11AngleLift_add_two_pi A 0).symm)⟩
      obtain ⟨t, ⟨ht0, ht2⟩, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le (continuous_su11AngleLift A).continuousOn hmem
      exact ⟨t, ⟨lt_of_le_of_ne ht0 (fun h0 => by subst h0; exact hy0.ne rfl), ht2⟩, rfl⟩
  have hchg : ∫⁻ t in Set.Ioc 0 (0 + 2 * Real.pi),
        ENNReal.ofReal ((‖su11Denom A (circleToℂ (t : SU11Circle))‖ ^ 2)⁻¹) * g (su11CircleMap A (t : SU11Circle)) ∂volume =
      ∫⁻ y in Set.Ioc (su11AngleLift A 0) (su11AngleLift A 0 + 2 * Real.pi), g (y : SU11Circle) ∂volume := by
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
      (fun t _ => (hasDerivAt_su11AngleLift A t).hasDerivWithinAt) hsm.injective.injOn (fun y => g (y : SU11Circle))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_ne_zero A (circleParam_norm t).le)))), circleToℂ_coe]; rfl
  have hvol : ∫⁻ x : SU11Circle, ENNReal.ofReal ((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹) * g (su11CircleMap A x) ∂volume =
      ∫⁻ y : SU11Circle, g y ∂volume := h1.symm.trans (hchg.trans h2)
  have hhaar : (volume : Measure SU11Circle) = ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle :=
    AddCircle.volume_eq_smul_haarAddCircle
  rw [hhaar, lintegral_smul_measure, lintegral_smul_measure] at hvol
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top).mp hvol

lemma qmp_su11CircleMap (A : SU11) :
    Measure.QuasiMeasurePreserving (su11CircleMap A) AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  refine ⟨(continuous_su11CircleMap A).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  have hlint : ∫⁻ x : SU11Circle, ENNReal.ofReal ((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹) *
      s.indicator (fun _ => (1 : ℝ≥0∞)) (su11CircleMap A x) ∂AddCircle.haarAddCircle = 0 := by
    rw [lintegral_su11CircleMap A, lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ, h0]
  have hmeas_w : Measurable fun x : SU11Circle => ENNReal.ofReal ((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹) :=
    (((continuous_norm.comp ((continuous_const.mul continuous_circleToℂ).add continuous_const)).measurable.pow_const 2).inv).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff (hmeas_w.mul ((measurable_const.indicator hs).comp (continuous_su11CircleMap A).measurable))).mp hlint
  rw [Measure.map_apply (continuous_su11CircleMap A).measurable hs]
  refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae)
  intro hzero
  have hpos : ENNReal.ofReal ((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (su11Denom_ne_zero A (circleToℂ_norm x).le))))).ne'
  change ENNReal.ofReal ((‖su11Denom A (circleToℂ x)‖ ^ 2)⁻¹) * s.indicator (fun _ => (1 : ℝ≥0∞)) (su11CircleMap A x) = 0 at hzero
  rw [Set.indicator_of_mem (Set.mem_preimage.mp hx), mul_one] at hzero; exact hpos hzero

/-! ### Section 3: Trivial 1D Unitary Representation of `SU(1, 1)` -/

/-- Trivial 1D unitary representation of `SU(1, 1)` on `ℂ`. -/
def su11TrivialRep : SU11 →* (ℂ →ₗᵢ[ℂ] ℂ) where
  toFun _ := LinearIsometry.id
  map_one' := rfl
  map_mul' _ _ := rfl

lemma su11TrivialRep_strongly_continuous (z : ℂ) : Continuous fun A : SU11 => su11TrivialRep A z := continuous_const

lemma su11TrivialRep_isIrreducible : IsUnitaryIrreducible su11TrivialRep :=
  ⟨inferInstance, fun K _ _ => by
    by_cases h : K = ⊥
    · exact Or.inl h
    · right; refine eq_top_iff.mpr fun z _ => ?_
      obtain ⟨w, hw, hw0⟩ : ∃ w ∈ K, w ≠ 0 := by by_contra hc; push Not at hc; exact h (eq_bot_iff.mpr fun x hx => hc x hx)
      rw [show z = (z / w) • w by simp [div_mul_cancel₀ _ hw0]]; exact K.smul_mem _ hw⟩

lemma su11_boost_denom_norm_sq (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Real.cosh t : ℂ) - (Real.sinh t : ℂ) * z‖ ^ 2 =
      Real.cosh t ^ 2 - 2 * Real.cosh t * Real.sinh t * z.re + Real.sinh t ^ 2 := by
  have hnz : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z; rw [hz, one_pow, Complex.normSq_apply] at h; nlinarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_sub]
  linear_combination Real.sinh t ^ 2 * hnz

end
end SymmetryPhysics.Spacetime.Wigner
