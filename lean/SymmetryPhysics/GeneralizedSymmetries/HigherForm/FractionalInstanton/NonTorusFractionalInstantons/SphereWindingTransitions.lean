/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.CompactTransgression4D

/-!
# Single-Valued Smooth `PU(N)` and `SO(M)` Winding Transitions on `ℝ² \ {0}`

This module constructs the single-valued smooth winding transition functions on `ℝ² \ {0}` used
to glue Hopf monopole and Fubini–Study connections on `S² × S²` and `ℂℙ²`:

1. **`unitCirclePow m x y = ((x + i y) / √(x² + y²))^m ∈ U(1)`:**
   Proves unit norm, continuity on `ℝ² \ {0}`, restriction `e^{i m t}` on the unit circle, and
   exact partial derivatives `∂_x (u^m) = -(i m y / r²) u^m` and `∂_y (u^m) = (i m x / r²) u^m`.
2. **Smooth `PU(N)` and `SO(M)` Winding Transition Matrices:**
   - `puSphereTransition N m x y = diag(1, …, 1, u^{-m}) ∈ U(N)` with `det = u^{-m}`.
   - `soSphereTransition hM m x y ∈ SO(M)` embedding `so2RotPow m x y` in the first `2 × 2` block,
     agreeing with `soBlockRot hM (fun _ => m * t)` on the unit circle.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real Filter Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. Smooth Single-Valued `U(1)` Winding Map `unitCirclePow` on `ℝ² \ {0}` -/

/-- Unit complex direction `(x + i y) / √(x² + y²) ∈ U(1)` on `ℝ² \ {0}`. -/
def unitComplex (x y : ℝ) : ℂ :=
  ((x : ℂ) + (y : ℂ) * I) / ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ)

/-- Integer winding power `((x + i y) / √(x² + y²))^m ∈ U(1)` on `ℝ² \ {0}`. -/
def unitCirclePow (m : ℤ) (x y : ℝ) : ℂ :=
  (unitComplex x y) ^ m

lemma sq_add_sq_pos_of_ne_zero {x y : ℝ} (h : (x, y) ≠ (0, 0)) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hle
  push Not at hle
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact h (Prod.ext hx hy)

lemma unitComplex_norm {x y : ℝ} (h : (x, y) ≠ (0, 0)) : ‖unitComplex x y‖ = 1 := by
  have hr : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne_zero h
  have hsqrt : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hr
  have hnum : ‖(x : ℂ) + (y : ℂ) * I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  unfold unitComplex
  rw [norm_div, hnum, Complex.norm_real, Real.norm_of_nonneg hsqrt.le, div_self hsqrt.ne']

lemma unitComplex_ne_zero {x y : ℝ} (h : (x, y) ≠ (0, 0)) : unitComplex x y ≠ 0 := by
  intro h0; have := unitComplex_norm h; rw [h0, norm_zero] at this; norm_num at this

lemma unitCirclePow_norm (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    ‖unitCirclePow m x y‖ = 1 := by
  unfold unitCirclePow; rw [norm_zpow, unitComplex_norm h, _root_.one_zpow]

lemma unitCirclePow_ne_zero (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    unitCirclePow m x y ≠ 0 :=
  zpow_ne_zero m (unitComplex_ne_zero h)

lemma unitCirclePow_add (m₁ m₂ : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    unitCirclePow (m₁ + m₂) x y = unitCirclePow m₁ x y * unitCirclePow m₂ x y :=
  zpow_add₀ (unitComplex_ne_zero h) m₁ m₂

lemma unitCirclePow_neg (m : ℤ) (x y : ℝ) :
    unitCirclePow (-m) x y = (unitCirclePow m x y)⁻¹ :=
  zpow_neg (unitComplex x y) m

lemma unitCirclePow_zero (x y : ℝ) : unitCirclePow 0 x y = 1 := zpow_zero _

lemma star_unitCirclePow (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    star (unitCirclePow m x y) = unitCirclePow (-m) x y := by
  have h1 : star (unitCirclePow m x y) * unitCirclePow m x y = 1 := by
    rw [Complex.star_def, Complex.conj_mul', unitCirclePow_norm m h]; norm_num
  have hne := unitCirclePow_ne_zero m h
  rw [unitCirclePow_neg]
  exact mul_right_cancel₀ hne (by rw [h1, inv_mul_cancel₀ hne])

lemma unitComplex_cos_sin (t : ℝ) :
    unitComplex (Real.cos t) (Real.sin t) = Complex.exp ((t : ℂ) * I) := by
  unfold unitComplex
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one, Complex.ofReal_one, div_one, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

lemma unitCirclePow_cos_sin (m : ℤ) (t : ℝ) :
    unitCirclePow m (Real.cos t) (Real.sin t) = Complex.exp ((m : ℂ) * (t : ℂ) * I) := by
  unfold unitCirclePow
  rw [unitComplex_cos_sin, ← Complex.exp_int_mul]
  congr 1; ring

lemma continuousOn_unitComplex :
    ContinuousOn (fun z : ℝ × ℝ => unitComplex z.1 z.2) {z | z ≠ 0} := by
  unfold unitComplex
  refine ContinuousOn.div
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).continuousOn
    fun _ hz => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne_zero hz)).ne'

lemma continuousOn_unitCirclePow (m : ℤ) :
    ContinuousOn (fun z : ℝ × ℝ => unitCirclePow m z.1 z.2) {z | z ≠ 0} :=
  continuousOn_unitComplex.zpow₀ m fun _ hz => Or.inl (unitComplex_ne_zero hz)

/-- Exact `x`-derivative of `unitCirclePow m x y` on `ℝ² \ {0}`:
`∂_x (u^m) = -(i m y / (x² + y²)) u^m`. -/
theorem hasDerivAt_unitCirclePow_fst (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun s : ℝ => unitCirclePow m s y)
      ((-(m : ℂ) * I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * unitCirclePow m x y) x := by
  have hr : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne_zero h
  have hs : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hr
  have hs2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hr.le
  have hd_num : HasDerivAt (fun s : ℝ => (s : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have hd_sq : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hd_sqrt : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + y ^ 2))
      (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
    have hcomp := (Real.hasDerivAt_sqrt hr.ne').comp x hd_sq
    refine hcomp.congr_deriv ?_; field_simp [hs.ne']
  have hd_den : HasDerivAt (fun s : ℝ => ((Real.sqrt (s ^ 2 + y ^ 2) : ℝ) : ℂ))
      (((x / Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ)) x :=
    hd_sqrt.ofReal_comp
  have hden_ne : ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs.ne'
  have hd_u : HasDerivAt (fun s : ℝ => unitComplex s y)
      ((-I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * unitComplex x y) x := by
    refine (hd_num.div hd_den hden_ne).congr_deriv ?_
    unfold unitComplex
    have hs2C : ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
      exact_mod_cast hs2
    have hrC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp [hden_ne, hrC]
    rw [hs2C]; linear_combination
      ((y : ℂ) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * (by simp [Complex.I_sq] : (1 : ℂ) + I ^ 2 = 0)
  have hpow := (hasDerivAt_zpow m (unitComplex x y) (Or.inl (unitComplex_ne_zero h))).comp x hd_u
  refine hpow.congr_deriv ?_
  have hzu : unitComplex x y ^ (m - 1) * unitComplex x y = unitCirclePow m x y := by
    unfold unitCirclePow; rw [← zpow_add_one₀ (unitComplex_ne_zero h), sub_add_cancel]
  calc (m : ℂ) * unitComplex x y ^ (m - 1) * (-I * ↑(y / (x ^ 2 + y ^ 2)) * unitComplex x y)
      = -(m : ℂ) * I * ↑(y / (x ^ 2 + y ^ 2)) * (unitComplex x y ^ (m - 1) * unitComplex x y) := by ring
    _ = _ := by rw [hzu]

/-- Exact `y`-derivative of `unitCirclePow m x y` on `ℝ² \ {0}`:
`∂_y (u^m) = (i m x / (x² + y²)) u^m`. -/
theorem hasDerivAt_unitCirclePow_snd (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun s : ℝ => unitCirclePow m x s)
      (((m : ℂ) * I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * unitCirclePow m x y) y := by
  have hr : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne_zero h
  have hs : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hr
  have hs2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hr.le
  have hd_num : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * I) I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  have hd_sq : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hd_sqrt : HasDerivAt (fun s : ℝ => Real.sqrt (x ^ 2 + s ^ 2))
      (y / Real.sqrt (x ^ 2 + y ^ 2)) y := by
    have hcomp := (Real.hasDerivAt_sqrt hr.ne').comp y hd_sq
    refine hcomp.congr_deriv ?_; field_simp [hs.ne']
  have hd_den : HasDerivAt (fun s : ℝ => ((Real.sqrt (x ^ 2 + s ^ 2) : ℝ) : ℂ))
      (((y / Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ)) y :=
    hd_sqrt.ofReal_comp
  have hden_ne : ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs.ne'
  have hd_u : HasDerivAt (fun s : ℝ => unitComplex x s)
      ((I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * unitComplex x y) y := by
    refine (hd_num.div hd_den hden_ne).congr_deriv ?_
    unfold unitComplex
    have hs2C : ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
      exact_mod_cast hs2
    have hrC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp [hden_ne, hrC]
    rw [hs2C]; linear_combination
      -((x : ℂ) * (y : ℂ) * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * (by simp [Complex.I_sq] : (1 : ℂ) + I ^ 2 = 0)
  have hpow := (hasDerivAt_zpow m (unitComplex x y) (Or.inl (unitComplex_ne_zero h))).comp y hd_u
  refine hpow.congr_deriv ?_
  have hzu : unitComplex x y ^ (m - 1) * unitComplex x y = unitCirclePow m x y := by
    unfold unitCirclePow; rw [← zpow_add_one₀ (unitComplex_ne_zero h), sub_add_cancel]
  calc (m : ℂ) * unitComplex x y ^ (m - 1) * (I * ↑(x / (x ^ 2 + y ^ 2)) * unitComplex x y)
      = (m : ℂ) * I * ↑(x / (x ^ 2 + y ^ 2)) * (unitComplex x y ^ (m - 1) * unitComplex x y) := by ring
    _ = _ := by rw [hzu]

/-! ### 2. Smooth `PU(N)` and `SO(M)` Winding Transitions on `ℝ² \ {0}` -/

/-- Single-valued smooth `U(N)` representative of the `PSU(N) = PU(N)` transition function
with magnetic flux `m ∈ ℤ` on `ℝ² \ {0}`: `diag(1, …, 1, u^{-m})`. -/
def puSphereTransition (N : ℕ) (m : ℤ) (x y : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N => if i.1 + 1 = N then unitCirclePow (-m) x y else 1)

lemma puSphereTransition_mul_inv (N : ℕ) (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    puSphereTransition N m x y * puSphereTransition N (-m) x y = 1 := by
  unfold puSphereTransition
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin N =>
      (if i.1 + 1 = N then unitCirclePow (-m) x y else 1) *
      (if i.1 + 1 = N then unitCirclePow (- -m) x y else 1)) = fun _ => (1 : ℂ) := by
    funext i; split_ifs
    · rw [neg_neg, ← unitCirclePow_add _ _ h, neg_add_cancel, unitCirclePow_zero]
    · simp
  rw [h1, Matrix.diagonal_one]

lemma puSphereTransition_conjTranspose (N : ℕ) (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    (puSphereTransition N m x y)ᴴ = puSphereTransition N (-m) x y := by
  unfold puSphereTransition
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp only [Pi.star_apply]
  split_ifs
  · rw [star_unitCirclePow (-m) h]
  · simp

lemma puSphereTransition_mem_unitary (N : ℕ) (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    puSphereTransition N m x y ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change puSphereTransition N m x y * (puSphereTransition N m x y)ᴴ = 1
  rw [puSphereTransition_conjTranspose N m h]
  exact puSphereTransition_mul_inv N m h

lemma puSphereTransition_det {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (x y : ℝ) :
    (puSphereTransition N m x y).det = unitCirclePow (-m) x y := by
  unfold puSphereTransition
  rw [Matrix.det_diagonal]
  let iLast : Fin N := ⟨N - 1, by omega⟩
  rw [Finset.prod_eq_single iLast]
  · simp [iLast, Nat.sub_add_cancel hN]
  · intro b _ hb
    have hne : b.1 + 1 ≠ N := fun heq => hb (Fin.ext (by dsimp [iLast]; omega))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ iLast) h

/-- Single-valued smooth `SO(2)` winding rotation matrix on `ℝ² \ {0}`. -/
def so2RotPow (m : ℤ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(unitCirclePow m x y).re, -(unitCirclePow m x y).im;
     (unitCirclePow m x y).im,  (unitCirclePow m x y).re]

/-- Single-valued smooth `SO(M)` winding transition matrix on `ℝ² \ {0}` (`2 ≤ M`). -/
def soSphereTransition {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (x y : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  mkBlockDiag hM 1 (fun _ => so2RotPow m x y)

lemma so2RotPow_eq_so2Rot_arg (m : ℤ) {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    so2RotPow m x y = so2Rot (Complex.arg (unitCirclePow m x y)) := by
  unfold so2RotPow so2Rot
  rw [Complex.cos_arg (unitCirclePow_ne_zero m h), Complex.sin_arg (unitCirclePow m x y),
    unitCirclePow_norm m h, div_one, div_one]

lemma soSphereTransition_eq_soBlockRot {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) {x y : ℝ}
    (h : (x, y) ≠ (0, 0)) :
    soSphereTransition hM m x y = soBlockRot hM (fun _ => Complex.arg (unitCirclePow m x y)) := by
  unfold soSphereTransition soBlockRot
  congr 1; funext _; exact so2RotPow_eq_so2Rot_arg m h

lemma so2RotPow_cos_sin (m : ℤ) (t : ℝ) :
    so2RotPow m (Real.cos t) (Real.sin t) = so2Rot ((m : ℝ) * t) := by
  unfold so2RotPow so2Rot
  rw [unitCirclePow_cos_sin]
  have harg : (m : ℂ) * (t : ℂ) * I = (((m : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma soSphereTransition_cos_sin {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) (t : ℝ) :
    soSphereTransition hM m (Real.cos t) (Real.sin t) = soBlockRot hM (fun _ => (m : ℝ) * t) := by
  unfold soSphereTransition soBlockRot
  congr 1; funext _; exact so2RotPow_cos_sin m t

lemma soSphereTransition_mem_SO {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) {x y : ℝ}
    (h : (x, y) ≠ (0, 0)) :
    (soSphereTransition hM m x y)ᵀ * soSphereTransition hM m x y = 1 ∧
    (soSphereTransition hM m x y).det = 1 := by
  rw [soSphereTransition_eq_soBlockRot hM m h]
  exact ⟨soBlockRot_orth hM _, soBlockRot_det hM _⟩

lemma soSphereTransition_mul_inv {M : ℕ} (hM : 2 * 1 ≤ M) (m : ℤ) {x y : ℝ}
    (h : (x, y) ≠ (0, 0)) :
    soSphereTransition hM m x y * soSphereTransition hM (-m) x y = 1 := by
  have hneg : so2RotPow (-m) x y = (so2RotPow m x y)ᵀ := by
    ext i j
    have hst := star_unitCirclePow m h
    have hre : (unitCirclePow (-m) x y).re = (unitCirclePow m x y).re := by rw [← hst]; simp
    have him : (unitCirclePow (-m) x y).im = -(unitCirclePow m x y).im := by rw [← hst]; simp
    fin_cases i <;> fin_cases j <;> simp [so2RotPow, hre, him]
  unfold soSphereTransition
  rw [hneg, mkBlockDiag_mul, mul_one]
  have hmul : so2RotPow m x y * (so2RotPow m x y)ᵀ = 1 := by
    rw [so2RotPow_eq_so2Rot_arg m h]
    have hsq := Real.cos_sq_add_sin_sq (Complex.arg (unitCirclePow m x y))
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [so2Rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  rw [show (fun _ : Fin 1 => so2RotPow m x y * (so2RotPow m x y)ᵀ) = fun _ => 1 from
    funext fun _ => hmul, mkBlockDiag_one]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
