/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CMultiplicityOne
import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.MatrixGroupGarding

/-!
# `SL(2, ℂ)` Haar Measure Properties & Six Smooth 1-Parameter Subgroups

1. Establishes `IsLocallyFiniteMeasure`, `IsOpenPosMeasure`, and right-`SU(2)` invariance
   (`sl2Measure_map_mul_right_su2`) for the left-invariant measure `sl2Measure zero_lt_one` on
   `SL(2, ℂ)` from `MackeyIwasawaMeasure.lean`.
2. Constructs the six smooth 1-parameter subgroups `su2Rot1/2/3` (in `SU(2) ⊂ SL(2, ℂ)`) and
   `sl2cBoost1/2/3` (in `SL(2, ℂ)`), proves their additivity, smoothness, and tangent matrices
   `sl2cMatJ1/2/3`, `sl2cMatK1/2/3` in `Mat2`, verifies all 15 `𝔰𝔩(2, ℂ)` matrix bracket
   relations, and proves `SU(2)` adjoint conjugation preserves `span_ℝ {K₁, K₂, K₃}`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory MackeyPolar Filter Topology
open scoped Matrix ENNReal ContDiff MackeyPolar
noncomputable section

/-! ### Section 1: Measure Properties of `sl2Measure zero_lt_one` on `SL(2, ℂ)` -/

/-- The canonical left-`SL(2, ℂ)`-invariant, right-`SU(2)`-invariant Borel measure on `SL(2, ℂ)`. -/
def sl2cHaar : Measure SL2C := sl2Measure zero_lt_one

instance instIsMulLeftInvariantSL2CHaar : sl2cHaar.IsMulLeftInvariant :=
  isMulLeftInvariant_sl2Measure zero_lt_one

instance instIsLocallyFiniteMeasureSL2CHaar : IsLocallyFiniteMeasure sl2cHaar := ⟨fun A => by
  let p := (polarEquiv zero_lt_one).symm A
  let U : Set SL2C := polarEquiv zero_lt_one '' (Metric.ball p.1 1 ×ˢ Set.univ)
  have hU_open : IsOpen U :=
    (polarEquiv zero_lt_one).isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)
  have hA_U : A ∈ U := ⟨p, ⟨Metric.mem_ball_self one_pos, trivial⟩, (polarEquiv zero_lt_one).apply_symm_apply A⟩
  refine ⟨U, hU_open.mem_nhds hA_U, ?_⟩
  have hpre : polarEquiv zero_lt_one ⁻¹' U = Metric.ball p.1 1 ×ˢ Set.univ :=
    Set.preimage_image_eq _ (polarEquiv zero_lt_one).injective
  rw [sl2cHaar, sl2Measure, Measure.map_apply (polarEquiv zero_lt_one).continuous.measurable hU_open.measurableSet,
    hpre, Measure.prod_prod, show su2Haar Set.univ = 1 from measure_univ, mul_one]
  exact (lorentzInvMeasure_le_volume zero_lt_one _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)⟩

instance instIsOpenPosMeasureSL2CHaar : sl2cHaar.IsOpenPosMeasure := ⟨fun U hU hne => by
  obtain ⟨A, hAU⟩ := hne
  let p := (polarEquiv zero_lt_one).symm A
  have hpre_open : IsOpen (polarEquiv zero_lt_one ⁻¹' U) := hU.preimage (polarEquiv zero_lt_one).continuous
  have hp_mem : p ∈ polarEquiv zero_lt_one ⁻¹' U := by simpa [p] using hAU
  obtain ⟨V₁, V₂, hV₁, hV₂, hp₁, hp₂, hsub⟩ := isOpen_prod_iff.mp hpre_open p.1 p.2 hp_mem
  have hpos1 : (0 : ℝ≥0∞) < lorentzInvMeasure 1 V₁ := by
    rw [lorentzInvMeasure, withDensity_apply _ hV₁.measurableSet]
    refine (setLIntegral_pos_iff (continuous_invEnergyDensity zero_lt_one).measurable.ennreal_ofReal).mpr ?_
    rw [show Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity 1 x)) = Set.univ from
      Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos zero_lt_one q)).ne',
      Set.univ_inter]
    exact hV₁.measure_pos volume ⟨p.1, hp₁⟩
  have hpos2 : (0 : ℝ≥0∞) < su2Haar V₂ := hV₂.measure_pos su2Haar ⟨p.2, hp₂⟩
  rw [sl2cHaar, sl2Measure, Measure.map_apply (polarEquiv zero_lt_one).continuous.measurable hU.measurableSet]
  have hpos : (0 : ℝ≥0∞) < ((lorentzInvMeasure 1).prod su2Haar) (V₁ ×ˢ V₂) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos1.ne' hpos2.ne'
  exact (hpos.trans_le (measure_mono hsub)).ne'⟩

lemma sl2cHaar_map_mul_right_su2 (k : SU2) :
    Measure.map (· * k.1) sl2cHaar = sl2cHaar := by
  have hcomm : (fun A : SL2C => A * k.1) ∘ polarEquiv zero_lt_one =
      polarEquiv zero_lt_one ∘ Prod.map id (· * k) := funext fun ⟨q, u⟩ =>
    polarEquiv_mul_right_su2 zero_lt_one q u k
  rw [sl2cHaar, sl2Measure,
    Measure.map_map (continuous_mul_const k.1).measurable (polarEquiv zero_lt_one).continuous.measurable,
    hcomm,
    ← Measure.map_map (polarEquiv zero_lt_one).continuous.measurable
      (measurable_id.prodMap (continuous_mul_const k).measurable),
    ← Measure.map_prod_map (lorentzInvMeasure 1) su2Haar measurable_id (continuous_mul_const k).measurable,
    Measure.map_id, Measure.IsMulRightInvariant.map_mul_right_eq_self]

lemma su2_unitary (k : SU2) :
    matMul (matOfSL2C k.1) (matAdj (matOfSL2C k.1)) = matOne := by
  ext i j
  have hij := congr_fun (congr_fun k.2 i) j
  simpa [matMul, matAdj, matOfSL2C, matOne, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.one_apply] using hij

/-! ### Section 2: Six Smooth 1-Parameter Subgroups of `SL(2, ℂ)` -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma sl2c_coe_mul (A B : SL2C) :
    ((A * B : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- `SU(2)` rotation around the `x`-axis: `exp(-i (t/2) σ₁)`. -/
def su2Rot1 (t : ℝ) : SU2 :=
  ⟨⟨!![((Real.cos (t / 2) : ℝ) : ℂ), -I * ((Real.sin (t / 2) : ℝ) : ℂ);
      -I * ((Real.sin (t / 2) : ℝ) : ℂ), ((Real.cos (t / 2) : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcs := Real.cos_sq_add_sin_sq (t / 2)
    have hcsC : ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    linear_combination hcsC - ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq⟩, by
    have hcsC : ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
        Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
        ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination hcsC - ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hcsC - ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq⟩

/-- `SU(2)` rotation around the `y`-axis: `exp(-i (t/2) σ₂)`. -/
def su2Rot2 (t : ℝ) : SU2 :=
  ⟨⟨!![((Real.cos (t / 2) : ℝ) : ℂ), -((Real.sin (t / 2) : ℝ) : ℂ);
      ((Real.sin (t / 2) : ℝ) : ℂ), ((Real.cos (t / 2) : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcsC : ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
    linear_combination hcsC⟩, by
    have hcsC : ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
        Complex.star_def, map_neg, Complex.conj_ofReal, ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination hcsC
    · ring
    · ring
    · linear_combination hcsC⟩

/-- `SU(2)` rotation around the `z`-axis: `exp(-i (t/2) σ₃) = su2Torus (Circle.exp (-t/2))`. -/
def su2Rot3 (t : ℝ) : SU2 := su2Torus (Circle.exp (-(t / 2)))

/-- `SL(2, ℂ)` boost along the `x`-axis: `exp((t/2) σ₁)`. -/
def sl2cBoost1 (t : ℝ) : SL2C :=
  ⟨!![((Real.cosh (t / 2) : ℝ) : ℂ), ((Real.sinh (t / 2) : ℝ) : ℂ);
      ((Real.sinh (t / 2) : ℝ) : ℂ), ((Real.cosh (t / 2) : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcsC : ((Real.cosh (t / 2) : ℝ) : ℂ) ^ 2 - ((Real.sinh (t / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (t / 2)
    linear_combination hcsC⟩

/-- `SL(2, ℂ)` boost along the `y`-axis: `exp((t/2) σ₂)`. -/
def sl2cBoost2 (t : ℝ) : SL2C :=
  ⟨!![((Real.cosh (t / 2) : ℝ) : ℂ), -I * ((Real.sinh (t / 2) : ℝ) : ℂ);
      I * ((Real.sinh (t / 2) : ℝ) : ℂ), ((Real.cosh (t / 2) : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcsC : ((Real.cosh (t / 2) : ℝ) : ℂ) ^ 2 - ((Real.sinh (t / 2) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (t / 2)
    linear_combination hcsC + ((Real.sinh (t / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq⟩

/-- `SL(2, ℂ)` boost along the `z`-axis: `exp((t/2) σ₃) = sl2cDiagBoost (t / 2)`. -/
def sl2cBoost3 (t : ℝ) : SL2C := sl2cDiagBoost (t / 2)

lemma su2Rot1_zero : (su2Rot1 0).1 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rot1]

lemma su2Rot1_add (s t : ℝ) : (su2Rot1 (s + t)).1 = (su2Rot1 s).1 * (su2Rot1 t).1 := by
  apply Subtype.ext; rw [sl2c_coe_mul]; ext i j
  have h1 : (s + t) / 2 = s / 2 + t / 2 := by ring
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [su2Rot1, h1, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    push_cast
  · linear_combination -Complex.sin ((s : ℂ) / 2) * Complex.sin ((t : ℂ) / 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination -Complex.sin ((s : ℂ) / 2) * Complex.sin ((t : ℂ) / 2) * Complex.I_sq

lemma su2Rot2_zero : (su2Rot2 0).1 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rot2]

lemma su2Rot2_add (s t : ℝ) : (su2Rot2 (s + t)).1 = (su2Rot2 s).1 * (su2Rot2 t).1 := by
  apply Subtype.ext; rw [sl2c_coe_mul]; ext i j
  have h1 : (s + t) / 2 = s / 2 + t / 2 := by ring
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [su2Rot2, h1, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    push_cast <;> ring

lemma su2Rot3_zero : (su2Rot3 0).1 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rot3, su2Torus]

lemma su2Rot3_add (s t : ℝ) : (su2Rot3 (s + t)).1 = (su2Rot3 s).1 * (su2Rot3 t).1 := by
  apply Subtype.ext; rw [sl2c_coe_mul]; ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [su2Rot3, su2Torus, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Circle.coe_exp, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, mul_zero, zero_mul, add_zero, zero_add]
  · congr 1; push_cast; ring
  · congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

lemma sl2cBoost1_zero : sl2cBoost1 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cBoost1]

lemma sl2cBoost1_add (s t : ℝ) : sl2cBoost1 (s + t) = sl2cBoost1 s * sl2cBoost1 t := by
  apply Subtype.ext; rw [sl2c_coe_mul]; ext i j
  have h1 : (s + t) / 2 = s / 2 + t / 2 := by ring
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [sl2cBoost1, h1, Real.cosh_add, Real.sinh_add, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    push_cast <;> ring

lemma sl2cBoost2_zero : sl2cBoost2 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cBoost2]

lemma sl2cBoost2_add (s t : ℝ) : sl2cBoost2 (s + t) = sl2cBoost2 s * sl2cBoost2 t := by
  apply Subtype.ext; rw [sl2c_coe_mul]; ext i j
  have h1 : (s + t) / 2 = s / 2 + t / 2 := by ring
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [sl2cBoost2, h1, Real.cosh_add, Real.sinh_add, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    push_cast
  · linear_combination Complex.sinh ((s : ℂ) / 2) * Complex.sinh ((t : ℂ) / 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination Complex.sinh ((s : ℂ) / 2) * Complex.sinh ((t : ℂ) / 2) * Complex.I_sq

lemma sl2cBoost3_zero : sl2cBoost3 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cBoost3, sl2cDiagBoost]

lemma sl2cBoost3_add (s t : ℝ) : sl2cBoost3 (s + t) = sl2cBoost3 s * sl2cBoost3 t := by
  apply Subtype.ext; rw [sl2c_coe_mul]; ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [sl2cBoost3, sl2cDiagBoost, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, zero_add]
  · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

/-! ### Section 3: Tangent Matrices, Smoothness, 15 `𝔰𝔩(2, ℂ)` Brackets & `SU(2)` Adjoint Span -/

def sl2cMatJ1 : Mat2 := fun i j => match i, j with | 0, 1 => -(1 / 2 : ℂ) * I | 1, 0 => -(1 / 2 : ℂ) * I | _, _ => 0
def sl2cMatJ2 : Mat2 := fun i j => match i, j with | 0, 1 => -(1 / 2 : ℂ) | 1, 0 => 1 / 2 | _, _ => 0
def sl2cMatJ3 : Mat2 := fun i j => match i, j with | 0, 0 => -(1 / 2 : ℂ) * I | 1, 1 => (1 / 2 : ℂ) * I | _, _ => 0
def sl2cMatK1 : Mat2 := fun i j => match i, j with | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | _, _ => 0
def sl2cMatK2 : Mat2 := fun i j => match i, j with | 0, 1 => -(1 / 2 : ℂ) * I | 1, 0 => (1 / 2 : ℂ) * I | _, _ => 0
def sl2cMatK3 : Mat2 := fun i j => match i, j with | 0, 0 => 1 / 2 | 1, 1 => -(1 / 2 : ℂ) | _, _ => 0

private lemma contDiff_real_cosh_half : ContDiff ℝ ∞ fun t : ℝ => Real.cosh (t / 2) := by
  have heq : (fun t : ℝ => Real.cosh (t / 2)) = fun t => (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 :=
    funext fun t => Real.cosh_eq (t / 2)
  rw [heq]
  exact ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).add
    (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)).div_const 2

private lemma contDiff_real_sinh_half : ContDiff ℝ ∞ fun t : ℝ => Real.sinh (t / 2) := by
  have heq : (fun t : ℝ => Real.sinh (t / 2)) = fun t => (Real.exp (t / 2) - Real.exp (-(t / 2))) / 2 :=
    funext fun t => Real.sinh_eq (t / 2)
  rw [heq]
  exact ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).sub
    (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)).div_const 2

private lemma hasDerivAt_real_cosh_half : HasDerivAt (fun t : ℝ => Real.cosh (t / 2)) 0 0 := by
  have heq : (fun t : ℝ => Real.cosh (t / 2)) = fun t => (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 :=
    funext fun t => Real.cosh_eq (t / 2)
  rw [heq]
  have hd1 := (Real.hasDerivAt_exp (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
  have hd2 := (Real.hasDerivAt_exp (-(0 / 2))).comp 0 (((hasDerivAt_id (0 : ℝ)).div_const 2).neg)
  simpa [Real.exp_zero] using (hd1.add hd2).div_const 2

private lemma hasDerivAt_real_sinh_half : HasDerivAt (fun t : ℝ => Real.sinh (t / 2)) (1 / 2) 0 := by
  have heq : (fun t : ℝ => Real.sinh (t / 2)) = fun t => (Real.exp (t / 2) - Real.exp (-(t / 2))) / 2 :=
    funext fun t => Real.sinh_eq (t / 2)
  rw [heq]
  have hd1 := (Real.hasDerivAt_exp (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
  have hd2 := (Real.hasDerivAt_exp (-(0 / 2))).comp 0 (((hasDerivAt_id (0 : ℝ)).div_const 2).neg)
  simpa [Real.exp_zero] using (hd1.sub hd2).div_const 2

lemma su2Rot1_contDiff : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (su2Rot1 t).1 := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2))
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.div_const 2)))
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.div_const 2)))
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2))

lemma su2Rot1_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (su2Rot1 t).1) sl2cMatJ1 0 := by
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 := by
    have h := (Real.hasDerivAt_cos (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
    simpa [Function.comp_def] using h
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 := by
    have h := (Real.hasDerivAt_sin (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
    simpa [Function.comp_def] using h
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · change HasDerivAt (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hc.ofReal_comp
  · change HasDerivAt (fun t : ℝ => -I * ((Real.sin (t / 2) : ℝ) : ℂ)) (-(1 / 2 : ℂ) * I) 0
    exact (hs.ofReal_comp.const_mul (-I)).congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => -I * ((Real.sin (t / 2) : ℝ) : ℂ)) (-(1 / 2 : ℂ) * I) 0
    exact (hs.ofReal_comp.const_mul (-I)).congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hc.ofReal_comp

lemma su2Rot2_contDiff : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (su2Rot2 t).1 := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2))
  · exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.div_const 2))).neg
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.div_const 2))
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2))

lemma su2Rot2_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (su2Rot2 t).1) sl2cMatJ2 0 := by
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 := by
    have h := (Real.hasDerivAt_cos (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
    simpa [Function.comp_def] using h
  have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 := by
    have h := (Real.hasDerivAt_sin (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)
    simpa [Function.comp_def] using h
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · change HasDerivAt (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hc.ofReal_comp
  · change HasDerivAt (fun t : ℝ => -((Real.sin (t / 2) : ℝ) : ℂ)) (-(1 / 2 : ℂ)) 0
    exact hs.ofReal_comp.neg.congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => ((Real.sin (t / 2) : ℝ) : ℂ)) (1 / 2 : ℂ) 0
    exact hs.ofReal_comp.congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hc.ofReal_comp

private lemma su2Rot3_entry_11 (t : ℝ) :
    matOfSL2C (su2Rot3 t).1 1 1 = Complex.exp (((t / 2 : ℝ) : ℂ) * I) := by
  simp only [matOfSL2C, su2Rot3, su2Torus, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Circle.coe_exp, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

lemma su2Rot3_contDiff : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (su2Rot3 t).1 := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · change ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((-(t / 2) : ℝ) : ℂ) * I)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2).neg).mul contDiff_const)
  · exact contDiff_const
  · exact contDiff_const
  · have heq : (fun t : ℝ => matOfSL2C (su2Rot3 t).1 1 1) = fun t => Complex.exp (((t / 2 : ℝ) : ℂ) * I) :=
      funext su2Rot3_entry_11
    rw [heq]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul contDiff_const)

lemma su2Rot3_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (su2Rot3 t).1) sl2cMatJ3 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · change HasDerivAt (fun t : ℝ => Complex.exp (((-(t / 2) : ℝ) : ℂ) * I)) (-(1 / 2 : ℂ) * I) 0
    have h1 : HasDerivAt (fun t : ℝ => ((-(t / 2) : ℝ) : ℂ) * I) (-(1 / 2 : ℂ) * I) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).div_const 2).neg).ofReal_comp.mul_const I).congr_deriv (by push_cast; ring)
    simpa [Complex.exp_zero] using h1.cexp
  · exact hasDerivAt_const 0 (0 : ℂ)
  · exact hasDerivAt_const 0 (0 : ℂ)
  · have heq : (fun t : ℝ => matOfSL2C (su2Rot3 t).1 1 1) = fun t => Complex.exp (((t / 2 : ℝ) : ℂ) * I) :=
      funext su2Rot3_entry_11
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ) * I) ((1 / 2 : ℂ) * I) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const 2).ofReal_comp.mul_const I).congr_deriv (by push_cast; ring)
    simpa [sl2cMatJ3, Complex.exp_zero] using h1.cexp

lemma sl2cBoost1_contDiff : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (sl2cBoost1 t) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_cosh_half
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_sinh_half
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_sinh_half
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_cosh_half

lemma sl2cBoost1_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (sl2cBoost1 t)) sl2cMatK1 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun t : ℝ => ((Real.cosh (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_half.ofReal_comp
  · change HasDerivAt (fun t : ℝ => ((Real.sinh (t / 2) : ℝ) : ℂ)) (1 / 2 : ℂ) 0
    exact hasDerivAt_real_sinh_half.ofReal_comp.congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => ((Real.sinh (t / 2) : ℝ) : ℂ)) (1 / 2 : ℂ) 0
    exact hasDerivAt_real_sinh_half.ofReal_comp.congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => ((Real.cosh (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_half.ofReal_comp

lemma sl2cBoost2_contDiff : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (sl2cBoost2 t) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_cosh_half
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_real_sinh_half)
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_real_sinh_half)
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_cosh_half

lemma sl2cBoost2_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (sl2cBoost2 t)) sl2cMatK2 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · change HasDerivAt (fun t : ℝ => ((Real.cosh (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_half.ofReal_comp
  · change HasDerivAt (fun t : ℝ => -I * ((Real.sinh (t / 2) : ℝ) : ℂ)) (-(1 / 2 : ℂ) * I) 0
    exact (hasDerivAt_real_sinh_half.ofReal_comp.const_mul (-I)).congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => I * ((Real.sinh (t / 2) : ℝ) : ℂ)) ((1 / 2 : ℂ) * I) 0
    exact (hasDerivAt_real_sinh_half.ofReal_comp.const_mul I).congr_deriv (by push_cast; ring)
  · change HasDerivAt (fun t : ℝ => ((Real.cosh (t / 2) : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_half.ofReal_comp

lemma sl2cBoost3_contDiff : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (sl2cBoost3 t) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2))
  · exact contDiff_const
  · exact contDiff_const
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)

lemma sl2cBoost3_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (sl2cBoost3 t)) sl2cMatK3 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · change HasDerivAt (fun t : ℝ => ((Real.exp (t / 2) : ℝ) : ℂ)) (1 / 2 : ℂ) 0
    have h1 := ((Real.hasDerivAt_exp (0 / 2)).comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp
    exact h1.congr_deriv (by norm_num)
  · exact hasDerivAt_const 0 (0 : ℂ)
  · exact hasDerivAt_const 0 (0 : ℂ)
  · change HasDerivAt (fun t : ℝ => ((Real.exp (-(t / 2)) : ℝ) : ℂ)) (-(1 / 2 : ℂ)) 0
    have h1 := ((Real.hasDerivAt_exp (-(0 / 2))).comp 0 (((hasDerivAt_id (0 : ℝ)).div_const 2).neg)).ofReal_comp
    exact h1.congr_deriv (by norm_num)

/-- All 15 exact `𝔰𝔩(2, ℂ)` matrix commutators for `sl2cMatJ1/2/3`, `sl2cMatK1/2/3`. -/
lemma sl2c_matComm_relations :
    matComm sl2cMatJ1 sl2cMatJ2 = sl2cMatJ3 ∧ matComm sl2cMatJ2 sl2cMatJ3 = sl2cMatJ1 ∧
    matComm sl2cMatJ3 sl2cMatJ1 = sl2cMatJ2 ∧
    matComm sl2cMatJ1 sl2cMatK1 = 0 ∧ matComm sl2cMatJ2 sl2cMatK2 = 0 ∧ matComm sl2cMatJ3 sl2cMatK3 = 0 ∧
    matComm sl2cMatJ1 sl2cMatK2 = sl2cMatK3 ∧ matComm sl2cMatJ2 sl2cMatK1 = (-1 : ℝ) • sl2cMatK3 ∧
    matComm sl2cMatJ2 sl2cMatK3 = sl2cMatK1 ∧ matComm sl2cMatJ3 sl2cMatK2 = (-1 : ℝ) • sl2cMatK1 ∧
    matComm sl2cMatJ3 sl2cMatK1 = sl2cMatK2 ∧ matComm sl2cMatJ1 sl2cMatK3 = (-1 : ℝ) • sl2cMatK2 ∧
    matComm sl2cMatK1 sl2cMatK2 = (-1 : ℝ) • sl2cMatJ3 ∧
    matComm sl2cMatK2 sl2cMatK3 = (-1 : ℝ) • sl2cMatJ1 ∧
    matComm sl2cMatK3 sl2cMatK1 = (-1 : ℝ) • sl2cMatJ2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [matComm, matMul, sl2cMatJ1, sl2cMatJ2, sl2cMatJ3, sl2cMatK1, sl2cMatK2, sl2cMatK3] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num)

/-- Any traceless Hermitian `2 × 2` matrix is a real linear combination of `K₁, K₂, K₃`. -/
lemma traceless_hermitian_mat2_decomp (M : Mat2)
    (hherm : matAdj M = M) (htr : M 0 0 + M 1 1 = 0) :
    M = (2 * (M 0 1).re) • sl2cMatK1 + (2 * (M 1 0).im) • sl2cMatK2 + (2 * (M 0 0).re) • sl2cMatK3 := by
  have h00_im : (M 0 0).im = 0 := by
    have := congr_arg Complex.im (congr_fun (congr_fun hherm 0) 0)
    simp [matAdj] at this; linarith
  have h10_eq : M 1 0 = star (M 0 1) := (congr_fun (congr_fun hherm 1) 0).symm
  have h11_eq : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [sl2cMatK1, sl2cMatK2, sl2cMatK3, Complex.real_smul, h00_im, h10_eq, h11_eq] <;> ring

/-- Conjugating any boost generator `Y ∈ {K₁, K₂, K₃}` by `k ∈ SU(2)` stays in `span_ℝ {K₁, K₂, K₃}`. -/
lemma su2_conj_boost_decomp (k : SU2) (Y : Mat2) (hYh : matAdj Y = Y) (hYt : Y 0 0 + Y 1 1 = 0) :
    let M := matMul (matMul (matOfSL2C k.1) Y) (matAdj (matOfSL2C k.1))
    M = (2 * (M 0 1).re) • sl2cMatK1 + (2 * (M 1 0).im) • sl2cMatK2 + (2 * (M 0 0).re) • sl2cMatK3 := by
  let M := matMul (matMul (matOfSL2C k.1) Y) (matAdj (matOfSL2C k.1))
  refine traceless_hermitian_mat2_decomp M ?_ ?_
  · ext i j
    have h00 := congr_fun (congr_fun hYh 0) 0; have h01 := congr_fun (congr_fun hYh 0) 1
    have h10 := congr_fun (congr_fun hYh 1) 0; have h11 := congr_fun (congr_fun hYh 1) 1
    simp only [M, matAdj, matMul, star_add, star_mul', star_star] at h00 h01 h10 h11 ⊢
    rw [h00, h01, h10, h11]; ring
  · let K := Matrix.of (matOfSL2C k.1); let YM := Matrix.of Y
    have htr_M : M 0 0 + M 1 1 = (K * YM * Kᴴ).trace := by
      simp [M, K, YM, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        matMul, matAdj, Fin.sum_univ_two]
    have hK' : Kᴴ * K = 1 := mul_eq_one_comm.mp k.2
    rw [htr_M, Matrix.trace_mul_cycle, hK', Matrix.one_mul]
    simpa [YM, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hYt

/-- Every element of `SU(2)` admits a `Z-Y-Z` Euler-angle factorization
`k = su2Rot3 α * su2Rot2 β * su2Rot3 γ`. -/
lemma su2_exists_ZYZ (k : SU2) :
    ∃ α β γ : ℝ, k.1 = (su2Rot3 α).1 * (su2Rot2 β).1 * (su2Rot3 γ).1 := by
  let a : ℂ := k.1.1 0 0
  let b : ℂ := k.1.1 1 0
  have hunit : k.1.1ᴴ * k.1.1 = 1 := mul_eq_one_comm.mp k.2
  have hnorm_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h00 := congr_fun (congr_fun hunit 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
    have hre := congr_arg Complex.re h00
    simp only [Complex.add_re, Complex.star_def, Complex.conj_mul', Complex.one_re,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hb_eq : ‖b‖ = Real.sqrt (1 - ‖a‖ ^ 2) := by
    rw [show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg b)]
  have hk_11 : k.1.1 1 1 = star a := by
    have hinv : k.1.1⁻¹ = k.1.1ᴴ := Matrix.inv_eq_right_inv k.2
    have h11 := congr_fun (congr_fun hinv 0) 0
    rw [Matrix.inv_def, k.1.2, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two] at h11
    simpa [a, Matrix.conjTranspose_apply] using h11
  have hk_01 : k.1.1 0 1 = -star b := by
    have hinv : k.1.1⁻¹ = k.1.1ᴴ := Matrix.inv_eq_right_inv k.2
    have h01 := congr_fun (congr_fun hinv 0) 1
    rw [Matrix.inv_def, k.1.2, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.conjTranspose_apply] at h01
    exact neg_eq_iff_eq_neg.mp h01
  refine ⟨-a.arg + b.arg, 2 * Real.arccos ‖a‖, -a.arg - b.arg, ?_⟩
  have hcos : Real.cos (2 * Real.arccos ‖a‖ / 2) = ‖a‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos (by linarith [norm_nonneg a]) ha_le]
  have hsin : Real.sin (2 * Real.arccos ‖a‖ / 2) = ‖b‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos, hb_eq]
  apply Subtype.ext; rw [sl2c_coe_mul, sl2c_coe_mul]; ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      su2Rot3, su2Rot2, su2Torus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hcos, hsin, Circle.coe_exp, Complex.star_def,
      mul_zero, zero_mul, add_zero, zero_add]
  · calc k.1.1 0 0 = ↑‖a‖ * Complex.exp (↑a.arg * I) := (Complex.norm_mul_exp_arg_mul_I a).symm
      _ = _ := by
        have he : Complex.exp (↑(-((-a.arg + b.arg) / 2)) * I) *
            Complex.exp (↑(-((-a.arg - b.arg) / 2)) * I) = Complex.exp (↑a.arg * I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination -(↑‖a‖ : ℂ) * he
  · rw [hk_01, Complex.star_def]
    calc -starRingEnd ℂ b = -starRingEnd ℂ (↑‖b‖ * Complex.exp (↑b.arg * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = -(↑‖b‖ * Complex.exp (-(↑b.arg * I))) := by
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      _ = _ := by
          rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
          have he : Complex.exp (↑(-((-a.arg + b.arg) / 2)) * I) *
              Complex.exp (↑(-((-a.arg - b.arg) / 2)) * -I) = Complex.exp (-(↑b.arg * I)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          linear_combination (↑‖b‖ : ℂ) * he
  · calc k.1.1 1 0 = ↑‖b‖ * Complex.exp (↑b.arg * I) := (Complex.norm_mul_exp_arg_mul_I b).symm
      _ = _ := by
          rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
          have he : Complex.exp (↑(-((-a.arg + b.arg) / 2)) * -I) *
              Complex.exp (↑(-((-a.arg - b.arg) / 2)) * I) = Complex.exp (↑b.arg * I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          linear_combination -(↑‖b‖ : ℂ) * he
  · rw [hk_11, Complex.star_def]
    calc starRingEnd ℂ a = starRingEnd ℂ (↑‖a‖ * Complex.exp (↑a.arg * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = ↑‖a‖ * Complex.exp (-(↑a.arg * I)) := by
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      _ = _ := by
          rw [← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
            Complex.conj_ofReal, Complex.conj_ofReal]
          have he : Complex.exp (↑(-((-a.arg + b.arg) / 2)) * -I) *
              Complex.exp (↑(-((-a.arg - b.arg) / 2)) * -I) = Complex.exp (-(↑a.arg * I)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          linear_combination -(↑‖a‖ : ℂ) * he

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
