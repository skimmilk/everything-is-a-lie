/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyMassive
import EverythingIsALie.Spacetime.Wigner.MackeyMassless

/-!
# Universal Lorentz Absolute Continuity and Reverse Cyclic Absolute Continuity

1. **Universal Lorentz Absolute Continuity (`pvm_spectralMeasure_ac_massive`,
   `pvm_spectralMeasure_ac_massless`):** For any complex Hilbert space `H`, any strongly continuous
   unitary Poincaré representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`, and any
   `P : CovariantMomentumPVM U` concentrated on the massive (`p² = m², p₀ > 0`) or future massless
   (`p² = 0, p₀ > 0`) orbit, every vector's spectral measure `P.toMomentumPVM.spectralMeasure ψ`
   is absolutely continuous with respect to the Lorentz-invariant orbit measure (arbitrary
   multiplicity).
2. **PVM-Cyclic Vectors & Reverse Absolute Continuity (`IsPVMCyclic`,
   `orbitMeasure_ac_of_cyclic_massive`, `orbitMeasure_ac_of_cyclic_massless`):** In any nontrivial
   strongly continuous covariant system concentrated on the massive or future massless orbit with a
   PVM-cyclic vector `ψ₀`, the orbit measure is also absolutely continuous with respect to
   `P.toMomentumPVM.spectralMeasure ψ₀`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Universal Lorentz Absolute Continuity -/

private lemma momentum_from_pauliMat (q : Momentum) :
    q = ![((pauliMat q 0 0).re + (pauliMat q 1 1).re) / 2,
          ((pauliMat q 0 1).re + (pauliMat q 1 0).re) / 2,
          ((pauliMat q 1 0).im - (pauliMat q 0 1).im) / 2,
          ((pauliMat q 0 0).re - (pauliMat q 1 1).re) / 2] := by
  ext μ; fin_cases μ <;> simp [pauliMat]

private lemma continuous_sl2Act_uncurry : Continuous fun p : SL2C × Momentum => sl2Act p.1 p.2 := by
  have hM : Continuous fun p : SL2C × Momentum => p.1.1 * pauliMat p.2 * p.1.1ᴴ := by
    have hA : Continuous fun p : SL2C × Momentum => p.1.1 := continuous_subtype_val.comp continuous_fst
    have hP : Continuous fun p : SL2C × Momentum => pauliMat p.2 := continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;> simp only [pauliMat, Matrix.of_apply, Matrix.cons_val'] <;> fun_prop
    have hH : Continuous fun p : SL2C × Momentum => p.1.1ᴴ := continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hA))
    exact (hA.mul hP).mul hH
  have hE (i j : Fin 2) : Continuous fun p : SL2C × Momentum => pauliMat (sl2Act p.1 p.2) i j := by
    simp_rw [pauliMat_sl2Act]; exact (continuous_apply j).comp ((continuous_apply i).comp hM)
  refine continuous_pi fun μ => ?_
  have hq : (fun p : SL2C × Momentum => sl2Act p.1 p.2 μ) = fun p =>
      (![((pauliMat (sl2Act p.1 p.2) 0 0).re + (pauliMat (sl2Act p.1 p.2) 1 1).re) / 2,
         ((pauliMat (sl2Act p.1 p.2) 0 1).re + (pauliMat (sl2Act p.1 p.2) 1 0).re) / 2,
         ((pauliMat (sl2Act p.1 p.2) 1 0).im - (pauliMat (sl2Act p.1 p.2) 0 1).im) / 2,
         ((pauliMat (sl2Act p.1 p.2) 0 0).re - (pauliMat (sl2Act p.1 p.2) 1 1).re) / 2] : Momentum) μ :=
    funext fun p => congr_fun (momentum_from_pauliMat (sl2Act p.1 p.2)) μ
  rw [hq]; fin_cases μ
  · exact ((Complex.continuous_re.comp (hE 0 0)).add (Complex.continuous_re.comp (hE 1 1))).div_const 2
  · exact ((Complex.continuous_re.comp (hE 0 1)).add (Complex.continuous_re.comp (hE 1 0))).div_const 2
  · exact ((Complex.continuous_im.comp (hE 1 0)).sub (Complex.continuous_im.comp (hE 0 1))).div_const 2
  · exact ((Complex.continuous_re.comp (hE 0 0)).sub (Complex.continuous_re.comp (hE 1 1))).div_const 2

private lemma continuous_bMat : Continuous bMat :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val'] <;> fun_prop) _

private lemma bMul_right_null_iff (y : Fin 3 → ℝ) {s : Set (Fin 3 → ℝ)} (hs : MeasurableSet s) :
    (volume : Measure (Fin 3 → ℝ)) ((fun b => bMul (-b) y) ⁻¹' s) = 0 ↔ volume s = 0 := by
  have hbm : MeasurableSet ((fun x => bMul x y) ⁻¹' s) :=
    (continuous_bMul.comp (continuous_id.prodMk continuous_const)).measurable hs
  have hneg : (volume : Measure (Fin 3 → ℝ)) ((fun b => bMul (-b) y) ⁻¹' s) =
      volume ((fun x => bMul x y) ⁻¹' s) :=
    (Measure.measurePreserving_neg (volume : Measure (Fin 3 → ℝ))).measure_preimage hbm.nullMeasurableSet
  rw [hneg]
  let J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    !![1, 0, 0; -Real.exp (-x 0) * y 1, Real.exp (y 0), 0; -Real.exp (-x 0) * y 2, 0, Real.exp (y 0)]
  have hderiv (x : Fin 3 → ℝ) : HasFDerivAt (fun t => bMul t y) (Matrix.toLin' (J x)).toContinuousLinearMap x := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)
    let L := (Matrix.toLin' (J x)).toContinuousLinearMap
    refine ((hasFDerivAt_pi (φ' := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L)).mpr fun i => ?_).congr_fderiv (by ext v i; rfl)
    fin_cases i
    · have h0 := (p0.hasFDerivAt (x := x)).add_const (y 0)
      have heq : p0 = p0.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      change HasFDerivAt (fun t : Fin 3 → ℝ => t 0 + y 0) (p0.comp L) x; rwa [← heq]
    · have h1 := ((p1.hasFDerivAt (x := x)).mul_const (Real.exp (y 0))).add (((Real.hasDerivAt_exp (-x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)).neg).mul_const (y 1))
      have heq : Real.exp (y 0) • p1 + y 1 • ((Real.exp (-x 0)) • (-p0)) = p1.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => t 1 * Real.exp (y 0) + Real.exp (-t 0) * y 1) (p1.comp L) x; rwa [← heq]
    · have h2 := ((p2.hasFDerivAt (x := x)).mul_const (Real.exp (y 0))).add (((Real.hasDerivAt_exp (-x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)).neg).mul_const (y 2))
      have heq : Real.exp (y 0) • p2 + y 2 • ((Real.exp (-x 0)) • (-p0)) = p2.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => t 2 * Real.exp (y 0) + Real.exp (-t 0) * y 2) (p2.comp L) x; rwa [← heq]
  have hdet (x : Fin 3 → ℝ) : 0 < (J x).det := by rw [Matrix.det_fin_three]; simp [J]
  have hdet_m : Measurable fun x => (J x).det := by
    rw [show (fun x => (J x).det) = fun _ => Real.exp (y 0) * Real.exp (y 0) from funext fun x => by rw [Matrix.det_fin_three]; simp [J]]
    exact measurable_const
  have himg := volume_image_eq_zero_iff_of_det_pos (bMul_right_bijective y).1 hderiv hdet_m hdet hbm
  rw [Set.image_preimage_eq s (bMul_right_bijective y).2] at himg
  exact himg.symm

private lemma poincareRot_one_eq_one : poincareRot 1 = 1 := rfl

private lemma continuous_bMat_inv_sl2Act :
    Continuous fun bp : (Fin 3 → ℝ) × Momentum => sl2Act (bMat bp.1)⁻¹ bp.2 := by
  have h1 : Continuous fun bp : (Fin 3 → ℝ) × Momentum => (bMat (-bp.1), bp.2) :=
    (continuous_bMat.comp (continuous_neg.comp continuous_fst)).prodMk continuous_snd
  exact (Continuous.comp continuous_sl2Act_uncurry h1).congr fun bp => by simp only [Function.comp_apply, bMat_inv]

private lemma bSlice_tonelli
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : MomentumPVM H) {S : Set Momentum} (hS : MeasurableSet S) (ψ : H) :
    ∫⁻ b : Fin 3 → ℝ, P.spectralMeasure ψ (sl2Act (bMat b) '' S) ∂volume =
      ∫⁻ p : Momentum, (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} ∂(P.spectralMeasure ψ) := by
  let μψ := P.spectralMeasure ψ
  let f : (Fin 3 → ℝ) → Momentum → ℝ≥0∞ := fun b p => S.indicator (1 : Momentum → ℝ≥0∞) (sl2Act (bMat b)⁻¹ p)
  have hf_m : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hS : Measurable (S.indicator (1 : Momentum → ℝ≥0∞))).comp continuous_bMat_inv_sl2Act.measurable
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure (Fin 3 → ℝ))) (ν := μψ) hf_m.aemeasurable
  have hlhs (b : Fin 3 → ℝ) : ∫⁻ p, f b p ∂μψ = μψ (sl2Act (bMat b) '' S) := by
    have hpre : (fun p => f b p) = (sl2Act (bMat b) '' S).indicator (1 : Momentum → ℝ≥0∞) := funext fun p => by
      have hiff : sl2Act (bMat b)⁻¹ p ∈ S ↔ p ∈ sl2Act (bMat b) '' S := by rw [sl2Act_image_eq_preimage]; rfl
      by_cases hp : p ∈ sl2Act (bMat b) '' S
      · simp only [f, Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mpr hp)]; rfl
      · simp only [f, Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mp hp)]
    rw [hpre, lintegral_indicator_one (measurableSet_sl2Act_image (bMat b) hS)]
  have hrhs (p : Momentum) : ∫⁻ b, f b p ∂volume = (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} := by
    have hpre : (fun b => f b p) = ({b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S}).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) :=
      funext fun b => by by_cases hb : sl2Act (bMat b)⁻¹ p ∈ S <;> simp [f, Set.indicator, hb]
    have hsm : MeasurableSet {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} :=
      (continuous_bMat_inv_sl2Act.comp (continuous_id.prodMk continuous_const)).measurable hS
    rw [hpre, lintegral_indicator_one hsm]
  simp_rw [hlhs, hrhs] at hswap; exact hswap

private lemma pvm_spectralMeasure_null_of_bSlice_null
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {S : Set Momentum} (hS : MeasurableSet S) (ψ : H)
    (hslice : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ),
      (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} = 0) :
    P.toMomentumPVM.spectralMeasure ψ S = 0 := by
  have hton := bSlice_tonelli P.toMomentumPVM hS ψ
  have hrhs : ∫⁻ p, (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} ∂(P.toMomentumPVM.spectralMeasure ψ) = 0 :=
    (lintegral_congr_ae hslice).trans lintegral_zero
  have hlhs_eq (b : Fin 3 → ℝ) : P.toMomentumPVM.spectralMeasure ψ (sl2Act (bMat b) '' S) =
      ENNReal.ofReal (‖P.E S (U (poincareRot (bMat b)⁻¹) ψ)‖ ^ 2) := by
    rw [P.toMomentumPVM.spectralMeasure_apply ψ (measurableSet_sl2Act_image (bMat b) hS)]
    have hcov := congr_arg (fun L : H →L[ℂ] H => L ψ) (P.covariant (bMat b) hS)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcov
    rw [← hcov, (U (poincareRot (bMat b))).norm_map]
  simp_rw [hlhs_eq] at hton
  have hcont_g : Continuous fun b : Fin 3 → ℝ => ‖P.E S (U (poincareRot (bMat b)⁻¹) ψ)‖ ^ 2 := by
    have h1 : Continuous fun b : Fin 3 → ℝ => U (poincareRot (bMat (-b))) ψ :=
      (hU_cont ψ).comp (continuous_bMat.comp continuous_neg)
    have h2 : Continuous fun b : Fin 3 → ℝ => U (poincareRot (bMat b)⁻¹) ψ := by simpa only [bMat_inv] using h1
    exact (((P.E S).continuous.comp h2).norm).pow 2
  have hae0 : ∀ᵐ b ∂(volume : Measure (Fin 3 → ℝ)), ‖P.E S (U (poincareRot (bMat b)⁻¹) ψ)‖ ^ 2 = 0 :=
    ((lintegral_eq_zero_iff hcont_g.measurable.ennreal_ofReal).mp (hton.trans hrhs)).mono fun b hb =>
      le_antisymm (ENNReal.ofReal_eq_zero.mp hb) (sq_nonneg _)
  have hat0 := eq_const_of_ae_eq_of_continuousAt hcont_g.continuousAt hae0 fun U hUo h0U => hUo.measure_pos volume ⟨0, h0U⟩
  rw [bMat_zero, inv_one, poincareRot_one_eq_one, map_one] at hat0
  rw [P.toMomentumPVM.spectralMeasure_apply ψ hS]; change ENNReal.ofReal (‖P.E S ((1 : H →ₗᵢ[ℂ] H) ψ)‖ ^ 2) = 0
  rw [hat0, ENNReal.ofReal_zero]

private def massiveBChart' (m : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![m * Real.exp (x 0) * x 1, m * Real.exp (x 0) * x 2, (m / 2) * (Real.exp (2 * x 0) - x 1 ^ 2 - x 2 ^ 2 - Real.exp (-2 * x 0))]
private def massiveBInv' (m : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := Real.sqrt ((massShellEnergy m q + q 2) / m); ![Real.log s, q 0 / (m * s), q 1 / (m * s)]
private lemma massShellEnergy_add_q2_pos' {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < massShellEnergy m q + q 2 := by
  have hsq : q 2 ^ 2 < massShellEnergy m q ^ 2 := by rw [massShellEnergy, Real.sq_sqrt (massShellEnergy_sq_arg_pos hm q).le, Fin.sum_univ_three]; nlinarith [sq_pos_of_pos hm, sq_nonneg (q 0), sq_nonneg (q 1)]
  nlinarith [massShellEnergy_pos hm q]
private lemma massShellEnergy_massiveBChart' {m : ℝ} (hm : 0 < m) (x : Fin 3 → ℝ) :
    massShellEnergy m (massiveBChart' m x) = (m / 2) * (Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2 + Real.exp (-2 * x 0)) := by
  unfold massShellEnergy; rw [Fin.sum_univ_three]
  have h1 : Real.exp (2 * x 0) * Real.exp (-2 * x 0) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : m ^ 2 + (massiveBChart' m x 0 ^ 2 + massiveBChart' m x 1 ^ 2 + massiveBChart' m x 2 ^ 2) =
      ((m / 2) * (Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2 + Real.exp (-2 * x 0))) ^ 2 := by
    simp only [massiveBChart', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linear_combination (m ^ 2 * x 1 ^ 2 + m ^ 2 * x 2 ^ 2) * h2 - m ^ 2 * h1
  rw [hsq, Real.sqrt_sq (by positivity)]
private lemma sl2Act_bMat_massiveRep' {m : ℝ} (hm : 0 < m) (x : Fin 3 → ℝ) :
    sl2Act (bMat x) (massiveRep m) = (massShellChart hm (massiveBChart' m x)).1 := by
  apply pauliMat_injective; rw [pauliMat_sl2Act]
  have hrep : pauliMat (massiveRep m) = (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, massiveRep]
  rw [hrep, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hE := massShellEnergy_massiveBChart' hm x
  have h0 : (massShellChart hm (massiveBChart' m x)).1 0 = massShellEnergy m (massiveBChart' m x) := massShellChart_zero hm _
  have h1 : (massShellChart hm (massiveBChart' m x)).1 1 = massiveBChart' m x 0 := massShellChart_succ hm _ 0
  have h2 : (massShellChart hm (massiveBChart' m x)).1 2 = massiveBChart' m x 1 := massShellChart_succ hm _ 1
  have h3 : (massShellChart hm (massiveBChart' m x)).1 3 = massiveBChart' m x 2 := massShellChart_succ hm _ 2
  have hexp2 : (Real.exp (x 0) : ℂ) * (Real.exp (x 0) : ℂ) = (Real.exp (2 * x 0) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hexpn2 : (Real.exp (-x 0) : ℂ) * (Real.exp (-x 0) : ℂ) = (Real.exp (-2 * x 0) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, pauliMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [h0, h3, hE]; simp only [bMat, massiveBChart', Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, Complex.conj_ofReal]; rw [hexp2]; push_cast; ring
  · rw [h1, h2]; simp [bMat, massiveBChart', Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
  · rw [h1, h2]; simp only [bMat, massiveBChart', Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, map_zero]; push_cast; ring
  · rw [h0, h3, hE]; simp only [bMat, massiveBChart', Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; rw [hexpn2]; push_cast; linear_combination -(m : ℂ) * (x 2 : ℂ) ^ 2 * Complex.I_sq
private lemma massiveBInv'_massiveBChart' {m : ℝ} (hm : 0 < m) (x : Fin 3 → ℝ) : massiveBInv' m (massiveBChart' m x) = x := by
  have hs : Real.sqrt ((massShellEnergy m (massiveBChart' m x) + massiveBChart' m x 2) / m) = Real.exp (x 0) := by
    have hnum : (massShellEnergy m (massiveBChart' m x) + massiveBChart' m x 2) / m = Real.exp (x 0) ^ 2 := by
      rw [massShellEnergy_massiveBChart' hm x, show Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) by rw [sq, ← Real.exp_add]; congr 1; ring]
      simp only [massiveBChart', Matrix.cons_val]; field_simp [hm.ne']; ring
    rw [hnum, Real.sqrt_sq (Real.exp_pos _).le]
  ext i; fin_cases i
  · change Real.log (Real.sqrt ((massShellEnergy m (massiveBChart' m x) + massiveBChart' m x 2) / m)) = x 0; rw [hs, Real.log_exp]
  · change massiveBChart' m x 0 / (m * Real.sqrt ((massShellEnergy m (massiveBChart' m x) + massiveBChart' m x 2) / m)) = x 1; rw [hs]; simp only [massiveBChart', Matrix.cons_val_zero]; field_simp [hm.ne', Real.exp_ne_zero]
  · change massiveBChart' m x 1 / (m * Real.sqrt ((massShellEnergy m (massiveBChart' m x) + massiveBChart' m x 2) / m)) = x 2; rw [hs]; simp only [massiveBChart', Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hm.ne', Real.exp_ne_zero]
private lemma massiveBChart'_massiveBInv' {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : massiveBChart' m (massiveBInv' m q) = q := by
  set s := Real.sqrt ((massShellEnergy m q + q 2) / m)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (massShellEnergy_add_q2_pos' hm q) hm)
  have hs_sq : s ^ 2 = (massShellEnergy m q + q 2) / m := Real.sq_sqrt (div_pos (massShellEnergy_add_q2_pos' hm q) hm).le
  have hexp1 : Real.exp (Real.log s) = s := Real.exp_log hs_pos
  have hexp2 : Real.exp (2 * Real.log s) = s ^ 2 := by rw [show 2 * Real.log s = Real.log s + Real.log s by ring, Real.exp_add, hexp1, sq]
  have hexpn2 : Real.exp (-2 * Real.log s) = (s ^ 2)⁻¹ := by rw [show -2 * Real.log s = -(2 * Real.log s) by ring, Real.exp_neg, hexp2]
  have hEsq : massShellEnergy m q ^ 2 = m ^ 2 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by rw [massShellEnergy, Real.sq_sqrt (massShellEnergy_sq_arg_pos hm q).le, Fin.sum_univ_three]; ring
  ext i; fin_cases i
  · change m * Real.exp (Real.log s) * (q 0 / (m * s)) = q 0; rw [hexp1]; field_simp [hm.ne', hs_pos.ne']
  · change m * Real.exp (Real.log s) * (q 1 / (m * s)) = q 1; rw [hexp1]; field_simp [hm.ne', hs_pos.ne']
  · change m / 2 * (Real.exp (2 * Real.log s) - (q 0 / (m * s)) ^ 2 - (q 1 / (m * s)) ^ 2 - Real.exp (-2 * Real.log s)) = q 2
    rw [hexp2, hexpn2, div_pow, div_pow, mul_pow, hs_sq]; field_simp [hm.ne', (massShellEnergy_add_q2_pos' hm q).ne']; linear_combination hEsq

private lemma massiveBChart'_null_iff {m : ℝ} (hm : 0 < m) {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) :
    lorentzInvMeasure m t = 0 ↔ volume (massiveBChart' m ⁻¹' t) = 0 := by
  have hl_iff : lorentzInvMeasure m t = 0 ↔ volume t = 0 := by
    rw [lorentzInvMeasure, withDensity_apply _ ht]
    exact ⟨fun h0 => measure_mono_null (fun q hqt => show ¬(q ∈ t → ENNReal.ofReal (invEnergyDensity m q) = 0) from fun hf => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne' (hf hqt))
      ((ae_restrict_iff' ht).mp ((lintegral_eq_zero_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mp h0)), fun h0 => by rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]⟩
  have hbij : Function.Bijective (massiveBChart' m) := Function.bijective_iff_has_inverse.mpr ⟨massiveBInv' m, massiveBInv'_massiveBChart' hm, massiveBChart'_massiveBInv' hm⟩
  have hcont : Continuous (massiveBChart' m) := continuous_pi fun i => by fin_cases i <;> dsimp [massiveBChart'] <;> fun_prop
  let J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    !![m * Real.exp (x 0) * x 1, m * Real.exp (x 0), 0; m * Real.exp (x 0) * x 2, 0, m * Real.exp (x 0); m * (Real.exp (2 * x 0) + Real.exp (-2 * x 0)), -m * x 1, -m * x 2]
  have hderiv (x : Fin 3 → ℝ) : HasFDerivAt (massiveBChart' m) (Matrix.toLin' (J x)).toContinuousLinearMap x := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)
    let L := (Matrix.toLin' (J x)).toContinuousLinearMap
    refine ((hasFDerivAt_pi (φ' := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L)).mpr fun i => ?_).congr_fderiv (by ext v i; rfl)
    fin_cases i
    · have h0 := (((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x))).const_mul m).mul (p1.hasFDerivAt (x := x))
      have heq : (m * Real.exp (x 0)) • p1 + x 1 • (m • (Real.exp (x 0) • p0)) = p0.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => m * Real.exp (t 0) * t 1) (p0.comp L) x; rwa [← heq]
    · have h1 := (((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x))).const_mul m).mul (p2.hasFDerivAt (x := x))
      have heq : (m * Real.exp (x 0)) • p2 + x 2 • (m • (Real.exp (x 0) • p0)) = p1.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => m * Real.exp (t 0) * t 2) (p1.comp L) x; rwa [← heq]
    · have he1 := (Real.hasDerivAt_exp (2 * x 0)).comp_hasFDerivAt x ((p0.hasFDerivAt (x := x)).const_mul 2)
      have he2 := (Real.hasDerivAt_exp (-2 * x 0)).comp_hasFDerivAt x ((p0.hasFDerivAt (x := x)).const_mul (-2))
      have h2 := (((he1.sub ((p1.hasFDerivAt (x := x)).pow 2)).sub ((p2.hasFDerivAt (x := x)).pow 2)).sub he2).const_mul (m / 2)
      have heq : (m / 2) • ((((Real.exp (2 * x 0) • ((2 : ℝ) • p0)) - ((2 : ℕ) • x 1 ^ (2 - 1)) • p1) - ((2 : ℕ) • x 2 ^ (2 - 1)) • p2) - (Real.exp (-2 * x 0) • ((-2 : ℝ) • p0))) = p2.comp L :=
        ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => (m / 2) * (Real.exp (2 * t 0) - t 1 ^ 2 - t 2 ^ 2 - Real.exp (-2 * t 0))) (p2.comp L) x; rwa [← heq]
  have hdet_eq (x : Fin 3 → ℝ) : (J x).det = m ^ 3 * Real.exp (x 0) ^ 2 * (Real.exp (2 * x 0) + Real.exp (-2 * x 0) + x 1 ^ 2 + x 2 ^ 2) := by rw [Matrix.det_fin_three]; simp [J]; ring
  have himg := volume_image_eq_zero_iff_of_det_pos hbij.1 hderiv (by simp_rw [hdet_eq]; fun_prop) (fun x => by rw [hdet_eq]; positivity) (hcont.measurable ht)
  rw [Set.image_preimage_eq t hbij.2] at himg
  exact hl_iff.trans himg

lemma continuous_massShellChart_val {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 :=
  continuous_pi fun μ => by
    fin_cases μ
    · change Continuous fun q => (massShellChart hm q).1 0; simpa only [massShellChart_zero] using continuous_massShellEnergy m
    · change Continuous fun q => (massShellChart hm q).1 (0 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (0 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (1 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (1 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (2 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (2 : Fin 3)

lemma massShellChart_spatial_eq {m : ℝ} (hm : 0 < m) {p : Momentum} (hp : p ∈ momentumOrbit (massiveRep m)) :
    (massShellChart hm (fun i : Fin 3 => p i.succ)).1 = p := by
  have hhp : minkNormSq p = m ^ 2 ∧ 0 < p 0 := by rwa [momentumOrbit_massiveRep_pos hm] at hp
  have hE : massShellEnergy m (fun i : Fin 3 => p i.succ) = p 0 := by
    have hsq : m ^ 2 + ∑ i : Fin 3, (p i.succ) ^ 2 = p 0 ^ 2 := by
      rw [Fin.sum_univ_three]; have h := hhp.1; rw [minkNormSq_eq] at h
      have h1 : (0 : Fin 3).succ = 1 := rfl; have h2 : (1 : Fin 3).succ = 2 := rfl; have h3 : (2 : Fin 3).succ = 3 := rfl
      rw [h1, h2, h3]; linarith
    rw [massShellEnergy, hsq, Real.sqrt_sq hhp.2.le]
  ext μ; fin_cases μ
  · exact (massShellChart_zero hm _).trans hE
  · exact massShellChart_succ hm _ 0
  · exact massShellChart_succ hm _ 1
  · exact massShellChart_succ hm _ 2

lemma massive_bSlice_null_iff {m : ℝ} (hm : 0 < m) {S : Set Momentum} (hS : MeasurableSet S)
    {p : Momentum} (hp : p ∈ momentumOrbit (massiveRep m)) :
    (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} = 0 ↔
      Measure.map (fun q => (massShellChart hm q).1) (lorentzInvMeasure m) S = 0 := by
  let q₀ : Fin 3 → ℝ := fun i => p i.succ
  have hp_eq : p = (massShellChart hm q₀).1 := (massShellChart_spatial_eq hm hp).symm
  let y := massiveBInv' m q₀
  have hp_b : p = sl2Act (bMat y) (massiveRep m) := by rw [sl2Act_bMat_massiveRep' hm y, massiveBChart'_massiveBInv' hm, ← hp_eq]
  have hset : {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} =
      (fun b => bMul (-b) y) ⁻¹' (massiveBChart' m ⁻¹' ((fun q => (massShellChart hm q).1) ⁻¹' S)) := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hp_b, bMat_inv, ← sl2Act_mul, ← bMat_mul, sl2Act_bMat_massiveRep' hm]
  have hcont_b : Continuous (massiveBChart' m) := continuous_pi fun i => by fin_cases i <;> dsimp [massiveBChart'] <;> fun_prop
  rw [hset, bMul_right_null_iff y (hcont_b.measurable ((continuous_massShellChart_val hm).measurable hS)),
    ← massiveBChart'_null_iff hm ((continuous_massShellChart_val hm).measurable hS),
    ← Measure.map_apply (continuous_massShellChart_val hm).measurable hS]

/-- **Universal Lorentz Absolute Continuity (Massive):** Every vector's spectral measure in a
strongly continuous massive covariant system is absolutely continuous with respect to the
Lorentz-invariant mass-shell measure (arbitrary multiplicity). -/
theorem pvm_spectralMeasure_ac_massive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {m : ℝ} (hm : 0 < m) (horb : P.E (momentumOrbit (massiveRep m)) = 1) (ψ : H) :
    P.toMomentumPVM.spectralMeasure ψ ≪
      Measure.map (fun q : Fin 3 → ℝ => (massShellChart hm q).1) (lorentzInvMeasure m) := by
  intro S hS0
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS0
  refine measure_mono_null hST (pvm_spectralMeasure_null_of_bSlice_null P hU_cont hTm ψ ?_)
  have hae : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ), p ∈ momentumOrbit (massiveRep m) := by
    rw [ae_iff]; change P.toMomentumPVM.spectralMeasure ψ (momentumOrbit (massiveRep m))ᶜ = 0
    rw [P.toMomentumPVM.spectralMeasure_apply ψ (measurableSet_momentumOrbit _).compl,
      pvm_compl P (measurableSet_momentumOrbit _), horb, sub_self]; simp
  exact hae.mono fun p hp => (massive_bSlice_null_iff hm hTm hp).mpr hT0

private def jSL2C : SL2C := ⟨!![0, (1 : ℂ); -1, 0], by rw [Matrix.det_fin_two]; simp⟩
def orbitNullOpen : Set Momentum := {p | p ∈ momentumOrbit masslessRep ∧ 0 < p 0 + p 3}
lemma measurableSet_orbitNullOpen : MeasurableSet orbitNullOpen :=
  (measurableSet_momentumOrbit masslessRep).inter
    (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 3))).measurableSet

private lemma nullOpen_mem_range_nullBChart {q : Fin 3 → ℝ} (hq : q ∈ nullOpen) : ∃ y, nullBChart y = q := by
  set E := lightConeEnergy q; set s := Real.sqrt ((E + q 2) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by have : 0 < E + q 2 := hq; linarith)
  have hs2 : s ^ 2 = (E + q 2) / 2 := Real.sq_sqrt (by have : 0 < E + q 2 := hq; linarith)
  have hE2 : E ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by rw [lightConeEnergy_sq, Fin.sum_univ_three]
  have he1 : Real.exp (Real.log s) = s := Real.exp_log hs_pos
  have he2 : Real.exp (2 * Real.log s) = s ^ 2 := by rw [two_mul, Real.exp_add, he1, sq]
  refine ⟨![Real.log s, q 0 / (2 * s), q 1 / (2 * s)], ?_⟩
  ext i; fin_cases i
  · change 2 * Real.exp (Real.log s) * (q 0 / (2 * s)) = q 0; rw [he1]; field_simp [hs_pos.ne']
  · change 2 * Real.exp (Real.log s) * (q 1 / (2 * s)) = q 1; rw [he1]; field_simp [hs_pos.ne']
  · change Real.exp (2 * Real.log s) - (q 0 / (2 * s)) ^ 2 - (q 1 / (2 * s)) ^ 2 = q 2
    rw [he2, div_pow, div_pow, mul_pow, hs2]; field_simp [(show 0 < E + q 2 from hq).ne']; linear_combination hE2

lemma lightConeVec_spatial_eq {p : Momentum} (hp : p ∈ momentumOrbit masslessRep) :
    lightConeVec (fun i : Fin 3 => p i.succ) = p := by
  have hhp : minkNormSq p = 0 ∧ 0 < p 0 := by rwa [momentumOrbit_masslessRep] at hp
  have hE : lightConeEnergy (fun i : Fin 3 => p i.succ) = p 0 := by
    have hsq : ∑ i : Fin 3, (p i.succ) ^ 2 = p 0 ^ 2 := by
      rw [Fin.sum_univ_three]; have h := hhp.1; rw [minkNormSq_eq] at h
      have h1 : (0 : Fin 3).succ = 1 := rfl; have h2 : (1 : Fin 3).succ = 2 := rfl; have h3 : (2 : Fin 3).succ = 3 := rfl
      rw [h1, h2, h3]; linarith
    rw [lightConeEnergy, hsq, Real.sqrt_sq hhp.2.le]
  ext μ; fin_cases μ
  · exact hE
  · rfl
  · rfl
  · rfl

lemma massless_bSlice_null_iff {S : Set Momentum} (hS : MeasurableSet S)
    {p : Momentum} (hp : p ∈ orbitNullOpen) :
    (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} = 0 ↔
      Measure.map lightConeVec lorentzNullMeasure S = 0 := by
  let q₀ : Fin 3 → ℝ := fun i => p i.succ
  have hp_eq : lightConeVec q₀ = p := lightConeVec_spatial_eq hp.1
  have hq₀_open : q₀ ∈ nullOpen := by
    change 0 < lightConeEnergy q₀ + q₀ 2
    have h0 : lightConeEnergy q₀ = p 0 := by simpa [lightConeVec] using congr_fun hp_eq 0
    rw [h0]; exact hp.2
  obtain ⟨y, hy⟩ := nullOpen_mem_range_nullBChart hq₀_open
  have hq₀_ne : q₀ ≠ 0 := nullOpen_ne_zero hq₀_open
  have hset : {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ S} =
      (fun b => bMul (-b) y) ⁻¹' (nullBChart ⁻¹' (lightConeVec ⁻¹' S)) := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hact : sl2Act (bMat b)⁻¹ p = lightConeVec (nullBChart (bMul (-b) y)) := by
      rw [bMat_inv, ← hp_eq, ← boostSpatialNull_bMat_nullBChart (-b) y, hy]
      simpa [lightConeChart, sl2ActLightCone] using (congr_arg Subtype.val (lightConeChart_boostSpatialNull (bMat (-b)) hq₀_ne)).symm
    rw [hact]
  rw [hset, bMul_right_null_iff y (continuous_nullBChart.measurable (continuous_lightConeVec.measurable hS)),
    ← nullBChart_null_iff (continuous_lightConeVec.measurable hS),
    ← Measure.map_apply continuous_lightConeVec.measurable hS]

private lemma sl2Act_bMat_inv_notMem_orbitNullOpen (b : Fin 3 → ℝ) {p : Momentum}
    (hp : p ∈ momentumOrbit masslessRep) (hnot : p ∉ orbitNullOpen) :
    sl2Act (bMat b)⁻¹ p ∉ orbitNullOpen := by
  intro hmem
  have hle : p 0 + p 3 ≤ 0 := by by_contra hgt; exact hnot ⟨hp, lt_of_not_ge hgt⟩
  have h00 : (pauliMat (sl2Act (bMat b)⁻¹ p) 0 0).re = Real.exp (-2 * b 0) * (p 0 + p 3) := by
    rw [bMat_inv, pauliMat_sl2Act]
    have hexp : Real.exp (-b 0) * Real.exp (-b 0) = Real.exp (-2 * b 0) := by rw [← Real.exp_add]; congr 1; ring
    simp only [bMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, zero_mul, map_zero, mul_zero,
      add_zero, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [show Real.exp (-b 0) * (p 0 + p 3) * Real.exp (-b 0) = (Real.exp (-b 0) * Real.exp (-b 0)) * (p 0 + p 3) by ring, hexp]
  have hpos : 0 < (pauliMat (sl2Act (bMat b)⁻¹ p) 0 0).re := by
    simp only [pauliMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Complex.ofReal_re]; exact hmem.2
  nlinarith [Real.exp_pos (-2 * b 0)]

/-- **Universal Lorentz Absolute Continuity (Massless):** Every vector's spectral measure in a
strongly continuous massless covariant system is absolutely continuous with respect to the
Lorentz-invariant null measure (arbitrary multiplicity). -/
theorem pvm_spectralMeasure_ac_massless
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (horb : P.E (momentumOrbit masslessRep) = 1) (ψ : H) :
    P.toMomentumPVM.spectralMeasure ψ ≪ Measure.map lightConeVec lorentzNullMeasure := by
  have hopen_zero : ∀ (T : Set Momentum), MeasurableSet T → T ⊆ orbitNullOpen →
      Measure.map lightConeVec lorentzNullMeasure T = 0 → ∀ φ : H, P.toMomentumPVM.spectralMeasure φ T = 0 := by
    intro T hTm hTsub hT0 φ
    refine pvm_spectralMeasure_null_of_bSlice_null P hU_cont hTm φ ?_
    have hae : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure φ), p ∈ momentumOrbit masslessRep := by
      rw [ae_iff]; change P.toMomentumPVM.spectralMeasure φ (momentumOrbit masslessRep)ᶜ = 0
      rw [P.toMomentumPVM.spectralMeasure_apply φ (measurableSet_momentumOrbit _).compl,
        pvm_compl P (measurableSet_momentumOrbit _), horb, sub_self]; simp
    refine hae.mono fun p hp => ?_
    by_cases hpo : p ∈ orbitNullOpen
    · exact (massless_bSlice_null_iff hTm hpo).mpr hT0
    · have hempty : {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ T} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun b hb => sl2Act_bMat_inv_notMem_orbitNullOpen b hp hpo (hTsub hb)
      rw [hempty, measure_empty]
  intro S hS0
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS0
  refine measure_mono_null hST ?_
  let T' := T ∩ momentumOrbit masslessRep
  have hT'm : MeasurableSet T' := hTm.inter (measurableSet_momentumOrbit masslessRep)
  have hT'eq : P.toMomentumPVM.spectralMeasure ψ T = P.toMomentumPVM.spectralMeasure ψ T' := by
    rw [P.toMomentumPVM.spectralMeasure_apply ψ hTm, P.toMomentumPVM.spectralMeasure_apply ψ hT'm,
      P.inter hTm (measurableSet_momentumOrbit _), horb]; rfl
  rw [hT'eq]
  let T1 := T' ∩ orbitNullOpen; let T2 := T' \ orbitNullOpen
  have hT1m : MeasurableSet T1 := hT'm.inter measurableSet_orbitNullOpen
  have hT2m : MeasurableSet T2 := hT'm.diff measurableSet_orbitNullOpen
  have h1 : P.toMomentumPVM.spectralMeasure ψ T1 = 0 :=
    hopen_zero T1 hT1m Set.inter_subset_right (measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_left) hT0) ψ
  have hJ_sub : sl2Act jSL2C '' T2 ⊆ orbitNullOpen := by
    rintro _ ⟨p, hp, rfl⟩; refine ⟨?_, ?_⟩
    · obtain ⟨A, hA⟩ := hp.1.2; exact ⟨jSL2C * A, by rw [sl2Act_mul, hA]⟩
    · have hle : p 0 + p 3 ≤ 0 := by by_contra hgt; exact hp.2 ⟨hp.1.2, lt_of_not_ge hgt⟩
      have hp0 : 0 < p 0 := by have h := hp.1.2; rw [momentumOrbit_masslessRep] at h; exact h.2
      have h00 : (pauliMat (sl2Act jSL2C p) 0 0).re = p 0 - p 3 := by
        rw [pauliMat_sl2Act]; simp [jSL2C, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      have h00' : (pauliMat (sl2Act jSL2C p) 0 0).re = sl2Act jSL2C p 0 + sl2Act jSL2C p 3 := by simp [pauliMat]
      linarith
  have hJ_null : Measure.map lightConeVec lorentzNullMeasure (sl2Act jSL2C '' T2) = 0 := by
    rw [Measure.map_apply continuous_lightConeVec.measurable (measurableSet_sl2Act_image jSL2C hT2m)]
    have hpre : lightConeVec ⁻¹' (sl2Act jSL2C '' T2) =ᵐ[lorentzNullMeasure] boostSpatialNull jSL2C⁻¹ ⁻¹' (lightConeVec ⁻¹' T2) :=
      ae_ne_zero_null.mono fun q hq0 => propext (by
        have hact : sl2Act jSL2C⁻¹ (lightConeVec q) = lightConeVec (boostSpatialNull jSL2C⁻¹ q) := by
          simpa [lightConeChart, sl2ActLightCone] using (congr_arg Subtype.val (lightConeChart_boostSpatialNull jSL2C⁻¹ hq0)).symm
        change lightConeVec q ∈ sl2Act jSL2C '' T2 ↔ lightConeVec (boostSpatialNull jSL2C⁻¹ q) ∈ T2
        rw [sl2Act_image_eq_preimage, Set.mem_preimage, hact])
    rw [measure_congr hpre, (measurePreserving_boostSpatialNull jSL2C⁻¹).measure_preimage (continuous_lightConeVec.measurable hT2m).nullMeasurableSet,
      ← Measure.map_apply continuous_lightConeVec.measurable hT2m]
    exact measure_mono_null (Set.sdiff_subset.trans Set.inter_subset_left) hT0
  have h2 : P.toMomentumPVM.spectralMeasure ψ T2 = 0 := by
    have hJ0 := hopen_zero (sl2Act jSL2C '' T2) (measurableSet_sl2Act_image jSL2C hT2m) hJ_sub hJ_null (U (poincareRot jSL2C) ψ)
    rw [P.toMomentumPVM.spectralMeasure_apply _ (measurableSet_sl2Act_image jSL2C hT2m)] at hJ0
    have hcov := congr_arg (fun L : H →L[ℂ] H => L (U (poincareRot jSL2C) ψ)) (P.covariant jSL2C hT2m)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcov
    have hid : U (poincareRot jSL2C⁻¹) (U (poincareRot jSL2C) ψ) = ψ := by
      have h1 : poincareRot jSL2C⁻¹ * poincareRot jSL2C = 1 :=
        PoincareCover.ext (inv_mul_cancel jSL2C) (by change 0 + sl2Act jSL2C⁻¹ 0 = 0; rw [sl2Act_zero, add_zero])
      simpa using congr_arg (fun L : H →ₗᵢ[ℂ] H => L ψ) (by rw [← map_mul, h1, map_one] : U (poincareRot jSL2C⁻¹) * U (poincareRot jSL2C) = 1)
    rw [hid] at hcov; rw [← hcov, (U (poincareRot jSL2C)).norm_map] at hJ0
    rwa [P.toMomentumPVM.spectralMeasure_apply ψ hT2m]
  exact le_antisymm (calc P.toMomentumPVM.spectralMeasure ψ T'
      ≤ P.toMomentumPVM.spectralMeasure ψ (T1 ∪ T2) := measure_mono fun p hp => by by_cases ho : p ∈ orbitNullOpen <;> simp [T1, T2, hp]
    _ ≤ P.toMomentumPVM.spectralMeasure ψ T1 + P.toMomentumPVM.spectralMeasure ψ T2 := measure_union_le _ _
    _ = 0 := by rw [h1, h2, add_zero]) bot_le

/-! ### Section 2: PVM-Cyclic Vectors & Reverse Absolute Continuity -/

/-- A vector `ψ₀ : H` is PVM-cyclic for `P` if the closed linear span of `{P.E s ψ₀ | MeasurableSet s}` is `⊤`. -/
def IsPVMCyclic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : MomentumPVM H) (ψ₀ : H) : Prop :=
  (Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P.E s.1 ψ₀)).topologicalClosure = ⊤

private lemma pvm_eq_zero_of_cyclic_null
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : MomentumPVM H) {ψ₀ : H} (hcyc : IsPVMCyclic P ψ₀) {Z : Set Momentum} (hZ : MeasurableSet Z)
    (h0 : P.spectralMeasure ψ₀ Z = 0) : P.E Z = 0 := by
  have hZ0 : P.E Z ψ₀ = 0 := by
    rw [P.spectralMeasure_apply ψ₀ hZ, ENNReal.ofReal_eq_zero] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  have hker : Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P.E s.1 ψ₀) ≤
      LinearMap.ker (P.E Z).toLinearMap :=
    Submodule.span_le.mpr (by
      rintro _ ⟨⟨s, hs⟩, rfl⟩; change P.E Z (P.E s ψ₀) = 0
      rw [← ContinuousLinearMap.comp_apply, ← P.inter hZ hs, Set.inter_comm, P.inter hs hZ, ContinuousLinearMap.comp_apply, hZ0, map_zero])
  have htop : LinearMap.ker (P.E Z).toLinearMap = ⊤ :=
    eq_top_iff.mpr (hcyc ▸ (isClosed_eq (P.E Z).continuous continuous_const).closure_subset_iff.mpr hker)
  have hlm := LinearMap.ker_eq_top.mp htop
  exact ContinuousLinearMap.ext fun ψ => congr_arg (fun L : H →ₗ[ℂ] H => L ψ) hlm

private lemma exists_bSlice_null_of_cyclic_null
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) {Z : Set Momentum} (hZ : MeasurableSet Z)
    (h0 : P.toMomentumPVM.spectralMeasure ψ₀ Z = 0) {A : Set Momentum}
    (hA : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ₀), p ∈ A) :
    ∃ p ∈ A, (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z} = 0 := by
  have hEZ : P.E Z = 0 := pvm_eq_zero_of_cyclic_null P.toMomentumPVM hcyc hZ h0
  have hψ0_ne : ψ₀ ≠ 0 := by
    rintro rfl; obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hbot : Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P.E s.1 (0 : H)) = ⊥ :=
      Submodule.span_eq_bot.mpr (by rintro _ ⟨s, rfl⟩; exact map_zero _)
    have hbot_cl : (⊥ : Submodule ℂ H).topologicalClosure = ⊥ :=
      SetLike.ext' (by change closure ({0} : Set H) = {0}; exact isClosed_singleton.closure_eq)
    unfold IsPVMCyclic at hcyc; rw [hbot, hbot_cl] at hcyc
    exact hx ((Submodule.mem_bot ℂ).mp (hcyc.symm ▸ trivial))
  have hlhs : ∫⁻ b : Fin 3 → ℝ, P.toMomentumPVM.spectralMeasure ψ₀ (sl2Act (bMat b) '' Z) ∂volume = 0 := by
    have hzero (b : Fin 3 → ℝ) : P.toMomentumPVM.spectralMeasure ψ₀ (sl2Act (bMat b) '' Z) = 0 := by
      rw [P.toMomentumPVM.spectralMeasure_apply ψ₀ (measurableSet_sl2Act_image (bMat b) hZ),
        ← P.covariant (bMat b) hZ, hEZ]; simp
    simp_rw [hzero]; exact lintegral_zero
  have hrhs0 : ∫⁻ p, (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z} ∂(P.toMomentumPVM.spectralMeasure ψ₀) = 0 :=
    (bSlice_tonelli P.toMomentumPVM hZ ψ₀).symm.trans hlhs
  have hslice_m : Measurable fun p : Momentum => (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z} := by
    have heq : (fun p : Momentum => (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z}) =
        fun p => ∫⁻ b, (Z.indicator (1 : Momentum → ℝ≥0∞) (sl2Act (bMat b)⁻¹ p)) ∂volume :=
      funext fun p => by
        have hpre : (fun b => Z.indicator (1 : Momentum → ℝ≥0∞) (sl2Act (bMat b)⁻¹ p)) =
            ({b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z}).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) :=
          funext fun b => by by_cases hb : sl2Act (bMat b)⁻¹ p ∈ Z <;> simp [Set.indicator, hb]
        have hsm : MeasurableSet {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z} :=
          (continuous_bMat_inv_sl2Act.comp (continuous_id.prodMk continuous_const)).measurable hZ
        rw [hpre, lintegral_indicator_one hsm]
    rw [heq]; exact ((measurable_const.indicator hZ : Measurable (Z.indicator (1 : Momentum → ℝ≥0∞))).comp continuous_bMat_inv_sl2Act.measurable).lintegral_prod_left'
  have hae : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ₀),
      p ∈ A ∧ (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z} = 0 :=
    hA.and ((lintegral_eq_zero_iff hslice_m).mp hrhs0)
  by_contra hnone; push Not at hnone
  have huniv0 : P.toMomentumPVM.spectralMeasure ψ₀ Set.univ = 0 :=
    measure_mono_null (fun p _ => show ¬(p ∈ A ∧ (volume : Measure (Fin 3 → ℝ)) {b : Fin 3 → ℝ | sl2Act (bMat b)⁻¹ p ∈ Z} = 0)
      from fun ⟨hpA, hpb⟩ => hnone p hpA hpb) (ae_iff.mp hae)
  rw [P.toMomentumPVM.spectralMeasure_univ, ENNReal.ofReal_eq_zero] at huniv0
  exact hψ0_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm huniv0 (sq_nonneg _))))

/-- **Reverse Absolute Continuity (Massive):** In any nontrivial massive covariant system with a
PVM-cyclic vector `ψ₀`, the Lorentz-invariant mass-shell measure is absolutely continuous with
respect to `P.toMomentumPVM.spectralMeasure ψ₀`. -/
theorem orbitMeasure_ac_of_cyclic_massive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {m : ℝ} (hm : 0 < m) (horb : P.E (momentumOrbit (massiveRep m)) = 1)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) :
    Measure.map (fun q : Fin 3 → ℝ => (massShellChart hm q).1) (lorentzInvMeasure m) ≪ P.toMomentumPVM.spectralMeasure ψ₀ := by
  intro S hS0; obtain ⟨Z, hSZ, hZm, hZ0⟩ := exists_measurable_superset_of_null hS0; refine measure_mono_null hSZ ?_
  have hA : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ₀), p ∈ momentumOrbit (massiveRep m) := by
    rw [ae_iff]; change P.toMomentumPVM.spectralMeasure ψ₀ (momentumOrbit (massiveRep m))ᶜ = 0
    rw [P.toMomentumPVM.spectralMeasure_apply ψ₀ (measurableSet_momentumOrbit _).compl, pvm_compl P (measurableSet_momentumOrbit _), horb, sub_self]; simp
  obtain ⟨p, hp, hslice⟩ := exists_bSlice_null_of_cyclic_null P hcyc hZm hZ0 hA
  exact (massive_bSlice_null_iff hm hZm hp).mp hslice

/-- **Reverse Absolute Continuity (Massless):** In any nontrivial strongly continuous massless
covariant system with a PVM-cyclic vector `ψ₀`, the Lorentz-invariant null measure is absolutely
continuous with respect to `P.toMomentumPVM.spectralMeasure ψ₀`. -/
theorem orbitMeasure_ac_of_cyclic_massless
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (horb : P.E (momentumOrbit masslessRep) = 1)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) :
    Measure.map lightConeVec lorentzNullMeasure ≪ P.toMomentumPVM.spectralMeasure ψ₀ := by
  intro S hS0; obtain ⟨Z, hSZ, hZm, hZ0⟩ := exists_measurable_superset_of_null hS0; refine measure_mono_null hSZ ?_
  have hA : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ₀), p ∈ orbitNullOpen := by
    rw [ae_iff]; change P.toMomentumPVM.spectralMeasure ψ₀ orbitNullOpenᶜ = 0
    refine pvm_spectralMeasure_ac_massless P hU_cont horb ψ₀ ?_
    rw [Measure.map_apply continuous_lightConeVec.measurable measurableSet_orbitNullOpen.compl]
    refine measure_mono_null (fun q hq => ?_) (ae_iff.mp ae_mem_nullOpen)
    change q ∉ nullOpen; intro hqo; apply hq; refine ⟨?_, hqo⟩
    rw [momentumOrbit_masslessRep]; exact (lightConeChart q (nullOpen_ne_zero hqo)).2
  obtain ⟨p, hp, hslice⟩ := exists_bSlice_null_of_cyclic_null P hcyc hZm hZ0 hA
  exact (massless_bSlice_null_iff hZm hp).mp hslice

end
end EverythingIsALie.Spacetime.Wigner