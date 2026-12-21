/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.LorentzSL2CSpinorBridge
import EverythingIsALie.Spacetime.Wigner.InducedRepresentations
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Wigner's Genuine `L²(C₀⁺, d³p / 2‖p⃗‖)` Unitary Massless Helicity Representations

1. **Forward Light-Cone Chart & Lorentz-Invariant Measure `d³p / (2 ‖p⃗‖)`:** Parametrization `lightConeChart`,
   spatial boost diffeomorphism `boostSpatialNull`, exact Jacobian determinant `det D(boostSpatialNull A)(q) = ‖A q‖ / ‖q‖`,
   and exact Lorentz invariance `Measure.map (boostSpatialNull A) lorentzNullMeasure = lorentzNullMeasure`.
2. **Separable Hilbert Space `WignerMasslessL2`:** Complete separable complex Hilbert space `Lp ℂ 2 lorentzNullMeasure`
   with vanishing measure on every singleton `{q₀}`.
3. **Unitary Helicity-`(k/2)` `PoincareCover` Representation:** Exact homomorphism `wignerMasslessL2Rep k`
   preserving `⟪·, ·⟫_ℂ` and `‖·‖`, with global `(-1)^k` boson–fermion parity.
4. **Strong Continuity & Non-Vacuity:** Translation continuity via dominated convergence and nonzero `nullWavepacket`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Forward Light-Cone Chart, Spatial Boosts & Lorentz-Invariant Measure -/

/-- Null dispersion energy `‖q‖ = √(∑ i, q_i²)` on spatial momentum `q : Fin 3 → ℝ`. -/
def lightConeEnergy (q : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i : Fin 3, q i ^ 2)

lemma lightConeEnergy_sq_arg_nonneg (q : Fin 3 → ℝ) : 0 ≤ ∑ i : Fin 3, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma lightConeEnergy_sq_arg_pos {q : Fin 3 → ℝ} (hq : q ≠ 0) : 0 < ∑ i : Fin 3, q i ^ 2 :=
  let ⟨i, hi⟩ : ∃ i : Fin 3, q i ≠ 0 := by by_contra h; push Not at h; exact hq (funext h)
  Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
lemma lightConeEnergy_nonneg (q : Fin 3 → ℝ) : 0 ≤ lightConeEnergy q := Real.sqrt_nonneg _
@[simp] lemma lightConeEnergy_zero : lightConeEnergy 0 = 0 := by simp [lightConeEnergy]
theorem lightConeEnergy_pos {q : Fin 3 → ℝ} (hq : q ≠ 0) : 0 < lightConeEnergy q := Real.sqrt_pos.mpr (lightConeEnergy_sq_arg_pos hq)
theorem lightConeEnergy_pos_iff (q : Fin 3 → ℝ) : 0 < lightConeEnergy q ↔ q ≠ 0 := ⟨fun h h0 => by subst h0; simp at h, lightConeEnergy_pos⟩
lemma lightConeEnergy_sq (q : Fin 3 → ℝ) : lightConeEnergy q ^ 2 = ∑ i : Fin 3, q i ^ 2 := Real.sq_sqrt (lightConeEnergy_sq_arg_nonneg q)
lemma continuous_lightConeEnergy : Continuous lightConeEnergy := Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
def lightConeVec (q : Fin 3 → ℝ) : Momentum := ![lightConeEnergy q, q 0, q 1, q 2]
lemma lightConeVec_succ_coord (q : Fin 3 → ℝ) (i : Fin 3) : lightConeVec q i.succ = q i := by fin_cases i <;> rfl
lemma continuous_lightConeVec : Continuous lightConeVec := continuous_pi fun μ => by
  fin_cases μ <;> [exact continuous_lightConeEnergy; exact continuous_apply (0 : Fin 3); exact continuous_apply (1 : Fin 3); exact continuous_apply (2 : Fin 3)]
/-- Spatial parametrization `lightConeChart` of `LightConePos` over `ℝ³ \ {0}` and its inverse. -/
def lightConeChart (q : Fin 3 → ℝ) (hq : q ≠ 0) : LightConePos :=
  ⟨lightConeVec q, by rw [minkNormSq_eq]; simp only [lightConeVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [lightConeEnergy_sq, Fin.sum_univ_three]; ring, lightConeEnergy_pos hq⟩
def spatialOfLightCone (p : LightConePos) : Fin 3 → ℝ := fun i => p.1 i.succ
theorem spatialOfLightCone_ne_zero (p : LightConePos) : spatialOfLightCone p ≠ 0 := fun h0 => by
  have h1 : p.1 1 = 0 := congr_fun h0 0; have h2 : p.1 2 = 0 := congr_fun h0 1; have h3 : p.1 3 = 0 := congr_fun h0 2
  have hnorm := p.2.1; rw [minkNormSq_eq, h1, h2, h3] at hnorm; exact p.2.2.ne' (sq_eq_zero_iff.mp (by linarith : p.1 0 ^ 2 = 0))
lemma lightConeChart_zero {q : Fin 3 → ℝ} (hq : q ≠ 0) : (lightConeChart q hq).1 0 = lightConeEnergy q := rfl
lemma lightConeChart_succ {q : Fin 3 → ℝ} (hq : q ≠ 0) (i : Fin 3) : (lightConeChart q hq).1 i.succ = q i := lightConeVec_succ_coord q i
theorem spatialOfLightCone_lightConeChart {q : Fin 3 → ℝ} (hq : q ≠ 0) : spatialOfLightCone (lightConeChart q hq) = q := funext fun i => lightConeChart_succ hq i
theorem lightConeChart_spatialOfLightCone (p : LightConePos) : lightConeChart (spatialOfLightCone p) (spatialOfLightCone_ne_zero p) = p := by
  apply Subtype.ext; ext μ; fin_cases μ
  · change lightConeEnergy (spatialOfLightCone p) = p.1 0; rw [lightConeEnergy, Fin.sum_univ_three]
    have hsq : p.1 0 ^ 2 = spatialOfLightCone p 0 ^ 2 + spatialOfLightCone p 1 ^ 2 + spatialOfLightCone p 2 ^ 2 := by
      have h := p.2.1; rw [minkNormSq_eq] at h; change p.1 0 ^ 2 = p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2; linarith
    rw [← hsq, Real.sqrt_sq p.2.2.le]
  · exact lightConeChart_succ (spatialOfLightCone_ne_zero p) 0
  · exact lightConeChart_succ (spatialOfLightCone_ne_zero p) 1
  · exact lightConeChart_succ (spatialOfLightCone_ne_zero p) 2

/-- Lorentz-invariant null density `1 / (2 ‖q‖)` (zero at `0`) and measure `d³q / (2 ‖q‖)` on `ℝ³`. -/
def invNullEnergyDensity (q : Fin 3 → ℝ) : ℝ := if q = 0 then 0 else 1 / (2 * lightConeEnergy q)
def lorentzNullMeasure : Measure (Fin 3 → ℝ) := volume.withDensity fun q => ENNReal.ofReal (invNullEnergyDensity q)
lemma invNullEnergyDensity_pos {q : Fin 3 → ℝ} (hq : q ≠ 0) : 0 < invNullEnergyDensity q := by
  simp only [invNullEnergyDensity, hq, ↓reduceIte]; exact one_div_pos.mpr (mul_pos two_pos (lightConeEnergy_pos hq))
lemma invNullEnergyDensity_nonneg (q : Fin 3 → ℝ) : 0 ≤ invNullEnergyDensity q := by
  by_cases hq : q = 0 <;> [simp [invNullEnergyDensity, hq]; exact (invNullEnergyDensity_pos hq).le]
lemma measurable_invNullEnergyDensity : Measurable invNullEnergyDensity :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_const.div (measurable_const.mul continuous_lightConeEnergy.measurable))
instance lorentzNullMeasure_sigmaFinite : SigmaFinite lorentzNullMeasure := by unfold lorentzNullMeasure; infer_instance
instance lorentzNullMeasure_sFinite : SFinite lorentzNullMeasure := by unfold lorentzNullMeasure; infer_instance
instance lorentzNullMeasure_nullSingletonClass : NullSingletonClass lorentzNullMeasure := by unfold lorentzNullMeasure; infer_instance
theorem volume_singleton_zero : (volume : Measure (Fin 3 → ℝ)) {0} = 0 := measure_singleton 0
theorem lorentzNullMeasure_singleton (q₀ : Fin 3 → ℝ) : lorentzNullMeasure {q₀} = 0 := measure_singleton q₀
theorem lorentzNullMeasure_zero : lorentzNullMeasure {0} = 0 := measure_singleton 0

/-- Spatial Lorentz boost diffeomorphism `boostSpatialNull A : (Fin 3 → ℝ) → (Fin 3 → ℝ)` fixing `0`. -/
def boostSpatialNull (A : SL2C) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if hq : q = 0 then 0 else spatialOfLightCone (sl2ActLightCone A (lightConeChart q hq))
@[simp] theorem boostSpatialNull_zero (A : SL2C) : boostSpatialNull A 0 = 0 := by simp [boostSpatialNull]
theorem boostSpatialNull_ne_zero (A : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) : boostSpatialNull A q ≠ 0 := by
  simp only [boostSpatialNull, hq, ↓reduceDIte]; exact spatialOfLightCone_ne_zero _
lemma lightConeChart_boostSpatialNull (A : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    lightConeChart (boostSpatialNull A q) (boostSpatialNull_ne_zero A hq) = sl2ActLightCone A (lightConeChart q hq) := by
  simp only [boostSpatialNull, hq, ↓reduceDIte, lightConeChart_spatialOfLightCone]
@[simp] theorem boostSpatialNull_one : boostSpatialNull 1 = id := funext fun q =>
  if hq : q = 0 then by subst hq; simp else by simp [boostSpatialNull, hq, spatialOfLightCone_lightConeChart]
@[simp] theorem boostSpatialNull_mul (A B : SL2C) :
    boostSpatialNull (A * B) = boostSpatialNull A ∘ boostSpatialNull B := funext fun q =>
  if hq : q = 0 then by subst hq; simp
  else by
    have hBq : spatialOfLightCone (sl2ActLightCone B (lightConeChart q hq)) ≠ 0 := spatialOfLightCone_ne_zero _
    simp only [Function.comp_apply, boostSpatialNull, hq, hBq, ↓reduceDIte, lightConeChart_spatialOfLightCone, sl2ActLightCone_mul]
theorem boostSpatialNull_bijective (A : SL2C) : Function.Bijective (boostSpatialNull A) :=
  ⟨fun _ _ h => by
      have h' := congr_arg (boostSpatialNull A⁻¹) h
      simp_rw [← Function.comp_apply (f := boostSpatialNull A⁻¹), ← boostSpatialNull_mul, inv_mul_cancel, boostSpatialNull_one] at h'; exact h',
   fun q => ⟨boostSpatialNull A⁻¹ q, by rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl⟩⟩
theorem boostSpatialNull_bijOn_compl_zero (A : SL2C) : Set.BijOn (boostSpatialNull A) ({0}ᶜ) ({0}ᶜ) :=
  ⟨fun _ hq => boostSpatialNull_ne_zero A hq, (boostSpatialNull_bijective A).1.injOn,
   fun q hq => ⟨boostSpatialNull A⁻¹ q, boostSpatialNull_ne_zero A⁻¹ hq, by rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl⟩⟩
lemma boostSpatialNull_apply (A : SL2C) (q : Fin 3 → ℝ) (i : Fin 3) :
    boostSpatialNull A q i = lorentzMat A i.succ 0 * lightConeEnergy q + ∑ j : Fin 3, lorentzMat A i.succ j.succ * q j :=
  if hq : q = 0 then by subst hq; simp
  else by
    simp only [boostSpatialNull, hq, ↓reduceDIte]; change (sl2Act A (lightConeChart q hq).1) i.succ = _
    rw [← lorentzMat_mulVec_eq_sl2Act, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, lightConeChart_zero]; simp only [lightConeChart_succ]
lemma continuous_boostSpatialNull (A : SL2C) : Continuous (boostSpatialNull A) :=
  continuous_pi fun i => by
    simp_rw [boostSpatialNull_apply A _ i]
    exact (continuous_const.mul continuous_lightConeEnergy).add (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))

/-- Explicit `3 × 3` Jacobian matrix `J_{ij} = Λ_{i0} (q_j / ‖q‖) + Λ_{ij}` of `boostSpatialNull A` on `ℝ³ \ {0}`. -/
def boostJacNull (A : SL2C) (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => lorentzMat A i.succ 0 * (q j / lightConeEnergy q) + lorentzMat A i.succ j.succ

private lemma hasFDerivAt_lightConeEnergy {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt lightConeEnergy
      (∑ j : Fin 3, (q j / lightConeEnergy q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) q := by
  have hsum : HasFDerivAt (fun x : Fin 3 → ℝ => ∑ j : Fin 3, x j ^ 2)
      (∑ j : Fin 3, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) q :=
    HasFDerivAt.fun_sum (u := Finset.univ) (x := q) (A := fun j : Fin 3 => fun x : Fin 3 → ℝ => x j ^ 2)
      (A' := fun j : Fin 3 => (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      fun j _ => by simpa [mul_comm] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt (x := q)).pow 2
  have hcomp := (Real.hasDerivAt_sqrt (lightConeEnergy_sq_arg_pos hq).ne').hasFDerivAt.comp q hsum
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (∑ i : Fin 3, q i ^ 2)))).comp
      (∑ j : Fin 3, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) =
      ∑ j : Fin 3, (q j / lightConeEnergy q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j := by
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul, lightConeEnergy]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hE : Real.sqrt (∑ i : Fin 3, q i ^ 2) ≠ 0 := (lightConeEnergy_pos hq).ne'; field_simp [hE]
  rwa [heq] at hcomp

theorem hasFDerivAt_boostSpatialNull (A : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (boostSpatialNull A) (Matrix.toLin' (boostJacNull A q)).toContinuousLinearMap q := by
  let L := (Matrix.toLin' (boostJacNull A q)).toContinuousLinearMap
  have hpi : HasFDerivAt (boostSpatialNull A)
      (ContinuousLinearMap.pi fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L) q := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hE := (hasFDerivAt_lightConeEnergy hq).const_mul (lorentzMat A i.succ 0)
    have hlin := HasFDerivAt.fun_sum (u := Finset.univ) (x := q)
      (A := fun j : Fin 3 => fun x : Fin 3 → ℝ => lorentzMat A i.succ j.succ * x j)
      (A' := fun j : Fin 3 => lorentzMat A i.succ j.succ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      fun j _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).const_mul (lorentzMat A i.succ j.succ)
    convert (hE.add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => boostSpatialNull_apply A x i) using 1
    ext v; simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, boostJacNull, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have heq : ContinuousLinearMap.pi (fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L) = L := by ext v i; rfl
  rwa [heq] at hpi

/-- Exact Jacobian determinant identity `det(boostJacNull A q) = ‖boostSpatialNull A q‖ / ‖q‖` for `q ≠ 0`. -/
theorem boostJacNull_det (A : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    (boostJacNull A q).det = lightConeEnergy (boostSpatialNull A q) / lightConeEnergy q := by
  set Λ := lorentzMat A; set p : Fin 4 → ℝ := (lightConeChart q hq).1; set p' : Fin 4 → ℝ := Λ *ᵥ p
  set E := lightConeEnergy q; set E' := lightConeEnergy (boostSpatialNull A q)
  have hE : E ≠ 0 := (lightConeEnergy_pos hq).ne'; have hp0 : p 0 = E := lightConeChart_zero hq
  have hp'0 : p' 0 = E' := by
    change (Λ *ᵥ (lightConeChart q hq).1) 0 = lightConeEnergy (boostSpatialNull A q)
    rw [lorentzMat_mulVec_eq_sl2Act, ← lightConeChart_zero (boostSpatialNull_ne_zero A hq), lightConeChart_boostSpatialNull]; rfl
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = 0 then etaDiag ν * p' ν else if μ = ν then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν =>
    if μ = 0 then (if hν : ν = 0 then 1 else q (ν.pred hν) / E) else if μ = ν then 1 else 0
  have hR_det : R.det = E' := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have hi : i ≠ 0 := fun h => by subst h; exact not_lt.mpr (Fin.zero_le j) hij
      have hne : i ≠ j := ne_of_gt hij; simp [R, hi, hne]), Fin.prod_univ_four]; simp [R, etaDiag, hp'0]
  have hB_det : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have hi : i ≠ 0 := fun h => by subst h; exact not_lt.mpr (Fin.zero_le j) hij
      have hne : i ≠ j := ne_of_gt hij; simp [B, hi, hne]), Fin.prod_univ_four]; simp [B]
  have hrow0 : ∀ ν : Fin 4, (R * Λ) 0 ν = etaDiag ν * p ν := fun ν => by
    have hmul : ((Λᵀ * eta * Λ) *ᵥ p) ν = (eta *ᵥ p) ν := by rw [lorentzMat_preserves_minkowski A]
    have hstep : ((Λᵀ * eta * Λ) *ᵥ p) ν = ∑ μ : Fin 4, etaDiag μ * p' μ * Λ μ ν := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [p', Matrix.mulVec, dotProduct, Matrix.transpose_apply, eta, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact Finset.sum_congr rfl fun μ _ => by ring
    have heta_p : (eta *ᵥ p) ν = etaDiag ν * p ν := by simp [eta, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    simpa [R, Matrix.mul_apply, hstep, heta_p] using hmul
  have hrow_succ : ∀ (i : Fin 3) (ν : Fin 4), (R * Λ) i.succ ν = Λ i.succ ν := fun i ν => by simp [R, Matrix.mul_apply, Fin.succ_ne_zero]
  have hM_row0 : ∀ ν : Fin 4, (R * Λ * B) 0 ν = if ν = 0 then E else 0 := fun ν => by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [hrow0]
    by_cases hν : ν = 0
    · subst hν; simp [B, etaDiag, hp0]
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hν; simp only [Fin.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun k _ hkj => by simp [B, Fin.succ_ne_zero, hkj]) (by simp)]
      have hB0 : B 0 j.succ = q j / E := by simp [B, Fin.succ_ne_zero]
      have hBjj : B j.succ j.succ = 1 := by simp [B, Fin.succ_ne_zero]
      have hneg : etaDiag j.succ = -1 := by fin_cases j <;> rfl
      have hpj : p j.succ = q j := lightConeChart_succ hq j
      rw [hB0, hBjj, hneg, hpj, hp0]; simp only [etaDiag, Matrix.cons_val_zero]; field_simp [hE]; ring
  have hM_sub : (R * Λ * B).submatrix Fin.succ Fin.succ = boostJacNull A q := by
    ext i j; rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hrow_succ]; simp only [hrow_succ]
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [B, Fin.succ_ne_zero, hkj]) (by simp)]
    rw [show B 0 j.succ = q j / E by simp [B, Fin.succ_ne_zero], show B j.succ j.succ = 1 by simp [B, Fin.succ_ne_zero], mul_one]; rfl
  have hM_det : (R * Λ * B).det = E * (boostJacNull A q).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hM_row0 0]; simp only [↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM_sub]
    rw [Finset.sum_eq_zero fun j _ => by rw [hM_row0 j.succ]; simp [Fin.succ_ne_zero], add_zero]
  have hM_det' : (R * Λ * B).det = E' := by rw [Matrix.det_mul, Matrix.det_mul, hR_det, lorentzMat_det A, hB_det]; ring
  exact eq_div_of_mul_eq hE (by rw [mul_comm, ← hM_det, hM_det'])

/-- **Exact Lorentz Invariance of `d³p / (2 ‖p⃗‖)`:** pushforward under `boostSpatialNull A` preserves `lorentzNullMeasure`. -/
theorem lorentzNullMeasure_map_boostSpatialNull (A : SL2C) : Measure.map (boostSpatialNull A) lorentzNullMeasure = lorentzNullMeasure := by
  have hmeas : Measurable (boostSpatialNull A) := (continuous_boostSpatialNull A).measurable
  refine Measure.ext fun t ht => ?_
  rw [Measure.map_apply hmeas ht, lorentzNullMeasure, withDensity_apply _ (hmeas ht), withDensity_apply _ ht]
  let s : Set (Fin 3 → ℝ) := boostSpatialNull A ⁻¹' t \ {0}
  have hs : MeasurableSet s := (hmeas ht).diff (measurableSet_singleton 0)
  have himg : boostSpatialNull A '' s = t \ {0} := by
    ext y; constructor
    · rintro ⟨x, ⟨hxt, hx0⟩, rfl⟩; exact ⟨hxt, boostSpatialNull_ne_zero A hx0⟩
    · rintro ⟨hyt, hy0⟩; refine ⟨boostSpatialNull A⁻¹ y, ⟨?_, boostSpatialNull_ne_zero A⁻¹ hy0⟩, ?_⟩
      · change boostSpatialNull A (boostSpatialNull A⁻¹ y) ∈ t; rwa [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]
      · rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl
  have hdiff (u : Set (Fin 3 → ℝ)) : ∫⁻ q in u, ENNReal.ofReal (invNullEnergyDensity q) ∂volume =
      ∫⁻ q in u \ {0}, ENNReal.ofReal (invNullEnergyDensity q) ∂volume :=
    (setLIntegral_congr (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right volume_singleton_zero))).symm
  rw [hdiff (boostSpatialNull A ⁻¹' t), hdiff t, ← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun q hq => (hasFDerivAt_boostSpatialNull A hq.2).hasFDerivWithinAt) (boostSpatialNull_bijective A).1.injOn
    (fun q' => ENNReal.ofReal (invNullEnergyDensity q'))]
  refine setLIntegral_congr_fun hs fun q hq => ?_
  have hq0 : q ≠ 0 := hq.2; have hAq0 : boostSpatialNull A q ≠ 0 := boostSpatialNull_ne_zero A hq0
  have hdet : ((Matrix.toLin' (boostJacNull A q)).toContinuousLinearMap).det = lightConeEnergy (boostSpatialNull A q) / lightConeEnergy q := by
    change LinearMap.det (Matrix.toLin' (boostJacNull A q)) = _; rw [LinearMap.det_toLin', boostJacNull_det A hq0]
  have hpos : 0 < lightConeEnergy (boostSpatialNull A q) / lightConeEnergy q := div_pos (lightConeEnergy_pos hAq0) (lightConeEnergy_pos hq0)
  rw [hdet, abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le]; congr 1; simp only [invNullEnergyDensity, hq0, hAq0, ↓reduceIte]
  field_simp [(lightConeEnergy_pos hAq0).ne', (lightConeEnergy_pos hq0).ne']
theorem measurePreserving_boostSpatialNull (A : SL2C) : MeasurePreserving (boostSpatialNull A) lorentzNullMeasure lorentzNullMeasure :=
  ⟨(continuous_boostSpatialNull A).measurable, lorentzNullMeasure_map_boostSpatialNull A⟩

/-! ### Section 2: Separable Hilbert Space `WignerMasslessL2` -/

/-- Genuine separable Hilbert space `L²(ℝ³, d³p / (2 ‖p⃗‖))` for massless helicity representations. -/
abbrev WignerMasslessL2 := MeasureTheory.Lp ℂ 2 lorentzNullMeasure
theorem wignerMasslessL2_complete : CompleteSpace WignerMasslessL2 := inferInstance
@[instance_reducible] def wignerMasslessL2_innerProductSpace : InnerProductSpace ℂ WignerMasslessL2 := inferInstance
theorem wignerMasslessL2_separable : TopologicalSpace.SeparableSpace WignerMasslessL2 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩; infer_instance

/-! ### Section 3: Unitary Helicity-`(k/2)` `PoincareCover` Representation on `WignerMasslessL2` -/

private def masslessBoostMat (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 < lightConeEnergy q + q 2 then
    let α : ℝ := Real.sqrt ((lightConeEnergy q + q 2) / 2)
    !![(α : ℂ), 0; ((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * (α : ℂ)), (α : ℂ)⁻¹]
  else let β : ℝ := Real.sqrt (lightConeEnergy q); !![(0 : ℂ), (β : ℂ)⁻¹; -(β : ℂ), 0]
private lemma masslessBoostMat_eq {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    masslessBoostMat q = (masslessBoost (lightConeChart q hq)).1 := by
  by_cases h : 0 < lightConeEnergy q + q 2 <;> simp [masslessBoostMat, masslessBoost, h, lightConeChart, lightConeVec]
private lemma measurable_masslessBoostMat_entry (r c : Fin 2) : Measurable fun q => masslessBoostMat q r c := by
  have hE : Measurable lightConeEnergy := continuous_lightConeEnergy.measurable
  have hq (i : Fin 3) : Measurable fun q : Fin 3 → ℝ => q i := (continuous_apply i).measurable
  have hα : Measurable fun q : Fin 3 → ℝ => (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ((hE.add (hq 2)).div_const 2))
  have hβ : Measurable fun q : Fin 3 → ℝ => (Real.sqrt (lightConeEnergy q) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hE)
  have hset : MeasurableSet {q : Fin 3 → ℝ | 0 < lightConeEnergy q + q 2} :=
    (isOpen_lt continuous_const (continuous_lightConeEnergy.add (continuous_apply 2))).measurableSet
  have hite : (fun q => masslessBoostMat q r c) = fun q => if 0 < lightConeEnergy q + q 2 then
      (!![(Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ), 0; ((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ)),
        (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) r c
    else (!![(0 : ℂ), (Real.sqrt (lightConeEnergy q) : ℂ)⁻¹; -(Real.sqrt (lightConeEnergy q) : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) r c :=
    funext fun q => by unfold masslessBoostMat; split_ifs <;> rfl
  rw [hite]; refine Measurable.ite hset ?_ ?_
  · fin_cases r <;> fin_cases c <;> [exact hα; exact measurable_const;
      exact ((Complex.continuous_ofReal.measurable.comp (hq 0)).add ((Complex.continuous_ofReal.measurable.comp (hq 1)).mul measurable_const)).div (measurable_const.mul hα);
      exact hα.inv]
  · fin_cases r <;> fin_cases c <;> [exact measurable_const; exact hβ.inv; exact hβ.neg; exact measurable_const]
private def wignerPhaseTotal (A : SL2C) (q : Fin 3 → ℝ) : ℂ :=
  (Matrix.adjugate (masslessBoostMat (boostSpatialNull A q)) * A.1 * masslessBoostMat q) 0 0
private lemma wignerPhaseTotal_eq (A : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) : wignerPhaseTotal A q = wignerPhase A (lightConeChart q hq) := by
  have hsl2_inv : ∀ B : SL2C, (B⁻¹).1 = Matrix.adjugate B.1 := fun B => by
    have h1 : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
    calc (B⁻¹).1 = (B⁻¹).1 * (B.1 * Matrix.adjugate B.1) := by rw [h1, Matrix.mul_one]
      _ = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
  unfold wignerPhaseTotal wignerPhase masslessWigner
  rw [masslessBoostMat_eq (boostSpatialNull_ne_zero A hq), lightConeChart_boostSpatialNull A hq, ← hsl2_inv, masslessBoostMat_eq hq]; rfl
private lemma measurable_wignerPhaseTotal (A : SL2C) : Measurable (wignerPhaseTotal A) := by
  have hN (r c : Fin 2) : Measurable fun q => masslessBoostMat (boostSpatialNull A q) r c := (measurable_masslessBoostMat_entry r c).comp (continuous_boostSpatialNull A).measurable
  have hM (r c : Fin 2) : Measurable fun q => masslessBoostMat q r c := measurable_masslessBoostMat_entry r c
  have heq : wignerPhaseTotal A = fun q =>
      (masslessBoostMat (boostSpatialNull A q) 1 1 * A.1 0 0 + -(masslessBoostMat (boostSpatialNull A q) 0 1) * A.1 1 0) * masslessBoostMat q 0 0 +
      (masslessBoostMat (boostSpatialNull A q) 1 1 * A.1 0 1 + -(masslessBoostMat (boostSpatialNull A q) 0 1) * A.1 1 1) * masslessBoostMat q 1 0 :=
    funext fun q => by simp [wignerPhaseTotal, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  rw [heq]; exact ((((hN 1 1).mul measurable_const).add ((hN 0 1).neg.mul measurable_const)).mul (hM 0 0)).add
    ((((hN 1 1).mul measurable_const).add ((hN 0 1).neg.mul measurable_const)).mul (hM 1 0))
private lemma measurable_zpow_complex (k : ℤ) : Measurable fun z : ℂ => z ^ k := by
  cases k with
  | ofNat n => change Measurable fun z : ℂ => z ^ n; exact measurable_id.pow_const n
  | negSucc n => simp only [zpow_negSucc]; exact (measurable_id.pow_const (n + 1)).inv

/-- Pointwise unitary multiplier `e^{i a·p(q)} · wignerPhaseCircle(A, A⁻¹ p(q))^k` (set to `1` at `q = 0`). -/
def wignerMasslessMultiplier (k : ℤ) (g : PoincareCover) (q : Fin 3 → ℝ) : ℂ :=
  if hq : q = 0 then 1
  else Complex.exp (I * (minkDot g.trans (lightConeChart q hq).1 : ℂ)) *
    ((wignerPhaseCircle g.rot (lightConeChart (boostSpatialNull g.rot⁻¹ q) (boostSpatialNull_ne_zero g.rot⁻¹ hq)) ^ k : Circle) : ℂ)
lemma wignerMasslessMultiplier_norm (k : ℤ) (g : PoincareCover) (q : Fin 3 → ℝ) : ‖wignerMasslessMultiplier k g q‖ = 1 := by
  unfold wignerMasslessMultiplier; split_ifs with hq
  · simp
  · rw [norm_mul, show ‖Complex.exp (I * (minkDot g.trans (lightConeChart q hq).1 : ℂ))‖ = 1 by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I], Circle.norm_coe, one_mul]
private lemma continuous_minkDot_lightConeVec (b : Momentum) : Continuous fun q : Fin 3 → ℝ => minkDot b (lightConeVec q) := by
  have hc (μ : Fin 4) := (continuous_apply μ).comp continuous_lightConeVec; unfold minkDot
  exact (((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3))
private lemma measurable_wignerMasslessMultiplier (k : ℤ) (g : PoincareCover) : Measurable (wignerMasslessMultiplier k g) := by
  have heq : wignerMasslessMultiplier k g = fun q => if q = 0 then 1
      else Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) * (wignerPhaseTotal g.rot (boostSpatialNull g.rot⁻¹ q)) ^ k := funext fun q => by
    by_cases hq : q = 0
    · simp [wignerMasslessMultiplier, hq]
    · simp only [wignerMasslessMultiplier, hq, ↓reduceDIte, ↓reduceIte, Circle.coe_zpow]
      rw [wignerPhaseTotal_eq g.rot (boostSpatialNull_ne_zero g.rot⁻¹ hq)]; rfl
  rw [heq]; refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_lightConeVec g.trans)))).measurable.mul
    ((measurable_zpow_complex k).comp ((measurable_wignerPhaseTotal g.rot).comp (continuous_boostSpatialNull g.rot⁻¹).measurable))
private lemma memLp_massless_mul (k : ℤ) (g : PoincareCover) (φ : WignerMasslessL2) :
    MemLp (fun q => wignerMasslessMultiplier k g q * φ q) 2 lorentzNullMeasure := by
  refine ⟨(measurable_wignerMasslessMultiplier k g).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ), ?_⟩
  have heq : eLpNorm (fun q => wignerMasslessMultiplier k g q * φ q) 2 lorentzNullMeasure = eLpNorm φ 2 lorentzNullMeasure :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun q => by rw [norm_mul, wignerMasslessMultiplier_norm, one_mul])
  rw [heq]; exact Lp.eLpNorm_lt_top φ

/-- Pointwise unitary multiplication operator and full massless helicity-`(k/2)` `L²` operator. -/
def wignerMasslessMulOp (k : ℤ) (g : PoincareCover) : WignerMasslessL2 →ₗᵢ[ℂ] WignerMasslessL2 where
  toLinearMap :=
    { toFun := fun φ => (memLp_massless_mul k g φ).toLp _
      map_add' := fun φ₁ φ₂ => by
        let f₁ := (memLp_massless_mul k g φ₁).toLp _; let f₂ := (memLp_massless_mul k g φ₂).toLp _; apply Lp.ext
        filter_upwards [(memLp_massless_mul k g (φ₁ + φ₂)).coeFn_toLp, (memLp_massless_mul k g φ₁).coeFn_toLp,
          (memLp_massless_mul k g φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add f₁ f₂] with q h12 h1 h2 ha1 ha2
        change ((memLp_massless_mul k g (φ₁ + φ₂)).toLp _) q = (f₁ + f₂) q; rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, mul_add, h1, h2]
      map_smul' := fun c φ => by
        let f := (memLp_massless_mul k g φ).toLp _; apply Lp.ext
        filter_upwards [(memLp_massless_mul k g (c • φ)).coeFn_toLp, (memLp_massless_mul k g φ).coeFn_toLp,
          Lp.coeFn_smul c φ, Lp.coeFn_smul c f] with q h1 h2 hs1 hs2
        change ((memLp_massless_mul k g (c • φ)).toLp _) q = (c • f) q; rw [h1, hs2, Pi.smul_apply, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2]; ring }
  norm_map' φ := by
    change ‖(memLp_massless_mul k g φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => by rw [norm_mul, wignerMasslessMultiplier_norm, one_mul]))
def wignerMasslessL2Op (k : ℤ) (g : PoincareCover) : WignerMasslessL2 →ₗᵢ[ℂ] WignerMasslessL2 :=
  (wignerMasslessMulOp k g).comp (Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialNull g.rot⁻¹) (measurePreserving_boostSpatialNull g.rot⁻¹))
theorem wignerMasslessL2Op_coeFn (k : ℤ) (g : PoincareCover) (ψ : WignerMasslessL2) :
    wignerMasslessL2Op k g ψ =ᵐ[lorentzNullMeasure] fun q => wignerMasslessMultiplier k g q * ψ (boostSpatialNull g.rot⁻¹ q) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialNull g.rot⁻¹) (measurePreserving_boostSpatialNull g.rot⁻¹) ψ
  filter_upwards [(memLp_massless_mul k g φ).coeFn_toLp, Lp.coeFn_compMeasurePreserving ψ (measurePreserving_boostSpatialNull g.rot⁻¹)] with q hq1 hq2
  exact hq1.trans (congr_arg (wignerMasslessMultiplier k g q * ·) hq2)
private lemma ae_ne_zero_lorentzNullMeasure : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 := by rw [ae_iff]; simp
private lemma wignerMasslessL2Op_one (k : ℤ) : wignerMasslessL2Op k 1 = LinearIsometry.id := by
  refine LinearIsometry.ext fun ψ => Lp.ext ?_
  filter_upwards [wignerMasslessL2Op_coeFn k 1 ψ, ae_ne_zero_lorentzNullMeasure] with q hq hq0
  change (wignerMasslessL2Op k 1 ψ) q = ψ q; rw [hq]
  have hrot : (1 : PoincareCover).rot = 1 := rfl; have htrans : (1 : PoincareCover).trans = 0 := rfl
  simp only [wignerMasslessMultiplier, hq0, ↓reduceDIte, htrans, minkDot_zero_left, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, hrot, inv_one, boostSpatialNull_one, id_eq, wignerPhaseCircle_one, _root_.one_zpow, Circle.coe_one]
private lemma wignerMasslessL2Op_mul (k : ℤ) (g₁ g₂ : PoincareCover) :
    wignerMasslessL2Op k (g₁ * g₂) = (wignerMasslessL2Op k g₁).comp (wignerMasslessL2Op k g₂) := by
  refine LinearIsometry.ext fun ψ => Lp.ext ?_
  filter_upwards [wignerMasslessL2Op_coeFn k (g₁ * g₂) ψ, wignerMasslessL2Op_coeFn k g₁ (wignerMasslessL2Op k g₂ ψ),
    (measurePreserving_boostSpatialNull g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (wignerMasslessL2Op_coeFn k g₂ ψ),
    ae_ne_zero_lorentzNullMeasure] with q hq12 hq1 hq2 hq0
  simp only [Function.comp_apply] at hq2
  change (wignerMasslessL2Op k (g₁ * g₂) ψ) q = (wignerMasslessL2Op k g₁ (wignerMasslessL2Op k g₂ ψ)) q; rw [hq12, hq1, hq2]
  have hq1_ne : boostSpatialNull g₁.rot⁻¹ q ≠ 0 := boostSpatialNull_ne_zero g₁.rot⁻¹ hq0
  have hq2_ne : boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q) ≠ 0 := boostSpatialNull_ne_zero g₂.rot⁻¹ hq1_ne
  set p := lightConeChart q hq0; set p₁ := sl2ActLightCone g₁.rot⁻¹ p; set p₂ := sl2ActLightCone g₂.rot⁻¹ p₁
  have hq1_chart : lightConeChart (boostSpatialNull g₁.rot⁻¹ q) hq1_ne = p₁ := lightConeChart_boostSpatialNull g₁.rot⁻¹ hq0
  have hq12_pt : boostSpatialNull (g₁ * g₂).rot⁻¹ q = boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q) := by
    change boostSpatialNull (g₁.rot * g₂.rot)⁻¹ q = _; rw [_root_.mul_inv_rev, boostSpatialNull_mul]; rfl
  have hq2_chart : lightConeChart (boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q)) hq2_ne = p₂ := by
    rw [lightConeChart_boostSpatialNull g₂.rot⁻¹ hq1_ne, hq1_chart]
  have hp1_eq : sl2ActLightCone g₂.rot p₂ = p₁ := by simp only [p₂, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]
  have hwig : wignerPhaseCircle (g₁ * g₂).rot p₂ = wignerPhaseCircle g₁.rot p₁ * wignerPhaseCircle g₂.rot p₂ := by
    change wignerPhaseCircle (g₁.rot * g₂.rot) p₂ = _; rw [wignerPhaseCircle_mul, hp1_eq]
  have hexp : Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) =
      Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) * Complex.exp (I * (minkDot g₂.trans p₁.1 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) p.1 : ℂ) = _
    rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; change I * ((minkDot g₁.trans p.1 : ℂ) + (minkDot g₂.trans p₁.1 : ℂ)) = _; ring
  have hq12_chart : lightConeChart (boostSpatialNull (g₁ * g₂).rot⁻¹ q) (boostSpatialNull_ne_zero (g₁ * g₂).rot⁻¹ hq0) = p₂ := by
    simp_rw [hq12_pt]; exact hq2_chart
  simp only [wignerMasslessMultiplier, hq0, hq1_ne, ↓reduceDIte]
  rw [hq12_chart, hq1_chart, hq2_chart, hq12_pt, hexp, hwig, mul_zpow, Circle.coe_mul]; ring

/-- **Wigner's Genuine Unitary Massless Helicity-`(k/2)` `L²` Representation of `PoincareCover`.** -/
def wignerMasslessL2Rep (k : ℤ) : PoincareCover →* (WignerMasslessL2 →ₗᵢ[ℂ] WignerMasslessL2) where
  toFun := wignerMasslessL2Op k; map_one' := wignerMasslessL2Op_one k; map_mul' := wignerMasslessL2Op_mul k
theorem wignerMasslessL2Rep_inner (k : ℤ) (g : PoincareCover) (ψ φ : WignerMasslessL2) :
    ⟪wignerMasslessL2Rep k g ψ, wignerMasslessL2Rep k g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := (wignerMasslessL2Rep k g).inner_map_map ψ φ
theorem wignerMasslessL2Rep_norm (k : ℤ) (g : PoincareCover) (ψ : WignerMasslessL2) :
    ‖wignerMasslessL2Rep k g ψ‖ = ‖ψ‖ := (wignerMasslessL2Rep k g).norm_map ψ
theorem wignerMasslessL2Rep_neg_one (k : ℤ) (ψ : WignerMasslessL2) :
    wignerMasslessL2Rep k (poincareRot (-1)) ψ = ((-1 : ℂ) ^ k) • ψ := by
  apply Lp.ext
  have hneg_inv : (-1 : SL2C)⁻¹ = -1 := inv_eq_of_mul_eq_one_left (Subtype.ext (by change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1; simp))
  have hboost : boostSpatialNull (-1 : SL2C) = id := funext fun q =>
    if hq : q = 0 then by subst hq; simp else by simp [boostSpatialNull, hq, sl2ActLightCone_neg_one, spatialOfLightCone_lightConeChart]
  filter_upwards [wignerMasslessL2Op_coeFn k (poincareRot (-1)) ψ, Lp.coeFn_smul ((-1 : ℂ) ^ k) ψ, ae_ne_zero_lorentzNullMeasure] with q hq hsmul hq0
  rw [hsmul, Pi.smul_apply, smul_eq_mul]; change (wignerMasslessL2Op k (poincareRot (-1)) ψ) q = _; rw [hq]
  simp only [wignerMasslessMultiplier, poincareRot, hneg_inv, hboost, id_eq, hq0, ↓reduceDIte, minkDot_zero_left,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, wignerPhaseCircle_neg_one, Circle.coe_zpow, Circle.coe_neg, Circle.coe_one]

/-! ### Section 4: Strong Continuity of Spacetime Translations & Non-Vacuity Wavepacket -/

private lemma wignerMasslessL2Rep_trans_coeFn (k : ℤ) (a : Momentum) (ψ : WignerMasslessL2) :
    wignerMasslessL2Rep k (poincareTrans a) ψ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) * ψ q := by
  filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans a) ψ, ae_ne_zero_lorentzNullMeasure] with q hq hq0
  change (wignerMasslessL2Op k (poincareTrans a) ψ) q = _; rw [hq]; simp [wignerMasslessMultiplier, poincareTrans, hq0, wignerPhaseCircle_one, lightConeChart]

/-- **Strong Continuity of Spacetime Translations:** `a ↦ U_k(poincareTrans a) ψ` is continuous in `L²`. -/
theorem wignerMasslessL2Rep_trans_continuous (k : ℤ) (ψ : WignerMasslessL2) :
    Continuous fun a : Momentum => wignerMasslessL2Rep k (poincareTrans a) ψ := by
  refine continuous_iff_seqContinuous.mpr fun a a₀ ha => ?_; rw [tendsto_iff_norm_sub_tendsto_zero]; set μ := lorentzNullMeasure
  let F : ℕ → (Fin 3 → ℝ) → ℝ := fun n q =>
    ‖(Complex.exp (I * (minkDot (a n) (lightConeVec q) : ℂ)) - Complex.exp (I * (minkDot a₀ (lightConeVec q) : ℂ))) * ψ q‖ ^ 2
  have hnorm_sq : ∀ n, ‖wignerMasslessL2Rep k (poincareTrans (a n)) ψ - wignerMasslessL2Rep k (poincareTrans a₀) ψ‖ ^ 2 = ∫ q, F n q ∂μ := fun n => by
    let δ := wignerMasslessL2Rep k (poincareTrans (a n)) ψ - wignerMasslessL2Rep k (poincareTrans a₀) ψ
    have h1 : ‖δ‖ ^ 2 = ∫ q, ‖δ q‖ ^ 2 ∂μ := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
    rw [h1]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wignerMasslessL2Rep k (poincareTrans (a n)) ψ) (wignerMasslessL2Rep k (poincareTrans a₀) ψ),
      wignerMasslessL2Rep_trans_coeFn k (a n) ψ, wignerMasslessL2Rep_trans_coeFn k a₀ ψ] with q hsub han ha0
    simp only [δ, F, hsub, Pi.sub_apply, han, ha0, sub_mul]
  have hmeas : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_lightConeVec (a n))))).sub
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_lightConeVec a₀))))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable ψ)).norm).pow 2
  have hbound_int : Integrable (fun q => 4 * ‖ψ q‖ ^ 2) μ :=
    ((by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re :
      Integrable (fun q => ‖ψ q‖ ^ 2) μ)).const_mul 4
  have hbound : ∀ n, ∀ᵐ q ∂μ, ‖F n q‖ ≤ 4 * ‖ψ q‖ ^ 2 := fun n => ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [norm_mul, mul_pow]
    set z₁ := Complex.exp (I * (minkDot (a n) (lightConeVec q) : ℂ)); set z₂ := Complex.exp (I * (minkDot a₀ (lightConeVec q) : ℂ))
    have h1 : ‖z₁‖ = 1 := by simp [z₁];
    have h2 : ‖z₂‖ = 1 := by simp [z₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_sub_le z₁ z₂, norm_nonneg (z₁ - z₂)]) (sq_nonneg _)
  have hlim : ∀ᵐ q ∂μ, Filter.Tendsto (fun n => F n q) Filter.atTop (nhds 0) := ae_of_all _ fun q => by
    have hdot : Continuous fun b : Momentum => minkDot b (lightConeVec q) := by
      unfold minkDot; exact ((((continuous_apply (0 : Fin 4)).mul continuous_const).sub ((continuous_apply (1 : Fin 4)).mul continuous_const)).sub
        ((continuous_apply (2 : Fin 4)).mul continuous_const)).sub ((continuous_apply (3 : Fin 4)).mul continuous_const)
    have hcont_b : Continuous fun b : Momentum =>
        ‖(Complex.exp (I * (minkDot b (lightConeVec q) : ℂ)) - Complex.exp (I * (minkDot a₀ (lightConeVec q) : ℂ))) * ψ q‖ ^ 2 :=
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).sub continuous_const).mul continuous_const).norm).pow 2
    simpa [F, Function.comp_def] using hcont_b.continuousAt.tendsto.comp ha
  have htend_sq : Filter.Tendsto (fun n => ‖wignerMasslessL2Rep k (poincareTrans (a n)) ψ -
      wignerMasslessL2Rep k (poincareTrans a₀) ψ‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence (fun q => 4 * ‖ψ q‖ ^ 2) hmeas hbound_int hbound hlim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

/-- Explicit smooth `L²` massless wavepacket `q ↦ ‖q‖ exp(-∑ i, q_i²)` in `WignerMasslessL2`. -/
def nullWaveFn (q : Fin 3 → ℝ) : ℂ := Complex.ofReal (lightConeEnergy q * Real.exp (-(∑ i : Fin 3, q i ^ 2)))
lemma nullWaveFn_norm (q : Fin 3 → ℝ) : ‖nullWaveFn q‖ = lightConeEnergy q * Real.exp (-(∑ i : Fin 3, q i ^ 2)) := by
  simp only [nullWaveFn, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (lightConeEnergy_nonneg q) (Real.exp_pos _).le)]
lemma continuous_nullWaveFn : Continuous nullWaveFn :=
  Complex.continuous_ofReal.comp
    (continuous_lightConeEnergy.mul (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg))
lemma nullWaveFn_memLp : MemLp nullWaveFn 2 lorentzNullMeasure := by
  refine ⟨continuous_nullWaveFn.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]; simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hmul := lintegral_withDensity_eq_lintegral_mul volume measurable_invNullEnergyDensity.ennreal_ofReal (continuous_nullWaveFn.measurable.enorm.pow_const (2 : ℝ))
  change (∫⁻ q, ‖nullWaveFn q‖ₑ ^ (2 : ℝ) ∂(volume.withDensity fun q => ENNReal.ofReal (invNullEnergyDensity q))) ≠ ∞
  rw [hmul]; dsimp only [Pi.mul_apply]
  have hint_gauss : Integrable (fun q : Fin 3 → ℝ => (1 / 2 : ℝ) * ∏ i : Fin 3, Real.exp (-1 * q i ^ 2)) volume := by
    refine Integrable.const_mul ?_ (1 / 2 : ℝ); rw [volume_pi]
    exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-1 * x ^ 2)) fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hle : ∀ q : Fin 3 → ℝ, ENNReal.ofReal (invNullEnergyDensity q) * ‖nullWaveFn q‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∏ i : Fin 3, Real.exp (-1 * q i ^ 2)) := fun q => by
    have h1 : ‖nullWaveFn q‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖nullWaveFn q‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h1, ← ENNReal.ofReal_mul (invNullEnergyDensity_nonneg q)]
    refine ENNReal.ofReal_le_ofReal ?_; by_cases hq : q = 0
    · subst hq; simp only [invNullEnergyDensity, ↓reduceIte, zero_mul]; exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    · have hE : 0 < lightConeEnergy q := lightConeEnergy_pos hq
      have hprod : ∏ i : Fin 3, Real.exp (-1 * q i ^ 2) = Real.exp (-(∑ i : Fin 3, q i ^ 2)) := by rw [← Real.exp_sum]; congr 1; simp [Finset.sum_neg_distrib]
      have hbound_r : lightConeEnergy q ≤ Real.exp (∑ i : Fin 3, q i ^ 2) := by
        by_cases hr : lightConeEnergy q ≤ 1
        · exact hr.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (lightConeEnergy_sq_arg_nonneg q))
        · push Not at hr; have hsq : lightConeEnergy q ≤ lightConeEnergy q ^ 2 := by nlinarith
          rw [lightConeEnergy_sq] at hsq; exact hsq.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      have hsimp : invNullEnergyDensity q * ‖nullWaveFn q‖ ^ 2 = (1 / 2 : ℝ) * lightConeEnergy q * Real.exp (-2 * ∑ i : Fin 3, q i ^ 2) := by
        simp only [invNullEnergyDensity, hq, ↓reduceIte, nullWaveFn_norm]; rw [mul_pow, ← Real.exp_nat_mul]; push_cast
        rw [show Real.exp (2 * -(∑ i : Fin 3, q i ^ 2)) = Real.exp (-2 * ∑ i : Fin 3, q i ^ 2) by congr 1; ring]; field_simp [hE.ne']
      rw [hsimp, hprod]
      calc (1 / 2 : ℝ) * lightConeEnergy q * Real.exp (-2 * ∑ i : Fin 3, q i ^ 2)
          ≤ (1 / 2 : ℝ) * Real.exp (∑ i : Fin 3, q i ^ 2) * Real.exp (-2 * ∑ i : Fin 3, q i ^ 2) := by gcongr
        _ = (1 / 2 : ℝ) * Real.exp (-(∑ i : Fin 3, q i ^ 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlt : ∫⁻ q : Fin 3 → ℝ, ENNReal.ofReal ((1 / 2 : ℝ) * ∏ i : Fin 3, Real.exp (-1 * q i ^ 2)) ∂volume < ∞ := by
    simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))] using hint_gauss.hasFiniteIntegral
  exact ((lintegral_mono hle).trans_lt hlt).ne
def nullWavepacket : WignerMasslessL2 := nullWaveFn_memLp.toLp nullWaveFn
theorem nullWavepacket_ne_zero : nullWavepacket ≠ 0 := fun h0 => by
  have hae : nullWaveFn =ᵐ[lorentzNullMeasure] 0 := by
    have h1 := nullWaveFn_memLp.coeFn_toLp; rw [show nullWaveFn_memLp.toLp nullWaveFn = 0 from h0] at h1; exact h1.symm.trans (Lp.coeFn_zero ℂ 2 lorentzNullMeasure)
  let c : Fin 3 → ℝ := ![1, 0, 0]
  have hball_ne : ∀ q ∈ Metric.ball c (1 / 2), q ≠ 0 := fun q hq hq0 => by
    subst hq0; rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hq; have h0' := hq 0; simp [c, Real.dist_eq] at h0'; linarith
  have hsub : Metric.ball c (1 / 2) ⊆ {q : Fin 3 → ℝ | nullWaveFn q ≠ 0} := fun q hq hzero => by
    have hn := nullWaveFn_norm q; rw [hzero, norm_zero] at hn; exact (mul_pos (lightConeEnergy_pos (hball_ne q hq)) (Real.exp_pos _)).ne' hn.symm
  have hball_pos : (0 : ℝ≥0∞) < lorentzNullMeasure (Metric.ball c (1 / 2)) := by
    rw [lorentzNullMeasure, withDensity_apply _ measurableSet_ball]; refine (setLIntegral_pos_iff measurable_invNullEnergyDensity.ennreal_ofReal).mpr ?_
    exact (Metric.measure_ball_pos volume c (by norm_num)).trans_le (measure_mono fun q hq => ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos (hball_ne q hq))).ne', hq⟩)
  exact hball_pos.ne' (measure_mono_null hsub hae)
theorem nullWavepacket_norm_pos : 0 < ‖nullWavepacket‖ := norm_pos_iff.mpr nullWavepacket_ne_zero

/-! ### Section 5: Master Summary Theorem & Sanity Checks -/

/-- **Master Theorem for Wigner's Massless `L²(C₀⁺, d³p / 2‖p⃗‖)` Unitary Helicity Representations.** -/
theorem wigner_massless_l2_representations_master (k : ℤ) :
    (∀ A {q : Fin 3 → ℝ}, q ≠ 0 → (boostJacNull A q).det = lightConeEnergy (boostSpatialNull A q) / lightConeEnergy q) ∧
    (∀ A, Measure.map (boostSpatialNull A) lorentzNullMeasure = lorentzNullMeasure) ∧
    CompleteSpace WignerMasslessL2 ∧ TopologicalSpace.SeparableSpace WignerMasslessL2 ∧
    (∀ g (ψ φ : WignerMasslessL2), ⟪wignerMasslessL2Rep k g ψ, wignerMasslessL2Rep k g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧
    (∀ ψ : WignerMasslessL2, wignerMasslessL2Rep k (poincareRot (-1)) ψ = ((-1 : ℂ) ^ k) • ψ) ∧
    (∀ ψ : WignerMasslessL2, Continuous fun a : Momentum => wignerMasslessL2Rep k (poincareTrans a) ψ) ∧
    (0 < ‖nullWavepacket‖) ∧ (∀ q₀ : Fin 3 → ℝ, lorentzNullMeasure {q₀} = 0) :=
  ⟨fun A _ hq => boostJacNull_det A hq, lorentzNullMeasure_map_boostSpatialNull, wignerMasslessL2_complete,
   wignerMasslessL2_separable, wignerMasslessL2Rep_inner k, wignerMasslessL2Rep_neg_one k,
   wignerMasslessL2Rep_trans_continuous k, nullWavepacket_norm_pos, lorentzNullMeasure_singleton⟩

/-- Sanity checks: photon (`k = ±2`, boson parity `+1`) and Weyl neutrino (`k = ±1`, fermion parity `-1`). -/
example (ψ : WignerMasslessL2) :
    wignerMasslessL2Rep 2 (poincareRot (-1)) ψ = ψ ∧ wignerMasslessL2Rep 1 (poincareRot (-1)) ψ = -ψ :=
  ⟨by simpa using wignerMasslessL2Rep_neg_one 2 ψ, by simpa using wignerMasslessL2Rep_neg_one 1 ψ⟩

end
end EverythingIsALie.Spacetime.Wigner