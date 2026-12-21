/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.LorentzSL2CSpinorBridge
import EverythingIsALie.Spacetime.Wigner.InducedRepresentations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Wigner's Genuine `L²(H_m⁺, d³p / 2E)` Unitary Massive Poincaré Representations

1. **Mass-Shell Chart & Lorentz-Invariant Measure `d³p / (2 E_m(p⃗))`:** Parametrization `massShellChart`,
   spatial boost diffeomorphism `boostSpatial`, exact Jacobian determinant `det D(boostSpatial A)(q) = E_m(A q) / E_m(q)`,
   and exact invariance `Measure.map (boostSpatial hm A) (lorentzInvMeasure m) = lorentzInvMeasure m`.
2. **Separable Hilbert Space `WignerMassiveL2 m n`:** Orthonormal rescaling `spinEquiv n : SpinRep n ≃ₗ[ℂ] SpinHilb n`
   matching `spinInner n`, and complete separable `L²` space `MeasureTheory.Lp (SpinHilb n) 2 (lorentzInvMeasure m)`.
3. **Unitary `PoincareCover` Representation:** Exact homomorphism `wignerMassiveL2Rep hm n` into linear isometries,
   preserving `⟪·, ·⟫_ℂ` and `‖·‖`, with global `(-1)^n` boson–fermion parity.
4. **Strong Continuity of Translations & Non-Vacuity:** Dominated-convergence continuity of `a ↦ U(poincareTrans a) ψ`,
   explicit nonzero Gaussian wavepacket `gaussianWavepacket hm`, and vanishing singleton measure.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Mass-Shell Chart, Spatial Boosts, & Lorentz-Invariant Measure `d³p / (2 E_m)` -/

/-- On-shell relativistic energy `E_m(q) = √(m² + ∑ i, q_i²)` on spatial momentum `q : Fin 3 → ℝ`. -/
def massShellEnergy (m : ℝ) (q : Fin 3 → ℝ) : ℝ := Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2)

lemma massShellEnergy_sq_arg_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < m ^ 2 + ∑ i : Fin 3, q i ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem massShellEnergy_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < massShellEnergy m q :=
  Real.sqrt_pos.mpr (massShellEnergy_sq_arg_pos hm q)
theorem massShellEnergy_ge {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : m ≤ massShellEnergy m q :=
  (Real.sqrt_sq hm.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
lemma continuous_massShellEnergy (m : ℝ) : Continuous (massShellEnergy m) :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))

/-- Spatial parametrization `massShellChart : (Fin 3 → ℝ) → MassShell m` and its inverse. -/
def massShellChart {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : MassShell m := massShellOfSpatial hm q
def spatialOfMassShell {m : ℝ} (p : MassShell m) : Fin 3 → ℝ := fun i => p.1 i.succ
lemma massShellChart_zero {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : (massShellChart hm q).1 0 = massShellEnergy m q := by
  simp only [massShellChart, massShellOfSpatial, massShellEnergy, Matrix.cons_val_zero, Fin.sum_univ_three]; ring_nf
lemma massShellChart_succ {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (i : Fin 3) : (massShellChart hm q).1 i.succ = q i := by fin_cases i <;> rfl
theorem spatialOfMassShell_massShellChart {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    spatialOfMassShell (massShellChart hm q) = q := funext fun i => massShellChart_succ hm q i
theorem massShellChart_spatialOfMassShell {m : ℝ} (hm : 0 < m) (p : MassShell m) :
    massShellChart hm (spatialOfMassShell p) = p := by
  apply Subtype.ext; ext μ; fin_cases μ
  · change (massShellChart hm (spatialOfMassShell p)).1 0 = p.1 0
    rw [massShellChart_zero, massShellEnergy, Fin.sum_univ_three]
    have hsq : p.1 0 ^ 2 = m ^ 2 + (spatialOfMassShell p 0 ^ 2 + spatialOfMassShell p 1 ^ 2 + spatialOfMassShell p 2 ^ 2) := by
      have h := p.2.1; rw [minkNormSq_eq] at h; change p.1 0 ^ 2 = m ^ 2 + (p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2); linarith
    rw [← hsq, Real.sqrt_sq p.2.2.le]
  · exact massShellChart_succ hm _ 0
  · exact massShellChart_succ hm _ 1
  · exact massShellChart_succ hm _ 2

/-- Relativistic invariant density `1 / (2 E_m(q))` and Lorentz-invariant measure `d³q / (2 E_m(q))`. -/
def invEnergyDensity (m : ℝ) (q : Fin 3 → ℝ) : ℝ := 1 / (2 * massShellEnergy m q)
def lorentzInvMeasure (m : ℝ) : Measure (Fin 3 → ℝ) := volume.withDensity fun q => ENNReal.ofReal (invEnergyDensity m q)
lemma invEnergyDensity_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < invEnergyDensity m q :=
  one_div_pos.mpr (mul_pos two_pos (massShellEnergy_pos hm q))
lemma invEnergyDensity_le {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : invEnergyDensity m q ≤ 1 / (2 * m) :=
  one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (massShellEnergy_ge hm q) (by norm_num))
lemma continuous_invEnergyDensity {m : ℝ} (hm : 0 < m) : Continuous (invEnergyDensity m) :=
  continuous_const.div (continuous_const.mul (continuous_massShellEnergy m)) fun q => (mul_pos two_pos (massShellEnergy_pos hm q)).ne'
instance lorentzInvMeasure_sigmaFinite (m : ℝ) : SigmaFinite (lorentzInvMeasure m) := by unfold lorentzInvMeasure; infer_instance
instance lorentzInvMeasure_sFinite (m : ℝ) : SFinite (lorentzInvMeasure m) := by unfold lorentzInvMeasure; infer_instance
instance lorentzInvMeasure_nullSingletonClass (m : ℝ) : NullSingletonClass (lorentzInvMeasure m) := by unfold lorentzInvMeasure; infer_instance
theorem lorentzInvMeasure_singleton (m : ℝ) (q₀ : Fin 3 → ℝ) : lorentzInvMeasure m {q₀} = 0 := measure_singleton q₀
theorem lorentzInvMeasure_real_singleton (m : ℝ) (q₀ : Fin 3 → ℝ) : (lorentzInvMeasure m).real {q₀} = 0 := by simp [Measure.real]
lemma lorentzInvMeasure_le_volume {m : ℝ} (hm : 0 < m) :
    lorentzInvMeasure m ≤ ENNReal.ofReal (1 / (2 * m)) • (volume : Measure (Fin 3 → ℝ)) := fun s => by
  have h1 : lorentzInvMeasure m s ≤ (volume.withDensity fun _ => ENNReal.ofReal (1 / (2 * m))) s :=
    withDensity_mono (ae_of_all _ fun q => ENNReal.ofReal_le_ofReal (invEnergyDensity_le hm q)) s
  simpa [withDensity_const] using h1

/-- Spatial Lorentz boost diffeomorphism `boostSpatial hm A : (Fin 3 → ℝ) → (Fin 3 → ℝ)`. -/
def boostSpatial {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  spatialOfMassShell (sl2ActMassShell A (massShellChart hm q))
@[simp] theorem boostSpatial_one {m : ℝ} (hm : 0 < m) : boostSpatial hm 1 = id :=
  funext fun q => by simp only [boostSpatial, sl2ActMassShell_one, spatialOfMassShell_massShellChart, id_eq]
@[simp] theorem boostSpatial_mul {m : ℝ} (hm : 0 < m) (A B : SL2C) :
    boostSpatial hm (A * B) = boostSpatial hm A ∘ boostSpatial hm B :=
  funext fun q => by simp only [boostSpatial, Function.comp_apply, massShellChart_spatialOfMassShell, sl2ActMassShell_mul]
theorem boostSpatial_bijective {m : ℝ} (hm : 0 < m) (A : SL2C) : Function.Bijective (boostSpatial hm A) :=
  ⟨fun _ _ h => by
      have h' := congr_arg (boostSpatial hm A⁻¹) h
      simp_rw [← Function.comp_apply (f := boostSpatial hm A⁻¹), ← boostSpatial_mul, inv_mul_cancel, boostSpatial_one] at h'; exact h',
   fun q => ⟨boostSpatial hm A⁻¹ q, by
      rw [← Function.comp_apply (f := boostSpatial hm A), ← boostSpatial_mul, mul_inv_cancel, boostSpatial_one]; rfl⟩⟩
lemma boostSpatial_apply {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) (i : Fin 3) :
    boostSpatial hm A q i = lorentzMat A i.succ 0 * massShellEnergy m q + ∑ j : Fin 3, lorentzMat A i.succ j.succ * q j := by
  change (sl2Act A (massShellChart hm q).1) i.succ = _
  rw [← lorentzMat_mulVec_eq_sl2Act, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, massShellChart_zero]; simp only [massShellChart_succ]
lemma continuous_boostSpatial {m : ℝ} (hm : 0 < m) (A : SL2C) : Continuous (boostSpatial hm A) :=
  continuous_pi fun i => by
    simp_rw [boostSpatial_apply hm A _ i]
    exact (continuous_const.mul (continuous_massShellEnergy m)).add (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))

/-- Explicit `3 × 3` Jacobian matrix `J_{ij} = Λ_{i0} (q_j / E(q)) + Λ_{ij}` of `boostSpatial hm A`. -/
def boostJac (m : ℝ) (A : SL2C) (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => lorentzMat A i.succ 0 * (q j / massShellEnergy m q) + lorentzMat A i.succ j.succ

private lemma hasFDerivAt_massShellEnergy {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    HasFDerivAt (massShellEnergy m)
      (∑ j : Fin 3, (q j / massShellEnergy m q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) q := by
  have hsum : HasFDerivAt (fun x : Fin 3 → ℝ => m ^ 2 + ∑ j : Fin 3, x j ^ 2)
      (∑ j : Fin 3, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) q := by
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) (x := q) (A := fun j : Fin 3 => fun x : Fin 3 → ℝ => x j ^ 2)
      (A' := fun j : Fin 3 => (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      fun j _ => by simpa [mul_comm] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt (x := q)).pow 2
    simpa only [zero_add] using (hasFDerivAt_const (m ^ 2) q).fun_add h1
  have hcomp := (Real.hasDerivAt_sqrt (massShellEnergy_sq_arg_pos hm q).ne').hasFDerivAt.comp q hsum
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2)))).comp
      (∑ j : Fin 3, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) =
      ∑ j : Fin 3, (q j / massShellEnergy m q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j := by
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul, massShellEnergy]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hE : Real.sqrt (m ^ 2 + ∑ i : Fin 3, q i ^ 2) ≠ 0 := (massShellEnergy_pos hm q).ne'; field_simp [hE]
  rwa [heq] at hcomp

private lemma hasFDerivAt_boostSpatial {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) :
    HasFDerivAt (boostSpatial hm A) (Matrix.toLin' (boostJac m A q)).toContinuousLinearMap q := by
  let L := (Matrix.toLin' (boostJac m A q)).toContinuousLinearMap
  have hpi : HasFDerivAt (boostSpatial hm A)
      (ContinuousLinearMap.pi fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L) q := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hE := (hasFDerivAt_massShellEnergy hm q).const_mul (lorentzMat A i.succ 0)
    have hlin := HasFDerivAt.fun_sum (u := Finset.univ) (x := q)
      (A := fun j : Fin 3 => fun x : Fin 3 → ℝ => lorentzMat A i.succ j.succ * x j)
      (A' := fun j : Fin 3 => lorentzMat A i.succ j.succ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      fun j _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).const_mul (lorentzMat A i.succ j.succ)
    convert (hE.add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => boostSpatial_apply hm A x i) using 1
    ext v; simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, boostJac, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have heq : ContinuousLinearMap.pi (fun i : Fin 3 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L) = L := by
    ext v i; rfl
  rwa [heq] at hpi

/-- Exact Jacobian determinant identity `det(boostJac A q) = E_m(boostSpatial A q) / E_m(q)`. -/
theorem boostJac_det {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) :
    (boostJac m A q).det = massShellEnergy m (boostSpatial hm A q) / massShellEnergy m q := by
  set Λ := lorentzMat A; set p : Fin 4 → ℝ := (massShellChart hm q).1; set p' : Fin 4 → ℝ := Λ *ᵥ p
  set E := massShellEnergy m q; set E' := massShellEnergy m (boostSpatial hm A q)
  have hE : E ≠ 0 := (massShellEnergy_pos hm q).ne'; have hp0 : p 0 = E := massShellChart_zero hm q
  have hp'0 : p' 0 = E' := by
    change (Λ *ᵥ (massShellChart hm q).1) 0 = massShellEnergy m (boostSpatial hm A q)
    rw [lorentzMat_mulVec_eq_sl2Act, ← massShellChart_zero hm, boostSpatial, massShellChart_spatialOfMassShell]; rfl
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
      have hpj : p j.succ = q j := massShellChart_succ hm q j
      rw [hB0, hBjj, hneg, hpj, hp0]; simp only [etaDiag, Matrix.cons_val_zero]; field_simp [hE]; ring
  have hM_sub : (R * Λ * B).submatrix Fin.succ Fin.succ = boostJac m A q := by
    ext i j; rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hrow_succ]; simp only [hrow_succ]
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [B, Fin.succ_ne_zero, hkj]) (by simp)]
    have hB0 : B 0 j.succ = q j / E := by simp [B, Fin.succ_ne_zero]
    have hBjj : B j.succ j.succ = 1 := by simp [B, Fin.succ_ne_zero]
    rw [hB0, hBjj, mul_one]; rfl
  have hM_det : (R * Λ * B).det = E * (boostJac m A q).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hM_row0 0]
    simp only [↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM_sub]
    rw [Finset.sum_eq_zero fun j _ => by rw [hM_row0 j.succ]; simp [Fin.succ_ne_zero], add_zero]
  have hM_det' : (R * Λ * B).det = E' := by rw [Matrix.det_mul, Matrix.det_mul, hR_det, lorentzMat_det A, hB_det]; ring
  exact eq_div_of_mul_eq hE (by rw [mul_comm, ← hM_det, hM_det'])

/-- **Exact Lorentz Invariance of `d³p / (2 E_m(p⃗))`:** pushforward under `boostSpatial hm A` preserves `lorentzInvMeasure m`. -/
theorem lorentzInvMeasure_map_boostSpatial {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Measure.map (boostSpatial hm A) (lorentzInvMeasure m) = lorentzInvMeasure m := by
  have hmeas : Measurable (boostSpatial hm A) := (continuous_boostSpatial hm A).measurable
  have hbij := boostSpatial_bijective hm A
  refine Measure.ext fun t ht => ?_
  rw [Measure.map_apply hmeas ht, lorentzInvMeasure, withDensity_apply _ (hmeas ht), withDensity_apply _ ht]
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hmeas ht)
    (fun q _ => (hasFDerivAt_boostSpatial hm A q).hasFDerivWithinAt) hbij.1.injOn (fun q' => ENNReal.ofReal (invEnergyDensity m q'))
  rw [Set.image_preimage_eq t hbij.2] at hchg; rw [hchg]
  refine setLIntegral_congr_fun (hmeas ht) fun q _ => ?_
  have hdet : ((Matrix.toLin' (boostJac m A q)).toContinuousLinearMap).det =
      massShellEnergy m (boostSpatial hm A q) / massShellEnergy m q := by
    change LinearMap.det (Matrix.toLin' (boostJac m A q)) = _; rw [LinearMap.det_toLin', boostJac_det hm A q]
  have hpos : 0 < massShellEnergy m (boostSpatial hm A q) / massShellEnergy m q := div_pos (massShellEnergy_pos hm _) (massShellEnergy_pos hm _)
  rw [hdet, abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le]; congr 1; unfold invEnergyDensity
  have hE1 : massShellEnergy m (boostSpatial hm A q) ≠ 0 := (massShellEnergy_pos hm _).ne'
  have hE2 : massShellEnergy m q ≠ 0 := (massShellEnergy_pos hm _).ne'; field_simp [hE1, hE2]

theorem measurePreserving_boostSpatial {m : ℝ} (hm : 0 < m) (A : SL2C) :
    MeasurePreserving (boostSpatial hm A) (lorentzInvMeasure m) (lorentzInvMeasure m) :=
  ⟨(continuous_boostSpatial hm A).measurable, lorentzInvMeasure_map_boostSpatial hm A⟩

/-! ### Section 2: Separable Spin Hilbert Space `SpinHilb n` & `WignerMassiveL2 m n` -/

/-- Standard `(n+1)`-dimensional complex Hilbert space carrying the spin-`j` (`n = 2j`) fiber. -/
abbrev SpinHilb (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))
def spinWeight (n : ℕ) (k : Fin (n + 1)) : ℝ := Real.sqrt ((k.1.factorial * (n - k.1).factorial : ℕ) : ℝ)
lemma spinWeight_pos (n : ℕ) (k : Fin (n + 1)) : 0 < spinWeight n k :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))

/-- Exact `ℂ`-linear equivalence `SpinRep n ≃ₗ[ℂ] SpinHilb n` transporting `spinInner n` to `⟪·, ·⟫_ℂ`. -/
def spinEquiv (n : ℕ) : SpinRep n ≃ₗ[ℂ] SpinHilb n where
  toFun c := WithLp.toLp 2 fun k => (spinWeight n k : ℂ) * c k
  invFun v := fun k => ((spinWeight n k : ℂ)⁻¹) * v.ofLp k
  map_add' _ _ := by ext k; simp [mul_add]
  map_smul' _ _ := by ext k; simp [mul_left_comm]
  left_inv c := funext fun k => by simp [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (spinWeight_pos n k).ne')]
  right_inv v := by ext k; simp [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (spinWeight_pos n k).ne')]
theorem spinEquiv_inner (n : ℕ) (c d : SpinRep n) : ⟪spinEquiv n c, spinEquiv n d⟫_ℂ = spinInner n c d := by
  rw [PiLp.inner_apply, spinInner]; refine Finset.sum_congr rfl fun k _ => ?_
  have hsq : ((spinWeight n k : ℂ) * (spinWeight n k : ℂ)) = ((k.1.factorial * (n - k.1).factorial : ℕ) : ℂ) := by
    exact_mod_cast (by rw [← sq, spinWeight, Real.sq_sqrt (Nat.cast_nonneg _)] : spinWeight n k * spinWeight n k = _)
  simp only [spinEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
  calc (spinWeight n k : ℂ) * d k * ((spinWeight n k : ℂ) * starRingEnd ℂ (c k))
      = ((spinWeight n k : ℂ) * (spinWeight n k : ℂ)) * starRingEnd ℂ (c k) * d k := by ring
    _ = ((k.1.factorial * (n - k.1).factorial : ℕ) : ℂ) * starRingEnd ℂ (c k) * d k := by rw [hsq]

/-- Unitary `SU(2)` spin-`j` representation transported to `SpinHilb n`. -/
def su2SpinHilbRep (n : ℕ) : SU2 →* (SpinHilb n →ₗᵢ[ℂ] SpinHilb n) where
  toFun A :=
    { toLinearMap := (spinEquiv n).toLinearMap.comp ((su2SpinRep n A).comp (spinEquiv n).symm.toLinearMap)
      norm_map' := fun v => by
        change ‖spinEquiv n (su2SpinRep n A ((spinEquiv n).symm v))‖ = ‖v‖
        have hinner : ⟪spinEquiv n (su2SpinRep n A ((spinEquiv n).symm v)),
            spinEquiv n (su2SpinRep n A ((spinEquiv n).symm v))⟫_ℂ = ⟪v, v⟫_ℂ := by
          rw [spinEquiv_inner, spinInner_su2_invariant, ← spinEquiv_inner, LinearEquiv.apply_symm_apply]
        have hsq : ‖spinEquiv n (su2SpinRep n A ((spinEquiv n).symm v))‖ ^ 2 = ‖v‖ ^ 2 := by
          simpa only [inner_self_eq_norm_sq] using congr_arg (RCLike.re (K := ℂ)) hinner
        nlinarith [norm_nonneg (spinEquiv n (su2SpinRep n A ((spinEquiv n).symm v))), norm_nonneg v] }
  map_one' := by ext v; simp
  map_mul' A B := by ext v; simp [map_mul]
theorem su2SpinHilbRep_neg_one (n : ℕ) (v : SpinHilb n) : su2SpinHilbRep n su2NegOne v = ((-1 : ℂ) ^ n) • v := by
  change spinEquiv n (su2SpinRep n su2NegOne ((spinEquiv n).symm v)) = _
  rw [su2SpinRep_neg_one, LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearEquiv.apply_symm_apply]

/-- Genuine separable Hilbert space `L²(ℝ³, d³p / (2 E_m(p⃗)); SpinHilb n)`. -/
abbrev WignerMassiveL2 (m : ℝ) (n : ℕ) := MeasureTheory.Lp (SpinHilb n) 2 (lorentzInvMeasure m)
theorem wignerMassiveL2_complete (m : ℝ) (n : ℕ) : CompleteSpace (WignerMassiveL2 m n) := inferInstance
theorem wignerMassiveL2_separable (m : ℝ) (n : ℕ) : TopologicalSpace.SeparableSpace (WignerMassiveL2 m n) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩; infer_instance

/-! ### Section 3: Unitary `PoincareCover` Representation on `WignerMassiveL2 m n` -/

private lemma continuous_matEndo_coeff (P : MvPolynomial (Fin 2) ℂ) :
    ∀ d : Fin 2 →₀ ℕ, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      MvPolynomial.coeff d (MvPolynomial.aeval
        ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1,
          MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1] P) := by
  refine MvPolynomial.induction_on (motive := fun P => ∀ d : Fin 2 →₀ ℕ, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      MvPolynomial.coeff d (MvPolynomial.aeval
        ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1,
          MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1] P)) P ?_ ?_ ?_
  · intro _ _; simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact continuous_const
  · intro _ _ ihp ihq d; simp only [map_add, MvPolynomial.coeff_add]; exact (ihp d).add (ihq d)
  · intro _ i ihp d
    have hent (r c : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M r c := (continuous_apply c).comp (continuous_apply r)
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]; refine continuous_finsetSum _ fun x _ => (ihp x.1).mul ?_
    fin_cases i
    · change Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ =>
        MvPolynomial.coeff x.2 (MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1)
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]; exact ((hent 0 0).mul continuous_const).add ((hent 1 0).mul continuous_const)
    · change Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ =>
        MvPolynomial.coeff x.2 (MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1)
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]; exact ((hent 0 1).mul continuous_const).add ((hent 1 1).mul continuous_const)
private lemma continuous_massShellChart_val {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 :=
  continuous_pi fun μ => by
    fin_cases μ
    · change Continuous fun q => (massShellChart hm q).1 0; simpa only [massShellChart_zero] using continuous_massShellEnergy m
    · change Continuous fun q => (massShellChart hm q).1 (0 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (0 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (1 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (1 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (2 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (2 : Fin 3)
private lemma continuous_massiveBoost_val {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 := by
  have hcomp (μ : Fin 4) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 μ := (continuous_apply μ).comp (continuous_massShellChart_val hm)
  have hden : Continuous fun q : Fin 3 → ℝ => (Real.sqrt (2 * m * ((massShellChart hm q).1 0 + m)) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul ((hcomp 0).add continuous_const)))).inv₀
      fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellChart hm q).2.2 hm))).ne'
  have hpauli : Continuous fun q : Fin 3 → ℝ => pauliMat (massShellChart hm q).1 :=
    continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j
      · exact Complex.continuous_ofReal.comp ((hcomp 0).add (hcomp 3))
      · exact (Complex.continuous_ofReal.comp (hcomp 1)).sub ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
      · exact (Complex.continuous_ofReal.comp (hcomp 1)).add ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
      · exact Complex.continuous_ofReal.comp ((hcomp 0).sub (hcomp 3))
  exact hden.smul (hpauli.add continuous_const)
private lemma continuous_wignerRot_val {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Continuous fun q : Fin 3 → ℝ => (wignerRot hm A (massShellChart hm q)).1 := by
  have hL := continuous_massiveBoost_val hm
  have hLA : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (sl2ActMassShell A (massShellChart hm q))).1 := by
    have heq : (fun q => (massiveBoost hm (sl2ActMassShell A (massShellChart hm q))).1) =
        fun q => (massiveBoost hm (massShellChart hm (boostSpatial hm A q))).1 := funext fun q => by rw [boostSpatial, massShellChart_spatialOfMassShell]
    rw [heq]; exact hL.comp (continuous_boostSpatial hm A)
  have hsl2_inv : ∀ B : SL2C, (B⁻¹).1 = Matrix.adjugate B.1 := fun B => by
    have h1 : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
    calc (B⁻¹).1 = (B⁻¹).1 * (B.1 * Matrix.adjugate B.1) := by rw [h1, Matrix.mul_one]
      _ = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
  have hent (r c : Fin 2) : Continuous fun q : Fin 3 → ℝ =>
      (massiveBoost hm (sl2ActMassShell A (massShellChart hm q))).1 r c := (continuous_apply c).comp ((continuous_apply r).comp hLA)
  have hinv : Continuous fun q : Fin 3 → ℝ => ((massiveBoost hm (sl2ActMassShell A (massShellChart hm q)))⁻¹).1 := by
    simp_rw [hsl2_inv]; refine continuous_pi fun i => continuous_pi fun j => ?_; fin_cases i <;> fin_cases j
    · exact (hent 1 1).congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 0 1).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 1 0).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 0 0).congr fun _ => by simp [Matrix.adjugate_fin_two]
  exact (hinv.mul continuous_const).mul hL

/-- Pointwise unitary fiber operator `e^{i a·p(q)} · D^{(j)}(W(A, A⁻¹ p(q)))` on `SpinHilb n`. -/
def wignerFiberUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (q : Fin 3 → ℝ) : SpinHilb n →ₗᵢ[ℂ] SpinHilb n where
  toLinearMap := Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) •
    (su2SpinHilbRep n (wignerRotSU2 hm g.rot (massShellChart hm (boostSpatial hm g.rot⁻¹ q)))).toLinearMap
  norm_map' v := by
    simp only [LinearMap.smul_apply, LinearIsometry.coe_toLinearMap, norm_smul,
      show ‖Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
      one_mul, LinearIsometry.norm_map]
private lemma continuous_minkDot_chart {m : ℝ} (hm : 0 < m) (b : Momentum) :
    Continuous fun q : Fin 3 → ℝ => minkDot b (massShellChart hm q).1 := by
  have hc (μ : Fin 4) := (continuous_apply μ).comp (continuous_massShellChart_val hm); unfold minkDot
  exact (((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3))
private lemma continuous_wignerFiberUnitary_apply {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (v : SpinHilb n) :
    Continuous fun q : Fin 3 → ℝ => wignerFiberUnitary hm n g q v :=
  (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_chart hm g.trans)))).smul
    (((spinEquiv n).toLinearMap.continuous_of_finiteDimensional).comp
      ((continuous_pi fun _ => continuous_matEndo_coeff (spinPoly n ((spinEquiv n).symm v)) _).comp
        ((continuous_wignerRot_val hm g.rot).comp (continuous_boostSpatial hm g.rot⁻¹))))
private lemma memLp_fiber_apply {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (φ : WignerMassiveL2 m n) :
    MemLp (fun q => wignerFiberUnitary hm n g q (φ q)) 2 (lorentzInvMeasure m) := by
  refine ⟨?_, ?_⟩
  · let e : Fin (n + 1) → SpinHilb n := fun k => WithLp.toLp 2 (Pi.single k (1 : ℂ))
    have hdecomp : ∀ q, wignerFiberUnitary hm n g q (φ q) = ∑ k : Fin (n + 1), ((φ q).ofLp k) • wignerFiberUnitary hm n g q (e k) := fun q => by
      have hv : φ q = ∑ k : Fin (n + 1), ((φ q).ofLp k) • e k := by ext j; simp [e, Pi.single_apply]
      conv_lhs => rw [hv]; simp [map_sum, map_smul]
    simp_rw [hdecomp]; refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ => ?_
    exact (((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℂ))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable φ)).smul (continuous_wignerFiberUnitary_apply hm n g (e k)).aestronglyMeasurable
  · rw [eLpNorm_congr_norm_ae (ae_of_all _ fun q => (wignerFiberUnitary hm n g q).norm_map (φ q))]; exact Lp.eLpNorm_lt_top φ

/-- Pointwise unitary multiplication operator `M(g)` and full `L²` operator `wignerMassiveL2Op hm n g`. -/
def wignerFiberMulOp {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) : WignerMassiveL2 m n →ₗᵢ[ℂ] WignerMassiveL2 m n where
  toLinearMap :=
    { toFun := fun φ => (memLp_fiber_apply hm n g φ).toLp _
      map_add' := fun φ₁ φ₂ => by
        let f₁ := (memLp_fiber_apply hm n g φ₁).toLp _; let f₂ := (memLp_fiber_apply hm n g φ₂).toLp _; apply Lp.ext
        filter_upwards [(memLp_fiber_apply hm n g (φ₁ + φ₂)).coeFn_toLp, (memLp_fiber_apply hm n g φ₁).coeFn_toLp,
          (memLp_fiber_apply hm n g φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add f₁ f₂] with q h12 h1 h2 ha1 ha2
        change ((memLp_fiber_apply hm n g (φ₁ + φ₂)).toLp _) q = (f₁ + f₂) q; rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2]
      map_smul' := fun c φ => by
        let f := (memLp_fiber_apply hm n g φ).toLp _; apply Lp.ext
        filter_upwards [(memLp_fiber_apply hm n g (c • φ)).coeFn_toLp, (memLp_fiber_apply hm n g φ).coeFn_toLp,
          Lp.coeFn_smul c φ, Lp.coeFn_smul c f] with q h1 h2 hs1 hs2
        change ((memLp_fiber_apply hm n g (c • φ)).toLp _) q = (c • f) q; rw [h1, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2] }
  norm_map' φ := by
    change ‖(memLp_fiber_apply hm n g φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => (wignerFiberUnitary hm n g q).norm_map (φ q)))
def wignerMassiveL2Op {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) : WignerMassiveL2 m n →ₗᵢ[ℂ] WignerMassiveL2 m n :=
  (wignerFiberMulOp hm n g).comp (Lp.compMeasurePreservingₗᵢ ℂ (boostSpatial hm g.rot⁻¹) (measurePreserving_boostSpatial hm g.rot⁻¹))
theorem wignerMassiveL2Op_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (ψ : WignerMassiveL2 m n) :
    wignerMassiveL2Op hm n g ψ =ᵐ[lorentzInvMeasure m] fun q => wignerFiberUnitary hm n g q (ψ (boostSpatial hm g.rot⁻¹ q)) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostSpatial hm g.rot⁻¹) (measurePreserving_boostSpatial hm g.rot⁻¹) ψ
  filter_upwards [(memLp_fiber_apply hm n g φ).coeFn_toLp, Lp.coeFn_compMeasurePreserving ψ (measurePreserving_boostSpatial hm g.rot⁻¹)] with q hq1 hq2
  exact hq1.trans (congr_arg (wignerFiberUnitary hm n g q) hq2)
private lemma wignerMassiveL2Op_one {m : ℝ} (hm : 0 < m) (n : ℕ) : wignerMassiveL2Op hm n 1 = LinearIsometry.id := by
  refine LinearIsometry.ext fun ψ => Lp.ext ?_; filter_upwards [wignerMassiveL2Op_coeFn hm n 1 ψ] with q hq
  change (wignerMassiveL2Op hm n 1 ψ) q = ψ q; rw [hq]
  have hrot : (1 : PoincareCover).rot = 1 := rfl; have htrans : (1 : PoincareCover).trans = 0 := rfl
  have h1 : boostSpatial hm (1 : PoincareCover).rot⁻¹ q = q := by rw [hrot, inv_one, boostSpatial_one]; rfl
  rw [h1]; change Complex.exp (I * (minkDot (1 : PoincareCover).trans (massShellChart hm q).1 : ℂ)) •
    su2SpinHilbRep n (wignerRotSU2 hm (1 : PoincareCover).rot (massShellChart hm (boostSpatial hm (1 : PoincareCover).rot⁻¹ q))) (ψ q) = ψ q
  rw [htrans, h1, hrot, minkDot_zero_left, wignerRotSU2_one]; simp
private lemma wignerMassiveL2Op_mul {m : ℝ} (hm : 0 < m) (n : ℕ) (g₁ g₂ : PoincareCover) :
    wignerMassiveL2Op hm n (g₁ * g₂) = (wignerMassiveL2Op hm n g₁).comp (wignerMassiveL2Op hm n g₂) := by
  refine LinearIsometry.ext fun ψ => Lp.ext ?_
  filter_upwards [wignerMassiveL2Op_coeFn hm n (g₁ * g₂) ψ, wignerMassiveL2Op_coeFn hm n g₁ (wignerMassiveL2Op hm n g₂ ψ),
    (measurePreserving_boostSpatial hm g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (wignerMassiveL2Op_coeFn hm n g₂ ψ)] with q hq12 hq1 hq2
  simp only [Function.comp_apply] at hq2
  change (wignerMassiveL2Op hm n (g₁ * g₂) ψ) q = (wignerMassiveL2Op hm n g₁ (wignerMassiveL2Op hm n g₂ ψ)) q; rw [hq12, hq1, hq2]
  set p := massShellChart hm q; set p₁ := sl2ActMassShell g₁.rot⁻¹ p; set p₂ := sl2ActMassShell g₂.rot⁻¹ p₁
  have hq1_chart : massShellChart hm (boostSpatial hm g₁.rot⁻¹ q) = p₁ := by rw [boostSpatial, massShellChart_spatialOfMassShell]
  have hq12_pt : boostSpatial hm (g₁ * g₂).rot⁻¹ q = boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q) := by
    change boostSpatial hm (g₁.rot * g₂.rot)⁻¹ q = _; rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl
  have hq2_chart : massShellChart hm (boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q)) = p₂ := by rw [boostSpatial, hq1_chart, massShellChart_spatialOfMassShell]
  have hp1_eq : sl2ActMassShell g₂.rot p₂ = p₁ := by simp only [p₂, ← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]
  have hrot : wignerRotSU2 hm (g₁ * g₂).rot p₂ = wignerRotSU2 hm g₁.rot p₁ * wignerRotSU2 hm g₂.rot p₂ := by
    change wignerRotSU2 hm (g₁.rot * g₂.rot) p₂ = _; rw [wignerRotSU2_mul, hp1_eq]
  have hexp : Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) =
      Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) * Complex.exp (I * (minkDot g₂.trans p₁.1 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) p.1 : ℂ) = _
    rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; change I * ((minkDot g₁.trans p.1 : ℂ) + (minkDot g₂.trans p₁.1 : ℂ)) = _; ring
  change Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) •
      su2SpinHilbRep n (wignerRotSU2 hm (g₁ * g₂).rot (massShellChart hm (boostSpatial hm (g₁ * g₂).rot⁻¹ q))) (ψ (boostSpatial hm (g₁ * g₂).rot⁻¹ q)) =
    Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) • su2SpinHilbRep n (wignerRotSU2 hm g₁.rot (massShellChart hm (boostSpatial hm g₁.rot⁻¹ q)))
      (Complex.exp (I * (minkDot g₂.trans (massShellChart hm (boostSpatial hm g₁.rot⁻¹ q)).1 : ℂ)) •
        su2SpinHilbRep n (wignerRotSU2 hm g₂.rot (massShellChart hm (boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q))))
          (ψ (boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q))))
  rw [hq12_pt, hq1_chart, hq2_chart, hexp, hrot, map_mul, map_smul, smul_smul]; rfl

/-- **Wigner's Genuine Unitary Massive Spin-`j` (`n = 2j`) `L²` Representation of `PoincareCover`.** -/
def wignerMassiveL2Rep {m : ℝ} (hm : 0 < m) (n : ℕ) : PoincareCover →* (WignerMassiveL2 m n →ₗᵢ[ℂ] WignerMassiveL2 m n) where
  toFun := wignerMassiveL2Op hm n; map_one' := wignerMassiveL2Op_one hm n; map_mul' := wignerMassiveL2Op_mul hm n
theorem wignerMassiveL2Rep_inner {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (ψ φ : WignerMassiveL2 m n) :
    ⟪wignerMassiveL2Rep hm n g ψ, wignerMassiveL2Rep hm n g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := (wignerMassiveL2Rep hm n g).inner_map_map ψ φ
theorem wignerMassiveL2Rep_norm {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (ψ : WignerMassiveL2 m n) :
    ‖wignerMassiveL2Rep hm n g ψ‖ = ‖ψ‖ := (wignerMassiveL2Rep hm n g).norm_map ψ
theorem wignerMassiveL2Rep_neg_one {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : WignerMassiveL2 m n) :
    wignerMassiveL2Rep hm n (poincareRot (-1)) ψ = ((-1 : ℂ) ^ n) • ψ := by
  apply Lp.ext
  have hneg_inv : (-1 : SL2C)⁻¹ = -1 := inv_eq_of_mul_eq_one_left (Subtype.ext (by change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1; simp))
  have hboost : boostSpatial hm (-1 : SL2C) = id := funext fun q => by simp only [boostSpatial, sl2ActMassShell_neg_one, spatialOfMassShell_massShellChart, id_eq]
  filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareRot (-1)) ψ, Lp.coeFn_smul ((-1 : ℂ) ^ n) ψ] with q hq hsmul
  rw [hsmul, Pi.smul_apply]; change (wignerMassiveL2Op hm n (poincareRot (-1)) ψ) q = _; rw [hq]
  simp only [wignerFiberUnitary, poincareRot, hneg_inv, hboost, id_eq, LinearIsometry.coe_mk, LinearIsometry.coe_toLinearMap,
    minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, wignerRotSU2_neg_one, su2SpinHilbRep_neg_one]

/-! ### Section 4: Strong Continuity of Spacetime Translations & Non-Vacuity Gaussian Wavepacket -/

private lemma wignerMassiveL2Rep_trans_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum) (ψ : WignerMassiveL2 m n) :
    wignerMassiveL2Rep hm n (poincareTrans a) ψ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • ψ q := by
  filter_upwards [wignerMassiveL2Op_coeFn hm n (poincareTrans a) ψ] with q hq
  change (wignerMassiveL2Op hm n (poincareTrans a) ψ) q = _; rw [hq]; simp [wignerFiberUnitary, poincareTrans, wignerRotSU2_one]
/-- **Strong Continuity of Spacetime Translations:** `a ↦ U(poincareTrans a) ψ` is continuous in `L²`. -/
theorem wignerMassiveL2Rep_trans_continuous {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : WignerMassiveL2 m n) :
    Continuous fun a : Momentum => wignerMassiveL2Rep hm n (poincareTrans a) ψ := by
  refine continuous_iff_seqContinuous.mpr fun a a₀ ha => ?_; rw [tendsto_iff_norm_sub_tendsto_zero]; set μ := lorentzInvMeasure m
  let F : ℕ → (Fin 3 → ℝ) → ℝ := fun k q =>
    ‖(Complex.exp (I * (minkDot (a k) (massShellChart hm q).1 : ℂ)) - Complex.exp (I * (minkDot a₀ (massShellChart hm q).1 : ℂ))) • ψ q‖ ^ 2
  have hnorm_sq : ∀ k, ‖wignerMassiveL2Rep hm n (poincareTrans (a k)) ψ - wignerMassiveL2Rep hm n (poincareTrans a₀) ψ‖ ^ 2 = ∫ q, F k q ∂μ := fun k => by
    let δ := wignerMassiveL2Rep hm n (poincareTrans (a k)) ψ - wignerMassiveL2Rep hm n (poincareTrans a₀) ψ
    have h1 : ‖δ‖ ^ 2 = ∫ q, ‖δ q‖ ^ 2 ∂μ := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
    rw [h1]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wignerMassiveL2Rep hm n (poincareTrans (a k)) ψ) (wignerMassiveL2Rep hm n (poincareTrans a₀) ψ),
      wignerMassiveL2Rep_trans_coeFn hm n (a k) ψ, wignerMassiveL2Rep_trans_coeFn hm n a₀ ψ] with q hsub hak ha0
    simp only [δ, F, hsub, Pi.sub_apply, hak, ha0, sub_smul]
  have hmeas : ∀ k, AEStronglyMeasurable (F k) μ := fun k =>
    ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_chart hm (a k))))).sub
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_chart hm a₀))))).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable ψ)).norm).pow 2
  have hbound_int : Integrable (fun q => 4 * ‖ψ q‖ ^ 2) μ :=
    ((by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re :
      Integrable (fun q => ‖ψ q‖ ^ 2) μ)).const_mul 4
  have hbound : ∀ k, ∀ᵐ q ∂μ, ‖F k q‖ ≤ 4 * ‖ψ q‖ ^ 2 := fun k => ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [norm_smul, mul_pow]
    set z₁ := Complex.exp (I * (minkDot (a k) (massShellChart hm q).1 : ℂ)); set z₂ := Complex.exp (I * (minkDot a₀ (massShellChart hm q).1 : ℂ))
    have h1 : ‖z₁‖ = 1 := by simp [z₁];
    have h2 : ‖z₂‖ = 1 := by simp [z₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_sub_le z₁ z₂, norm_nonneg (z₁ - z₂)]) (sq_nonneg _)
  have hlim : ∀ᵐ q ∂μ, Filter.Tendsto (fun k => F k q) Filter.atTop (nhds 0) := ae_of_all _ fun q => by
    have hdot : Continuous fun b : Momentum => minkDot b (massShellChart hm q).1 := by
      unfold minkDot
      exact ((((continuous_apply (0 : Fin 4)).mul continuous_const).sub ((continuous_apply (1 : Fin 4)).mul continuous_const)).sub
        ((continuous_apply (2 : Fin 4)).mul continuous_const)).sub ((continuous_apply (3 : Fin 4)).mul continuous_const)
    have hcont_b : Continuous fun b : Momentum =>
        ‖(Complex.exp (I * (minkDot b (massShellChart hm q).1 : ℂ)) - Complex.exp (I * (minkDot a₀ (massShellChart hm q).1 : ℂ))) • ψ q‖ ^ 2 :=
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).sub continuous_const).smul continuous_const).norm).pow 2
    simpa [F, Function.comp_def] using hcont_b.continuousAt.tendsto.comp ha
  have htend_sq : Filter.Tendsto (fun k => ‖wignerMassiveL2Rep hm n (poincareTrans (a k)) ψ -
      wignerMassiveL2Rep hm n (poincareTrans a₀) ψ‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence (fun q => 4 * ‖ψ q‖ ^ 2) hmeas hbound_int hbound hlim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

/-- Explicit spin-0 Gaussian wavepacket `q ↦ exp(-∑ i, q_i²)` in `WignerMassiveL2 m 0`. -/
def gaussianWaveFn (q : Fin 3 → ℝ) : SpinHilb 0 := WithLp.toLp 2 fun _ => (Real.exp (-(∑ i : Fin 3, q i ^ 2)) : ℂ)
lemma gaussianWaveFn_norm (q : Fin 3 → ℝ) : ‖gaussianWaveFn q‖ = Real.exp (-(∑ i : Fin 3, q i ^ 2)) := by
  have h1 : ‖gaussianWaveFn q‖ ^ 2 = (Real.exp (-(∑ i : Fin 3, q i ^ 2))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [gaussianWaveFn, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  nlinarith [norm_nonneg (gaussianWaveFn q), Real.exp_pos (-(∑ i : Fin 3, q i ^ 2))]
lemma gaussianWaveFn_memLp {m : ℝ} (hm : 0 < m) : MemLp gaussianWaveFn 2 (lorentzInvMeasure m) := by
  have hcont : Continuous gaussianWaveFn := (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℂ)).comp
    (continuous_pi fun _ => Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg))
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hsq : (fun q : Fin 3 → ℝ => ‖gaussianWaveFn q‖ ^ 2) = fun q => ∏ i : Fin 3, Real.exp (-2 * q i ^ 2) := funext fun q => by
    rw [gaussianWaveFn_norm, sq, ← Real.exp_add, ← Real.exp_sum]; congr 1; simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [hsq]
  have hint_vol : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-2 * q i ^ 2)) volume := by
    rw [volume_pi]
    exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-2 * x ^ 2)) fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  exact (hint_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)
def gaussianWavepacket {m : ℝ} (hm : 0 < m) : WignerMassiveL2 m 0 := (gaussianWaveFn_memLp hm).toLp gaussianWaveFn
theorem gaussianWavepacket_ne_zero {m : ℝ} (hm : 0 < m) : gaussianWavepacket hm ≠ 0 := by
  intro h0
  have hae : gaussianWaveFn =ᵐ[lorentzInvMeasure m] 0 := by
    have h1 := (gaussianWaveFn_memLp hm).coeFn_toLp
    rw [show (gaussianWaveFn_memLp hm).toLp gaussianWaveFn = 0 from h0] at h1; exact h1.symm.trans (Lp.coeFn_zero (SpinHilb 0) 2 (lorentzInvMeasure m))
  have hsub : Set.univ ⊆ {q : Fin 3 → ℝ | gaussianWaveFn q ≠ 0} := fun q _ hq => by
    have hn := gaussianWaveFn_norm q; rw [hq, norm_zero] at hn; exact (Real.exp_pos _).ne' hn.symm
  have hzero : lorentzInvMeasure m Set.univ = 0 := measure_mono_null hsub hae
  have hball_pos : (0 : ℝ≥0∞) < lorentzInvMeasure m (Metric.ball 0 1) := by
    rw [lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
    refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
    have hsupp : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
      Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
    rw [hsupp, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 one_pos
  exact hball_pos.ne' (le_antisymm (hzero ▸ measure_mono (Set.subset_univ _)) bot_le)
theorem gaussianWavepacket_norm_pos {m : ℝ} (hm : 0 < m) : 0 < ‖gaussianWavepacket hm‖ := norm_pos_iff.mpr (gaussianWavepacket_ne_zero hm)

/-! ### Section 5: Master Summary Theorem -/

/-- **Master Theorem for Wigner's Massive `L²(H_m⁺, d³p / 2E)` Unitary Poincaré Representations.** -/
theorem wigner_l2_representations_master {m : ℝ} (hm : 0 < m) (n : ℕ) :
    (∀ A q, (boostJac m A q).det = massShellEnergy m (boostSpatial hm A q) / massShellEnergy m q) ∧
    (∀ A, Measure.map (boostSpatial hm A) (lorentzInvMeasure m) = lorentzInvMeasure m) ∧
    (∀ c d : SpinRep n, ⟪spinEquiv n c, spinEquiv n d⟫_ℂ = spinInner n c d) ∧
    CompleteSpace (WignerMassiveL2 m n) ∧ TopologicalSpace.SeparableSpace (WignerMassiveL2 m n) ∧
    (∀ g (ψ φ : WignerMassiveL2 m n), ⟪wignerMassiveL2Rep hm n g ψ, wignerMassiveL2Rep hm n g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧
    (∀ ψ : WignerMassiveL2 m n, wignerMassiveL2Rep hm n (poincareRot (-1)) ψ = ((-1 : ℂ) ^ n) • ψ) ∧
    (∀ ψ : WignerMassiveL2 m n, Continuous fun a : Momentum => wignerMassiveL2Rep hm n (poincareTrans a) ψ) ∧
    (0 < ‖gaussianWavepacket hm‖) ∧ (∀ q₀ : Fin 3 → ℝ, lorentzInvMeasure m {q₀} = 0) :=
  ⟨boostJac_det hm, lorentzInvMeasure_map_boostSpatial hm, spinEquiv_inner n, wignerMassiveL2_complete m n,
   wignerMassiveL2_separable m n, wignerMassiveL2Rep_inner hm n, wignerMassiveL2Rep_neg_one hm n,
   wignerMassiveL2Rep_trans_continuous hm n, gaussianWavepacket_norm_pos hm, lorentzInvMeasure_singleton m⟩

end
end EverythingIsALie.Spacetime.Wigner