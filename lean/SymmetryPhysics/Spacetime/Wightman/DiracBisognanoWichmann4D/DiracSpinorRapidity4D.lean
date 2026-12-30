/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracRapiditySpectral4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.OneParticleAnalytic4D

/-!
# Complexified Rapidity Spinors & Lightcone Decay on the Right Rindler Wedge

Establishes the spinor and lightcone-decay ingredients needed for the complex rapidity Cauchy shift:

1. **1-Particle Modes & Complexified Spinors (`diracVMode`, `diracUMode`, `diracBoostSpinorComplex`,
   `diracVSpinorRap`, `diracUSpinorRap`):**
   Computes the rapidity-gauge slices of `diracVMode hm α f` and `diracUMode hm α f`, and proves
   the exact lower-boundary spinor identity `diracVSpinorRap_lower` at `w = η - iπ`.
2. **Uniform Exponential Rapidity Decay (`complexRapidityFourier_exp_bound`):**
   Proves `Function.support (schwartzCoordDeriv μ f) ⊆ rightWedge` and integrates by parts along
   `∂₀ ∓ ∂₁` to obtain `‖complexRapidityFourier m f q₁ q₂ w‖ ≤ C * exp (-|w.re|)` uniformly on
   the closed strip `-π ≤ Im w ≤ 0`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Matrix Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix

noncomputable section

/-! ### Section 1: 1-Particle Dirac Modes & Complexified Rapidity Spinors -/

/-- 1-particle antiparticle mode `ψ_α(f) Ω` and particle mode `ψ_α†(f) Ω` in `Lp ℂ 2 (diracModeMeasure m)`. -/
def diracVMode {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) : Lp ℂ 2 (diracModeMeasure m) :=
  diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α)

def diracUMode {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) : Lp ℂ 2 (diracModeMeasure m) :=
  diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f α)

/-- Entire analytic continuation `w ↦ exp(½ w γ⁰ γ¹)` of `diracSpinorMat (boost01SL2C w)`. -/
def diracBoostSpinorComplex (w : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  block4 !![Complex.cosh (w / 2), Complex.sinh (w / 2); Complex.sinh (w / 2), Complex.cosh (w / 2)] 0
    0 !![Complex.cosh (w / 2), -Complex.sinh (w / 2); -Complex.sinh (w / 2), Complex.cosh (w / 2)]

/-- Complexified rapidity-adapted `v` and `u` spinors. -/
def diracVSpinorRap {m : ℝ} (hm : 0 < m) (q₁ q₂ : ℝ) (w : ℂ) (α : Fin 4) (s : Fin 2) : ℂ :=
  (diracBoostSpinorComplex w * diracVMat hm ![0, q₁, q₂]) α ⟨s.val, by omega⟩

def diracUSpinorRap {m : ℝ} (hm : 0 < m) (q₁ q₂ : ℝ) (w : ℂ) (α : Fin 4) (s : Fin 2) : ℂ :=
  (diracBoostSpinorComplex w * diracUMat hm ![0, q₁, q₂]) α ⟨s.val, by omega⟩

lemma diracBoostSpinorComplex_real (η : ℝ) :
    diracBoostSpinorComplex (η : ℂ) = diracSpinorMat (boost01SL2C η) := by
  have hch : Complex.cosh ((η : ℂ) / 2) = (Real.cosh (η / 2) : ℂ) := by
    rw [show (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_cosh]
  have hsh : Complex.sinh ((η : ℂ) / 2) = (Real.sinh (η / 2) : ℂ) := by
    rw [show (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_sinh]
  have hch_neg : Complex.cosh (-(η : ℂ) / 2) = (Real.cosh (η / 2) : ℂ) := by
    rw [neg_div, Complex.cosh_neg, hch]
  have hsh_neg : Complex.sinh (-(η : ℂ) / 2) = -(Real.sinh (η / 2) : ℂ) := by
    rw [neg_div, Complex.sinh_neg, hsh]
  have hinv : ((boost01SL2C η)⁻¹).1ᴴ = !![(Real.cosh (η / 2) : ℂ), -(Real.sinh (η / 2) : ℂ);
      -(Real.sinh (η / 2) : ℂ), (Real.cosh (η / 2) : ℂ)] := by
    rw [boost01SL2C_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [boost01SL2C, Matrix.conjTranspose_apply, neg_div, Real.cosh_neg, Real.sinh_neg,
        -Complex.ofReal_cosh, -Complex.ofReal_sinh]
  change block4 _ 0 0 _ = block4 (boost01SL2C η).1 0 0 ((boost01SL2C η)⁻¹).1ᴴ; rw [hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [block4, boost01SL2C, hch, hsh, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.zero_apply]

private lemma block4_mul_eq (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
    block4 A B C D * block4 E F G H = block4 (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

lemma diracBoostSpinorComplex_lower (η : ℝ) :
    diracBoostSpinorComplex ((η : ℂ) + (-Real.pi : ℝ) * I) =
      diracSpinorMat (boost01SL2C η) * block4 (-1) 0 0 1 * diracSpinorMat rotX1PiSL2C := by
  have hhalf : ((η : ℂ) + (-Real.pi : ℝ) * I) / 2 = ((η / 2 : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have hch : Complex.cosh (((η : ℂ) + (-Real.pi : ℝ) * I) / 2) = -I * (Real.sinh (η / 2) : ℂ) := by
    rw [hhalf, Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]; push_cast; ring
  have hsh : Complex.sinh (((η : ℂ) + (-Real.pi : ℝ) * I) / 2) = -I * (Real.cosh (η / 2) : ℂ) := by
    rw [hhalf, Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]; push_cast; ring
  have hR : diracSpinorMat rotX1PiSL2C = block4 rotX1PiSL2C.1 0 0 rotX1PiSL2C.1 := by
    have hinv : (rotX1PiSL2C⁻¹).1ᴴ = rotX1PiSL2C.1 := by
      have h1 : (rotX1PiSL2C⁻¹).1 = -rotX1PiSL2C.1 := congr_arg Subtype.val rotX1PiSL2C_inv
      rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotX1PiSL2C, conjTranspose_apply]
    change block4 rotX1PiSL2C.1 0 0 (rotX1PiSL2C⁻¹).1ᴴ = _; rw [hinv]
  rw [← diracBoostSpinorComplex_real η, hR]
  have hchR : Complex.cosh ((η : ℂ) / 2) = (Real.cosh (η / 2) : ℂ) := by
    rw [show (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_cosh]
  have hshR : Complex.sinh ((η : ℂ) / 2) = (Real.sinh (η / 2) : ℂ) := by
    rw [show (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_sinh]
  unfold diracBoostSpinorComplex
  rw [block4_mul_eq, block4_mul_eq, hch, hsh, hchR, hshR]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> (simp [rotX1PiSL2C]; try ring)
  · simp
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;> (simp [rotX1PiSL2C]; try ring)

/-- **Exact Complexified Spinor Boundary Value at `w = η - iπ`:**
`V_rap(q₁, q₂, η - iπ, α, s) = (-I) * U_rap(-q₁, -q₂, η, α, s + 1)`. -/
theorem diracVSpinorRap_lower {m : ℝ} (hm : 0 < m) (q₁ q₂ η : ℝ) (α : Fin 4) (s : Fin 2) :
    diracVSpinorRap hm q₁ q₂ ((η : ℂ) + (-Real.pi : ℝ) * I) α s =
      (-I) * diracUSpinorRap hm (-q₁) (-q₂) (η : ℂ) α (s + 1) := by
  unfold diracVSpinorRap diracUSpinorRap
  rw [diracBoostSpinorComplex_lower η, diracBoostSpinorComplex_real η]
  have hq : boostSpatial hm rotX1PiSL2C⁻¹ ![0, -q₁, -q₂] = ![0, q₁, q₂] := by
    rw [boostSpatial_rotX1PiSL2C_inv hm]; ext i; fin_cases i <;> simp
  have hmb : rotX1PiSL2C * massiveBoost hm (massShellChart hm ![0, q₁, q₂]) =
      massiveBoost hm (massShellChart hm ![0, -q₁, -q₂]) * rotX1PiSL2C := by
    have h := rotX1Pi_conj_massiveBoost hm ![0, -q₁, -q₂]; rw [hq] at h; rw [← h]; group
  have hR : diracSpinorMat rotX1PiSL2C = block4 rotX1PiSL2C.1 0 0 rotX1PiSL2C.1 := by
    have hinv : (rotX1PiSL2C⁻¹).1ᴴ = rotX1PiSL2C.1 := by
      have h1 : (rotX1PiSL2C⁻¹).1 = -rotX1PiSL2C.1 := congr_arg Subtype.val rotX1PiSL2C_inv
      rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotX1PiSL2C, conjTranspose_apply]
    change block4 rotX1PiSL2C.1 0 0 (rotX1PiSL2C⁻¹).1ᴴ = _; rw [hinv]
  have hcomm_g5 (A : SL2C) : block4 (-1) 0 0 1 * diracSpinorMat A = diracSpinorMat A * block4 (-1) 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diracSpinorMat, block4, Matrix.mul_apply, Fin.sum_univ_four]
  have hblock : block4 (-1) 0 0 1 * block4 rotX1PiSL2C.1 0 0 rotX1PiSL2C.1 * block4 1 0 (-1) 0 =
      block4 1 0 1 0 * block4 (-rotX1PiSL2C.1) 0 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [block4, rotX1PiSL2C, Matrix.mul_apply, Fin.sum_univ_four]
  have hmat : diracSpinorMat (boost01SL2C η) * block4 (-1) 0 0 1 * diracSpinorMat rotX1PiSL2C * diracVMat hm ![0, q₁, q₂] =
      (diracSpinorMat (boost01SL2C η) * diracUMat hm ![0, -q₁, -q₂]) * block4 (-rotX1PiSL2C.1) 0 0 0 := by
    unfold diracVMat diracUMat; rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
    calc diracSpinorMat (boost01SL2C η) * block4 (-1) 0 0 1 * diracSpinorMat rotX1PiSL2C *
            (diracSpinorMat (massiveBoost hm (massShellChart hm ![0, q₁, q₂])) * block4 1 0 (-1) 0)
        = diracSpinorMat (boost01SL2C η) * block4 (-1) 0 0 1 *
            (diracSpinorMat (rotX1PiSL2C * massiveBoost hm (massShellChart hm ![0, q₁, q₂]))) * block4 1 0 (-1) 0 := by
          rw [diracSpinorMat_mul]; simp only [Matrix.mul_assoc]
      _ = diracSpinorMat (boost01SL2C η) * block4 (-1) 0 0 1 *
            (diracSpinorMat (massiveBoost hm (massShellChart hm ![0, -q₁, -q₂])) * diracSpinorMat rotX1PiSL2C) * block4 1 0 (-1) 0 := by
          rw [hmb, diracSpinorMat_mul]
      _ = diracSpinorMat (boost01SL2C η) * diracSpinorMat (massiveBoost hm (massShellChart hm ![0, -q₁, -q₂])) *
            (block4 (-1) 0 0 1 * block4 rotX1PiSL2C.1 0 0 rotX1PiSL2C.1 * block4 1 0 (-1) 0) := by
          rw [← hR]; simp only [Matrix.mul_assoc]
          have h1 : block4 (-1) 0 0 1 * (diracSpinorMat (massiveBoost hm (massShellChart hm ![0, -q₁, -q₂])) *
              (diracSpinorMat rotX1PiSL2C * block4 1 0 (-1) 0)) =
              diracSpinorMat (massiveBoost hm (massShellChart hm ![0, -q₁, -q₂])) *
              (block4 (-1) 0 0 1 * (diracSpinorMat rotX1PiSL2C * block4 1 0 (-1) 0)) := by
            rw [← Matrix.mul_assoc, hcomm_g5, Matrix.mul_assoc]
          rw [h1]
      _ = diracSpinorMat (boost01SL2C η) * (diracSpinorMat (massiveBoost hm (massShellChart hm ![0, -q₁, -q₂])) * block4 1 0 1 0) *
            block4 (-rotX1PiSL2C.1) 0 0 0 := by rw [hblock]; simp only [Matrix.mul_assoc]
  have hent := congr_fun (congr_fun hmat α) ⟨s.val, by omega⟩
  rw [hent, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases s <;> simp [block4, rotX1PiSL2C, mul_comm]

lemma spinor_gauge_sum {m : ℝ} (hm : 0 < m) (c : ℂ) (q : Fin 3 → ℝ) (α : Fin 4) (s : Fin 2) :
    let M (p : Fin 3 → ℝ) := ((Real.sqrt m : ℝ) : ℂ) • (diracSpinorMat (massiveBoost hm (massShellChart hm p)) * block4 1 0 (c • 1) 0)
    ∑ s' : Fin 2, star ((rapidityGaugeRot hm q)⁻¹.1.1 s s') * M q α ⟨s'.val, by omega⟩ =
      (diracBoostSpinorComplex (rapidityOfMom m q : ℂ) * M (transMom q)) α ⟨s.val, by omega⟩ := by
  intro M
  have hsu2 (U : SU2) : diracSpinorMat U.1 = block4 U.1.1 0 0 U.1.1 := by
    have hinv : (U.1⁻¹).1 = U.1.1ᴴ := by
      rw [← Matrix.mul_one (U.1⁻¹).1, ← U.2, ← Matrix.mul_assoc,
        show (U.1⁻¹).1 * U.1.1 = 1 from congr_arg Subtype.val (inv_mul_cancel U.1), Matrix.one_mul]
    change block4 U.1.1 0 0 (U.1⁻¹).1ᴴ = _; rw [hinv, Matrix.conjTranspose_conjTranspose]
  have hW_entry (s' : Fin 2) : star ((rapidityGaugeRot hm q)⁻¹.1.1 s s') = (rapidityGaugeRot hm q).1.1 s' s := by
    have hinv : ((rapidityGaugeRot hm q)⁻¹).1.1 = (rapidityGaugeRot hm q).1.1ᴴ := by
      have h1 : (rapidityGaugeRot hm q).1.1ᴴ * (rapidityGaugeRot hm q).1.1 = 1 := mul_eq_one_comm.mp (rapidityGaugeRot hm q).2
      have h2 : (rapidityGaugeRot hm q).1.1 * ((rapidityGaugeRot hm q)⁻¹).1.1 = 1 :=
        congr_arg (fun U : SU2 => U.1.1) (mul_inv_cancel (rapidityGaugeRot hm q))
      calc ((rapidityGaugeRot hm q)⁻¹).1.1 = ((rapidityGaugeRot hm q).1.1ᴴ * (rapidityGaugeRot hm q).1.1) * ((rapidityGaugeRot hm q)⁻¹).1.1 := by rw [h1, Matrix.one_mul]
        _ = (rapidityGaugeRot hm q).1.1ᴴ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [hinv, Matrix.conjTranspose_apply, star_star]
  have hmbW : massiveBoost hm (massShellChart hm q) * (rapidityGaugeRot hm q).1 = rapidityAdaptedBoost hm q := by
    rw [rapidityGaugeRot_eq hm q]; group
  have hmat : M q * block4 (rapidityGaugeRot hm q).1.1 0 0 0 =
      diracBoostSpinorComplex (rapidityOfMom m q : ℂ) * M (transMom q) * block4 1 0 0 0 := by
    rw [diracBoostSpinorComplex_real]; dsimp only [M]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
    have h1 : block4 1 0 (c • 1) 0 * block4 (rapidityGaugeRot hm q).1.1 0 0 0 =
        diracSpinorMat (rapidityGaugeRot hm q).1 * (block4 1 0 (c • 1) 0 * block4 1 0 0 0) := by
      rw [hsu2]; ext i j; fin_cases i <;> fin_cases j <;> (simp [block4, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← diracSpinorMat_mul, hmbW, rapidityAdaptedBoost, diracSpinorMat_mul]
    simp only [Matrix.mul_assoc]
  have hent := congr_fun (congr_fun hmat α) ⟨s.val, by omega⟩
  have hL : (M q * block4 (rapidityGaugeRot hm q).1.1 0 0 0) α ⟨s.val, by omega⟩ =
      ∑ s' : Fin 2, star ((rapidityGaugeRot hm q)⁻¹.1.1 s s') * M q α ⟨s'.val, by omega⟩ := by
    rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, hW_entry 0, hW_entry 1]
    fin_cases s <;> simp [block4, mul_comm]
  have hR : ((diracBoostSpinorComplex (rapidityOfMom m q : ℂ) * M (transMom q)) * block4 1 0 0 0) α ⟨s.val, by omega⟩ =
      (diracBoostSpinorComplex (rapidityOfMom m q : ℂ) * M (transMom q)) α ⟨s.val, by omega⟩ := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases s <;> simp [block4]
  rw [← hL, hent, hR]

lemma diracSlice_gauge_vMode_true {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (s : Fin 2) :
    (diracSliceEquiv m (diracRapidityGauge hm (diracVMode hm α f)) (true, s) : (Fin 3 → ℝ) → ℂ) =ᵐ[onShellMeasure m]
      fun q => diracVSpinorRap hm (q 1) (q 2) (rapidityOfMom m q : ℂ) α s * fourierOnShell hm f q := by
  filter_upwards [diracSliceEquiv_coeFn m (diracRapidityGauge hm (diracVMode hm α f)) true s,
    ae_diracMode_slice (diracRapidityGauge_coeFn hm (diracVMode hm α f)) true s,
    ae_all_iff.mpr fun s' : Fin 2 => ae_diracMode_slice ((memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).coeFn_toLp) true s'] with q h1 h2 h3
  rw [h1, h2]
  have h3' (s' : Fin 2) : diracVMode hm α f (true, s', q) = vSpinor hm q s' α * fourierOnShell hm f q := by
    simpa [diracVMode, diracModeLp, diracSectorFn] using h3 s'
  simp_rw [h3', ← mul_assoc, ← Finset.sum_mul]
  congr 1; simpa [wignerSpinHalfMat, diracVSpinorRap, diracVMat, vSpinor, transMom] using spinor_gauge_sum hm (-1) q α s

lemma diracSlice_gauge_vMode_false {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (s : Fin 2) :
    diracSliceEquiv m (diracRapidityGauge hm (diracVMode hm α f)) (false, s) = 0 := Lp.ext <| by
  filter_upwards [diracSliceEquiv_coeFn m (diracRapidityGauge hm (diracVMode hm α f)) false s,
    ae_diracMode_slice (diracRapidityGauge_coeFn hm (diracVMode hm α f)) false s,
    ae_all_iff.mpr fun s' : Fin 2 => ae_diracMode_slice ((memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).coeFn_toLp) false s',
    Lp.coeFn_zero ℂ 2 (onShellMeasure m)] with q h1 h2 h3 hz
  rw [h1, h2, hz]
  have h3' (s' : Fin 2) : diracVMode hm α f (false, s', q) = 0 := by simpa [diracVMode, diracModeLp, diracSectorFn] using h3 s'
  simp [h3']

lemma diracSlice_gauge_uMode_false {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (s : Fin 2) :
    (diracSliceEquiv m (diracRapidityGauge hm (diracUMode hm α f)) (false, s) : (Fin 3 → ℝ) → ℂ) =ᵐ[onShellMeasure m]
      fun q => star (diracUSpinorRap hm (q 1) (q 2) (rapidityOfMom m q : ℂ) α s) * fourierOnShell hm f q := by
  filter_upwards [diracSliceEquiv_coeFn m (diracRapidityGauge hm (diracUMode hm α f)) false s,
    ae_diracMode_slice (diracRapidityGauge_coeFn hm (diracUMode hm α f)) false s,
    ae_all_iff.mpr fun s' : Fin 2 => ae_diracMode_slice ((memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).coeFn_toLp) false s'] with q h1 h2 h3
  rw [h1, h2]
  have h3' (s' : Fin 2) : diracUMode hm α f (false, s', q) = star (uSpinor hm q s' α) * fourierOnShell hm f q := by
    simpa [diracUMode, diracModeLp, diracSectorFn] using h3 s'
  simp_rw [h3', ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hconj := congr_arg star (spinor_gauge_sum hm 1 q α s)
  simp only [star_sum, star_mul', star_star, mul_comm] at hconj
  simpa [wignerSpinHalfMat, diracUSpinorRap, diracUMat, uSpinor, transMom, mul_comm] using hconj

lemma diracSlice_gauge_uMode_true {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (s : Fin 2) :
    diracSliceEquiv m (diracRapidityGauge hm (diracUMode hm α f)) (true, s) = 0 := Lp.ext <| by
  filter_upwards [diracSliceEquiv_coeFn m (diracRapidityGauge hm (diracUMode hm α f)) true s,
    ae_diracMode_slice (diracRapidityGauge_coeFn hm (diracUMode hm α f)) true s,
    ae_all_iff.mpr fun s' : Fin 2 => ae_diracMode_slice ((memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).coeFn_toLp) true s',
    Lp.coeFn_zero ℂ 2 (onShellMeasure m)] with q h1 h2 h3 hz
  rw [h1, h2, hz]
  have h3' (s' : Fin 2) : diracUMode hm α f (true, s', q) = 0 := by simpa [diracUMode, diracModeLp, diracSectorFn] using h3 s'
  simp [h3']

/-! ### Section 2: Lightcone Integration by Parts & Uniform Rapidity Strip Decay -/

private lemma minkowskiPairRC_complexRapidity_eq' (m q₁ q₂ : ℝ) (x : Momentum) (w : ℂ) :
    minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w) =
      (x 0 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w) -
        (x 1 : ℂ) * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w) -
        (x 2 : ℂ) * (q₁ : ℂ) - (x 3 : ℂ) * (q₂ : ℂ) := rfl

private lemma norm_complexRapidity_exp_le_one {m : ℝ} (hm : 0 < m) (q₁ q₂ : ℝ) {w : ℂ}
    (hw : w.im ∈ Set.Icc (-Real.pi) 0) {x : Momentum} (hx : x ∈ rightWedge) :
    ‖Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)).re =
      transMass m q₁ q₂ * (x 1 * Real.cosh w.re - x 0 * Real.sinh w.re) * Real.sin w.im := by
    rw [minkowskiPairRC_complexRapidity_eq']
    have hci : (Complex.cosh w).im = Real.sinh w.re * Real.sin w.im := by
      conv_lhs => rw [← Complex.re_add_im w]; rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsi : (Complex.sinh w).im = Real.cosh w.re * Real.sin w.im := by
      conv_lhs => rw [← Complex.re_add_im w]; rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, hci, hsi]
    ring
  rw [hre]
  have hsh : |Real.sinh w.re| ≤ Real.cosh w.re := by
    have hsq : Real.sinh w.re ^ 2 ≤ Real.cosh w.re ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq w.re]
    rw [← sq_abs (Real.sinh w.re)] at hsq; nlinarith [abs_nonneg (Real.sinh w.re), Real.cosh_pos w.re]
  have hxs : x 0 * Real.sinh w.re ≤ |x 0| * Real.cosh w.re :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsh (abs_nonneg _))
  have hx' : |x 0| < x 1 := hx
  have hsin : Real.sin w.im ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hw.2) (by linarith [hw.1])
    rw [Real.sin_neg] at this; linarith
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (transMass_pos hm _ _).le (by nlinarith [hx', Real.cosh_pos w.re])) hsin

private lemma norm_complexRapidity_integrand_le' {m : ℝ} (hm : 0 < m) {h : TestFn4D}
    (hh : Function.support h ⊆ rightWedge) (q₁ q₂ : ℝ) {w : ℂ} (hw : w.im ∈ Set.Icc (-Real.pi) 0) (x : Momentum) :
    ‖Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)) * h x‖ ≤ ‖h x‖ := by
  by_cases h0 : h x = 0; · simp [h0]
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_complexRapidity_exp_le_one hm q₁ q₂ hw (hh h0)) (norm_nonneg _)).trans (one_mul _).le

private lemma integrable_complexRapidity_integrand {m : ℝ} (hm : 0 < m) {h : TestFn4D}
    (hh : Function.support h ⊆ rightWedge) (q₁ q₂ : ℝ) {w : ℂ} (hw : w.im ∈ Set.Icc (-Real.pi) 0) :
    Integrable (fun x : Momentum => Complex.exp (I * minkowskiPairRC x (complexRapidityFourMom m q₁ q₂ w)) * h x) volume :=
  h.integrable.norm.mono'
    (by simp_rw [minkowskiPairRC_complexRapidity_eq']; exact ((Complex.continuous_exp.comp (by fun_prop)).mul h.continuous).aestronglyMeasurable)
    (ae_of_all _ fun x => norm_complexRapidity_integrand_le' hm hh q₁ q₂ hw x)

lemma support_schwartzCoordDeriv_rightWedge (μ : Fin 4) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) :
    Function.support (schwartzCoordDeriv μ f) ⊆ rightWedge := by
  intro x hx; by_contra hxW
  have hzero : schwartzCoordDeriv μ f x = 0 := by
    rw [← coordDeriv_schwartz_eq]
    have hdiff : HasDerivAt (fun t : ℝ => f (Function.update x μ t)) (coordDeriv μ f x) (x μ) := by
      have hu : HasDerivAt (fun s : ℝ => Function.update x μ s) (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) (x μ) :=
        hasDerivAt_pi.mpr fun ν => by
          by_cases hν : ν = μ; · subst hν; simpa [Function.update] using hasDerivAt_id' (x ν)
          · simpa [Function.update, hν] using hasDerivAt_const (x μ) (x ν)
      have h1 := (f.hasFDerivAt (Function.update x μ (x μ))).comp_hasDerivAt (x μ) hu
      rw [Function.update_eq_self] at h1
      simpa only [coordDeriv] using h1.deriv ▸ h1
    have hhalf : (∀ t ≤ x μ, f (Function.update x μ t) = 0) ∨ (∀ t ≥ x μ, f (Function.update x μ t) = 0) := by
      have hxle : x 1 ≤ |x 0| := not_lt.mp hxW
      fin_cases μ
      · by_cases hx0 : 0 ≤ x 0
        · right; intro t ht; by_contra hne
          have ht' : x 0 ≤ t := ht
          have hW : |Function.update x 0 t 0| < Function.update x 0 t 1 := hf hne
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] at hW
          rw [abs_of_nonneg hx0] at hxle; rw [abs_of_nonneg (hx0.trans ht')] at hW; linarith
        · left; intro t ht; by_contra hne
          have ht' : t ≤ x 0 := ht
          have hW : |Function.update x 0 t 0| < Function.update x 0 t 1 := hf hne
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] at hW
          rw [abs_of_neg (not_le.mp hx0)] at hxle; rw [abs_of_neg (lt_of_le_of_lt ht' (not_le.mp hx0))] at hW; linarith
      · left; intro t ht; by_contra hne
        have ht' : t ≤ x 1 := ht
        have hW : |Function.update x 1 t 0| < Function.update x 1 t 1 := hf hne
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)] at hW; linarith
      · left; intro t _; by_contra hne
        have hW : |Function.update x 2 t 0| < Function.update x 2 t 1 := hf hne
        simp only [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hW; linarith
      · left; intro t _; by_contra hne
        have hW : |Function.update x 3 t 0| < Function.update x 3 t 1 := hf hne
        simp only [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3), Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3)] at hW; linarith
    rcases hhalf with hL | hR
    · calc coordDeriv μ f x = derivWithin (fun t => f (Function.update x μ t)) (Set.Iic (x μ)) (x μ) :=
            (hdiff.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic (x μ) (x μ) (Set.mem_Iic.mpr le_rfl))).symm
        _ = 0 := ((hasDerivWithinAt_const (x μ) (Set.Iic (x μ)) (0 : ℂ)).congr (fun t ht => hL t ht) (hL _ le_rfl)).derivWithin
            (uniqueDiffOn_Iic (x μ) (x μ) (Set.mem_Iic.mpr le_rfl))
    · calc coordDeriv μ f x = derivWithin (fun t => f (Function.update x μ t)) (Set.Ici (x μ)) (x μ) :=
            (hdiff.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (x μ) (x μ) (Set.mem_Ici.mpr le_rfl))).symm
        _ = 0 := ((hasDerivWithinAt_const (x μ) (Set.Ici (x μ)) (0 : ℂ)).congr (fun t ht => hR t ht) (hR _ le_rfl)).derivWithin
            (uniqueDiffOn_Ici (x μ) (x μ) (Set.mem_Ici.mpr le_rfl))
  exact hx hzero

private lemma complexRapidityFourier_coordDeriv_01 {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ : ℝ) {w : ℂ} (hw : w.im ∈ Set.Icc (-Real.pi) 0) :
    complexRapidityFourier m (schwartzCoordDeriv 0 f) q₁ q₂ w =
      (-I * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w)) * complexRapidityFourier m f q₁ q₂ w ∧
    complexRapidityFourier m (schwartzCoordDeriv 1 f) q₁ q₂ w =
      (I * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w)) * complexRapidityFourier m f q₁ q₂ w := by
  have hibp (μ : Fin 4) (c : ℂ) (hph : ∀ (x : Momentum) (t : ℝ),
      I * minkowskiPairRC (Function.update x μ t) (complexRapidityFourMom m q₁ q₂ w) =
        c * (t : ℂ) + (I * minkowskiPairRC (Function.update x μ 0) (complexRapidityFourMom m q₁ q₂ w))) :
      complexRapidityFourier m (schwartzCoordDeriv μ f) q₁ q₂ w = (-c) * complexRapidityFourier m f q₁ q₂ w := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
    have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) (volume : Measure Momentum) := by
      rw [volume_pi, volume_pi]; exact (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) μ).symm
    have hint_f := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_complexRapidity_integrand hm hf q₁ q₂ hw)
    have hint_df := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_complexRapidity_integrand hm (support_schwartzCoordDeriv_rightWedge μ hf) q₁ q₂ hw)
    unfold complexRapidityFourier
    rw [← hmp.integral_comp e.symm.measurableEmbedding, ← hmp.integral_comp e.symm.measurableEmbedding]
    rw [integral_prod_symm (f := fun z : ℝ × (Fin 3 → ℝ) => Complex.exp (I * minkowskiPairRC (e.symm z) (complexRapidityFourMom m q₁ q₂ w)) *
        schwartzCoordDeriv μ f (e.symm z)) hint_df,
      integral_prod_symm (f := fun z : ℝ × (Fin 3 → ℝ) => Complex.exp (I * minkowskiPairRC (e.symm z) (complexRapidityFourMom m q₁ q₂ w)) *
        f (e.symm z)) hint_f, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hint_f.prod_left_ae, hint_df.prod_left_ae] with y hyf hydf
    let x0 : Momentum := e.symm (0, y)
    have heq (t : ℝ) : e.symm (t, y) = Function.update x0 μ t := by
      ext ν; simp only [e, x0, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hν : ν = μ; · subst hν; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hν; simp [Fin.insertNth_apply_succAbove]
    let g : ℝ → ℂ := fun t => Complex.exp (I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w)) * f (e.symm (t, y))
    let g' : ℝ → ℂ := fun t => c * g t + Complex.exp (I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w)) *
        schwartzCoordDeriv μ f (e.symm (t, y))
    have hderiv (t : ℝ) : HasDerivAt g (g' t) t := by
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp (I * minkowskiPairRC (e.symm (s, y)) (complexRapidityFourMom m q₁ q₂ w)))
          (Complex.exp (I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w)) * c) t := by
        have harg : (fun s : ℝ => I * minkowskiPairRC (e.symm (s, y)) (complexRapidityFourMom m q₁ q₂ w)) =
            fun s : ℝ => c * (s : ℂ) + I * minkowskiPairRC (Function.update x0 μ 0) (complexRapidityFourMom m q₁ q₂ w) :=
          funext fun s => by rw [heq s]; exact hph x0 s
        have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ) + I * minkowskiPairRC (Function.update x0 μ 0) (complexRapidityFourMom m q₁ q₂ w)) c t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).add_const
            (I * minkowskiPairRC (Function.update x0 μ 0) (complexRapidityFourMom m q₁ q₂ w))
        have hexp := hlin.cexp
        have hval : c * (t : ℂ) + I * minkowskiPairRC (Function.update x0 μ 0) (complexRapidityFourMom m q₁ q₂ w) =
            I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w) := (congr_fun harg t).symm
        rw [hval] at hexp
        exact hexp.congr_of_eventuallyEq (Eventually.of_forall fun s => congr_arg Complex.exp (congr_fun harg s))
      have h2 : HasDerivAt (fun s : ℝ => f (e.symm (s, y))) (schwartzCoordDeriv μ f (e.symm (t, y))) t := by
        have hfun : (fun s : ℝ => f (e.symm (s, y))) = fun s => f (Function.update x0 μ s) := funext fun s => by rw [heq s]
        rw [hfun, ← coordDeriv_schwartz_eq, heq t]
        have hu : HasDerivAt (fun s : ℝ => Function.update x0 μ s) (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) t :=
          hasDerivAt_pi.mpr fun ν => by
            by_cases hν : ν = μ; · subst hν; simpa [Function.update] using hasDerivAt_id' t
            · simpa [Function.update, hν] using hasDerivAt_const t (x0 ν)
        have hf' := (f.hasFDerivAt (Function.update x0 μ t)).comp_hasDerivAt t hu
        have hcd : coordDeriv μ f (Function.update x0 μ t) = fderiv ℝ f (Function.update x0 μ t) (Pi.single μ 1) := by
          unfold coordDeriv; rw [Function.update_self]
          have hfu : (fun s : ℝ => f (Function.update (Function.update x0 μ t) μ s)) = fun s => f (Function.update x0 μ s) :=
            funext fun s => by simp
          rw [hfu]; exact hf'.deriv
        rw [hcd]; exact hf'
      have heq' : Complex.exp (I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w)) * c * f (e.symm (t, y)) +
          Complex.exp (I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w)) * schwartzCoordDeriv μ f (e.symm (t, y)) = g' t := by
        dsimp only [g', g]; ring
      exact heq' ▸ h1.mul h2
    have hlim (L : Filter ℝ) (hL : Tendsto (fun t : ℝ => |t|) L atTop) : Tendsto g L (𝓝 0) := by
      obtain ⟨C, hC⟩ := f.decay' 1 0
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using (tendsto_const_nhds (x := C)).div_atTop hL))
      filter_upwards [hL.eventually_gt_atTop 0] with t ht
      have hn : |t| ≤ ‖e.symm (t, y)‖ := by
        calc |t| = ‖(e.symm (t, y)) μ‖ := by rw [heq t, Function.update_self]; rfl
          _ ≤ ‖e.symm (t, y)‖ := norm_le_pi_norm _ μ
      have h1 := hC (e.symm (t, y)); simp only [pow_one, norm_iteratedFDeriv_zero] at h1
      exact (norm_complexRapidity_integrand_le' hm hf q₁ q₂ hw (e.symm (t, y))).trans
        ((le_div_iff₀ ht).mpr (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans h1))
    have hftc := integral_of_hasDerivAt_of_tendsto hderiv ((hyf.const_mul c).add hydf)
      (hlim atBot tendsto_abs_atBot_atTop) (hlim atTop tendsto_abs_atTop_atTop)
    rw [sub_self] at hftc
    have hadd : (c * ∫ t : ℝ, g t) + (∫ t : ℝ, Complex.exp (I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w)) *
        schwartzCoordDeriv μ f (e.symm (t, y))) = 0 := by
      rw [← integral_const_mul]
      exact (integral_add (f := fun t : ℝ => c * g t)
        (g := fun t : ℝ => Complex.exp (I * minkowskiPairRC (e.symm (t, y)) (complexRapidityFourMom m q₁ q₂ w)) *
          schwartzCoordDeriv μ f (e.symm (t, y))) (hyf.const_mul c) hydf).symm.trans hftc
    have hneg := eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hadd)
    exact hneg.trans (by dsimp only [g]; ring)
  refine ⟨by
    have h0 := hibp 0 (I * ((transMass m q₁ q₂ : ℂ) * Complex.cosh w)) fun x t => by
      rw [minkowskiPairRC_complexRapidity_eq', minkowskiPairRC_complexRapidity_eq']; simp; ring
    simpa only [neg_mul] using h0,
    by
    have h1 := hibp 1 (-I * ((transMass m q₁ q₂ : ℂ) * Complex.sinh w)) fun x t => by
      rw [minkowskiPairRC_complexRapidity_eq', minkowskiPairRC_complexRapidity_eq']; simp; ring
    simpa only [neg_mul, neg_neg] using h1⟩

/-- **Uniform Rapidity-Strip Exponential Decay:**
`‖complexRapidityFourier m f q₁ q₂ w‖ ≤ C * exp (-|w.re|)` uniformly for all `w` with `-π ≤ Im w ≤ 0`. -/
theorem complexRapidityFourier_exp_bound {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (q₁ q₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.im ∈ Set.Icc (-Real.pi) 0 →
      ‖complexRapidityFourier m f q₁ q₂ w‖ ≤ C * Real.exp (-|w.re|) := by
  let g₁ : TestFn4D := schwartzCoordDeriv 0 f - schwartzCoordDeriv 1 f
  let g₂ : TestFn4D := schwartzCoordDeriv 0 f + schwartzCoordDeriv 1 f
  have hsup0 := support_schwartzCoordDeriv_rightWedge 0 hf
  have hsup1 := support_schwartzCoordDeriv_rightWedge 1 hf
  have hg1_sup : Function.support g₁ ⊆ rightWedge := fun x hx => by
    by_contra hxW
    exact hx (by change schwartzCoordDeriv 0 f x - schwartzCoordDeriv 1 f x = 0
                 rw [Function.notMem_support.mp fun h => hxW (hsup0 h), Function.notMem_support.mp fun h => hxW (hsup1 h), sub_self])
  have hg2_sup : Function.support g₂ ⊆ rightWedge := fun x hx => by
    by_contra hxW
    exact hx (by change schwartzCoordDeriv 0 f x + schwartzCoordDeriv 1 f x = 0
                 rw [Function.notMem_support.mp fun h => hxW (hsup0 h), Function.notMem_support.mp fun h => hxW (hsup1 h), add_zero])
  have hL1 (g : TestFn4D) (hg : Function.support g ⊆ rightWedge) (w : ℂ) (hw : w.im ∈ Set.Icc (-Real.pi) 0) :
      ‖complexRapidityFourier m g q₁ q₂ w‖ ≤ ∫ x : Momentum, ‖g x‖ :=
    (norm_integral_le_integral_norm _).trans (integral_mono (integrable_complexRapidity_integrand hm hg q₁ q₂ hw).norm
      g.integrable.norm fun x => norm_complexRapidity_integrand_le' hm hg q₁ q₂ hw x)
  set C : ℝ := ((∫ x : Momentum, ‖g₁ x‖) + ∫ x : Momentum, ‖g₂ x‖) / transMass m q₁ q₂
  have htm : 0 < transMass m q₁ q₂ := transMass_pos hm q₁ q₂
  refine ⟨C, by positivity, fun w hw => ?_⟩
  obtain ⟨hd0, hd1⟩ := complexRapidityFourier_coordDeriv_01 hm hf q₁ q₂ hw
  have hlin (s : ℝ) : complexRapidityFourier m (schwartzCoordDeriv 0 f + (s : ℂ) • schwartzCoordDeriv 1 f) q₁ q₂ w =
      complexRapidityFourier m (schwartzCoordDeriv 0 f) q₁ q₂ w + (s : ℂ) * complexRapidityFourier m (schwartzCoordDeriv 1 f) q₁ q₂ w := by
    unfold complexRapidityFourier
    rw [← integral_const_mul, ← integral_add (integrable_complexRapidity_integrand hm hsup0 q₁ q₂ hw)
      ((integrable_complexRapidity_integrand hm hsup1 q₁ q₂ hw).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_add]; ring)
  have hg1_eq : complexRapidityFourier m g₁ q₁ q₂ w = (-I * (transMass m q₁ q₂ : ℂ) * Complex.exp w) * complexRapidityFourier m f q₁ q₂ w := by
    have h1 : g₁ = schwartzCoordDeriv 0 f + ((-1 : ℝ) : ℂ) • schwartzCoordDeriv 1 f := by ext x; simp [g₁, sub_eq_add_neg]
    rw [h1, hlin (-1), hd0, hd1]; unfold Complex.cosh Complex.sinh; push_cast; ring
  have hg2_eq : complexRapidityFourier m g₂ q₁ q₂ w = (-I * (transMass m q₁ q₂ : ℂ) * Complex.exp (-w)) * complexRapidityFourier m f q₁ q₂ w := by
    have h2 : g₂ = schwartzCoordDeriv 0 f + ((1 : ℝ) : ℂ) • schwartzCoordDeriv 1 f := by ext x; simp [g₂]
    rw [h2, hlin 1, hd0, hd1]; unfold Complex.cosh Complex.sinh; push_cast; ring
  rcases le_total 0 w.re with hre | hre
  · have hn := congr_arg norm hg1_eq
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg htm.le, Complex.norm_exp] at hn
    have hle := hn.symm.le.trans (hL1 g₁ hg1_sup w hw)
    rw [abs_of_nonneg hre, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos w.re)]
    have hle1 : transMass m q₁ q₂ * (‖complexRapidityFourier m f q₁ q₂ w‖ * Real.exp w.re) ≤
        (∫ x : Momentum, ‖g₁ x‖) + ∫ x : Momentum, ‖g₂ x‖ := by
      have h2nn : 0 ≤ ∫ x : Momentum, ‖g₂ x‖ := integral_nonneg fun _ => norm_nonneg _
      nlinarith
    exact (le_div_iff₀' htm).mpr hle1
  · have hn := congr_arg norm hg2_eq
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg htm.le, Complex.norm_exp, Complex.neg_re] at hn
    have hle := hn.symm.le.trans (hL1 g₂ hg2_sup w hw)
    rw [abs_of_nonpos hre, neg_neg]
    have hle2 : transMass m q₁ q₂ * (‖complexRapidityFourier m f q₁ q₂ w‖ * Real.exp (-w.re)) ≤
        (∫ x : Momentum, ‖g₁ x‖) + ∫ x : Momentum, ‖g₂ x‖ := by
      have h1nn : 0 ≤ ∫ x : Momentum, ‖g₁ x‖ := integral_nonneg fun _ => norm_nonneg _
      nlinarith
    have hdiv : ‖complexRapidityFourier m f q₁ q₂ w‖ * Real.exp (-w.re) ≤ C := (le_div_iff₀' htm).mpr hle2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos w.re)] at hdiv; exact hdiv

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
