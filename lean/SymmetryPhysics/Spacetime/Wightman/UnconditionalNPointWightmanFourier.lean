/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointDistributionalCPT
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# `n`-Point Minkowski Fourier Continuous Linear Equivalence and Partial Inversion

Lifts `nPointMinkFourierPos m` to a continuous linear equivalence
`nPointMinkFourierPosCLE m : SchwartzConfig m ≃L[ℂ] SchwartzConfig m` via Mathlib's
`FourierTransform.fourierCLE`, proving:

1. **Exact Forward and Inverse Integral Formulas (`nPointMinkFourierPosCLE_apply`,
   `nPointMinkFourierPosCLE_symm_apply`):** Matches `nPointMinkFourierPos m` pointwise and gives
   the `(2π)^{-4m}` inverse Minkowski Fourier integral.
2. **Reversal and `SL(2, ℂ)` Equivariance (`nPointMinkFourierPosCLE_revSchwartz`,
   `nPointMinkFourierPosCLE_sl2ActSchwartz`).**
3. **Single-Coordinate Partial Fourier Inversion (`minkFourierPos_slice_nPointMinkFourierInv_eq_zero`):**
   If `ψ ∈ SchwartzConfig (n + 1)` vanishes whenever `p k = q`, then the `k`-th coordinate slice
   of `(nPointMinkFourierPosCLE (n + 1)).symm ψ` has vanishing 4D Minkowski Fourier transform at `q`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal FourierTransform

noncomputable section

/-- Shorthand for the `m`-point complex Schwartz space `𝓢((ℝ⁴)^m, ℂ)`. -/
abbrev SchwartzConfig (m : ℕ) := SchwartzMap (Fin m → Momentum) ℂ

/-- Lifts a continuous `ℝ`-linear equivalence `e : E₁ ≃L[ℝ] E₂` to a `ℂ`-linear equivalence on
Schwartz spaces `𝓢(E₂, ℂ) ≃L[ℂ] 𝓢(E₁, ℂ)` by precomposition. -/
def schwartzCompCLE {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : E₁ ≃L[ℝ] E₂) :
    SchwartzMap E₂ ℂ ≃L[ℂ] SchwartzMap E₁ ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm)
    (fun φ => by ext x; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply])
    (fun φ => by ext x; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply])

lemma schwartzCompCLE_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : E₁ ≃L[ℝ] E₂)
    (φ : SchwartzMap E₂ ℂ) (x : E₁) :
    schwartzCompCLE e φ x = φ (e x) := rfl

/-- Flattening continuous linear equivalence `(Fin m → Momentum) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * 4))`. -/
def eucConfigEquiv (m : ℕ) : (Fin m → Momentum) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * 4)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (WithLp.equiv 2 (Fin (m * 4) → ℝ)).symm
        (fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
      invFun := fun v k μ => (WithLp.equiv 2 (Fin (m * 4) → ℝ) v) (finProdFinEquiv (k, μ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        funext k μ
        change x (finProdFinEquiv.symm (finProdFinEquiv (k, μ))).1
          (finProdFinEquiv.symm (finProdFinEquiv (k, μ))).2 = x k μ
        rw [Equiv.symm_apply_apply]
      right_inv := fun v => by
        ext i
        change v.ofLp (finProdFinEquiv (finProdFinEquiv.symm i)) = v.ofLp i
        rw [Equiv.apply_symm_apply] }

private lemma etaDiag_mul_self (μ : Fin 4) : etaDiag μ * etaDiag μ = 1 := by
  fin_cases μ <;> simp [etaDiag]

/-- Minkowski metric sign-flip equivalence `(p_k)_μ ↦ η_{μμ} (p_k)_μ`. -/
def minkFlipConfigCLE (m : ℕ) : (Fin m → Momentum) ≃L[ℝ] (Fin m → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p k μ => etaDiag μ * p k μ
      invFun := fun p k μ => etaDiag μ * p k μ
      map_add' := fun _ _ => by funext k μ; simp [mul_add]
      map_smul' := fun _ _ => by funext k μ; simp; ring
      left_inv := fun p => by funext k μ; dsimp only; rw [← mul_assoc, etaDiag_mul_self, one_mul]
      right_inv := fun p => by funext k μ; dsimp only; rw [← mul_assoc, etaDiag_mul_self, one_mul] }

lemma minkFlipConfigCLE_invol (m : ℕ) (p : Fin m → Momentum) :
    minkFlipConfigCLE m (minkFlipConfigCLE m p) = p :=
  (minkFlipConfigCLE m).left_inv p

/-- Rescaling equivalence `p ↦ c • p` on `Fin m → Momentum` for `c ≠ 0`. -/
def scaleConfigCLE (m : ℕ) {c : ℝ} (hc : c ≠ 0) : (Fin m → Momentum) ≃L[ℝ] (Fin m → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => c • p
      invFun := fun p => c⁻¹ • p
      map_add' := fun x y => smul_add c x y
      map_smul' := fun r x => smul_comm c r x
      left_inv := fun p => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun p => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul] }

/-- Real `SL(2, ℂ)` action equivalence `x ↦ sl2ActConfig A x` on `Fin m → Momentum`. -/
def sl2ActConfigCLE (m : ℕ) (A : SL2C) : (Fin m → Momentum) ≃L[ℝ] (Fin m → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := sl2ActConfig A
      invFun := sl2ActConfig A⁻¹
      map_add' := fun x y => funext fun k => sl2Act_add A (x k) (y k)
      map_smul' := fun r x => funext fun k => sl2Act_smul A r (x k)
      left_inv := sl2ActConfig_inv_left A
      right_inv := sl2ActConfig_inv_right A }

/-- Pullback `(sl2ActSchwartz m A φ) x = φ (sl2ActConfig A⁻¹ x)` on `SchwartzConfig m`. -/
def sl2ActSchwartz (m : ℕ) (A : SL2C) : SchwartzConfig m ≃L[ℂ] SchwartzConfig m :=
  schwartzCompCLE (sl2ActConfigCLE m A⁻¹)

lemma sl2ActSchwartz_apply {m : ℕ} (A : SL2C) (φ : SchwartzConfig m) (x : Fin m → Momentum) :
    sl2ActSchwartz m A φ x = φ (sl2ActConfig A⁻¹ x) := rfl

lemma inner_eucConfigEquiv_minkFlip {m : ℕ} (p x : Fin m → Momentum) :
    inner ℝ (eucConfigEquiv m x) (eucConfigEquiv m (minkFlipConfigCLE m p)) =
      ∑ k : Fin m, minkowskiBilin (p k) (x k) := by
  rw [PiLp.inner_apply]
  have hsum := Equiv.sum_comp finProdFinEquiv (fun i : Fin (m * 4) =>
    inner ℝ ((eucConfigEquiv m x).ofLp i) ((eucConfigEquiv m (minkFlipConfigCLE m p)).ofLp i))
  rw [← hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he (y : Fin m → Momentum) (μ : Fin 4) :
      (eucConfigEquiv m y).ofLp (finProdFinEquiv (k, μ)) = y k μ := by
    change y (finProdFinEquiv.symm (finProdFinEquiv (k, μ))).1
      (finProdFinEquiv.symm (finProdFinEquiv (k, μ))).2 = y k μ
    rw [Equiv.symm_apply_apply]
  have hf (μ : Fin 4) : minkFlipConfigCLE m p k μ = etaDiag μ * p k μ := rfl
  simp only [RCLike.inner_apply, conj_trivial, he, hf, Fin.sum_univ_four, etaDiag,
    minkowskiBilin, minkDot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma measurePreserving_eucConfigEquiv (m : ℕ) :
    MeasurePreserving (eucConfigEquiv m) (volume : Measure (Fin m → Momentum)) volume := by
  have hmeas : Measurable (eucConfigEquiv m) := (eucConfigEquiv m).continuous.measurable
  refine ⟨hmeas, ?_⟩
  let e1 : (Fin m → Momentum) ≃ᵐ (Fin (m * 4) → ℝ) :=
    { toFun := fun x i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      invFun := fun v k μ => v (finProdFinEquiv (k, μ))
      left_inv := fun x => by funext k μ; dsimp only; rw [Equiv.symm_apply_apply]
      right_inv := fun v => by funext i; dsimp only; rw [Equiv.apply_symm_apply]
      measurable_toFun := measurable_pi_lambda _ fun i =>
        (measurable_pi_apply (finProdFinEquiv.symm i).2).comp (measurable_pi_apply (finProdFinEquiv.symm i).1)
      measurable_invFun := measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun μ =>
        measurable_pi_apply (finProdFinEquiv (k, μ)) }
  have hmp1 : MeasurePreserving e1 (volume : Measure (Fin m → Momentum)) volume := by
    refine ⟨e1.measurable, ?_⟩
    rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e1.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e1 ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun k : Fin m => Set.univ.pi (fun μ : Fin 4 => s (finProdFinEquiv (k, μ)))) := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, e1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      refine ⟨fun h k μ => ?_, fun h i => ?_⟩
      · have h1 := h (finProdFinEquiv (k, μ))
        simpa [Equiv.symm_apply_apply] using h1
      · have h1 := h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
        rwa [Equiv.apply_symm_apply] at h1
    rw [hpre, volume_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin m × Fin 4 => volume (s (finProdFinEquiv p))).symm.trans
      (Equiv.prod_comp finProdFinEquiv fun i : Fin (m * 4) => volume (s i))
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m * 4) → ℝ))
      (volume : Measure (Fin (m * 4) → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin (m * 4)))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m * 4))).symm
  exact (hmp2.comp hmp1).map_eq

lemma measurePreserving_minkFlipConfigCLE (m : ℕ) :
    MeasurePreserving (minkFlipConfigCLE m) (volume : Measure (Fin m → Momentum)) volume := by
  have hmeas : Measurable (minkFlipConfigCLE m) := (minkFlipConfigCLE m).continuous.measurable
  refine ⟨hmeas, ?_⟩
  rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : minkFlipConfigCLE m ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k => (fun q : Momentum => fun μ => etaDiag μ * q μ) ⁻¹' s k) := by
    ext p; simp [minkFlipConfigCLE]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  let L : Momentum ≃ₗ[ℝ] Momentum :=
    { toFun := fun q μ => etaDiag μ * q μ
      invFun := fun q μ => etaDiag μ * q μ
      map_add' := fun _ _ => by funext μ; simp [mul_add]
      map_smul' := fun _ _ => by funext μ; simp; ring
      left_inv := fun q => by funext μ; dsimp only; rw [← mul_assoc, etaDiag_mul_self, one_mul]
      right_inv := fun q => by funext μ; dsimp only; rw [← mul_assoc, etaDiag_mul_self, one_mul] }
  have hdet : |LinearMap.det (L.symm : Momentum →ₗ[ℝ] Momentum)| = 1 := by
    have hmat : (L.symm : Momentum →ₗ[ℝ] Momentum) = Matrix.toLin' (Matrix.diagonal etaDiag) :=
      LinearMap.ext fun q => by funext μ; simp [L, Matrix.mulVec_diagonal]
    rw [hmat, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_four]
    simp [etaDiag]
  have hvol := Measure.addHaar_preimage_linearEquiv (volume : Measure Momentum) L (s k)
  rw [hdet, ENNReal.ofReal_one, one_mul] at hvol
  exact hvol

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by positivity

/-- **Minkowski Fourier Continuous Linear Equivalence:** Lifts `nPointMinkFourierPos m` to a
continuous linear equivalence `SchwartzConfig m ≃L[ℂ] SchwartzConfig m`. -/
def nPointMinkFourierPosCLE (m : ℕ) : SchwartzConfig m ≃L[ℂ] SchwartzConfig m :=
  let toEuc : SchwartzConfig m ≃L[ℂ] SchwartzMap (EuclideanSpace ℝ (Fin (m * 4))) ℂ :=
    schwartzCompCLE (eucConfigEquiv m).symm
  let fourierInvEuc : SchwartzMap (EuclideanSpace ℝ (Fin (m * 4))) ℂ ≃L[ℂ]
      SchwartzMap (EuclideanSpace ℝ (Fin (m * 4))) ℂ :=
    (FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin (m * 4))) ℂ)).symm
  let pullback : SchwartzConfig m ≃L[ℂ] SchwartzConfig m :=
    schwartzCompCLE ((minkFlipConfigCLE m).trans (scaleConfigCLE m (inv_ne_zero two_pi_ne_zero)))
  toEuc.trans (fourierInvEuc.trans (toEuc.symm.trans pullback))

/-- Pointwise identity: `nPointMinkFourierPosCLE m φ p = nPointMinkFourierPos m φ p`. -/
theorem nPointMinkFourierPosCLE_apply {m : ℕ} (φ : SchwartzConfig m) (p : Fin m → Momentum) :
    nPointMinkFourierPosCLE m φ p = nPointMinkFourierPos m φ p := by
  let q : Fin m → Momentum := (2 * Real.pi)⁻¹ • minkFlipConfigCLE m p
  have hlhs : nPointMinkFourierPosCLE m φ p =
      (𝓕⁻ (schwartzCompCLE (eucConfigEquiv m).symm φ)) (eucConfigEquiv m q) := by
    change (schwartzCompCLE (eucConfigEquiv m).symm).symm
      (𝓕⁻ (schwartzCompCLE (eucConfigEquiv m).symm φ)) q = _
    rfl
  rw [hlhs, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hemb := (eucConfigEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← (measurePreserving_eucConfigEquiv m).integral_comp hemb]
  unfold nPointMinkFourierPos
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [schwartzCompCLE_apply, q]
  rw [ContinuousLinearEquiv.symm_apply_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    map_smul, inner_smul_right, inner_eucConfigEquiv_minkFlip, mul_comm]
  congr 2
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast two_pi_ne_zero
  push_cast; field_simp [hpiC]

/-- Exact integral formula for `(nPointMinkFourierPosCLE m).symm ψ x`. -/
theorem nPointMinkFourierPosCLE_symm_apply {m : ℕ} (ψ : SchwartzConfig m) (x : Fin m → Momentum) :
    (nPointMinkFourierPosCLE m).symm ψ x =
      (((2 * Real.pi) ^ (4 * m) : ℝ)⁻¹ : ℂ) *
        ∫ p : Fin m → Momentum,
          ψ p * Complex.exp (-I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ)) := by
  let S : (Fin m → Momentum) ≃L[ℝ] (Fin m → Momentum) :=
    (minkFlipConfigCLE m).trans (scaleConfigCLE m (inv_ne_zero two_pi_ne_zero))
  have hlhs : (nPointMinkFourierPosCLE m).symm ψ x =
      (𝓕 (schwartzCompCLE (eucConfigEquiv m).symm (schwartzCompCLE S.symm ψ)))
        (eucConfigEquiv m x) := by
    change (schwartzCompCLE (eucConfigEquiv m).symm).symm
      (𝓕 (schwartzCompCLE (eucConfigEquiv m).symm ((schwartzCompCLE S).symm ψ))) x = _
    rfl
  rw [hlhs, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hemb := (eucConfigEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← (measurePreserving_eucConfigEquiv m).integral_comp hemb]
  have hS_inv (q : Fin m → Momentum) : S.symm q = minkFlipConfigCLE m ((2 * Real.pi) • q) := by
    funext k μ; simp [S, minkFlipConfigCLE, scaleConfigCLE]
  have hF_eq : (fun q : Fin m → Momentum =>
      Real.fourierChar (-inner ℝ (eucConfigEquiv m q) (eucConfigEquiv m x)) •
        (schwartzCompCLE (eucConfigEquiv m).symm (schwartzCompCLE S.symm ψ)) (eucConfigEquiv m q)) =
      fun q : Fin m → Momentum =>
        ψ (minkFlipConfigCLE m ((2 * Real.pi) • q)) *
          Complex.exp (-I * ∑ k : Fin m, (minkowskiBilin (minkFlipConfigCLE m ((2 * Real.pi) • q) k) (x k) : ℂ)) := by
    funext q
    simp only [schwartzCompCLE_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hS_inv q, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 2
    have hinner : ∑ k : Fin m, minkowskiBilin (minkFlipConfigCLE m ((2 * Real.pi) • q) k) (x k) =
        (2 * Real.pi) * inner ℝ (eucConfigEquiv m q) (eucConfigEquiv m x) := by
      rw [← inner_eucConfigEquiv_minkFlip, minkFlipConfigCLE_invol, map_smul, inner_smul_right, real_inner_comm]
    rw [← Complex.ofReal_sum, hinner]; push_cast; ring
  rw [hF_eq]
  let g : (Fin m → Momentum) → ℂ := fun p =>
    ψ p * Complex.exp (-I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ))
  have hg_comp : (fun q : Fin m → Momentum =>
      ψ (minkFlipConfigCLE m ((2 * Real.pi) • q)) *
        Complex.exp (-I * ∑ k : Fin m, (minkowskiBilin (minkFlipConfigCLE m ((2 * Real.pi) • q) k) (x k) : ℂ))) =
      fun q => g ((2 * Real.pi) • (minkFlipConfigCLE m q)) := by
    funext q; dsimp only [g]; rw [(minkFlipConfigCLE m).map_smul]
  rw [hg_comp]
  have hemb_flip := (minkFlipConfigCLE m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [(measurePreserving_minkFlipConfigCLE m).integral_comp hemb_flip
    (g := fun y => g ((2 * Real.pi) • y))]
  have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (Fin m → Momentum))) (hR := (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) g (2 * Real.pi)
  have hfin : Module.finrank ℝ (Fin m → Momentum) = 4 * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [Momentum]; ring
  rw [hfin] at hscale
  simpa [g, Complex.real_smul] using hscale

lemma nPointMinkFourierPosCLE_revSchwartz {m : ℕ} (φ : SchwartzConfig m) :
    nPointMinkFourierPosCLE m (revSchwartz m φ) = revSchwartz m (nPointMinkFourierPosCLE m φ) := by
  ext p; rw [nPointMinkFourierPosCLE_apply, revSchwartz_apply, nPointMinkFourierPosCLE_apply]
  exact nPointMinkFourierPos_revSchwartz φ p

lemma nPointMinkFourierPosCLE_sl2ActSchwartz {m : ℕ} (A : SL2C) (φ : SchwartzConfig m) :
    nPointMinkFourierPosCLE m (sl2ActSchwartz m A φ) =
      sl2ActSchwartz m A (nPointMinkFourierPosCLE m φ) := by
  ext p; rw [nPointMinkFourierPosCLE_apply, sl2ActSchwartz_apply, nPointMinkFourierPosCLE_apply]
  unfold nPointMinkFourierPos
  have hmeas : Measurable (sl2ActConfig (m := m) A) := (continuous_sl2ActConfig A).measurable
  have hcont : Continuous fun x : Fin m → Momentum =>
      φ (sl2ActConfig A⁻¹ x) * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ)) :=
    (φ.continuous.comp (continuous_sl2ActConfig A⁻¹)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        Complex.continuous_ofReal.comp (by unfold minkowskiBilin minkDot; fun_prop))))
  have hchg := integral_map (μ := (volume : Measure (Fin m → Momentum))) hmeas.aemeasurable
    hcont.aestronglyMeasurable
  rw [measure_map_sl2ActConfig_volume A] at hchg
  simp_rw [sl2ActSchwartz_apply]
  rw [hchg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only; rw [sl2ActConfig_inv_left A y]
  congr 3; refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := minkowskiBilin_sl2Act A⁻¹ (p k) (sl2Act A (y k))
  rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one] at h1
  exact congr_arg Complex.ofReal h1.symm

lemma nPointMinkFourierPosCLE_symm_sl2ActSchwartz {m : ℕ} (A : SL2C) (ψ : SchwartzConfig m) :
    (nPointMinkFourierPosCLE m).symm (sl2ActSchwartz m A ψ) =
      sl2ActSchwartz m A ((nPointMinkFourierPosCLE m).symm ψ) := by
  apply (nPointMinkFourierPosCLE m).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, nPointMinkFourierPosCLE_sl2ActSchwartz,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Single-coordinate slice `u ↦ φ (Function.update x k u)` as a 4D Schwartz function. -/
def sliceSchwartz {m : ℕ} (k : Fin m) (x : Fin m → Momentum) (φ : SchwartzConfig m) : TestFn4D :=
  let ins : Momentum →L[ℝ] (Fin m → Momentum) := LinearMap.toContinuousLinearMap
    { toFun := fun u => Pi.single (M := fun _ : Fin m => Momentum) k u
      map_add' := fun u v => by funext j; by_cases hj : j = k <;> simp [hj]
      map_smul' := fun r u => by funext j; by_cases hj : j = k <;> simp [hj] }
  let x0 : Fin m → Momentum := Function.update x k 0
  let φ_shift : SchwartzConfig m := φ.compSubConstCLM ℂ (-x0)
  have hupd (u : Momentum) : Function.update x k u = ins u - (-x0) := by
    funext j; by_cases hj : j = k
    · subst hj; simp [ins, x0]
    · simp [ins, x0, hj]
  have hfn : (fun u : Momentum => φ (Function.update x k u)) = (φ_shift : (Fin m → Momentum) → ℂ) ∘ ins :=
    funext fun u => by change φ (Function.update x k u) = φ (ins u - (-x0)); rw [hupd]
  { toFun := fun u => φ (Function.update x k u)
    smooth' := by rw [hfn]; exact (φ_shift.smooth ⊤).comp ins.contDiff
    decay' := fun K N => by
      obtain ⟨C, hC⟩ := φ_shift.decay' K N
      refine ⟨C * ‖ins‖ ^ N, fun u => ?_⟩
      rw [hfn, ins.iteratedFDeriv_comp_right ((φ_shift.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) u le_rfl]
      have hnorm_u : ‖u‖ = ‖ins u‖ := by
        apply le_antisymm
        · simpa [ins] using norm_le_pi_norm (ins u) k
        · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j => by
            by_cases hj : j = k
            · subst hj; simp [ins]
            · simp [ins, hj, norm_nonneg]
      have hcomp : ‖(iteratedFDeriv ℝ N (⇑φ_shift) (ins u)).compContinuousLinearMap (fun _ => ins)‖ ≤
          ‖iteratedFDeriv ℝ N (⇑φ_shift) (ins u)‖ * ‖ins‖ ^ N :=
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => le_rfl)
            (norm_nonneg _)).trans_eq (by simp))
      calc ‖u‖ ^ K * ‖(iteratedFDeriv ℝ N (⇑φ_shift) (ins u)).compContinuousLinearMap (fun _ => ins)‖
          ≤ ‖ins u‖ ^ K * (‖iteratedFDeriv ℝ N (⇑φ_shift) (ins u)‖ * ‖ins‖ ^ N) := by
            rw [hnorm_u]; exact mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) K)
        _ = (‖ins u‖ ^ K * ‖iteratedFDeriv ℝ N (⇑φ_shift) (ins u)‖) * ‖ins‖ ^ N := by ring
        _ ≤ C * ‖ins‖ ^ N := mul_le_mul_of_nonneg_right (hC (ins u)) (pow_nonneg (norm_nonneg _) N) }

lemma sliceSchwartz_apply {m : ℕ} (k : Fin m) (x : Fin m → Momentum) (φ : SchwartzConfig m) (u : Momentum) :
    sliceSchwartz k x φ u = φ (Function.update x k u) := rfl

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-I * (r : ℂ))‖ = 1 := by
  rw [show -I * (r : ℂ) = ((-r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

lemma continuous_piFinSuccAbove_symm {n : ℕ} (k : Fin (n + 1)) :
    Continuous (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Momentum) k).symm := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = k
  · subst hi
    exact continuous_fst.congr fun z => by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    exact ((continuous_apply j).comp continuous_snd).congr fun z => by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- **Single-Coordinate Partial Fourier Inversion:** If `ψ : SchwartzConfig (n + 1)` vanishes
whenever `p k = q`, then the `k`-th slice of `(nPointMinkFourierPosCLE (n + 1)).symm ψ` has
vanishing 4D Minkowski Fourier transform at `q`. -/
theorem minkFourierPos_slice_nPointMinkFourierInv_eq_zero {n : ℕ} (k : Fin (n + 1))
    (ψ : SchwartzConfig (n + 1)) (x : Fin (n + 1) → Momentum) (q : Momentum)
    (hvan : ∀ p : Fin (n + 1) → Momentum, p k = q → ψ p = 0) :
    minkFourierPos (sliceSchwartz k x ((nPointMinkFourierPosCLE (n + 1)).symm ψ)) q = 0 := by
  let e : (Fin (n + 1) → Momentum) ≃ᵐ Momentum × (Fin n → Momentum) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Momentum) k
  have he_cont : Continuous e.symm := continuous_piFinSuccAbove_symm k
  have hmp : MeasurePreserving e.symm
      ((volume : Measure Momentum).prod (volume : Measure (Fin n → Momentum)))
      (volume : Measure (Fin (n + 1) → Momentum)) := by
    rw [volume_pi, volume_pi]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure Momentum)) k).symm
  let c : ℂ := (((2 * Real.pi) ^ (4 * (n + 1)) : ℝ)⁻¹ : ℂ)
  let h : Momentum → ℂ := fun p₀ =>
    ∫ r : Fin n → Momentum,
      ψ (e.symm (p₀, r)) * Complex.exp (-I * ∑ j : Fin n, (minkowskiBilin (r j) (x (k.succAbove j)) : ℂ))
  have hslice_eq (u : Momentum) :
      sliceSchwartz k x ((nPointMinkFourierPosCLE (n + 1)).symm ψ) u =
        c * ∫ p₀ : Momentum, h p₀ * Complex.exp (-I * (minkowskiBilin p₀ u : ℂ)) := by
    rw [sliceSchwartz_apply, nPointMinkFourierPosCLE_symm_apply]
    congr 1
    let G : (Fin (n + 1) → Momentum) → ℂ := fun p =>
      ψ p * Complex.exp (-I * ∑ i : Fin (n + 1), (minkowskiBilin (p i) (Function.update x k u i) : ℂ))
    have hG_int : Integrable G volume :=
      (schwartz_config_integrable ψ).norm.mono'
        (ψ.continuous.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
            Complex.continuous_ofReal.comp (by unfold minkowskiBilin minkDot; fun_prop)))).aestronglyMeasurable)
        (ae_of_all _ fun p => by
          rw [norm_mul, ← Complex.ofReal_sum, norm_exp_neg_I_ofReal, mul_one])
    have hG_prod : Integrable (fun z : Momentum × (Fin n → Momentum) => G (e.symm z))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hG_int
    rw [← hmp.integral_comp' (g := G), integral_prod _ hG_prod]
    refine integral_congr_ae (ae_of_all _ fun p₀ => ?_)
    dsimp only [h]; rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only [G]
    have hsum : (∑ i : Fin (n + 1), (minkowskiBilin (e.symm (p₀, r) i) (Function.update x k u i) : ℂ)) =
        (minkowskiBilin p₀ u : ℂ) + ∑ j : Fin n, (minkowskiBilin (r j) (x (k.succAbove j)) : ℂ) := by
      rw [Fin.sum_univ_succAbove _ k]
      simp [e, Function.update_self]
    rw [hsum, mul_add, Complex.exp_add]; ring
  have hh_int : Integrable h volume := by
    have hprod : Integrable (fun z : Momentum × (Fin n → Momentum) =>
        ψ (e.symm z) * Complex.exp (-I * ∑ j : Fin n, (minkowskiBilin (z.2 j) (x (k.succAbove j)) : ℂ)))
        (volume.prod volume) := by
      have hψ_prod : Integrable (fun z : Momentum × (Fin n → Momentum) => ‖ψ (e.symm z)‖) (volume.prod volume) :=
        (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (schwartz_config_integrable ψ).norm
      refine hψ_prod.mono' ((ψ.continuous.comp he_cont).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          Complex.continuous_ofReal.comp (by unfold minkowskiBilin minkDot; fun_prop)))).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [norm_mul, ← Complex.ofReal_sum, norm_exp_neg_I_ofReal, mul_one])
    exact hprod.integral_prod_left
  have hh_cont : Continuous h := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun r => (((n + 1 : ℝ) ^ (8 * n)) *
        (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ (8 * n) 0 ψ)) *
        ((1 + ∑ j : Fin n, ‖r j‖) ^ (8 * n))⁻¹)
      (fun p₀ => (ψ.continuous.comp (he_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          Complex.continuous_ofReal.comp (by unfold minkowskiBilin minkDot; fun_prop)))).aestronglyMeasurable)
      (fun p₀ => ae_of_all _ fun r => by
        rw [norm_mul, ← Complex.ofReal_sum, norm_exp_neg_I_ofReal, mul_one]
        have hS : 0 ≤ ∑ j : Fin n, ‖r j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hpos : 0 < (1 + ∑ j : Fin n, ‖r j‖) ^ (8 * n) := pow_pos (by linarith) (8 * n)
        have hr_le : ‖r‖ ≤ ‖e.symm (p₀, r)‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
            simpa [e] using norm_le_pi_norm (e.symm (p₀, r)) (k.succAbove j)
        have hsum_le : ∑ j : Fin n, ‖r j‖ ≤ (n : ℝ) * ‖e.symm (p₀, r)‖ :=
          (Finset.sum_le_sum fun j _ => (norm_le_pi_norm r j).trans hr_le).trans_eq (by simp)
        have hbase : 1 + ∑ j : Fin n, ‖r j‖ ≤ (n + 1 : ℝ) * max 1 ‖e.symm (p₀, r)‖ := by
          have h1 : 1 ≤ max 1 ‖e.symm (p₀, r)‖ := le_max_left _ _
          have h2 : ‖e.symm (p₀, r)‖ ≤ max 1 ‖e.symm (p₀, r)‖ := le_max_right _ _
          nlinarith
        have hmax_pow : (max 1 ‖e.symm (p₀, r)‖) ^ (8 * n) ≤ 1 + ‖e.symm (p₀, r)‖ ^ (8 * n) := by
          rcases le_total ‖e.symm (p₀, r)‖ 1 with hle | hge
          · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg (e.symm (p₀, r))) (8 * n)]
          · rw [max_eq_right hge]; linarith
        have h0 := SchwartzMap.norm_le_seminorm ℂ ψ (e.symm (p₀, r))
        have h8 : ‖e.symm (p₀, r)‖ ^ (8 * n) * ‖ψ (e.symm (p₀, r))‖ ≤ SchwartzMap.seminorm ℂ (8 * n) 0 ψ := by
          simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ (8 * n) 0 ψ (e.symm (p₀, r))
        have hmul : (1 + ∑ j : Fin n, ‖r j‖) ^ (8 * n) * ‖ψ (e.symm (p₀, r))‖ ≤
            (n + 1 : ℝ) ^ (8 * n) * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ (8 * n) 0 ψ) :=
          calc _ ≤ ((n + 1 : ℝ) * max 1 ‖e.symm (p₀, r)‖) ^ (8 * n) * ‖ψ (e.symm (p₀, r))‖ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hbase (8 * n)) (norm_nonneg _)
            _ = (n + 1 : ℝ) ^ (8 * n) * ((max 1 ‖e.symm (p₀, r)‖) ^ (8 * n) * ‖ψ (e.symm (p₀, r))‖) := by rw [mul_pow, mul_assoc]
            _ ≤ (n + 1 : ℝ) ^ (8 * n) * ((1 + ‖e.symm (p₀, r)‖ ^ (8 * n)) * ‖ψ (e.symm (p₀, r))‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax_pow (norm_nonneg _)) (by positivity)
            _ = (n + 1 : ℝ) ^ (8 * n) * (‖ψ (e.symm (p₀, r))‖ + ‖e.symm (p₀, r)‖ ^ (8 * n) * ‖ψ (e.symm (p₀, r))‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h0 h8) (by positivity)
        calc ‖ψ (e.symm (p₀, r))‖ = ((1 + ∑ j : Fin n, ‖r j‖) ^ (8 * n) * ‖ψ (e.symm (p₀, r))‖) *
              ((1 + ∑ j : Fin n, ‖r j‖) ^ (8 * n))⁻¹ := by
                rw [mul_comm ((1 + _) ^ _), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le))
      ((integrable_inv_poly_volume n).const_mul _)
      (ae_of_all _ fun r =>
        (ψ.continuous.comp (he_cont.comp (continuous_id.prodMk continuous_const))).mul continuous_const)
  let hE : EuclideanSpace ℝ (Fin (1 * 4)) → ℂ := fun v =>
    h ((2 * Real.pi) • (minkFlipConfigCLE 1 ((eucConfigEquiv 1).symm v) 0))
  have hE_cont : Continuous hE :=
    hh_cont.comp (Continuous.const_smul ((continuous_apply 0).comp
      ((minkFlipConfigCLE 1).continuous.comp (eucConfigEquiv 1).symm.continuous)) (2 * Real.pi))
  have hE_int : Integrable hE volume := by
    have h1 : Integrable (fun p : Fin 1 → Momentum => h (p 0)) volume :=
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) Momentum).measurableEmbedding).mpr hh_int
    have h2 : Integrable (fun p : Fin 1 → Momentum => h (((2 * Real.pi) • p) 0)) volume :=
      (MeasureTheory.integrable_comp_smul_iff (μ := (volume : Measure (Fin 1 → Momentum)))
        (f := fun p : Fin 1 → Momentum => h (p 0)) two_pi_ne_zero).mpr h1
    have h3 : Integrable (fun p : Fin 1 → Momentum => h (((2 * Real.pi) • minkFlipConfigCLE 1 p) 0)) volume :=
      ((measurePreserving_minkFlipConfigCLE 1).integrable_comp_emb
        (minkFlipConfigCLE 1).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr h2
    exact ((measurePreserving_eucConfigEquiv 1).symm (eucConfigEquiv 1).toHomeomorph.toMeasurableEquiv
      |>.integrable_comp_emb (eucConfigEquiv 1).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr h3
  let g1 : TestFn4D := sliceSchwartz k x ((nPointMinkFourierPosCLE (n + 1)).symm ψ)
  have hg1_fourier (u : Momentum) :
      g1 u = c * ((2 * Real.pi) ^ 4 : ℂ) * (𝓕 hE) (eucConfigEquiv 1 (fun _ => u)) := by
    rw [hslice_eq u, Real.fourier_eq]
    have hemb := (eucConfigEquiv 1).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← (measurePreserving_eucConfigEquiv 1).integral_comp hemb]
    have hflip_eq : (fun p : Fin 1 → Momentum =>
        Real.fourierChar (-inner ℝ (eucConfigEquiv 1 p) (eucConfigEquiv 1 (fun _ => u))) •
          hE (eucConfigEquiv 1 p)) =
        fun p : Fin 1 → Momentum =>
          (fun w : Fin 1 → Momentum => h (w 0) * Complex.exp (-I * (minkowskiBilin (w 0) u : ℂ)))
            ((2 * Real.pi) • minkFlipConfigCLE 1 p) := by
      funext p; dsimp only [hE]
      rw [ContinuousLinearEquiv.symm_apply_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
      congr 2
      have hinner : minkowskiBilin (((2 * Real.pi) • minkFlipConfigCLE 1 p) 0) u =
          (2 * Real.pi) * inner ℝ (eucConfigEquiv 1 p) (eucConfigEquiv 1 (fun _ => u)) := by
        have h1 := inner_eucConfigEquiv_minkFlip ((2 * Real.pi) • minkFlipConfigCLE 1 p) (fun _ => u)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
        rw [← h1, (minkFlipConfigCLE 1).map_smul, minkFlipConfigCLE_invol, map_smul, inner_smul_right, real_inner_comm]
      rw [hinner]; push_cast; ring
    rw [hflip_eq]
    have hemb_flip := (minkFlipConfigCLE 1).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [(measurePreserving_minkFlipConfigCLE 1).integral_comp hemb_flip
      (g := fun y => h (((2 * Real.pi) • y) 0) * Complex.exp (-I * (minkowskiBilin (((2 * Real.pi) • y) 0) u : ℂ)))]
    have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (Fin 1 → Momentum))) (hR := (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
      (fun w : Fin 1 → Momentum => h (w 0) * Complex.exp (-I * (minkowskiBilin (w 0) u : ℂ))) (2 * Real.pi)
    have hfin : Module.finrank ℝ (Fin 1 → Momentum) = 4 := by
      rw [Module.finrank_pi_fintype]; simp [Momentum]
    rw [hfin] at hscale
    rw [hscale, Complex.real_smul, ← mul_assoc, mul_assoc c]
    have hcancel : ((2 * (Real.pi : ℂ)) ^ 4) * ((((2 * Real.pi) ^ 4 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      have hpos : ((2 * Real.pi) ^ 4 : ℝ) ≠ 0 := by positivity
      exact_mod_cast mul_inv_cancel₀ hpos
    rw [hcancel, mul_one]
    congr 1
    exact ((MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integral_comp'
      (g := fun p₀ => h p₀ * Complex.exp (-I * (minkowskiBilin p₀ u : ℂ)))).symm
  have hF_int : Integrable (𝓕 hE) volume := by
    have hc_ne : c ≠ 0 := by
      dsimp only [c]; exact inv_ne_zero (by exact_mod_cast (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne')
    have hpi_ne : ((2 * (Real.pi : ℂ)) ^ 4) ≠ 0 := pow_ne_zero 4 (by exact_mod_cast two_pi_ne_zero)
    have hne : c * ((2 * Real.pi) ^ 4 : ℂ) ≠ 0 := mul_ne_zero hc_ne hpi_ne
    have h1 : Integrable (fun u : Fin 1 → Momentum => g1 (u 0)) volume :=
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) Momentum).measurableEmbedding).mpr g1.integrable
    have h2 : Integrable (fun v : EuclideanSpace ℝ (Fin (1 * 4)) => g1 ((eucConfigEquiv 1).symm v 0)) volume :=
      ((measurePreserving_eucConfigEquiv 1).symm (eucConfigEquiv 1).toHomeomorph.toMeasurableEquiv
        |>.integrable_comp_emb (eucConfigEquiv 1).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr h1
    refine (h2.const_mul (c * ((2 * Real.pi) ^ 4 : ℂ))⁻¹).congr (ae_of_all _ fun v => ?_)
    dsimp only
    have hv := hg1_fourier ((eucConfigEquiv 1).symm v 0)
    have heq : (fun _ : Fin 1 => (eucConfigEquiv 1).symm v 0) = (eucConfigEquiv 1).symm v := by
      funext i; fin_cases i; rfl
    rw [heq, ContinuousLinearEquiv.apply_symm_apply] at hv
    rw [hv, inv_mul_cancel_left₀ hne]
  have hinv := hE_cont.fourierInv_fourier_eq hE_int hF_int
  have hhq : h q = 0 := by
    dsimp only [h]
    refine integral_eq_zero_of_ae (ae_of_all _ fun r => ?_)
    change ψ (e.symm (q, r)) * _ = 0; rw [hvan (e.symm (q, r)) (by simp [e]), zero_mul]
  let vq : EuclideanSpace ℝ (Fin (1 * 4)) := eucConfigEquiv 1 ((2 * Real.pi)⁻¹ • minkFlipConfigCLE 1 (fun _ => q))
  have hEvq : hE vq = 0 := by
    dsimp only [hE, vq]; rw [ContinuousLinearEquiv.symm_apply_apply]
    have hvec : (2 * Real.pi) • minkFlipConfigCLE 1 ((2 * Real.pi)⁻¹ • minkFlipConfigCLE 1 (fun _ => q)) =
        fun _ => q := by
      rw [(minkFlipConfigCLE 1).map_smul, smul_smul, mul_inv_cancel₀ two_pi_ne_zero, one_smul, minkFlipConfigCLE_invol]
    rw [show (2 * Real.pi) • (minkFlipConfigCLE 1 ((2 * Real.pi)⁻¹ • minkFlipConfigCLE 1 (fun _ => q)) 0) = q from
      congr_fun hvec 0]; exact hhq
  have hcalc : minkFourierPos g1 q = c * ((2 * Real.pi) ^ 4 : ℂ) * (𝓕⁻ (𝓕 hE)) vq := by
    rw [Real.fourierInv_eq]
    have hemb := (eucConfigEquiv 1).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← (measurePreserving_eucConfigEquiv 1).integral_comp hemb, ← integral_const_mul]
    unfold minkFourierPos
    rw [← (MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integral_comp'
      (g := fun u => g1 u * Complex.exp (I * (minkDot q u : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change g1 (u 0) * Complex.exp (I * (minkDot q (u 0) : ℂ)) =
      c * ((2 * Real.pi) ^ 4 : ℂ) * (Real.fourierChar (inner ℝ (eucConfigEquiv 1 u) vq) • (𝓕 hE) (eucConfigEquiv 1 u))
    have hu : (fun _ : Fin 1 => u 0) = u := by funext i; fin_cases i; rfl
    rw [hg1_fourier (u 0), hu, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hinner : inner ℝ (eucConfigEquiv 1 u) vq = (2 * Real.pi)⁻¹ * minkowskiBilin q (u 0) := by
      dsimp only [vq]; rw [map_smul, inner_smul_right, inner_eucConfigEquiv_minkFlip]
      simp [Finset.univ_unique, Fin.default_eq_zero]
    rw [hinner]
    have hreal : 2 * Real.pi * ((2 * Real.pi)⁻¹ * minkowskiBilin q (u 0)) = minkDot q (u 0) := by
      rw [← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero, one_mul]
    rw [hreal, mul_comm I]; ring
  rw [hcalc, hinv, hEvq, mul_zero]

end
end SymmetryPhysics.Spacetime.Wightman
