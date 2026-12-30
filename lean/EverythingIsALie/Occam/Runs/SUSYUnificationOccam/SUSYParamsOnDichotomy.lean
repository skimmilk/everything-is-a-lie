/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Parameters.ParameterBridge
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.MSSMBetaDerivation

/-!
# Output-Side `Parameters.paramsOn` Dichotomy for Fixed- vs. Free-`M_SUSY` SUSY `SU(5)` on `Obs 3`

Proves the exact output-side parameter and prediction counts (`EverythingIsALie.Parameters.paramsOn`,
`predictionsOn`, and Lebesgue measure `volume`) directly on the physical gauge observable space
`Obs 3 = (α_em⁻¹, sin²θ_W, α_s)`:

1. **Exact Gauge Observable Diffeomorphism (`gaugeObsOfInvAlpha`):**
   Maps `(α₁⁻¹, α₂⁻¹, α₃⁻¹)` to `(α_em⁻¹, sin²θ_W, α_s) = ((5/3)α₁⁻¹ + α₂⁻¹, α₂⁻¹/((5/3)α₁⁻¹ + α₂⁻¹), 1/α₃⁻¹)`
   with exact `C^∞` inverse on the positive orthant and Jacobian determinant
   `-(5/3) / (((5/3)α₁⁻¹ + α₂⁻¹) · (α₃⁻¹)²) ≠ 0`.
2. **Exact `Obs 3` Dichotomy (`susy_su5_obs3_paramsOn_dichotomy`):**
   Using the first-principles beta vectors `b^{MSSM} = (33/5, 1, -3)` (`MSSMBetaDerivation.lean`),
   `b^{SM} = (41/10, -19/6, -7)`, and `MS̄ → DR̄` conversion `C₂(G_i)/(12π)`:
   - **Fixed-`M_SUSY` minimal SUSY `SU(5)`** (parameters `(α_GUT⁻¹, τ_GUT)`):
     `paramsOn = 2`, `predictionsOn = 1`, `volume = 0` in `Obs 3`.
   - **Free-`M_SUSY` minimal SUSY `SU(5)`** (parameters `(α_GUT⁻¹, τ_GUT, τ_S)`):
     the `3 × 3` running matrix `(1, b^{MSSM}, b^{SM} - b^{MSSM})` has exact nonzero determinant
     `-38/5 ≠ 0`, yielding `paramsOn = 3`, `predictionsOn = 0`, and `volume ≠ 0` in `Obs 3` —
     proving that floating `M_SUSY` absorbs the third gauge coupling and eliminates the tested
     prediction on `Obs 3`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Data
open EverythingIsALie.Parameters
open EverythingIsALie.Translators

namespace EverythingIsALie.Occam.SUSYUnificationOccam

/-! ## 1. Smooth Gauge Observable Diffeomorphism `(α₁⁻¹, α₂⁻¹, α₃⁻¹) ↔ (α_em⁻¹, sin²θ_W, α_s)` -/

/-- Positive inverse-coupling orthant `{a : Obs 3 | 0 < a 0 ∧ 0 < a 1 ∧ 0 < a 2}`. -/
def PosInvAlpha : Set (Obs 3) := {a | 0 < a 0 ∧ 0 < a 1 ∧ 0 < a 2}

/-- Observable conversion `(α₁⁻¹, α₂⁻¹, α₃⁻¹) ↦ (α_em⁻¹, sin²θ_W, α_s)`. -/
noncomputable def gaugeObsOfInvAlpha (a : Obs 3) : Obs 3 :=
  ![(5 / 3 : ℝ) * a 0 + a 1, a 1 / ((5 / 3 : ℝ) * a 0 + a 1), 1 / a 2]

/-- Inverse observable conversion `(α_em⁻¹, sin²θ_W, α_s) ↦ (α₁⁻¹, α₂⁻¹, α₃⁻¹)`. -/
noncomputable def invAlphaOfGaugeObs (y : Obs 3) : Obs 3 :=
  ![(3 / 5 : ℝ) * (1 - y 1) * y 0, y 1 * y 0, 1 / y 2]

/-- Exact `3 × 3` Jacobian matrix of `gaugeObsOfInvAlpha` at `a`. -/
noncomputable def gaugeObsJacobian (a : Obs 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let e : ℝ := (5 / 3 : ℝ) * a 0 + a 1
  !![(5 / 3 : ℝ),                 1,                    0;
     -(5 / 3 : ℝ) * a 1 / e ^ 2, (5 / 3 : ℝ) * a 0 / e ^ 2, 0;
     0,                           0,                    -(1 / a 2 ^ 2)]

lemma posInvAlpha_isOpen : IsOpen PosInvAlpha :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2)))

lemma gaugeObsOfInvAlpha_leftInv {a : Obs 3} (ha : a ∈ PosInvAlpha) :
    invAlphaOfGaugeObs (gaugeObsOfInvAlpha a) = a := by
  have he : (5 / 3 : ℝ) * a 0 + a 1 ≠ 0 := by linarith [ha.1, ha.2.1]
  have he' : 5 * a 0 + 3 * a 1 ≠ 0 := by linarith [ha.1, ha.2.1]
  have ha2 : a 2 ≠ 0 := ha.2.2.ne'
  funext i; fin_cases i
  · change (3 / 5 : ℝ) * (1 - a 1 / ((5 / 3 : ℝ) * a 0 + a 1)) * ((5 / 3 : ℝ) * a 0 + a 1) = a 0
    field_simp [he, he']; ring
  · change a 1 / ((5 / 3 : ℝ) * a 0 + a 1) * ((5 / 3 : ℝ) * a 0 + a 1) = a 1
    exact div_mul_cancel₀ _ he
  · change 1 / (1 / a 2) = a 2
    exact one_div_one_div _

lemma gaugeObsOfInvAlpha_hasStrictFDerivAt {a : Obs 3} (ha : a ∈ PosInvAlpha) :
    HasStrictFDerivAt gaugeObsOfInvAlpha
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian a))) a := by
  have he : (5 / 3 : ℝ) * a 0 + a 1 ≠ 0 := by linarith [ha.1, ha.2.1]
  have he' : 5 * a 0 + 3 * a 1 ≠ 0 := by linarith [ha.1, ha.2.1]
  have ha2 : a 2 ≠ 0 := ha.2.2.ne'
  let p0 : Obs 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  let p1 : Obs 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let p2 : Obs 3 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have h0 : HasStrictFDerivAt (fun x : Obs 3 => (5 / 3 : ℝ) * x 0 + x 1)
      ((5 / 3 : ℝ) • p0 + p1) a :=
    (p0.hasStrictFDerivAt.const_mul (5 / 3 : ℝ)).add p1.hasStrictFDerivAt
  have h0inv := (hasStrictDerivAt_inv he).comp_hasStrictFDerivAt a h0
  have h1 := p1.hasStrictFDerivAt.mul h0inv
  have h2 := (hasStrictDerivAt_inv ha2).comp_hasStrictFDerivAt a p2.hasStrictFDerivAt
  have hpi : HasStrictFDerivAt gaugeObsOfInvAlpha
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian a)))) a := by
    refine hasStrictFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · have hL : ((5 / 3 : ℝ) • p0 + p1) =
          p0.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian a))) := by
        ext v; simp [p0, p1, gaugeObsJacobian, dotProduct, Fin.sum_univ_three]
      rw [hL] at h0; exact h0
    · have hL : (p1 a • (-(((5 / 3 : ℝ) * a 0 + a 1) ^ 2)⁻¹ • ((5 / 3 : ℝ) • p0 + p1)) +
          (Inv.inv ∘ fun x : Obs 3 => (5 / 3 : ℝ) * x 0 + x 1) a • p1) =
          p1.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian a))) := by
        ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply, Function.comp_apply, p0, p1, gaugeObsJacobian,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
        field_simp [he, he']; ring
      have hf : (⇑p1 * Inv.inv ∘ fun x : Obs 3 => (5 / 3 : ℝ) * x 0 + x 1) =
          fun x : Obs 3 => gaugeObsOfInvAlpha x 1 := by
        funext x; simp [p1, gaugeObsOfInvAlpha, div_eq_mul_inv]
      rw [hL] at h1; exact hf ▸ h1
    · have hL : (-(a 2 ^ 2)⁻¹ • p2) =
          p2.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian a))) := by
        ext v; simp [p2, gaugeObsJacobian, dotProduct, Fin.sum_univ_three, one_div]
      have hf : (Inv.inv ∘ ⇑p2) = fun x : Obs 3 => gaugeObsOfInvAlpha x 2 := by
        funext x; simp [p2, gaugeObsOfInvAlpha, one_div]
      rw [hL] at h2; exact hf ▸ h2
  have hpiEq : (ContinuousLinearMap.pi fun i : Fin 3 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian a)))) =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian a)) := by
    ext v i; simp
  rwa [hpiEq] at hpi

lemma gaugeObsOfInvAlpha_differentiableOn :
    DifferentiableOn ℝ gaugeObsOfInvAlpha PosInvAlpha :=
  fun _ ha => (gaugeObsOfInvAlpha_hasStrictFDerivAt ha).differentiableAt.differentiableWithinAt

lemma gaugeObsJacobian_det_ne_zero {a : Obs 3} (ha : a ∈ PosInvAlpha) :
    (gaugeObsJacobian a).det ≠ 0 := by
  have he : 0 < (5 / 3 : ℝ) * a 0 + a 1 := by linarith [ha.1, ha.2.1]
  have he' : 5 * a 0 + 3 * a 1 ≠ 0 := by linarith [ha.1, ha.2.1]
  have ha2 : 0 < a 2 := ha.2.2
  have hdet : (gaugeObsJacobian a).det = -(5 / 3 : ℝ) / (((5 / 3 : ℝ) * a 0 + a 1) * a 2 ^ 2) := by
    simp only [gaugeObsJacobian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [he.ne', he', ha2.ne']; ring
  rw [hdet]
  exact div_ne_zero (by norm_num) (by positivity)

/-! ## 2. Fixed- vs. Free-`M_SUSY` Minimal SUSY `SU(5)` Maps on `Obs 3` -/

/-- Real-valued first-principles MSSM and SM 1-loop beta vectors and `MS̄ → DR̄` shift. -/
def bMSSMReal : Fin 3 → ℝ := fun i => (mssmB1Derived i : ℝ)
def bSMReal   : Fin 3 → ℝ := fun i => (smGaugeB1 i : ℝ)
noncomputable def deltaDRReal : Fin 3 → ℝ := fun i => (mssmC2G i : ℝ) / (12 * Real.pi)

/-- Inverse gauge couplings at `M_Z` (`MS̄`) as a function of `(α_GUT⁻¹, τ_GUT, τ_S)` where
`τ_GUT = ln(M_GUT / M_Z) / (2π)` and `τ_S = ln(M_SUSY / M_Z) / (2π)`. -/
noncomputable def susyFreeInvAlpha (x : Fin 3 → ℝ) : Obs 3 :=
  fun i => x 0 + bMSSMReal i * x 1 + (bSMReal i - bMSSMReal i) * x 2 + deltaDRReal i

/-- Inverse gauge couplings at `M_Z` (`MS̄`) with fixed `τ_S = ln(M_SUSY / M_Z) / (2π)`. -/
noncomputable def susyFixedInvAlpha (tauS : ℝ) (x : Fin 2 → ℝ) : Obs 3 :=
  susyFreeInvAlpha ![x 0, x 1, tauS]

/-- Fixed-`M_SUSY` minimal SUSY `SU(5)` forward map into `Obs 3 = (α_em⁻¹, sin²θ_W, α_s)`. -/
noncomputable def susyFixedMSusyObs3Map (tauS : ℝ) (x : Fin 2 → ℝ) : Obs 3 :=
  gaugeObsOfInvAlpha (susyFixedInvAlpha tauS x)

/-- Free-`M_SUSY` minimal SUSY `SU(5)` forward map into `Obs 3 = (α_em⁻¹, sin²θ_W, α_s)`. -/
noncomputable def susyFreeMSusyObs3Map (x : Fin 3 → ℝ) : Obs 3 :=
  gaugeObsOfInvAlpha (susyFreeInvAlpha x)

/-- Physical open domain for fixed-`M_SUSY` SUSY `SU(5)`: `τ_S < τ_GUT` and positive couplings. -/
def susyFixedDomain (tauS : ℝ) : Set (Fin 2 → ℝ) :=
  {x | tauS < x 1 ∧ susyFixedInvAlpha tauS x ∈ PosInvAlpha}

/-- Physical open domain for free-`M_SUSY` SUSY `SU(5)`: `0 < τ_S < τ_GUT` and positive couplings. -/
def susyFreeDomain : Set (Fin 3 → ℝ) :=
  {x | 0 < x 2 ∧ x 2 < x 1 ∧ susyFreeInvAlpha x ∈ PosInvAlpha}

/-- Exact `3 × 3` Jacobian of `susyFreeInvAlpha`: columns `(1, b^{MSSM}, b^{SM} - b^{MSSM})`. -/
def susyFreeLinMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match j.val with
    | 0 => 1
    | 1 => bMSSMReal i
    | _ => bSMReal i - bMSSMReal i

/-- Exact `3 × 2` Jacobian of `susyFixedInvAlpha tauS`: columns `(1, b^{MSSM})`. -/
def susyFixedLinMat : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match j.val with
    | 0 => 1
    | _ => bMSSMReal i

lemma susyFreeLinMat_det : susyFreeLinMat.det = -(38 / 5 : ℝ) := by
  have hbM : bMSSMReal 0 = 33 / 5 ∧ bMSSMReal 1 = 1 ∧ bMSSMReal 2 = -3 := by
    unfold bMSSMReal
    have h := mssm_gauge_betas_derived.1
    exact ⟨by rw [h 0]; norm_num, by rw [h 1]; norm_num, by rw [h 2]; simp⟩
  have hbS : bSMReal 0 = 41 / 10 ∧ bSMReal 1 = -(19 / 6) ∧ bSMReal 2 = -7 := by
    unfold bSMReal smGaugeB1; simp
  simp only [susyFreeLinMat, Matrix.det_fin_three, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, hbM.1, hbM.2.1, hbM.2.2, hbS.1, hbS.2.1, hbS.2.2]
  norm_num

lemma susyFreeInvAlpha_hasStrictFDerivAt (x : Fin 3 → ℝ) :
    HasStrictFDerivAt susyFreeInvAlpha
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat)) x := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hpi : HasStrictFDerivAt susyFreeInvAlpha
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat))) x := by
    refine hasStrictFDerivAt_pi.mpr fun i => ?_
    have h := ((p0.hasStrictFDerivAt.add
      (p1.hasStrictFDerivAt.const_mul (bMSSMReal i))).add
      (p2.hasStrictFDerivAt.const_mul (bSMReal i - bMSSMReal i))).add
      (hasStrictFDerivAt_const (deltaDRReal i) x)
    have hEq :
        (p0 + bMSSMReal i • p1 + (bSMReal i - bMSSMReal i) • p2 + (0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat)) := by
      ext v; simp [p0, p1, p2, susyFreeLinMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hEq] at h; exact h
  have hpiEq : (ContinuousLinearMap.pi fun i : Fin 3 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat))) =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat) := by
    ext v i; simp
  rwa [hpiEq] at hpi

lemma susyFixedInvAlpha_hasStrictFDerivAt (tauS : ℝ) (x : Fin 2 → ℝ) :
    HasStrictFDerivAt (susyFixedInvAlpha tauS)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFixedLinMat)) x := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have hpi : HasStrictFDerivAt (susyFixedInvAlpha tauS)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFixedLinMat))) x := by
    refine hasStrictFDerivAt_pi.mpr fun i => ?_
    have h := ((p0.hasStrictFDerivAt.add
      (p1.hasStrictFDerivAt.const_mul (bMSSMReal i))).add
      (hasStrictFDerivAt_const ((bSMReal i - bMSSMReal i) * tauS) x)).add
      (hasStrictFDerivAt_const (deltaDRReal i) x)
    have hEq :
        (p0 + bMSSMReal i • p1 + (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) + (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFixedLinMat)) := by
      ext v; simp [p0, p1, susyFixedLinMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hEq] at h; exact h
  have hpiEq : (ContinuousLinearMap.pi fun i : Fin 3 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFixedLinMat))) =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFixedLinMat) := by
    ext v i; simp
  rwa [hpiEq] at hpi

lemma susyFreeDomain_isOpen : IsOpen susyFreeDomain :=
  (isOpen_lt continuous_const (continuous_apply 2)).inter
    ((isOpen_lt (continuous_apply 2) (continuous_apply 1)).inter
      (posInvAlpha_isOpen.preimage
        (continuous_iff_continuousAt.mpr fun x =>
          (susyFreeInvAlpha_hasStrictFDerivAt x).continuousAt)))

lemma susyFixedDomain_isOpen (tauS : ℝ) : IsOpen (susyFixedDomain tauS) :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    (posInvAlpha_isOpen.preimage
      (continuous_iff_continuousAt.mpr fun x =>
        (susyFixedInvAlpha_hasStrictFDerivAt tauS x).continuousAt))

/-- Non-vacuous `M_SUSY ≈ 1 TeV` physical witness `x* = (α_GUT⁻¹ = 25, τ_GUT = 5, τ_S = 2/5)`. -/
noncomputable def susyWitness3 : Fin 3 → ℝ := ![25, 5, 2 / 5]
def susyWitness2 : Fin 2 → ℝ := ![25, 5]

lemma susyWitness_mem :
    susyWitness3 ∈ susyFreeDomain ∧ susyWitness2 ∈ susyFixedDomain (2 / 5) := by
  have hbM : bMSSMReal 0 = 33 / 5 ∧ bMSSMReal 1 = 1 ∧ bMSSMReal 2 = -3 := by
    unfold bMSSMReal
    have h := mssm_gauge_betas_derived.1
    exact ⟨by rw [h 0]; norm_num, by rw [h 1]; norm_num, by rw [h 2]; simp⟩
  have hbS : bSMReal 0 = 41 / 10 ∧ bSMReal 1 = -(19 / 6) ∧ bSMReal 2 = -7 := by
    unfold bSMReal smGaugeB1; simp
  have hDR : 0 ≤ deltaDRReal 0 ∧ 0 ≤ deltaDRReal 1 ∧ 0 ≤ deltaDRReal 2 := by
    have hc := (msbar_to_drbar_exact (fun _ => 0)).1
    unfold deltaDRReal
    rw [hc.1, hc.2.1, hc.2.2]; refine ⟨by norm_num, by positivity, by positivity⟩
  have hpos : susyFreeInvAlpha susyWitness3 ∈ PosInvAlpha := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [susyFreeInvAlpha, susyWitness3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hbM.1, hbM.2.1, hbM.2.2, hbS.1, hbS.2.1, hbS.2.2] <;>
      linarith [hDR.1, hDR.2.1, hDR.2.2]
  have hEq : susyFixedInvAlpha (2 / 5) susyWitness2 = susyFreeInvAlpha susyWitness3 := by
    unfold susyFixedInvAlpha; congr 1
  refine ⟨⟨by simp only [susyWitness3, Matrix.cons_val]; norm_num,
           by simp only [susyWitness3, Matrix.cons_val_one, Matrix.cons_val]; norm_num, hpos⟩,
    ⟨by simp only [susyWitness2, Matrix.cons_val_one]; norm_num, hEq ▸ hpos⟩⟩

/-- **Exact `Obs 3 = (α_em⁻¹, sin²θ_W, α_s)` `paramsOn` Dichotomy Theorem:**
1. **Fixed-`M_SUSY` minimal SUSY `SU(5)`** (at `τ_S = 2/5`, `M_SUSY ≈ 1.1 TeV`, parameters `(α_GUT⁻¹, τ_GUT)`):
   `paramsOn = 2`, `predictionsOn = 1`, and `volume = 0` in `Obs 3`.
2. **Free-`M_SUSY` minimal SUSY `SU(5)`** (parameters `(α_GUT⁻¹, τ_GUT, τ_S)`):
   `paramsOn = 3`, `predictionsOn = 0`, and `volume ≠ 0` in `Obs 3` — proving that promoting
   `M_SUSY` to a free parameter absorbs the third gauge coupling and eliminates the tested
   prediction on `Obs 3`. -/
theorem susy_su5_obs3_paramsOn_dichotomy :
    (paramsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) = 2 ∧
     predictionsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) = 1 ∧
     volume (susyFixedMSusyObs3Map (2 / 5) '' susyFixedDomain (2 / 5)) = 0) ∧
    (paramsOn susyFreeMSusyObs3Map susyFreeDomain = 3 ∧
     predictionsOn susyFreeMSusyObs3Map susyFreeDomain = 0 ∧
     volume (susyFreeMSusyObs3Map '' susyFreeDomain) ≠ 0) := by
  have hDiffFixed : DifferentiableOn ℝ (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) :=
    gaugeObsOfInvAlpha_differentiableOn.comp
      (fun x _ => (susyFixedInvAlpha_hasStrictFDerivAt (2 / 5) x).differentiableAt.differentiableWithinAt)
      (fun _ hx => hx.2)
  have hUp2 : paramsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) ≤ 2 :=
    paramsOn_le_of_factorOn (susyFixedMSusyObs3Map (2 / 5)) hDiffFixed id (mapsTo_id _)
  have haW2 : susyFixedInvAlpha (2 / 5) susyWitness2 ∈ PosInvAlpha := susyWitness_mem.2.2
  have hFDerivFixed : HasStrictFDerivAt (susyFixedMSusyObs3Map (2 / 5))
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (gaugeObsJacobian (susyFixedInvAlpha (2 / 5) susyWitness2) * susyFixedLinMat)))
      susyWitness2 := by
    have hcomp := (gaugeObsOfInvAlpha_hasStrictFDerivAt haW2).comp susyWitness2
      (susyFixedInvAlpha_hasStrictFDerivAt (2 / 5) susyWitness2)
    have hL : (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (gaugeObsJacobian (susyFixedInvAlpha (2 / 5) susyWitness2)))).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFixedLinMat)) =
        LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (gaugeObsJacobian (susyFixedInvAlpha (2 / 5) susyWitness2) * susyFixedLinMat)) := by
      ext v i; simp [Matrix.mulVec_mulVec]
    simpa [susyFixedMSusyObs3Map, Function.comp_def, hL] using hcomp
  have hLow2 : 2 ≤ paramsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) := by
    set a := susyFixedInvAlpha (2 / 5) susyWitness2
    set J2 := gaugeObsJacobian a * susyFixedLinMat
    have hrank := matrix_rank_le_paramsOn hFDerivFixed
      ((susyFixedDomain_isOpen (2 / 5)).mem_nhds susyWitness_mem.2)
    have hdet2 : (Matrix.of fun i j : Fin 2 => J2 i.castSucc j).det ≠ 0 := by
      have hbM : bMSSMReal 0 = 33 / 5 ∧ bMSSMReal 1 = 1 := by
        unfold bMSSMReal
        have h := mssm_gauge_betas_derived.1
        exact ⟨by rw [h 0]; norm_num, by rw [h 1]; norm_num⟩
      have he : 0 < (5 / 3 : ℝ) * a 0 + a 1 := by linarith [haW2.1, haW2.2.1]
      have he' : 5 * a 0 + 3 * a 1 ≠ 0 := by linarith [haW2.1, haW2.2.1]
      have hcalc : (Matrix.of fun i j : Fin 2 => J2 i.castSucc j).det =
          -(28 / 3 : ℝ) / ((5 / 3 : ℝ) * a 0 + a 1) := by
        simp only [J2, gaugeObsJacobian, susyFixedLinMat, Matrix.det_fin_two, Matrix.of_apply,
          Matrix.mul_apply, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.val_zero, Fin.val_one, hbM.1, hbM.2]
        field_simp [he.ne', he']; ring
      rw [hcalc]
      exact div_ne_zero (by norm_num) he.ne'
    have hinj : Function.Injective (Matrix.mulVecLin J2) := by
      intro u v huv
      set A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => J2 i.castSucc j
      have hAu : A2 *ᵥ u = A2 *ᵥ v := by
        funext i
        have := congrFun huv i.castSucc
        simpa [A2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      have hinv := congrArg (A2⁻¹ *ᵥ ·) hAu
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A2 (isUnit_iff_ne_zero.mpr hdet2)] using hinv
    have hr2 : Matrix.rank J2 = 2 := by
      rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj]
      simp
    omega
  have hP2 : paramsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) = 2 := le_antisymm hUp2 hLow2
  have hPr2 : predictionsOn (susyFixedMSusyObs3Map (2 / 5)) (susyFixedDomain (2 / 5)) = 1 := by
    unfold predictionsOn; rw [hP2]
  have hVol0 : volume (susyFixedMSusyObs3Map (2 / 5) '' susyFixedDomain (2 / 5)) = 0 :=
    volume_image_eq_zero_of_predictionsOn_pos (by omega)
  have haW3 : susyFreeInvAlpha susyWitness3 ∈ PosInvAlpha := susyWitness_mem.1.2.2
  have hFDerivFree : HasStrictFDerivAt susyFreeMSusyObs3Map
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (gaugeObsJacobian (susyFreeInvAlpha susyWitness3) * susyFreeLinMat)))
      susyWitness3 := by
    have hcomp := (gaugeObsOfInvAlpha_hasStrictFDerivAt haW3).comp susyWitness3
      (susyFreeInvAlpha_hasStrictFDerivAt susyWitness3)
    have hL : (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (gaugeObsJacobian (susyFreeInvAlpha susyWitness3)))).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat)) =
        LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (gaugeObsJacobian (susyFreeInvAlpha susyWitness3) * susyFreeLinMat)) := by
      ext v i; simp [Matrix.mulVec_mulVec]
    simpa [susyFreeMSusyObs3Map, Function.comp_def, hL] using hcomp
  set J3 := gaugeObsJacobian (susyFreeInvAlpha susyWitness3) * susyFreeLinMat
  have hdet3 : J3.det ≠ 0 := by
    rw [Matrix.det_mul, susyFreeLinMat_det]
    exact mul_ne_zero (gaugeObsJacobian_det_ne_zero haW3) (by norm_num)
  have hsurj3 : LinearMap.range ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin J3) :
      (Fin 3 → ℝ) →L[ℝ] Obs 3) : (Fin 3 → ℝ) →ₗ[ℝ] Obs 3) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    refine ⟨J3⁻¹ *ᵥ w, ?_⟩
    show J3 *ᵥ (J3⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J3 (isUnit_iff_ne_zero.mpr hdet3), Matrix.one_mulVec]
  have hnhds3 : susyFreeMSusyObs3Map '' susyFreeDomain ∈ 𝓝 (susyFreeMSusyObs3Map susyWitness3) := by
    have hmap := hFDerivFree.map_nhds_eq_of_surj hsurj3
    exact hmap ▸ image_mem_map (susyFreeDomain_isOpen.mem_nhds susyWitness_mem.1)
  have hVolPos3 : volume (susyFreeMSusyObs3Map '' susyFreeDomain) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds (μ := volume) hnhds3).ne'
  have hP3 : paramsOn susyFreeMSusyObs3Map susyFreeDomain = 3 := paramDim_eq_of_mem_nhds hnhds3
  have hPr3 : predictionsOn susyFreeMSusyObs3Map susyFreeDomain = 0 := by
    unfold predictionsOn; rw [hP3]
  exact ⟨⟨hP2, hPr2, hVol0⟩, ⟨hP3, hPr3, hVolPos3⟩⟩

end EverythingIsALie.Occam.SUSYUnificationOccam
