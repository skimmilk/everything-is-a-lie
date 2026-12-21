/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import EverythingIsALie.Gauge.Solitons.WeylDiracWeitzenbock4D

/-!
# 4D BPST Instanton 't Hooft Chiral Zero Modes, Exact `L²` Norm, and Self-Dual Vanishing

First-principles analytic formalization of the 't Hooft / Atiyah–Singer chiral zero-mode
dichotomy in the background of the 4D Euclidean `SU(2)` BPST instanton and anti-instanton:
1. 4D `L²` integration-by-parts vanishing theorem (`ker(D_A†) = {0}` for self-dual connections,
   `ker(D_A) = {0}` for anti-self-dual connections) via Fubini and improper FTC.
2. Exact closed-form 't Hooft zero mode `ψ₀(x) = (r²(x) + ρ²)^{-3/2} ε` solving
   `D_{A_BPST} ψ₀ = 0` and `D_{Ā_BPST}† ψ₀ = 0` everywhere on `ℝ⁴` via `HasFDerivAt`.
3. Exact 4D Lebesgue `L²` norm `∫_{ℝ⁴} ‖ψ₀(x)‖² dx = π² / ρ²` via Schwinger parametrization
   and Tonelli's theorem, plus uniqueness up to scale on the radial singlet sector.
4. Non-vacuity check `DecayingC2Spinor` for `thooftZeroMode ρ` and full chirality-flip dichotomy.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BPSTZeroMode4D

open scoped BigOperators Matrix ENNReal
open MeasureTheory Filter Topology Real Set
open EverythingIsALie.Gauge.BPSTInstanton4D EverythingIsALie.Gauge.WeylDirac4D

/-! ## Section 1: 4D `L²` Integration-by-Parts Vanishing Theorem -/

/-- 1D improper FTC and 4D Fubini divergence vanishing on `ℝ` and `Fin 4 → ℝ`. -/
lemma integral_deriv_eq_zero_of_tendsto {h : ℝ → ℝ} (hdiff : ∀ t : ℝ, DifferentiableAt ℝ h t)
    (hint : Integrable (deriv h)) (htop : Tendsto h atTop (nhds 0)) (hbot : Tendsto h atBot (nhds 0)) :
    ∫ t : ℝ, deriv h t = 0 := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), deriv h t = 0 - h 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => (hdiff t).hasDerivAt) hint.integrableOn htop
  have h2 : ∫ t in Set.Iic (0 : ℝ), deriv h t = h 0 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => (hdiff t).hasDerivAt) hint.integrableOn hbot
  have hsplit : ∫ t : ℝ, deriv h t = (∫ t in Set.Iic (0 : ℝ), deriv h t) + (∫ t in Set.Ioi (0 : ℝ), deriv h t) :=
    (integral_add_compl measurableSet_Iic hint).symm.trans (by rw [Set.compl_Iic])
  rw [hsplit, h1, h2]; ring

theorem integral_partialDeriv_eq_zero {g : (Fin 4 → ℝ) → ℝ} (μ : Fin 4)
    (hdiff : ∀ x : Fin 4 → ℝ, DifferentiableAt ℝ (fun t : ℝ => g (Function.update x μ t)) (x μ))
    (hint : Integrable (partialDeriv μ g))
    (htop : ∀ x : Fin 4 → ℝ, Tendsto (fun t : ℝ => g (Function.update x μ t)) atTop (nhds 0))
    (hbot : ∀ x : Fin 4 → ℝ, Tendsto (fun t : ℝ => g (Function.update x μ t)) atBot (nhds 0)) :
    ∫ x : Fin 4 → ℝ, partialDeriv μ g x = 0 := by
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
  have hmp : MeasurePreserving e volume (volume.prod volume) := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
  have hint' : Integrable (fun p : ℝ × (Fin 3 → ℝ) => partialDeriv μ g (e.symm p)) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  rw [← hmp.symm.integral_comp' (g := partialDeriv μ g), integral_prod_symm _ hint']
  refine integral_eq_zero_of_ae ?_; filter_upwards [hint'.prod_left_ae] with y hy
  let x₀ : Fin 4 → ℝ := e.symm (0, y)
  have hupd (t : ℝ) : e.symm (t, y) = Function.update x₀ μ t := by
    ext ν; simp only [x₀, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    by_cases hν : ν = μ
    · subst hν; simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hν; simp [Fin.insertNth_apply_succAbove]
  have hderiv_eq (t : ℝ) : partialDeriv μ g (e.symm (t, y)) = deriv (fun s : ℝ => g (Function.update x₀ μ s)) t := by
    rw [hupd t]; unfold partialDeriv
    rw [show (fun s => g (Function.update (Function.update x₀ μ t) μ s)) =
      fun s => g (Function.update x₀ μ s) by funext s; rw [Function.update_idem], Function.update_self]
  simp_rw [hderiv_eq] at hy ⊢
  refine integral_deriv_eq_zero_of_tendsto (fun t => ?_) hy (htop x₀) (hbot x₀)
  simpa [show (fun s => g (Function.update (Function.update x₀ μ t) μ s)) =
    fun s => g (Function.update x₀ μ s) by funext s; rw [Function.update_idem]] using hdiff (Function.update x₀ μ t)

/-- Regularity, decay, and integrability conditions for 4D `L²` integration-by-parts. -/
structure DecayingC2Spinor (A : GaugeField4D) (ψ : (Fin 4 → ℝ) → Spinor2x2) : Prop where
  c2 : ∀ x, SpinorC2At ψ x
  cont_covDeriv : ∀ μ, Continuous (covDeriv A μ ψ)
  int_div : ∀ μ, Integrable (partialDeriv μ (fun y => (spinorInner (ψ y) (covDeriv A μ ψ y)).re))
  tendsto_flux_top : ∀ x μ, Tendsto (fun t : ℝ => (spinorInner (ψ (Function.update x μ t)) (covDeriv A μ ψ (Function.update x μ t))).re) atTop (nhds 0)
  tendsto_flux_bot : ∀ x μ, Tendsto (fun t : ℝ => (spinorInner (ψ (Function.update x μ t)) (covDeriv A μ ψ (Function.update x μ t))).re) atBot (nhds 0)
  tendsto_norm_top : ∀ x, Tendsto (fun t : ℝ => spinorNormSq (ψ (Function.update x 0 t))) atTop (nhds 0)

/-- **4D `L²` Integration-by-Parts Vanishing Theorem:** Any decaying `C²` spinor solving `∑_μ D_μ² ψ = 0` vanishes identically. -/
theorem covLaplacian_eq_zero_imp_eq_zero {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2}
    (hA : ∀ x a ν, HasCoordDerivAt (A a ν) x) (hψ : DecayingC2Spinor A ψ) (hlap : ∀ x, covLaplacian A ψ x = 0) : ∀ x, ψ x = 0 := by
  have hdiv_pt (x : Fin 4 → ℝ) : ∑ μ : Fin 4, spinorNormSq (covDeriv A μ ψ x) =
      ∑ μ : Fin 4, partialDeriv μ (fun y => (spinorInner (ψ y) (covDeriv A μ ψ y)).re) x := by
    have hμ (μ : Fin 4) : partialDeriv μ (fun y => (spinorInner (ψ y) (covDeriv A μ ψ y)).re) x =
        spinorNormSq (covDeriv A μ ψ x) + (spinorInner (ψ x) (covDeriv A μ (covDeriv A μ ψ) x)).re := by
      rw [partialDeriv_spinorInner_re A (hψ.c2 x).diff1 (covDeriv_coordDiffAt (hA x) (hψ.c2 x) μ) μ, spinorInner_self_re]
    simp_rw [hμ, Finset.sum_add_distrib]
    have hlap0 : ∑ μ : Fin 4, (spinorInner (ψ x) (covDeriv A μ (covDeriv A μ ψ) x)).re = 0 := by
      rw [← Complex.re_sum, ← spinorInner_sum_right, show ∑ μ, covDeriv A μ (covDeriv A μ ψ) x = covLaplacian A ψ x from rfl, hlap x]; simp [spinorInner]
    linarith
  have hint_norm : Integrable (fun x : Fin 4 → ℝ => ∑ μ : Fin 4, spinorNormSq (covDeriv A μ ψ x)) := by
    rw [show (fun x => ∑ μ, spinorNormSq (covDeriv A μ ψ x)) = fun x => ∑ μ, partialDeriv μ (fun y => (spinorInner (ψ y) (covDeriv A μ ψ y)).re) x from funext hdiv_pt]
    exact integrable_finsetSum Finset.univ fun μ _ => hψ.int_div μ
  have hint_zero : ∫ x : Fin 4 → ℝ, ∑ μ : Fin 4, spinorNormSq (covDeriv A μ ψ x) = 0 := by
    simp_rw [hdiv_pt]; rw [integral_finsetSum Finset.univ fun μ _ => hψ.int_div μ]
    refine Finset.sum_eq_zero fun μ _ => integral_partialDeriv_eq_zero μ (fun x => ?_) (hψ.int_div μ) (fun x => hψ.tendsto_flux_top x μ) (fun x => hψ.tendsto_flux_bot x μ)
    rw [show (fun t => (spinorInner (ψ (Function.update x μ t)) (covDeriv A μ ψ (Function.update x μ t))).re) =
      fun t => ∑ α : Fin 2, ∑ i : Fin 2, (star (ψ (Function.update x μ t) α i) * covDeriv A μ ψ (Function.update x μ t) α i).re by funext t; simp [spinorInner]]
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun i _ =>
      (hasDerivAt_star_mul_re ((hψ.c2 x).diff1 μ α i).hasDerivAt ((covDeriv_coordDiffAt (hA x) (hψ.c2 x) μ) μ α i).hasDerivAt).differentiableAt
  have hcont : Continuous (fun x : Fin 4 → ℝ => ∑ μ : Fin 4, spinorNormSq (covDeriv A μ ψ x)) :=
    continuous_finsetSum Finset.univ fun μ _ => continuous_finsetSum Finset.univ fun α _ => continuous_finsetSum Finset.univ fun i _ =>
      Complex.continuous_normSq.comp ((continuous_apply i).comp ((continuous_apply α).comp (hψ.cont_covDeriv μ)))
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun μ _ => spinorNormSq_nonneg _) hint_norm).mp hint_zero
  have hD0 (x : Fin 4 → ℝ) (μ : Fin 4) : covDeriv A μ ψ x = 0 :=
    (spinorNormSq_eq_zero_iff _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ => spinorNormSq_nonneg (covDeriv A ν ψ x)).mp
      (congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hae0) x) μ (Finset.mem_univ μ))
  intro x
  have hderiv0 (t : ℝ) : deriv (fun s : ℝ => spinorNormSq (ψ (Function.update x 0 s))) t = 0 := by
    let xt := Function.update x 0 t; have hpt := partialDeriv_spinorInner_re A (hψ.c2 xt).diff1 (hψ.c2 xt).diff1 0
    rw [show (fun y => (spinorInner (ψ y) (ψ y)).re) = fun y => spinorNormSq (ψ y) from funext fun y => spinorInner_self_re (ψ y), hD0 xt 0] at hpt
    simpa [partialDeriv, show (fun s => spinorNormSq (ψ (Function.update xt 0 s))) = fun s => spinorNormSq (ψ (Function.update x 0 s)) by funext s; simp [xt, Function.update_idem], xt, spinorInner] using hpt
  have hdiff_norm : Differentiable ℝ (fun s : ℝ => spinorNormSq (ψ (Function.update x 0 s))) := fun t => by
    rw [show (fun s => spinorNormSq (ψ (Function.update x 0 s))) = fun s => ∑ α : Fin 2, ∑ i : Fin 2, (star (ψ (Function.update x 0 s) α i) * ψ (Function.update x 0 s) α i).re by funext s; simp [spinorNormSq, Complex.normSq_apply, Complex.mul_re]]
    have hdt (α i : Fin 2) : DifferentiableAt ℝ (fun s : ℝ => ψ (Function.update x 0 s) α i) t := by
      simpa [show (fun s => ψ (Function.update (Function.update x 0 t) 0 s) α i) = fun s => ψ (Function.update x 0 s) α i by funext s; rw [Function.update_idem]] using (hψ.c2 (Function.update x 0 t)).diff1 0 α i
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun i _ => (hasDerivAt_star_mul_re (hdt α i).hasDerivAt (hdt α i).hasDerivAt).differentiableAt
  have hconst (t : ℝ) : spinorNormSq (ψ (Function.update x 0 t)) = spinorNormSq (ψ x) := by
    simpa [Function.update_eq_self] using is_const_of_deriv_eq_zero hdiff_norm hderiv0 t (x 0)
  exact (spinorNormSq_eq_zero_iff _).mp (tendsto_nhds_unique tendsto_const_nhds (by simpa only [hconst] using hψ.tendsto_norm_top x))

/-- **Self-Dual / Anti-Self-Dual Zero-Mode Vanishing:** `ker(D_A†) = {0}` for any self-dual
connection (`F = ⋆F`) and `ker(D_A) = {0}` for any anti-self-dual connection (`F = -⋆F`). -/
theorem selfDual_weylDiracAdj_ker_eq_zero {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2}
    (hA : ∀ x a ν, HasCoordDerivAt (A a ν) x)
    (hsd : ∀ x b, hodgeStar2 (fun μ ν => ymCurvature A b μ ν x) = fun μ ν => ymCurvature A b μ ν x)
    (hψ : DecayingC2Spinor A ψ) (hker : ∀ x, weylDiracAdjOp A ψ x = 0) : ∀ x, ψ x = 0 := by
  refine covLaplacian_eq_zero_imp_eq_zero hA hψ fun x => ?_
  have h0 : weylDiracOp A (weylDiracAdjOp A ψ) x = 0 := by
    rw [show weylDiracAdjOp A ψ = fun _ => 0 from funext hker]
    simp [weylDiracOp, covDeriv, partialDerivSpinor_zero, colorMul, spinMul]
  have hw := weitzenbock_dirac_comp_adj_selfDual (hA x) (hψ.c2 x) (hsd x); rw [h0] at hw; exact neg_eq_zero.mp hw.symm

theorem antiSelfDual_weylDirac_ker_eq_zero {A : GaugeField4D} {ψ : (Fin 4 → ℝ) → Spinor2x2}
    (hA : ∀ x a ν, HasCoordDerivAt (A a ν) x)
    (hasd : ∀ x b, hodgeStar2 (fun μ ν => ymCurvature A b μ ν x) = -(fun μ ν => ymCurvature A b μ ν x))
    (hψ : DecayingC2Spinor A ψ) (hker : ∀ x, weylDiracOp A ψ x = 0) : ∀ x, ψ x = 0 := by
  refine covLaplacian_eq_zero_imp_eq_zero hA hψ fun x => ?_
  have h0 : weylDiracAdjOp A (weylDiracOp A ψ) x = 0 := by
    rw [show weylDiracOp A ψ = fun _ => 0 from funext hker]
    simp [weylDiracAdjOp, covDeriv, partialDerivSpinor_zero, colorMul, spinMul]
  have hw := weitzenbock_adj_comp_dirac_antiSelfDual (hA x) (hψ.c2 x) (hasd x); rw [h0] at hw; exact neg_eq_zero.mp hw.symm

/-! ## Section 2: Exact Closed-Form 't Hooft BPST Instanton & Anti-Instanton Zero Modes -/

/-- Spinor-color singlet `ε = [[0, 1], [-1, 0]]`, radial profile `f_ρ(x) = (r²(x) + ρ²)^{-3/2}`,
and closed-form 't Hooft chiral zero mode `ψ₀(x) = f_ρ(x) • ε`. -/
def epsSinglet : Spinor2x2 := !![0, 1; -1, 0]
def thooftProfile (ρ : ℝ) (x : Fin 4 → ℝ) : ℝ := (r2 x + ρ ^ 2) ^ (-(3 / 2 : ℝ))
def thooftZeroMode (ρ : ℝ) (x : Fin 4 → ℝ) : Spinor2x2 := (thooftProfile ρ x : ℂ) • epsSinglet

private def thooftVal (sd : Bool) (a : Fin 3) (μ ν : Fin 4) : ℤ :=
  let s : ℤ := if sd then 1 else -1
  let e3 (x y z : Fin 3) : ℤ :=
    if (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1) then 1
    else if (x = 0 ∧ y = 2 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 2) then -1 else 0
  if hμ : μ.val < 3 then
    if hν : ν.val < 3 then e3 a ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩ else if a.val = μ.val then s else 0
  else if ν.val < 3 then (if a.val = ν.val then -s else 0) else 0
private lemma thooftInt_eq_val (sd : Bool) (a : Fin 3) (μ ν : Fin 4) : thooftInt sd a μ ν = thooftVal sd a μ ν := by
  decide +revert

private lemma epsSinglet_colorMul_su2Gen (a : Fin 3) :
    colorMul (su2Gen a) epsSinglet = (Complex.I / 2) • spinMul (pauliMat a) epsSinglet := by
  fin_cases a <;> ext α i <;> fin_cases α <;> fin_cases i <;>
    simp [colorMul, spinMul, su2Gen, pauliMat, epsSinglet, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
private lemma sum_thooftEta_weylE_pauli (ν : Fin 4) :
    ∑ μ : Fin 4, ∑ a : Fin 3, (thooftEta a μ ν : ℂ) • (weylE μ * pauliMat a) = (-3 * Complex.I) • weylE ν := by
  fin_cases ν <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [weylE, pauliMat, thooftEta, thooftTensor, thooftInt_eq_val, thooftVal,
      Fin.sum_univ_four, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num
private lemma sum_thooftEtaBar_weylEBar_pauli (ν : Fin 4) :
    ∑ μ : Fin 4, ∑ a : Fin 3, (thooftEtaBar a μ ν : ℂ) • (weylEBar μ * pauliMat a) = (-3 * Complex.I) • weylEBar ν := by
  fin_cases ν <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    simp [weylEBar, pauliMat, thooftEtaBar, thooftTensor, thooftInt_eq_val, thooftVal,
      Fin.sum_univ_four, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num

private abbrev coordProj4 (l : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) l
private lemma hasFDerivAt_r2_4 (x : Fin 4 → ℝ) : HasFDerivAt r2 (∑ l : Fin 4, (2 * x l) • coordProj4 l) x :=
  HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => by
    simpa [pow_one, two_mul, add_smul] using (coordProj4 l).hasFDerivAt.pow 2
private lemma hasDerivAt_coord_update (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => Function.update x μ t ν) (if ν = μ then 1 else 0) (x μ) :=
  ((coordProj4 ν).hasFDerivAt.comp_hasDerivAt (x μ) (hasDerivAt_update x μ)).congr_deriv (by simp [coordProj4, Pi.single_apply])
private lemma hasDerivAt_r2_update (x : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => r2 (Function.update x μ t)) (2 * x μ) (x μ) :=
  ((show HasFDerivAt r2 (∑ l : Fin 4, (2 * x l) • coordProj4 l) (Function.update x μ (x μ)) by
    simpa [Function.update_eq_self] using hasFDerivAt_r2_4 x).comp_hasDerivAt (x μ) (hasDerivAt_update x μ)).congr_deriv
    (by simp [coordProj4, Pi.single_apply])
private lemma hasDerivAt_ofReal_mul {g : ℝ → ℝ} {g' t₀ : ℝ} (hg : HasDerivAt g g' t₀) (c : ℂ) :
    HasDerivAt (fun t : ℝ => (g t : ℂ) * c) ((g' : ℂ) * c) t₀ :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hg).mul_const c

/-- Exact Fréchet derivative and partial derivatives of `thooftProfile ρ` and `thooftZeroMode ρ`. -/
theorem hasFDerivAt_thooftProfile {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    HasFDerivAt (thooftProfile ρ)
      ((-(3 / 2 : ℝ) * (r2 x + ρ ^ 2) ^ (-(3 / 2 : ℝ) - 1)) • (∑ l : Fin 4, (2 * x l) • coordProj4 l)) x := by
  have hpow : HasDerivAt (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (-(3 / 2 : ℝ) * (r2 x + ρ ^ 2) ^ (-(3 / 2 : ℝ) - 1)) (r2 x + ρ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (r2_add_sq_pos hρ x).ne')
  exact hpow.comp_hasFDerivAt x ((hasFDerivAt_r2_4 x).add_const (ρ ^ 2))
theorem partialDeriv_thooftProfile {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (thooftProfile ρ) x = -(3 * x μ / (r2 x + ρ ^ 2)) * thooftProfile ρ x := by
  have hpos := r2_add_sq_pos hρ x; rw [partialDeriv_of_hasFDerivAt (hasFDerivAt_thooftProfile hρ x) μ]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, coordProj4,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, thooftProfile]
  rw [Real.rpow_sub hpos, Real.rpow_one]; field_simp [hpos.ne']
theorem partialDerivSpinor_thooftZeroMode {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDerivSpinor μ (thooftZeroMode ρ) x = ((-(3 * x μ / (r2 x + ρ ^ 2)) * thooftProfile ρ x : ℝ) : ℂ) • epsSinglet := by
  ext α i
  have hdiff : HasDerivAt (fun t : ℝ => thooftProfile ρ (Function.update x μ t)) (partialDeriv μ (thooftProfile ρ) x) (x μ) := by
    simpa [partialDeriv] using (hasCoordDerivAt_of_hasFDerivAt (hasFDerivAt_thooftProfile hρ x) μ).hasDerivAt
  change deriv (fun t : ℝ => (thooftProfile ρ (Function.update x μ t) : ℂ) * epsSinglet α i) (x μ) = _
  rw [(hasDerivAt_ofReal_mul hdiff (epsSinglet α i)).deriv, partialDeriv_thooftProfile hρ μ x]; simp

private lemma gauge_term_singlet (sd : Bool) {ρ : ℝ} (E : Fin 4 → Mat2C)
    (hE : ∀ ν : Fin 4, ∑ μ : Fin 4, ∑ a : Fin 3, (thooftTensor sd a μ ν : ℂ) • (E μ * pauliMat a) =
      (-3 * Complex.I) • E ν) (f : ℝ) (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, spinMul (E μ) (colorMul (gaugePotMat (bpstPotential sd ρ) μ x) ((f : ℂ) • epsSinglet)) =
      ∑ ν : Fin 4, (((3 * x ν / (r2 x + ρ ^ 2)) * f : ℝ) : ℂ) • spinMul (E ν) epsSinglet := by
  have hbpst : ∀ a μ, bpstPotential sd ρ a μ x = ∑ ν : Fin 4, 2 * thooftTensor sd a μ ν * x ν / (r2 x + ρ ^ 2) :=
    fun a μ => by simp only [bpstPotential, Finset.mul_sum, Finset.sum_div, mul_assoc]
  have hstep : ∀ μ : Fin 4,
      spinMul (E μ) (colorMul (gaugePotMat (bpstPotential sd ρ) μ x) ((f : ℂ) • epsSinglet)) =
        ∑ ν : Fin 4, ∑ a : Fin 3, (((x ν / (r2 x + ρ ^ 2) * f : ℝ) : ℂ) * Complex.I) •
          (((thooftTensor sd a μ ν : ℂ) • (E μ * pauliMat a)) * epsSinglet) := fun μ => by
    simp only [gaugePotMat, colorMul, spinMul, hbpst, Complex.ofReal_sum, Finset.sum_smul,
      Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun a _ => ?_
    rw [show epsSinglet * (su2Gen a)ᵀ = (Complex.I / 2) • (pauliMat a * epsSinglet) from epsSinglet_colorMul_su2Gen a,
      Matrix.mul_smul, smul_smul, smul_smul, Matrix.mul_assoc, smul_smul]; congr 1; push_cast; ring
  simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_
  have hpull : ∑ μ : Fin 4, ∑ a : Fin 3, (((x ν / (r2 x + ρ ^ 2) * f : ℝ) : ℂ) * Complex.I) •
        (((thooftTensor sd a μ ν : ℂ) • (E μ * pauliMat a)) * epsSinglet) =
      (((x ν / (r2 x + ρ ^ 2) * f : ℝ) : ℂ) * Complex.I) •
        ((∑ μ : Fin 4, ∑ a : Fin 3, (thooftTensor sd a μ ν : ℂ) • (E μ * pauliMat a)) * epsSinglet) := by
    simp only [Finset.sum_mul, Finset.smul_sum]
  rw [hpull, hE ν, Matrix.smul_mul, smul_smul, spinMul]; congr 1
  have hI : Complex.I * (-3 * Complex.I) = 3 := by linear_combination -3 * Complex.I_sq
  calc (((x ν / (r2 x + ρ ^ 2) * f : ℝ) : ℂ) * Complex.I) * (-3 * Complex.I)
      = ((x ν / (r2 x + ρ ^ 2) * f : ℝ) : ℂ) * (Complex.I * (-3 * Complex.I)) := by ring
    _ = (((3 * x ν / (r2 x + ρ ^ 2)) * f : ℝ) : ℂ) := by rw [hI]; push_cast; ring

private lemma thooft_dirac_sum_zero (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ) (E : Fin 4 → Mat2C)
    (hE : ∀ ν : Fin 4, ∑ μ : Fin 4, ∑ a : Fin 3, (thooftTensor sd a μ ν : ℂ) • (E μ * pauliMat a) =
      (-3 * Complex.I) • E ν) (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, spinMul (E μ) (covDeriv (bpstPotential sd ρ) μ (thooftZeroMode ρ) x) = 0 := by
  simp only [covDeriv, spinMul, Matrix.mul_add, Finset.sum_add_distrib]
  have h1 : ∑ μ : Fin 4, E μ * partialDerivSpinor μ (thooftZeroMode ρ) x =
      ∑ μ : Fin 4, ((-(3 * x μ / (r2 x + ρ ^ 2)) * thooftProfile ρ x : ℝ) : ℂ) • spinMul (E μ) epsSinglet :=
    Finset.sum_congr rfl fun μ _ => by rw [partialDerivSpinor_thooftZeroMode hρ μ x, Matrix.mul_smul, spinMul]
  have h2 := gauge_term_singlet sd (ρ := ρ) E hE (thooftProfile ρ x) x
  change (∑ μ, E μ * partialDerivSpinor μ (thooftZeroMode ρ) x) +
    (∑ μ, spinMul (E μ) (colorMul (gaugePotMat (bpstPotential sd ρ) μ x) ((thooftProfile ρ x : ℂ) • epsSinglet))) = 0
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun μ _ => by rw [← add_smul, ← Complex.ofReal_add]; simp

/-- **Exact 't Hooft BPST Instanton & Anti-Instanton Zero-Mode Equations:**
`D_{A_BPST} ψ₀ = 0` and `D_{Ā_BPST}† ψ₀ = 0` everywhere on `ℝ⁴` for every scale `ρ > 0`. -/
theorem weylDiracOp_bpstA_thooftZeroMode {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    weylDiracOp (bpstA ρ) (thooftZeroMode ρ) x = 0 := thooft_dirac_sum_zero true hρ weylE sum_thooftEta_weylE_pauli x
theorem weylDiracAdjOp_bpstAntiA_thooftZeroMode {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    weylDiracAdjOp (bpstAntiA ρ) (thooftZeroMode ρ) x = 0 := by
  unfold weylDiracAdjOp; rw [neg_eq_zero]; exact thooft_dirac_sum_zero false hρ weylEBar sum_thooftEtaBar_weylEBar_pauli x

theorem spinorNormSq_thooftZeroMode {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    spinorNormSq (thooftZeroMode ρ x) = 2 / (r2 x + ρ ^ 2) ^ 3 := by
  have hpos := r2_add_sq_pos hρ x
  have hsq : thooftProfile ρ x * thooftProfile ρ x = 1 / (r2 x + ρ ^ 2) ^ 3 := by
    unfold thooftProfile
    rw [← Real.rpow_add hpos, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast, one_div]
  simp only [spinorNormSq, thooftZeroMode, epsSinglet, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
    mul_neg, Complex.normSq_zero, Complex.normSq_neg, Complex.normSq_ofReal, zero_add, add_zero, hsq]; ring

theorem thooftZeroMode_ne_zero {ρ : ℝ} (hρ : 0 < ρ) : thooftZeroMode ρ 0 ≠ 0 := fun h => by
  have hnorm := spinorNormSq_thooftZeroMode hρ 0
  rw [h, (spinorNormSq_eq_zero_iff 0).mpr rfl] at hnorm
  linarith [div_pos two_pos (pow_pos (r2_add_sq_pos hρ 0) 3)]

/-! ## Section 3: Exact 4D Lebesgue `L²` Norm Integral and Singlet-Radial Uniqueness -/

private lemma lintegral_pow_exp_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s ^ n * Real.exp (-(r * s))) =
      ENNReal.ofReal ((n.factorial : ℝ) / r ^ (n + 1)) := by
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (((n + 1 : ℕ) : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity)
  have hcomp : IntegrableOn (fun s : ℝ => Real.exp (-(r * s)) * (r * s) ^ (((n + 1 : ℕ) : ℝ) - 1)) (Ioi 0) := by
    simpa [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => Real.exp (-t) * t ^ (((n + 1 : ℕ) : ℝ) - 1)) 0 hr).mpr (by simpa using hG)
  have hscaled : IntegrableOn (fun s : ℝ => (1 / r ^ n) * (Real.exp (-(r * s)) * (r * s) ^ (((n + 1 : ℕ) : ℝ) - 1))) (Ioi 0) :=
    hcomp.const_mul (1 / r ^ n)
  have hint : IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-(r * s))) (Ioi 0) :=
    hscaled.congr_fun (fun s _ => by
      dsimp only; rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow]
      field_simp [hr.ne']) measurableSet_Ioi
  have heval : ∫ s : ℝ in Ioi 0, s ^ n * Real.exp (-(r * s)) = (n.factorial : ℝ) / r ^ (n + 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n + 1 : ℕ) : ℝ)) (r := r) (by positivity) hr
    have hlhs : ∫ s : ℝ in Ioi 0, s ^ n * Real.exp (-(r * s)) =
        ∫ s : ℝ in Ioi 0, s ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(r * s)) := setIntegral_congr_fun measurableSet_Ioi
      fun s _ => by rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hlhs, h, Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, one_div_pow]; ring
  rw [← heval]; refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
  exact mul_nonneg (pow_nonneg hs.le n) (Real.exp_pos _).le

private lemma lintegral_two_div_r2_add_sq_pow_three {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (2 / (r2 x + ρ ^ 2) ^ 3) = ENNReal.ofReal (Real.pi ^ 2 / ρ ^ 2) := by
  let μs : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : (Fin 4 → ℝ) → ℝ → ℝ≥0∞ := fun x s => ENNReal.ofReal (s ^ 2 * Real.exp (-((r2 x + ρ ^ 2) * s)))
  have hr2_meas : Measurable r2 := by unfold r2; fun_prop
  have hg_meas : Measurable (Function.uncurry g) := by
    have : Measurable (fun p : (Fin 4 → ℝ) × ℝ => r2 p.1) := hr2_meas.comp measurable_fst; unfold g Function.uncurry; fun_prop
  have hLHS (x : Fin 4 → ℝ) : ∫⁻ s : ℝ, g x s ∂μs = ENNReal.ofReal (2 / (r2 x + ρ ^ 2) ^ 3) := by
    simpa [g, μs, Nat.factorial] using lintegral_pow_exp_Ioi 2 (r2_add_sq_pos hρ x)
  have hRHS_inner (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      ∫⁻ x : Fin 4 → ℝ, g x s = ENNReal.ofReal (Real.pi ^ 2 * (s ^ 0 * Real.exp (-(ρ ^ 2 * s)))) := by
    have hs0 : 0 < s := hs
    have hfactor (x : Fin 4 → ℝ) : g x s = ENNReal.ofReal (s ^ 2 * Real.exp (-(ρ ^ 2 * s))) *
        ENNReal.ofReal (∏ μ : Fin 4, Real.exp (-s * (x μ) ^ 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_sum, mul_assoc, ← Real.exp_add]
      simp only [g]; congr 3; simp only [r2, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    have hlprod : ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (∏ μ : Fin 4, Real.exp (-s * (x μ) ^ 2)) =
        ENNReal.ofReal (∫ x : Fin 4 → ℝ, ∏ μ : Fin 4, Real.exp (-s * (x μ) ^ 2)) :=
      (ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun _ : Fin 4 => integrable_exp_neg_mul_sq hs0)
        (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).symm
    simp_rw [hfactor]; rw [lintegral_const_mul _ (by fun_prop), hlprod,
      integral_fintype_prod_volume_eq_pow (f := fun t : ℝ => Real.exp (-s * t ^ 2)),
      integral_gaussian, Fintype.card_fin, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (√(Real.pi / s)) ^ 4 = Real.pi ^ 2 / s ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_pos Real.pi_pos hs0).le, div_pow],
      pow_zero, one_mul]; field_simp [hs0.ne']
  calc ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (2 / (r2 x + ρ ^ 2) ^ 3)
      = ∫⁻ x : Fin 4 → ℝ, ∫⁻ s : ℝ, g x s ∂μs := by simp_rw [hLHS]
    _ = ∫⁻ s : ℝ, (∫⁻ x : Fin 4 → ℝ, g x s) ∂μs := lintegral_lintegral_swap hg_meas.aemeasurable
    _ = ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (Real.pi ^ 2 * (s ^ 0 * Real.exp (-(ρ ^ 2 * s)))) :=
          setLIntegral_congr_fun measurableSet_Ioi hRHS_inner
    _ = ENNReal.ofReal (Real.pi ^ 2) * ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s ^ 0 * Real.exp (-(ρ ^ 2 * s))) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact setLIntegral_congr_fun measurableSet_Ioi fun s _ => by rw [ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ENNReal.ofReal (Real.pi ^ 2 / ρ ^ 2) := by
          rw [lintegral_pow_exp_Ioi 0 (sq_pos_of_pos hρ), ← ENNReal.ofReal_mul (sq_nonneg _)]
          simp only [Nat.factorial, Nat.cast_one]; ring_nf

/-- Exact `L²` integrability and exact 4D Lebesgue `L²` norm `∫_{ℝ⁴} ‖ψ₀(x)‖² dx = π² / ρ²`. -/
theorem thooftZeroMode_l2_integrable {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun x : Fin 4 → ℝ => spinorNormSq (thooftZeroMode ρ x)) := by
  rw [show (fun x => spinorNormSq (thooftZeroMode ρ x)) = fun x => 2 / (r2 x + ρ ^ 2) ^ 3 from
    funext (spinorNormSq_thooftZeroMode hρ)]
  have hr2_cont : Continuous r2 := by unfold r2; fun_prop
  refine ⟨(continuous_const.div ((hr2_cont.add continuous_const).pow 3)
    fun x => pow_ne_zero 3 (r2_add_sq_pos hρ x).ne').aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ x : Fin 4 → ℝ, ‖2 / (r2 x + ρ ^ 2) ^ 3‖ₑ) =
    ∫⁻ x : Fin 4 → ℝ, ENNReal.ofReal (2 / (r2 x + ρ ^ 2) ^ 3) from by
      congr 1; funext x; exact Real.enorm_eq_ofReal (by have := r2_add_sq_pos hρ x; positivity),
    lintegral_two_div_r2_add_sq_pow_three hρ]
  exact ENNReal.ofReal_lt_top

theorem thooftZeroMode_l2_norm_sq {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : Fin 4 → ℝ, spinorNormSq (thooftZeroMode ρ x) = Real.pi ^ 2 / ρ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => spinorNormSq_nonneg _)
    (thooftZeroMode_l2_integrable hρ).aestronglyMeasurable]
  simp_rw [spinorNormSq_thooftZeroMode hρ]
  rw [lintegral_two_div_r2_add_sq_pow_three hρ, ENNReal.toReal_ofReal (by positivity)]

/-- **Singlet-Radial Uniqueness for the BPST Instanton:** Every differentiable radial singlet
`ψ(x) = f(r²(x)) ε` solving `D_{A_BPST} ψ = 0` is a constant scalar multiple of `thooftZeroMode ρ`. -/
theorem thooftZeroMode_unique_radial_singlet {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ → ℝ)
    (hf : ∀ u : ℝ, 0 ≤ u → DifferentiableAt ℝ f u)
    (hsol : ∀ x : Fin 4 → ℝ, weylDiracOp (bpstA ρ) (fun y => (f (r2 y) : ℂ) • epsSinglet) x = 0) :
    ∀ x : Fin 4 → ℝ, (f (r2 x) : ℂ) • epsSinglet = ((ρ ^ 3 * f 0 : ℝ) : ℂ) • thooftZeroMode ρ x := by
  have hode : ∀ u : ℝ, 0 < u → 2 * (u + ρ ^ 2) * deriv f u + 3 * f u = 0 := fun u hu => by
    let t : ℝ := √u; have ht : 0 < t := Real.sqrt_pos.mpr hu; have ht2 : t ^ 2 = u := Real.sq_sqrt hu.le
    let x : Fin 4 → ℝ := Pi.single 3 t; have hr2x : r2 x = u := by simp [r2, x, Fin.sum_univ_four, ht2]
    have hD := hsol x
    have hpd : ∀ μ : Fin 4, partialDerivSpinor μ (fun y => (f (r2 y) : ℂ) • epsSinglet) x =
        ((2 * x μ * deriv f u : ℝ) : ℂ) • epsSinglet := fun μ => by
      ext α i
      have hfu : HasDerivAt f (deriv f u) (r2 (Function.update x μ (x μ))) := by
        simpa [Function.update_eq_self, hr2x] using (hf u hu.le).hasDerivAt
      have hcomp : HasDerivAt (fun s : ℝ => f (r2 (Function.update x μ s))) (2 * x μ * deriv f u) (x μ) :=
        (hfu.comp (x μ) (hasDerivAt_r2_update x μ)).congr_deriv (by ring)
      change deriv (fun s : ℝ => (f (r2 (Function.update x μ s)) : ℂ) * epsSinglet α i) (x μ) = _
      rw [(hasDerivAt_ofReal_mul hcomp (epsSinglet α i)).deriv]; simp
    have hgauge := gauge_term_singlet true (ρ := ρ) weylE sum_thooftEta_weylE_pauli (f u) x
    unfold weylDiracOp covDeriv at hD; simp only [spinMul, Matrix.mul_add, Finset.sum_add_distrib] at hD
    have hD1 : ∑ μ : Fin 4, weylE μ * partialDerivSpinor μ (fun y => (f (r2 y) : ℂ) • epsSinglet) x =
        ((2 * t * deriv f u : ℝ) : ℂ) • epsSinglet := by
      simp_rw [hpd, Matrix.mul_smul]
      rw [Finset.sum_eq_single (3 : Fin 4) (fun μ _ hμ => by simp [x, Pi.single_eq_of_ne hμ])
        (fun h => (h (Finset.mem_univ _)).elim)]; simp [x, weylE]
    have hD2 : ∑ μ : Fin 4, spinMul (weylE μ) (colorMul (gaugePotMat (bpstPotential true ρ) μ x)
        ((f (r2 x) : ℂ) • epsSinglet)) = (((3 * t / (u + ρ ^ 2)) * f u : ℝ) : ℂ) • epsSinglet := by
      rw [hr2x, hgauge, Finset.sum_eq_single (3 : Fin 4) (fun μ _ hμ => by simp [x, Pi.single_eq_of_ne hμ])
        (fun h => (h (Finset.mem_univ _)).elim)]; simp [x, hr2x, spinMul, weylE]
    change (∑ μ, weylE μ * partialDerivSpinor μ (fun y => (f (r2 y) : ℂ) • epsSinglet) x) +
      (∑ μ, spinMul (weylE μ) (colorMul (gaugePotMat (bpstPotential true ρ) μ x) ((f (r2 x) : ℂ) • epsSinglet))) = 0 at hD
    rw [hD1, hD2] at hD
    have h01 := congrArg (fun M : Spinor2x2 => (M 0 1).re) hD
    simp only [Matrix.add_apply, Matrix.smul_apply, epsSinglet, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Complex.add_re, Complex.ofReal_re, Matrix.zero_apply,
      Complex.zero_re] at h01
    have hpos := add_pos hu (sq_pos_of_pos hρ)
    exact (mul_eq_zero.mp (by field_simp [hpos.ne'] at h01; linarith :
      t * (2 * (u + ρ ^ 2) * deriv f u + 3 * f u) = 0)).resolve_left ht.ne'
  let h : ℝ → ℝ := fun u => (u + ρ ^ 2) ^ (3 / 2 : ℝ) * f u
  have hderiv_pos : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h 0 u := fun u hu => by
    have hpos : 0 < u + ρ ^ 2 := add_pos hu (sq_pos_of_pos hρ)
    have h1 : HasDerivAt (fun t : ℝ => (t + ρ ^ 2) ^ (3 / 2 : ℝ))
        (1 * (3 / 2 : ℝ) * (u + ρ ^ 2) ^ ((3 / 2 : ℝ) - 1)) u :=
      ((hasDerivAt_id' u).add_const (ρ ^ 2)).rpow_const (Or.inl hpos.ne')
    refine (h1.fun_mul (hf u (le_of_lt hu)).hasDerivAt).congr_deriv ?_
    rw [show (u + ρ ^ 2) ^ (3 / 2 : ℝ) = (u + ρ ^ 2) ^ ((3 / 2 : ℝ) - 1) * (u + ρ ^ 2) by
      rw [Real.rpow_sub hpos, Real.rpow_one, div_mul_cancel₀ _ hpos.ne'], one_mul]
    calc (3 / 2 : ℝ) * (u + ρ ^ 2) ^ ((3 / 2 : ℝ) - 1) * f u + (u + ρ ^ 2) ^ ((3 / 2 : ℝ) - 1) * (u + ρ ^ 2) * deriv f u
        = ((u + ρ ^ 2) ^ ((3 / 2 : ℝ) - 1) / 2) * (2 * (u + ρ ^ 2) * deriv f u + 3 * f u) := by ring
      _ = 0 := by rw [hode u hu, mul_zero]
  have hconst : ∀ u : ℝ, 0 ≤ u → h u = h 0 := fun u hu => by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · rfl
    · have hcont : ContinuousOn h (Icc 0 u) := fun t ht =>
        (((continuousAt_id.add continuousAt_const).rpow_const
          (Or.inl (add_pos_of_nonneg_of_pos ht.1 (sq_pos_of_pos hρ)).ne')).mul (hf t ht.1).continuousAt).continuousWithinAt
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hpos hcont fun t ht => hderiv_pos t ht.1
      linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hpos.ne')]
  intro x; have hpos := r2_add_sq_pos hρ x; have heq := hconst (r2 x) (r2_nonneg x)
  have h0 : (0 + ρ ^ 2) ^ (3 / 2 : ℝ) = ρ ^ 3 := by rw [zero_add, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  simp only [h, h0] at heq
  have hfx : f (r2 x) = (ρ ^ 3 * f 0) * thooftProfile ρ x := by
    unfold thooftProfile
    rw [Real.rpow_neg hpos.le, eq_mul_inv_iff_mul_eq₀ (Real.rpow_pos_of_pos hpos _).ne', mul_comm]; exact heq
  rw [hfx, thooftZeroMode, Complex.ofReal_mul, smul_smul]

/-! ## Section 4: Non-Vacuity (`DecayingC2Spinor`) and BPST Chirality-Flip Index Theorem -/

private lemma hasCoordDerivAt_bpstPotential (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ) (x : Fin 4 → ℝ) (a : Fin 3) (ν : Fin 4) :
    HasCoordDerivAt (bpstPotential sd ρ a ν) x := hasCoordDerivAt_of_hasFDerivAt (hasFDerivAt_bpstPotential sd hρ a ν x)
private lemma spinorInner_re_colorMul_antiHerm (A : GaugeField4D) (μ : Fin 4) (x : Fin 4 → ℝ) (ψ : Spinor2x2) :
    (spinorInner ψ (colorMul (gaugePotMat A μ x) ψ)).re = 0 := by
  have h1 : (spinorInner ψ (colorMul (gaugePotMat A μ x) ψ)).re = -(spinorInner (colorMul (gaugePotMat A μ x) ψ) ψ).re := by
    rw [spinorInner_colorMul, gaugePotMat_antiHermitian,
      show colorMul (-gaugePotMat A μ x) ψ = -colorMul (gaugePotMat A μ x) ψ by simp [colorMul, Matrix.transpose_neg],
      spinorInner_neg_left, Complex.neg_re]
  have hsym : (spinorInner (colorMul (gaugePotMat A μ x) ψ) ψ).re = (spinorInner ψ (colorMul (gaugePotMat A μ x) ψ)).re := by
    simp [spinorInner, Complex.mul_re]; ring
  linarith
private lemma sq_le_r2_add_sq (ρ : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : (x μ) ^ 2 ≤ r2 x + ρ ^ 2 := by
  have hle : (x μ) ^ 2 ≤ r2 x := Finset.single_le_sum (f := fun ν => (x ν) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
  linarith [sq_nonneg ρ]
private lemma spinorInner_epsSinglet_real (c d : ℝ) : (spinorInner ((c : ℂ) • epsSinglet) ((d : ℂ) • epsSinglet)).re = 2 * c * d := by
  simp [spinorInner, epsSinglet, Fin.sum_univ_two, Complex.mul_re]; ring

/-- Non-vacuity sanity check: `thooftZeroMode ρ` satisfies all `DecayingC2Spinor` hypotheses. -/
theorem thooftZeroMode_decayingC2 (sd : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    DecayingC2Spinor (bpstPotential sd ρ) (thooftZeroMode ρ) := by
  have hr2_cont : Continuous r2 := by unfold r2; fun_prop
  have hprof_cont : Continuous (thooftProfile ρ) :=
    (hr2_cont.add continuous_const).rpow_const fun x => Or.inl (r2_add_sq_pos hρ x).ne'
  have hflux_eq : ∀ μ : Fin 4, ∀ y : Fin 4 → ℝ,
      (spinorInner (thooftZeroMode ρ y) (covDeriv (bpstPotential sd ρ) μ (thooftZeroMode ρ) y)).re =
        -(6 * y μ) / (r2 y + ρ ^ 2) ^ 4 := fun μ y => by
    rw [covDeriv, spinorInner_add_right, Complex.add_re, spinorInner_re_colorMul_antiHerm, add_zero,
      partialDerivSpinor_thooftZeroMode hρ μ y, thooftZeroMode, spinorInner_epsSinglet_real]
    have hpos := r2_add_sq_pos hρ y
    have hsq : thooftProfile ρ y * thooftProfile ρ y = 1 / (r2 y + ρ ^ 2) ^ 3 := by
      unfold thooftProfile
      rw [← Real.rpow_add hpos, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hpos.le, Real.rpow_natCast, one_div]
    calc 2 * thooftProfile ρ y * (-(3 * y μ / (r2 y + ρ ^ 2)) * thooftProfile ρ y)
        = -(6 * y μ / (r2 y + ρ ^ 2)) * (thooftProfile ρ y * thooftProfile ρ y) := by ring
      _ = -(6 * y μ) / (r2 y + ρ ^ 2) ^ 4 := by rw [hsq]; field_simp [hpos.ne']
  have hc2 (x : Fin 4 → ℝ) : SpinorC2At (thooftZeroMode ρ) x := by
    have hd1 : SpinorCoordDiffAt (thooftZeroMode ρ) x := fun μ α i =>
      (hasDerivAt_ofReal_mul (hasCoordDerivAt_of_hasFDerivAt (hasFDerivAt_thooftProfile hρ x) μ).hasDerivAt _).differentiableAt
    have h2deriv (ν μ : Fin 4) : HasDerivAt
        (fun t : ℝ => -(3 * Function.update x μ t ν / (r2 (Function.update x μ t) + ρ ^ 2)) * thooftProfile ρ (Function.update x μ t))
        ((-3 * (if ν = μ then (1 : ℝ) else 0) / (r2 x + ρ ^ 2) + 15 * x μ * x ν / (r2 x + ρ ^ 2) ^ 2) * thooftProfile ρ x) (x μ) := by
      have hpos := r2_add_sq_pos hρ x
      have hq : HasDerivAt (fun t : ℝ => (3 * Function.update x μ t ν) / (r2 (Function.update x μ t) + ρ ^ 2))
          ((3 * (if ν = μ then (1 : ℝ) else 0) * (r2 x + ρ ^ 2) - 3 * x ν * (2 * x μ)) / (r2 x + ρ ^ 2) ^ 2) (x μ) := by
        simpa [Function.update_eq_self] using ((hasDerivAt_coord_update x μ ν).const_mul 3).fun_div
          ((hasDerivAt_r2_update x μ).add_const (ρ ^ 2)) (by simpa [Function.update_eq_self] using hpos.ne')
      have hp : HasDerivAt (fun t : ℝ => thooftProfile ρ (Function.update x μ t)) (-(3 * x μ / (r2 x + ρ ^ 2)) * thooftProfile ρ x) (x μ) := by
        rw [← partialDeriv_thooftProfile hρ μ x]
        simpa [partialDeriv] using (hasCoordDerivAt_of_hasFDerivAt (hasFDerivAt_thooftProfile hρ x) μ).hasDerivAt
      refine (hq.fun_neg.fun_mul hp).congr_deriv ?_; simp only [Function.update_eq_self]; field_simp [hpos.ne']; ring
    have hfn (a b : Fin 4) (α i : Fin 2) : (fun t : ℝ => partialDerivSpinor b (thooftZeroMode ρ) (Function.update x a t) α i) =
        fun t : ℝ => ((-(3 * Function.update x a t b / (r2 (Function.update x a t) + ρ ^ 2)) * thooftProfile ρ (Function.update x a t) : ℝ) : ℂ) * epsSinglet α i := by
      funext t; rw [partialDerivSpinor_thooftZeroMode hρ b]; simp
    refine ⟨hd1, fun ν μ α i => by rw [hfn μ ν α i]; exact (hasDerivAt_ofReal_mul (h2deriv ν μ) _).differentiableAt, fun μ ν => ?_⟩
    ext α i
    have hcalc (a b : Fin 4) : partialDerivSpinor a (partialDerivSpinor b (thooftZeroMode ρ)) x α i =
        (((-3 * (if b = a then (1 : ℝ) else 0) / (r2 x + ρ ^ 2) + 15 * x a * x b / (r2 x + ρ ^ 2) ^ 2) * thooftProfile ρ x : ℝ) : ℂ) * epsSinglet α i := by
      change deriv (fun t : ℝ => partialDerivSpinor b (thooftZeroMode ρ) (Function.update x a t) α i) (x a) = _
      rw [hfn a b α i, (hasDerivAt_ofReal_mul (h2deriv b a) (epsSinglet α i)).deriv]
    have hsym : ((-3 * (if ν = μ then (1 : ℝ) else 0) / (r2 x + ρ ^ 2) + 15 * x μ * x ν / (r2 x + ρ ^ 2) ^ 2) * thooftProfile ρ x) =
        ((-3 * (if μ = ν then (1 : ℝ) else 0) / (r2 x + ρ ^ 2) + 15 * x ν * x μ / (r2 x + ρ ^ 2) ^ 2) * thooftProfile ρ x) := by
      by_cases h : μ = ν
      · subst h; rfl
      · simp only [if_neg h, if_neg (Ne.symm h)]; ring
    rw [hcalc μ ν, hcalc ν μ, hsym]
  have hflux_bd (x : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) (ht : 1 ≤ |t|) :
      ‖-(6 * Function.update x μ t μ) / (r2 (Function.update x μ t) + ρ ^ 2) ^ 4‖ ≤ 6 / |t| := by
    have hpos := r2_add_sq_pos hρ (Function.update x μ t)
    have ht2 : t ^ 2 ≤ r2 (Function.update x μ t) + ρ ^ 2 := by simpa [Function.update_self] using sq_le_r2_add_sq ρ (Function.update x μ t) μ
    have hden : t ^ 2 ≤ (r2 (Function.update x μ t) + ρ ^ 2) ^ 4 :=
      le_trans (le_self_pow₀ (by nlinarith [sq_abs t] : 1 ≤ t ^ 2) (by norm_num)) (pow_le_pow_left₀ (sq_nonneg t) ht2 4)
    rw [Function.update_self, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (pow_pos hpos 4)]
    calc 6 * |t| / (r2 (Function.update x μ t) + ρ ^ 2) ^ 4 ≤ 6 * |t| / t ^ 2 := div_le_div_of_nonneg_left (by positivity) (by nlinarith [sq_abs t]) hden
      _ = 6 / |t| := by rw [← sq_abs t]; field_simp [(by linarith : |t| ≠ 0)]
  refine ⟨hc2, fun μ => ?_, fun μ => ?_, fun x μ => ?_, fun x μ => ?_, fun x => ?_⟩
  · refine continuous_matrix fun α i => ?_
    rw [show (fun y : Fin 4 → ℝ => covDeriv (bpstPotential sd ρ) μ (thooftZeroMode ρ) y α i) =
      fun y => ((-(3 * y μ / (r2 y + ρ ^ 2)) * thooftProfile ρ y : ℝ) : ℂ) * epsSinglet α i +
        ∑ j : Fin 2, ∑ a : Fin 3, (((bpstPotential sd ρ a μ y : ℂ) * su2Gen a i j) * ((thooftProfile ρ y : ℂ) * epsSinglet α j)) by
      funext y; simp only [covDeriv, Matrix.add_apply, partialDerivSpinor_thooftZeroMode hρ μ y, colorMul, gaugePotMat,
        thooftZeroMode, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring]
    have hA_cont (a : Fin 3) : Continuous (bpstPotential sd ρ a μ) :=
      (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ => continuous_const.mul (continuous_apply l))).div
        (hr2_cont.add continuous_const) fun y => (r2_add_sq_pos hρ y).ne'
    exact ((Complex.continuous_ofReal.comp (((continuous_const.mul (continuous_apply μ)).div (hr2_cont.add continuous_const)
      (fun y => (r2_add_sq_pos hρ y).ne')).neg.mul hprof_cont)).mul continuous_const).add
      (continuous_finsetSum Finset.univ fun j _ => continuous_finsetSum Finset.univ fun a _ =>
        ((Complex.continuous_ofReal.comp (hA_cont a)).mul continuous_const).mul ((Complex.continuous_ofReal.comp hprof_cont).mul continuous_const))
  · have hdiv_eq : partialDeriv μ (fun y => (spinorInner (thooftZeroMode ρ y) (covDeriv (bpstPotential sd ρ) μ (thooftZeroMode ρ) y)).re) =
        fun x => (-6 * (r2 x + ρ ^ 2) + 48 * (x μ) ^ 2) / (r2 x + ρ ^ 2) ^ 5 := by
      funext x
      rw [show (fun y => (spinorInner (thooftZeroMode ρ y) (covDeriv (bpstPotential sd ρ) μ (thooftZeroMode ρ) y)).re) =
        fun y => -(6 * y μ) / (r2 y + ρ ^ 2) ^ 4 from funext (hflux_eq μ)]
      have hpos := r2_add_sq_pos hρ x
      have hx : HasDerivAt (fun t : ℝ => -(6 * Function.update x μ t μ)) (-6) (x μ) := by simpa using ((hasDerivAt_coord_update x μ μ).const_mul 6).fun_neg
      have hden : HasDerivAt (fun t : ℝ => (r2 (Function.update x μ t) + ρ ^ 2) ^ 4) (4 * (r2 x + ρ ^ 2) ^ 3 * (2 * x μ)) (x μ) := by
        simpa [Function.update_eq_self] using ((hasDerivAt_r2_update x μ).add_const (ρ ^ 2)).fun_pow 4
      unfold partialDeriv
      rw [(hx.fun_div hden (pow_ne_zero 4 (by simpa [Function.update_eq_self] using hpos.ne'))).deriv]
      simp only [Function.update_eq_self]; field_simp [hpos.ne']; ring
    rw [hdiv_eq]
    have hcont : Continuous (fun x : Fin 4 → ℝ => (-6 * (r2 x + ρ ^ 2) + 48 * (x μ) ^ 2) / (r2 x + ρ ^ 2) ^ 5) :=
      ((continuous_const.mul (hr2_cont.add continuous_const)).add (continuous_const.mul ((continuous_apply μ).pow 2))).div
        ((hr2_cont.add continuous_const).pow 5) fun x => pow_ne_zero 5 (r2_add_sq_pos hρ x).ne'
    refine ((integrable_inv_r2_add_sq_pow_four hρ).const_mul 54).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hpos := r2_add_sq_pos hρ x; have hxle := sq_le_r2_add_sq ρ x μ; rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hpos 5)]
    calc |-6 * (r2 x + ρ ^ 2) + 48 * (x μ) ^ 2| / (r2 x + ρ ^ 2) ^ 5
        ≤ (54 * (r2 x + ρ ^ 2)) / (r2 x + ρ ^ 2) ^ 5 :=
          div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith [sq_nonneg (x μ)], by nlinarith [sq_nonneg (x μ)]⟩) (pow_nonneg hpos.le 5)
      _ = 54 * (1 / (r2 x + ρ ^ 2) ^ 4) := by field_simp [hpos.ne']
  · simp_rw [hflux_eq μ]; refine squeeze_zero_norm' (a := fun t : ℝ => 6 / t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simpa [abs_of_pos (by linarith : 0 < t)] using hflux_bd x μ t (by rwa [abs_of_pos (by linarith)])
  · simp_rw [hflux_eq μ]; refine squeeze_zero_norm' (a := fun t : ℝ => 6 / (-t)) ?_ (tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop)
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
    simpa [abs_of_neg (by linarith : t < 0)] using hflux_bd x μ t (by rw [abs_of_neg (by linarith)]; linarith)
  · simp_rw [spinorNormSq_thooftZeroMode hρ]; refine squeeze_zero_norm' (a := fun t : ℝ => 2 / t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpos := r2_add_sq_pos hρ (Function.update x 0 t)
    have ht2 : t ^ 2 ≤ r2 (Function.update x 0 t) + ρ ^ 2 := by simpa [Function.update_self] using sq_le_r2_add_sq ρ (Function.update x 0 t) 0
    have hden : t ≤ (r2 (Function.update x 0 t) + ρ ^ 2) ^ 3 :=
      le_trans (le_trans (by nlinarith : t ≤ t ^ 2) (le_self_pow₀ (by nlinarith : 1 ≤ t ^ 2) (by norm_num))) (pow_le_pow_left₀ (sq_nonneg t) ht2 3)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos two_pos (pow_pos hpos 3))]; exact div_le_div_of_nonneg_left zero_le_two (by linarith) hden

/-- **BPST Instanton & Anti-Instanton Kernel Vanishing (`Q = ±1`):**
`ker(D_{A_BPST}†) = {0}` and `ker(D_{Ā_BPST}) = {0}` on decaying `C²` spinors. -/
theorem bpst_ker_adj_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {ψ : (Fin 4 → ℝ) → Spinor2x2}
    (hψ : DecayingC2Spinor (bpstA ρ) ψ) (hker : ∀ x, weylDiracAdjOp (bpstA ρ) ψ x = 0) : ∀ x, ψ x = 0 :=
  selfDual_weylDiracAdj_ker_eq_zero (hasCoordDerivAt_bpstPotential true hρ) (fun x b => hodgeStar2_bpstF hρ b x) hψ hker

theorem bpstAnti_ker_dirac_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {ψ : (Fin 4 → ℝ) → Spinor2x2}
    (hψ : DecayingC2Spinor (bpstAntiA ρ) ψ) (hker : ∀ x, weylDiracOp (bpstAntiA ρ) ψ x = 0) : ∀ x, ψ x = 0 :=
  antiSelfDual_weylDirac_ker_eq_zero (hasCoordDerivAt_bpstPotential false hρ) (fun x b => hodgeStar2_bpstAntiF hρ b x) hψ hker

/-- **BPST Instanton & Anti-Instanton Chiral Zero-Mode Dichotomy (`Q = ±1`):**
For every scale `ρ > 0`, `thooftZeroMode ρ` is a nonzero decaying `C²` chiral zero mode of
`D_{A_BPST}` (and anti-chiral zero mode of `D_{Ā_BPST}†`) with exact finite `L²` norm
`∫ ‖ψ₀‖² = π² / ρ²`, while the opposite chirality kernel vanishes identically. -/
theorem bpst_chiral_zero_mode_dichotomy {ρ : ℝ} (hρ : 0 < ρ) :
    (thooftZeroMode ρ 0 ≠ 0 ∧ DecayingC2Spinor (bpstA ρ) (thooftZeroMode ρ) ∧
      (∀ x, weylDiracOp (bpstA ρ) (thooftZeroMode ρ) x = 0) ∧
      (∫ x : Fin 4 → ℝ, spinorNormSq (thooftZeroMode ρ x) = Real.pi ^ 2 / ρ ^ 2) ∧
      (∀ ψ, DecayingC2Spinor (bpstA ρ) ψ → (∀ x, weylDiracAdjOp (bpstA ρ) ψ x = 0) → ∀ x, ψ x = 0)) ∧
    (thooftZeroMode ρ 0 ≠ 0 ∧ DecayingC2Spinor (bpstAntiA ρ) (thooftZeroMode ρ) ∧
      (∀ x, weylDiracAdjOp (bpstAntiA ρ) (thooftZeroMode ρ) x = 0) ∧
      (∫ x : Fin 4 → ℝ, spinorNormSq (thooftZeroMode ρ x) = Real.pi ^ 2 / ρ ^ 2) ∧
      (∀ ψ, DecayingC2Spinor (bpstAntiA ρ) ψ → (∀ x, weylDiracOp (bpstAntiA ρ) ψ x = 0) → ∀ x, ψ x = 0)) :=
  ⟨⟨thooftZeroMode_ne_zero hρ, thooftZeroMode_decayingC2 true hρ,
    weylDiracOp_bpstA_thooftZeroMode hρ, thooftZeroMode_l2_norm_sq hρ,
    fun _ hψ hker => bpst_ker_adj_eq_zero hρ hψ hker⟩,
   ⟨thooftZeroMode_ne_zero hρ, thooftZeroMode_decayingC2 false hρ,
    weylDiracAdjOp_bpstAntiA_thooftZeroMode hρ, thooftZeroMode_l2_norm_sq hρ,
    fun _ hψ hker => bpstAnti_ker_dirac_eq_zero hρ hψ hker⟩⟩

end EverythingIsALie.Gauge.BPSTZeroMode4D
