/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Gauge.Predictivity.DataCompatibleA1Witness
import EverythingIsALie.Gauge.Predictivity.SMAndGUTJacobianRank
import EverythingIsALie.Gauge.Predictivity.FutureTestabilityOfPredictiveModels
import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Data.NeutrinoOscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Core Physics Output-Side Parameter Dimension (`A₁` Neutrinos, `SU(5)` GUT, Positive-Volume Contrast)

1. **Two-Zero `A₁` Majorana Neutrinos (`Obs 9` = `m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁`):**
   `A1PhysRegion` explicitly excludes the regularity-failure edges (`m_i = 0`, `θ_{ij} ∈ {0, π/2}`,
   `cos θ₁₂ cos θ₂₃ sin θ₁₃ = sin θ₁₂ sin θ₂₃` where `|U_{τ1}| = 0` at `δ = 0`). Proves global `C¹`,
   unconditional regularity on `A1PhysRegion`, exact single-set sandwich `paramDim A1PhysicalLocus = 5`,
   `9 - paramDim = 4`, `volume = 0`, and cosmological `Σm_ν` cuts: DESI DR1 (`< 0.072 eV`) cuts the top
   edge of `A₁`'s `(0.0594, 0.0727) eV` window, while DESI DR2 + CMB (`arXiv:2503.14744`, `< 0.0642 eV`
   at 95% CL in ΛCDM) cuts over 63% of that window, excluding the `0.0671 eV` witness `a1PhysWitness`
   under ΛCDM while the explicit rational witness `a1DR2PhysWitness` (`Σm_ν ≈ 0.06399 eV`) survives in
   `(0.0594, 0.0642) eV` (`m_{ββ} = 0` remains the cosmology-independent laboratory test).
2. **Single-Scale `SU(5)` GUT (`Obs 3` = `α_em⁻¹, sin²θ_W, α_s⁻¹`):** `paramsOn = 2`, `predictionsOn = 1`
   (already tested), `volume = 0`, and unconditional PDG 2024 falsification.
3. **Positive-Volume Contrast (`0` Predictions):** `paramDim A1PhysRegion = 9`, `paramDim PDG2024MeasuredGaugeBox = 3`,
   both with nonzero Lebesgue volume.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix
namespace EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 1. Unit Phase, Determinant, and `2 × 2` Cramer Helpers -/

def cis (φ : ℝ) : ℂ := (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I
private lemma isOpen_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) : IsOpen {x | P x ∧ Q x} := hP.inter hQ

private lemma cis_normSq (φ : ℝ) : Complex.normSq (cis φ) = 1 := by
  simp only [cis, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  linarith [Real.cos_sq_add_sin_sq φ]

private lemma norm_mul_cis_arg (z : ℂ) : (‖z‖ : ℂ) * cis z.arg = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    apply Complex.ext <;> simp [cis, Complex.cos_arg hz, Complex.sin_arg z, mul_div_cancel₀ _ hne]

private lemma hasDerivAt_cis (φ : ℝ) : HasDerivAt cis (Complex.I * cis φ) φ := by
  have h : HasDerivAt (fun t : ℝ => Real.cos t • (1 : ℂ) + Real.sin t • Complex.I)
      (-Real.sin φ • (1 : ℂ) + Real.cos φ • Complex.I) φ :=
    ((Real.hasDerivAt_cos φ).smul_const (1 : ℂ)).add ((Real.hasDerivAt_sin φ).smul_const Complex.I)
  rwa [show (fun t : ℝ => Real.cos t • (1 : ℂ) + Real.sin t • Complex.I) = cis by funext t; simp [cis, Complex.real_smul],
    show -Real.sin φ • (1 : ℂ) + Real.cos φ • Complex.I = Complex.I * cis φ by apply Complex.ext <;> simp [cis, Complex.real_smul]] at h

private lemma real4x4_complex2x2_det (a b c d : ℂ) (m₂ m₃ : ℝ) :
    (!![a.re, -m₂ * a.im, b.re, -m₃ * b.im; a.im, m₂ * a.re, b.im, m₃ * b.re;
        c.re, -m₂ * c.im, d.re, -m₃ * d.im; c.im, m₂ * c.re, d.im, m₃ * d.re] :
        Matrix (Fin 4) (Fin 4) ℝ).det = m₂ * m₃ * Complex.normSq (a * d - b * c) := by
  rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, Complex.normSq_apply]; ring

private lemma cramer2x2_unique {u1 u2 u3 v1 v2 v3 m1 z2 z3 : ℂ}
    (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0) (hd : u2 * v3 - u3 * v2 ≠ 0)
    (h1 : u1 ^ 2 * m1 + u2 ^ 2 * z2 + u3 ^ 2 * z3 = 0) (h2 : u1 * v1 * m1 + u2 * v2 * z2 + u3 * v3 * z3 = 0) :
    z2 = m1 * u1 * (u3 * v1 - u1 * v3) / (u2 * (u2 * v3 - u3 * v2)) ∧
    z3 = m1 * u1 * (u1 * v2 - u2 * v1) / (u3 * (u2 * v3 - u3 * v2)) :=
  ⟨(eq_div_iff (mul_ne_zero hu2 hd)).mpr (by linear_combination v3 * h1 - u3 * h2),
   (eq_div_iff (mul_ne_zero hu3 hd)).mpr (by linear_combination u2 * h2 - v2 * h1)⟩

/-! ## 2. Model 1 — Two-Zero `A₁` Majorana Neutrinos on `Obs 9` -/

/-- Open physical interior of `(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁)` excluding all regularity
boundaries (`m_i = 0`, `θ_{ij} ∈ {0, π/2}`, and `cos θ₁₂ cos θ₂₃ sin θ₁₃ = sin θ₁₂ sin θ₂₃`). -/
def A1PhysRegion : Set (Obs 9) :=
  {y | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ 0 < y 3 ∧ y 3 < Real.pi / 2 ∧
    0 < y 4 ∧ y 4 < Real.pi / 2 ∧ 0 < y 5 ∧ y 5 < Real.pi / 2 ∧
    Real.cos (y 3) * Real.cos (y 4) * Real.sin (y 5) ≠ Real.sin (y 3) * Real.sin (y 4)}

theorem isOpen_a1PhysRegion : IsOpen A1PhysRegion := by
  have hp : ∀ i : Fin 9, Continuous (fun y : Obs 9 => y i) := continuous_apply
  exact isOpen_and (isOpen_lt continuous_const (hp 0)) <| isOpen_and (isOpen_lt continuous_const (hp 1)) <|
    isOpen_and (isOpen_lt continuous_const (hp 2)) <| isOpen_and (isOpen_lt continuous_const (hp 3)) <|
    isOpen_and (isOpen_lt (hp 3) continuous_const) <| isOpen_and (isOpen_lt continuous_const (hp 4)) <|
    isOpen_and (isOpen_lt (hp 4) continuous_const) <| isOpen_and (isOpen_lt continuous_const (hp 5)) <|
    isOpen_and (isOpen_lt (hp 5) continuous_const) <|
    isOpen_ne_fun (((Real.continuous_cos.comp (hp 3)).mul (Real.continuous_cos.comp (hp 4))).mul
      (Real.continuous_sin.comp (hp 5))) ((Real.continuous_sin.comp (hp 3)).mul (Real.continuous_sin.comp (hp 4)))

def pmnsU1 (θ₁₂ θ₁₃ : ℝ) : ℂ := ((Real.cos θ₁₂ * Real.cos θ₁₃ : ℝ) : ℂ)
def pmnsU2 (θ₁₂ θ₁₃ : ℝ) : ℂ := ((Real.sin θ₁₂ * Real.cos θ₁₃ : ℝ) : ℂ)
def pmnsU3 (θ₁₃ δ : ℝ) : ℂ := (Real.sin θ₁₃ : ℂ) * cis (-δ)
def pmnsV1 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) : ℂ :=
  -((Real.sin θ₁₂ * Real.cos θ₂₃ : ℝ) : ℂ) - ((Real.cos θ₁₂ * Real.sin θ₂₃ * Real.sin θ₁₃ : ℝ) : ℂ) * cis δ
def pmnsV2 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) : ℂ :=
  ((Real.cos θ₁₂ * Real.cos θ₂₃ : ℝ) : ℂ) - ((Real.sin θ₁₂ * Real.sin θ₂₃ * Real.sin θ₁₃ : ℝ) : ℂ) * cis δ
def pmnsV3 (θ₂₃ θ₁₃ : ℝ) : ℂ := ((Real.sin θ₂₃ * Real.cos θ₁₃ : ℝ) : ℂ)
def a1MEE (y : Obs 9) : ℂ :=
  pmnsU1 (y 3) (y 5) ^ 2 * (y 0 : ℂ) + pmnsU2 (y 3) (y 5) ^ 2 * ((y 1 : ℂ) * cis (y 7)) +
  pmnsU3 (y 5) (y 6) ^ 2 * ((y 2 : ℂ) * cis (y 8))
def a1MEMu (y : Obs 9) : ℂ :=
  pmnsU1 (y 3) (y 5) * pmnsV1 (y 3) (y 4) (y 5) (y 6) * (y 0 : ℂ) +
  pmnsU2 (y 3) (y 5) * pmnsV2 (y 3) (y 4) (y 5) (y 6) * ((y 1 : ℂ) * cis (y 7)) +
  pmnsU3 (y 5) (y 6) * pmnsV3 (y 4) (y 5) * ((y 2 : ℂ) * cis (y 8))
def a1ConstraintMap (y : Obs 9) : Fin 4 → ℝ := ![(a1MEE y).re, (a1MEE y).im, (a1MEMu y).re, (a1MEMu y).im]
def A1PhysicalLocus : Set (Obs 9) := {y ∈ A1PhysRegion | a1ConstraintMap y = 0}

theorem a1ConstraintMap_contDiff : ContDiff ℝ 1 a1ConstraintMap := by
  have hp : ∀ i : Fin 9, ContDiff ℝ 1 (fun y : Obs 9 => y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) i).contDiff
  have hof : ∀ {f : Obs 9 → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 (fun y => (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp
  have hcis : ∀ {f : Obs 9 → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 (fun y => cis (f y)) := fun hf =>
    (hof (Real.contDiff_cos.comp hf)).add ((hof (Real.contDiff_sin.comp hf)).mul contDiff_const)
  have hc := fun i => Real.contDiff_cos.comp (hp i); have hs := fun i => Real.contDiff_sin.comp (hp i)
  have hu1 : ContDiff ℝ 1 (fun y : Obs 9 => pmnsU1 (y 3) (y 5)) := hof ((hc 3).mul (hc 5))
  have hu2 : ContDiff ℝ 1 (fun y : Obs 9 => pmnsU2 (y 3) (y 5)) := hof ((hs 3).mul (hc 5))
  have hu3 : ContDiff ℝ 1 (fun y : Obs 9 => pmnsU3 (y 5) (y 6)) := (hof (hs 5)).mul (hcis (hp 6).neg)
  have hv1 : ContDiff ℝ 1 (fun y : Obs 9 => pmnsV1 (y 3) (y 4) (y 5) (y 6)) := (hof ((hs 3).mul (hc 4))).neg.sub ((hof (((hc 3).mul (hs 4)).mul (hs 5))).mul (hcis (hp 6)))
  have hv2 : ContDiff ℝ 1 (fun y : Obs 9 => pmnsV2 (y 3) (y 4) (y 5) (y 6)) := (hof ((hc 3).mul (hc 4))).sub ((hof (((hs 3).mul (hs 4)).mul (hs 5))).mul (hcis (hp 6)))
  have hv3 : ContDiff ℝ 1 (fun y : Obs 9 => pmnsV3 (y 4) (y 5)) := hof ((hs 4).mul (hc 5))
  have hEE : ContDiff ℝ 1 a1MEE := (((hu1.pow 2).mul (hof (hp 0))).add ((hu2.pow 2).mul ((hof (hp 1)).mul (hcis (hp 7))))).add ((hu3.pow 2).mul ((hof (hp 2)).mul (hcis (hp 8))))
  have hEMu : ContDiff ℝ 1 a1MEMu := (((hu1.mul hv1).mul (hof (hp 0))).add ((hu2.mul hv2).mul ((hof (hp 1)).mul (hcis (hp 7))))).add ((hu3.mul hv3).mul ((hof (hp 2)).mul (hcis (hp 8))))
  rw [contDiff_pi]; intro i; fin_cases i <;>
    first | exact Complex.reCLM.contDiff.comp hEE | exact Complex.imCLM.contDiff.comp hEE
          | exact Complex.reCLM.contDiff.comp hEMu | exact Complex.imCLM.contDiff.comp hEMu

private lemma pmns_det_factor (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) :
    pmnsU2 θ₁₂ θ₁₃ * pmnsV3 θ₂₃ θ₁₃ - pmnsU3 θ₁₃ δ * pmnsV2 θ₁₂ θ₂₃ θ₁₃ δ =
      ((Real.sin θ₁₂ * Real.sin θ₂₃ : ℝ) : ℂ) - ((Real.cos θ₁₂ * Real.cos θ₂₃ * Real.sin θ₁₃ : ℝ) : ℂ) * cis (-δ) := by
  apply Complex.ext <;> simp only [pmnsU2, pmnsU3, pmnsV2, pmnsV3, cis, Complex.sub_re, Complex.mul_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im,
    Real.cos_neg, Real.sin_neg]
  · linear_combination Real.sin θ₁₂ * Real.sin θ₂₃ * Real.cos_sq_add_sin_sq θ₁₃ +
      Real.sin θ₁₂ * Real.sin θ₂₃ * Real.sin θ₁₃ ^ 2 * Real.cos_sq_add_sin_sq δ
  · ring

private lemma a1_phys_nondeg {y : Obs 9} (hy : y ∈ A1PhysRegion) :
    0 < Real.sin (y 3) * Real.cos (y 5) ∧ 0 < Real.sin (y 5) ∧
    0 < Complex.normSq (((Real.sin (y 3) * Real.sin (y 4) : ℝ) : ℂ) -
      ((Real.cos (y 3) * Real.cos (y 4) * Real.sin (y 5) : ℝ) : ℂ) * cis (-y 6)) ∧
    pmnsU2 (y 3) (y 5) ≠ 0 ∧ pmnsU3 (y 5) (y 6) ≠ 0 ∧
    pmnsU2 (y 3) (y 5) * pmnsV3 (y 4) (y 5) - pmnsU3 (y 5) (y 6) * pmnsV2 (y 3) (y 4) (y 5) (y 6) ≠ 0 := by
  rcases hy with ⟨_, _, _, h3l, h3u, h4l, h4u, h5l, h5u, htau⟩
  have hs3 := Real.sin_pos_of_pos_of_lt_pi h3l (by linarith [Real.pi_pos]); have hc3 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3u⟩
  have hs4 := Real.sin_pos_of_pos_of_lt_pi h4l (by linarith [Real.pi_pos]); have hc4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4u⟩
  have hs5 := Real.sin_pos_of_pos_of_lt_pi h5l (by linarith [Real.pi_pos]); have hc5 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h5u⟩
  have hns : 0 < Complex.normSq (((Real.sin (y 3) * Real.sin (y 4) : ℝ) : ℂ) -
      ((Real.cos (y 3) * Real.cos (y 4) * Real.sin (y 5) : ℝ) : ℂ) * cis (-y 6)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, cis, Complex.add_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Real.cos_neg, Complex.sub_im, Complex.mul_im,
      Complex.add_im, zero_add, Real.sin_neg, zero_sub, mul_neg]
    set a := Real.sin (y 3) * Real.sin (y 4); set b := Real.cos (y 3) * Real.cos (y 4) * Real.sin (y 5)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htau.symm)
    have hsc : Real.cos (y 6) ^ 2 + Real.sin (y 6) ^ 2 = 1 := Real.cos_sq_add_sin_sq (y 6)
    have hcs : Real.cos (y 6) ≤ 1 := Real.cos_le_one (y 6)
    have hid : (a - b * Real.cos (y 6)) * (a - b * Real.cos (y 6)) + (b * Real.sin (y 6)) * (b * Real.sin (y 6)) =
        (a - b) ^ 2 + 2 * a * b * (1 - Real.cos (y 6)) := by
      linear_combination b ^ 2 * hsc
    have h2 : 0 ≤ 2 * a * b * (1 - Real.cos (y 6)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
    linarith
  refine ⟨by positivity, hs5, hns, ?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.re h; simp only [pmnsU2, Complex.ofReal_re, Complex.zero_re] at this; nlinarith
  · intro h; have := congrArg Complex.normSq h
    simp only [pmnsU3, map_mul, Complex.normSq_ofReal, cis_normSq, mul_one, map_zero] at this; nlinarith
  · rw [pmns_det_factor]; intro h; rw [h, map_zero] at hns; exact lt_irrefl 0 hns

/-- **Unconditional Regularity Everywhere on `A1PhysRegion`:**
`det_ℝ` on `(m₂, α₂₁, m₃, α₃₁)` equals `m₂ m₃ (s₁₂ c₁₃)² s₁₃² |s₁₂ s₂₃ - c₁₂ c₂₃ s₁₃ e^{-iδ}|² > 0`. -/
theorem a1ConstraintMap_regular_on_physRegion :
    ∀ y ∈ A1PhysRegion, (fderiv ℝ a1ConstraintMap y).range = ⊤ := by
  intro y hy
  set a := pmnsU2 (y 3) (y 5) ^ 2 * cis (y 7); set b := pmnsU3 (y 5) (y 6) ^ 2 * cis (y 8)
  set c := pmnsU2 (y 3) (y 5) * pmnsV2 (y 3) (y 4) (y 5) (y 6) * cis (y 7)
  set d := pmnsU3 (y 5) (y 6) * pmnsV3 (y 4) (y 5) * cis (y 8)
  set e1 := pmnsU1 (y 3) (y 5) ^ 2 * (y 0 : ℂ) + pmnsU3 (y 5) (y 6) ^ 2 * ((y 2 : ℂ) * cis (y 8))
  set e2 := pmnsU1 (y 3) (y 5) ^ 2 * (y 0 : ℂ) + pmnsU2 (y 3) (y 5) ^ 2 * ((y 1 : ℂ) * cis (y 7))
  set f1 := pmnsU1 (y 3) (y 5) * pmnsV1 (y 3) (y 4) (y 5) (y 6) * (y 0 : ℂ) + pmnsU3 (y 5) (y 6) * pmnsV3 (y 4) (y 5) * ((y 2 : ℂ) * cis (y 8))
  set f2 := pmnsU1 (y 3) (y 5) * pmnsV1 (y 3) (y 4) (y 5) (y 6) * (y 0 : ℂ) + pmnsU2 (y 3) (y 5) * pmnsV2 (y 3) (y 4) (y 5) (y 6) * ((y 1 : ℂ) * cis (y 7))
  have hlin : ∀ (c0 c1 : ℂ) (x : ℝ), HasDerivAt (fun t : ℝ => c0 + c1 * ((x + t : ℝ) : ℂ)) c1 0 := fun c0 c1 x => by
    have h : HasDerivAt (fun t : ℝ => c0 + (x + t) • c1) c1 0 := by simpa using (((hasDerivAt_id' (0 : ℝ)).const_add x).smul_const c1).const_add c0
    rwa [show (fun t : ℝ => c0 + (x + t) • c1) = fun t => c0 + c1 * ((x + t : ℝ) : ℂ) by funext t; simp [Complex.real_smul, mul_comm]] at h
  have hrot : ∀ (c0 c1 : ℂ) (m φ : ℝ),
      HasDerivAt (fun t : ℝ => c0 + c1 * ((m : ℂ) * cis (φ + t))) (c1 * ((m : ℂ) * (Complex.I * cis φ))) 0 := fun c0 c1 m φ => by
    have h1 : HasDerivAt (fun t : ℝ => cis (φ + t)) (Complex.I * cis φ) 0 := by
      have h := (show HasDerivAt cis (Complex.I * cis φ) (φ + 0) by rw [add_zero]; exact hasDerivAt_cis φ).scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add φ); rwa [one_smul] at h
    exact ((h1.const_mul (m : ℂ)).const_mul c1).const_add c0
  have hpack : ∀ (j : Fin 9) (dEE dEMu : ℂ), HasDerivAt (fun t : ℝ => a1MEE (y + t • Pi.single j 1)) dEE 0 →
      HasDerivAt (fun t : ℝ => a1MEMu (y + t • Pi.single j 1)) dEMu 0 →
      fderiv ℝ a1ConstraintMap y (Pi.single j 1) = ![dEE.re, dEE.im, dEMu.re, dEMu.im] := fun j dEE dEMu h1 h2 => by
    have hγ : HasDerivAt (fun t : ℝ => y + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y
    refine ((show HasFDerivAt a1ConstraintMap (fderiv ℝ a1ConstraintMap y) (y + (0 : ℝ) • Pi.single j 1) by
      simpa using (a1ConstraintMap_contDiff.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt 0 hγ).unique
      (hasDerivAt_pi.mpr fun i => by fin_cases i <;> first
        | exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1 | exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1
        | exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2 | exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h2)
  have hc1 : fderiv ℝ a1ConstraintMap y (Pi.single 1 1) = ![a.re, a.im, c.re, c.im] := hpack 1 a c
    (by convert hlin e1 a (y 1) using 1; funext t; simp [a1MEE, e1, a]; ring)
    (by convert hlin f1 c (y 1) using 1; funext t; simp [a1MEMu, f1, c]; ring)
  have hc7 : fderiv ℝ a1ConstraintMap y (Pi.single 7 1) = ![-y 1 * a.im, y 1 * a.re, -y 1 * c.im, y 1 * c.re] := by
    rw [hpack 7 ((y 1 : ℂ) * (Complex.I * a)) ((y 1 : ℂ) * (Complex.I * c))
      (by convert hrot e1 (pmnsU2 (y 3) (y 5) ^ 2) (y 1) (y 7) using 1 <;> [funext t; skip] <;> [simp [a1MEE, e1]; simp only [a]] <;> ring)
      (by convert hrot f1 (pmnsU2 (y 3) (y 5) * pmnsV2 (y 3) (y 4) (y 5) (y 6)) (y 1) (y 7) using 1 <;> [funext t; skip] <;> [simp [a1MEMu, f1]; simp only [c]] <;> ring)]; funext i; fin_cases i <;> simp
  have hc2 : fderiv ℝ a1ConstraintMap y (Pi.single 2 1) = ![b.re, b.im, d.re, d.im] := hpack 2 b d
    (by convert hlin e2 b (y 2) using 1; funext t; simp [a1MEE, e2, b]; ring)
    (by convert hlin f2 d (y 2) using 1; funext t; simp [a1MEMu, f2, d]; ring)
  have hc8 : fderiv ℝ a1ConstraintMap y (Pi.single 8 1) = ![-y 2 * b.im, y 2 * b.re, -y 2 * d.im, y 2 * d.re] := by
    rw [hpack 8 ((y 2 : ℂ) * (Complex.I * b)) ((y 2 : ℂ) * (Complex.I * d))
      (by convert hrot e2 (pmnsU3 (y 5) (y 6) ^ 2) (y 2) (y 8) using 1 <;> [funext t; skip] <;> [simp [a1MEE, e2]; (simp only [b]; ring)])
      (by convert hrot f2 (pmnsU3 (y 5) (y 6) * pmnsV3 (y 4) (y 5)) (y 2) (y 8) using 1 <;> [funext t; skip] <;> [simp [a1MEMu, f2]; (simp only [d]; ring)])]; funext i; fin_cases i <;> simp
  refine fderiv_range_eq_top_of_partial_det_ne_zero ((a1ConstraintMap_contDiff.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt) ![1, 7, 2, 8] ?_
  rw [show (Matrix.of fun i j : Fin 4 => fderiv ℝ a1ConstraintMap y (Pi.single (![1, 7, 2, 8] j) 1) i) =
      !![a.re, -y 1 * a.im, b.re, -y 2 * b.im; a.im, y 1 * a.re, b.im, y 2 * b.re;
         c.re, -y 1 * c.im, d.re, -y 2 * d.im; c.im, y 1 * c.re, d.im, y 2 * d.re] by
      ext i j; fin_cases j <;> [simp [hc1]; simp [hc7]; simp [hc2]; simp [hc8]] <;> fin_cases i <;> rfl,
    real4x4_complex2x2_det, show a * d - b * c = cis (y 7) * cis (y 8) * pmnsU2 (y 3) (y 5) * pmnsU3 (y 5) (y 6) *
      (pmnsU2 (y 3) (y 5) * pmnsV3 (y 4) (y 5) - pmnsU3 (y 5) (y 6) * pmnsV2 (y 3) (y 4) (y 5) (y 6)) by simp only [a, b, c, d]; ring,
    pmns_det_factor]; simp only [map_mul, cis_normSq, one_mul]
  have ⟨hu2p, hs5, htau, _, _, _⟩ := a1_phys_nondeg hy; have hm2 : 0 < y 1 := hy.2.1; have hm3 : 0 < y 2 := hy.2.2.1
  have hu2 : 0 < Complex.normSq (pmnsU2 (y 3) (y 5)) := by simp only [pmnsU2, Complex.normSq_ofReal]; positivity
  have hu3 : 0 < Complex.normSq (pmnsU3 (y 5) (y 6)) := by simp only [pmnsU3, map_mul, Complex.normSq_ofReal, cis_normSq, mul_one]; positivity
  positivity

def a1Z2 (w : Obs 5) : ℂ :=
  (w 0 : ℂ) * pmnsU1 (w 1) (w 3) * (pmnsU3 (w 3) (w 4) * pmnsV1 (w 1) (w 2) (w 3) (w 4) - pmnsU1 (w 1) (w 3) * pmnsV3 (w 2) (w 3)) /
    (pmnsU2 (w 1) (w 3) * (pmnsU2 (w 1) (w 3) * pmnsV3 (w 2) (w 3) - pmnsU3 (w 3) (w 4) * pmnsV2 (w 1) (w 2) (w 3) (w 4)))
def a1Z3 (w : Obs 5) : ℂ :=
  (w 0 : ℂ) * pmnsU1 (w 1) (w 3) * (pmnsU1 (w 1) (w 3) * pmnsV2 (w 1) (w 2) (w 3) (w 4) - pmnsU2 (w 1) (w 3) * pmnsV1 (w 1) (w 2) (w 3) (w 4)) /
    (pmnsU3 (w 3) (w 4) * (pmnsU2 (w 1) (w 3) * pmnsV3 (w 2) (w 3) - pmnsU3 (w 3) (w 4) * pmnsV2 (w 1) (w 2) (w 3) (w 4)))
def a1Solve (w : Obs 5) : Obs 9 := ![w 0, ‖a1Z2 w‖, ‖a1Z3 w‖, w 1, w 2, w 3, w 4, (a1Z2 w).arg, (a1Z3 w).arg]
def a1Proj5 (y : Obs 9) : Obs 5 := ![y 0, y 3, y 4, y 5, y 6]
def a1FreeWitness : Obs 5 :=
  ![Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ), Real.arcsin (60 / 109), Real.arcsin (20 / 29), Real.arcsin (13 / 85), -Real.pi + Real.arcsin (3 / 5)]
def a1PhysWitness : Obs 9 := a1Solve a1FreeWitness

private lemma a1Solve_mem_iff (w : Obs 5) :
    a1Solve w ∈ A1PhysRegion ↔ 0 < w 0 ∧ 0 < ‖a1Z2 w‖ ∧ 0 < ‖a1Z3 w‖ ∧ 0 < w 1 ∧ w 1 < Real.pi / 2 ∧
      0 < w 2 ∧ w 2 < Real.pi / 2 ∧ 0 < w 3 ∧ w 3 < Real.pi / 2 ∧
      Real.cos (w 1) * Real.cos (w 2) * Real.sin (w 3) ≠ Real.sin (w 1) * Real.sin (w 2) := by simp [A1PhysRegion, a1Solve]

private lemma a1ConstraintMap_a1Solve_eq_zero {w : Obs 5} (hw : a1Solve w ∈ A1PhysRegion) :
    a1ConstraintMap (a1Solve w) = 0 := by
  have ⟨_, _, _, hu2, hu3, hdet⟩ := a1_phys_nondeg hw
  set u1 := pmnsU1 (w 1) (w 3); set u2 := pmnsU2 (w 1) (w 3); set u3 := pmnsU3 (w 3) (w 4)
  set v1 := pmnsV1 (w 1) (w 2) (w 3) (w 4); set v2 := pmnsV2 (w 1) (w 2) (w 3) (w 4); set v3 := pmnsV3 (w 2) (w 3)
  set D := u2 * v3 - u3 * v2; change u2 ≠ 0 at hu2; change u3 ≠ 0 at hu3; change D ≠ 0 at hdet
  have hEE : a1MEE (a1Solve w) = 0 := by
    change u1 ^ 2 * (w 0 : ℂ) + u2 ^ 2 * ((‖a1Z2 w‖ : ℂ) * cis (a1Z2 w).arg) + u3 ^ 2 * ((‖a1Z3 w‖ : ℂ) * cis (a1Z3 w).arg) = 0
    rw [norm_mul_cis_arg, norm_mul_cis_arg]; change u1 ^ 2 * (w 0 : ℂ) + u2 ^ 2 * ((w 0 : ℂ) * u1 * (u3 * v1 - u1 * v3) / (u2 * D)) + u3 ^ 2 * ((w 0 : ℂ) * u1 * (u1 * v2 - u2 * v1) / (u3 * D)) = 0; field_simp [hu2, hu3, hdet]; simp only [D]; ring
  have hEMu : a1MEMu (a1Solve w) = 0 := by
    change u1 * v1 * (w 0 : ℂ) + u2 * v2 * ((‖a1Z2 w‖ : ℂ) * cis (a1Z2 w).arg) + u3 * v3 * ((‖a1Z3 w‖ : ℂ) * cis (a1Z3 w).arg) = 0
    rw [norm_mul_cis_arg, norm_mul_cis_arg]; change u1 * v1 * (w 0 : ℂ) + u2 * v2 * ((w 0 : ℂ) * u1 * (u3 * v1 - u1 * v3) / (u2 * D)) + u3 * v3 * ((w 0 : ℂ) * u1 * (u1 * v2 - u2 * v1) / (u3 * D)) = 0; field_simp [hu2, hu3, hdet]; simp only [D]; ring
  funext i; fin_cases i <;> simp [a1ConstraintMap, hEE, hEMu]

private lemma a1PhysWitness_props :
    a1PhysWitness ∈ A1PhysRegion ∧ a1PhysWitness ∈ A1PhysicalLocus ∧ ClearsNuFIT60IC24DESIPhys a1PhysWitness ∧
    a1PhysWitness 0 + a1PhysWitness 1 + a1PhysWitness 2 =
      Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) + Real.sqrt (Gauge.Predictivity.m2sqA1 : ℝ) + Real.sqrt (Gauge.Predictivity.m3sqA1 : ℝ) := by
  have hcos : ∀ (s c : ℝ), -1 ≤ s → s ≤ 1 → 0 ≤ c → s ^ 2 + c ^ 2 = 1 → Real.sin (Real.arcsin s) = s ∧ Real.cos (Real.arcsin s) = c :=
    fun s c h1 h2 hc hpy => ⟨Real.sin_arcsin h1 h2, by rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc]⟩
  have h12 := hcos (60 / 109) (91 / 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num); have h23 := hcos (20 / 29) (21 / 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := hcos (13 / 85) (84 / 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num); have hd := hcos (3 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs12 : Real.sin (a1FreeWitness 1) = (Gauge.Predictivity.s12A1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.s12A1, h12.1]
  have hc12 : Real.cos (a1FreeWitness 1) = (Gauge.Predictivity.c12A1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.c12A1, h12.2]
  have hs23 : Real.sin (a1FreeWitness 2) = (Gauge.Predictivity.s23A1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.s23A1, h23.1]
  have hc23 : Real.cos (a1FreeWitness 2) = (Gauge.Predictivity.c23A1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.c23A1, h23.2]
  have hs13 : Real.sin (a1FreeWitness 3) = (Gauge.Predictivity.s13A1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.s13A1, h13.1]
  have hc13 : Real.cos (a1FreeWitness 3) = (Gauge.Predictivity.c13A1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.c13A1, h13.2]
  have hcd : Real.cos (a1FreeWitness 4) = (Gauge.Predictivity.cosDeltaA1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.cosDeltaA1, show -Real.pi + Real.arcsin (3 / 5) = Real.arcsin (3 / 5) - Real.pi by ring, Real.cos_sub_pi, hd.2]; norm_num
  have hsd : Real.sin (a1FreeWitness 4) = (Gauge.Predictivity.sinDeltaA1 : ℝ) := by simp [a1FreeWitness, Gauge.Predictivity.sinDeltaA1, show -Real.pi + Real.arcsin (3 / 5) = Real.arcsin (3 / 5) - Real.pi by ring, Real.sin_sub_pi, hd.1]; norm_num
  have h60 := Gauge.Predictivity.massA1_clears_nufit60_ic24_and_desi; have hr1ne : Gauge.Predictivity.r1A1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [Gauge.Predictivity.r1A1, Gauge.Predictivity.r1A1Re] at this
  have hm3pos : (0 : ℝ) < (Gauge.Predictivity.m3A1 : ℝ) := by unfold Gauge.Predictivity.m3A1; norm_num
  have hm3ne : (Gauge.Predictivity.m3A1 : ℂ) ≠ 0 := by exact_mod_cast hm3pos.ne'
  have hU := Gauge.Predictivity.stdPMNS_explicit (Gauge.Predictivity.c12A1 : ℝ) (Gauge.Predictivity.s12A1 : ℝ) (Gauge.Predictivity.c23A1 : ℝ) (Gauge.Predictivity.s23A1 : ℝ) (Gauge.Predictivity.c13A1 : ℝ) (Gauge.Predictivity.s13A1 : ℝ) (Gauge.Predictivity.cosDeltaA1 : ℝ) (Gauge.Predictivity.sinDeltaA1 : ℝ)
  have hu : pmnsU1 (a1FreeWitness 1) (a1FreeWitness 3) = Gauge.Predictivity.pmnsA1 0 0 ∧ pmnsU2 (a1FreeWitness 1) (a1FreeWitness 3) = Gauge.Predictivity.pmnsA1 0 1 ∧
      pmnsU3 (a1FreeWitness 3) (a1FreeWitness 4) = Gauge.Predictivity.pmnsA1 0 2 ∧ pmnsV1 (a1FreeWitness 1) (a1FreeWitness 2) (a1FreeWitness 3) (a1FreeWitness 4) = Gauge.Predictivity.pmnsA1 1 0 ∧
      pmnsV2 (a1FreeWitness 1) (a1FreeWitness 2) (a1FreeWitness 3) (a1FreeWitness 4) = Gauge.Predictivity.pmnsA1 1 1 ∧ pmnsV3 (a1FreeWitness 2) (a1FreeWitness 3) = Gauge.Predictivity.pmnsA1 1 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Gauge.Predictivity.pmnsA1, hU, pmnsU1, pmnsU2, pmnsU3, pmnsV1, pmnsV2, pmnsV3, cis, Real.cos_neg, Real.sin_neg,
      hs12, hc12, hs23, hc23, hs13, hc13, hcd, hsd, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> push_cast <;> ring
  have hM00 : Gauge.Predictivity.pmnsA1 0 0 ^ 2 * (Gauge.Predictivity.r1A1 * (Gauge.Predictivity.m3A1 : ℂ)) + Gauge.Predictivity.pmnsA1 0 1 ^ 2 * (Gauge.Predictivity.r2A1 * (Gauge.Predictivity.m3A1 : ℂ)) + Gauge.Predictivity.pmnsA1 0 2 ^ 2 * (Gauge.Predictivity.m3A1 : ℂ) = 0 := by
    have h := Gauge.Predictivity.massA1_symm_and_twoZeroA1.2.1; simp [Gauge.Predictivity.massA1, Gauge.Predictivity.diagA1, Matrix.mul_apply, Fin.sum_univ_three] at h; linear_combination h
  have hM01 : Gauge.Predictivity.pmnsA1 0 0 * Gauge.Predictivity.pmnsA1 1 0 * (Gauge.Predictivity.r1A1 * (Gauge.Predictivity.m3A1 : ℂ)) + Gauge.Predictivity.pmnsA1 0 1 * Gauge.Predictivity.pmnsA1 1 1 * (Gauge.Predictivity.r2A1 * (Gauge.Predictivity.m3A1 : ℂ)) + Gauge.Predictivity.pmnsA1 0 2 * Gauge.Predictivity.pmnsA1 1 2 * (Gauge.Predictivity.m3A1 : ℂ) = 0 := by
    have h := Gauge.Predictivity.massA1_symm_and_twoZeroA1.2.2.1; simp [Gauge.Predictivity.massA1, Gauge.Predictivity.diagA1, Matrix.mul_apply, Fin.sum_univ_three] at h; linear_combination h
  have hAng : 0 < a1FreeWitness 1 ∧ a1FreeWitness 1 < Real.pi / 2 ∧ 0 < a1FreeWitness 2 ∧ a1FreeWitness 2 < Real.pi / 2 ∧
      0 < a1FreeWitness 3 ∧ a1FreeWitness 3 < Real.pi / 2 ∧ Real.cos (a1FreeWitness 1) * Real.cos (a1FreeWitness 2) * Real.sin (a1FreeWitness 3) ≠ Real.sin (a1FreeWitness 1) * Real.sin (a1FreeWitness 2) :=
    ⟨Real.arcsin_pos.mpr (by norm_num), Real.arcsin_lt_pi_div_two.mpr (by norm_num), Real.arcsin_pos.mpr (by norm_num), Real.arcsin_lt_pi_div_two.mpr (by norm_num),
      Real.arcsin_pos.mpr (by norm_num), Real.arcsin_lt_pi_div_two.mpr (by norm_num), by rw [hs12, hc12, hs23, hc23, hs13]; unfold Gauge.Predictivity.c12A1 Gauge.Predictivity.s12A1 Gauge.Predictivity.c23A1 Gauge.Predictivity.s23A1 Gauge.Predictivity.s13A1; norm_num⟩
  have ⟨_, _, _, hu2ne, hu3ne, hdetne⟩ := a1_phys_nondeg
    (show (![1, 1, 1, a1FreeWitness 1, a1FreeWitness 2, a1FreeWitness 3, a1FreeWitness 4, 0, 0] : Obs 9) ∈ A1PhysRegion by simp [A1PhysRegion, hAng])
  dsimp only [Matrix.cons_val] at hu2ne hu3ne hdetne; set m1 : ℂ := ((Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) : ℝ) : ℂ)
  have hCram := cramer2x2_unique (u1 := Gauge.Predictivity.pmnsA1 0 0) (u2 := Gauge.Predictivity.pmnsA1 0 1) (u3 := Gauge.Predictivity.pmnsA1 0 2)
    (v1 := Gauge.Predictivity.pmnsA1 1 0) (v2 := Gauge.Predictivity.pmnsA1 1 1) (v3 := Gauge.Predictivity.pmnsA1 1 2) (m1 := m1) (z2 := Gauge.Predictivity.r2A1 / Gauge.Predictivity.r1A1 * m1) (z3 := 1 / Gauge.Predictivity.r1A1 * m1)
    (hu.2.1 ▸ hu2ne) (hu.2.2.1 ▸ hu3ne) (hu.2.1 ▸ hu.2.2.1 ▸ hu.2.2.2.2.1 ▸ hu.2.2.2.2.2 ▸ hdetne)
    (by have := congrArg (fun z => m1 / (Gauge.Predictivity.r1A1 * (Gauge.Predictivity.m3A1 : ℂ)) * z) hM00; simp only [mul_zero] at this; field_simp [hr1ne, hm3ne] at this ⊢; linear_combination this)
    (by have := congrArg (fun z => m1 / (Gauge.Predictivity.r1A1 * (Gauge.Predictivity.m3A1 : ℂ)) * z) hM01; simp only [mul_zero] at this; field_simp [hr1ne, hm3ne] at this ⊢; linear_combination this)
  have hz2eq : a1Z2 a1FreeWitness = Gauge.Predictivity.r2A1 / Gauge.Predictivity.r1A1 * m1 := by
    simp only [a1Z2, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2]; simpa only [a1FreeWitness, Matrix.cons_val_zero, m1] using hCram.1.symm
  have hz3eq : a1Z3 a1FreeWitness = 1 / Gauge.Predictivity.r1A1 * m1 := by
    simp only [a1Z3, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2]; simpa only [a1FreeWitness, Matrix.cons_val_zero, m1] using hCram.2.symm
  have hnorm : ∀ (a b : ℚ), ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ = Real.sqrt (((a ^ 2 + b ^ 2) * Gauge.Predictivity.m3A1 ^ 2 : ℚ) : ℝ) / (Gauge.Predictivity.m3A1 : ℝ) := fun a b => by
    rw [eq_div_iff hm3pos.ne', ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) hm3pos.le), mul_pow, Complex.sq_norm, Complex.normSq_apply]; congr 1; simp [Gauge.Predictivity.m3A1]; ring
  have hm1pos : 0 < Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h60.1.1)
  have hm2eq : ‖a1Z2 a1FreeWitness‖ = Real.sqrt (Gauge.Predictivity.m2sqA1 : ℝ) := by
    rw [hz2eq, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hm1pos.le,
      show ‖Gauge.Predictivity.r1A1‖ = Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) / (Gauge.Predictivity.m3A1 : ℝ) from hnorm _ _,
      show ‖Gauge.Predictivity.r2A1‖ = Real.sqrt (Gauge.Predictivity.m2sqA1 : ℝ) / (Gauge.Predictivity.m3A1 : ℝ) from hnorm _ _]; field_simp [hm1pos.ne', hm3pos.ne']
  have hm3eq : ‖a1Z3 a1FreeWitness‖ = Real.sqrt (Gauge.Predictivity.m3sqA1 : ℝ) := by
    rw [hz3eq, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hm1pos.le,
      show ‖Gauge.Predictivity.r1A1‖ = Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) / (Gauge.Predictivity.m3A1 : ℝ) from hnorm _ _,
      show Real.sqrt (Gauge.Predictivity.m3sqA1 : ℝ) = (Gauge.Predictivity.m3A1 : ℝ) by unfold Gauge.Predictivity.m3sqA1; push_cast; exact Real.sqrt_sq hm3pos.le]; field_simp [hm1pos.ne', hm3pos.ne']
  have hReg : a1PhysWitness ∈ A1PhysRegion := by
    rw [show a1PhysWitness = a1Solve a1FreeWitness from rfl, a1Solve_mem_iff]
    exact ⟨hm1pos, hm2eq ▸ Real.sqrt_pos.mpr (by exact_mod_cast lt_trans h60.1.1 h60.1.2.1),
      hm3eq ▸ Real.sqrt_pos.mpr (by exact_mod_cast lt_trans h60.1.1 (lt_trans h60.1.2.1 h60.1.2.2)), hAng⟩
  have hClears : ClearsNuFIT60IC24DESIPhys a1PhysWitness := by
    have hq : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ (y : ℝ) := fun h => (Rat.cast_le (K := ℝ)).mpr h
    have hm1sq : Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) ^ 2 = (Gauge.Predictivity.m1sqA1 : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt h60.1.1)
    have hm2sq : Real.sqrt (Gauge.Predictivity.m2sqA1 : ℝ) ^ 2 = (Gauge.Predictivity.m2sqA1 : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt (lt_trans h60.1.1 h60.1.2.1))
    have hm3sq : Real.sqrt (Gauge.Predictivity.m3sqA1 : ℝ) ^ 2 = (Gauge.Predictivity.m3sqA1 : ℝ) := Real.sq_sqrt (by exact_mod_cast le_of_lt (lt_trans h60.1.1 (lt_trans h60.1.2.1 h60.1.2.2)))
    simp only [ClearsNuFIT60IC24DESIPhys, a1PhysWitness, a1Solve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm2eq, hm3eq, hs12, hs23, hs13]
    refine ⟨⟨hm1pos, Real.sqrt_lt_sqrt (by exact_mod_cast le_of_lt h60.1.1) (by exact_mod_cast h60.1.2.1),
        Real.sqrt_lt_sqrt (by exact_mod_cast le_of_lt (lt_trans h60.1.1 h60.1.2.1)) (by exact_mod_cast h60.1.2.2)⟩,
      ?_, ?_, ⟨by simpa using hq h60.2.2.2.1.1, by simpa using hq h60.2.2.2.1.2⟩,
      ⟨by simpa using hq h60.2.2.2.2.1.1, by simpa using hq h60.2.2.2.2.1.2⟩,
      ⟨by simpa using hq h60.2.2.2.2.2.1.1, by simpa using hq h60.2.2.2.2.2.1.2⟩, h60.2.2.2.2.2.2.2.1⟩
    · rw [show a1FreeWitness 0 = Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) from rfl, hm1sq, hm2sq]; exact ⟨by simpa using hq h60.2.1.1, by simpa using hq h60.2.1.2⟩
    · rw [show a1FreeWitness 0 = Real.sqrt (Gauge.Predictivity.m1sqA1 : ℝ) from rfl, hm1sq, hm3sq]; exact ⟨by simpa using hq h60.2.2.1.1, by simpa using hq h60.2.2.1.2⟩
  exact ⟨hReg, ⟨hReg, a1ConstraintMap_a1Solve_eq_zero hReg⟩, hClears,
    by simp only [a1PhysWitness, a1Solve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hm2eq, hm3eq]; rfl⟩

/-- **Model 1 Main Theorem (`a1_physical_locus_exact_params_and_volume`):**
On `A1PhysicalLocus ⊆ Obs 9`: `paramDim = 5`, `9 - paramDim = 4`, `volume = 0`, and NuFIT 6.0 IC24 + DESI witness. -/
theorem a1_physical_locus_exact_params_and_volume :
    paramDim A1PhysicalLocus = 5 ∧ 9 - paramDim A1PhysicalLocus = 4 ∧
    volume A1PhysicalLocus = 0 ∧ (∃ y ∈ A1PhysicalLocus, ClearsNuFIT60IC24DESIPhys y) := by
  have ⟨hReg0, hLoc0, hClears0, _⟩ := a1PhysWitness_props
  have hπ : Differentiable ℝ a1Proj5 := by
    let L : Obs 9 →L[ℝ] Obs 5 := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (![(0 : Fin 9), 3, 4, 5, 6] i)
    rw [show a1Proj5 = L by funext y i; fin_cases i <;> rfl]; exact L.differentiable
  have hnhds : a1Proj5 '' A1PhysicalLocus ∈ 𝓝 a1FreeWitness := by
    have hc : ∀ i : Fin 5, Continuous (fun w : Obs 5 => w i) := continuous_apply
    have hof : ∀ {f : Obs 5 → ℝ}, Continuous f → Continuous (fun w => (f w : ℂ)) := Complex.continuous_ofReal.comp
    have hccis : ∀ {f : Obs 5 → ℝ}, Continuous f → Continuous (fun w => cis (f w)) := fun hf =>
      (hof (Real.continuous_cos.comp hf)).add ((hof (Real.continuous_sin.comp hf)).mul continuous_const)
    have hco := fun i => Real.continuous_cos.comp (hc i); have hsi := fun i => Real.continuous_sin.comp (hc i)
    have hcu1 : Continuous (fun w : Obs 5 => pmnsU1 (w 1) (w 3)) := hof ((hco 1).mul (hco 3)); have hcu2 : Continuous (fun w : Obs 5 => pmnsU2 (w 1) (w 3)) := hof ((hsi 1).mul (hco 3))
    have hcu3 : Continuous (fun w : Obs 5 => pmnsU3 (w 3) (w 4)) := (hof (hsi 3)).mul (hccis (hc 4).neg); have hcv3 : Continuous (fun w : Obs 5 => pmnsV3 (w 2) (w 3)) := hof ((hsi 2).mul (hco 3))
    have hcv1 : Continuous (fun w : Obs 5 => pmnsV1 (w 1) (w 2) (w 3) (w 4)) := (hof ((hsi 1).mul (hco 2))).neg.sub ((hof (((hco 1).mul (hsi 2)).mul (hsi 3))).mul (hccis (hc 4)))
    have hcv2 : Continuous (fun w : Obs 5 => pmnsV2 (w 1) (w 2) (w 3) (w 4)) := (hof ((hco 1).mul (hco 2))).sub ((hof (((hsi 1).mul (hsi 2)).mul (hsi 3))).mul (hccis (hc 4)))
    have ⟨_, _, _, hu2ne, hu3ne, hdetne⟩ := a1_phys_nondeg hReg0; dsimp only [a1PhysWitness, a1Solve, Matrix.cons_val] at hu2ne hu3ne hdetne
    have hz2c : ContinuousAt (fun w => ‖a1Z2 w‖) a1FreeWitness := continuous_norm.continuousAt.comp
      (((hof (hc 0)).mul hcu1).mul ((hcu3.mul hcv1).sub (hcu1.mul hcv3)) |>.continuousAt.div (hcu2.mul ((hcu2.mul hcv3).sub (hcu3.mul hcv2))).continuousAt (mul_ne_zero hu2ne hdetne))
    have hz3c : ContinuousAt (fun w => ‖a1Z3 w‖) a1FreeWitness := continuous_norm.continuousAt.comp
      (((hof (hc 0)).mul hcu1).mul ((hcu1.mul hcv2).sub (hcu2.mul hcv1)) |>.continuousAt.div (hcu3.mul ((hcu2.mul hcv3).sub (hcu3.mul hcv2))).continuousAt (mul_ne_zero hu3ne hdetne))
    have hA : ContinuousAt (fun w : Obs 5 => ![w 0, ‖a1Z2 w‖, ‖a1Z3 w‖, w 1, w 2, w 3, w 4, 0, 0]) a1FreeWitness :=
      continuousAt_pi.mpr fun i => by fin_cases i <;> first | exact (hc _).continuousAt | exact hz2c | exact hz3c | exact continuousAt_const
    have h0 : (![a1FreeWitness 0, ‖a1Z2 a1FreeWitness‖, ‖a1Z3 a1FreeWitness‖, a1FreeWitness 1, a1FreeWitness 2, a1FreeWitness 3, a1FreeWitness 4, 0, 0] : Obs 9) ∈ A1PhysRegion := by rw [a1PhysWitness, a1Solve_mem_iff] at hReg0; simp [A1PhysRegion, hReg0]
    refine Filter.mem_of_superset (hA.preimage_mem_nhds (isOpen_a1PhysRegion.mem_nhds h0)) fun w hw => ?_
    have hw' : a1Solve w ∈ A1PhysRegion := by rw [a1Solve_mem_iff]; simpa [A1PhysRegion] using hw
    exact ⟨a1Solve w, ⟨hw', a1ConstraintMap_a1Solve_eq_zero hw'⟩, by funext i; fin_cases i <;> rfl⟩
  have hCore := paramDim_and_volume_of_regular_zeros_and_proj_nhds A1PhysicalLocus (by norm_num) (by norm_num)
    a1ConstraintMap_contDiff (fun _ hy => hy.2) (fun y hy => a1ConstraintMap_regular_on_physRegion y hy.1) a1Proj5 hπ hnhds
  exact ⟨hCore.1, hCore.2.1, hCore.2.2, ⟨a1PhysWitness, hLoc0, hClears0⟩⟩

/-- **Measured / Partially-Tested / Future Split for `A₁` (DESI DR1 baseline):**
DESI DR1 (`Σm_ν < 0.072 eV`) strictly cuts into `A₁`'s oscillation-predicted window `(0.0594, 0.0727) eV`
(`Gauge.Predictivity.mee_zero_nufit60_ic24_sharp_mass_window`), while `m_{ββ} = 0`, `δ`, and `α_{ij}` remain future tests.
For the tighter 2025 DESI DR2 + CMB ΛCDM cut (`< 0.0642 eV`) and surviving witness, see
`a1_desi_dr2_surviving_witness_and_window_cut`. -/
theorem a1_desi_partially_tests_mass_sum_prediction :
    (∀ (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ), MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq → M 0 0 = 0 →
      (594 / 10000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ∧
      Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 727 / 10000) ∧
    ((594 / 10000 : ℝ) < 72 / 1000 ∧ (72 / 1000 : ℝ) < 727 / 10000) ∧
    a1PhysWitness 0 + a1PhysWitness 1 + a1PhysWitness 2 < 72 / 1000 :=
  ⟨fun _ _ _ _ _ hOsc h00 => ⟨(Gauge.Predictivity.mee_zero_nufit60_ic24_sharp_mass_window hOsc h00).2.2.1,
      (Gauge.Predictivity.mee_zero_nufit60_ic24_sharp_mass_window hOsc h00).2.2.2⟩,
    by norm_num, a1PhysWitness_props.2.2.1.2.2.2.2.2.2⟩

/-- Free coordinates `(m₁, θ₁₂, θ₂₃, θ₁₃, δ)` of a DESI DR2-surviving rational Pythagorean `A₁`
witness (`m₁ = 431/100000 eV`, `sin θ₁₂ = 228/397`, `sin θ₂₃ = 319/481`, `sin θ₁₃ = 123/845`,
`sin δ = -12/13`, `cos δ = 5/13`; `Σm_ν ≈ 0.06399 eV < 0.0642 eV`). -/
def a1DR2FreeWitness : Obs 5 :=
  ![431 / 100000, Real.arcsin (228 / 397), Real.arcsin (319 / 481), Real.arcsin (123 / 845), -Real.arcsin (12 / 13)]

/-- Explicit DESI DR2-surviving `A₁` witness on `A1PhysicalLocus ⊆ Obs 9`. -/
def a1DR2PhysWitness : Obs 9 := a1Solve a1DR2FreeWitness

private def dr2Z2Re : ℚ := -110348331372463 / 11886245237491200
private def dr2Z2Im : ℚ := -2665348967523 / 825433697048000
private def dr2Z3Re : ℚ := 27551073901109 / 940695737968025
private def dr2Z3Im : ℚ := -189728080516788 / 4703478689840125

/-- **DESI DR2 + CMB ΛCDM Cut & Surviving `A₁` Witness (`arXiv:2503.14744`):**
1. `a1DR2PhysWitness` lies in `A1PhysicalLocus` (`M_{ee} = M_{eμ} = 0`), passes NuFIT 6.0 IC24,
   and satisfies `0.0594 < Σm_ν < 0.0642 eV` (`Σm_ν ≈ 0.06399 eV`), surviving DESI DR2 under ΛCDM.
2. The earlier `Σm_ν ≈ 0.0671 eV` witness `a1PhysWitness` exceeds `0.0642 eV` and is excluded by
   DESI DR2 under ΛCDM.
3. DESI DR2 cuts over 63% (`85/133`, roughly two-thirds) of the `(0.0594, 0.0727) eV` `M_{ee} = 0`
   window under ΛCDM, leaving `(0.0594, 0.0642) eV` (cosmology-dependent), while `m_{ββ} = 0`
   remains the cosmology-independent test. -/
theorem a1_desi_dr2_surviving_witness_and_window_cut :
    a1DR2PhysWitness ∈ A1PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a1DR2PhysWitness ∧
    ((594 / 10000 : ℝ) < a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 ∧
      a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 < desiDR2MassSumBoundEv) ∧
    (desiDR2MassSumBoundEv < a1PhysWitness 0 + a1PhysWitness 1 + a1PhysWitness 2 ∧
      ¬ ClearsNuFIT60IC24DESIDR2Phys a1PhysWitness) ∧
    ((594 / 10000 : ℝ) < desiDR2MassSumBoundEv ∧ desiDR2MassSumBoundEv < 727 / 10000 ∧
      (63 / 100 : ℝ) < (727 / 10000 - desiDR2MassSumBoundEv) / (727 / 10000 - 594 / 10000)) := by
  have hcos : ∀ (s c : ℝ), -1 ≤ s → s ≤ 1 → 0 ≤ c → s ^ 2 + c ^ 2 = 1 → Real.sin (Real.arcsin s) = s ∧ Real.cos (Real.arcsin s) = c :=
    fun s c h1 h2 hc hpy => ⟨Real.sin_arcsin h1 h2, by rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc]⟩
  have h12 := hcos (228 / 397) (325 / 397) (by norm_num) (by norm_num) (by norm_num) (by norm_num); have h23 := hcos (319 / 481) (360 / 481) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := hcos (123 / 845) (836 / 845) (by norm_num) (by norm_num) (by norm_num) (by norm_num); have hd := hcos (12 / 13) (5 / 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs12 : Real.sin (a1DR2FreeWitness 1) = 228 / 397 := by simp [a1DR2FreeWitness, h12.1]
  have hc12 : Real.cos (a1DR2FreeWitness 1) = 325 / 397 := by simp [a1DR2FreeWitness, h12.2]
  have hs23 : Real.sin (a1DR2FreeWitness 2) = 319 / 481 := by simp [a1DR2FreeWitness, h23.1]
  have hc23 : Real.cos (a1DR2FreeWitness 2) = 360 / 481 := by simp [a1DR2FreeWitness, h23.2]
  have hs13 : Real.sin (a1DR2FreeWitness 3) = 123 / 845 := by simp [a1DR2FreeWitness, h13.1]
  have hc13 : Real.cos (a1DR2FreeWitness 3) = 836 / 845 := by simp [a1DR2FreeWitness, h13.2]
  have hcd : Real.cos (a1DR2FreeWitness 4) = 5 / 13 := by simp [a1DR2FreeWitness, Real.cos_neg, hd.2]
  have hsd : Real.sin (a1DR2FreeWitness 4) = -(12 / 13) := by simp [a1DR2FreeWitness, Real.sin_neg, hd.1]
  have hAng : 0 < a1DR2FreeWitness 1 ∧ a1DR2FreeWitness 1 < Real.pi / 2 ∧ 0 < a1DR2FreeWitness 2 ∧ a1DR2FreeWitness 2 < Real.pi / 2 ∧
      0 < a1DR2FreeWitness 3 ∧ a1DR2FreeWitness 3 < Real.pi / 2 ∧
      Real.cos (a1DR2FreeWitness 1) * Real.cos (a1DR2FreeWitness 2) * Real.sin (a1DR2FreeWitness 3) ≠
        Real.sin (a1DR2FreeWitness 1) * Real.sin (a1DR2FreeWitness 2) :=
    ⟨Real.arcsin_pos.mpr (by norm_num), Real.arcsin_lt_pi_div_two.mpr (by norm_num), Real.arcsin_pos.mpr (by norm_num),
      Real.arcsin_lt_pi_div_two.mpr (by norm_num), Real.arcsin_pos.mpr (by norm_num), Real.arcsin_lt_pi_div_two.mpr (by norm_num),
      by rw [hs12, hc12, hs23, hc23, hs13]; norm_num⟩
  have ⟨_, _, _, hu2ne, hu3ne, hdetne⟩ := a1_phys_nondeg
    (show (![1, 1, 1, a1DR2FreeWitness 1, a1DR2FreeWitness 2, a1DR2FreeWitness 3, a1DR2FreeWitness 4, 0, 0] : Obs 9) ∈ A1PhysRegion by simp [A1PhysRegion, hAng])
  dsimp only [Matrix.cons_val] at hu2ne hu3ne hdetne
  set z2 : ℂ := (dr2Z2Re : ℂ) + (dr2Z2Im : ℂ) * Complex.I; set z3 : ℂ := (dr2Z3Re : ℂ) + (dr2Z3Im : ℂ) * Complex.I
  have hCram := cramer2x2_unique (u1 := pmnsU1 (a1DR2FreeWitness 1) (a1DR2FreeWitness 3))
    (v1 := pmnsV1 (a1DR2FreeWitness 1) (a1DR2FreeWitness 2) (a1DR2FreeWitness 3) (a1DR2FreeWitness 4))
    (m1 := (a1DR2FreeWitness 0 : ℂ)) (z2 := z2) (z3 := z3) hu2ne hu3ne hdetne
    (by simp only [pmnsU1, pmnsU2, pmnsU3, cis, Real.cos_neg, Real.sin_neg, hs12, hc12, hs13, hc13, hcd, hsd,
          show a1DR2FreeWitness 0 = 431 / 100000 from rfl, z2, z3, dr2Z2Re, dr2Z2Im, dr2Z3Re, dr2Z3Im, sq]
        apply Complex.ext <;> simp <;> norm_num)
    (by simp only [pmnsU1, pmnsU2, pmnsU3, pmnsV1, pmnsV2, pmnsV3, cis, Real.cos_neg, Real.sin_neg,
          hs12, hc12, hs23, hc23, hs13, hc13, hcd, hsd,
          show a1DR2FreeWitness 0 = 431 / 100000 from rfl, z2, z3, dr2Z2Re, dr2Z2Im, dr2Z3Re, dr2Z3Im]
        apply Complex.ext <;> simp <;> norm_num)
  have hn2sq : ‖a1Z2 a1DR2FreeWitness‖ ^ 2 = ((dr2Z2Re ^ 2 + dr2Z2Im ^ 2 : ℚ) : ℝ) := by unfold a1Z2; rw [hCram.1.symm, Complex.sq_norm, Complex.normSq_apply]; simp [z2]; ring
  have hn3sq : ‖a1Z3 a1DR2FreeWitness‖ ^ 2 = ((dr2Z3Re ^ 2 + dr2Z3Im ^ 2 : ℚ) : ℝ) := by unfold a1Z3; rw [hCram.2.symm, Complex.sq_norm, Complex.normSq_apply]; simp [z3]; ring
  have hm2Lo : (9829 / 1000000 : ℝ) < ‖a1Z2 a1DR2FreeWitness‖ := by nlinarith [norm_nonneg (a1Z2 a1DR2FreeWitness), hn2sq, show ((9829 / 1000000 : ℝ) ^ 2) < ((dr2Z2Re ^ 2 + dr2Z2Im ^ 2 : ℚ) : ℝ) by unfold dr2Z2Re dr2Z2Im; push_cast; norm_num]
  have hm2Hi : ‖a1Z2 a1DR2FreeWitness‖ < 9830 / 1000000 := by nlinarith [norm_nonneg (a1Z2 a1DR2FreeWitness), hn2sq, show ((dr2Z2Re ^ 2 + dr2Z2Im ^ 2 : ℚ) : ℝ) < (9830 / 1000000 : ℝ) ^ 2 by unfold dr2Z2Re dr2Z2Im; push_cast; norm_num]
  have hm3Lo : (49849 / 1000000 : ℝ) < ‖a1Z3 a1DR2FreeWitness‖ := by nlinarith [norm_nonneg (a1Z3 a1DR2FreeWitness), hn3sq, show ((49849 / 1000000 : ℝ) ^ 2) < ((dr2Z3Re ^ 2 + dr2Z3Im ^ 2 : ℚ) : ℝ) by unfold dr2Z3Re dr2Z3Im; push_cast; norm_num]
  have hm3Hi : ‖a1Z3 a1DR2FreeWitness‖ < 49850 / 1000000 := by nlinarith [norm_nonneg (a1Z3 a1DR2FreeWitness), hn3sq, show ((dr2Z3Re ^ 2 + dr2Z3Im ^ 2 : ℚ) : ℝ) < (49850 / 1000000 : ℝ) ^ 2 by unfold dr2Z3Re dr2Z3Im; push_cast; norm_num]
  have hReg : a1DR2PhysWitness ∈ A1PhysRegion := by
    rw [show a1DR2PhysWitness = a1Solve a1DR2FreeWitness from rfl, a1Solve_mem_iff]; exact ⟨by simp [a1DR2FreeWitness], by linarith, by linarith, hAng⟩
  have hSumDR2 : (594 / 10000 : ℝ) < a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 ∧
      a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 < desiDR2MassSumBoundEv := by
    simp only [a1DR2PhysWitness, a1Solve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show a1DR2FreeWitness 0 = 431 / 100000 from rfl, desiDR2MassSumBoundEv]; constructor <;> linarith
  have hClearsDR2 : ClearsNuFIT60IC24DESIDR2Phys a1DR2PhysWitness := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hSumDR2.2⟩
    · simp only [a1DR2PhysWitness, a1Solve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        show a1DR2FreeWitness 0 = 431 / 100000 from rfl]; exact ⟨by norm_num, by linarith, by linarith⟩
    · simp only [a1DR2PhysWitness, a1Solve, Matrix.cons_val_zero, Matrix.cons_val_one, hn2sq]
      change (692 / 10000000 : ℝ) ≤ ((dr2Z2Re ^ 2 + dr2Z2Im ^ 2 : ℚ) : ℝ) - (431 / 100000 : ℝ) ^ 2 ∧
        ((dr2Z2Re ^ 2 + dr2Z2Im ^ 2 : ℚ) : ℝ) - (431 / 100000 : ℝ) ^ 2 ≤ 805 / 10000000
      unfold dr2Z2Re dr2Z2Im; push_cast; norm_num
    · simp only [a1DR2PhysWitness, a1Solve, Matrix.cons_val_zero, Matrix.cons_val, hn3sq]
      change (2463 / 1000000 : ℝ) ≤ ((dr2Z3Re ^ 2 + dr2Z3Im ^ 2 : ℚ) : ℝ) - (431 / 100000 : ℝ) ^ 2 ∧
        ((dr2Z3Re ^ 2 + dr2Z3Im ^ 2 : ℚ) : ℝ) - (431 / 100000 : ℝ) ^ 2 ≤ 2606 / 1000000
      unfold dr2Z3Re dr2Z3Im; push_cast; norm_num
    · simp only [a1DR2PhysWitness, a1Solve, Matrix.cons_val, hs12]; norm_num
    · simp only [a1DR2PhysWitness, a1Solve, Matrix.cons_val, hs23]; norm_num
    · simp only [a1DR2PhysWitness, a1Solve, Matrix.cons_val, hs13]; norm_num
  have hOldGt : desiDR2MassSumBoundEv < a1PhysWitness 0 + a1PhysWitness 1 + a1PhysWitness 2 := by
    rw [a1PhysWitness_props.2.2.2]; exact Gauge.Predictivity.a1_a2_desi_dr2_squeeze.2.2.1
  exact ⟨⟨hReg, a1ConstraintMap_a1Solve_eq_zero hReg⟩, hClearsDR2, hSumDR2,
    ⟨hOldGt, fun h => by linarith [h.2.2.2.2.2.2]⟩,
    ⟨Gauge.Predictivity.a1_a2_desi_dr2_squeeze.1.1, Gauge.Predictivity.a1_a2_desi_dr2_squeeze.1.2, Gauge.Predictivity.a1_a2_desi_dr2_squeeze.2.1⟩⟩

/-! ## 3. Model 2 — Single-Scale `SU(5)` GUT on Measured Gauge Couplings `Obs 3` -/

def D_SU5 : Set (Fin 2 → ℝ) := {x | 0 < x 0 + (41 / 10 : ℝ) * x 1 ∧ 0 < x 0 - (19 / 6 : ℝ) * x 1 ∧ 0 < x 0 - 7 * x 1}
def su5MeasuredMap (x : Fin 2 → ℝ) : Obs 3 :=
  ![(5 / 3 : ℝ) * (x 0 + (41 / 10 : ℝ) * x 1) + (x 0 - (19 / 6 : ℝ) * x 1),
    (x 0 - (19 / 6 : ℝ) * x 1) / ((5 / 3 : ℝ) * (x 0 + (41 / 10 : ℝ) * x 1) + (x 0 - (19 / 6 : ℝ) * x 1)), x 0 - 7 * x 1]

/-- **Model 2 Main Theorem (`su5_measured_exact_params_volume_and_falsification`):**
On measured `(α_em⁻¹, sin²θ_W, α_s⁻¹)`: `paramsOn = 2`, `predictionsOn = 1` (tested), `volume = 0`, PDG 2024 falsified. -/
theorem su5_measured_exact_params_volume_and_falsification :
    paramsOn su5MeasuredMap D_SU5 = 2 ∧ predictionsOn su5MeasuredMap D_SU5 = 1 ∧
    volume (su5MeasuredMap '' D_SU5) = 0 ∧ (∀ x ∈ D_SU5, ¬ InPDG2024MeasuredGaugeBox (su5MeasuredMap x)) := by
  have hDiff : DifferentiableOn ℝ su5MeasuredMap D_SU5 := fun x hx => by
    have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt (x := x)
    have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt (x := x)
    have ha2 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ => z 0 - (19 / 6 : ℝ) * z 1) x := hp0.sub (hp1.const_mul _)
    have haem : DifferentiableAt ℝ (fun z : Fin 2 → ℝ => (5 / 3 : ℝ) * (z 0 + (41 / 10 : ℝ) * z 1) + (z 0 - (19 / 6 : ℝ) * z 1)) x :=
      ((hp0.add (hp1.const_mul _)).const_mul _).add ha2
    have hden : (5 / 3 : ℝ) * (x 0 + (41 / 10 : ℝ) * x 1) + (x 0 - (19 / 6 : ℝ) * x 1) ≠ 0 := by rcases hx with ⟨h1, h2, _⟩; linarith
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => by fin_cases i <;> first
      | exact haem | exact hp0.sub (hp1.const_mul _)
      | exact (ha2.mul (haem.inv hden)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp [su5MeasuredMap, div_eq_mul_inv]))
  let π : Obs 3 → Obs 2 := fun y => ![y 0, y 2]
  have hπ : Differentiable ℝ π := by
    let L : Obs 3 →L[ℝ] Obs 2 := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (![(0 : Fin 3), 2] i)
    rw [show π = L by funext y i; fin_cases i <;> rfl]; exact L.differentiable
  let inv : Obs 2 → (Fin 2 → ℝ) := fun z => ![(21 / 67 : ℝ) * z 0 + (11 / 67 : ℝ) * z 1, (3 / 67 : ℝ) * z 0 - (8 / 67 : ℝ) * z 1]
  have hinvC : Continuous inv := continuous_pi fun i => by fin_cases i <;> first
    | exact (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))
    | exact (continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))
  have hOpenD : IsOpen D_SU5 :=
    isOpen_and (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))) <|
    isOpen_and (isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))))
      (isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))))
  let x₀ : Fin 2 → ℝ := ![25, 2]
  have hnhds : π '' (su5MeasuredMap '' D_SU5) ∈ 𝓝 (π (su5MeasuredMap x₀)) :=
    Filter.mem_of_superset ((hOpenD.preimage hinvC).mem_nhds (show inv (π (su5MeasuredMap x₀)) ∈ D_SU5 by
      rw [show inv (π (su5MeasuredMap x₀)) = x₀ by funext i; fin_cases i <;> simp [inv, π, su5MeasuredMap, x₀] <;> norm_num]
      simp [D_SU5, x₀]; norm_num)) fun z hz => ⟨su5MeasuredMap (inv z), ⟨inv z, hz, rfl⟩, by funext i; fin_cases i <;> simp [π, su5MeasuredMap, inv] <;> ring⟩
  have hPar : paramsOn su5MeasuredMap D_SU5 = 2 := le_antisymm (paramsOn_le_of_factorOn su5MeasuredMap hDiff id fun _ hx => hx)
    (calc 2 = paramDim (π '' (su5MeasuredMap '' D_SU5)) := (paramDim_eq_of_mem_nhds hnhds).symm
      _ ≤ paramDim (su5MeasuredMap '' D_SU5) := paramDim_image_le _ hπ)
  have hPred : predictionsOn su5MeasuredMap D_SU5 = 1 := by unfold predictionsOn; omega
  have hFals : ∀ x ∈ D_SU5, ¬ InPDG2024MeasuredGaugeBox (su5MeasuredMap x) := by
    intro x ⟨ha1, ha2, _⟩ ⟨⟨h0lo, h0hi⟩, ⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩
    simp only [su5MeasuredMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0lo h0hi h1lo h1hi h2lo h2hi
    set a1 := x 0 + (41 / 10 : ℝ) * x 1; set a2 := x 0 - (19 / 6 : ℝ) * x 1; set aem := (5 / 3 : ℝ) * a1 + a2
    have haem : 0 < aem := by linarith
    have ha2_eq : a2 = aem * (a2 / aem) := by field_simp [haem.ne']
    have ha1_eq : a1 = (3 / 5 : ℝ) * aem * (1 - a2 / aem) := by field_simp [haem.ne']; ring
    refine Gauge.Predictivity.gutGauge_jacobian_predCount_vs_pdg_box.1.2.2.2.2 x ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨h2lo, h2hi⟩⟩ <;>
      simp only [Gauge.Predictivity.gutSingleScaleMap, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      first | (change (5897 / 100 : ℝ) ≤ a1; rw [ha1_eq]; nlinarith) | (change a1 ≤ 5907 / 100; rw [ha1_eq]; nlinarith)
            | (change (2955 / 100 : ℝ) ≤ a2; rw [ha2_eq]; nlinarith) | (change a2 ≤ 2963 / 100; rw [ha2_eq]; nlinarith)
  exact ⟨hPar, hPred, volume_image_eq_zero_of_predictionsOn_pos (by omega), hFals⟩

/-! ## 4. Model 3 — Positive-Volume Contrast (`0` Predictions) -/

/-- **Model 3 Main Theorem (`unconstrained_majorana_and_sm_gauge_contrast`):**
Unconstrained Majorana on `A1PhysRegion` (`9`, `volume ≠ 0`) and SM gauge on `PDG2024MeasuredGaugeBox` (`3`, `volume ≠ 0`). -/
theorem unconstrained_majorana_and_sm_gauge_contrast :
    (paramDim A1PhysRegion = 9 ∧ 9 - paramDim A1PhysRegion = 0 ∧ volume A1PhysRegion ≠ 0) ∧
    (paramDim PDG2024MeasuredGaugeBox = 3 ∧ 3 - paramDim PDG2024MeasuredGaugeBox = 0 ∧ volume PDG2024MeasuredGaugeBox ≠ 0) := by
  have hA1mem : A1PhysRegion ∈ 𝓝 a1PhysWitness := isOpen_a1PhysRegion.mem_nhds a1PhysWitness_props.1
  have hA1dim : paramDim A1PhysRegion = 9 := paramDim_eq_of_mem_nhds hA1mem
  have hp : ∀ i : Fin 3, Continuous (fun y : Obs 3 => y i) := continuous_apply
  have hBoxMem : PDG2024MeasuredGaugeBox ∈ 𝓝 (![12793 / 100, 23129 / 100000, 847 / 100] : Obs 3) :=
    (isOpen_and (isOpen_lt continuous_const (hp 0)) <| isOpen_and (isOpen_lt (hp 0) continuous_const) <|
      isOpen_and (isOpen_lt continuous_const (hp 1)) <| isOpen_and (isOpen_lt (hp 1) continuous_const) <|
      isOpen_and (isOpen_lt continuous_const (hp 2)) (isOpen_lt (hp 2) continuous_const)).mem_nhds (by simp; norm_num)
  have hBoxDim : paramDim PDG2024MeasuredGaugeBox = 3 := paramDim_eq_of_mem_nhds hBoxMem
  exact ⟨⟨hA1dim, by rw [hA1dim], (Measure.measure_pos_of_mem_nhds volume hA1mem).ne'⟩,
    ⟨hBoxDim, by rw [hBoxDim], (Measure.measure_pos_of_mem_nhds volume hBoxMem).ne'⟩⟩

end
end EverythingIsALie.Foundations.Parameters