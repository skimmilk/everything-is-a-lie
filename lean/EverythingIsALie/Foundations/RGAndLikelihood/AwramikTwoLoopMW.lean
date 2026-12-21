/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.UnifiedOccamCompiler
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Full 2-Loop SM `M_W` Forward Map (Awramik et al. 2004 — `computed / encoded` Numerical Layer)

Explicitly labeled **computed / encoded numerical parametrization** of the complete two-loop
electroweak plus three- and four-loop QCD Standard Model `W`-boson mass calculation of
M. Awramik, M. Czakon, A. Freitas, and G. Weiglein, *Phys. Rev. D* **69**, 053006 (2004),
`hep-ph/0311148`, eq. (6) & Table 1 (reproduced in Gfitter / PDG 2024 electroweak reviews).

- **Status (`computed / encoded`):** Unlike the analytic 1-loop Sirlin formulas in
  `ElectroweakSirlinForwardMap.lean`, the rational coefficients `M_W^0 = 80.3799 GeV`, `c₁..c₁₁`
  are encoded from the published 2-loop numerical parametrization, with its stated theoretical
  uncertainty `σ_Awramik = 4 MeV` (`4 / 1000` GeV) fixed before evaluation.
- **Provenance (`awramikPDG2024Dataset`):** 6 observables `(M_Z, m_t, m_H, Δα_had^{(5)}, α_s(M_Z), M_W)`.
  Because `m_t` (LHC/Tevatron Monte Carlo template fit), `Δα_had^{(5)}` (`e⁺e⁻ → hadrons`
  dispersion + perturbative QCD above 2 GeV), and `α_s(M_Z)` (SM perturbative QCD fit) are tagged
  `DataProvenance.modelInferred`, `awramikPDG2024Dataset.allDirectReadings = false`, so this domain
  lives in the **full run** and is automatically dropped by `runDirectReadingsOnly`.
- **Output-side dimension & verdicts:** `paramsOn = 5 < 6`, `testedPredictionsOn = 1`, `volume = 0`,
  `DifferentiableOn` on `awramikPhysDomain`. At PDG 2024 inputs, `awramikMW ≈ 80.3557 GeV`, giving
  `χ² ≈ 0.94 ≤ 1.1 ≤ 3.84` (**passes** PDG 2024 at `α = 0.05`, beating `StructurelessBaseline 6 0`),
  while **failing** the separate labeled CDF II 2022 sensitivity check (`χ² ≈ 58 > 3.84`, disjoint
  across the entire `±2.5σ` physical domain).
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
/-! ## 1. Shared Analytic `Real.log` and `χ²` Coordinate Bounds -/

/-- Polynomial `atanh` lower and upper bounds on `Real.log z` for `z ∈ [1, 3]`. -/
theorem log_bounds_of_Icc {z : ℝ} (h1 : 1 ≤ z) (h3 : z ≤ 3) :
    let u := (z - 1) / (z + 1)
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log z ∧
      Real.log z ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + (8 / 21) * u ^ 7 := by
  intro u
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu12 : u ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hz_eq : (1 + u) / (1 - u) = z := by
    have hzp : z + 1 ≠ 0 := by linarith
    have h1u : 1 - u = 2 / (z + 1) := by dsimp [u]; field_simp [hzp]; ring
    have h1p : 1 + u = 2 * z / (z + 1) := by dsimp [u]; field_simp [hzp]; ring
    rw [h1p, h1u]; field_simp [hzp]
  have hlog_eq : Real.log z = Real.log (1 + u) - Real.log (1 - u) := by
    rw [← hz_eq, Real.log_div (by linarith) (by linarith)]
  have hlogD : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) (1 / (1 + t) - (-1) / (1 - t)) t := fun t ht =>
    (by simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_add 1).log (by simp; linarith [ht.1]) :
      HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t).sub
    (by simpa [div_eq_mul_inv] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (by simp; linarith [ht.2]))
  have hpD : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)) (2 * (1 + t ^ 2 + t ^ 4)) t := fun t => by
    have h3' : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have h5' : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (t ^ 4) t := by
      simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 5 t).div_const (5 : ℝ)
    simpa using (((hasDerivAt_id t).add h3').add h5').const_mul (2 : ℝ)
  have hlo : 0 ≤ Real.log (1 + u) - Real.log (1 - u) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) := by
    let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
    have hf : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt f (1 / (1 + t) - (-1) / (1 - t) - 2 * (1 + t ^ 2 + t ^ 4)) t :=
      fun t ht => (hlogD t ht).sub (hpD t)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
        have ht' := interior_subset ht; rw [(hf t ht').deriv]
        have h1p : (0 : ℝ) < 1 + t := by linarith [ht'.1]
        have h1m : (0 : ℝ) < 1 - t := by linarith [ht'.2]
        rw [show 1 / (1 + t) - (-1) / (1 - t) - 2 * (1 + t ^ 2 + t ^ 4) =
          2 * t ^ 6 / ((1 + t) * (1 - t)) by field_simp [h1p.ne', h1m.ne']; ring]; positivity
    simpa [f] using hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu12⟩ hu0
  have hhi : 0 ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + (8 / 21) * u ^ 7 - (Real.log (1 + u) - Real.log (1 - u)) := by
    let g : ℝ → ℝ := fun x => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5) + (8 / 21) * x ^ 7 - (Real.log (1 + x) - Real.log (1 - x))
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (2 * (1 + t ^ 2 + t ^ 4) + (8 / 3) * t ^ 6 - (1 / (1 + t) - (-1) / (1 - t))) t := fun t ht => by
      have h7 : HasDerivAt (fun x : ℝ => (8 / 21 : ℝ) * x ^ 7) ((8 / 3 : ℝ) * t ^ 6) t := by
        have h := (hasDerivAt_pow 7 t).const_mul (8 / 21 : ℝ)
        have heq : (8 / 21 : ℝ) * ((7 : ℕ) * t ^ (7 - 1)) = (8 / 3 : ℝ) * t ^ 6 := by norm_num; ring
        rwa [heq] at h
      exact ((hpD t).add h7).sub (hlogD t ht)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
        have ht' := interior_subset ht; rw [(hg t ht').deriv]
        have h1p : (0 : ℝ) < 1 + t := by linarith [ht'.1]
        have h1m : (0 : ℝ) < 1 - t := by linarith [ht'.2]
        have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht'.1, ht'.2]
        rw [show 2 * (1 + t ^ 2 + t ^ 4) + (8 / 3) * t ^ 6 - (1 / (1 + t) - (-1) / (1 - t)) =
          t ^ 6 * (2 - 8 * t ^ 2) / (3 * (1 + t) * (1 - t)) by field_simp [h1p.ne', h1m.ne']; ring]
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    simpa [g] using hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu12⟩ hu0
  rw [hlog_eq]; exact ⟨by linarith, by linarith⟩

theorem log_div_pow2_bounds {x : ℝ} (hx : 0 < x) (k : ℕ)
    (h1 : 1 ≤ x / (2 : ℝ) ^ k) (h3 : x / (2 : ℝ) ^ k ≤ 3) :
    let u := (x / (2 : ℝ) ^ k - 1) / (x / (2 : ℝ) ^ k + 1)
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + (k : ℝ) * (6931471803 / 10 ^ 10) ≤ Real.log x ∧
      Real.log x ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5) + (8 / 21) * u ^ 7 + (k : ℝ) * (6931471808 / 10 ^ 10) := by
  intro u; have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog : Real.log x = Real.log (x / (2 : ℝ) ^ k) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_div hx.ne' h2k.ne', Real.log_pow]; ring
  have hb := log_bounds_of_Icc h1 h3; have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hl2 : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 ∧ Real.log 2 < 6931471808 / 10 ^ 10 :=
    ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  rw [hlog]; exact ⟨by nlinarith only [hb.1, hl2.1, hk], by nlinarith only [hb.2, hl2.2, hk]⟩

/-- Any point inside the `dof = 1, α = 0.05` `χ²` ellipsoid satisfies `|y j - μ j| ≤ 2 σ_tot j`. -/
theorem chi2Ellipsoid_coord_bound {n : ℕ} {D : TaggedMeasurement n} {y : Obs n} (j : Fin n)
    (hchi : y ∈ chi2Ellipsoid D.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) :
    |y j - (D.base.mean j : ℝ)| ≤ 2 * D.toMeasurementWithTh.sigma j := by
  have hrad : Real.sqrt (chi2CritOfDof 1 .alpha005 : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [chi2CritOfDof]⟩
  have hj := chi2Ellipsoid_subset_confBox D.toMeasurementWithTh (Real.sqrt_nonneg _) hchi j
  dsimp only at hj; exact hj.trans (by nlinarith only [hrad, D.toMeasurementWithTh.sigma_pos j])

/-- Rational upper bound on `D.toMeasurementWithTh.sigma j` from `σ_meas² + σ_th² ≤ b²`. -/
theorem sigma_coord_le_of_sq {n : ℕ} {D : TaggedMeasurement n} (j : Fin n) {b : ℝ} (hb : 0 ≤ b)
    (hsqb : (D.base.sigma j : ℝ) ^ 2 + (D.sigmaTh j : ℝ) ^ 2 ≤ b ^ 2) :
    D.toMeasurementWithTh.sigma j ≤ b := by
  have hsq := Measurement.sigma_withTheoryError_sq D.base.toMeasurement
    (fun k => (D.sigmaTh k : ℝ)) (fun k => by exact_mod_cast D.sigmaTh_nonneg k) j
  have hpos := D.toMeasurementWithTh.sigma_pos j
  change D.toMeasurementWithTh.sigma j ^ 2 = (D.base.sigma j : ℝ) ^ 2 + (D.sigmaTh j : ℝ) ^ 2 at hsq
  nlinarith only [hsq, hsqb, hpos, hb]

/-! ## 2. Encoded 2-Loop SM `M_W` Parametrization (Awramik et al. 2004, eq. 6 & Table 1) -/

/-- Steinhauser (1998) / PDG 2024 3-loop QED leptonic vacuum polarization `Δα_lep(M_Z) = 0.0314977`. -/
def pdg2024DeltaAlphaLep3Loop : ℚ := 314977 / 10000000

/-- Pre-registered 2-loop SM `M_W` theoretical uncertainty from Awramik et al. (2004): `±4 MeV`. -/
def awramikTheorySigmaGeV : ℚ := 4 / 1000

/-- **Computed / Encoded Numerical Layer:** Awramik, Czakon, Freitas, Weiglein (2004),
*Phys. Rev. D* **69**, 053006 (`hep-ph/0311148`, eq. 6 & Table 1) full 2-loop SM `M_W` formula
in GeV as a function of `(M_Z, m_t, m_H, Δα_had^{(5)}, α_s(M_Z))`. -/
noncomputable def awramikMW (M_Z m_t m_H dAlphaHad alphaS : ℝ) : ℝ :=
  let dH := Real.log (m_H / 100)
  let dh := (m_H / 100) ^ 2
  let dα := ((pdg2024DeltaAlphaLep3Loop : ℝ) + dAlphaHad) / (5907 / 100000) - 1
  let dt := (m_t / (1743 / 10)) ^ 2 - 1
  let dαs := alphaS / (119 / 1000) - 1
  let dZ := M_Z / (911875 / 10000) - 1
  803799 / 10000
    - (5429 / 100000) * dH
    - (8939 / 1000000) * dH ^ 2
    + (890 / 10000000) * dH ^ 4
    + (161 / 1000000) * (dh - 1)
    - (1070 / 1000) * dα
    + (5256 / 10000) * dt
    - (678 / 10000) * dt ^ 2
    - (179 / 100000) * dH * dt
    + (659 / 10000000) * dh * dt
    - (737 / 10000) * dαs
    + (1149 / 10) * dZ

noncomputable def awramikMWMap (x : Fin 5 → ℝ) : Obs 6 :=
  ![x 0, x 1, x 2, x 3, x 4, awramikMW (x 0) (x 1) (x 2) (x 3) (x 4)]

/-! ## 3. Provenance-Tagged Datasets (`PDG 2024` Primary vs `CDF II 2022` Sensitivity) -/

/-- PDG 2024 6-observable electroweak dataset `(M_Z, m_t, m_H, Δα_had^{(5)}, α_s(M_Z), M_W)`
with Awramik et al. (2004) pre-registered `σ_th(M_W) = 4 MeV` and explicit `modelInferred` tags
on `m_t`, `Δα_had^{(5)}`, and `α_s(M_Z)`. -/
def awramikPDG2024Dataset : TaggedMeasurement 6 where
  base := { mean := ![911876 / 10000, 17257 / 100, 12520 / 100, 2768 / 100000, 1180 / 10000, 803692 / 10000],
            sigma := ![21 / 10000, 29 / 100, 11 / 100, 7 / 100000, 9 / 10000, 133 / 10000],
            sigma_pos := by intro i; fin_cases i <;> norm_num }
  sigmaTh := ![0, 0, 0, 0, 0, awramikTheorySigmaGeV]
  sigmaTh_nonneg := by intro i; fin_cases i <;> norm_num [awramikTheorySigmaGeV]
  tags := ![.mzGeV, .mtGeV, .mhGeV, .deltaAlphaHad, .custom "alpha_s(M_Z)", .mwGeV]
  provenance :=
    ![.rawDirect "PDG 2024 LEP Z-lineshape M_Z",
      .modelInferred "LHC/Tevatron Monte Carlo template fit" "PDG 2024",
      .rawDirect "PDG 2024 ATLAS/CMS Higgs mass m_H",
      .modelInferred "e+e- -> hadrons dispersion + perturbative QCD above 2 GeV" "PDG 2024",
      .modelInferred "Standard Model perturbative QCD fit" "PDG 2024",
      .rawDirect "PDG 2024 W-mass world average M_W (excludes CDF II 2022)"]
  limits := []

/-- Separate labeled sensitivity dataset replacing only `M_W` by CDF II 2022 (`80.4335 ± 0.0094 GeV`). -/
def awramikCDF2022SensitivityDataset : TaggedMeasurement 6 :=
  { awramikPDG2024Dataset with
    base := { mean := ![911876 / 10000, 17257 / 100, 12520 / 100, 2768 / 100000, 1180 / 10000, 804335 / 10000],
              sigma := ![21 / 10000, 29 / 100, 11 / 100, 7 / 100000, 9 / 10000, 94 / 10000],
              sigma_pos := by intro i; fin_cases i <;> norm_num } }

/-- Under strict zero-model provenance, `awramikPDG2024Dataset` carries `modelInferred` inputs
(`m_t`, `Δα_had^{(5)}`, `α_s(M_Z)`), placing it in the full run rather than direct-readings-only. -/
theorem awramikPDG2024Dataset_hasModelInferred :
    awramikPDG2024Dataset.allDirectReadings = false ∧
      hasModelInferredInput awramikPDG2024Dataset = true :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def awramikPDGCentralInputs : Fin 5 → ℝ :=
  ![911876 / 10000, 17257 / 100, 12520 / 100, 2768 / 100000, 1180 / 10000]

/-- Open physical input domain covering `±2.5σ` around PDG 2024 `(M_Z, m_t, m_H, Δα_had, α_s)`. -/
def awramikPhysDomain : Set (Fin 5 → ℝ) :=
  {x | (91182 / 1000 : ℝ) < x 0 ∧ x 0 < 91193 / 1000} ∩
  {x | (1718 / 10 : ℝ) < x 1 ∧ x 1 < 1733 / 10} ∩
  {x | (1249 / 10 : ℝ) < x 2 ∧ x 2 < 1255 / 10} ∩
  {x | (2750 / 100000 : ℝ) < x 3 ∧ x 3 < 2786 / 100000} ∩
  {x | (1155 / 10000 : ℝ) < x 4 ∧ x 4 < 1205 / 10000}

private lemma awramikPhysDomain_isOpen : IsOpen awramikPhysDomain := by
  have hc : ∀ (i : Fin 5) (a b : ℝ), IsOpen {x : Fin 5 → ℝ | a < x i ∧ x i < b} := fun i a b =>
    (isOpen_lt continuous_const (continuous_apply i)).inter (isOpen_lt (continuous_apply i) continuous_const)
  exact ((((hc 0 _ _).inter (hc 1 _ _)).inter (hc 2 _ _)).inter (hc 3 _ _)).inter (hc 4 _ _)

private lemma awramikPDGCentral_mem_physDomain : awramikPDGCentralInputs ∈ awramikPhysDomain := by
  simp only [awramikPhysDomain, awramikPDGCentralInputs, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-! ## 4. Smoothness & Exact Output-Side Parameter Dimension (`paramsOn = 5 < 6`) -/

theorem awramikMWMap_differentiableOn : DifferentiableOn ℝ awramikMWMap awramikPhysDomain := by
  intro x hx
  have hx2 : 0 < x 2 := by linarith only [hx.1.1.2.1]
  have hd : ∀ i : Fin 5, DifferentiableAt ℝ (fun y : Fin 5 → ℝ => y i) x := fun i => (differentiable_apply i).differentiableAt
  have hc : ∀ r : ℝ, DifferentiableAt ℝ (fun _ : Fin 5 → ℝ => r) x := fun r => differentiableAt_const r
  have divC : ∀ {f : (Fin 5 → ℝ) → ℝ} (c : ℝ), DifferentiableAt ℝ f x → DifferentiableAt ℝ (fun y => f y / c) x :=
    fun c hf => by simpa [div_eq_mul_inv] using hf.mul_const c⁻¹
  have hdH : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => Real.log (y 2 / 100)) x :=
    (Real.differentiableAt_log (by positivity)).comp x (divC 100 (hd 2))
  have hdh : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => (y 2 / 100) ^ 2) x := (divC 100 (hd 2)).fun_pow 2
  have hdα : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => ((pdg2024DeltaAlphaLep3Loop : ℝ) + y 3) / (5907 / 100000) - 1) x :=
    (divC _ ((hc _).fun_add (hd 3))).sub_const (1 : ℝ)
  have hdt : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => (y 1 / (1743 / 10)) ^ 2 - 1) x :=
    ((divC _ (hd 1)).fun_pow 2).sub_const (1 : ℝ)
  have hdαs : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => y 4 / (119 / 1000) - 1) x := (divC _ (hd 4)).sub_const (1 : ℝ)
  have hdZ : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => y 0 / (911875 / 10000) - 1) x := (divC _ (hd 0)).sub_const (1 : ℝ)
  have hmw : DifferentiableAt ℝ (fun y : Fin 5 → ℝ => awramikMW (y 0) (y 1) (y 2) (y 3) (y 4)) x := by
    unfold awramikMW
    exact (((((((((((hc _).fun_sub (hdH.const_mul _)).fun_sub ((hdH.fun_pow 2).const_mul _)).fun_add
      ((hdH.fun_pow 4).const_mul _)).fun_add ((hdh.sub_const 1).const_mul _)).fun_sub
      (hdα.const_mul _)).fun_add (hdt.const_mul _)).fun_sub ((hdt.fun_pow 2).const_mul _)).fun_sub
      ((hdH.const_mul _).fun_mul hdt)).fun_add ((hdh.const_mul _).fun_mul hdt)).fun_sub
      (hdαs.const_mul _)).fun_add (hdZ.const_mul _)
  rw [differentiableWithinAt_pi]; intro i
  fin_cases i <;> first | exact (differentiable_apply _ x).differentiableWithinAt | exact hmw.differentiableWithinAt

/-- **Exact Output-Side Parameter Dimension (`5 < 6`, `1` Tested Prediction, `volume = 0`):**
the full 2-loop Awramik et al. (2004) map predicts `M_W` from 5 inputs (`StructurelessBaseline 6 0`
requires 6). -/
theorem awramikMW_params_and_volume :
    paramsOn id (awramikMWMap '' awramikPhysDomain) = 5 ∧
      testedPredictionsOn 6 0 id (awramikMWMap '' awramikPhysDomain) = 1 ∧
      volume (awramikMWMap '' awramikPhysDomain) = 0 ∧
      DifferentiableOn ℝ awramikMWMap awramikPhysDomain := by
  have hdiff := awramikMWMap_differentiableOn
  have hup : paramsOn id (awramikMWMap '' awramikPhysDomain) ≤ 5 := by
    unfold paramsOn; rw [Set.image_id]
    exact paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => awramikPhysDomain, fun _ => awramikMWMap,
      fun _ => hdiff, fun _ hy => Set.mem_iUnion.mpr ⟨(), hy⟩⟩
  have hproj : testedProj 5 1 '' (awramikMWMap '' awramikPhysDomain) = awramikPhysDomain := by
    ext z; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have heq : testedProj 5 1 (awramikMWMap x) = x := funext fun i => by fin_cases i <;> rfl
      rw [heq]; exact hx
    · intro hz; exact ⟨awramikMWMap z, ⟨z, hz, rfl⟩, funext fun i => by fin_cases i <;> rfl⟩
  have hlow : 5 ≤ paramsOn id (awramikMWMap '' awramikPhysDomain) :=
    calc 5 = paramDim awramikPhysDomain :=
          (paramDim_eq_of_mem_nhds (awramikPhysDomain_isOpen.mem_nhds awramikPDGCentral_mem_physDomain)).symm
      _ = paramDim (testedProj 5 1 '' (awramikMWMap '' awramikPhysDomain)) := by rw [hproj]
      _ ≤ paramsOn id (awramikMWMap '' awramikPhysDomain) := by
          simpa [paramsOn] using paramDim_image_le _ (testedProj_differentiable 5 1)
  have hp : paramsOn id (awramikMWMap '' awramikPhysDomain) = 5 := by omega
  have ht : testedParamsOn 6 0 id (awramikMWMap '' awramikPhysDomain) = 5 := by rw [testedParams_zero_eq]; exact hp
  exact ⟨hp, (futurePredictionsOn_eq_of_exact hp ht).1,
    volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id _ < 6 by omega)), hdiff⟩

/-! ## 5. PDG 2024 Verdict (`α = 0.05` PASS), CDF II 2022 Failure & Certified Pool -/

private lemma awramikMW_central_bounds :
    (80355 / 1000 : ℝ) ≤ awramikMW (911876 / 10000) (17257 / 100) (12520 / 100) (2768 / 100000) (1180 / 10000) ∧
      awramikMW (911876 / 10000) (17257 / 100) (12520 / 100) (2768 / 100000) (1180 / 10000) ≤ 80357 / 1000 := by
  have hlog := log_bounds_of_Icc (z := (313 / 250 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hlog
  set dH : ℝ := Real.log (313 / 250)
  have hdH : (22474 / 100000 : ℝ) ≤ dH ∧ dH ≤ 22475 / 100000 := ⟨by linarith only [hlog.1], by linarith only [hlog.2]⟩
  have hdH2 : (5050 / 100000 : ℝ) ≤ dH ^ 2 ∧ dH ^ 2 ≤ 5052 / 100000 := ⟨by nlinarith only [hdH.1], by nlinarith only [hdH.1, hdH.2]⟩
  have hdH4 : (25 / 10000 : ℝ) ≤ dH ^ 4 ∧ dH ^ 4 ≤ 26 / 10000 := ⟨by nlinarith only [hdH2.1], by nlinarith only [hdH2.1, hdH2.2]⟩
  have h313 : (12520 / 100 : ℝ) / 100 = 313 / 250 := by norm_num
  unfold awramikMW pdg2024DeltaAlphaLep3Loop; push_cast; rw [h313]
  change (80355 / 1000 : ℝ) ≤ 803799 / 10000 - (5429 / 100000) * dH - (8939 / 1000000) * dH ^ 2 +
    (890 / 10000000) * dH ^ 4 + (161 / 1000000) * ((313 / 250) ^ 2 - 1) -
    (1070 / 1000) * ((314977 / 10000000 + 2768 / 100000) / (5907 / 100000) - 1) +
    (5256 / 10000) * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) -
    (678 / 10000) * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) ^ 2 -
    (179 / 100000) * dH * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) +
    (659 / 10000000) * (313 / 250) ^ 2 * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) -
    (737 / 10000) * (1180 / 10000 / (119 / 1000) - 1) +
    (1149 / 10) * (911876 / 10000 / (911875 / 10000) - 1) ∧ _
  exact ⟨by linarith only [hdH.1, hdH.2, hdH2.1, hdH2.2, hdH4.1, hdH4.2],
         by linarith only [hdH.1, hdH.2, hdH2.1, hdH2.2, hdH4.1, hdH4.2]⟩

/-- **Pre-Registered 2-Loop SM `M_W` Verdict on PDG 2024 (`α = 0.05`, `computed / encoded`):**
at PDG 2024 central inputs with Awramik's cited `σ_th = 4 MeV`, `awramikMW ∈ [80.355, 80.357] GeV`
(actual `80.3557 GeV`), yielding `χ² ≤ 11/10 ≤ 3.84` (actual `χ² ≈ 0.94`) and **PASSING PDG 2024**. -/
theorem awramikMW_pdg2024_verdict :
    chi2 awramikPDG2024Dataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) ≤ (11 / 10 : ℚ) ∧
      (awramikMWMap '' awramikPhysDomain ∩
        chi2Ellipsoid awramikPDG2024Dataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)).Nonempty := by
  have hb := awramikMW_central_bounds
  have hchi : chi2 awramikPDG2024Dataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) ≤ (11 / 10 : ℚ) := by
    set mw : ℝ := awramikMW (911876 / 10000) (17257 / 100) (12520 / 100) (2768 / 100000) (1180 / 10000)
    have heq : chi2 awramikPDG2024Dataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) =
        (mw - (803692 / 10000 : ℝ)) ^ 2 / ((133 / 10000 : ℝ) ^ 2 + (4 / 1000 : ℝ) ^ 2) := by
      rw [TaggedMeasurement.toMeasurementWithTh, chi2_withTheoryError]
      simp only [Fin.sum_univ_six, awramikMWMap, awramikPDG2024Dataset, awramikTheorySigmaGeV,
        RatMeasurement.toMeasurement, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change _ + _ + _ + _ + _ + (mw - _) ^ 2 / _ = _
      simp only [awramikPDGCentralInputs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [heq, div_le_iff₀ (by norm_num)]; norm_num; nlinarith only [hb.1, hb.2]
  exact ⟨hchi, ⟨awramikMWMap awramikPDGCentralInputs,
    ⟨awramikPDGCentralInputs, awramikPDGCentral_mem_physDomain, rfl⟩,
    (mem_chi2Ellipsoid_thresholdRadius_iff _ _ _ _).mpr (hchi.trans (by norm_num [chi2CritOfDof]))⟩⟩

/-- **Separate Labeled Sensitivity Check (CDF II 2022 `M_W = 80.4335 ± 0.0094 GeV`):**
across the entire `±2.5σ` physical domain `awramikPhysDomain`, `awramikMW ≤ 80.380 GeV` (`≈ 80.356`
central), so `awramikMWMap '' awramikPhysDomain` is disjoint from the CDF II 2022 `α = 0.05`
ellipsoid (`χ² ≥ 50 > 3.84` at central inputs; actual `χ² ≈ 58.0`). -/
theorem awramikMW_cdf2022_sensitivity_fails :
    Disjoint (awramikMWMap '' awramikPhysDomain)
      (chi2Ellipsoid awramikCDF2022SensitivityDataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) ∧
    (50 : ℝ) ≤ chi2 awramikCDF2022SensitivityDataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) := by
  have hdisj : Disjoint (awramikMWMap '' awramikPhysDomain)
      (chi2Ellipsoid awramikCDF2022SensitivityDataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨_, ⟨x, hx, rfl⟩, hchi⟩
    obtain ⟨⟨⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ⟨h2l, h2u⟩⟩, ⟨h3l, _⟩⟩, ⟨h4l, _⟩⟩ := hx
    have hlogLo := (log_bounds_of_Icc (z := (1249 / 1000 : ℝ)) (by norm_num) (by norm_num)).1
    have hlogHi := (log_bounds_of_Icc (z := (251 / 200 : ℝ)) (by norm_num) (by norm_num)).2
    norm_num at hlogLo hlogHi
    set dH : ℝ := Real.log (x 2 / 100)
    have hle1 : Real.log (1249 / 1000) ≤ dH := Real.log_le_log (by norm_num) (by linarith only [h2l])
    have hle2 : dH ≤ Real.log (251 / 200) := Real.log_le_log (by linarith only [h2l]) (by linarith only [h2u])
    have hdH : (2223 / 10000 : ℝ) ≤ dH ∧ dH ≤ 2272 / 10000 :=
      ⟨by linarith only [hlogLo, hle1], by linarith only [hlogHi, hle2]⟩
    have hdH2_lo : (49 / 1000 : ℝ) ≤ dH ^ 2 := by nlinarith only [hdH.1]
    have hdH4_hi : dH ^ 4 ≤ 3 / 1000 := by
      have hdH2_hi : dH ^ 2 ≤ 52 / 1000 := by nlinarith only [hdH.1, hdH.2]
      nlinarith only [hdH2_lo, hdH2_hi]
    have hdh_hi : (x 2 / 100) ^ 2 ≤ 1576 / 1000 := by nlinarith only [h2l, h2u]
    have hdh_lo : (0 : ℝ) ≤ (x 2 / 100) ^ 2 := sq_nonneg _
    have hdt_lo : (-285 / 10000 : ℝ) ≤ (x 1 / (1743 / 10)) ^ 2 - 1 := by nlinarith only [h1l]
    have hdt_hi : (x 1 / (1743 / 10)) ^ 2 - 1 ≤ -114 / 10000 := by nlinarith only [h1l, h1u]
    have hdt2_nn : (0 : ℝ) ≤ ((x 1 / (1743 / 10)) ^ 2 - 1) ^ 2 := sq_nonneg _
    have hdHdt : (-65 / 10000 : ℝ) ≤ dH * ((x 1 / (1743 / 10)) ^ 2 - 1) := by nlinarith only [hdH.1, hdH.2, hdt_lo, hdt_hi]
    have hdhdt : (x 2 / 100) ^ 2 * ((x 1 / (1743 / 10)) ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdh_lo (by linarith only [hdt_hi])
    have hdα_lo : (-13 / 10000 : ℝ) ≤ ((pdg2024DeltaAlphaLep3Loop : ℝ) + x 3) / (5907 / 100000) - 1 := by
      unfold pdg2024DeltaAlphaLep3Loop; push_cast; linarith only [h3l]
    have hdαs_lo : (-295 / 10000 : ℝ) ≤ x 4 / (119 / 1000) - 1 := by linarith only [h4l]
    have hdZ_hi : x 0 / (911875 / 10000) - 1 ≤ 61 / 1000000 := by linarith only [h0u]
    have hmw_hi : awramikMW (x 0) (x 1) (x 2) (x 3) (x 4) ≤ 80380 / 1000 := by
      unfold awramikMW
      linarith only [hdH.1, hdH2_lo, hdH4_hi, hdh_hi, hdα_lo, hdt_hi, hdt2_nn, hdHdt, hdhdt, hdαs_lo, hdZ_hi]
    have h5 := chi2Ellipsoid_coord_bound 5 hchi
    have hsig5 : awramikCDF2022SensitivityDataset.toMeasurementWithTh.sigma 5 ≤ 103 / 10000 :=
      sigma_coord_le_of_sq 5 (by norm_num) (by simp [awramikCDF2022SensitivityDataset, awramikPDG2024Dataset, awramikTheorySigmaGeV]; norm_num)
    have hmean5 : (awramikCDF2022SensitivityDataset.base.mean 5 : ℝ) = 804335 / 10000 := by simp [awramikCDF2022SensitivityDataset]
    change |awramikMW (x 0) (x 1) (x 2) (x 3) (x 4) - (awramikCDF2022SensitivityDataset.base.mean 5 : ℝ)| ≤
      2 * awramikCDF2022SensitivityDataset.toMeasurementWithTh.sigma 5 at h5
    rw [hmean5, abs_le] at h5; linarith only [hmw_hi, hsig5, h5.1]
  have hchi50 : (50 : ℝ) ≤ chi2 awramikCDF2022SensitivityDataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) := by
    have hb := awramikMW_central_bounds
    set mw : ℝ := awramikMW (911876 / 10000) (17257 / 100) (12520 / 100) (2768 / 100000) (1180 / 10000)
    have heq : chi2 awramikCDF2022SensitivityDataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) =
        (mw - (804335 / 10000 : ℝ)) ^ 2 / ((94 / 10000 : ℝ) ^ 2 + (4 / 1000 : ℝ) ^ 2) := by
      rw [TaggedMeasurement.toMeasurementWithTh, chi2_withTheoryError]
      simp only [Fin.sum_univ_six, awramikMWMap, awramikCDF2022SensitivityDataset, awramikPDG2024Dataset,
        awramikTheorySigmaGeV, RatMeasurement.toMeasurement, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change _ + _ + _ + _ + _ + (mw - _) ^ 2 / _ = _
      simp only [awramikPDGCentralInputs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [heq, le_div_iff₀ (by norm_num)]; nlinarith only [hb.2]
  exact ⟨hdisj, hchi50⟩

/-- Certified full 2-loop SM electroweak pool on `awramikPDG2024Dataset` (`α = 0.05`,
`σ_th = 4 MeV`): the `computed / encoded` Awramik et al. (2004) 2-loop map beats
`StructurelessBaseline 6 0` (`5 < 6`, `dof = 1`, `χ² ≤ 1.1 ≤ 3.84`). -/
noncomputable def awramikElectroweakPool :
    List (CertifiedUnifiedCandidate 6 0 awramikPDG2024Dataset awramikPDG2024Dataset.toMeasurementWithTh .alpha005) :=
  [mkStructurelessCandidate 6 0 _ _ .alpha005 true,
   { summary := ⟨"Lie_EW_Awramik_2Loop_SM_Computed", true, 6, 0, 5, 5, true, true, true, true, some (11 / 10), none⟩,
     supportedTags := awramikPDG2024Dataset.measuredTags, outcomeSet := awramikMWMap '' awramikPhysDomain,
     limitEval := fun L => (L.bound : ℝ), usesChi2 := true, obs_eq := ⟨rfl, rfl⟩,
     paramDim_eq := awramikMW_params_and_volume.1,
     testedParamDim_eq := by rw [testedParams_zero_eq]; exact awramikMW_params_and_volume.1,
     covers_eq := by decide, limits_iff := by simp [awramikPDG2024Dataset],
     fits_iff := by
       simp only [↓reduceIte, true_iff, testedProj_zero_id, Set.image_id]
       exact awramikMW_pdg2024_verdict.2,
     chi2_sound := fun q hq => by
       simp only [Option.some.injEq] at hq; subst hq
       exact ⟨awramikMWMap awramikPDGCentralInputs,
         ⟨awramikPDGCentralInputs, awramikPDGCentral_mem_physDomain, rfl⟩,
         by simpa [testedProj_zero_id] using awramikMW_pdg2024_verdict.1,
         by norm_num [chi2CritOfDof, UnifiedCandidateSummary.testedDof]⟩ }]

end EverythingIsALie.Foundations.RGAndLikelihood