/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.RGAndLikelihood.AwramikTwoLoopMW

/-!
# Electroweak Sirlin `M_W` Forward Maps (Leading, 1-Loop Resummed, and 1-Loop + `O(α_s)` QCD)

First-principles `SU(2)_L` doublet-Higgs (`ρ_tree = 1`) electroweak Sirlin forward maps taking the
six measured inputs `(α(0)⁻¹, G_F, M_Z, m_t, m_H, Δα_had^{(5)}(M_Z))` (with charged lepton masses
`m_e, m_μ, m_τ` for 1-loop QED running) and predicting `M_W` on the output side (`paramsOn = 6 < 7`,
`testedPredictionsOn = 1`, `volume = 0` vs `StructurelessBaseline 7 0`):

- **Dataset provenance (`sirlinPDG2024Dataset`):** PDG 2024 W-mass world average
  (`80.3692 ± 0.0133 GeV`, excluding CDF II 2022) with Awramik et al. / PDG 2024 2-loop residual
  error `σ_2loop(M_W) = 0.006 GeV`. Both `m_t` (LHC/Tevatron Monte Carlo template fit) and
  `Δα_had^{(5)}(M_Z)` (`e⁺e⁻ → hadrons` dispersion + perturbative QCD above 2 GeV) are explicitly
  tagged `DataProvenance.modelInferred`, so `sirlinPDG2024Dataset.allDirectReadings = false`.
- **Leading `Δα + Δρ_top` (`sirlinLeadingMap`):** puts `Δα_lep`, `Δα_had`, and `Δρ_top` in the
  forward map (`M_W ≈ 80.501 GeV`; **fails** PDG 2024 at `α = 0.05`).
- **CHJ-Resummed 1-Loop + `O(α_s)` QCD (`sirlinOneLoopQCDMap`):** adds the computable
  Djouadi–Verzegnassi (1987) `O(α_s)` QCD correction `1 - (2/3)(1 + π²/3)(α_s(m_t)/π)` (`≈ 0.9017`
  at `α_s(m_t) = 0.108`) to `Δρ_top` inside the Consoli–Hollik–Jegerlehner (1989) resummed 1-loop
  Sirlin map. This computable shift moves `M_W` downward by `-48.6 MeV` from `80.362 GeV` to
  `80.313 GeV`, so **`sirlinOneLoopQCDMap` honestly FAILS PDG 2024 at `σ_2loop = 6 MeV`**
  (`χ² ≈ 14.7 > 3.84`, disjoint across the entire `±2.5σ` box). Thus the un-QCD 1-loop value
  `80.362 GeV` relied on partial cancellation between the omitted `-49 MeV` QCD top shift and
  omitted 2-loop EW / exact finite-`m_H` terms; its genuine truncation error is `~49 MeV`, not
  `6 MeV`. For the full 2-loop SM `M_W` prediction (`±4 MeV`), see `AwramikTwoLoopMW.lean`.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix

namespace EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
/-! ## 1. Elementary `Real.pi`, `Real.sqrt 2`, and `Real.log` Bounds -/

private lemma pi_bounds_d4 : (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < 31416 / 10000 :=
  ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩
private lemma sqrt2_bounds : (141421 / 100000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private lemma den8_bounds : (111653 / 1000 : ℝ) < 8 * Real.sqrt 2 * Real.pi ^ 2 ∧ 8 * Real.sqrt 2 * Real.pi ^ 2 < 111664 / 1000 := by
  have hpi := pi_bounds_d4; have hs2 := sqrt2_bounds
  have hpi2 : (98690 / 10000 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 98697 / 10000 := ⟨by nlinarith only [hpi.1], by nlinarith only [hpi.1, hpi.2]⟩
  exact ⟨by nlinarith only [hs2.1, hpi2.1], by nlinarith only [hs2.2, hpi2.2, hs2.1, hpi2.1]⟩

/-! ## 2. Provenance-Tagged PDG 2024 Electroweak Dataset -/

def pdg2024ElectronMassGeV : ℚ := 511 / 1000000
def pdg2024MuonMassGeV : ℚ := 105658 / 1000000
def pdg2024TauMassGeV : ℚ := 177686 / 100000
/-- PDG 2024 strong coupling run to `μ = m_t` (`α_s(m_t) ≈ 0.108` from `α_s(M_Z) = 0.1180`). -/
def pdg2024AlphaSMt : ℚ := 108 / 1000

/-- PDG 2024 7-observable electroweak dataset `(α(0)⁻¹, G_F, M_Z, m_t, m_H, Δα_had^{(5)}, M_W)`
with 2-loop residual error `σ_2loop(M_W) = 0.006 GeV`. Both `m_t` and `Δα_had^{(5)}` are tagged
`modelInferred` under strict zero-model provenance. -/
def sirlinPDG2024Dataset : TaggedMeasurement 7 where
  base := { mean := ![137035999 / 1000000, 11663788 / (10 ^ 12 : ℚ), 911876 / 10000,
                      17257 / 100, 12520 / 100, 2768 / 100000, 803692 / 10000],
            sigma := ![1 / 1000000, 1 / (10 ^ 11 : ℚ), 21 / 10000,
                       29 / 100, 11 / 100, 7 / 100000, 133 / 10000],
            sigma_pos := by intro i; fin_cases i <;> norm_num }
  sigmaTh := ![0, 0, 0, 0, 0, 0, 6 / 1000]
  sigmaTh_nonneg := by intro i; fin_cases i <;> norm_num
  tags := ![.alpha0Inv, .fermiGF, .mzGeV, .mtGeV, .mhGeV, .deltaAlphaHad, .mwGeV]
  provenance :=
    ![.rawDirect "CODATA / PDG 2024 α(0)⁻¹",
      .rawDirect "PDG 2024 muon-lifetime G_F",
      .rawDirect "PDG 2024 LEP Z-lineshape M_Z",
      .modelInferred "LHC/Tevatron Monte Carlo template fit" "PDG 2024",
      .rawDirect "PDG 2024 ATLAS/CMS Higgs mass m_H",
      .modelInferred "e+e- -> hadrons dispersion + perturbative QCD above 2 GeV" "PDG 2024",
      .rawDirect "PDG 2024 W-mass world average M_W (excludes CDF II 2022)"]
  limits := []

/-- Under strict zero-model provenance, `sirlinPDG2024Dataset` contains `modelInferred` inputs
(`m_t` and `Δα_had^{(5)}`) and is therefore excluded from the direct-readings-only run. -/
theorem sirlinPDG2024Dataset_hasModelInferred :
    sirlinPDG2024Dataset.allDirectReadings = false ∧
      hasModelInferredInput sirlinPDG2024Dataset = true :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def sirlinPDGCentralInputs : Fin 6 → ℝ :=
  ![137035999 / 1000000, 11663788 / (10 ^ 12 : ℝ), 911876 / 10000,
    17257 / 100, 12520 / 100, 2768 / 100000]

/-! ## 3. Analytic Sirlin Forward Maps & Djouadi–Verzegnassi `O(α_s)` QCD Top Correction -/

noncomputable def sirlinA0 (aInv gf : ℝ) : ℝ := Real.pi / (aInv * Real.sqrt 2 * gf)

noncomputable def sirlinDeltaAlphaLep (aInv mz : ℝ) : ℝ :=
  (Real.log (mz ^ 2 / (pdg2024ElectronMassGeV : ℝ) ^ 2) +
    Real.log (mz ^ 2 / (pdg2024MuonMassGeV : ℝ) ^ 2) +
    Real.log (mz ^ 2 / (pdg2024TauMassGeV : ℝ) ^ 2) - 5) / (3 * Real.pi * aInv)

noncomputable def sirlinDeltaRhoTop (gf mt : ℝ) : ℝ := 3 * gf * mt ^ 2 / (8 * Real.sqrt 2 * Real.pi ^ 2)

/-- Computable `O(α_s)` QCD radiative correction factor to `Δρ_top` (Djouadi–Verzegnassi 1987,
*Phys. Lett. B* **195**, 265): `1 - (2/3)(1 + π²/3)(α_s(m_t) / π) ≈ 0.9017` at `α_s(m_t) = 0.108`. -/
noncomputable def qcdTopFactor (alphaS : ℝ) : ℝ :=
  1 - (2 / 3) * (1 + Real.pi ^ 2 / 3) * (alphaS / Real.pi)

noncomputable def sirlinC0Sq (aInv gf mz dah : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * sirlinA0 aInv gf / (mz ^ 2 * (1 - (sirlinDeltaAlphaLep aInv mz + dah))))) / 2

noncomputable def sirlinLeadingMW (x : Fin 6 → ℝ) : ℝ :=
  let da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5
  let c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5)
  let dr := da - (c0 / (1 - c0)) * sirlinDeltaRhoTop (x 1) (x 3)
  x 2 * Real.sqrt ((1 + Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - dr)))) / 2)

/-- CHJ-resummed 1-loop Sirlin `M_W` with top-loop multiplier `qcdScale` (`1` = un-QCD 1-loop;
`qcdTopFactor (108 / 1000)` = 1-loop + Djouadi–Verzegnassi `O(α_s)` QCD). -/
noncomputable def sirlinResummedScaledMW (qcdScale : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5
  let c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5)
  let s0 := 1 - c0
  let drho := qcdScale * sirlinDeltaRhoTop (x 1) (x 3)
  let drBv := (6 + (7 - 4 * s0) / (2 * s0) * Real.log c0) / (4 * Real.pi * x 0 * s0)
  let drH := (11 * x 1 * x 2 ^ 2 * c0) / (24 * Real.sqrt 2 * Real.pi ^ 2) *
    (Real.log (x 4 ^ 2 / (x 2 ^ 2 * c0)) - 5 / 6)
  let denom := (1 - da) * (1 + (c0 / s0) * drho) - (drBv + drH)
  x 2 * Real.sqrt ((1 + Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denom))) / 2)

noncomputable def sirlinOneLoopResummedMW (x : Fin 6 → ℝ) : ℝ := sirlinResummedScaledMW 1 x
noncomputable def sirlinOneLoopQCDMW (x : Fin 6 → ℝ) : ℝ :=
  sirlinResummedScaledMW (qcdTopFactor (pdg2024AlphaSMt : ℝ)) x

noncomputable def sirlinLeadingMap (x : Fin 6 → ℝ) : Obs 7 := ![x 0, x 1, x 2, x 3, x 4, x 5, sirlinLeadingMW x]
noncomputable def sirlinOneLoopResummedMap (x : Fin 6 → ℝ) : Obs 7 := ![x 0, x 1, x 2, x 3, x 4, x 5, sirlinOneLoopResummedMW x]
noncomputable def sirlinOneLoopQCDMap (x : Fin 6 → ℝ) : Obs 7 := ![x 0, x 1, x 2, x 3, x 4, x 5, sirlinOneLoopQCDMW x]

/-- Open physical electroweak input domain covering `±2.5σ` around PDG 2024. -/
def sirlinPhysDomain : Set (Fin 6 → ℝ) :=
  {x | (13703599 / 100000 : ℝ) < x 0 ∧ x 0 < 13703601 / 100000} ∩
  {x | (116637 / (10 ^ 10 : ℝ)) < x 1 ∧ x 1 < 116639 / (10 ^ 10 : ℝ)} ∩
  {x | (91182 / 1000 : ℝ) < x 2 ∧ x 2 < 91193 / 1000} ∩
  {x | (1718 / 10 : ℝ) < x 3 ∧ x 3 < 1733 / 10} ∩
  {x | (1249 / 10 : ℝ) < x 4 ∧ x 4 < 1255 / 10} ∩
  {x | (2750 / 100000 : ℝ) < x 5 ∧ x 5 < 2786 / 100000}

private lemma sirlinPhysDomain_isOpen : IsOpen sirlinPhysDomain := by
  have hc : ∀ (i : Fin 6) (a b : ℝ), IsOpen {x : Fin 6 → ℝ | a < x i ∧ x i < b} := fun i a b =>
    (isOpen_lt continuous_const (continuous_apply i)).inter (isOpen_lt (continuous_apply i) continuous_const)
  exact (((((hc 0 _ _).inter (hc 1 _ _)).inter (hc 2 _ _)).inter (hc 3 _ _)).inter (hc 4 _ _)).inter (hc 5 _ _)

private lemma sirlinPDGCentral_mem_physDomain : sirlinPDGCentralInputs ∈ sirlinPhysDomain := by
  simp only [sirlinPhysDomain, sirlinPDGCentralInputs, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private lemma qcdTopFactor_pdg_bounds :
    (90167 / 100000 : ℝ) ≤ qcdTopFactor (pdg2024AlphaSMt : ℝ) ∧
      qcdTopFactor (pdg2024AlphaSMt : ℝ) ≤ 90169 / 100000 := by
  have hpi := pi_bounds_d4
  have hpi2 : (98690 / 10000 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 98697 / 10000 :=
    ⟨by nlinarith only [hpi.1], by nlinarith only [hpi.1, hpi.2]⟩
  have hrat : (108 / 1000 : ℝ) / (31416 / 10000 : ℝ) ≤ (pdg2024AlphaSMt : ℝ) / Real.pi ∧
      (pdg2024AlphaSMt : ℝ) / Real.pi ≤ (108 / 1000 : ℝ) / (31415 / 10000 : ℝ) := by
    unfold pdg2024AlphaSMt; push_cast
    exact ⟨div_le_div_of_nonneg_left (by norm_num) (by linarith only [hpi.1]) hpi.2.le,
           div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.1.le⟩
  unfold qcdTopFactor
  exact ⟨by nlinarith only [hpi2.2, hrat.2], by nlinarith only [hpi2.1, hrat.1]⟩

private lemma log_lepton_bounds_domain {mz : ℝ} (h2l : (91182 / 1000 : ℝ) < mz) (h2u : mz < 91193 / 1000) :
    (40580 / 1000 : ℝ) ≤ Real.log (mz ^ 2 / (pdg2024ElectronMassGeV : ℝ) ^ 2) +
      Real.log (mz ^ 2 / (pdg2024MuonMassGeV : ℝ) ^ 2) + Real.log (mz ^ 2 / (pdg2024TauMassGeV : ℝ) ^ 2) - 5 ∧
    Real.log (mz ^ 2 / (pdg2024ElectronMassGeV : ℝ) ^ 2) + Real.log (mz ^ 2 / (pdg2024MuonMassGeV : ℝ) ^ 2) +
      Real.log (mz ^ 2 / (pdg2024TauMassGeV : ℝ) ^ 2) - 5 ≤ 40583 / 1000 := by
  have he1 := (log_div_pow2_bounds (x := (91182 / 1000 : ℝ) ^ 2 / (511 / 1000000 : ℝ) ^ 2) (by positivity) 34 (by norm_num) (by norm_num)).1
  have he2 := (log_div_pow2_bounds (x := (91193 / 1000 : ℝ) ^ 2 / (511 / 1000000 : ℝ) ^ 2) (by positivity) 34 (by norm_num) (by norm_num)).2
  have hm1 := (log_div_pow2_bounds (x := (91182 / 1000 : ℝ) ^ 2 / (105658 / 1000000 : ℝ) ^ 2) (by positivity) 19 (by norm_num) (by norm_num)).1
  have hm2 := (log_div_pow2_bounds (x := (91193 / 1000 : ℝ) ^ 2 / (105658 / 1000000 : ℝ) ^ 2) (by positivity) 19 (by norm_num) (by norm_num)).2
  have ht1 := (log_div_pow2_bounds (x := (91182 / 1000 : ℝ) ^ 2 / (177686 / 100000 : ℝ) ^ 2) (by positivity) 11 (by norm_num) (by norm_num)).1
  have ht2 := (log_div_pow2_bounds (x := (91193 / 1000 : ℝ) ^ 2 / (177686 / 100000 : ℝ) ^ 2) (by positivity) 11 (by norm_num) (by norm_num)).2
  norm_num at he1 he2 hm1 hm2 ht1 ht2
  have hle : ∀ (m : ℝ), 0 < m →
      Real.log ((91182 / 1000 : ℝ) ^ 2 / m ^ 2) ≤ Real.log (mz ^ 2 / m ^ 2) ∧
      Real.log (mz ^ 2 / m ^ 2) ≤ Real.log ((91193 / 1000 : ℝ) ^ 2 / m ^ 2) := fun m hm =>
    ⟨Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith only [h2l]) (by positivity)),
     Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith only [h2l, h2u]) (by positivity))⟩
  have ce := hle (511 / 1000000) (by norm_num); have cm := hle (105658 / 1000000) (by norm_num)
  have ct := hle (177686 / 100000) (by norm_num)
  unfold pdg2024ElectronMassGeV pdg2024MuonMassGeV pdg2024TauMassGeV; push_cast
  exact ⟨by linarith only [he1, hm1, ht1, ce.1, cm.1, ct.1], by linarith only [he2, hm2, ht2, ce.2, cm.2, ct.2]⟩

private lemma sirlin_core_bounds {x : Fin 6 → ℝ} (hx : x ∈ sirlinPhysDomain) :
    let da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5
    let c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5)
    let drho := sirlinDeltaRhoTop (x 1) (x 3)
    ((138975 / 100 : ℝ) ≤ sirlinA0 (x 0) (x 1) ∧ sirlinA0 (x 0) (x 1) ≤ 138986 / 100) ∧
    ((31419 / 10 ^ 6 : ℝ) ≤ sirlinDeltaAlphaLep (x 0) (x 2) ∧ sirlinDeltaAlphaLep (x 0) (x 2) ≤ 31424 / 10 ^ 6) ∧
    ((58919 / 10 ^ 6 : ℝ) ≤ da ∧ da ≤ 59284 / 10 ^ 6) ∧
    (4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - da)) ≤ 71085 / 10 ^ 5) ∧
    ((76886 / 10 ^ 5 : ℝ) ≤ c0 ∧ c0 ≤ 76915 / 10 ^ 5) ∧
    ((9248 / 10 ^ 6 : ℝ) ≤ drho ∧ drho ≤ 9414 / 10 ^ 6) ∧
    (da - (c0 / (1 - c0)) * drho ≤ 28530 / 10 ^ 6) ∧
    (4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - (da - (c0 / (1 - c0)) * drho))) ≤ 68835 / 10 ^ 5) ∧
    ((80484 / 1000 : ℝ) ≤ sirlinLeadingMW x) := by
  obtain ⟨⟨⟨⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ⟨h2l, h2u⟩⟩, ⟨h3l, h3u⟩⟩, _⟩, ⟨h5l, h5u⟩⟩ := hx
  have hpi := pi_bounds_d4; have hs2 := sqrt2_bounds
  have hp0 : (1937975 / 10000 : ℝ) < x 0 * Real.sqrt 2 ∧ x 0 * Real.sqrt 2 < 1937995 / 10000 :=
    ⟨by nlinarith only [h0l, hs2.1], by nlinarith only [h0u, hs2.2, h0l, hs2.1]⟩
  have hA0 : (138975 / 100 : ℝ) ≤ sirlinA0 (x 0) (x 1) ∧ sirlinA0 (x 0) (x 1) ≤ 138986 / 100 :=
    ⟨by unfold sirlinA0; rw [le_div_iff₀ (by nlinarith only [hp0.1, h1l])]; nlinarith only [hpi.1, hp0.2, h1u, hp0.1, h1l],
     by unfold sirlinA0; rw [div_le_iff₀ (by nlinarith only [hp0.1, h1l])]; nlinarith only [hpi.2, hp0.1, h1l]⟩
  have hlog3 := log_lepton_bounds_domain h2l h2u
  have hpa : (129149 / 100 : ℝ) < 3 * Real.pi * x 0 ∧ 3 * Real.pi * x 0 < 129156 / 100 :=
    ⟨by nlinarith only [hpi.1, h0l], by nlinarith only [hpi.2, h0u, hpi.1, h0l]⟩
  have hdalep : (31419 / 10 ^ 6 : ℝ) ≤ sirlinDeltaAlphaLep (x 0) (x 2) ∧ sirlinDeltaAlphaLep (x 0) (x 2) ≤ 31424 / 10 ^ 6 :=
    ⟨by unfold sirlinDeltaAlphaLep; rw [le_div_iff₀ (by linarith only [hpa.1])]; nlinarith only [hlog3.1, hpa.2],
     by unfold sirlinDeltaAlphaLep; rw [div_le_iff₀ (by linarith only [hpa.1])]; nlinarith only [hlog3.2, hpa.1]⟩
  set da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5
  have hda : (58919 / 10 ^ 6 : ℝ) ≤ da ∧ da ≤ 59284 / 10 ^ 6 :=
    ⟨by linarith only [hdalep.1, h5l], by linarith only [hdalep.2, h5u]⟩
  have hmz2 : (831415 / 100 : ℝ) < x 2 ^ 2 ∧ x 2 ^ 2 < 831617 / 100 := ⟨by nlinarith only [h2l], by nlinarith only [h2l, h2u]⟩
  have hX0 : (71025 / 10 ^ 5 : ℝ) ≤ 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - da)) ∧
      4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - da)) ≤ 71085 / 10 ^ 5 :=
    ⟨by rw [le_div_iff₀ (by nlinarith only [hmz2.1, hda.2])]; nlinarith only [hA0.1, hmz2.2, hda.1],
     by rw [div_le_iff₀ (by nlinarith only [hmz2.1, hda.2])]; nlinarith only [hA0.2, hmz2.1, hda.2]⟩
  have hsq0 : (53772 / 10 ^ 5 : ℝ) ≤ Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - da))) ∧
      Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - da))) ≤ 53829 / 10 ^ 5 :=
    ⟨(Real.le_sqrt (by norm_num) (by linarith only [hX0.2])).mpr (by linarith only [hX0.2]),
     Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hX0.1]⟩⟩
  set c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5)
  have hc0 : (76886 / 10 ^ 5 : ℝ) ≤ c0 ∧ c0 ≤ 76915 / 10 ^ 5 :=
    ⟨by dsimp [c0, sirlinC0Sq]; linarith only [hsq0.1], by dsimp [c0, sirlinC0Sq]; linarith only [hsq0.2]⟩
  have hden8 := den8_bounds
  have hmt2 : (29515 : ℝ) < x 3 ^ 2 ∧ x 3 ^ 2 < 30033 := ⟨by nlinarith only [h3l], by nlinarith only [h3l, h3u]⟩
  set drho := sirlinDeltaRhoTop (x 1) (x 3)
  have hdrho : (9248 / 10 ^ 6 : ℝ) ≤ drho ∧ drho ≤ 9414 / 10 ^ 6 := by
    have hnum : (10327 / 10000 : ℝ) < 3 * x 1 * x 3 ^ 2 ∧ 3 * x 1 * x 3 ^ 2 < 10510 / 10000 :=
      ⟨by nlinarith only [h1l, hmt2.1], by nlinarith only [h1u, hmt2.2, h1l, hmt2.1]⟩
    exact ⟨by dsimp [drho, sirlinDeltaRhoTop]; rw [le_div_iff₀ (by linarith only [hden8.1])]; nlinarith only [hnum.1, hden8.2],
           by dsimp [drho, sirlinDeltaRhoTop]; rw [div_le_iff₀ (by linarith only [hden8.1])]; nlinarith only [hnum.2, hden8.1]⟩
  have hcs_lo : (3326 / 1000 : ℝ) ≤ c0 / (1 - c0) := by rw [le_div_iff₀ (by linarith only [hc0.2])]; linarith only [hc0.1]
  have hdrL_hi : da - (c0 / (1 - c0)) * drho ≤ 28530 / 10 ^ 6 := by nlinarith only [hda.2, hcs_lo, hdrho.1]
  have hXL_hi : 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - (da - (c0 / (1 - c0)) * drho))) ≤ 68835 / 10 ^ 5 := by
    rw [div_le_iff₀ (by nlinarith only [hmz2.1, hdrL_hi])]; nlinarith only [hA0.2, hmz2.1, hdrL_hi]
  have hmwL_lo : (80484 / 1000 : ℝ) ≤ sirlinLeadingMW x := by
    have hsq1 : (55825 / 10 ^ 5 : ℝ) ≤ Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - (da - (c0 / (1 - c0)) * drho)))) :=
      (Real.le_sqrt (by norm_num) (by linarith only [hXL_hi])).mpr (by linarith only [hXL_hi])
    have hsq2 : (88268 / 10 ^ 5 : ℝ) ≤ Real.sqrt ((1 + Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - (da - (c0 / (1 - c0)) * drho))))) / 2) :=
      (Real.le_sqrt (by norm_num) (by linarith only [hsq1])).mpr (by linarith only [hsq1])
    change (80484 / 1000 : ℝ) ≤ x 2 * _; nlinarith only [h2l, hsq2]
  exact ⟨hA0, hdalep, hda, hX0.2, hc0, hdrho, hdrL_hi, hXL_hi, hmwL_lo⟩

private lemma sirlin_resummed_and_qcd_bounds {x : Fin 6 → ℝ} (hx : x ∈ sirlinPhysDomain) :
    let da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5; let c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5); let s0 := 1 - c0
    let drho := sirlinDeltaRhoTop (x 1) (x 3)
    let drBv := (6 + (7 - 4 * s0) / (2 * s0) * Real.log c0) / (4 * Real.pi * x 0 * s0)
    let drH := (11 * x 1 * x 2 ^ 2 * c0) / (24 * Real.sqrt 2 * Real.pi ^ 2) * (Real.log (x 4 ^ 2 / (x 2 ^ 2 * c0)) - 5 / 6)
    let denom1 := (1 - da) * (1 + (c0 / s0) * (1 * drho)) - (drBv + drH)
    let denomQ := (1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) - (drBv + drH)
    ((3326 / 1000 : ℝ) ≤ c0 / s0 ∧ c0 / s0 ≤ 3332 / 1000) ∧ ((6355 / 10 ^ 6 : ℝ) ≤ drBv ∧ drBv ≤ 6445 / 10 ^ 6) ∧
    ((130 / 10 ^ 6 : ℝ) ≤ drH ∧ drH ≤ 190 / 10 ^ 6) ∧
    (0 < denom1 ∧ 0 < 1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denom1)) ∧
    (0 < denomQ ∧ 0 < 1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denomQ) ∧ sirlinOneLoopQCDMW x ≤ x 2 * (88089 / 10 ^ 5 : ℝ)) := by
  have ⟨hA0, _, hda, _, hc0, hdrho, _, _, _⟩ := sirlin_core_bounds hx
  obtain ⟨⟨⟨⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ⟨h2l, h2u⟩⟩, _⟩, ⟨h4l, h4u⟩⟩, _⟩ := hx
  have hpi := pi_bounds_d4; have hden8 := den8_bounds; have hfq := qcdTopFactor_pdg_bounds
  set da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5
  set c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5); set s0 := 1 - c0; set drho := sirlinDeltaRhoTop (x 1) (x 3)
  have hs0 : (23085 / 10 ^ 5 : ℝ) ≤ s0 ∧ s0 ≤ 23114 / 10 ^ 5 := ⟨by linarith only [hc0.2], by linarith only [hc0.1]⟩
  have hmz2 : (831415 / 100 : ℝ) < x 2 ^ 2 ∧ x 2 ^ 2 < 831617 / 100 := ⟨by nlinarith only [h2l], by nlinarith only [h2l, h2u]⟩
  have hcs : (3326 / 1000 : ℝ) ≤ c0 / s0 ∧ c0 / s0 ≤ 3332 / 1000 :=
    ⟨by rw [le_div_iff₀ (by linarith only [hs0.1])]; linarith only [hc0.1, hs0.2],
     by rw [div_le_iff₀ (by linarith only [hs0.1])]; linarith only [hc0.2, hs0.1]⟩
  have hlogc : (-2629 / 10000 : ℝ) ≤ Real.log c0 ∧ Real.log c0 ≤ -2624 / 10000 := by
    constructor
    · have h1 := Real.log_le_log (inv_pos.mpr (by linarith only [hc0.1]))
        (by rw [inv_le_iff_one_le_mul₀ (by linarith only [hc0.1])]; linarith only [hc0.1] : c0⁻¹ ≤ (10 ^ 5 : ℝ) / 76886)
      have hb := (log_bounds_of_Icc (z := (10 ^ 5 : ℝ) / 76886) (by norm_num) (by norm_num)).2
      rw [Real.log_inv] at h1; norm_num at hb; linarith only [h1, hb]
    · have h1 := Real.log_le_log (by norm_num)
        (by rw [inv_eq_one_div, le_div_iff₀ (by linarith only [hc0.1])]; linarith only [hc0.2] : (10 ^ 5 : ℝ) / 76915 ≤ c0⁻¹)
      have hb := (log_bounds_of_Icc (z := (10 ^ 5 : ℝ) / 76915) (by norm_num) (by norm_num)).1
      rw [Real.log_inv] at h1; norm_num at hb; linarith only [h1, hb]
  have hfac : (1313 / 100 : ℝ) ≤ (7 - 4 * s0) / (2 * s0) ∧ (7 - 4 * s0) / (2 * s0) ≤ 1319 / 100 :=
    ⟨by rw [le_div_iff₀ (by linarith only [hs0.1])]; linarith only [hs0.2],
     by rw [div_le_iff₀ (by linarith only [hs0.1])]; linarith only [hs0.1]⟩
  have hdenBv : (39748 / 100 : ℝ) < 4 * Real.pi * x 0 * s0 ∧ 4 * Real.pi * x 0 * s0 < 39812 / 100 := by
    have hp4 : (172198 / 100 : ℝ) < 4 * Real.pi * x 0 ∧ 4 * Real.pi * x 0 < 172208 / 100 :=
      ⟨by nlinarith only [hpi.1, h0l], by nlinarith only [hpi.2, h0u, hpi.1, h0l]⟩
    exact ⟨by nlinarith only [hp4.1, hs0.1], by nlinarith only [hp4.2, hs0.2, hp4.1, hs0.1]⟩
  set drBv := (6 + (7 - 4 * s0) / (2 * s0) * Real.log c0) / (4 * Real.pi * x 0 * s0)
  have hbv : (6355 / 10 ^ 6 : ℝ) ≤ drBv ∧ drBv ≤ 6445 / 10 ^ 6 :=
    ⟨by dsimp [drBv]; rw [le_div_iff₀ (by linarith only [hdenBv.1])]; nlinarith only [hfac.1, hfac.2, hlogc.1, hlogc.2, hdenBv.2],
     by dsimp [drBv]; rw [div_le_iff₀ (by linarith only [hdenBv.1])]; nlinarith only [hfac.1, hfac.2, hlogc.1, hlogc.2, hdenBv.1]⟩
  have hmzc : (6392 : ℝ) < x 2 ^ 2 * c0 ∧ x 2 ^ 2 * c0 < 6397 :=
    ⟨by nlinarith only [hmz2.1, hc0.1], by nlinarith only [hmz2.2, hc0.2, hmz2.1, hc0.1]⟩
  have hlogH : (887 / 1000 : ℝ) ≤ Real.log (x 4 ^ 2 / (x 2 ^ 2 * c0)) ∧ Real.log (x 4 ^ 2 / (x 2 ^ 2 * c0)) ≤ 908 / 1000 := by
    constructor
    · have h1 := Real.log_le_log (by norm_num)
        (by rw [le_div_iff₀ (by linarith only [hmzc.1])]; nlinarith only [h4l, hmzc.2] : (243 / 100 : ℝ) ≤ x 4 ^ 2 / (x 2 ^ 2 * c0))
      have hb := (log_bounds_of_Icc (z := (243 / 100 : ℝ)) (by norm_num) (by norm_num)).1; norm_num at hb; linarith only [h1, hb]
    · have h1 := Real.log_le_log (div_pos (by nlinarith only [h4l]) (by linarith only [hmzc.1]))
        (by rw [div_le_iff₀ (by linarith only [hmzc.1])]; nlinarith only [h4l, h4u, hmzc.1] : x 4 ^ 2 / (x 2 ^ 2 * c0) ≤ 247 / 100)
      have hb := (log_bounds_of_Icc (z := (247 / 100 : ℝ)) (by norm_num) (by norm_num)).2; norm_num at hb; linarith only [h1, hb]
  set drH := (11 * x 1 * x 2 ^ 2 * c0) / (24 * Real.sqrt 2 * Real.pi ^ 2) * (Real.log (x 4 ^ 2 / (x 2 ^ 2 * c0)) - 5 / 6)
  have hH : (130 / 10 ^ 6 : ℝ) ≤ drH ∧ drH ≤ 190 / 10 ^ 6 := by
    have hnum : (8200 / 10000 : ℝ) < 11 * x 1 * x 2 ^ 2 * c0 ∧ 11 * x 1 * x 2 ^ 2 * c0 < 8209 / 10000 := by
      rw [show 11 * x 1 * x 2 ^ 2 * c0 = (11 * x 1) * (x 2 ^ 2 * c0) by ring]
      exact ⟨by nlinarith only [h1l, hmzc.1], by nlinarith only [h1u, hmzc.2, h1l, hmzc.1]⟩
    have hden24 : 24 * Real.sqrt 2 * Real.pi ^ 2 = 3 * (8 * Real.sqrt 2 * Real.pi ^ 2) := by ring
    have hpref : (244 / 10 ^ 5 : ℝ) ≤ (11 * x 1 * x 2 ^ 2 * c0) / (24 * Real.sqrt 2 * Real.pi ^ 2) ∧
        (11 * x 1 * x 2 ^ 2 * c0) / (24 * Real.sqrt 2 * Real.pi ^ 2) ≤ 246 / 10 ^ 5 :=
      ⟨by rw [le_div_iff₀ (by linarith only [hden24, hden8.1]), hden24]; nlinarith only [hnum.1, hden8.2],
       by rw [div_le_iff₀ (by linarith only [hden24, hden8.1]), hden24]; nlinarith only [hnum.2, hden8.1]⟩
    exact ⟨by dsimp [drH]; nlinarith only [hpref.1, hpref.2, hlogH.1, hlogH.2],
           by dsimp [drH]; nlinarith only [hpref.1, hpref.2, hlogH.1, hlogH.2]⟩
  set denom1 := (1 - da) * (1 + (c0 / s0) * (1 * drho)) - (drBv + drH)
  have hden1 : (96299 / 10 ^ 5 : ℝ) ≤ denom1 := by
    have hcr : (3075 / 10 ^ 5 : ℝ) ≤ (c0 / s0) * (1 * drho) := by nlinarith only [hcs.1, hdrho.1]
    have hprod : (96963 / 10 ^ 5 : ℝ) ≤ (1 - da) * (1 + (c0 / s0) * (1 * drho)) := by nlinarith only [hda.2, hcr]
    dsimp [denom1]; linarith only [hprod, hbv.2, hH.2]
  have hX1 : 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denom1) ≤ 69458 / 10 ^ 5 := by
    rw [div_le_iff₀ (by nlinarith only [hmz2.1, hden1])]; nlinarith only [hA0.2, hmz2.1, hden1]
  set denomQ := (1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) - (drBv + drH)
  have hdenQ : (96016 / 10 ^ 5 : ℝ) ≤ denomQ ∧ denomQ ≤ 96124 / 10 ^ 5 := by
    have hdq : (8338 / 10 ^ 6 : ℝ) ≤ qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho ∧
        qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho ≤ 8490 / 10 ^ 6 :=
      ⟨by nlinarith only [hfq.1, hdrho.1], by nlinarith only [hfq.2, hdrho.2, hfq.1, hdrho.1]⟩
    have hcrQ : (2773 / 10 ^ 5 : ℝ) ≤ (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho) ∧
        (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho) ≤ 2829 / 10 ^ 5 :=
      ⟨by nlinarith only [hcs.1, hdq.1], by nlinarith only [hcs.2, hdq.2, hcs.1, hdq.1]⟩
    have hprodQ : (96680 / 10 ^ 5 : ℝ) ≤ (1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) ∧
        (1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) ≤ 96772 / 10 ^ 5 :=
      ⟨by nlinarith only [hda.1, hda.2, hcrQ.1, hcrQ.2], by nlinarith only [hda.1, hda.2, hcrQ.1, hcrQ.2]⟩
    exact ⟨by dsimp [denomQ]; linarith only [hprodQ.1, hbv.2, hH.2], by dsimp [denomQ]; linarith only [hprodQ.2, hbv.1, hH.1]⟩
  have hXQ : (69541 / 10 ^ 5 : ℝ) ≤ 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denomQ) ∧
      4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denomQ) ≤ 69642 / 10 ^ 5 :=
    ⟨by rw [le_div_iff₀ (by nlinarith only [hmz2.1, hdenQ.1])]; nlinarith only [hA0.1, hmz2.2, hdenQ.2],
     by rw [div_le_iff₀ (by nlinarith only [hmz2.1, hdenQ.1])]; nlinarith only [hA0.2, hmz2.1, hdenQ.1]⟩
  have hsqQ : Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denomQ)) ≤ 55190 / 10 ^ 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hXQ.1]⟩
  have hcwQ : Real.sqrt ((1 + Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denomQ))) / 2) ≤ 88089 / 10 ^ 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hsqQ]⟩
  exact ⟨hcs, hbv, hH, ⟨by change 0 < denom1; linarith only [hden1], by linarith only [hX1]⟩,
    ⟨by change 0 < denomQ; linarith only [hdenQ.1], by linarith only [hXQ.2],
     by change x 2 * _ ≤ x 2 * _; nlinarith only [h2l, hcwQ]⟩⟩

/-! ## 4. Smoothness & Exact Output-Side Parameter Dimension (`paramsOn = 6 < 7`) -/

private lemma diffOn_obs7 (f : (Fin 6 → ℝ) → ℝ) (hf : ∀ x ∈ sirlinPhysDomain, DifferentiableAt ℝ f x) :
    DifferentiableOn ℝ (fun x : Fin 6 → ℝ => (![x 0, x 1, x 2, x 3, x 4, x 5, f x] : Obs 7)) sirlinPhysDomain := by
  intro x hx; rw [differentiableWithinAt_pi]; intro i
  fin_cases i <;> first | exact (differentiable_apply _ x).differentiableWithinAt | exact (hf x hx).differentiableWithinAt

private lemma diffAt_div {f g : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  simpa [div_eq_mul_inv] using hf.fun_mul ((differentiableAt_inv h0).comp x hg)

private lemma diffAt_sqrt {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) : DifferentiableAt ℝ (fun y => Real.sqrt (f y)) x :=
  (Real.hasDerivAt_sqrt h0).differentiableAt.comp x hf

private lemma sirlin_differentiableOn_physDomain :
    DifferentiableOn ℝ sirlinLeadingMap sirlinPhysDomain ∧
      DifferentiableOn ℝ sirlinOneLoopResummedMap sirlinPhysDomain ∧
      DifferentiableOn ℝ sirlinOneLoopQCDMap sirlinPhysDomain := by
  have hcore : ∀ x ∈ sirlinPhysDomain,
      DifferentiableAt ℝ sirlinLeadingMW x ∧ DifferentiableAt ℝ sirlinOneLoopResummedMW x ∧
      DifferentiableAt ℝ sirlinOneLoopQCDMW x := by
    intro x hx
    have ⟨_, _, hda, hX0, hc0, _, hdrL, hXL, _⟩ := sirlin_core_bounds hx
    have ⟨_, _, _, ⟨hden1, h1X1⟩, ⟨hdenQ, h1XQ, _⟩⟩ := sirlin_resummed_and_qcd_bounds hx
    obtain ⟨⟨⟨⟨⟨⟨h0l, _⟩, ⟨h1l, _⟩⟩, ⟨h2l, _⟩⟩, _⟩, ⟨h4l, _⟩⟩, _⟩ := hx
    have hx0 : 0 < x 0 := (by linarith only [h0l]); have hx1 : 0 < x 1 := (by linarith only [h1l])
    have hx2 : 0 < x 2 := (by linarith only [h2l]); have hx4 : 0 < x 4 := (by linarith only [h4l])
    have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); have hpip : 0 < Real.pi := Real.pi_pos
    have hc0p : 0 < sirlinC0Sq (x 0) (x 1) (x 2) (x 5) := by linarith only [hc0.1]
    have hs0p : 0 < 1 - sirlinC0Sq (x 0) (x 1) (x 2) (x 5) := by linarith only [hc0.2]
    have h1da : (0 : ℝ) < 1 - (sirlinDeltaAlphaLep (x 0) (x 2) + x 5) := by linarith only [hda.2]
    have h1X0 : (0 : ℝ) < 1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - (sirlinDeltaAlphaLep (x 0) (x 2) + x 5))) := by linarith only [hX0]
    have h1drL : (0 : ℝ) < 1 - (sirlinDeltaAlphaLep (x 0) (x 2) + x 5 - (sirlinC0Sq (x 0) (x 1) (x 2) (x 5) / (1 - sirlinC0Sq (x 0) (x 1) (x 2) (x 5))) * sirlinDeltaRhoTop (x 1) (x 3)) := by linarith only [hdrL]
    have h1XL : (0 : ℝ) < 1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * (1 - (sirlinDeltaAlphaLep (x 0) (x 2) + x 5 - (sirlinC0Sq (x 0) (x 1) (x 2) (x 5) / (1 - sirlinC0Sq (x 0) (x 1) (x 2) (x 5))) * sirlinDeltaRhoTop (x 1) (x 3)))) := by linarith only [hXL]
    have hd : ∀ i : Fin 6, DifferentiableAt ℝ (fun y : Fin 6 → ℝ => y i) x := fun i => (differentiable_apply i).differentiableAt
    have hc : ∀ r : ℝ, DifferentiableAt ℝ (fun _ : Fin 6 → ℝ => r) x := fun r => differentiableAt_const r
    have hA0 : DifferentiableAt ℝ (fun y => sirlinA0 (y 0) (y 1)) x := diffAt_div (hc Real.pi) (((hd 0).mul_const (Real.sqrt 2)).fun_mul (hd 1)) (by positivity)
    have hlogM : ∀ (m : ℚ), (0 : ℝ) < (m : ℝ) → DifferentiableAt ℝ (fun y : Fin 6 → ℝ => Real.log (y 2 ^ 2 / (m : ℝ) ^ 2)) x := fun m hm =>
      (Real.differentiableAt_log (by positivity)).comp x (diffAt_div ((hd 2).fun_pow 2) (hc ((m : ℝ) ^ 2)) (by positivity))
    have hdaD : DifferentiableAt ℝ (fun y => sirlinDeltaAlphaLep (y 0) (y 2) + y 5) x :=
      (diffAt_div ((((hlogM _ (by unfold pdg2024ElectronMassGeV; norm_num)).fun_add (hlogM _ (by unfold pdg2024MuonMassGeV; norm_num))).fun_add (hlogM _ (by unfold pdg2024TauMassGeV; norm_num))).sub_const 5) ((hd 0).const_mul (3 * Real.pi)) (by positivity)).fun_add (hd 5)
    have hc0D : DifferentiableAt ℝ (fun y => sirlinC0Sq (y 0) (y 1) (y 2) (y 5)) x :=
      diffAt_div ((diffAt_sqrt ((hc 1).fun_sub (diffAt_div (hA0.const_mul 4) (((hd 2).fun_pow 2).fun_mul ((hc 1).fun_sub hdaD)) (by positivity))) h1X0.ne').const_add 1) (hc 2) (by norm_num)
    have hs0D := (hc 1).fun_sub hc0D
    have hdrhoD : DifferentiableAt ℝ (fun y => sirlinDeltaRhoTop (y 1) (y 3)) x :=
      diffAt_div (((hd 1).const_mul 3).fun_mul ((hd 3).fun_pow 2)) (hc (8 * Real.sqrt 2 * Real.pi ^ 2)) (by positivity)
    have hcsD := diffAt_div hc0D hs0D hs0p.ne'
    have hLead : DifferentiableAt ℝ sirlinLeadingMW x :=
      (hd 2).fun_mul (diffAt_sqrt (diffAt_div ((diffAt_sqrt ((hc 1).fun_sub (diffAt_div (hA0.const_mul 4) (((hd 2).fun_pow 2).fun_mul ((hc 1).fun_sub (hdaD.fun_sub (hcsD.fun_mul hdrhoD)))) (by positivity))) h1XL.ne').const_add 1) (hc 2) (by norm_num)) (by positivity))
    have hbvD := diffAt_div (((diffAt_div ((hc 7).fun_sub (hs0D.const_mul 4)) (hs0D.const_mul 2) (by positivity)).fun_mul ((Real.differentiableAt_log hc0p.ne').comp x hc0D)).const_add 6) (((hd 0).const_mul (4 * Real.pi)).fun_mul hs0D) (by positivity)
    have hHD := (diffAt_div ((((hd 1).const_mul 11).fun_mul ((hd 2).fun_pow 2)).fun_mul hc0D) (hc (24 * Real.sqrt 2 * Real.pi ^ 2)) (by positivity)).fun_mul (((Real.differentiableAt_log (by positivity)).comp x (diffAt_div ((hd 4).fun_pow 2) (((hd 2).fun_pow 2).fun_mul hc0D) (by positivity))).sub_const (5 / 6))
    have hScaled : ∀ (q : ℝ),
        let da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5; let c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5); let s0 := 1 - c0
        let drBv := (6 + (7 - 4 * s0) / (2 * s0) * Real.log c0) / (4 * Real.pi * x 0 * s0)
        let drH := (11 * x 1 * x 2 ^ 2 * c0) / (24 * Real.sqrt 2 * Real.pi ^ 2) * (Real.log (x 4 ^ 2 / (x 2 ^ 2 * c0)) - 5 / 6)
        let denom := (1 - da) * (1 + (c0 / s0) * (q * sirlinDeltaRhoTop (x 1) (x 3))) - (drBv + drH)
        0 < denom → 0 < 1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * denom) →
        DifferentiableAt ℝ (sirlinResummedScaledMW q) x := fun q hdp h1p =>
      (hd 2).fun_mul (diffAt_sqrt (diffAt_div ((diffAt_sqrt ((hc 1).fun_sub (diffAt_div (hA0.const_mul 4) (((hd 2).fun_pow 2).fun_mul ((((hc 1).fun_sub hdaD).fun_mul ((hcsD.fun_mul (hdrhoD.const_mul q)).const_add 1)).fun_sub (hbvD.fun_add hHD))) (by positivity))) h1p.ne').const_add 1) (hc 2) (by norm_num)) (by positivity))
    exact ⟨hLead, hScaled 1 hden1 h1X1, hScaled (qcdTopFactor (pdg2024AlphaSMt : ℝ)) hdenQ h1XQ⟩
  exact ⟨diffOn_obs7 sirlinLeadingMW (fun x hx => (hcore x hx).1),
         diffOn_obs7 sirlinOneLoopResummedMW (fun x hx => (hcore x hx).2.1),
         diffOn_obs7 sirlinOneLoopQCDMW (fun x hx => (hcore x hx).2.2)⟩

private lemma sirlin_params_six_aux (F : (Fin 6 → ℝ) → Obs 7)
    (hcoord : ∀ x (i : Fin 6), F x (Fin.castAdd 1 i) = x i) (hdiff : DifferentiableOn ℝ F sirlinPhysDomain) :
    paramsOn id (F '' sirlinPhysDomain) = 6 ∧ testedPredictionsOn 7 0 id (F '' sirlinPhysDomain) = 1 ∧
      volume (F '' sirlinPhysDomain) = 0 := by
  have hup : paramsOn id (F '' sirlinPhysDomain) ≤ 6 := by
    unfold paramsOn; rw [Set.image_id]
    exact paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => sirlinPhysDomain, fun _ => F,
      fun _ => hdiff, fun _ hy => Set.mem_iUnion.mpr ⟨(), hy⟩⟩
  have hproj : testedProj 6 1 '' (F '' sirlinPhysDomain) = sirlinPhysDomain := by
    ext z; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; have heq : testedProj 6 1 (F x) = x := funext fun i => hcoord x i; rw [heq]; exact hx
    · intro hz; exact ⟨F z, ⟨z, hz, rfl⟩, funext fun i => hcoord z i⟩
  have hlow : 6 ≤ paramsOn id (F '' sirlinPhysDomain) :=
    calc 6 = paramDim sirlinPhysDomain := (paramDim_eq_of_mem_nhds (sirlinPhysDomain_isOpen.mem_nhds sirlinPDGCentral_mem_physDomain)).symm
      _ = paramDim (testedProj 6 1 '' (F '' sirlinPhysDomain)) := by rw [hproj]
      _ ≤ paramsOn id (F '' sirlinPhysDomain) := by simpa [paramsOn] using paramDim_image_le _ (testedProj_differentiable 6 1)
  have hp : paramsOn id (F '' sirlinPhysDomain) = 6 := by omega
  have ht : testedParamsOn 7 0 id (F '' sirlinPhysDomain) = 6 := by rw [testedParams_zero_eq]; exact hp
  exact ⟨hp, (futurePredictionsOn_eq_of_exact hp ht).1, volume_eq_zero_of_paramDim_lt (by simpa [paramsOn] using (show paramsOn id _ < 7 by omega))⟩

/-- **Exact Output-Side Parameter Dimension (`6 < 7`, `1` Tested Prediction, `volume = 0`):**
all three Sirlin forward maps (`Leading`, `OneLoopResummed`, `OneLoopQCD`) predict `M_W` from the
6 inputs (`StructurelessBaseline 7 0` requires 7). -/
theorem sirlin_params_and_volume :
    (paramsOn id (sirlinLeadingMap '' sirlinPhysDomain) = 6 ∧
      testedPredictionsOn 7 0 id (sirlinLeadingMap '' sirlinPhysDomain) = 1 ∧ volume (sirlinLeadingMap '' sirlinPhysDomain) = 0) ∧
    (paramsOn id (sirlinOneLoopResummedMap '' sirlinPhysDomain) = 6 ∧
      testedPredictionsOn 7 0 id (sirlinOneLoopResummedMap '' sirlinPhysDomain) = 1 ∧ volume (sirlinOneLoopResummedMap '' sirlinPhysDomain) = 0) ∧
    (paramsOn id (sirlinOneLoopQCDMap '' sirlinPhysDomain) = 6 ∧
      testedPredictionsOn 7 0 id (sirlinOneLoopQCDMap '' sirlinPhysDomain) = 1 ∧ volume (sirlinOneLoopQCDMap '' sirlinPhysDomain) = 0) :=
  ⟨sirlin_params_six_aux sirlinLeadingMap (fun x i => by fin_cases i <;> rfl) sirlin_differentiableOn_physDomain.1,
   sirlin_params_six_aux sirlinOneLoopResummedMap (fun x i => by fin_cases i <;> rfl) sirlin_differentiableOn_physDomain.2.1,
   sirlin_params_six_aux sirlinOneLoopQCDMap (fun x i => by fin_cases i <;> rfl) sirlin_differentiableOn_physDomain.2.2⟩

/-! ## 5. Honest 1-Loop + `O(α_s)` QCD Failure at `σ_2loop = 6 MeV` & Certified Pool -/

/-- Tight central-point evaluation of `sirlinOneLoopResummedMW` (`≈ 80.362 GeV`) vs
`sirlinOneLoopQCDMW` (`≈ 80.313 GeV`), establishing the `-48.6 MeV` Djouadi–Verzegnassi shift. -/
private lemma sirlin_central_qcd_vs_noQCD_bounds :
    (80358 / 1000 : ℝ) ≤ sirlinOneLoopResummedMW sirlinPDGCentralInputs ∧
      sirlinOneLoopQCDMW sirlinPDGCentralInputs ≤ 80317 / 1000 := by
  have ⟨hA0, hdalep, _, _, _, _, _, _, _⟩ := sirlin_core_bounds sirlinPDGCentral_mem_physDomain
  have ⟨hcs, hbv, hH, _, ⟨hdenQ_pos, _, _⟩⟩ := sirlin_resummed_and_qcd_bounds sirlinPDGCentral_mem_physDomain
  have hden8 := den8_bounds; have hfq := qcdTopFactor_pdg_bounds
  set x := sirlinPDGCentralInputs
  have hx1 : x 1 = 11663788 / (10 ^ 12 : ℝ) := by simp [x, sirlinPDGCentralInputs]
  have hx2 : x 2 = 911876 / 10000 := by simp [x, sirlinPDGCentralInputs]
  have hx3 : x 3 = 17257 / 100 := by simp [x, sirlinPDGCentralInputs]
  have hx5 : x 5 = 2768 / 100000 := by simp [x, sirlinPDGCentralInputs]
  set da := sirlinDeltaAlphaLep (x 0) (x 2) + x 5
  have hda : (59099 / 10 ^ 6 : ℝ) ≤ da ∧ da ≤ 59104 / 10 ^ 6 := by
    change (59099 / 10 ^ 6 : ℝ) ≤ sirlinDeltaAlphaLep (x 0) (x 2) + x 5 ∧ sirlinDeltaAlphaLep (x 0) (x 2) + x 5 ≤ 59104 / 10 ^ 6
    rw [hx5]; exact ⟨by linarith only [hdalep.1], by linarith only [hdalep.2]⟩
  set drho := sirlinDeltaRhoTop (x 1) (x 3)
  have hdrho : (9331 / 10 ^ 6 : ℝ) ≤ drho ∧ drho ≤ 9334 / 10 ^ 6 := by
    have hnum : 3 * x 1 * x 3 ^ 2 = 3 * (11663788 / (10 ^ 12 : ℝ)) * (17257 / 100 : ℝ) ^ 2 := by rw [hx1, hx3]
    exact ⟨by dsimp [drho, sirlinDeltaRhoTop]; rw [le_div_iff₀ (by linarith only [hden8.1]), hnum]; nlinarith only [hden8.2],
           by dsimp [drho, sirlinDeltaRhoTop]; rw [div_le_iff₀ (by linarith only [hden8.1]), hnum]; nlinarith only [hden8.1]⟩
  have hmz2 : x 2 ^ 2 = (911876 / 10000 : ℝ) ^ 2 := by rw [hx2]
  set c0 := sirlinC0Sq (x 0) (x 1) (x 2) (x 5); set s0 := 1 - c0
  set drBv := (6 + (7 - 4 * s0) / (2 * s0) * Real.log c0) / (4 * Real.pi * x 0 * s0)
  set drH := (11 * x 1 * x 2 ^ 2 * c0) / (24 * Real.sqrt 2 * Real.pi ^ 2) * (Real.log (x 4 ^ 2 / (x 2 ^ 2 * c0)) - 5 / 6)
  have hden1_lo : (96345 / 10 ^ 5 : ℝ) ≤ (1 - da) * (1 + (c0 / s0) * (1 * drho)) - (drBv + drH) := by
    have hcr : (31034 / 10 ^ 6 : ℝ) ≤ (c0 / s0) * (1 * drho) := by nlinarith only [hcs.1, hdrho.1]
    have hprod : (97009 / 10 ^ 5 : ℝ) ≤ (1 - da) * (1 + (c0 / s0) * (1 * drho)) := by nlinarith only [hda.2, hcr]
    linarith only [hprod, hbv.2, hH.2]
  have hX1_hi : 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * ((1 - da) * (1 + (c0 / s0) * (1 * drho)) - (drBv + drH))) ≤ 69396 / 10 ^ 5 := by
    rw [div_le_iff₀ (by nlinarith only [hmz2, hden1_lo]), hmz2]; nlinarith only [hA0.2, hden1_lo]
  have hmw1_lo : (80358 / 1000 : ℝ) ≤ sirlinOneLoopResummedMW x := by
    have hsq1 : (55320 / 10 ^ 5 : ℝ) ≤ Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * ((1 - da) * (1 + (c0 / s0) * (1 * drho)) - (drBv + drH)))) :=
      (Real.le_sqrt (by norm_num) (by linarith only [hX1_hi])).mpr (by linarith only [hX1_hi])
    have hcw1 : (88124 / 10 ^ 5 : ℝ) ≤ Real.sqrt ((1 + Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * ((1 - da) * (1 + (c0 / s0) * (1 * drho)) - (drBv + drH))))) / 2) :=
      (Real.le_sqrt (by norm_num) (by linarith only [hsq1])).mpr (by linarith only [hsq1])
    change (80358 / 1000 : ℝ) ≤ x 2 * _; nlinarith only [hx2, hcw1]
  have hdenQ_hi : (1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) - (drBv + drH) ≤ 96082 / 10 ^ 5 := by
    have hdq : (0 : ℝ) ≤ qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho ∧ qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho ≤ 8417 / 10 ^ 6 :=
      ⟨by nlinarith only [hfq.1, hdrho.1], by nlinarith only [hfq.2, hdrho.2, hfq.1, hdrho.1]⟩
    have hcrQ : (0 : ℝ) ≤ (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho) ∧ (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho) ≤ 28046 / 10 ^ 6 :=
      ⟨by nlinarith only [hcs.1, hdq.1], by nlinarith only [hcs.2, hdq.2, hcs.1, hdq.1]⟩
    have hprodQ : (1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) ≤ 96730 / 10 ^ 5 := by
      nlinarith only [hda.1, hda.2, hcrQ.1, hcrQ.2]
    linarith only [hprodQ, hbv.1, hH.1]
  have hXQ_lo : (69579 / 10 ^ 5 : ℝ) ≤ 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * ((1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) - (drBv + drH))) := by
    rw [le_div_iff₀ (by nlinarith only [hmz2, hdenQ_pos]), hmz2]; nlinarith only [hA0.1, hdenQ_hi]
  have hmwQ_hi : sirlinOneLoopQCDMW x ≤ 80317 / 1000 := by
    have hsqQ : Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * ((1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) - (drBv + drH)))) ≤ 55156 / 10 ^ 5 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hXQ_lo]⟩
    have hcwQ : Real.sqrt ((1 + Real.sqrt (1 - 4 * sirlinA0 (x 0) (x 1) / (x 2 ^ 2 * ((1 - da) * (1 + (c0 / s0) * (qcdTopFactor (pdg2024AlphaSMt : ℝ) * drho)) - (drBv + drH))))) / 2) ≤ 880785 / 10 ^ 6 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hsqQ]⟩
    change x 2 * _ ≤ 80317 / 1000; nlinarith only [hx2, hcwQ]
  exact ⟨hmw1_lo, hmwQ_hi⟩

/-- **Honest 1-Loop + `O(α_s)` QCD Failure at `σ_2loop = 6 MeV` (`α = 0.05`):**
leading `Δα + Δρ_top` fails PDG 2024; adding the computable Djouadi–Verzegnassi `O(α_s)` QCD
correction shifts `M_W` downward by `≥ 42 MeV` (`≈ -48.6 MeV`, down to `≈ 80.313 GeV`, `χ² ≥ 12`,
actual `≈ 14.7 > 3.84`), making `sirlinOneLoopQCDMap '' sirlinPhysDomain` disjoint from PDG 2024
at `σ_2loop = 6 MeV` (proving the un-QCD 1-loop truncation error is `~49 MeV`, not `6 MeV`). -/
theorem sirlinOneLoopQCD_fails_at_2loop_sigma :
    Disjoint (sirlinLeadingMap '' sirlinPhysDomain)
      (chi2Ellipsoid sirlinPDG2024Dataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) ∧
    Disjoint (sirlinOneLoopQCDMap '' sirlinPhysDomain)
      (chi2Ellipsoid sirlinPDG2024Dataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) ∧
    (41 / 1000 : ℝ) ≤ sirlinOneLoopResummedMW sirlinPDGCentralInputs - sirlinOneLoopQCDMW sirlinPDGCentralInputs ∧
    (12 : ℝ) ≤ chi2 sirlinPDG2024Dataset.toMeasurementWithTh (sirlinOneLoopQCDMap sirlinPDGCentralInputs) := by
  have hsig6 : sirlinPDG2024Dataset.toMeasurementWithTh.sigma 6 ≤ 146 / 10000 :=
    sigma_coord_le_of_sq 6 (by norm_num) (by simp [sirlinPDG2024Dataset]; norm_num)
  have hmean6 : (sirlinPDG2024Dataset.base.mean 6 : ℝ) = 803692 / 10000 := by simp [sirlinPDG2024Dataset]
  have hfailLead : Disjoint (sirlinLeadingMap '' sirlinPhysDomain)
      (chi2Ellipsoid sirlinPDG2024Dataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨_, ⟨x, hx, rfl⟩, hchi⟩
    have hmw := (sirlin_core_bounds hx).2.2.2.2.2.2.2.2
    have h6 := chi2Ellipsoid_coord_bound 6 hchi
    change |sirlinLeadingMW x - (sirlinPDG2024Dataset.base.mean 6 : ℝ)| ≤ 2 * sirlinPDG2024Dataset.toMeasurementWithTh.sigma 6 at h6
    rw [hmean6, abs_le] at h6; linarith only [hmw, hsig6, h6.2]
  have hfailQCD : Disjoint (sirlinOneLoopQCDMap '' sirlinPhysDomain)
      (chi2Ellipsoid sirlinPDG2024Dataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005)) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨_, ⟨x, hx, rfl⟩, hchi⟩
    have hmw := (sirlin_resummed_and_qcd_bounds hx).2.2.2.2.2.2
    have h2u : x 2 < 91193 / 1000 := hx.1.1.1.2.2
    have h6 := chi2Ellipsoid_coord_bound 6 hchi
    change |sirlinOneLoopQCDMW x - (sirlinPDG2024Dataset.base.mean 6 : ℝ)| ≤ 2 * sirlinPDG2024Dataset.toMeasurementWithTh.sigma 6 at h6
    rw [hmean6, abs_le] at h6; nlinarith only [hmw, h2u, hsig6, h6.1]
  have ⟨hmw1_lo, hmwQ_hi⟩ := sirlin_central_qcd_vs_noQCD_bounds
  have hchiQ : (12 : ℝ) ≤ chi2 sirlinPDG2024Dataset.toMeasurementWithTh (sirlinOneLoopQCDMap sirlinPDGCentralInputs) := by
    set mw : ℝ := sirlinOneLoopQCDMW sirlinPDGCentralInputs
    have heq : chi2 sirlinPDG2024Dataset.toMeasurementWithTh (sirlinOneLoopQCDMap sirlinPDGCentralInputs) =
        (mw - (803692 / 10000 : ℝ)) ^ 2 / ((133 / 10000 : ℝ) ^ 2 + (6 / 1000 : ℝ) ^ 2) := by
      rw [TaggedMeasurement.toMeasurementWithTh, chi2_withTheoryError]
      simp only [Fin.sum_univ_seven, sirlinOneLoopQCDMap, sirlinPDG2024Dataset, RatMeasurement.toMeasurement,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change _ + _ + _ + _ + _ + _ + (mw - _) ^ 2 / _ = _
      simp only [sirlinPDGCentralInputs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [heq, le_div_iff₀ (by norm_num)]; nlinarith only [hmwQ_hi]
  exact ⟨hfailLead, hfailQCD, by linarith only [hmw1_lo, hmwQ_hi], hchiQ⟩

/-- Certified 1-loop Sirlin electroweak pool on `sirlinPDG2024Dataset` (`σ_2loop = 6 MeV`): once
the computable Djouadi–Verzegnassi `O(α_s)` QCD correction is included, NO 1-loop model passes at
`σ_2loop = 6 MeV` (`beatsStructureless = false`). For the passing 2-loop SM `M_W` prediction
(`±4 MeV`), see `awramikElectroweakPool` in `AwramikTwoLoopMW.lean`. -/
noncomputable def sirlinElectroweakPool :
    List (CertifiedUnifiedCandidate 7 0 sirlinPDG2024Dataset sirlinPDG2024Dataset.toMeasurementWithTh .alpha005) :=
  [mkStructurelessCandidate 7 0 _ _ .alpha005 true,
   { summary := ⟨"Lie_EW_Sirlin_Leading_AlphaRhoTop", true, 7, 0, 6, 6, true, true, true, false, none, none⟩,
     supportedTags := sirlinPDG2024Dataset.measuredTags, outcomeSet := sirlinLeadingMap '' sirlinPhysDomain,
     limitEval := fun L => (L.bound : ℝ), usesChi2 := true, obs_eq := ⟨rfl, rfl⟩,
     paramDim_eq := sirlin_params_and_volume.1.1,
     testedParamDim_eq := by rw [testedParams_zero_eq]; exact sirlin_params_and_volume.1.1,
     covers_eq := by decide, limits_iff := by simp [sirlinPDG2024Dataset],
     fits_iff := by
       simp only [↓reduceIte, Bool.false_eq_true, false_iff, testedProj_zero_id, Set.image_id]
       have h := sirlinOneLoopQCD_fails_at_2loop_sigma.1
       rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at h; exact h,
     chi2_sound := fun _ h => by cases h },
   { summary := ⟨"Lie_EW_Sirlin_1Loop_QCD", true, 7, 0, 6, 6, true, true, true, false, none, none⟩,
     supportedTags := sirlinPDG2024Dataset.measuredTags, outcomeSet := sirlinOneLoopQCDMap '' sirlinPhysDomain,
     limitEval := fun L => (L.bound : ℝ), usesChi2 := true, obs_eq := ⟨rfl, rfl⟩,
     paramDim_eq := sirlin_params_and_volume.2.2.1,
     testedParamDim_eq := by rw [testedParams_zero_eq]; exact sirlin_params_and_volume.2.2.1,
     covers_eq := by decide, limits_iff := by simp [sirlinPDG2024Dataset],
     fits_iff := by
       simp only [↓reduceIte, Bool.false_eq_true, false_iff, testedProj_zero_id, Set.image_id]
       have h := sirlinOneLoopQCD_fails_at_2loop_sigma.2.1
       rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at h; exact h,
     chi2_sound := fun _ h => by cases h }]

end EverythingIsALie.Foundations.RGAndLikelihood