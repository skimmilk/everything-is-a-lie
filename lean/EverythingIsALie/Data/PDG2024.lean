/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# PDG 2024 Particle-Physics Measurements

Explicit rational measurement intervals and benchmark values from the Particle Data Group
2024 *Review of Particle Physics* (S. Navas et al., *Phys. Rev. D* **110**, 030001 (2024))
and Daya Bay reactor-neutrino measurements.

## Contents
1. **Gauge couplings and electroweak parameters at `M_Z`:**
   `InPDG2024GaugeBox`, `InPDG2024GaugeBoxReal`, `PDG2024ElectroweakBox`,
   `InPDG2024MeasuredGaugeBox`, `PDG2024MeasuredGaugeBox`, `InPDGElectroweakBox`,
   and `InPDGBosonicBox`.
2. **Fermion masses and quark mixing:**
   `pdg2024TopMassGeV`, `pdg2024BottomMassGeV`, `InPDG2024QuarkMassRatioBox`,
   `InPDGChargedFermionMassBox`, `InPDGLeptonMassBox`, and `InPDGCKMBox`.
3. **Reactor mixing angle:** `InPDG2024Sin2Theta13Box`.
-/

namespace EverythingIsALie.Data

/-! ### 1. Gauge Couplings & Electroweak Parameters at `M_Z` -/

/-- Full PDG 2024 experimental inverse gauge-coupling uncertainty box at `M_Z`:
`α₃⁻¹ ∈ [8.35, 8.60]`, `α₂⁻¹ ∈ [29.55, 29.63]`, `α₁^{GUT -1} ∈ [58.97, 59.07]`. -/
def InPDG2024GaugeBox (a3Inv a2Inv a1GUTInv : ℚ) : Prop :=
  (835 / 100 ≤ a3Inv ∧ a3Inv ≤ 860 / 100) ∧
  (2955 / 100 ≤ a2Inv ∧ a2Inv ≤ 2963 / 100) ∧
  (5897 / 100 ≤ a1GUTInv ∧ a1GUTInv ≤ 5907 / 100)

/-- Non-vacuity witness: PDG 2024 central values `(8.47, 29.59, 59.02)` lie inside
`InPDG2024GaugeBox`. -/
theorem pdg2024_central_point_in_box :
    InPDG2024GaugeBox (847 / 100) (2959 / 100) (5902 / 100) := by
  unfold InPDG2024GaugeBox
  norm_num

/-- Real-valued PDG 2024 inverse-coupling box matching `InPDG2024GaugeBox`:
`α₁^{GUT -1} ∈ [58.97, 59.07]`, `α₂⁻¹ ∈ [29.55, 29.63]`, `α₃⁻¹ ∈ [8.35, 8.60]`. -/
def InPDG2024GaugeBoxReal (a : Fin 3 → ℝ) : Prop :=
  ((5897 / 100 : ℝ) ≤ a 0 ∧ a 0 ≤ 5907 / 100) ∧
  ((2955 / 100 : ℝ) ≤ a 1 ∧ a 1 ≤ 2963 / 100) ∧
  ((835 / 100 : ℝ) ≤ a 2 ∧ a 2 ≤ 860 / 100)

/-- PDG 2024 `M_Z` electroweak uncertainty box in `(α_em⁻¹, sin²θ_W, α_s)`:
`α_em⁻¹ ∈ [127.90, 127.96]`, `sin²θ_W ∈ [0.2311, 0.2315]`, `α_s ∈ [0.1165, 0.1195]`. -/
def PDG2024ElectroweakBox (alphaEmInv sin2ThetaW alphaS : ℚ) : Prop :=
  (12790 / 100 ≤ alphaEmInv ∧ alphaEmInv ≤ 12796 / 100) ∧
  (2311 / 10000 ≤ sin2ThetaW ∧ sin2ThetaW ≤ 2315 / 10000) ∧
  (1165 / 10000 ≤ alphaS ∧ alphaS ≤ 1195 / 10000)

/-- Non-vacuity witness: PDG 2024 central `(127.93, 0.23129, 0.1180)` lies inside
`PDG2024ElectroweakBox`. -/
theorem pdg2024_ew_central_in_box :
    PDG2024ElectroweakBox (12793 / 100) (23129 / 100000) (1180 / 10000) := by
  unfold PDG2024ElectroweakBox
  norm_num

/-- Closed PDG 2024 measured gauge-coupling box on `(α_em⁻¹, sin²θ_W, α_s⁻¹) : Fin 3 → ℝ`. -/
def InPDG2024MeasuredGaugeBox (y : Fin 3 → ℝ) : Prop :=
  ((12790 / 100 : ℝ) ≤ y 0 ∧ y 0 ≤ 12796 / 100) ∧
  ((2311 / 10000 : ℝ) ≤ y 1 ∧ y 1 ≤ 2315 / 10000) ∧
  ((835 / 100 : ℝ) ≤ y 2 ∧ y 2 ≤ 860 / 100)

/-- Open PDG 2024 measured gauge-coupling box on `(α_em⁻¹, sin²θ_W, α_s⁻¹) : Fin 3 → ℝ`. -/
def PDG2024MeasuredGaugeBox : Set (Fin 3 → ℝ) :=
  {y | (12790 / 100 : ℝ) < y 0 ∧ y 0 < 12796 / 100 ∧
       (2311 / 10000 : ℝ) < y 1 ∧ y 1 < 2315 / 10000 ∧
       (835 / 100 : ℝ) < y 2 ∧ y 2 < 860 / 100}

/-- PDG-compatible tree-level electroweak box for `(e², sin²θ_W, M_Z²/GeV², M_W²/GeV²)`. -/
def InPDGElectroweakBox (y : Fin 4 → ℝ) : Prop :=
  ((9 / 100 : ℝ) < y 0 ∧ y 0 < 10 / 100) ∧ ((22 / 100 : ℝ) < y 1 ∧ y 1 < 23 / 100) ∧
  ((8300 : ℝ) < y 2 ∧ y 2 < 8330) ∧ ((6450 : ℝ) < y 3 ∧ y 3 < 6475)

/-- PDG-compatible box for `(α_s, e², sin²θ_W, M_Z²/GeV², M_W²/GeV², v²/GeV², m_H²/GeV², λ_hhh)`. -/
def InPDGBosonicBox (y : Fin (7 + 1) → ℝ) : Prop :=
  ((117 / 1000 : ℝ) < y 0 ∧ y 0 < 120 / 1000) ∧ ((9 / 100 : ℝ) < y 1 ∧ y 1 < 10 / 100) ∧
  ((22 / 100 : ℝ) < y 2 ∧ y 2 < 23 / 100) ∧ ((8300 : ℝ) < y 3 ∧ y 3 < 8330) ∧
  ((6450 : ℝ) < y 4 ∧ y 4 < 6475) ∧ ((60500 : ℝ) < y 5 ∧ y 5 < 60700) ∧
  ((15500 : ℝ) < y 6 ∧ y 6 < 15800) ∧ ((12 / 100 : ℝ) < y 7 ∧ y 7 < 14 / 100)

/-! ### 2. Fermion Masses & Quark Mixing -/

/-- PDG 2024 top-quark mass (`172.57 GeV`). -/
def pdg2024TopMassGeV : ℚ := 17257 / 100

/-- PDG 2024 bottom-quark `MS̄` mass (`4.183 GeV`). -/
def pdg2024BottomMassGeV : ℚ := 4183 / 1000

/-- Conservative PDG 2024 `M_Z`-scale running quark mass-ratio box. -/
def InPDG2024QuarkMassRatioBox (mu mc mt md ms mb : ℝ) : Prop :=
  0 < mu ∧ mu < mc ∧ mc < mt ∧ 0 < md ∧ md < ms ∧ ms < mb ∧
  mu ≤ (3 / 1000 : ℝ) * mc ∧ (30 / 10000 : ℝ) * mt ≤ mc ∧ mc ≤ (45 / 10000 : ℝ) * mt ∧
  (4 / 100 : ℝ) * ms ≤ md ∧ md ≤ (6 / 100 : ℝ) * ms ∧
  (17 / 1000 : ℝ) * mb ≤ ms ∧ ms ≤ (25 / 1000 : ℝ) * mb

/-- Non-vacuity witness: PDG 2024 `M_Z`-scale running quark masses (GeV) inhabit the ratio box. -/
theorem pdg2024_mz_quark_masses_in_box :
    InPDG2024QuarkMassRatioBox (127 / 100000) (619 / 1000) (1717 / 10)
      (267 / 100000) (5316 / 100000) (2855 / 1000) := by
  unfold InPDG2024QuarkMassRatioBox
  norm_num

/-- PDG-compatible box for the 9 charged fermion squared masses `(t, b, τ, μ, c, s, d, u, e)`
in `GeV²`. -/
def InPDGChargedFermionMassBox (m2 : Fin 9 → ℝ) : Prop :=
  ((29500 : ℝ) < m2 0 ∧ m2 0 < 30000) ∧ ((17 : ℝ) < m2 1 ∧ m2 1 < 18) ∧
  ((31 / 10 : ℝ) < m2 2 ∧ m2 2 < 32 / 10) ∧
  ((11 / 1000 : ℝ) < m2 3 ∧ m2 3 < 12 / 1000) ∧ ((15 / 10 : ℝ) < m2 4 ∧ m2 4 < 17 / 10) ∧
  ((8 / 1000 : ℝ) < m2 5 ∧ m2 5 < 10 / 1000) ∧ ((2 / 100000 : ℝ) < m2 6 ∧ m2 6 < 25 / 1000000) ∧
  ((4 / 1000000 : ℝ) < m2 7 ∧ m2 7 < 6 / 1000000) ∧
  ((25 / 100000000 : ℝ) < m2 8 ∧ m2 8 < 27 / 100000000)

/-- PDG charged-lepton mass box `(m_e, m_μ, m_τ)` in MeV (squared coordinates on `Fin 3 → ℝ`). -/
def InPDGLeptonMassBox (y : Fin 3 → ℝ) : Prop :=
  (0 < y 0 ∧ y 0 < y 1 ∧ y 1 < y 2) ∧ ((50 / 100 : ℝ) < y 0 ^ 2 ∧ y 0 ^ 2 < 52 / 100) ∧
  ((105 : ℝ) < y 1 ^ 2 ∧ y 1 ^ 2 < 106) ∧ ((1776 : ℝ) < y 2 ^ 2 ∧ y 2 ^ 2 < 1778)

/-- PDG-compatible box for CKM moduli `(|V_ud|², |V_us|², |V_ub|², |V_cb|²)`. -/
def InPDGCKMBox (y : Fin (4 + 0) → ℝ) : Prop :=
  ((948 / 1000 : ℝ) < y 0 ∧ y 0 < 951 / 1000) ∧ ((50 / 1000 : ℝ) < y 1 ∧ y 1 < 52 / 1000) ∧
  ((12 / 1000000 : ℝ) < y 2 ∧ y 2 < 15 / 1000000) ∧ ((17 / 10000 : ℝ) < y 3 ∧ y 3 < 18 / 10000)

/-! ### 3. Reactor Neutrino Mixing Angle (`sin²θ₁₃`) -/

/-- PDG 2024 / Daya Bay empirical reactor mixing-angle window:
`sin²θ₁₃ ∈ [0.0213, 0.0227]` (`213/10000 ≤ sin²θ₁₃ ≤ 227/10000`). -/
def InPDG2024Sin2Theta13Box (s13Sq : ℝ) : Prop :=
  (213 / 10000 : ℝ) ≤ s13Sq ∧ s13Sq ≤ (227 / 10000 : ℝ)

end EverythingIsALie.Data
