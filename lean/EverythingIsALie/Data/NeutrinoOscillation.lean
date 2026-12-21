/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import EverythingIsALie.Data.ExperimentalBenchmarks

/-!
# Neutrino Oscillation & Cosmological Mass-Sum Datasets (NuFIT 6.0 / 5.3, DESI DR1 / DR2, Planck)

Explicit rational `3σ` normal-ordering neutrino oscillation intervals and cosmological mass-sum
bounds, formulated both at the complex Majorana mass-matrix level `(M, U, m₁², m₂², m₃²)` and in
physical observable coordinates `(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁) : Fin 9 → ℝ`.

## Primary Literature Provenance
- **NuFIT 6.0 (2024):** I. Esteban et al., *JHEP* **12** (2024) 216, `arXiv:2410.05380`, Table 1
  (Normal Ordering, `IC24` with Super-K atmospheric data and `IC19` without Super-K atmospheric data).
- **NuFIT 5.3 (2024):** Normal Ordering with Super-K atmospheric data.
- **DESI DR1 + CMB:** DESI Collaboration (`arXiv:2404.03002`, `Σm_ν < 0.072 eV` at 95% CL in ΛCDM).
- **DESI DR2 + CMB:** DESI Collaboration (`arXiv:2503.14744`, `Σm_ν < 0.0642 eV` at 95% CL in ΛCDM).
- **Planck 2018:** Planck Collaboration VI (`arXiv:1807.06209`, `Σm_ν < 0.120 eV` at 95% CL).
-/

namespace EverythingIsALie.Data

open Matrix

noncomputable section

/-! ### 1. Matrix-Level Oscillation & Cosmological Mass-Sum Predicates -/

/-- General normal-ordering oscillation-box + cosmological mass-sum compatibility predicate. -/
def MatchesOscillationBox (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ)
    (dm21Lo dm21Hi dm31Lo dm31Hi : ℚ) (s12Lo s12Hi s23Lo s23Hi s13Lo s13Hi sumHi : ℝ) : Prop :=
  M.transpose = M ∧ (U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1) ∧
  U.conjTranspose * (M * M.conjTranspose) * U = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] ∧
  (0 < m1sq ∧ m1sq < m2sq ∧ m2sq < m3sq) ∧
  (dm21Lo ≤ m2sq - m1sq ∧ m2sq - m1sq ≤ dm21Hi) ∧ (dm31Lo ≤ m3sq - m1sq ∧ m3sq - m1sq ≤ dm31Hi) ∧
  (s12Lo ≤ Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ≤ s12Hi) ∧
  (s23Lo ≤ Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ≤ s23Hi) ∧
  (s13Lo ≤ Complex.normSq (U 0 2) ∧ Complex.normSq (U 0 2) ≤ s13Hi) ∧
  Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < sumHi

/-- Exact cited **NuFIT 6.0 (JHEP 12 (2024) 216, arXiv:2410.05380, Table 1, NO, IC24 with SK-atm)**
+ DESI DR1 (`Σm_ν < 0.072 eV`). -/
def MatchesNuFIT60IC24DESI (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  MatchesOscillationBox M U m1sq m2sq m3sq
    (692 / 10000000) (805 / 10000000) (2463 / 1000000) (2606 / 1000000)
    (275 / 1000) (345 / 1000) (435 / 1000) (585 / 1000) (203 / 10000) (241 / 10000) (72 / 1000)

/-- Exact cited **NuFIT 6.0 (arXiv:2410.05380, Table 1, NO, IC19 w/o SK-atm)**
+ DESI DR1 (`Σm_ν < 0.072 eV`). -/
def MatchesNuFIT60IC19DESI (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  MatchesOscillationBox M U m1sq m2sq m3sq
    (692 / 10000000) (805 / 10000000) (2451 / 1000000) (2578 / 1000000)
    (275 / 1000) (345 / 1000) (430 / 1000) (596 / 1000) (203 / 10000) (2388 / 100000) (72 / 1000)

/-- Exact cited **NuFIT 5.3 (2024, NO, with SK-atm)** + DESI DR1 (`Σm_ν < 0.072 eV`). -/
def MatchesPDG2024NuFIT53DESI (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  MatchesOscillationBox M U m1sq m2sq m3sq
    (682 / 10000000) (803 / 10000000) (2428 / 1000000) (2597 / 1000000)
    (270 / 1000) (341 / 1000) (430 / 1000) (596 / 1000) (2029 / 100000) (2391 / 100000) (72 / 1000)

/-- Weakened normal-ordering oscillation + DESI DR1 envelope covering all three cited datasets
and `0 ≤ m1sq`. -/
def MatchesThreeZeroTestBox (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  M.transpose = M ∧ (U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1) ∧
  U.conjTranspose * (M * M.conjTranspose) * U = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] ∧
  (0 ≤ m1sq ∧ m1sq < m2sq ∧ m2sq < m3sq) ∧
  (m2sq - m1sq ≤ 805 / 10000000) ∧ (2428 / 1000000 ≤ m3sq - m1sq) ∧
  (270 / 1000 ≤ Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ≤ 345 / 1000) ∧
  (430 / 1000 ≤ Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ≤ 596 / 1000) ∧
  (2029 / 100000 ≤ Complex.normSq (U 0 2) ∧ Complex.normSq (U 0 2) ≤ 241 / 10000) ∧
  Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 72 / 1000

theorem matchesNuFIT60IC24DESI_imp_testBox {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) : MatchesThreeZeroTestBox M U m1sq m2sq m3sq := by
  rcases h with ⟨hS, hU, hD, ⟨h1, h12, h23⟩, ⟨_, h21⟩, ⟨h31, _⟩, ⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, hM⟩
  exact ⟨hS, hU, hD, ⟨le_of_lt h1, h12, h23⟩, h21, by linarith, ⟨by linarith, b⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, f⟩, hM⟩

theorem matchesNuFIT60IC19DESI_imp_testBox {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesNuFIT60IC19DESI M U m1sq m2sq m3sq) : MatchesThreeZeroTestBox M U m1sq m2sq m3sq := by
  rcases h with ⟨hS, hU, hD, ⟨h1, h12, h23⟩, ⟨_, h21⟩, ⟨h31, _⟩, ⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, hM⟩
  exact ⟨hS, hU, hD, ⟨le_of_lt h1, h12, h23⟩, h21, by linarith, ⟨by linarith, b⟩, ⟨c, d⟩, ⟨by linarith, by linarith⟩, hM⟩

theorem matchesPDG2024NuFIT53DESI_imp_testBox {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesPDG2024NuFIT53DESI M U m1sq m2sq m3sq) : MatchesThreeZeroTestBox M U m1sq m2sq m3sq := by
  rcases h with ⟨hS, hU, hD, ⟨h1, h12, h23⟩, ⟨_, h21⟩, ⟨h31, _⟩, ⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, hM⟩
  exact ⟨hS, hU, hD, ⟨le_of_lt h1, h12, h23⟩, by linarith, h31, ⟨a, by linarith⟩, ⟨c, d⟩, ⟨e, by linarith⟩, hM⟩

/-- Normal-ordering oscillation envelope covering NuFIT 6.0 (IC24 & IC19) and NuFIT 5.3 with
`0 ≤ m1sq` and no cosmological mass-sum assumption. -/
def MatchesNormalOrderingOscEnvelope (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  M.transpose = M ∧ (U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1) ∧
  U.conjTranspose * (M * M.conjTranspose) * U = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] ∧
  (0 ≤ m1sq ∧ m1sq < m2sq ∧ m2sq < m3sq) ∧
  (m2sq - m1sq ≤ 805 / 10000000) ∧ (2428 / 1000000 ≤ m3sq - m1sq) ∧
  (270 / 1000 ≤ Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ≤ 345 / 1000) ∧
  (430 / 1000 ≤ Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ≤ 596 / 1000) ∧
  (2029 / 100000 ≤ Complex.normSq (U 0 2) ∧ Complex.normSq (U 0 2) ≤ 241 / 10000)

/-- Unified normal-ordering falsification bundle covering `MatchesThreeZeroTestBox`,
NuFIT 6.0 (IC24 & IC19) + DESI, NuFIT 5.3 + DESI, and oscillation envelope + Planck `< 0.120 eV`. -/
def FalsifiedByAllNormalOrderingDatasets (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  ¬ MatchesThreeZeroTestBox M U m1sq m2sq m3sq ∧ ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq ∧
  ¬ MatchesNuFIT60IC19DESI M U m1sq m2sq m3sq ∧ ¬ MatchesPDG2024NuFIT53DESI M U m1sq m2sq m3sq ∧
  ¬ (MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧
      Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000)

theorem matchesThreeZeroTestBox_imp_oscEnvelope {M U : Matrix (Fin 3) (Fin 3) ℂ}
    {m1sq m2sq m3sq : ℚ} (h : MatchesThreeZeroTestBox M U m1sq m2sq m3sq) :
    MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧
    Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 72 / 1000 := by
  rcases h with ⟨hS, hU, hD, hOrd, h21, h31, h12, h23, h13, hSum⟩
  exact ⟨⟨hS, hU, hD, hOrd, h21, h31, h12, h23, h13⟩, hSum⟩

/-- Oscillation-only NuFIT 6.0 IC24 normal-ordering predicate (no cosmological `Σm_ν` bound). -/
def MatchesNuFIT60IC24OscOnly (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  M.transpose = M ∧ (U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1) ∧
  U.conjTranspose * (M * M.conjTranspose) * U = Matrix.diagonal ![(m1sq : ℂ), (m2sq : ℂ), (m3sq : ℂ)] ∧
  (0 ≤ m1sq ∧ m1sq < m2sq ∧ m2sq < m3sq) ∧
  (692 / 10000000 ≤ m2sq - m1sq ∧ m2sq - m1sq ≤ 805 / 10000000) ∧
  (2463 / 1000000 ≤ m3sq - m1sq ∧ m3sq - m1sq ≤ 2606 / 1000000) ∧
  (275 / 1000 ≤ Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 0 1) / (1 - Complex.normSq (U 0 2)) ≤ 345 / 1000) ∧
  (435 / 1000 ≤ Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ∧
    Complex.normSq (U 1 2) / (1 - Complex.normSq (U 0 2)) ≤ 585 / 1000) ∧
  (203 / 10000 ≤ Complex.normSq (U 0 2) ∧ Complex.normSq (U 0 2) ≤ 241 / 10000)

theorem matchesNuFIT60IC24DESI_imp_oscOnly {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) :
    MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq := by
  rcases h with ⟨hS, hU, hD, ⟨h1, h12, h23⟩, h21, h31, h12a, h23a, h13a, _⟩
  exact ⟨hS, hU, hD, ⟨le_of_lt h1, h12, h23⟩, h21, h31, h12a, h23a, h13a⟩

/-- **NuFIT 6.0 IC24 (NO, with SK-atm) + DESI DR2 + CMB ΛCDM (`Σm_ν < 0.0642 eV`):**
Oscillation box of `MatchesNuFIT60IC24DESI` tightened to the 2025 DESI DR2 + CMB ΛCDM bound. -/
def MatchesNuFIT60IC24DESIDR2 (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ) : Prop :=
  MatchesOscillationBox M U m1sq m2sq m3sq
    (692 / 10000000) (805 / 10000000) (2463 / 1000000) (2606 / 1000000)
    (275 / 1000) (345 / 1000) (435 / 1000) (585 / 1000) (203 / 10000) (241 / 10000)
    desiDR2MassSumBoundEv

/-! ### 2. Physical Observable-Coordinate Boxes (`Fin 9 → ℝ`) -/

/-- NuFIT 6.0 IC24 (normal ordering, with SK atmospheric data) `3σ` oscillation box on
`(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁) : Fin 9 → ℝ` without any cosmological `Σm_ν` bound. -/
def ClearsNuFIT60IC24OscPhys (y : Fin 9 → ℝ) : Prop :=
  (0 < y 0 ∧ y 0 < y 1 ∧ y 1 < y 2) ∧
  ((692 / 10000000 : ℝ) ≤ y 1 ^ 2 - y 0 ^ 2 ∧ y 1 ^ 2 - y 0 ^ 2 ≤ 805 / 10000000) ∧
  ((2463 / 1000000 : ℝ) ≤ y 2 ^ 2 - y 0 ^ 2 ∧ y 2 ^ 2 - y 0 ^ 2 ≤ 2606 / 1000000) ∧
  ((275 / 1000 : ℝ) ≤ Real.sin (y 3) ^ 2 ∧ Real.sin (y 3) ^ 2 ≤ 345 / 1000) ∧
  ((435 / 1000 : ℝ) ≤ Real.sin (y 4) ^ 2 ∧ Real.sin (y 4) ^ 2 ≤ 585 / 1000) ∧
  ((203 / 10000 : ℝ) ≤ Real.sin (y 5) ^ 2 ∧ Real.sin (y 5) ^ 2 ≤ 241 / 10000)

/-- NuFIT 6.0 IC24 (NO, with SK-atm) oscillation box plus DESI DR1 (`Σm_ν < 0.072 eV`)
on `Fin 9 → ℝ`. -/
def ClearsNuFIT60IC24DESIPhys (y : Fin 9 → ℝ) : Prop :=
  (0 < y 0 ∧ y 0 < y 1 ∧ y 1 < y 2) ∧
  ((692 / 10000000 : ℝ) ≤ y 1 ^ 2 - y 0 ^ 2 ∧ y 1 ^ 2 - y 0 ^ 2 ≤ 805 / 10000000) ∧
  ((2463 / 1000000 : ℝ) ≤ y 2 ^ 2 - y 0 ^ 2 ∧ y 2 ^ 2 - y 0 ^ 2 ≤ 2606 / 1000000) ∧
  ((275 / 1000 : ℝ) ≤ Real.sin (y 3) ^ 2 ∧ Real.sin (y 3) ^ 2 ≤ 345 / 1000) ∧
  ((435 / 1000 : ℝ) ≤ Real.sin (y 4) ^ 2 ∧ Real.sin (y 4) ^ 2 ≤ 585 / 1000) ∧
  ((203 / 10000 : ℝ) ≤ Real.sin (y 5) ^ 2 ∧ Real.sin (y 5) ^ 2 ≤ 241 / 10000) ∧
  y 0 + y 1 + y 2 < 72 / 1000

/-- NuFIT 6.0 IC24 (NO, with SK-atm) oscillation box plus the 2025 DESI DR2 + CMB ΛCDM 95% CL
bound `Σm_ν < 0.0642 eV` (`arXiv:2503.14744`, cosmological-model dependent) on `Fin 9 → ℝ`. -/
def ClearsNuFIT60IC24DESIDR2Phys (y : Fin 9 → ℝ) : Prop :=
  (0 < y 0 ∧ y 0 < y 1 ∧ y 1 < y 2) ∧
  ((692 / 10000000 : ℝ) ≤ y 1 ^ 2 - y 0 ^ 2 ∧ y 1 ^ 2 - y 0 ^ 2 ≤ 805 / 10000000) ∧
  ((2463 / 1000000 : ℝ) ≤ y 2 ^ 2 - y 0 ^ 2 ∧ y 2 ^ 2 - y 0 ^ 2 ≤ 2606 / 1000000) ∧
  ((275 / 1000 : ℝ) ≤ Real.sin (y 3) ^ 2 ∧ Real.sin (y 3) ^ 2 ≤ 345 / 1000) ∧
  ((435 / 1000 : ℝ) ≤ Real.sin (y 4) ^ 2 ∧ Real.sin (y 4) ^ 2 ≤ 585 / 1000) ∧
  ((203 / 10000 : ℝ) ≤ Real.sin (y 5) ^ 2 ∧ Real.sin (y 5) ^ 2 ≤ 241 / 10000) ∧
  y 0 + y 1 + y 2 < desiDR2MassSumBoundEv

lemma clearsOsc_of_clearsDESIDR2 {y : Fin 9 → ℝ} (hy : ClearsNuFIT60IC24DESIDR2Phys y) :
    ClearsNuFIT60IC24OscPhys y :=
  ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1⟩

end
end EverythingIsALie.Data
