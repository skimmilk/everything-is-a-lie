/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Gauge.Predictivity.TwoZeroDESIClassification
import EverythingIsALie.Gauge.Predictivity.SMAndGUTJacobianRank
import EverythingIsALie.Gauge.Predictivity.CKMAndQuarkJacobianRank
import EverythingIsALie.Gauge.Predictivity.CosmologicalObstructions
import EverythingIsALie.Data.ExperimentalBenchmarks
import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Data.NeutrinoOscillation

/-!
# Sharp Mass-Sum Window and Current / Future Experimental Testability of Predictive Sectors

Proves the sharp normal-ordering mass-sum window (`0.0594 < Σm_ν < 0.0727 eV`), the DESI DR2 + CMB
ΛCDM squeeze (`Σm_ν < 0.0642 eV`, `arXiv:2503.14744`, 2025), and the prospective experimental
testability bounds for the predictive models analyzed here: the two-zero Majorana `A₁/A₂` neutrino
textures (4 predictions) and Starobinsky `R²` inflation (1 prediction), alongside complementary
proton-decay and electroweak precision bounds.

**Epistemic Tiers:**
- **Tier 1 (Proved Math):** All Takagi triangle inequalities, oscillation floors, slow-roll curve
  identities, and falsification theorems below are proved in Lean 4.
- **Tier 2 (Published 2024–2025 Baselines):** PDG 2024 gauge/quark bounds, NuFIT 6.0 IC24/IC19
  (`arXiv:2410.05380`, Table 1, NO) & NuFIT 5.3, DESI DR1 (`< 0.072 eV`, `arXiv:2404.03002`),
  DESI DR2 + CMB (`< 0.0642 eV` at 95% CL in ΛCDM, `arXiv:2503.14744`), Planck 2018 (`< 0.120 eV`),
  and ACT+Planck+BICEP 2025 (`pactlb2025`, `n_s ∈ [0.957, 0.979]` 2σ envelope).
  Cosmological `Σm_ν` bounds are ΛCDM model-dependent; `0νββ` (`m_{ββ} = 0`) is the
  cosmology-independent laboratory test.
- **Tier 2 Prospective (2026–2045, Strictly Separate):** LEGEND-1000 / nEXO (`0νββ` `m_{ββ}`),
  CMB-S4 / Euclid (`Σm_ν`), LiteBIRD (`r < 0.002`) & CMB-S4 (`r < 0.001`),
  Hyper-Kamiokande proton decay, and FCC-ee electroweak precision.

## Verified Results
1. **§1 Neutrino `A₁/A₂` Sector:** `positive_0nubb_signal_falsifies_all_15_twoZero_textures`,
   `nufit60_ic24_normal_ordering_mass_sum_floor` (`Σm_ν > 0.0579 eV`),
   `mee_zero_nufit60_ic24_sharp_mass_window` (`0.0014 < m₁ < 0.0085 eV`, `0.0594 < Σm_ν < 0.0727 eV`),
   `cmbS4_euclid_mass_sum_bound_falsifies_all_twoZero_and_threeZero`,
   `a1_a2_witness_exact_mass_window_and_2045_squeeze` (`0.0670 < Σm_ν < 0.0672 eV`), and
   `a1_a2_desi_dr2_squeeze` (DESI DR2 `0.0642 eV` cuts over 63% of `(0.0594, 0.0727) eV` under
   ΛCDM and excludes `massA1`, leaving `(0.0594, 0.0642) eV`).
2. **§2 Starobinsky `R²` Inflation Sector:** `starobinsky_consistency_relation` (`r = 3(1-n_s)²`),
   `starobinsky_ns_window_forces_Ne_bounds` (`2000/43 ≤ N_e ≤ 2000/21`; `12/4096 ≤ r ≤ 12/2500`),
   and `litebird_r_upper_bound_falsifies_starobinsky` (LiteBIRD `r ≤ 0.002` kills `N_e ≤ 77`;
   CMB-S4 `r ≤ 0.001` kills the entire `n_s ≤ 0.979` band).
3. **§3 Combined 2024–2045 Experimental Closure Master Theorem.**
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix
open EverythingIsALie.Data

noncomputable section

/-! ### 1. Neutrino `A₁/A₂` Sector — Exact `0νββ` (`m_{ββ} = 0`) & Cosmological `Σm_ν` Floors -/

/-- Effective neutrinoless double-beta decay (`0νββ`) Majorana mass `m_{ββ} = |M_{ee}| = ‖M 0 0‖`. -/
def effectiveMajoranaMass (M : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  ‖M 0 0‖

theorem effectiveMajoranaMass_eq_zero_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    effectiveMajoranaMass M = 0 ↔ M 0 0 = 0 :=
  norm_eq_zero

/-- **Exact `0νββ` Falsification of All 15 Two-Zero Majorana Textures (`LEGEND-1000 / nEXO`):**
Every complex symmetric Majorana matrix `M` in any of the `15` `TwoZeroClass`es compatible with
Normal Ordering oscillation data + Planck (`< 0.120 eV`) — hence also DESI (`< 0.072 eV`) — obeys
`effectiveMajoranaMass M = 0` (`M 0 0 = 0`). Hence ANY positive `0νββ` observation
`0 < effectiveMajoranaMass M` unconditionally falsifies all `15` two-zero textures (`A₁`, `A₂`
included) across `FalsifiedByAllNormalOrderingDatasets`. -/
theorem positive_0nubb_signal_falsifies_all_15_twoZero_textures
    (c : TwoZeroClass) {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hSat : SatisfiesTwoZero c M) :
    ((MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧
        Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000) →
      (c = .A1 ∨ c = .A2) ∧ effectiveMajoranaMass M = 0 ∧ M 0 0 = 0) ∧
    (0 < effectiveMajoranaMass M →
      FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq) := by
  have hZero : ∀ (hOsc : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq)
      (hPl : Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000),
      (c = .A1 ∨ c = .A2) ∧ effectiveMajoranaMass M = 0 ∧ M 0 0 = 0 := fun hOsc hPl => by
    have ⟨hA, h00⟩ := twoZero_nufit60_desi_predicts_zero_mbb c hSat hOsc hPl
    exact ⟨hA, (effectiveMajoranaMass_eq_zero_iff M).mpr h00, h00⟩
  refine ⟨fun ⟨hOsc, hPl⟩ => hZero hOsc hPl, fun hPos => ?_⟩
  have hPlFail : ¬ (MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧
      Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000) := by
    rintro ⟨hOsc, hPl⟩; linarith [(hZero hOsc hPl).2.1]
  have hBoxFail : ¬ MatchesThreeZeroTestBox M U m1sq m2sq m3sq := fun hBox =>
    let ⟨hOsc, hSum⟩ := matchesThreeZeroTestBox_imp_oscEnvelope hBox; hPlFail ⟨hOsc, by linarith⟩
  exact ⟨hBoxFail, fun h => hBoxFail (matchesNuFIT60IC24DESI_imp_testBox h),
    fun h => hBoxFail (matchesNuFIT60IC19DESI_imp_testBox h),
    fun h => hBoxFail (matchesPDG2024NuFIT53DESI_imp_testBox h), hPlFail⟩

/-- **Exact NuFIT 6.0 IC24 Normal-Ordering Oscillation Floor on `Σm_ν`:**
For any `0 ≤ m₁ ≤ m₂ ≤ m₃` with `m₂² - m₁² ≥ 6.92 × 10⁻⁵` and `m₃² - m₁² ≥ 2.463 × 10⁻³`,
squaring gives `m₂ > 0.008318`, `m₃ > 0.049628`, and `Σm_ν > 5794/100000 > 579/10000 > 57/1000 eV`. -/
theorem nufit60_ic24_normal_ordering_mass_sum_floor
    {m₁ m₂ m₃ : ℝ} (hm1 : 0 ≤ m₁) (hm12 : m₁ ≤ m₂) (hm23 : m₂ ≤ m₃)
    (h21 : (692 / 10000000 : ℝ) ≤ m₂ ^ 2 - m₁ ^ 2)
    (h31 : (2463 / 1000000 : ℝ) ≤ m₃ ^ 2 - m₁ ^ 2) :
    (8318 / 1000000 : ℝ) < m₂ ∧ (49628 / 1000000 : ℝ) < m₃ ∧
    (5794 / 100000 : ℝ) < m₁ + m₂ + m₃ ∧ (579 / 10000 : ℝ) < m₁ + m₂ + m₃ ∧
    (57 / 1000 : ℝ) < m₁ + m₂ + m₃ := by
  have hm2_nn : 0 ≤ m₂ := le_trans hm1 hm12
  have hm3_nn : 0 ≤ m₃ := le_trans hm2_nn hm23
  have hm2 : (8318 / 1000000 : ℝ) < m₂ := by nlinarith [sq_nonneg m₁]
  have hm3 : (49628 / 1000000 : ℝ) < m₃ := by nlinarith [sq_nonneg m₁]
  exact ⟨hm2, hm3, by linarith, by linarith, by linarith⟩

/-- Instantiation of `nufit60_ic24_normal_ordering_mass_sum_floor` on `MatchesNuFIT60IC24DESI`. -/
theorem nufit60_ic24_box_mass_sum_floor {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (h : MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) :
    (579 / 10000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) := by
  rcases h with ⟨_, _, _, ⟨h1, h12, h23⟩, ⟨h21Lo, _⟩, ⟨h31Lo, _⟩, _, _, _, _⟩
  have h1r : (0 : ℝ) ≤ (m1sq : ℝ) := by exact_mod_cast le_of_lt h1
  have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_of_lt (lt_trans h1 h12)
  have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_of_lt (lt_trans h1 (lt_trans h12 h23))
  have h21r : (692 / 10000000 : ℝ) ≤ (m2sq : ℝ) - (m1sq : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h21Lo; push_cast at this; exact this
  have h31r : (2463 / 1000000 : ℝ) ≤ (m3sq : ℝ) - (m1sq : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h31Lo; push_cast at this; exact this
  exact (nufit60_ic24_normal_ordering_mass_sum_floor (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt h12))
    (Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt h23))
    (by rw [Real.sq_sqrt h2r, Real.sq_sqrt h1r]; exact h21r)
    (by rw [Real.sq_sqrt h3r, Real.sq_sqrt h1r]; exact h31r)).2.2.2.1

private lemma row0_normSq_sum {U : Matrix (Fin 3) (Fin 3) ℂ} (hR : U * U.conjTranspose = 1) :
    Complex.normSq (U 0 0) + Complex.normSq (U 0 1) + Complex.normSq (U 0 2) = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun hR 0) 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_three,
    Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
  simp only [Complex.normSq_apply]; linarith

/-- **Exact Two-Sided `M_{ee} = 0` (`A₁`/`A₂`) Mass & `Σm_ν` Window from NuFIT 6.0 IC24 Alone:**
Purely from `M 0 0 = 0` and NuFIT 6.0 IC24 oscillation bounds (no cosmological `Σm_ν` input),
Takagi factorization + triangle inequalities trap EVERY surviving `A₁/A₂` spectrum inside
`0.0014 < m₁ < 0.0085 eV` and `0.0594 < Σm_ν < 0.0727 eV` (strictly `> 1.5 meV` above the
general normal-ordering floor `0.0579 eV`). -/
theorem mee_zero_nufit60_ic24_sharp_mass_window
    {M U : Matrix (Fin 3) (Fin 3) ℂ} {m1sq m2sq m3sq : ℚ}
    (hOsc : MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq) (h00 : M 0 0 = 0) :
    (14 / 10000 : ℝ) < Real.sqrt (m1sq : ℝ) ∧ Real.sqrt (m1sq : ℝ) < 85 / 10000 ∧
    (594 / 10000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ∧
    Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 727 / 10000 := by
  rcases hOsc with ⟨hSym, ⟨_, hUR⟩, hDiag, ⟨h1, h12, h23⟩, ⟨h21Lo, h21Hi⟩, ⟨h31Lo, h31Hi⟩,
    ⟨hs12Lo, hs12Hi⟩, _, ⟨hs13Lo, hs13Hi⟩⟩
  obtain ⟨lam, hLam, hEntry⟩ := symmetric_takagi_factorization_of_distinct_spectrum hSym hUR hDiag h12 h23
  have h1r : (0 : ℝ) ≤ (m1sq : ℝ) := by exact_mod_cast h1
  have h2r : (0 : ℝ) ≤ (m2sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt h12)
  have h3r : (0 : ℝ) ≤ (m3sq : ℝ) := by exact_mod_cast le_trans h1 (le_of_lt (lt_trans h12 h23))
  have h21LoR : (692 / 10000000 : ℝ) ≤ (m2sq : ℝ) - (m1sq : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h21Lo; push_cast at this; exact this
  have h21HiR : (m2sq : ℝ) - (m1sq : ℝ) ≤ 805 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).mpr h21Hi; push_cast at this; exact this
  have h31LoR : (2463 / 1000000 : ℝ) ≤ (m3sq : ℝ) - (m1sq : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h31Lo; push_cast at this; exact this
  have h31HiR : (m3sq : ℝ) - (m1sq : ℝ) ≤ 2606 / 1000000 := by
    have := (Rat.cast_le (K := ℝ)).mpr h31Hi; push_cast at this; exact this
  set m₁ := Real.sqrt (m1sq : ℝ); set m₂ := Real.sqrt (m2sq : ℝ); set m₃ := Real.sqrt (m3sq : ℝ)
  have hm1sq : m₁ ^ 2 = (m1sq : ℝ) := Real.sq_sqrt h1r
  have hm2sq : m₂ ^ 2 = (m2sq : ℝ) := Real.sq_sqrt h2r
  have hm3sq : m₃ ^ 2 = (m3sq : ℝ) := Real.sq_sqrt h3r
  have hZero := hEntry 0 0; rw [h00, Fin.sum_univ_three] at hZero
  have hNT : ∀ k : Fin 3, ‖U 0 k * lam k * U 0 k‖ =
      Complex.normSq (U 0 k) * Real.sqrt (![(m1sq : ℝ), (m2sq : ℝ), (m3sq : ℝ)] k) := fun k => by
    have hL : ‖lam k‖ = Real.sqrt (Complex.normSq (lam k)) := by rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_mul, norm_mul, mul_right_comm, ← sq, Complex.sq_norm, hL, hLam k]
  have hTri1 : Complex.normSq (U 0 1) * m₂ ≤ Complex.normSq (U 0 0) * m₁ + Complex.normSq (U 0 2) * m₃ := by
    have h := norm_add_le (U 0 0 * lam 0 * U 0 0) (U 0 2 * lam 2 * U 0 2)
    rw [show U 0 0 * lam 0 * U 0 0 + U 0 2 * lam 2 * U 0 2 = -(U 0 1 * lam 1 * U 0 1) by linear_combination -hZero,
      norm_neg, hNT 0, hNT 1, hNT 2] at h; exact h
  have hTri0 : Complex.normSq (U 0 0) * m₁ ≤ Complex.normSq (U 0 1) * m₂ + Complex.normSq (U 0 2) * m₃ := by
    have h := norm_add_le (U 0 1 * lam 1 * U 0 1) (U 0 2 * lam 2 * U 0 2)
    rw [show U 0 1 * lam 1 * U 0 1 + U 0 2 * lam 2 * U 0 2 = -(U 0 0 * lam 0 * U 0 0) by linear_combination -hZero,
      norm_neg, hNT 0, hNT 1, hNT 2] at h; exact h
  set u0 := Complex.normSq (U 0 0); set u1 := Complex.normSq (U 0 1); set u2 := Complex.normSq (U 0 2)
  have hRow0 : u0 + u1 + u2 = 1 := row0_normSq_sum hUR
  have hc13 : 0 < 1 - u2 := by linarith
  have hu1Lo : (275 / 1000 : ℝ) * (1 - u2) ≤ u1 := (le_div_iff₀ hc13).mp hs12Lo
  have hu1Hi : u1 ≤ (345 / 1000 : ℝ) * (1 - u2) := (div_le_iff₀ hc13).mp hs12Hi
  have hu0Lo : (655 / 1000 : ℝ) * (1 - u2) ≤ u0 := by linarith
  have hu0Hi : u0 ≤ (725 / 1000 : ℝ) * (1 - u2) := by linarith
  have hm1_nn := Real.sqrt_nonneg (m1sq : ℝ); have hm2_nn := Real.sqrt_nonneg (m2sq : ℝ)
  have hm3_nn := Real.sqrt_nonneg (m3sq : ℝ)
  have hm1_gt : (14 / 10000 : ℝ) < m₁ := by
    by_contra hle; push Not at hle
    have hm2_gt : (8318 / 1000000 : ℝ) < m₂ := by nlinarith only [hm1sq, hm2sq, h21LoR, hm2_nn, sq_nonneg m₁]
    have hm3_lt : m₃ < 5107 / 100000 := by nlinarith only [hm1sq, hm3sq, h31HiR, hm1_nn, hle, hm3_nn]
    have h1 : (275 / 1000 : ℝ) * (1 - u2) * (8318 / 1000000) ≤ u1 * m₂ := by
      nlinarith only [hu1Lo, hm2_gt, hc13, hm2_nn]
    have h2 : u0 * m₁ ≤ (725 / 1000 : ℝ) * (1 - u2) * (14 / 10000) := by
      nlinarith only [hu0Hi, hle, hm1_nn, hu0Lo, hc13]
    have h3 : u2 * m₃ ≤ u2 * (5107 / 100000) := by
      nlinarith only [hm3_lt, Complex.normSq_nonneg (U 0 2)]
    linarith only [hTri1, h1, h2, h3, hs13Hi]
  have hm1_lt : m₁ < 85 / 10000 := by
    by_contra hge; push Not at hge
    have hm2_le : m₂ ≤ (146 / 100 : ℝ) * m₁ := by
      have hsq : m₂ ^ 2 ≤ ((146 / 100 : ℝ) * m₁) ^ 2 := by nlinarith only [hm1sq, hm2sq, h21HiR, hge]
      nlinarith only [hsq, hm1_nn, hm2_nn]
    have hm3_le : m₃ ≤ (609 / 100 : ℝ) * m₁ := by
      have hsq : m₃ ^ 2 ≤ ((609 / 100 : ℝ) * m₁) ^ 2 := by nlinarith only [hm1sq, hm3sq, h31HiR, hge]
      nlinarith only [hsq, hm1_nn, hm3_nn]
    have hL : (655 / 1000 : ℝ) * (1 - u2) * m₁ ≤ u0 * m₁ := by nlinarith only [hu0Lo, hge]
    have hR1 : u1 * m₂ ≤ (345 / 1000 : ℝ) * (1 - u2) * ((146 / 100) * m₁) := by
      nlinarith only [hu1Hi, hm2_le, hc13, hm2_nn, hge]
    have hR2 : u2 * m₃ ≤ u2 * ((609 / 100) * m₁) := by
      nlinarith only [hm3_le, Complex.normSq_nonneg (U 0 2)]
    have hComb : (655 / 1000 : ℝ) * (1 - u2) * m₁ ≤
        ((345 / 1000) * (146 / 100) * (1 - u2) + (609 / 100) * u2) * m₁ := by
      linarith only [hTri0, hL, hR1, hR2]
    nlinarith only [hComb, hge, hs13Hi]
  have hm2_lb : (843 / 100000 : ℝ) < m₂ := by nlinarith only [hm1sq, hm2sq, h21LoR, hm1_gt, hm2_nn]
  have hm3_lb : (4964 / 100000 : ℝ) < m₃ := by nlinarith only [hm1sq, hm3sq, h31LoR, hm1_gt, hm3_nn]
  have hm2_ub : m₂ < 1236 / 100000 := by nlinarith only [hm1sq, hm2sq, h21HiR, hm1_lt, hm1_nn, hm2_nn]
  have hm3_ub : m₃ < 5176 / 100000 := by nlinarith only [hm1sq, hm3sq, h31HiR, hm1_lt, hm1_nn, hm3_nn]
  exact ⟨hm1_gt, hm1_lt, by linarith, by linarith⟩

/-- **CMB-S4 / Euclid Cosmological `Σm_ν` Closure of All Two-Zero & Three-Zero Textures:**
1. Any future bound `Σm_ν ≤ 579/10000 eV` (`0.0579 eV`) falsifies every normal-ordered spectrum
   compatible with NuFIT 6.0 IC24 — hence all `15` two-zero and all `20` three-zero textures.
2. Sharper two-sided `A₁/A₂` closure: any NuFIT 6.0 IC24 + cosmology bound with `Σm_ν ≤ 594/10000`
   (`0.0594 eV`, strictly above `0.0579 eV`) OR `727/10000 ≤ Σm_ν` (`0.0727 eV`) unconditionally
   falsifies all `15` two-zero textures (`A₁` and `A₂` included). -/
theorem cmbS4_euclid_mass_sum_bound_falsifies_all_twoZero_and_threeZero :
    (∀ (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ),
      Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ≤ 579 / 10000 →
      ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq ∧
      (∀ c : TwoZeroClass, SatisfiesTwoZero c M → ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) ∧
      (∀ t : ThreeZeroTriple, SatisfiesThreeZero t M → ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq)) ∧
    (∀ (c : TwoZeroClass) (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ), SatisfiesTwoZero c M →
      (Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ≤ 594 / 10000 ∨
        727 / 10000 ≤ Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ)) →
      ¬ (MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq ∧
          Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000)) := by
  refine ⟨fun M U m1sq m2sq m3sq hLe => ?_, fun c M U m1sq m2sq m3sq hSat hOut ⟨hOsc60, hPl⟩ => ?_⟩
  · have hNot : ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq := fun h => by
      linarith [nufit60_ic24_box_mass_sum_floor h]
    exact ⟨hNot, fun _ _ => hNot, fun _ _ => hNot⟩
  · have hEnv : MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq := by
      rcases hOsc60 with ⟨hS, hU, hD, hOrd, ⟨_, h21Hi⟩, ⟨h31Lo, _⟩, ⟨a, b⟩, ⟨d, e⟩, ⟨f, g⟩⟩
      exact ⟨hS, hU, hD, hOrd, h21Hi, by linarith, ⟨by linarith, b⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, g⟩⟩
    have hWin := mee_zero_nufit60_ic24_sharp_mass_window hOsc60
      (twoZero_nufit60_desi_predicts_zero_mbb c hSat hEnv hPl).2
    rcases hOut with hLo | hHi <;> linarith

/-- **Exact `A₁`/`A₂` Witness Mass Bounds vs. `0.064 eV` Benchmark:**
Both `massA1` and `massA2` have `m_{ββ} = 0`, `m₁ ∈ (0.00598, 0.00600)`, `m₂ ∈ (0.01050, 0.01051)`,
`m₃ = 0.0506`, and `Σm_ν ∈ (0.0670, 0.0672) eV` — strictly above `budget2045Null.sumNuMassEv_hi = 0.064 eV`,
a threshold already nearly matched by the published 2025 DESI DR2 + CMB ΛCDM 95% CL bound
`0.0642 eV` (`arXiv:2503.14744`; see `a1_a2_desi_dr2_squeeze`). -/
theorem a1_a2_witness_exact_mass_window_and_2045_squeeze :
    effectiveMajoranaMass massA1 = 0 ∧ effectiveMajoranaMass massA2 = 0 ∧
    ((598 / 100000 : ℝ) < Real.sqrt (m1sqA1 : ℝ) ∧ Real.sqrt (m1sqA1 : ℝ) < 600 / 100000) ∧
    ((1050 / 100000 : ℝ) < Real.sqrt (m2sqA1 : ℝ) ∧ Real.sqrt (m2sqA1 : ℝ) < 1051 / 100000) ∧
    Real.sqrt (m3sqA1 : ℝ) = 253 / 5000 ∧
    ((670 / 10000 : ℝ) < Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) ∧
      Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 672 / 10000) ∧
    budget2045Null.sumNuMassEv_hi <
      Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) := by
  have hm1Lo : (598 / 100000 : ℝ) < Real.sqrt (m1sqA1 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; unfold m1sqA1 r1A1Re r1A1Im m3A1; norm_num
  have hm1Hi : Real.sqrt (m1sqA1 : ℝ) < 600 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold m1sqA1 r1A1Re r1A1Im m3A1; norm_num
  have hm2Lo : (1050 / 100000 : ℝ) < Real.sqrt (m2sqA1 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; unfold m2sqA1 r2A1Re r2A1Im m3A1; norm_num
  have hm2Hi : Real.sqrt (m2sqA1 : ℝ) < 1051 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold m2sqA1 r2A1Re r2A1Im m3A1; norm_num
  have hm3Eq : Real.sqrt (m3sqA1 : ℝ) = 253 / 5000 := by
    unfold m3sqA1 m3A1; push_cast; exact Real.sqrt_sq (by norm_num)
  refine ⟨(effectiveMajoranaMass_eq_zero_iff massA1).mpr massA1_symm_and_twoZeroA1.2.1,
    (effectiveMajoranaMass_eq_zero_iff massA2).mpr massA2_symm_and_twoZeroA2.2.1,
    ⟨hm1Lo, hm1Hi⟩, ⟨hm2Lo, hm2Hi⟩, hm3Eq, ⟨by linarith, by linarith⟩, ?_⟩
  unfold budget2045Null observedBudget2025; dsimp only; linarith

/-- **2025 DESI DR2 + CMB ΛCDM Squeeze on Two-Zero `A₁`/`A₂` Textures (`arXiv:2503.14744`):**
Under ΛCDM, `Σm_ν < 0.0642 eV` cuts more than 63% (`85/133`, roughly two-thirds) of the `M_{ee} = 0`
oscillation window `(0.0594, 0.0727) eV`, already excludes the `Σm_ν ≈ 0.0671 eV` witness `massA1`,
and confines any surviving two-zero texture (`A₁` or `A₂`) to `(0.0594, 0.0642) eV` with `m_{ββ} = 0`.
Because the `Σm_ν` bound assumes ΛCDM, neutrinoless double-beta decay (`m_{ββ} = 0`) remains the
cosmology-independent laboratory test. -/
theorem a1_a2_desi_dr2_squeeze :
    ((594 / 10000 : ℝ) < desiDR2MassSumBoundEv ∧ desiDR2MassSumBoundEv < 727 / 10000) ∧
    (63 / 100 : ℝ) < (727 / 10000 - desiDR2MassSumBoundEv) / (727 / 10000 - 594 / 10000) ∧
    desiDR2MassSumBoundEv <
      Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) ∧
    ¬ MatchesNuFIT60IC24DESIDR2 massA1 pmnsA1 m1sqA1 m2sqA1 m3sqA1 ∧
    (∀ (c : TwoZeroClass) (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ),
      SatisfiesTwoZero c M → MatchesNuFIT60IC24DESIDR2 M U m1sq m2sq m3sq →
      (c = .A1 ∨ c = .A2) ∧ effectiveMajoranaMass M = 0 ∧
      (594 / 10000 : ℝ) < Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ∧
      Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < desiDR2MassSumBoundEv) := by
  have hWit := a1_a2_witness_exact_mass_window_and_2045_squeeze.2.2.2.2.2.1.1
  have hExcl : desiDR2MassSumBoundEv <
      Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) := by
    unfold desiDR2MassSumBoundEv; linarith
  refine ⟨by unfold desiDR2MassSumBoundEv; norm_num, by unfold desiDR2MassSumBoundEv; norm_num,
    hExcl, fun h => by linarith [h.2.2.2.2.2.2.2.2.2], fun c M U m1sq m2sq m3sq hSat hDR2 => ?_⟩
  have hSumDR2 : Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) <
      desiDR2MassSumBoundEv := hDR2.2.2.2.2.2.2.2.2.2
  have hDESI : MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq := by
    rcases hDR2 with ⟨hS, hU, hD, hOrd, h21, h31, h12, h23, h13, hSum⟩
    exact ⟨hS, hU, hD, hOrd, h21, h31, h12, h23, h13, by unfold desiDR2MassSumBoundEv at hSum; linarith⟩
  have ⟨hEnv, _⟩ := matchesThreeZeroTestBox_imp_oscEnvelope (matchesNuFIT60IC24DESI_imp_testBox hDESI)
  have hPl : Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000 := by
    unfold desiDR2MassSumBoundEv at hSumDR2; linarith
  have ⟨hA, hMbb, h00⟩ := (positive_0nubb_signal_falsifies_all_15_twoZero_textures c hSat).1 ⟨hEnv, hPl⟩
  have hWin := mee_zero_nufit60_ic24_sharp_mass_window (matchesNuFIT60IC24DESI_imp_oscOnly hDESI) h00
  exact ⟨hA, hMbb, hWin.2.2.1, hSumDR2⟩

/-! ### 2. Starobinsky `R²` Inflation Sector — Exact `(n_s, r)` Curve & LiteBIRD / CMB-S4 Closure -/

/-- **Exact Starobinsky `R²` Consistency Relation (`r = 3 (1 - n_s)²`):**
For every `N ≠ 0`, `(starobinskyNs N, starobinskyR N) = (1 - 2/N, 12/N²)` lies on the exact
`1`-codimension curve `r = 3 (1 - n_s)²` (`+1` Jacobian prediction count with free `N_e`). -/
theorem starobinsky_consistency_relation (N : ℝ) (hN : N ≠ 0) :
    starobinskyR N = 3 * (1 - starobinskyNs N) ^ 2 := by
  unfold starobinskyR starobinskyNs; field_simp [hN]; ring

/-- **Starobinsky `n_s` Window → Exact E-Fold Bounds & Standard-Reheating Tensor Window:**
1. Matching the ACT+Planck 2025 `2σ` box `957/1000 ≤ starobinskyNs N ≤ 979/1000` (`N > 0`) is
   equivalent to `2000/43 ≤ N ≤ 2000/21` (`46.51 ≤ N_e ≤ 95.24`) and implies
   `1323/1000000 ≤ starobinskyR N ≤ 5547/1000000` (`> cmbs4CMB.rMax95 = 0.001`).
2. For standard reheating `50 ≤ N ≤ 64`, `96/100 ≤ n_s ≤ 96875/100000` and
   `12/4096 ≤ r ≤ 12/2500` (`0.00293 ≤ r ≤ 0.0048`), clearing `pactlb2025` and `planck2018`. -/
theorem starobinsky_ns_window_forces_Ne_bounds :
    (∀ N : ℝ, 0 < N →
      (((957 / 1000 : ℝ) ≤ starobinskyNs N ∧ starobinskyNs N ≤ 979 / 1000) ↔
        ((2000 / 43 : ℝ) ≤ N ∧ N ≤ 2000 / 21))) ∧
    (∀ N : ℝ, 0 < N → (957 / 1000 : ℝ) ≤ starobinskyNs N → starobinskyNs N ≤ 979 / 1000 →
      (1323 / 1000000 : ℝ) ≤ starobinskyR N ∧ starobinskyR N ≤ 5547 / 1000000 ∧
      cmbs4CMB.rMax95 < starobinskyR N) ∧
    (∀ N : ℝ, (50 : ℝ) ≤ N → N ≤ 64 →
      ((96 / 100 : ℝ) ≤ starobinskyNs N ∧ starobinskyNs N ≤ 96875 / 100000) ∧
      ((12 / 4096 : ℝ) ≤ starobinskyR N ∧ starobinskyR N ≤ 12 / 2500) ∧
      (starobinskyR N < pactlb2025.rMax95 ∧ starobinskyR N < planck2018.rMax95)) := by
  have hIff : ∀ N : ℝ, 0 < N →
      (((957 / 1000 : ℝ) ≤ starobinskyNs N ∧ starobinskyNs N ≤ 979 / 1000) ↔
        ((2000 / 43 : ℝ) ≤ N ∧ N ≤ 2000 / 21)) := fun N hN => by
    unfold starobinskyNs
    constructor
    · rintro ⟨hLo, hHi⟩
      exact ⟨by have := (div_le_iff₀ hN).mp (show 2 / N ≤ 43 / 1000 by linarith); linarith,
        by have := (le_div_iff₀ hN).mp (show (21 / 1000 : ℝ) ≤ 2 / N by linarith); linarith⟩
    · rintro ⟨hLo, hHi⟩
      have h1 : 2 / N ≤ (43 / 1000 : ℝ) := (div_le_iff₀ hN).mpr (by linarith)
      have h2 : (21 / 1000 : ℝ) ≤ 2 / N := (le_div_iff₀ hN).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
  refine ⟨hIff, fun N hN hLo hHi => ?_, fun N h50 h64 => ?_⟩
  · rw [starobinsky_consistency_relation N (ne_of_gt hN)]
    have h1 : (21 / 1000 : ℝ) ≤ 1 - starobinskyNs N := by linarith
    have h2 : 1 - starobinskyNs N ≤ 43 / 1000 := by linarith
    exact ⟨by nlinarith, by nlinarith, by unfold cmbs4CMB pactlb2025; dsimp only; nlinarith⟩
  · have hN : 0 < N := by linarith
    have hNsLo : (96 / 100 : ℝ) ≤ starobinskyNs N := by
      unfold starobinskyNs; linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) h50]
    have hNsHi : starobinskyNs N ≤ 96875 / 100000 := by
      unfold starobinskyNs; linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hN h64]
    have hRLo : (12 / 4096 : ℝ) ≤ starobinskyR N := by
      unfold starobinskyR; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hRHi : starobinskyR N ≤ 12 / 2500 := by
      unfold starobinskyR; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    exact ⟨⟨hNsLo, hNsHi⟩, ⟨hRLo, hRHi⟩,
      ⟨by unfold pactlb2025; dsimp only; linarith, by unfold planck2018; dsimp only; linarith⟩⟩

/-- **LiteBIRD & CMB-S4 Unconditional Falsification of Starobinsky `R²` Inflation:**
- LiteBIRD (`r ≤ 1/500 = litebirdCMB.rMax95`) falsifies Starobinsky for ALL `0 < N ≤ 77`
  (covering the entire reheating window `50 ≤ N ≤ 64` and beyond, since `12/77² > 0.00202 > 0.002`).
- CMB-S4 (`r ≤ 1/1000 = cmbs4CMB.rMax95`) falsifies Starobinsky across the entire ACT+Planck 2025
  `2σ` `n_s` band (`n_s ≤ 0.979`) with zero reheating assumption.
- Non-vacuity witness at `N = 55`: clears `pactlb2025` while sitting above LiteBIRD & CMB-S4. -/
theorem litebird_r_upper_bound_falsifies_starobinsky :
    (∀ N : ℝ, 0 < N → N ≤ 77 →
      (1 / 500 : ℝ) < starobinskyR N ∧ litebirdCMB.rMax95 < starobinskyR N ∧
      ¬ (starobinskyR N ≤ 1 / 500) ∧ ¬ (starobinskyR N ≤ litebirdCMB.rMax95)) ∧
    (∀ N : ℝ, (50 : ℝ) ≤ N → N ≤ 64 →
      ¬ (starobinskyR N < 1 / 500) ∧ ¬ (starobinskyR N ≤ litebirdCMB.rMax95)) ∧
    (∀ N : ℝ, 0 < N → starobinskyNs N ≤ 979 / 1000 →
      (1 / 1000 : ℝ) < starobinskyR N ∧ cmbs4CMB.rMax95 < starobinskyR N ∧
      ¬ (starobinskyR N ≤ cmbs4CMB.rMax95)) ∧
    ((957 / 1000 : ℝ) ≤ starobinskyNs 55 ∧ starobinskyNs 55 ≤ 979 / 1000 ∧
      starobinskyR 55 = 12 / 3025 ∧
      litebirdCMB.rMax95 < starobinskyR 55 ∧ starobinskyR 55 < pactlb2025.rMax95) := by
  have h77 : ∀ N : ℝ, 0 < N → N ≤ 77 →
      (1 / 500 : ℝ) < starobinskyR N ∧ litebirdCMB.rMax95 < starobinskyR N ∧
      ¬ (starobinskyR N ≤ 1 / 500) ∧ ¬ (starobinskyR N ≤ litebirdCMB.rMax95) := fun N hN hLe => by
    have hGe : (12 / (77 ^ 2 : ℝ)) ≤ starobinskyR N := by
      unfold starobinskyR; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hGt : (1 / 500 : ℝ) < starobinskyR N := by linarith [show (1 / 500 : ℝ) < 12 / 77 ^ 2 by norm_num]
    have hLB : litebirdCMB.rMax95 < starobinskyR N := by unfold litebirdCMB pactlb2025; dsimp only; linarith
    exact ⟨hGt, hLB, by linarith, by linarith⟩
  refine ⟨h77, fun N h50 h64 => ?_, fun N hN hNs => ?_, ?_⟩
  · have h := h77 N (by linarith) (by linarith); exact ⟨by linarith [h.1], h.2.2.2⟩
  · have hGt : (1 / 1000 : ℝ) < starobinskyR N := by
      rw [starobinsky_consistency_relation N (ne_of_gt hN)]
      have h1 : (21 / 1000 : ℝ) ≤ 1 - starobinskyNs N := by linarith
      nlinarith
    have hS4 : cmbs4CMB.rMax95 < starobinskyR N := by unfold cmbs4CMB pactlb2025; dsimp only; linarith
    exact ⟨hGt, hS4, by linarith⟩
  · unfold starobinskyNs starobinskyR litebirdCMB pactlb2025; dsimp only; norm_num

/-! ### 3. Combined 2024–2045 Experimental Closure Master Theorem -/

/-- **Combined 2024–2045 Experimental Closure Master Theorem:**
Combines all 2024–2025 falsifications (`sm_and_gut_jacobian_predictivity_atlas`,
`fritzsch_sixZero_falsified_by_pdg2024_vcb`, `all_twenty_three_zero_majorana_textures_falsified`,
`twoZeroClass_viable_all_datasets_iff`) with the sharp 2026–2045 prospective closure boxes for
both surviving predictive sectors analyzed here (`A₁/A₂` Majorana neutrinos and Starobinsky
`R²` inflation) plus complementary Hyper-K & FCC-ee tightening. -/
theorem predictive_models_future_closure_master :
    -- (1) Already falsified by 2024–2025 data: GUT gauge/Yukawa, Fritzsch quarks, 20/20 3-zero, 13/15 2-zero
    ((sectorJacobianPredCount gutSingleScaleJacobian = 1 ∧
        ∀ p : Fin 2 → ℝ, ¬ InPDG2024GaugeBoxReal (gutSingleScaleMap p)) ∧
      (sectorJacobianPredCount su5Min5HJacobian = 3 ∧
        ∀ y : Fin 3 → ℚ, let m : Fin 6 → ℚ := ![y 0, y 1, y 2, y 0, y 1, y 2]
          ¬ ((1 / 25 : ℚ) ≤ m 0 / m 1 ∧ m 0 / m 1 ≤ 1 / 17 ∧
             (48 / 10000 : ℚ) ≤ m 3 / m 4 ∧ m 3 / m 4 ≤ 49 / 10000)) ∧
      (sectorJacobianPredCount so10Min10HJacobian = 3 ∧
        (40 : ℚ) < pdg2024TopMassGeV / pdg2024BottomMassGeV) ∧
      ((∀ J : Matrix (Fin 10) (Fin 8) ℚ, (2 : ℤ) ≤ sectorJacobianPredCount J) ∧
        (∀ Au Bu Cu Ad Bd Cd mu mc mt md ms mb : ℝ,
          0 < Au → 0 < Bu → 0 < Cu → 0 < Ad → 0 < Bd → 0 < Cd →
          InPDG2024QuarkMassRatioBox mu mc mt md ms mb →
          (∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Au Bu Cu).det =
            (x - mu) * (x + mc) * (x - mt)) →
          (∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - fritzschMatrix Ad Bd Cd).det =
            (x - md) * (x + ms) * (x - mb)) →
          ∀ u d : Fin 3 → ℝ, fritzschMatrix Au Bu Cu *ᵥ u = (-mc) • u →
          u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 → fritzschMatrix Ad Bd Cd *ᵥ d = mb • d →
          d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 → ∀ z₀ z₁ z₂ : ℂ, ‖z₀‖ = 1 → ‖z₁‖ = 1 → ‖z₂‖ = 1 →
          ¬ (‖(u 0 : ℂ) * z₀ * (d 0 : ℂ) + (u 1 : ℂ) * z₁ * (d 1 : ℂ) + (u 2 : ℂ) * z₂ * (d 2 : ℂ)‖ ≤ 45 / 1000))) ∧
      (∀ t : ThreeZeroTriple, ∀ M U m1sq m2sq m3sq, SatisfiesThreeZero t M →
        ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) ∧
      (∀ c : TwoZeroClass,
        ((∃ M U m1sq m2sq m3sq, SatisfiesTwoZero c M ∧ MatchesNormalOrderingOscEnvelope M U m1sq m2sq m3sq ∧
            Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000) ↔
          (c = .A1 ∨ c = .A2)))) ∧
    -- (2) Surviving A₁/A₂ neutrino sector (+4): LEGEND-1000/nEXO (0νββ) & CMB-S4/Euclid (Σm_ν) closure
    ((∀ (c : TwoZeroClass) (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ),
        SatisfiesTwoZero c M → 0 < effectiveMajoranaMass M →
        FalsifiedByAllNormalOrderingDatasets M U m1sq m2sq m3sq) ∧
      (∀ (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ),
        Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ≤ 579 / 10000 →
        ¬ MatchesNuFIT60IC24DESI M U m1sq m2sq m3sq) ∧
      (∀ (c : TwoZeroClass) (M U : Matrix (Fin 3) (Fin 3) ℂ) (m1sq m2sq m3sq : ℚ), SatisfiesTwoZero c M →
        (Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) ≤ 594 / 10000 ∨
          727 / 10000 ≤ Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ)) →
        ¬ (MatchesNuFIT60IC24OscOnly M U m1sq m2sq m3sq ∧
            Real.sqrt (m1sq : ℝ) + Real.sqrt (m2sq : ℝ) + Real.sqrt (m3sq : ℝ) < 120 / 1000)) ∧
      (effectiveMajoranaMass massA1 = 0 ∧ effectiveMajoranaMass massA2 = 0 ∧
        (670 / 10000 : ℝ) < Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) ∧
        Real.sqrt (m1sqA1 : ℝ) + Real.sqrt (m2sqA1 : ℝ) + Real.sqrt (m3sqA1 : ℝ) < 672 / 10000)) ∧
    -- (3) Surviving Starobinsky R² inflation sector (+1): LiteBIRD & CMB-S4 closure
    ((∀ N : ℝ, N ≠ 0 → starobinskyR N = 3 * (1 - starobinskyNs N) ^ 2) ∧
      (∀ N : ℝ, (50 : ℝ) ≤ N → N ≤ 64 →
        (12 / 4096 : ℝ) ≤ starobinskyR N ∧ starobinskyR N ≤ 12 / 2500) ∧
      (∀ N : ℝ, 0 < N → N ≤ 77 → ¬ (starobinskyR N ≤ litebirdCMB.rMax95)) ∧
      (∀ N : ℝ, 0 < N → starobinskyNs N ≤ 979 / 1000 → ¬ (starobinskyR N ≤ cmbs4CMB.rMax95))) ∧
    -- (4) Complementary 2026–2045 tightening (Hyper-K proton decay & FCC-ee EW precision)
    ((particlePrecision2025.protonLifetimeMinYr < hyperK10yrParticle.protonLifetimeMinYr ∧
        hyperK10yrParticle.protonLifetimeMinYr < hyperK20yrParticle.protonLifetimeMinYr) ∧
      (fccEeParticle.obliqueSMax < particlePrecision2025.obliqueSMax ∧
        fccEeParticle.obliqueTMax < particlePrecision2025.obliqueTMax ∧
        fccEeParticle.obliqueSTDiffMax < particlePrecision2025.obliqueSTDiffMax)) := by
  have hAtlas := sm_and_gut_jacobian_predictivity_atlas
  have hMass := cmbS4_euclid_mass_sum_bound_falsifies_all_twoZero_and_threeZero
  have hWit := a1_a2_witness_exact_mass_window_and_2045_squeeze
  have hStarB := starobinsky_ns_window_forces_Ne_bounds
  have hStarF := litebird_r_upper_bound_falsifies_starobinsky
  have hFut :
      (particlePrecision2025.protonLifetimeMinYr < hyperK10yrParticle.protonLifetimeMinYr ∧
          hyperK10yrParticle.protonLifetimeMinYr < hyperK20yrParticle.protonLifetimeMinYr) ∧
        (fccEeParticle.obliqueSMax < particlePrecision2025.obliqueSMax ∧
          fccEeParticle.obliqueTMax < particlePrecision2025.obliqueTMax ∧
          fccEeParticle.obliqueSTDiffMax < particlePrecision2025.obliqueSTDiffMax) := by
    unfold hyperK10yrParticle hyperK20yrParticle fccEeParticle particlePrecision2025
    norm_num
  exact ⟨⟨⟨hAtlas.2.1.2.1, hAtlas.2.1.2.2⟩,
      ⟨hAtlas.2.2.1.2.1, hAtlas.2.2.1.2.2⟩,
      ⟨hAtlas.2.2.2.1.2.1, hAtlas.2.2.2.1.2.2⟩,
      ⟨fun J => (fritzsch_sixZero_jacobian_predCount_ge_two J).2,
        fun Au Bu Cu Ad Bd Cd mu mc mt md ms mb hAu hBu hCu hAd hBd hCd hBox hCU hCD u d huE huN hdE hdN z₀ z₁ z₂ hz₀ hz₁ hz₂ =>
          (fritzsch_sixZero_falsified_by_pdg2024_vcb Au Bu Cu Ad Bd Cd mu mc mt md ms mb
            hAu hBu hCu hAd hBd hCd hBox hCU hCD u d huE huN hdE hdN z₀ z₁ z₂ hz₀ hz₁ hz₂).2⟩,
      fun t M U m1 m2 m3 hSat => (all_twenty_three_zero_majorana_textures_falsified t M U m1 m2 m3 hSat).2.1,
      fun c => (twoZeroClass_viable_all_datasets_iff c).2.2.2⟩,
    ⟨fun c M U m1 m2 m3 hSat => (positive_0nubb_signal_falsifies_all_15_twoZero_textures c hSat).2,
      fun M U m1 m2 m3 hLe => (hMass.1 M U m1 m2 m3 hLe).1, hMass.2,
      ⟨hWit.1, hWit.2.1, hWit.2.2.2.2.2.1.1, hWit.2.2.2.2.2.1.2⟩⟩,
    ⟨starobinsky_consistency_relation,
      fun N h50 h64 => (hStarB.2.2 N h50 h64).2.1,
      fun N hN h77 => (hStarF.1 N hN h77).2.2.2,
      fun N hN hNs => (hStarF.2.2.1 N hN hNs).2.2⟩,
    hFut⟩

end

end EverythingIsALie.Gauge.Predictivity