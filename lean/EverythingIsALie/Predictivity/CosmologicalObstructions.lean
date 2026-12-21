/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Likelihood.UVFixedPoints
import EverythingIsALie.Predictivity.LagrangianParameterCount
import EverythingIsALie.Data.ExperimentalBenchmarks

/-!
# First-Principles Cosmological Obstructions: Baryogenesis & Primordial Inflation

Derives two independent, machine-checked QFT/cosmological no-go theorems showing why
bare minimally coupled `PureSM + GR` cannot accommodate either the observed baryon
asymmetry (`η_B ≈ 6.1 × 10⁻¹⁰`) or primordial cosmological perturbations (`n_s, r`),
anchored directly to the versioned `EverythingIsALie.Data` benchmarks (`pactlb2025`,
`planck2018`, `observedBudget2025`, and prospective `litebirdCMB` / `cmbs4CMB`).

## Main Results
1. **First-Principles SM Baryogenesis Obstruction (Double Sakharov Failure):**
   - `smJarlskogSuppression`: dimensionless electroweak CKM CP-violation invariant
     `δ_CP(T) = J ∏_{i<j}(m_{u,i}² - m_{u,j}²) ∏_{i<j}(m_{d,i}² - m_{d,j}²) / T¹²`.
   - `sm_jarlskog_vanishes_if_degenerate`: vanishes identically if `J = 0` or any two
     up-type or down-type quarks are degenerate.
   - `sm_jarlskog_cp_suppression_tiny` & `sm_jarlskog_cp_suppression_box`: exact rational
     proof that at `T ≥ 100 GeV` and across the conservative quark-mass / `J ≤ 4 × 10⁻⁵`
     box (`m_t ≤ 175`, `m_c ≤ 2`, `m_b ≤ 5`, `m_s ≤ 0.2`), `δ_CP < 10⁻¹⁵` (in fact
     `< 4 × 10⁻¹⁸`), more than `5` orders of magnitude below observed `η_B`
     (`10⁵ δ_CP < 6 × 10⁻¹⁰` and `10⁵ δ_CP < observedBudget2025.etaB_lo`).
   - `sm_double_sakharov_failure`: combines `sm_jarlskog_cp_suppression_tiny` (Sakharov #2)
     with `sm_ewbg_cubic_barrier_obstruction` from `UVFixedPoints.lean` (Sakharov #3:
     `φ_c / T_c < 0.16 < 1` on the PDG 2024 EW box).

2. **First-Principles Slow-Roll Inflation Obstruction (Bare SM Higgs `λ φ⁴` & Monomials):**
   - `slowRollNs`, `slowRollR`, `monomialEps`, `monomialEta`, and field-space derivations
     `monomialEpsOfField`, `monomialEtaOfField`.
   - `monomial_slow_roll_identities`: exact identities `n_s = 1 - (p + 2)/(2 N)` and
     `r = 4 p / N` for `N ≠ 0`, plus exact matching from `φ² = 2 p N`.
   - `bare_sm_quartic_higgs_inflation_excluded_by_pactlb2025`: across the entire physical
     e-fold window `45 ≤ N ≤ 70`:
     - bare minimally coupled quartic Higgs (`p = 4`) gives `r > 0.22 > 7 × pactlb2025.rMax95`
       (and `> 6 × planck2018.rMax95`) and fails `n_s` at `> 3σ` on `pactlb2025`;
     - quadratic chaotic inflation (`p = 2`) gives `r > 0.11 > 3 × planck2018.rMax95`
       (and `> 3 × pactlb2025.rMax95`);
     - every monomial with `1 ≤ p` exceeds both `planck2018.rMax95` and `pactlb2025.rMax95`.
   - `starobinsky_plateau_clears_2025_r_bound`: contrasts with the Starobinsky `R + α R²` /
     non-minimal Higgs `ξ H†H R` plateau (`n_s = 1 - 2/N`, `r = 12/N²`) across `50 ≤ N ≤ 60`:
     clears `pactlb2025.rMax95` (`r ≤ 0.0048 < 0.032`), pays at least `1` continuous
     gravitational coupling parameter via `GaugeLagrangianSpec.compiledBudget`, and sits
     strictly above future `litebirdCMB.rMax95 = 0.002` and `cmbs4CMB.rMax95 = 0.001`
     (`12 / 3600 = 0.00333... > 0.002 > 0.001`).
-/

namespace EverythingIsALie.Predictivity
open EverythingIsALie.Likelihood
open SymmetryPhysics.Gauge.RG
open EverythingIsALie.Data

/-! ### 1. First-Principles SM Baryogenesis Obstruction (Double Sakharov Failure) -/

/-- Dimensionless Standard Model Jarlskog CP-violation invariant at electroweak temperature
`T` (Shaposhnikov 1987; Gavela et al. 1994):
`δ_CP(T) = J (m_t² - m_c²)(m_t² - m_u²)(m_c² - m_u²)(m_b² - m_s²)(m_b² - m_d²)(m_s² - m_d²) / T¹²`. -/
def smJarlskogSuppression (J mt mc mu mb ms md T : ℚ) : ℚ :=
  J * (mt ^ 2 - mc ^ 2) * (mt ^ 2 - mu ^ 2) * (mc ^ 2 - mu ^ 2) *
      (mb ^ 2 - ms ^ 2) * (mb ^ 2 - md ^ 2) * (ms ^ 2 - md ^ 2) / T ^ 12

/-- **Jarlskog Degeneracy Vanishing Theorem:**
If `J = 0`, or any two up-type quarks are degenerate (`m_t = m_c ∨ m_t = m_u ∨ m_c = m_u`),
or any two down-type quarks are degenerate (`m_b = m_s ∨ m_b = m_d ∨ m_s = m_d`), then
the SM electroweak CP-violation invariant vanishes identically. -/
theorem sm_jarlskog_vanishes_if_degenerate (J mt mc mu mb ms md T : ℚ)
    (hdeg : J = 0 ∨ mt = mc ∨ mt = mu ∨ mc = mu ∨ mb = ms ∨ mb = md ∨ ms = md) :
    smJarlskogSuppression J mt mc mu mb ms md T = 0 := by
  unfold smJarlskogSuppression
  rcases hdeg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Exact Rational SM Jarlskog CP-Suppression Bound (Conservative Benchmark):**
At conservative upper bounds (`J ≤ 4 × 10⁻⁵`, `m_t = 175 GeV`, `m_c = 2 GeV`, `m_u = 0`,
`m_b = 5 GeV`, `m_s = 0.2 GeV`, `m_d = 0`, `T = 100 GeV`):
- `smJarlskogSuppression < 1 / 10¹⁵` (in fact `< 4 × 10⁻¹⁸`);
- `10⁵ · smJarlskogSuppression < 6 / 10¹⁰` (and strictly below `observedBudget2025.etaB_lo`),
proving a `> 5`-order-of-magnitude shortfall below the observed baryon asymmetry `η_B`. -/
theorem sm_jarlskog_cp_suppression_tiny (J : ℚ) (hJ : J ≤ 4 / (10 ^ 5 : ℚ)) :
    smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 < 1 / (10 ^ 15 : ℚ) ∧
    (10 ^ 5 : ℚ) * smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 < 6 / (10 ^ 10 : ℚ) ∧
    (10 ^ 5 : ℝ) * (smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 : ℝ) <
      observedBudget2025.etaB_lo := by
  have hval : smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 =
      J * ((175 ^ 2 - 2 ^ 2) * (175 ^ 2 - 0 ^ 2) * (2 ^ 2 - 0 ^ 2) *
           (5 ^ 2 - (1 / 5 : ℚ) ^ 2) * (5 ^ 2 - 0 ^ 2) * ((1 / 5 : ℚ) ^ 2 - 0 ^ 2) /
           (100 ^ 12 : ℚ)) := by
    unfold smJarlskogSuppression
    ring
  have h1 : smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 < 1 / (10 ^ 15 : ℚ) := by
    rw [hval]
    linarith
  have h2 : (10 ^ 5 : ℚ) * smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 < 6 / (10 ^ 10 : ℚ) := by
    rw [hval]
    linarith
  have h3Q : (10 ^ 5 : ℚ) * smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 < 58 / (10 ^ 11 : ℚ) := by
    rw [hval]
    linarith
  have h3 : (10 ^ 5 : ℝ) * (smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 : ℝ) <
      observedBudget2025.etaB_lo := by
    unfold observedBudget2025
    dsimp only
    have h3R : (((10 ^ 5 : ℚ) * smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 : ℚ) : ℝ) <
        ((58 / (10 ^ 11 : ℚ) : ℚ) : ℝ) := Rat.cast_lt.mpr h3Q
    push_cast at h3R
    exact h3R
  exact ⟨h1, h2, h3⟩

/-- **Conservative PDG Mass & Electroweak Temperature Box Bound for SM Jarlskog CP:**
For EVERY `(J, m_t, m_c, m_u, m_b, m_s, m_d, T)` in the conservative physical box
`0 ≤ J ≤ 4 × 10⁻⁵`, `0 ≤ m_u ≤ m_c ≤ 2`, `m_c ≤ m_t ≤ 175`, `0 ≤ m_d ≤ m_s ≤ 0.2`,
`m_s ≤ m_b ≤ 5`, `100 ≤ T`, the dimensionless SM Jarlskog suppression satisfies
`smJarlskogSuppression < 1 / 10¹⁵` and `10⁵ · smJarlskogSuppression < 58 / 10¹¹`. -/
theorem sm_jarlskog_cp_suppression_box
    (J mt mc mu mb ms md T : ℚ)
    (_hJ0 : 0 ≤ J) (hJ : J ≤ 4 / (10 ^ 5 : ℚ))
    (hmu0 : 0 ≤ mu) (hmuc : mu ≤ mc) (hmc : mc ≤ 2) (hmct : mc ≤ mt) (hmt : mt ≤ 175)
    (hmd0 : 0 ≤ md) (hmds : md ≤ ms) (hms : ms ≤ 1 / 5) (hmsb : ms ≤ mb) (hmb : mb ≤ 5)
    (hT : 100 ≤ T) :
    smJarlskogSuppression J mt mc mu mb ms md T < 1 / (10 ^ 15 : ℚ) ∧
    (10 ^ 5 : ℚ) * smJarlskogSuppression J mt mc mu mb ms md T < 58 / (10 ^ 11 : ℚ) := by
  have h1_nn : 0 ≤ mt ^ 2 - mc ^ 2 := by nlinarith
  have h1_le : mt ^ 2 - mc ^ 2 ≤ 175 ^ 2 := by nlinarith
  have h2_nn : 0 ≤ mt ^ 2 - mu ^ 2 := by nlinarith
  have h2_le : mt ^ 2 - mu ^ 2 ≤ 175 ^ 2 := by nlinarith
  have h3_nn : 0 ≤ mc ^ 2 - mu ^ 2 := by nlinarith
  have h3_le : mc ^ 2 - mu ^ 2 ≤ 2 ^ 2 := by nlinarith
  have h4_nn : 0 ≤ mb ^ 2 - ms ^ 2 := by nlinarith
  have h4_le : mb ^ 2 - ms ^ 2 ≤ 5 ^ 2 := by nlinarith
  have h5_nn : 0 ≤ mb ^ 2 - md ^ 2 := by nlinarith
  have h5_le : mb ^ 2 - md ^ 2 ≤ 5 ^ 2 := by nlinarith
  have h6_nn : 0 ≤ ms ^ 2 - md ^ 2 := by nlinarith
  have h6_le : ms ^ 2 - md ^ 2 ≤ (1 / 5 : ℚ) ^ 2 := by nlinarith
  have hnum_le :
      J * (mt ^ 2 - mc ^ 2) * (mt ^ 2 - mu ^ 2) * (mc ^ 2 - mu ^ 2) *
          (mb ^ 2 - ms ^ 2) * (mb ^ 2 - md ^ 2) * (ms ^ 2 - md ^ 2) ≤
      (4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 * 5 ^ 2 * 5 ^ 2 * (1 / 5 : ℚ) ^ 2 := by
    have p1 : J * (mt ^ 2 - mc ^ 2) ≤ (4 / (10 ^ 5 : ℚ)) * 175 ^ 2 :=
      mul_le_mul hJ h1_le h1_nn (by positivity)
    have p2 : J * (mt ^ 2 - mc ^ 2) * (mt ^ 2 - mu ^ 2) ≤
        (4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 :=
      mul_le_mul p1 h2_le h2_nn (by positivity)
    have p3 : J * (mt ^ 2 - mc ^ 2) * (mt ^ 2 - mu ^ 2) * (mc ^ 2 - mu ^ 2) ≤
        (4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 :=
      mul_le_mul p2 h3_le h3_nn (by positivity)
    have p4 : J * (mt ^ 2 - mc ^ 2) * (mt ^ 2 - mu ^ 2) * (mc ^ 2 - mu ^ 2) *
          (mb ^ 2 - ms ^ 2) ≤
        (4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 * 5 ^ 2 :=
      mul_le_mul p3 h4_le h4_nn (by positivity)
    have p5 : J * (mt ^ 2 - mc ^ 2) * (mt ^ 2 - mu ^ 2) * (mc ^ 2 - mu ^ 2) *
          (mb ^ 2 - ms ^ 2) * (mb ^ 2 - md ^ 2) ≤
        (4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 * 5 ^ 2 * 5 ^ 2 :=
      mul_le_mul p4 h5_le h5_nn (by positivity)
    exact mul_le_mul p5 h6_le h6_nn (by positivity)
  have hT12_ge : (100 : ℚ) ^ 12 ≤ T ^ 12 :=
    pow_le_pow_left₀ (by norm_num) hT 12
  have hT12_pos : (0 : ℚ) < T ^ 12 := by
    have : (0 : ℚ) < (100 : ℚ) ^ 12 := by norm_num
    linarith
  have hquot_le : smJarlskogSuppression J mt mc mu mb ms md T ≤
      ((4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 * 5 ^ 2 * 5 ^ 2 * (1 / 5 : ℚ) ^ 2) /
      (100 : ℚ) ^ 12 := by
    unfold smJarlskogSuppression
    calc
      J * (mt ^ 2 - mc ^ 2) * (mt ^ 2 - mu ^ 2) * (mc ^ 2 - mu ^ 2) *
          (mb ^ 2 - ms ^ 2) * (mb ^ 2 - md ^ 2) * (ms ^ 2 - md ^ 2) / T ^ 12
        ≤ ((4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 * 5 ^ 2 * 5 ^ 2 * (1 / 5 : ℚ) ^ 2) /
          T ^ 12 := div_le_div_of_nonneg_right hnum_le (le_of_lt hT12_pos)
      _ ≤ ((4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 * 5 ^ 2 * 5 ^ 2 * (1 / 5 : ℚ) ^ 2) /
          (100 : ℚ) ^ 12 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hT12_ge
  constructor
  · exact lt_of_le_of_lt hquot_le (by norm_num)
  · have : (10 ^ 5 : ℚ) * smJarlskogSuppression J mt mc mu mb ms md T ≤
        (10 ^ 5 : ℚ) *
        (((4 / (10 ^ 5 : ℚ)) * 175 ^ 2 * 175 ^ 2 * 2 ^ 2 * 5 ^ 2 * 5 ^ 2 * (1 / 5 : ℚ) ^ 2) /
        (100 : ℚ) ^ 12) :=
      mul_le_mul_of_nonneg_left hquot_le (by norm_num)
    exact lt_of_le_of_lt this (by norm_num)

/-- **Pure Standard Model Double Sakharov Failure:**
In the minimal Standard Model on the PDG 2024 electroweak box (`m_H ∈ [125.0, 125.5]`,
`v ∈ [246.0, 246.5]`, `E ≤ 0.01`, `J ≤ 4 × 10⁻⁵`), electroweak baryogenesis fails TWO
Sakharov conditions simultaneously:
1. **Sakharov #2 (CP Violation):** `δ_CP(100 GeV) < 10⁻¹⁵` and `10⁵ δ_CP < observedBudget2025.etaB_lo`;
2. **Sakharov #3 (Departure from Equilibrium / Strong 1st-Order EWPT):**
   `λ_SM = m_H² / (2 v²) > 0.128` and `φ_c / T_c = 2 E / λ_SM < 16 / 100 < 1`
   (smooth electroweak crossover, washing out any baryon asymmetry via sphalerons). -/
theorem sm_double_sakharov_failure
    (J : ℚ) (hJ : J ≤ 4 / (10 ^ 5 : ℚ))
    (mH v E : ℝ)
    (hmH_lo : (125 : ℝ) ≤ mH) (hmH_hi : mH ≤ (1255 / 10 : ℝ))
    (hv_lo : (246 : ℝ) ≤ v) (hv_hi : v ≤ (2465 / 10 : ℝ))
    (hE : E ≤ (1 / 100 : ℝ)) :
    (smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 < 1 / (10 ^ 15 : ℚ) ∧
      (10 ^ 5 : ℝ) * (smJarlskogSuppression J 175 2 0 5 (1 / 5) 0 100 : ℝ) <
        observedBudget2025.etaB_lo) ∧
    ((128 / 1000 : ℝ) < mH ^ 2 / (2 * v ^ 2) ∧
      2 * E / (mH ^ 2 / (2 * v ^ 2)) < (16 / 100 : ℝ) ∧
      2 * E / (mH ^ 2 / (2 * v ^ 2)) < 1) := by
  have hCP := sm_jarlskog_cp_suppression_tiny J hJ
  have hEW := sm_ewbg_cubic_barrier_obstruction mH v E hmH_lo hmH_hi hv_lo hv_hi hE
  exact ⟨⟨hCP.1, hCP.2.2⟩, ⟨hEW.1, hEW.2, by linarith [hEW.2]⟩⟩

/-! ### 2. First-Principles Slow-Roll Inflation Obstruction (Bare SM Higgs `λ φ⁴` & Monomials) -/

noncomputable section

/-- First-order slow-roll scalar spectral index `n_s = 1 - 6 ε + 2 η`. -/
def slowRollNs (eps eta : ℝ) : ℝ :=
  1 - 6 * eps + 2 * eta

/-- First-order slow-roll tensor-to-scalar ratio `r = 16 ε`. -/
def slowRollR (eps : ℝ) : ℝ :=
  16 * eps

/-- Field-space first slow-roll parameter `ε(φ) = (M_Pl² / 2) (V'/V)² = p² / (2 φ²)`
(in Planck units `M_Pl = 1`) for a minimally coupled monomial potential `V(φ) = λ φ^p`. -/
def monomialEpsOfField (p phi : ℝ) : ℝ :=
  p ^ 2 / (2 * phi ^ 2)

/-- Field-space second slow-roll parameter `η(φ) = M_Pl² (V''/V) = p(p - 1) / φ²`
(in Planck units `M_Pl = 1`) for a minimally coupled monomial potential `V(φ) = λ φ^p`. -/
def monomialEtaOfField (p phi : ℝ) : ℝ :=
  p * (p - 1) / phi ^ 2

/-- E-fold-parametrized first slow-roll parameter `ε(p, N) = p / (4 N)` for `V(φ) = λ φ^p`
obtained via `N = ∫ (V/V') dφ = φ² / (2 p) ⇒ φ² = 2 p N`. -/
def monomialEps (p N : ℝ) : ℝ :=
  p / (4 * N)

/-- E-fold-parametrized second slow-roll parameter `η(p, N) = (p - 1) / (2 N)` for
`V(φ) = λ φ^p` obtained via `φ² = 2 p N`. -/
def monomialEta (p N : ℝ) : ℝ :=
  (p - 1) / (2 * N)

/-- **Exact Monomial Slow-Roll Identities:**
1. For any `p, N : ℝ` with `N ≠ 0`:
   `slowRollNs (monomialEps p N) (monomialEta p N) = 1 - (p + 2) / (2 * N)` and
   `slowRollR (monomialEps p N) = 4 * p / N`.
2. Direct field-space derivation from `V(φ) = λ φ^p`: whenever `p ≠ 0`, `N ≠ 0`, and
   `φ² = 2 p N`, `monomialEpsOfField p φ = monomialEps p N` and
   `monomialEtaOfField p φ = monomialEta p N`. -/
theorem monomial_slow_roll_identities (p N : ℝ) (hN : N ≠ 0) :
    slowRollNs (monomialEps p N) (monomialEta p N) = 1 - (p + 2) / (2 * N) ∧
    slowRollR (monomialEps p N) = 4 * p / N ∧
    (∀ phi : ℝ, p ≠ 0 → phi ^ 2 = 2 * p * N →
      monomialEpsOfField p phi = monomialEps p N ∧
      monomialEtaOfField p phi = monomialEta p N) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold slowRollNs monomialEps monomialEta
    field_simp [hN]
    ring
  · unfold slowRollR monomialEps
    field_simp [hN]
    ring
  · intro phi hp hphi
    unfold monomialEpsOfField monomialEtaOfField monomialEps monomialEta
    rw [hphi]
    constructor
    · field_simp [hp, hN]
      ring
    · field_simp [hp, hN]

/-- **Bare SM Quartic Higgs (`λ φ⁴`) & Monomial Slow-Roll Exclusion by `pactlb2025`:**
Across the entire physical e-fold window `45 ≤ N ≤ 70`:
1. **Bare minimally coupled SM Higgs (`p = 4`):**
   - `r = 16 / N > 22 / 100`, exceeding `planck2018.rMax95 = 0.036` by `> 6×` and
     `pactlb2025.rMax95 = 0.032` by `> 7×`;
   - `n_s = 1 - 3 / N < pactlb2025.nsCentral - 3 * pactlb2025.nsSigma` (`> 3σ` exclusion
     in scalar spectral tilt as well).
2. **Quadratic chaotic inflation (`p = 2`):**
   - `r = 8 / N > 11 / 100`, exceeding `planck2018.rMax95` and `pactlb2025.rMax95` by `> 3×`.
3. **All monomials `V(φ) ∝ φ^p` with `1 ≤ p`:**
   - `r = 4 p / N` strictly exceeds both `planck2018.rMax95` and `pactlb2025.rMax95`. -/
theorem bare_sm_quartic_higgs_inflation_excluded_by_pactlb2025
    (N : ℝ) (hN_lo : 45 ≤ N) (hN_hi : N ≤ 70) :
    ((22 / 100 : ℝ) < slowRollR (monomialEps 4 N) ∧
      6 * planck2018.rMax95 < slowRollR (monomialEps 4 N) ∧
      7 * pactlb2025.rMax95 < slowRollR (monomialEps 4 N) ∧
      pactlb2025.rMax95 < slowRollR (monomialEps 4 N) ∧
      slowRollNs (monomialEps 4 N) (monomialEta 4 N) <
        pactlb2025.nsCentral - 3 * pactlb2025.nsSigma) ∧
    ((11 / 100 : ℝ) < slowRollR (monomialEps 2 N) ∧
      3 * planck2018.rMax95 < slowRollR (monomialEps 2 N) ∧
      3 * pactlb2025.rMax95 < slowRollR (monomialEps 2 N) ∧
      pactlb2025.rMax95 < slowRollR (monomialEps 2 N)) ∧
    (∀ p : ℝ, 1 ≤ p →
      planck2018.rMax95 < slowRollR (monomialEps p N) ∧
      pactlb2025.rMax95 < slowRollR (monomialEps p N)) := by
  have hN_pos : 0 < N := by linarith
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hr4 : slowRollR (monomialEps 4 N) = 16 / N := by
    have h := (monomial_slow_roll_identities 4 N hN_ne).2.1
    norm_num at h
    exact h
  have hns4 : slowRollNs (monomialEps 4 N) (monomialEta 4 N) = 1 - 3 / N := by
    have h := (monomial_slow_roll_identities 4 N hN_ne).1
    rw [h]
    field_simp [hN_ne]
    ring
  have hr2 : slowRollR (monomialEps 2 N) = 8 / N := by
    have h := (monomial_slow_roll_identities 2 N hN_ne).2.1
    norm_num at h
    exact h
  have h16 : (16 / 70 : ℝ) ≤ 16 / N :=
    div_le_div_of_nonneg_left (by norm_num) hN_pos hN_hi
  have h8 : (8 / 70 : ℝ) ≤ 8 / N :=
    div_le_div_of_nonneg_left (by norm_num) hN_pos hN_hi
  have h3N : (3 / 70 : ℝ) ≤ 3 / N :=
    div_le_div_of_nonneg_left (by norm_num) hN_pos hN_hi
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hr4]; linarith
  · rw [hr4]; unfold planck2018; dsimp only; linarith
  · rw [hr4]; unfold pactlb2025; dsimp only; linarith
  · rw [hr4]; unfold pactlb2025; dsimp only; linarith
  · rw [hns4]; unfold pactlb2025; dsimp only; linarith
  · rw [hr2]; linarith
  · rw [hr2]; unfold planck2018; dsimp only; linarith
  · rw [hr2]; unfold pactlb2025; dsimp only; linarith
  · rw [hr2]; unfold pactlb2025; dsimp only; linarith
  · intro p hp
    have hrp : slowRollR (monomialEps p N) = 4 * p / N :=
      (monomial_slow_roll_identities p N hN_ne).2.1
    have hge : (4 / 70 : ℝ) ≤ 4 * p / N := by
      calc (4 / 70 : ℝ) ≤ 4 / N := div_le_div_of_nonneg_left (by norm_num) hN_pos hN_hi
        _ ≤ 4 * p / N := div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)
    rw [hrp]
    unfold planck2018 pactlb2025
    dsimp only
    constructor <;> linarith

/-- Starobinsky `R + α R²` / non-minimal Higgs `ξ H†H R` plateau scalar spectral index
`n_s(N) = 1 - 2 / N`. -/
def starobinskyNs (N : ℝ) : ℝ :=
  1 - 2 / N

/-- Starobinsky `R + α R²` / non-minimal Higgs `ξ H†H R` plateau tensor-to-scalar ratio
`r(N) = 12 / N²`. -/
def starobinskyR (N : ℝ) : ℝ :=
  12 / N ^ 2

/-- **Starobinsky `R + α R²` / Non-Minimal Higgs `ξ H†H R` Plateau Contrast:**
Across the canonical reheating window `50 ≤ N ≤ 60`:
1. **Clears 2025 `r` ceiling:** `r(N) ≤ 12 / 2500 = 0.0048 < pactlb2025.rMax95 = 0.032`
   (and `< planck2018.rMax95 = 0.036`);
2. **Decisively tested by LiteBIRD & CMB-S4:** `12 / 3600 ≤ r(N)`, sitting strictly above
   both `litebirdCMB.rMax95 = 0.002` and `cmbs4CMB.rMax95 = 0.001`;
3. **Spectral index `n_s` behavior:** lies inside the Planck 2018 `2σ` band
   `[0.9565, 0.9733]`, while sitting strictly below the 2025 `P-ACT-LB` `2σ` lower edge
   `0.9743 - 2(0.0034) = 0.9675`;
4. **Nonzero continuous parameter cost:** introducing the required non-minimal coupling
   `ξ` or `α` automatically compiles via `GaugeLagrangianSpec.compiledBudget` to
   `1 ≤ pMatter` and `0 < continuousCount`. -/
theorem starobinsky_plateau_clears_2025_r_bound
    (N : ℝ) (hN_lo : 50 ≤ N) (hN_hi : N ≤ 60) :
    (starobinskyR N ≤ 12 / 2500 ∧
      starobinskyR N < pactlb2025.rMax95 ∧
      starobinskyR N < planck2018.rMax95) ∧
    (12 / 3600 ≤ starobinskyR N ∧
      litebirdCMB.rMax95 < starobinskyR N ∧
      cmbs4CMB.rMax95 < starobinskyR N) ∧
    (planck2018.nsCentral - 2 * planck2018.nsSigma < starobinskyNs N ∧
      starobinskyNs N < planck2018.nsCentral + 2 * planck2018.nsSigma ∧
      starobinskyNs N < pactlb2025.nsCentral - 2 * pactlb2025.nsSigma) ∧
    (GaugeLagrangianSpec.minimalNonMinimalGravitySpec.compiledBudget = ⟨0, 1, 0, 0⟩ ∧
      0 < GaugeLagrangianSpec.minimalNonMinimalGravitySpec.compiledBudget.continuousCount) := by
  have hN_pos : 0 < N := by linarith
  have hN2_lo : (2500 : ℝ) ≤ N ^ 2 := by nlinarith
  have hN2_hi : N ^ 2 ≤ (3600 : ℝ) := by nlinarith
  have hR_hi : starobinskyR N ≤ 12 / 2500 := by
    unfold starobinskyR
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2_lo
  have hR_lo : 12 / 3600 ≤ starobinskyR N := by
    unfold starobinskyR
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hN2_hi
  have h2N_lo : (2 / 60 : ℝ) ≤ 2 / N :=
    div_le_div_of_nonneg_left (by norm_num) hN_pos hN_hi
  have h2N_hi : 2 / N ≤ (2 / 50 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_lo
  refine ⟨⟨hR_hi, ?_, ?_⟩, ⟨hR_lo, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by decide⟩
  · unfold pactlb2025; dsimp only; linarith
  · unfold planck2018; dsimp only; linarith
  · unfold litebirdCMB; dsimp only; linarith
  · unfold cmbs4CMB; dsimp only; linarith
  · unfold starobinskyNs planck2018; dsimp only; linarith
  · unfold starobinskyNs planck2018; dsimp only; linarith
  · unfold starobinskyNs pactlb2025; dsimp only; linarith

end
end EverythingIsALie.Predictivity