/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.BTauYukawaRunning
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.SUSYParamsOnDichotomy

/-!
# Output-Side `Parameters.paramsOn` Analysis of `tan β` and `Δ_b` on `Obs 4`

Extends the `Obs 3 = (α_em⁻¹, sin²θ_W, α_s)` parameter dichotomy (`SUSYParamsOnDichotomy.lean`)
to `Obs 4 = (α_em⁻¹, sin²θ_W, α_s, y_b / y_τ)` and `Obs 1 = (y_b / y_τ)` using the exact
1-loop integrated gauge + leading-log top-Yukawa `b–τ` forward map derived directly from
`gamma1_mssm_yb_sub_ytau_exact` (`MSSMBetaDerivation.lean`) and `gamma1_yb_sub_ytau_exact`
(`BTauYukawaRunning.lean`):

1. **Derived 1-Loop `b–τ` Forward Map (`btauRatioOneLoopDerived`, `btauRatioOneLoopDerived_sanity`):**
   - Integrates `d ln(y_b / y_τ) / dt = (1 / (16π²)) (y_t² + (4/3) g₁² - (16/3) g₃²)` downward from
     `M_GUT` to `M_SUSY` (MSSM) and `(1 / (16π²)) (-(3/2) y_t² + 2 g₁² - 8 g₃²)` from `M_SUSY` to
     `M_Z` (SM) with `y_b(M_GUT) = y_τ(M_GUT)` and PDG 2024 `MS̄` `y_t²(M_t) = 8702/10000`.
   - Exact derived gauge exponents: `-(16/3)/(2 b₃^{MSSM}) = 8/9`, `-(4/3)/(2 b₁^{MSSM}) = -10/99`,
     `-8/(2 b₃^{SM}) = 4/7`, `-2/(2 b₁^{SM}) = -10/41`.
   - Proves the physical signs (`g₃` drives `y_b / y_τ` UP toward low energy, `y_t` drives it DOWN,
     so smaller `tan β` lowers `y_b(M_Z) / y_τ(M_Z)` toward the measured ratio) and verifies
     `3/2 < btauRatioOneLoopDerived 25 5 (2/5) 10 < 5/2` (`≈ 1.92`, matching the 2-loop RK4 downward
     ratio `1.656 / 0.774 ≈ 2.14`).
2. **Exact `Obs 4` & `Obs 1` `paramsOn` Counts (`susy_su5_obs4_tanBeta_paramsOn`):**
   - Fixed `M_SUSY`, fixed `tan β`, `Δ_b = 0`: `paramsOn = 2`, `predictionsOn = 2`, `volume = 0`.
   - Fixed `M_SUSY`, free `tan β`, `Δ_b = 0`: `paramsOn = 3`, `predictionsOn = 1`, `volume = 0`.
   - Free `M_SUSY`, free `tan β`, `Δ_b = 0`: `paramsOn = 4`, `predictionsOn = 0`, `volume ≠ 0`.
   - Free finite SUSY threshold `Δ_b` at fixed `(M_SUSY, tan β)`: `paramsOn = 1`, `predictionsOn = 0`,
     `volume ≠ 0` on `Obs 1 = (y_b / y_τ)`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Parameters
open EverythingIsALie.Translators
open EverythingIsALie.Occam.SO10ThresholdsAndBTau

namespace EverythingIsALie.Occam.SUSYUnificationOccam

/-! ## 1. Derived 1-Loop Integrated Gauge + Leading-Log `y_t` Forward Map for `y_b(M_Z) / y_τ(M_Z)` -/

/-- Exact 1-loop gauge-integral + leading-log top-Yukawa prediction for `y_b(M_Z) / y_τ(M_Z)`
from `y_b(M_GUT) = y_τ(M_GUT)` at `Δ_b = 0`, using only the derived 1-loop beta coefficients
`mssmB1Derived`, `smGaugeB1`, `gamma1_mssm_yb_sub_ytau_exact`, `gamma1_yb_sub_ytau_exact`, and
PDG 2024 `MS̄` `y_t²(M_t)`. -/
noncomputable def btauRatioOneLoopDerived (aG tauG tauS tanBeta : ℝ) : ℝ :=
  let a1S := aG + bMSSMReal 0 * (tauG - tauS)
  let a3S := aG + bMSSMReal 2 * (tauG - tauS)
  let a1Z := a1S + bSMReal 0 * tauS
  let a3Z := a3S + bSMReal 2 * tauS
  let yt2 : ℝ := (pdg2024BTauMSbarAtMt.ytsq : ℝ)
  Real.exp (
    (-(16 / 3 : ℝ) / (2 * bMSSMReal 2)) * Real.log (aG / a3S) +
    (-(4 / 3 : ℝ) / (2 * bMSSMReal 0)) * Real.log (a1S / aG) +
    (-(8 : ℝ) / (2 * bSMReal 2)) * Real.log (a3S / a3Z) +
    (-(2 : ℝ) / (2 * bSMReal 0)) * Real.log (a1Z / a1S) -
    (yt2 / (8 * Real.pi)) * (tauG - tauS) * (1 + 1 / tanBeta ^ 2) +
    (3 / 2 : ℝ) * (yt2 / (8 * Real.pi)) * tauS)

/-- Minimal SUSY `SU(5)` forward map on `Obs 4 = (α_em⁻¹, sin²θ_W, α_s, y_b / y_τ)` with
parameters `(α_GUT⁻¹, τ_GUT, τ_S, tan β)` at `Δ_b = 0` (1-loop integrated gauge + leading-log `y_t`). -/
noncomputable def susyFreeObs4Map (x : Fin 4 → ℝ) : Obs 4 :=
  let g := susyFreeMSusyObs3Map ![x 0, x 1, x 2]
  ![g 0, g 1, g 2, btauRatioOneLoopDerived (x 0) (x 1) (x 2) (x 3)]

/-- Fixed-`M_SUSY`, free-`tan β` minimal SUSY `SU(5)` map on `Obs 4` (`(α_GUT⁻¹, τ_GUT, tan β)`). -/
noncomputable def susyFixedMSusyFreeTanBObs4Map (tauS : ℝ) (x : Fin 3 → ℝ) : Obs 4 :=
  susyFreeObs4Map ![x 0, x 1, tauS, x 2]

/-- Fixed-`M_SUSY`, fixed-`tan β` minimal SUSY `SU(5)` map on `Obs 4` (`(α_GUT⁻¹, τ_GUT)`). -/
noncomputable def susyFixedBothObs4Map (tauS tanBeta : ℝ) (x : Fin 2 → ℝ) : Obs 4 :=
  susyFreeObs4Map ![x 0, x 1, tauS, tanBeta]

/-- Physical open domain for 1-loop gauge + `b–τ` running: all intermediate/low-energy inverse
couplings strictly positive, `0 < τ_S < τ_GUT`, and `0 < tan β`. -/
def susyFreeObs4Domain : Set (Fin 4 → ℝ) :=
  {x | ![x 0, x 1, x 2] ∈ susyFreeDomain ∧ 0 < x 0 ∧
       0 < x 0 + bMSSMReal 0 * (x 1 - x 2) ∧
       0 < x 0 + bMSSMReal 2 * (x 1 - x 2) ∧
       0 < x 0 + bMSSMReal 0 * (x 1 - x 2) + bSMReal 0 * x 2 ∧
       0 < x 0 + bMSSMReal 2 * (x 1 - x 2) + bSMReal 2 * x 2 ∧
       0 < x 3}

def susyFixedMSusyFreeTanBDomain (tauS : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ![x 0, x 1, tauS, x 2] ∈ susyFreeObs4Domain}

def susyFixedBothObs4Domain (tauS tanBeta : ℝ) : Set (Fin 2 → ℝ) :=
  {x | ![x 0, x 1, tauS, tanBeta] ∈ susyFreeObs4Domain}

/-- Finite SUSY threshold shift `Δ_b ↦ R_0 · (1 + Δ_b)` on `Obs 1 = (y_b / y_τ)` at fixed `(M_SUSY, tan β)`. -/
def deltaBThresholdMap (r0 : ℝ) (x : Fin 1 → ℝ) : Obs 1 := fun _ => r0 * (1 + x 0)

private lemma b_vals_real :
    (bMSSMReal 0 = 33 / 5 ∧ bMSSMReal 1 = 1 ∧ bMSSMReal 2 = -3) ∧
    (bSMReal 0 = 41 / 10 ∧ bSMReal 1 = -(19 / 6) ∧ bSMReal 2 = -7) := by
  have h := mssm_gauge_betas_derived.1
  exact ⟨⟨by unfold bMSSMReal; rw [h 0]; norm_num, by unfold bMSSMReal; rw [h 1]; norm_num,
          by unfold bMSSMReal; rw [h 2]; simp⟩,
         ⟨by unfold bSMReal smGaugeB1; simp, by unfold bSMReal smGaugeB1; simp,
          by unfold bSMReal smGaugeB1; simp⟩⟩

/-- **Derived `b–τ` Forward Map Sign & Numerical Sanity Theorem:**
1. Exact derived gauge exponents: `8/9` (`SU(3)` MSSM), `-10/99` (`U(1)` MSSM), `4/7` (`SU(3)` SM),
   `-10/41` (`U(1)` SM) — QCD drives `y_b / y_τ` strictly UP toward low energy.
2. Larger `y_t` (smaller `tan β`) drives `y_b(M_Z) / y_τ(M_Z)` strictly DOWN:
   `btauRatioOneLoopDerived 25 5 (2/5) 2 < btauRatioOneLoopDerived 25 5 (2/5) 10`.
3. At the `M_SUSY ≈ 1 TeV` benchmark `(aG = 25, tauG = 5, tauS = 2/5, tan β = 10)`,
   `3 / 2 < btauRatioOneLoopDerived 25 5 (2 / 5) 10 < 5 / 2` (`≈ 1.92`, right physical scale and
   sign, matching the 2-loop RK4 downward ratio `1.656 / 0.774 ≈ 2.14`). -/
theorem btauRatioOneLoopDerived_sanity :
    ((-(16 / 3 : ℝ) / (2 * bMSSMReal 2)) = 8 / 9 ∧
     (-(4 / 3 : ℝ) / (2 * bMSSMReal 0)) = -(10 / 99) ∧
     (-(8 : ℝ) / (2 * bSMReal 2)) = 4 / 7 ∧
     (-(2 : ℝ) / (2 * bSMReal 0)) = -(10 / 41)) ∧
    btauRatioOneLoopDerived 25 5 (2 / 5) 2 < btauRatioOneLoopDerived 25 5 (2 / 5) 10 ∧
    (3 / 2 : ℝ) < btauRatioOneLoopDerived 25 5 (2 / 5) 10 ∧
    btauRatioOneLoopDerived 25 5 (2 / 5) 10 < 5 / 2 := by
  rcases b_vals_real with ⟨⟨hM0, _, hM2⟩, ⟨hS0, _, hS2⟩⟩
  have hexp : (-(16 / 3 : ℝ) / (2 * bMSSMReal 2)) = 8 / 9 ∧
      (-(4 / 3 : ℝ) / (2 * bMSSMReal 0)) = -(10 / 99) ∧
      (-(8 : ℝ) / (2 * bSMReal 2)) = 4 / 7 ∧
      (-(2 : ℝ) / (2 * bSMReal 0)) = -(10 / 41) := by
    rw [hM0, hM2, hS0, hS2]; norm_num
  have hyt2 : (pdg2024BTauMSbarAtMt.ytsq : ℝ) = 8702 / 10000 := by
    unfold pdg2024BTauMSbarAtMt; norm_num
  have hmono : btauRatioOneLoopDerived 25 5 (2 / 5) 2 < btauRatioOneLoopDerived 25 5 (2 / 5) 10 := by
    unfold btauRatioOneLoopDerived
    rw [hyt2]; apply Real.exp_lt_exp.mpr
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdiff : (8702 / 10000 : ℝ) / (8 * Real.pi) * (5 - 2 / 5) * (1 + 1 / (10 : ℝ) ^ 2) <
        (8702 / 10000 : ℝ) / (8 * Real.pi) * (5 - 2 / 5) * (1 + 1 / (2 : ℝ) ^ 2) := by
      have hpos : 0 < (8702 / 10000 : ℝ) / (8 * Real.pi) * (5 - 2 / 5) := by positivity
      nlinarith
    linarith
  have hpiLo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpiHi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  -- Elementary log bounds via (1 - 1/x <= ln x <= x - 1) and cube splitting
  have hlog_ge_cube : ∀ (x r : ℝ), 0 < r → r ^ 3 ≤ x → 3 * (1 - r⁻¹) ≤ Real.log x := by
    intro x r hr hrx
    have h1 := Real.one_sub_inv_le_log_of_pos hr
    have h2 : Real.log (r ^ 3) ≤ Real.log x := Real.log_le_log (by positivity) hrx
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hlog_le_cube : ∀ (x r : ℝ), 0 < x → x ≤ r ^ 3 → Real.log x ≤ 3 * (r - 1) := by
    intro x r hx hxr
    have hr : 0 < r := by
      by_contra h; push Not at h
      have : r ^ 3 ≤ 0 := by nlinarith [sq_nonneg r]
      linarith
    have h1 := Real.log_le_sub_one_of_pos hr
    have h2 : Real.log x ≤ Real.log (r ^ 3) := Real.log_le_log hx hxr
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hL1lo : 9 / 13 ≤ Real.log ((25 : ℝ) / (56 / 5)) := by
    have := hlog_ge_cube ((25 : ℝ) / (56 / 5)) (13 / 10) (by norm_num) (by norm_num)
    linarith
  have hL1hi : Real.log ((25 : ℝ) / (56 / 5)) ≤ 93 / 100 := by
    have := hlog_le_cube ((25 : ℝ) / (56 / 5)) (131 / 100) (by norm_num) (by norm_num)
    linarith
  have hL2lo : 1 / 2 ≤ Real.log ((1384 / 25 : ℝ) / 25) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (1384 / 25) / 25 by norm_num)
    linarith
  have hL2hi : Real.log ((1384 / 25 : ℝ) / 25) ≤ 93 / 100 := by
    have := hlog_le_cube ((1384 / 25 : ℝ) / 25) (131 / 100) (by norm_num) (by norm_num)
    linarith
  have hL3lo : 1 / 4 ≤ Real.log ((56 / 5 : ℝ) / (42 / 5)) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (56 / 5) / (42 / 5) by norm_num)
    linarith
  have hL3hi : Real.log ((56 / 5 : ℝ) / (42 / 5)) ≤ 1 / 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (56 / 5) / (42 / 5) by norm_num)
    linarith
  have hL4lo : 0 ≤ Real.log ((57 : ℝ) / (1384 / 25)) :=
    Real.log_nonneg (by norm_num)
  have hL4hi : Real.log ((57 : ℝ) / (1384 / 25)) ≤ 3 / 100 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 57 / (1384 / 25) by norm_num)
    linarith
  have hytLo : (345 / 10000 : ℝ) < (8702 / 10000 : ℝ) / (8 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hytHi : (8702 / 10000 : ℝ) / (8 * Real.pi) < (347 / 10000 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hArgBounds :
      (51 / 100 : ℝ) <
        (8 / 9 : ℝ) * Real.log ((25 : ℝ) / (56 / 5)) +
        (-(10 / 99 : ℝ)) * Real.log ((1384 / 25 : ℝ) / 25) +
        (4 / 7 : ℝ) * Real.log ((56 / 5 : ℝ) / (42 / 5)) +
        (-(10 / 41 : ℝ)) * Real.log ((57 : ℝ) / (1384 / 25)) -
        (8702 / 10000 : ℝ) / (8 * Real.pi) * (5 - 2 / 5) * (1 + 1 / (10 : ℝ) ^ 2) +
        (3 / 2 : ℝ) * ((8702 / 10000 : ℝ) / (8 * Real.pi)) * (2 / 5) ∧
      (8 / 9 : ℝ) * Real.log ((25 : ℝ) / (56 / 5)) +
        (-(10 / 99 : ℝ)) * Real.log ((1384 / 25 : ℝ) / 25) +
        (4 / 7 : ℝ) * Real.log ((56 / 5 : ℝ) / (42 / 5)) +
        (-(10 / 41 : ℝ)) * Real.log ((57 : ℝ) / (1384 / 25)) -
        (8702 / 10000 : ℝ) / (8 * Real.pi) * (5 - 2 / 5) * (1 + 1 / (10 : ℝ) ^ 2) +
        (3 / 2 : ℝ) * ((8702 / 10000 : ℝ) / (8 * Real.pi)) * (2 / 5) < 832 / 1000 := by
    constructor <;> linarith
  have hValEq : btauRatioOneLoopDerived 25 5 (2 / 5) 10 =
      Real.exp (
        (8 / 9 : ℝ) * Real.log ((25 : ℝ) / (56 / 5)) +
        (-(10 / 99 : ℝ)) * Real.log ((1384 / 25 : ℝ) / 25) +
        (4 / 7 : ℝ) * Real.log ((56 / 5 : ℝ) / (42 / 5)) +
        (-(10 / 41 : ℝ)) * Real.log ((57 : ℝ) / (1384 / 25)) -
        (8702 / 10000 : ℝ) / (8 * Real.pi) * (5 - 2 / 5) * (1 + 1 / (10 : ℝ) ^ 2) +
        (3 / 2 : ℝ) * ((8702 / 10000 : ℝ) / (8 * Real.pi)) * (2 / 5)) := by
    unfold btauRatioOneLoopDerived
    rw [hexp.1, hexp.2.1, hexp.2.2.1, hexp.2.2.2, hM0, hM2, hS0, hS2, hyt2]
    norm_num
  have hExpLo : (3 / 2 : ℝ) < btauRatioOneLoopDerived 25 5 (2 / 5) 10 := by
    rw [hValEq]
    have h1 := Real.add_one_le_exp (51 / 100 : ℝ)
    have h2 := Real.exp_lt_exp.mpr hArgBounds.1
    linarith
  have hExpHi : btauRatioOneLoopDerived 25 5 (2 / 5) 10 < 5 / 2 := by
    rw [hValEq]
    have h2 := Real.exp_lt_exp.mpr hArgBounds.2
    have hstep : Real.exp (104 / 1000 : ℝ) ≤ (1000 / 896 : ℝ) := by
      have hneg := Real.add_one_le_exp (-(104 / 1000 : ℝ))
      rw [Real.exp_neg] at hneg
      have hpos : (0 : ℝ) < (Real.exp (104 / 1000 : ℝ))⁻¹ := by positivity
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < -(104 / 1000 : ℝ) + 1) hneg
      rw [inv_inv] at hinv
      linarith
    have hpow : Real.exp (832 / 1000 : ℝ) ≤ (1000 / 896 : ℝ) ^ 8 := by
      have heq : Real.exp (832 / 1000 : ℝ) = (Real.exp (104 / 1000 : ℝ)) ^ 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [heq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hstep 8
    have hnum : ((1000 / 896 : ℝ) ^ 8) < 5 / 2 := by norm_num
    linarith
  exact ⟨hexp, hmono, hExpLo, hExpHi⟩

/-! ## 2. Block-Triangular Strict Derivative & Exact `Obs 4` / `Obs 1` `paramsOn` Theorem -/

private lemma susyFreeObs4Domain_isOpen : IsOpen susyFreeObs4Domain :=
  (susyFreeDomain_isOpen.preimage
    (continuous_pi fun k : Fin 3 => by fin_cases k <;> exact continuous_apply _)).inter <|
  (isOpen_lt continuous_const (continuous_apply 0)).inter <|
  (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_const.mul ((continuous_apply 1).sub (continuous_apply 2))))).inter <|
  (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_const.mul ((continuous_apply 1).sub (continuous_apply 2))))).inter <|
  (isOpen_lt continuous_const (((continuous_apply 0).add (continuous_const.mul ((continuous_apply 1).sub (continuous_apply 2)))).add (continuous_const.mul (continuous_apply 2)))).inter <|
  (isOpen_lt continuous_const (((continuous_apply 0).add (continuous_const.mul ((continuous_apply 1).sub (continuous_apply 2)))).add (continuous_const.mul (continuous_apply 2)))).inter
  (isOpen_lt continuous_const (continuous_apply 3))

private lemma susyFreeObs4_hasStrictFDerivAt_of_mem {x : Fin 4 → ℝ} (hx : x ∈ susyFreeObs4Domain) :
    ∃ (J : Matrix (Fin 4) (Fin 4) ℝ),
      HasStrictFDerivAt susyFreeObs4Map (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x ∧
      J.det ≠ 0 := by
  set x3 : Fin 3 → ℝ := ![x 0, x 1, x 2]
  have hx3 : x3 ∈ susyFreeDomain := hx.1
  have haG : 0 < x 0 := hx.2.1
  have ha1S : 0 < x 0 + bMSSMReal 0 * (x 1 - x 2) := hx.2.2.1
  have ha3S : 0 < x 0 + bMSSMReal 2 * (x 1 - x 2) := hx.2.2.2.1
  have ha1Z : 0 < x 0 + bMSSMReal 0 * (x 1 - x 2) + bSMReal 0 * x 2 := hx.2.2.2.2.1
  have ha3Z : 0 < x 0 + bMSSMReal 2 * (x 1 - x 2) + bSMReal 2 * x 2 := hx.2.2.2.2.2.1
  have htb : 0 < x 3 := hx.2.2.2.2.2.2
  have hgt : 0 < x 1 - x 2 := by
    have h := hx3.2.1; simp only [x3, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
  have ha3 : susyFreeInvAlpha x3 ∈ PosInvAlpha := hx3.2.2
  set Jg : Matrix (Fin 3) (Fin 3) ℝ := gaugeObsJacobian (susyFreeInvAlpha x3) * susyFreeLinMat
  have hdetJg : Jg.det ≠ 0 := by
    rw [Matrix.det_mul, susyFreeLinMat_det]
    exact mul_ne_zero (gaugeObsJacobian_det_ne_zero ha3) (by norm_num)
  let q0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  let q1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
  let q2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2
  let q3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  -- Strict derivatives of linear running functions aG, a1S, a3S, a1Z, a3Z (independent of x 3)
  have hDaG := q0.hasStrictFDerivAt (x := x)
  have hD12 := (q1.hasStrictFDerivAt (x := x)).sub (q2.hasStrictFDerivAt (x := x))
  have hDa1S := hDaG.add (hD12.const_mul (bMSSMReal 0))
  have hDa3S := hDaG.add (hD12.const_mul (bMSSMReal 2))
  have hDa1Z := hDa1S.add ((q2.hasStrictFDerivAt (x := x)).const_mul (bSMReal 0))
  have hDa3Z := hDa3S.add ((q2.hasStrictFDerivAt (x := x)).const_mul (bSMReal 2))
  -- Gauge log terms (using log(u / v) = log u - log v for clean linear derivatives)
  have hLogG  := (Real.hasStrictDerivAt_log haG.ne').comp_hasStrictFDerivAt x hDaG
  have hLog1S := (Real.hasStrictDerivAt_log ha1S.ne').comp_hasStrictFDerivAt x hDa1S
  have hLog3S := (Real.hasStrictDerivAt_log ha3S.ne').comp_hasStrictFDerivAt x hDa3S
  have hLog1Z := (Real.hasStrictDerivAt_log ha1Z.ne').comp_hasStrictFDerivAt x hDa1Z
  have hLog3Z := (Real.hasStrictDerivAt_log ha3Z.ne').comp_hasStrictFDerivAt x hDa3Z
  have hGaugeLog :=
    ((((hLogG.sub hLog3S).const_mul (-(16 / 3 : ℝ) / (2 * bMSSMReal 2))).add
      ((hLog1S.sub hLogG).const_mul (-(4 / 3 : ℝ) / (2 * bMSSMReal 0)))).add
      ((hLog3S.sub hLog3Z).const_mul (-(8 : ℝ) / (2 * bSMReal 2)))).add
      ((hLog1Z.sub hLog1S).const_mul (-(2 : ℝ) / (2 * bSMReal 0)))
  -- Top Yukawa terms (with explicit derivative on q3)
  let ytC : ℝ := (pdg2024BTauMSbarAtMt.ytsq : ℝ) / (8 * Real.pi)
  have hytCPos : 0 < ytC := by
    have : (0 : ℝ) < (pdg2024BTauMSbarAtMt.ytsq : ℝ) := by unfold pdg2024BTauMSbarAtMt; norm_num
    positivity
  have hSq := (q3.hasStrictFDerivAt (x := x)).mul (q3.hasStrictFDerivAt (x := x))
  have hInvSq := (hasStrictDerivAt_inv (by positivity : (x 3 * x 3) ≠ 0)).comp_hasStrictFDerivAt x hSq
  have hOnePlus := (hasStrictFDerivAt_const (1 : ℝ) x).add hInvSq
  have hYtMSSM := (hD12.const_mul ytC).mul hOnePlus
  have hYtSM := (q2.hasStrictFDerivAt (x := x)).const_mul ((3 / 2 : ℝ) * ytC)
  have hExpRaw := ((hGaugeLog.sub hYtMSSM).add hYtSM).exp
  -- Match the raw function to btauRatioOneLoopDerived on a neighborhood of x and evaluate ∂/∂(tan β)
  have hbtPair : ∃ Lbt : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun y : Fin 4 → ℝ => btauRatioOneLoopDerived (y 0) (y 1) (y 2) (y 3)) Lbt x ∧
      0 < Lbt (Pi.single 3 (1 : ℝ)) := by
    refine ⟨_, hExpRaw.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [susyFreeObs4Domain_isOpen.mem_nhds hx] with y hy
      have h0 : 0 < y 0 := hy.2.1
      have h1S : 0 < y 0 + bMSSMReal 0 * (y 1 - y 2) := hy.2.2.1
      have h3S : 0 < y 0 + bMSSMReal 2 * (y 1 - y 2) := hy.2.2.2.1
      have h1Z : 0 < y 0 + bMSSMReal 0 * (y 1 - y 2) + bSMReal 0 * y 2 := hy.2.2.2.2.1
      have h3Z : 0 < y 0 + bMSSMReal 2 * (y 1 - y 2) + bSMReal 2 * y 2 := hy.2.2.2.2.2.1
      dsimp only [btauRatioOneLoopDerived, Function.comp_apply, Pi.add_apply, Pi.sub_apply,
        Pi.mul_apply, q0, q1, q2, q3, ContinuousLinearMap.proj_apply, ytC]
      rw [Real.log_div h0.ne' h3S.ne', Real.log_div h1S.ne' h0.ne',
          Real.log_div h3S.ne' h3Z.ne', Real.log_div h1Z.ne' h1S.ne']
      congr 1; simp only [one_div, pow_two]
    · simp only [smul_apply, add_apply, sub_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Function.comp_apply, q0, q1, q2, q3, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_self, add_zero,
        zero_add, zero_sub, mul_one, neg_mul, mul_neg, neg_neg]
      exact mul_pos (Real.exp_pos _) (by positivity)
  rcases hbtPair with ⟨Lbt, hbt, hd3Pos⟩
  -- Assemble block-triangular 4x4 Jacobian J4
  let J4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then Jg ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else Lbt (Pi.single j (1 : ℝ))
  let proj3L : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin 3 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (Fin.castSucc k)
  have hproj3 : HasStrictFDerivAt (fun y : Fin 4 → ℝ => (![y 0, y 1, y 2] : Fin 3 → ℝ)) proj3L x :=
    hasStrictFDerivAt_pi.mpr fun k => by
      fin_cases k <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) _).hasStrictFDerivAt
  have hG3 := ((gaugeObsOfInvAlpha_hasStrictFDerivAt ha3).comp x3
    (susyFreeInvAlpha_hasStrictFDerivAt x3)).comp x hproj3
  have hFDeriv4 : HasStrictFDerivAt susyFreeObs4Map
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)) x := by
    have hpi : HasStrictFDerivAt susyFreeObs4Map
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
            (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4))) x := by
      refine hasStrictFDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · have h0 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasStrictFDerivAt).comp x hG3
        have hEq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
            (((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian (susyFreeInvAlpha x3)))).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat))).comp proj3L) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)) := by
          ext v; simp [J4, Jg, proj3L, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, Fin.sum_univ_three]
        rw [hEq] at h0; exact h0
      · have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasStrictFDerivAt).comp x hG3
        have hEq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp
            (((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian (susyFreeInvAlpha x3)))).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat))).comp proj3L) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)) := by
          ext v; simp [J4, Jg, proj3L, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, Fin.sum_univ_three]
        rw [hEq] at h1; exact h1
      · have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasStrictFDerivAt).comp x hG3
        have hEq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
            (((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gaugeObsJacobian (susyFreeInvAlpha x3)))).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin susyFreeLinMat))).comp proj3L) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)) := by
          ext v; simp [J4, Jg, proj3L, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, Fin.sum_univ_three]
        rw [hEq] at h2; exact h2
      · have hEq : Lbt =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)) := by
          ext v
          have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℝ) := by
            funext k; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          simp [map_sum, map_smul, J4, Matrix.mulVec, dotProduct, mul_comm]
        rw [hEq] at hbt; exact hbt
    have hpiEq : (ContinuousLinearMap.pi fun i : Fin 4 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4))) =
        LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4) := by
      ext v i; simp
    rwa [hpiEq] at hpi
  have hdet4 : J4.det = Lbt (Pi.single 3 (1 : ℝ)) * Jg.det := by
    rw [Matrix.det_succ_column J4 3]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : J4 0 3 = 0 := by simp [J4]
    have h1 : J4 1 3 = 0 := by simp [J4]
    have h2 : J4 2 3 = 0 := by simp [J4]
    have h3 : J4 3 3 = Lbt (Pi.single 3 (1 : ℝ)) := by simp [J4]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hsub3 : J4.submatrix (Fin.succAbove 3) (Fin.succAbove 3) = Jg := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.succAbove, J4]
    rw [h0, h1, h2, h3, hv3, hsub3]; norm_num
  exact ⟨J4, hFDeriv4, by rw [hdet4]; exact mul_ne_zero hd3Pos.ne' hdetJg⟩

private lemma witness4_mem : (![25, 5, 2 / 5, 10] : Fin 4 → ℝ) ∈ susyFreeObs4Domain := by
  rcases b_vals_real with ⟨⟨hM0, _, hM2⟩, ⟨hS0, _, hS2⟩⟩
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_, by simp⟩
  · convert susyWitness_mem.1 using 1; funext j; fin_cases j <;> simp [susyWitness3]
  · simp [hM0]; norm_num
  · simp [hM2]; norm_num
  · simp [hM0, hS0]; norm_num
  · simp [hM2, hS2]; norm_num

/-- **Exact `Obs 4 = (α_em⁻¹, sin²θ_W, α_s, y_b / y_τ)` `tan β` & `Δ_b` Theorem (Derived 1-Loop Map):**
1. Fixed `M_SUSY`, fixed `tan β`, `Δ_b = 0`: `paramsOn = 2`, `predictionsOn = 2`, `volume = 0`.
2. Fixed `M_SUSY`, free `tan β`, `Δ_b = 0`: `paramsOn = 3`, `predictionsOn = 1`, `volume = 0`.
3. Free `M_SUSY`, free `tan β`, `Δ_b = 0`: `paramsOn = 4`, `predictionsOn = 0`, `volume ≠ 0`.
4. Freeing `Δ_b` at fixed `(M_SUSY, tan β)` (`r0 > 0`) sweeps an open interval of `y_b / y_τ`
   (`paramsOn = 1`, `predictionsOn = 0`, `volume ≠ 0` on `Obs 1`). -/
theorem susy_su5_obs4_tanBeta_paramsOn :
    (paramsOn (susyFixedBothObs4Map (2 / 5) 10) (susyFixedBothObs4Domain (2 / 5) 10) = 2 ∧
     predictionsOn (susyFixedBothObs4Map (2 / 5) 10) (susyFixedBothObs4Domain (2 / 5) 10) = 2 ∧
     volume (susyFixedBothObs4Map (2 / 5) 10 '' susyFixedBothObs4Domain (2 / 5) 10) = 0) ∧
    (paramsOn (susyFixedMSusyFreeTanBObs4Map (2 / 5)) (susyFixedMSusyFreeTanBDomain (2 / 5)) = 3 ∧
     predictionsOn (susyFixedMSusyFreeTanBObs4Map (2 / 5)) (susyFixedMSusyFreeTanBDomain (2 / 5)) = 1 ∧
     volume (susyFixedMSusyFreeTanBObs4Map (2 / 5) '' susyFixedMSusyFreeTanBDomain (2 / 5)) = 0) ∧
    (paramsOn susyFreeObs4Map susyFreeObs4Domain = 4 ∧
     predictionsOn susyFreeObs4Map susyFreeObs4Domain = 0 ∧
     volume (susyFreeObs4Map '' susyFreeObs4Domain) ≠ 0) ∧
    (∀ r0 : ℝ, 0 < r0 →
      paramsOn (deltaBThresholdMap r0) {x : Fin 1 → ℝ | -1 / 2 < x 0 ∧ x 0 < 1 / 2} = 1 ∧
      predictionsOn (deltaBThresholdMap r0) {x : Fin 1 → ℝ | -1 / 2 < x 0 ∧ x 0 < 1 / 2} = 0 ∧
      volume (deltaBThresholdMap r0 '' {x : Fin 1 → ℝ | -1 / 2 < x 0 ∧ x 0 < 1 / 2}) ≠ 0) := by
  rcases susyFreeObs4_hasStrictFDerivAt_of_mem witness4_mem with ⟨J4, hFD4, hdet4⟩
  have hJ4inj : Function.Injective (Matrix.mulVecLin J4) := by
    intro a b hab
    have h := congrArg (J4⁻¹ *ᵥ ·) hab
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J4 (isUnit_iff_ne_zero.mpr hdet4)] using h
  -- Part 3: Free M_SUSY, free tanBeta -> paramsOn = 4, predictionsOn = 0, volume != 0
  have hsurj4 : LinearMap.range ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4) :
      (Fin 4 → ℝ) →L[ℝ] Obs 4) : (Fin 4 → ℝ) →ₗ[ℝ] Obs 4) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro w; refine ⟨J4⁻¹ *ᵥ w, ?_⟩
    show J4 *ᵥ (J4⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J4 (isUnit_iff_ne_zero.mpr hdet4), Matrix.one_mulVec]
  have hnhds4 : susyFreeObs4Map '' susyFreeObs4Domain ∈ 𝓝 (susyFreeObs4Map ![25, 5, 2 / 5, 10]) :=
    (hFD4.map_nhds_eq_of_surj hsurj4) ▸ image_mem_map (susyFreeObs4Domain_isOpen.mem_nhds witness4_mem)
  have hVol4 : volume (susyFreeObs4Map '' susyFreeObs4Domain) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds (μ := volume) hnhds4).ne'
  have hP4 : paramsOn susyFreeObs4Map susyFreeObs4Domain = 4 := paramDim_eq_of_mem_nhds hnhds4
  -- Part 1: Fixed M_SUSY, fixed tanBeta -> paramsOn = 2, predictionsOn = 2, volume = 0
  have hP1 : paramsOn (susyFixedBothObs4Map (2 / 5) 10) (susyFixedBothObs4Domain (2 / 5) 10) = 2 := by
    have hDiff : DifferentiableOn ℝ (susyFixedBothObs4Map (2 / 5) 10) (susyFixedBothObs4Domain (2 / 5) 10) := by
      intro x hx
      rcases susyFreeObs4_hasStrictFDerivAt_of_mem hx with ⟨_, hFD, _⟩
      have hlift : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => (![y 0, y 1, 2 / 5, 10] : Fin 4 → ℝ)) x :=
        differentiableAt_pi.mpr fun k => by fin_cases k <;> simp [differentiableAt_apply, differentiableAt_const]
      exact (hFD.differentiableAt.comp x hlift).differentiableWithinAt
    have hUp : paramsOn (susyFixedBothObs4Map (2 / 5) 10) (susyFixedBothObs4Domain (2 / 5) 10) ≤ 2 :=
      paramsOn_le_of_factorOn _ hDiff id (mapsTo_id _)
    have hOpen2 : IsOpen (susyFixedBothObs4Domain (2 / 5) 10) :=
      susyFreeObs4Domain_isOpen.preimage (continuous_pi fun k : Fin 4 => by
        fin_cases k <;> simp [continuous_apply, continuous_const])
    have hw2 : (![25, 5] : Fin 2 → ℝ) ∈ susyFixedBothObs4Domain (2 / 5) 10 := by
      change (![25, 5, 2 / 5, 10] : Fin 4 → ℝ) ∈ susyFreeObs4Domain; exact witness4_mem
    set E2 : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0; 0, 0]
    have hlift2 : HasStrictFDerivAt (fun y : Fin 2 → ℝ => (![y 0, y 1, 2 / 5, 10] : Fin 4 → ℝ))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin E2)) ![25, 5] := by
      let L : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin E2)
      have hsum := (L.hasStrictFDerivAt (x := (![25, 5] : Fin 2 → ℝ))).add
        (hasStrictFDerivAt_const (![0, 0, 2 / 5, 10] : Fin 4 → ℝ) (![25, 5] : Fin 2 → ℝ))
      have hF : (⇑L + fun _ : Fin 2 → ℝ => (![0, 0, 2 / 5, 10] : Fin 4 → ℝ)) =
          fun y : Fin 2 → ℝ => (![y 0, y 1, 2 / 5, 10] : Fin 4 → ℝ) := by
        funext y i; fin_cases i <;> simp [L, E2, dotProduct, Fin.sum_univ_two]
      rw [hF, add_zero] at hsum; exact hsum
    have hFD2 : HasStrictFDerivAt (susyFixedBothObs4Map (2 / 5) 10)
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J4 * E2))) ![25, 5] := by
      have hcomp := hFD4.comp ![25, 5] hlift2
      have hL : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin E2)) =
          LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J4 * E2)) := by
        ext v i; simp [Matrix.mulVec_mulVec]
      rw [hL] at hcomp; exact hcomp
    have hinj2 : Function.Injective (Matrix.mulVecLin (J4 * E2)) := by
      intro u v huv
      have hEu : E2 *ᵥ u = E2 *ᵥ v := hJ4inj (by simpa [Matrix.mulVec_mulVec] using huv)
      funext j; fin_cases j
      · simpa [E2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEu 0
      · simpa [E2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEu 1
    have hLow : 2 ≤ paramsOn (susyFixedBothObs4Map (2 / 5) 10) (susyFixedBothObs4Domain (2 / 5) 10) := by
      have hr := matrix_rank_le_paramsOn hFD2 (hOpen2.mem_nhds hw2)
      rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj2] at hr
      simpa using hr
    exact le_antisymm hUp hLow
  -- Part 2: Fixed M_SUSY, free tanBeta -> paramsOn = 3, predictionsOn = 1, volume = 0
  have hP3 : paramsOn (susyFixedMSusyFreeTanBObs4Map (2 / 5)) (susyFixedMSusyFreeTanBDomain (2 / 5)) = 3 := by
    have hDiff3 : DifferentiableOn ℝ (susyFixedMSusyFreeTanBObs4Map (2 / 5))
        (susyFixedMSusyFreeTanBDomain (2 / 5)) := by
      intro x hx
      rcases susyFreeObs4_hasStrictFDerivAt_of_mem hx with ⟨_, hFD, _⟩
      have hlift : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => (![y 0, y 1, 2 / 5, y 2] : Fin 4 → ℝ)) x :=
        differentiableAt_pi.mpr fun k => by fin_cases k <;> simp [differentiableAt_apply, differentiableAt_const]
      exact (hFD.differentiableAt.comp x hlift).differentiableWithinAt
    have hUp3 : paramsOn (susyFixedMSusyFreeTanBObs4Map (2 / 5)) (susyFixedMSusyFreeTanBDomain (2 / 5)) ≤ 3 :=
      paramsOn_le_of_factorOn _ hDiff3 id (mapsTo_id _)
    have hOpen3 : IsOpen (susyFixedMSusyFreeTanBDomain (2 / 5)) :=
      susyFreeObs4Domain_isOpen.preimage (continuous_pi fun k : Fin 4 => by
        fin_cases k <;> simp [continuous_apply, continuous_const])
    have hw3 : (![25, 5, 10] : Fin 3 → ℝ) ∈ susyFixedMSusyFreeTanBDomain (2 / 5) := by
      change (![25, 5, 2 / 5, 10] : Fin 4 → ℝ) ∈ susyFreeObs4Domain; exact witness4_mem
    set E : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1]
    have hliftFD : HasStrictFDerivAt (fun y : Fin 3 → ℝ => (![y 0, y 1, 2 / 5, y 2] : Fin 4 → ℝ))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin E)) ![25, 5, 10] := by
      let L : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin E)
      have hsum := (L.hasStrictFDerivAt (x := (![25, 5, 10] : Fin 3 → ℝ))).add
        (hasStrictFDerivAt_const (![0, 0, 2 / 5, 0] : Fin 4 → ℝ) (![25, 5, 10] : Fin 3 → ℝ))
      have hF : (⇑L + fun _ : Fin 3 → ℝ => (![0, 0, 2 / 5, 0] : Fin 4 → ℝ)) =
          fun y : Fin 3 → ℝ => (![y 0, y 1, 2 / 5, y 2] : Fin 4 → ℝ) := by
        funext y i; fin_cases i <;> simp [L, E, dotProduct, Fin.sum_univ_three]
      rw [hF, add_zero] at hsum; exact hsum
    have hFD3 : HasStrictFDerivAt (susyFixedMSusyFreeTanBObs4Map (2 / 5))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J4 * E))) ![25, 5, 10] := by
      have hcomp := hFD4.comp ![25, 5, 10] hliftFD
      have hL : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J4)).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin E)) =
          LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J4 * E)) := by
        ext v i; simp [Matrix.mulVec_mulVec]
      rw [hL] at hcomp; exact hcomp
    have hinj3 : Function.Injective (Matrix.mulVecLin (J4 * E)) := by
      intro u v huv
      have hEu : E *ᵥ u = E *ᵥ v := hJ4inj (by simpa [Matrix.mulVec_mulVec] using huv)
      funext j; fin_cases j
      · simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hEu 0
      · simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hEu 1
      · simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hEu 3
    have hLow3 : 3 ≤ paramsOn (susyFixedMSusyFreeTanBObs4Map (2 / 5)) (susyFixedMSusyFreeTanBDomain (2 / 5)) := by
      have hr := matrix_rank_le_paramsOn hFD3 (hOpen3.mem_nhds hw3)
      rw [matrix_rank_eq_finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj3] at hr
      simpa using hr
    exact le_antisymm hUp3 hLow3
  -- Part 4: Free Delta_b on Obs 1 -> paramsOn = 1, predictionsOn = 0, volume != 0
  have hDeltaB : ∀ r0 : ℝ, 0 < r0 →
      paramsOn (deltaBThresholdMap r0) {x : Fin 1 → ℝ | -1 / 2 < x 0 ∧ x 0 < 1 / 2} = 1 ∧
      predictionsOn (deltaBThresholdMap r0) {x : Fin 1 → ℝ | -1 / 2 < x 0 ∧ x 0 < 1 / 2} = 0 ∧
      volume (deltaBThresholdMap r0 '' {x : Fin 1 → ℝ | -1 / 2 < x 0 ∧ x 0 < 1 / 2}) ≠ 0 := by
    intro r0 hr0
    set D : Set (Fin 1 → ℝ) := {x | -1 / 2 < x 0 ∧ x 0 < 1 / 2}
    have hOpenD : IsOpen D :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const)
    have h0D : (0 : Fin 1 → ℝ) ∈ D := by simp [D]; norm_num
    have hFD : HasStrictFDerivAt (deltaBThresholdMap r0) (r0 • ContinuousLinearMap.id ℝ (Obs 1)) 0 := by
      have hpi : HasStrictFDerivAt (deltaBThresholdMap r0)
          (ContinuousLinearMap.pi fun i : Fin 1 =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) i).comp
              (r0 • ContinuousLinearMap.id ℝ (Obs 1))) 0 := by
        refine hasStrictFDerivAt_pi.mpr fun i => ?_
        fin_cases i
        have h := ((hasStrictFDerivAt_const (1 : ℝ) (0 : Fin 1 → ℝ)).add
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasStrictFDerivAt)).const_mul r0
        have hEq : r0 • ((0 : (Fin 1 → ℝ) →L[ℝ] ℝ) +
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
              (r0 • ContinuousLinearMap.id ℝ (Obs 1)) := by
          ext v; simp
        rw [hEq] at h; exact h
      have hpiEq : (ContinuousLinearMap.pi fun i : Fin 1 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) i).comp
            (r0 • ContinuousLinearMap.id ℝ (Obs 1))) =
          r0 • ContinuousLinearMap.id ℝ (Obs 1) := by
        ext v i; simp
      rwa [hpiEq] at hpi
    have hsurj : LinearMap.range ((r0 • ContinuousLinearMap.id ℝ (Obs 1) :
        (Fin 1 → ℝ) →L[ℝ] Obs 1) : (Fin 1 → ℝ) →ₗ[ℝ] Obs 1) = ⊤ := by
      rw [LinearMap.range_eq_top]; intro w; refine ⟨r0⁻¹ • w, ?_⟩; ext i; simp [hr0.ne']
    have hnhds : deltaBThresholdMap r0 '' D ∈ 𝓝 (deltaBThresholdMap r0 0) :=
      (hFD.map_nhds_eq_of_surj hsurj) ▸ image_mem_map (hOpenD.mem_nhds h0D)
    have hP : paramsOn (deltaBThresholdMap r0) D = 1 := paramDim_eq_of_mem_nhds hnhds
    exact ⟨hP, by unfold predictionsOn; rw [hP], (Measure.measure_pos_of_mem_nhds (μ := volume) hnhds).ne'⟩
  refine ⟨⟨hP1, by unfold predictionsOn; rw [hP1],
      volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; rw [hP1]; norm_num)⟩,
    ⟨hP3, by unfold predictionsOn; rw [hP3],
      volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; rw [hP3]; norm_num)⟩,
    ⟨hP4, by unfold predictionsOn; rw [hP4], hVol4⟩, hDeltaB⟩

end EverythingIsALie.Occam.SUSYUnificationOccam
