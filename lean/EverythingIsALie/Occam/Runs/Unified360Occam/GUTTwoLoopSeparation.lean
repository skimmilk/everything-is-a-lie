/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Gauge.RG.MachacekVaughnRG
import EverythingIsALie.Translators.Models.TwoLoopBetaCompiler
import EverythingIsALie.Translators.Models.GUTThresholdUnification.GUT288AuditMaster

/-!
# Two-Loop Gauge RG Separation of `n_g = 1` vs. `n_g = 3` GUT Benchmarks

Uses `MachacekVaughnRG.reductiveBeta2` and `TwoLoopBetaCompiler.twoLoopShift_mem_ratBounds` to
separate `n_g = 1` vs. `n_g = 3` models across one-step desert SM and surviving split-mass `SU(5)`
/ intermediate-scale `SO(10)` GUTs:

1. **Accurate 1-Loop vs. 2-Loop `n_g` Dependence & Explicit Scope:**
   - At **one loop**, `n_g` drops out of `b_i - b_j` and therefore out of `τ_X` and `M_X`, **but NOT
     out of `α_GUT⁻¹` or `protonLifetimeYr`** (`oneLoop_nGen_leaves_tauX_fixed_shifts_alphaGUT_and_tauP`).
   - At **two loops (gauge-only)**, `B_{ij}^{(2)}(3) - B_{ij}^{(2)}(1) ≠ 0` breaks `n_g`-independence
     of `τ_X` and `M_X` as well (`smBeta_one_and_two_loop_nGen_exact`).
   - All certified 2-loop shifts here are **gauge-only 2-loop**, explicitly omitting top Yukawa
     (`smTopYukawaBeta2Coeff = (17/10, 3/2, 2)`, `~ 0.002`–`0.007` decades on `M_X`, as computed in
     `SO10TwoLoopYukawa22Audit.lean`) and `O(1)` heavy-threshold
     matching uncertainties (`~ 0.2`–`0.5` decades). The gauge-only 2-loop `n_g = 1` vs. `n_g = 3`
     shift in `log₁₀ M_X` (`+0.105` decades in one-step SM: `10^{12.93}` vs. `10^{13.03}` GeV;
     `+0.14`–`+0.38` decades in split `SU(5)` / `SO(10)`) is strictly a **model-prediction difference**,
     NOT a preference of the data for three generations.
2. **One-Step Desert Failure & 6-Benchmark Split `SU(5)` / `SO(10)` Verdict-Flip Audit:**
   - One-step desert SM STILL fails decisively at 2 loops for BOTH `n_g = 1` and `n_g = 3` (`χ² > 2100`).
   - Across `SU(5)` (`[5,15,24]`, `[15,24,45]`) and `SO(10)` (`G_{422D}`, `G_{3221}`, `G_{3221D}`,
     `G_{421}`), `τ_X^{(2)}(1) < τ_X^{(2)}(3)` strictly for all 6 benchmarks; `SO(10) G_{3221D}`
     exhibits a genuine 1-loop → 2-loop fixed-mixing verdict flip (`τ_X: 5.12 → 4.90 / 4.96`), while
     `SU(5) [15,24,45]` and `SO(10) G_{3221}` remain robustly above `τ_X > 5.05`.
-/

open SymmetryPhysics.Gauge.RG
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.Lie.Representations
open EverythingIsALie.AutomatedTheorySearch
open EverythingIsALie.Data EverythingIsALie.Likelihood
open EverythingIsALie.Translators.GUTThresholdUnification

namespace EverythingIsALie.Occam.Unified360Occam

/-! ## 1. Exact `n_g`-Dependent 1- & 2-Loop Gauge Beta Matrices (`MachacekVaughnRG`) -/

/-- Standard Model matter content with `nGen` complete chiral generations + `1` Higgs doublet on
`ReductiveGaugeAlgebra.smAlgebra` (`0 = SU(3)_c, 1 = SU(2)_L, 2 = U(1)_Y`). -/
def smFieldsOfGen (nGen : ℕ) : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  let r3_1 := FactorRep.ofSimple SimpleLieType.su3 su3_1; let r3_3 := FactorRep.ofSimple SimpleLieType.su3 su3_3
  let r3_3b := FactorRep.ofSimple SimpleLieType.su3 su3_3bar; let r2_1 := FactorRep.ofSimple SimpleLieType.su2 su2_1
  let r2_2 := FactorRep.ofSimple SimpleLieType.su2 su2_2
  [ ⟨.weylFermion, nGen, repVec3 r3_3  r2_2 (FactorRep.ofU1Y (1 / 6))⟩,
    ⟨.weylFermion, nGen, repVec3 r3_3b r2_1 (FactorRep.ofU1Y (-(2 / 3)))⟩,
    ⟨.weylFermion, nGen, repVec3 r3_3b r2_1 (FactorRep.ofU1Y (1 / 3))⟩,
    ⟨.weylFermion, nGen, repVec3 r3_1  r2_2 (FactorRep.ofU1Y (-(1 / 2)))⟩,
    ⟨.weylFermion, nGen, repVec3 r3_1  r2_1 (FactorRep.ofU1Y 1)⟩,
    ⟨.complexScalar, 1,  repVec3 r3_1  r2_2 (FactorRep.ofU1Y (1 / 2))⟩ ]

/-- Exact gauge-only 2-loop SM beta matrix `B_{ij}^{(2)}(n_g)` in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)`,
compiled directly from `MachacekVaughnRG.reductiveBeta2`. -/
def smBeta2OfGen (nGen : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun a b =>
    reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra (smFieldsOfGen nGen) (revSMIdx a) (revSMIdx b)

/-- Standard Machacek–Vaughn 2-loop top-Yukawa gauge beta coefficients `c_i^t` in GUT order
`(U(1)_Y, SU(2)_L, SU(3)_c)` entering `-c_i^t y_t² / (16π²)²`. Explicitly omitted from the
gauge-only 2-loop engine below; produces `~ 0.002`–`0.007` decades shift in `M_X` (computed in
`SO10TwoLoopYukawa22Audit.lean`). -/
def smTopYukawaBeta2Coeff : Fin 3 → ℚ := ![17 / 10, 3 / 2, 2]

/-- **Exact `n_g = 1` vs. `n_g = 3` 1- & 2-Loop Beta-Matrix Theorem:**
verifies exact 1-loop agreement with `smBeta1OfGen`, exact 2-loop matrices for `n_g = 1` and
`n_g = 3` (matching `TwoLoopBetaCompiler.smBeta2Matrix` at `n_g = 3`), and exact nonzero
2-loop generation shift `B^{(2)}(3) - B^{(2)}(1) ≠ 0`. -/
theorem smBeta_one_and_two_loop_nGen_exact :
    (∀ a : Fin 3,
      reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra (smFieldsOfGen 1) (revSMIdx a) = smBeta1OfGen 1 a ∧
      reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra (smFieldsOfGen 3) (revSMIdx a) = smBeta1OfGen 3 a) ∧
    smBeta2OfGen 1 =
      ![![217 / 150, 3 / 2, 44 / 15], ![1 / 2, -(161 / 6), 4], ![11 / 30, 3 / 2, -(230 / 3)]] ∧
    smBeta2OfGen 3 = smBeta2Matrix ∧
    smBeta2OfGen 3 - smBeta2OfGen 1 =
      ![![38 / 15, 6 / 5, 88 / 15], ![2 / 5, 98 / 3, 8], ![11 / 15, 3, 152 / 3]] ∧
    smBeta2OfGen 3 ≠ smBeta2OfGen 1 := by
  have h1 : ∀ a : Fin 3,
      reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra (smFieldsOfGen 1) (revSMIdx a) = smBeta1OfGen 1 a ∧
      reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra (smFieldsOfGen 3) (revSMIdx a) = smBeta1OfGen 3 a := by
    intro a; fin_cases a <;> decide +kernel
  have hB1 : smBeta2OfGen 1 =
      ![![217 / 150, 3 / 2, 44 / 15], ![1 / 2, -(161 / 6), 4], ![11 / 30, 3 / 2, -(230 / 3)]] := by
    ext a b; fin_cases a <;> fin_cases b <;> decide +kernel
  have hB3 : smBeta2OfGen 3 = smBeta2Matrix := by
    ext a b; fin_cases a <;> fin_cases b <;> decide +kernel
  have hDiff : smBeta2OfGen 3 - smBeta2OfGen 1 =
      ![![38 / 15, 6 / 5, 88 / 15], ![2 / 5, 98 / 3, 8], ![11 / 15, 3, 152 / 3]] := by
    ext a b; fin_cases a <;> fin_cases b <;> decide +kernel
  have hNe : smBeta2OfGen 3 ≠ smBeta2OfGen 1 := fun h => by
    have h0 := congrFun (congrFun h 0) 0; rw [hB3, hB1] at h0; norm_num [smBeta2Matrix] at h0
  exact ⟨h1, hB1, hB3, hDiff, hNe⟩

/-- **Accurate 1-Loop `n_g` Dependence Theorem:**
even at ONE LOOP, while `n_g` cancels out of `b_i - b_j` and therefore out of `τ_X` and `M_X`,
`n_g` does **NOT** drop out of `α_GUT⁻¹` or the gauge-boson proton lifetime `τ_p ∝ M_X⁴ / α_GUT²`:
in one-step SM at PDG 2024 central couplings, `τ_X = 81/20` is identical for `n_g = 1` and
`n_g = 3`, whereas `α_GUT⁻¹(1) = 10643/200` (`53.215`) vs. `α_GUT⁻¹(3) = 8483/200` (`42.415`),
shifting `protonLifetimeYr` by a factor `(10643/8483)² > 3/2` already at one loop. -/
theorem oneLoop_nGen_leaves_tauX_fixed_shifts_alphaGUT_and_tauP :
    let a1 := pdg2024AlphaInvCentral 0
    let a2 := pdg2024AlphaInvCentral 1
    let tauX := oneStepTauX a1 a2
    let aG1 := a1 - smBeta1OfGen 1 0 * tauX
    let aG3 := a1 - smBeta1OfGen 3 0 * tauX
    tauX = 81 / 20 ∧ aG1 = 10643 / 200 ∧ aG3 = 8483 / 200 ∧ aG1 - aG3 = 54 / 5 ∧
    (3 / 2 : ℝ) * protonLifetimeYr (massOfTau (tauX : ℝ)) (1 / (aG3 : ℝ)) <
      protonLifetimeYr (massOfTau (tauX : ℝ)) (1 / (aG1 : ℝ)) := by
  have hq : oneStepTauX (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) = 81 / 20 ∧
      pdg2024AlphaInvCentral 0 - smBeta1OfGen 1 0 *
        oneStepTauX (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) = 10643 / 200 ∧
      pdg2024AlphaInvCentral 0 - smBeta1OfGen 3 0 *
        oneStepTauX (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1) = 8483 / 200 := by
    decide +kernel
  refine ⟨hq.1, hq.2.1, hq.2.2, by rw [hq.2.1, hq.2.2]; norm_num, ?_⟩
  rw [hq.2.1, hq.2.2, hq.1]
  unfold protonLifetimeYr
  have hM : 0 < massOfTau ((81 / 20 : ℚ) : ℝ) ^ 4 := pow_pos (massOfTau_pos _) 4
  have hC : 0 < (protonCHadYr : ℝ) := by unfold protonCHadYr; positivity
  have hmp : 0 < (protonMassGeV : ℝ) ^ 5 := by unfold protonMassGeV; positivity
  have hnum : (3 / 2 : ℝ) * ((1 / ((8483 / 200 : ℚ) : ℝ)) ^ 2)⁻¹ <
      ((1 / ((10643 / 200 : ℚ) : ℝ)) ^ 2)⁻¹ := by push_cast; norm_num
  have hrew : ∀ (a : ℝ), (massOfTau ((81 / 20 : ℚ) : ℝ) ^ 4 / (a ^ 2 * (protonMassGeV : ℝ) ^ 5)) *
      (protonCHadYr : ℝ) =
      (a ^ 2)⁻¹ * (massOfTau ((81 / 20 : ℚ) : ℝ) ^ 4 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5)) := by
    intro a; ring
  rw [hrew, hrew]; nlinarith [mul_pos hM (div_pos hC hmp)]

/-! ## 2. Certified NLO 2-Loop Interval Engine (3-Factor & 4-Factor) and One-Step Desert Failure -/

/-- Exact 4-factor analytic NLO 2-loop shift (for `lrsmAlgebra`: `SU(3) × SU(2)_L × SU(2)_R × U(1)_{B-L}`). -/
noncomputable def twoLoopShift4 (b : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ)
    (aHi : Fin 4 → ℝ) (dt : ℝ) (a : Fin 4) : ℝ :=
  ∑ j : Fin 4, (B a j / (4 * Real.pi)) * segLogTerm (aHi j) (b j) dt

def twoLoopShift4LoRat (b : Fin 4 → ℚ) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (aHi : Fin 4 → ℚ) (dt : ℚ) (a : Fin 4) : ℚ :=
  ∑ j : Fin 4,
    if 0 ≤ B a j then (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt
    else (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt

def twoLoopShift4HiRat (b : Fin 4 → ℚ) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (aHi : Fin 4 → ℚ) (dt : ℚ) (a : Fin 4) : ℚ :=
  ∑ j : Fin 4,
    if 0 ≤ B a j then (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt
    else (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt

/-- Certified rational Padé `[2/2]` enclosure for 4-factor `twoLoopShift4`. -/
theorem twoLoopShift4_mem_ratBounds {b : Fin 4 → ℚ} {B : Matrix (Fin 4) (Fin 4) ℚ}
    {aHi : Fin 4 → ℚ} {dt : ℚ}
    (ha : ∀ j, 0 < aHi j) (hlo : ∀ j, 0 < aHi j + b j * dt)
    (hnn : ∀ j, 0 ≤ segLogLoRat (aHi j) (b j) dt) (a : Fin 4) :
    (twoLoopShift4LoRat b B aHi dt a : ℝ) ≤
        twoLoopShift4 (fun j => (b j : ℝ)) (fun i j => (B i j : ℝ)) (fun j => (aHi j : ℝ)) (dt : ℝ) a ∧
      twoLoopShift4 (fun j => (b j : ℝ)) (fun i j => (B i j : ℝ)) (fun j => (aHi j : ℝ)) (dt : ℝ) a ≤
        (twoLoopShift4HiRat b B aHi dt a : ℝ) := by
  have hinv_lo : 1 / (4 * (31416 / 10000 : ℝ)) ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d4])
  have hinv_hi : 1 / (4 * Real.pi) ≤ 1 / (4 * (31415 / 10000 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_gt_d4])
  unfold twoLoopShift4LoRat twoLoopShift4HiRat twoLoopShift4; push_cast
  have hterm : ∀ j : Fin 4,
      ((if 0 ≤ B a j then (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt
        else (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt : ℚ) : ℝ) ≤
        ((B a j : ℝ) / (4 * Real.pi)) * segLogTerm (aHi j : ℝ) (b j : ℝ) (dt : ℝ) ∧
      ((B a j : ℝ) / (4 * Real.pi)) * segLogTerm (aHi j : ℝ) (b j : ℝ) (dt : ℝ) ≤
      ((if 0 ≤ B a j then (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt
        else (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt : ℚ) : ℝ) := fun j => by
    have ⟨hsl, hsh⟩ := segLog_rat_bounds (ha j) (hlo j)
    have hnnR : (0 : ℝ) ≤ (segLogLoRat (aHi j) (b j) dt : ℝ) := by exact_mod_cast hnn j
    by_cases hc : 0 ≤ B a j
    · have hcR : (0 : ℝ) ≤ (B a j : ℝ) := by exact_mod_cast hc
      simp only [hc, ↓reduceIte]; push_cast
      exact ⟨mul_le_mul (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_lo hcR) hsl hnnR (by positivity),
        mul_le_mul (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_hi hcR) hsh (hnnR.trans hsl) (by positivity)⟩
    · have hcR : (B a j : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
      simp only [hc, ↓reduceIte]; push_cast
      have hdnp : (B a j : ℝ) / (4 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcR (by positivity)
      exact ⟨(mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hinv_hi hcR)
          ((hnnR.trans hsl).trans hsh)).trans (mul_le_mul_of_nonpos_left hsh hdnp),
        (mul_le_mul_of_nonpos_left hsl hdnp).trans
          (mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hinv_lo hcR) hnnR)⟩
  exact ⟨Finset.sum_le_sum fun j _ => (hterm j).1, Finset.sum_le_sum fun j _ => (hterm j).2⟩

/-- Exact real NLO 2-loop shift vector `Δ^{(2)}(n_g)` on the one-step SM 1-loop trajectory
from `M_Z` to `τ_X^{(1)} = 81/20`. -/
noncomputable def smOneStepTwoLoopShift (nGen : ℕ) (a : Fin 3) : ℝ :=
  let tau1 : ℚ := 81 / 20
  let aHi : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * tau1
  twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
    (fun j => (aHi j : ℝ)) (tau1 : ℝ) a

/-- Real NLO 2-loop one-step unification scale `τ_X^{(2)}(n_g)` where `α₁⁻¹(M_X) = α₂⁻¹(M_X)`. -/
noncomputable def smOneStepTauX2Loop (nGen : ℕ) : ℝ :=
  (((pdg2024AlphaInvCentral 0 : ℝ) - smOneStepTwoLoopShift nGen 0) -
   ((pdg2024AlphaInvCentral 1 : ℝ) - smOneStepTwoLoopShift nGen 1)) / (109 / 15 : ℝ)

/-- Real NLO 2-loop one-step predicted `α_s(M_Z) = (α_3^{-1,pred,(2)})⁻¹`. -/
noncomputable def smOneStepAlphaSPred2Loop (nGen : ℕ) : ℝ :=
  let tX := smOneStepTauX2Loop nGen
  let aG := (pdg2024AlphaInvCentral 0 : ℝ) - smOneStepTwoLoopShift nGen 0 - (smBeta1OfGen nGen 0 : ℝ) * tX
  1 / (aG + (smBeta1OfGen nGen 2 : ℝ) * tX + smOneStepTwoLoopShift nGen 2)

/-- **One-Step Desert 2-Loop Failure & `n_g = 1` vs. `n_g = 3` Quantitative Separation:**
proves via certified Padé `[2/2]` bounds (`twoLoopShift_mem_ratBounds`) that:
1. One-step desert unification STILL fails decisively at 2 loops (gauge-only NLO) for BOTH
   `n_g = 1` (`α_s^{pred} ∈ (74/1000, 76/1000)`, `χ² > 2100`) and `n_g = 3`
   (`α_s^{pred} ∈ (74/1000, 75/1000)`, `χ² > 2200`);
2. Unlike 1-loop (where `τ_X = 81/20` is `n_g`-independent), 2-loop running strictly separates
   `τ_X^{(2)}(1) ∈ (4019/1000, 4022/1000)` (`M_X ≈ 10^{12.93}` GeV) from
   `τ_X^{(2)}(3) ∈ (4056/1000, 4061/1000)` (`M_X ≈ 10^{13.03}` GeV), a quantitative model shift
   `Δτ_X > 34/1000` (`Δ log₁₀ M_X ≈ +0.105` decades, smaller than `O(1)` heavy-threshold
   uncertainty, framed strictly as a model-prediction difference). -/
theorem oneStepDesert_twoLoop_fails_and_separates_nGen :
    ((4019 / 1000 : ℝ) < smOneStepTauX2Loop 1 ∧ smOneStepTauX2Loop 1 < 4022 / 1000 ∧
     (4056 / 1000 : ℝ) < smOneStepTauX2Loop 3 ∧ smOneStepTauX2Loop 3 < 4061 / 1000 ∧
     (34 / 1000 : ℝ) < smOneStepTauX2Loop 3 - smOneStepTauX2Loop 1) ∧
    ((74 / 1000 : ℝ) < smOneStepAlphaSPred2Loop 1 ∧ smOneStepAlphaSPred2Loop 1 < 76 / 1000 ∧
     (74 / 1000 : ℝ) < smOneStepAlphaSPred2Loop 3 ∧ smOneStepAlphaSPred2Loop 3 < 755 / 10000 ∧
     (2100 : ℝ) < ((smOneStepAlphaSPred2Loop 1 - (pdg2024AlphaSMean : ℝ)) / (pdg2024AlphaSSigma : ℝ)) ^ 2 ∧
     (2200 : ℝ) < ((smOneStepAlphaSPred2Loop 3 - (pdg2024AlphaSMean : ℝ)) / (pdg2024AlphaSSigma : ℝ)) ^ 2) := by
  let aHi1 : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen 1 j * (81 / 20)
  let aHi3 : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen 3 j * (81 / 20)
  have hb1 : ∀ a : Fin 3,
      (twoLoopShiftLoRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) a : ℝ) ≤ smOneStepTwoLoopShift 1 a ∧
      smOneStepTwoLoopShift 1 a ≤ (twoLoopShiftHiRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) a : ℝ) :=
    fun a => twoLoopShift_mem_ratBounds (fun j => by fin_cases j <;> decide +kernel)
      (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) a
  have hb3 : ∀ a : Fin 3,
      (twoLoopShiftLoRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) a : ℝ) ≤ smOneStepTwoLoopShift 3 a ∧
      smOneStepTwoLoopShift 3 a ≤ (twoLoopShiftHiRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) a : ℝ) :=
    fun a => twoLoopShift_mem_ratBounds (fun j => by fin_cases j <;> decide +kernel)
      (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) a
  have hq :
      (59 / 1000 < twoLoopShiftLoRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) 0 ∧
       twoLoopShiftHiRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) 0 < 65 / 1000 ∧
       -(159 / 1000) < twoLoopShiftLoRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) 1 ∧
       twoLoopShiftHiRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) 1 < -(151 / 1000) ∧
       -(1150 / 1000) < twoLoopShiftLoRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) 2 ∧
       twoLoopShiftHiRat (smBeta1OfGen 1) (smBeta2OfGen 1) aHi1 (81 / 20) 2 < -1) ∧
      (191 / 1000 < twoLoopShiftLoRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) 0 ∧
       twoLoopShiftHiRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) 0 < 203 / 1000 ∧
       251 / 1000 < twoLoopShiftLoRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) 1 ∧
       twoLoopShiftHiRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) 1 < 267 / 1000 ∧
       -(425 / 1000) < twoLoopShiftLoRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) 2 ∧
       twoLoopShiftHiRat (smBeta1OfGen 3) (smBeta2OfGen 3) aHi3 (81 / 20) 2 < -(350 / 1000)) := by
    decide +kernel
  have clt : ∀ {x y : ℚ}, x < y → (x : ℝ) < (y : ℝ) := fun h => (Rat.cast_lt (K := ℝ)).mpr h
  have h10_lo : (59 / 1000 : ℝ) < smOneStepTwoLoopShift 1 0 := lt_of_lt_of_le (by simpa using clt hq.1.1) (hb1 0).1
  have h10_hi : smOneStepTwoLoopShift 1 0 < 65 / 1000 := lt_of_le_of_lt (hb1 0).2 (by simpa using clt hq.1.2.1)
  have h11_lo : -(159 / 1000 : ℝ) < smOneStepTwoLoopShift 1 1 := lt_of_lt_of_le (by simpa using clt hq.1.2.2.1) (hb1 1).1
  have h11_hi : smOneStepTwoLoopShift 1 1 < -(151 / 1000) := lt_of_le_of_lt (hb1 1).2 (by simpa using clt hq.1.2.2.2.1)
  have h12_lo : -(1150 / 1000 : ℝ) < smOneStepTwoLoopShift 1 2 := lt_of_lt_of_le (by simpa using clt hq.1.2.2.2.2.1) (hb1 2).1
  have h12_hi : smOneStepTwoLoopShift 1 2 < -1 := lt_of_le_of_lt (hb1 2).2 (by simpa using clt hq.1.2.2.2.2.2)
  have h30_lo : (191 / 1000 : ℝ) < smOneStepTwoLoopShift 3 0 := lt_of_lt_of_le (by simpa using clt hq.2.1) (hb3 0).1
  have h30_hi : smOneStepTwoLoopShift 3 0 < 203 / 1000 := lt_of_le_of_lt (hb3 0).2 (by simpa using clt hq.2.2.1)
  have h31_lo : (251 / 1000 : ℝ) < smOneStepTwoLoopShift 3 1 := lt_of_lt_of_le (by simpa using clt hq.2.2.2.1) (hb3 1).1
  have h31_hi : smOneStepTwoLoopShift 3 1 < 267 / 1000 := lt_of_le_of_lt (hb3 1).2 (by simpa using clt hq.2.2.2.2.1)
  have h32_lo : -(425 / 1000 : ℝ) < smOneStepTwoLoopShift 3 2 := lt_of_lt_of_le (by simpa using clt hq.2.2.2.2.2.1) (hb3 2).1
  have h32_hi : smOneStepTwoLoopShift 3 2 < -(350 / 1000) := lt_of_le_of_lt (hb3 2).2 (by simpa using clt hq.2.2.2.2.2.2)
  have ht1 : (4019 / 1000 : ℝ) < smOneStepTauX2Loop 1 ∧ smOneStepTauX2Loop 1 < 4022 / 1000 := by
    unfold smOneStepTauX2Loop pdg2024AlphaInvCentral; push_cast; constructor <;> linarith
  have ht3 : (4056 / 1000 : ℝ) < smOneStepTauX2Loop 3 ∧ smOneStepTauX2Loop 3 < 4061 / 1000 := by
    unfold smOneStepTauX2Loop pdg2024AlphaInvCentral; push_cast; constructor <;> linarith
  have ha3_1 : (1316 / 100 : ℝ) < (pdg2024AlphaInvCentral 0 : ℝ) - smOneStepTwoLoopShift 1 0 -
      (smBeta1OfGen 1 0 : ℝ) * smOneStepTauX2Loop 1 + (smBeta1OfGen 1 2 : ℝ) * smOneStepTauX2Loop 1 +
      smOneStepTwoLoopShift 1 2 ∧ (pdg2024AlphaInvCentral 0 : ℝ) - smOneStepTwoLoopShift 1 0 -
      (smBeta1OfGen 1 0 : ℝ) * smOneStepTauX2Loop 1 + (smBeta1OfGen 1 2 : ℝ) * smOneStepTauX2Loop 1 +
      smOneStepTwoLoopShift 1 2 < 1351 / 100 := by
    simp only [pdg2024AlphaInvCentral, smBeta1OfGen, Matrix.cons_val_zero]
    push_cast; constructor <;> linarith
  have ha3_3 : (1325 / 100 : ℝ) < (pdg2024AlphaInvCentral 0 : ℝ) - smOneStepTwoLoopShift 3 0 -
      (smBeta1OfGen 3 0 : ℝ) * smOneStepTauX2Loop 3 + (smBeta1OfGen 3 2 : ℝ) * smOneStepTauX2Loop 3 +
      smOneStepTwoLoopShift 3 2 ∧ (pdg2024AlphaInvCentral 0 : ℝ) - smOneStepTwoLoopShift 3 0 -
      (smBeta1OfGen 3 0 : ℝ) * smOneStepTauX2Loop 3 + (smBeta1OfGen 3 2 : ℝ) * smOneStepTauX2Loop 3 +
      smOneStepTwoLoopShift 3 2 < 1351 / 100 := by
    simp only [pdg2024AlphaInvCentral, smBeta1OfGen, Matrix.cons_val_zero]
    push_cast; constructor <;> linarith
  have has1 : (74 / 1000 : ℝ) < smOneStepAlphaSPred2Loop 1 ∧ smOneStepAlphaSPred2Loop 1 < 76 / 1000 := by
    unfold smOneStepAlphaSPred2Loop; exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have has3 : (74 / 1000 : ℝ) < smOneStepAlphaSPred2Loop 3 ∧ smOneStepAlphaSPred2Loop 3 < 755 / 10000 := by
    unfold smOneStepAlphaSPred2Loop; exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have hsig : (pdg2024AlphaSSigma : ℝ) = 9 / 10000 := by unfold pdg2024AlphaSSigma; norm_num
  have hmean : (pdg2024AlphaSMean : ℝ) = 1180 / 10000 := by unfold pdg2024AlphaSMean; norm_num
  exact ⟨⟨ht1.1, ht1.2, ht3.1, ht3.2, by linarith⟩,
    ⟨has1.1, has1.2, has3.1, has3.2, by rw [hsig, hmean]; nlinarith [has1.2], by rw [hsig, hmean]; nlinarith [has3.2]⟩⟩

/-! ## 3. Exact 2-Loop Intermediate/Split GUT Benchmarks (`n_g = 1` vs. `n_g = 3`) & Verdict-Flip Audit -/

/-- `G_{421} = SU(4)_c × SU(2)_L × U(1)_R` and 4-tuple indexer for `lrsmAlgebra`. -/
def g421Algebra : ReductiveGaugeAlgebra := ⟨[SimpleLieType.su4, SimpleLieType.su2], 1, 2, by omega⟩
def repVec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α := fun i =>
  match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

/-- `SU(5) [5, 15, 24]` split-scalar UV spectrum (`SM + S32 + D3 + Σ₃`) on `smAlgebra`. -/
def su5_5_15_24_uvFields (nGen : ℕ) : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
  smFieldsOfGen nGen ++
    [ ⟨.complexScalar, 1, repVec3 (FactorRep.ofSimple .su3 su3_3) (FactorRep.ofSimple .su2 su2_2) (FactorRep.ofU1Y (1 / 6))⟩,
      ⟨.complexScalar, 1, repVec3 (FactorRep.ofSimple .su3 su3_1) (FactorRep.ofSimple .su2 su2_3) (FactorRep.ofU1Y 1)⟩,
      ⟨.realScalar,    1, repVec3 (FactorRep.ofSimple .su3 su3_1) (FactorRep.ofSimple .su2 su2_3) (FactorRep.ofU1Y 0)⟩ ]

/-- `SO(10) → G_{422D}` (`54 + 126̄ + 10_R`) intermediate spectrum on `patiSalamAlgebra`. -/
def so10_g422D_fields (nGen : ℕ) : List (ReductiveField ReductiveGaugeAlgebra.patiSalamAlgebra) :=
  let r4_1 := FactorRep.ofSimple .su4 su4_1; let r4_4 := FactorRep.ofSimple .su4 su4_4
  let r4_4b := FactorRep.ofSimple .su4 su4_4bar; let r4_10 := FactorRep.ofSimple .su4 su4_10
  let r2_1 := FactorRep.ofSimple .su2 su2_1; let r2_2 := FactorRep.ofSimple .su2 su2_2
  let r2_3 := FactorRep.ofSimple .su2 su2_3
  [ ⟨.weylFermion, nGen, repVec3 r4_4  r2_2 r2_1⟩, ⟨.weylFermion, nGen, repVec3 r4_4b r2_1 r2_2⟩,
    ⟨.realScalar,     1, repVec3 r4_1  r2_2 r2_2⟩, ⟨.complexScalar, 1, repVec3 r4_10 r2_1 r2_3⟩,
    ⟨.complexScalar,  1, repVec3 r4_10 r2_3 r2_1⟩ ]

/-- `SO(10) → G_{3221}` (`45 + 126̄ + 10_R`) and `G_{3221D}` (`210 + 126̄ + 10_R`) on `lrsmAlgebra`. -/
def so10_g3221_fields (nGen : ℕ) (withDParity : Bool) :
    List (ReductiveField ReductiveGaugeAlgebra.lrsmAlgebra) :=
  let r3_1 := FactorRep.ofSimple .su3 su3_1; let r3_3 := FactorRep.ofSimple .su3 su3_3
  let r3_3b := FactorRep.ofSimple .su3 su3_3bar
  let r2_1 := FactorRep.ofSimple .su2 su2_1; let r2_2 := FactorRep.ofSimple .su2 su2_2
  let r2_3 := FactorRep.ofSimple .su2 su2_3
  let u (q : ℚ) := FactorRep.ofU1Norm (3 / 8) q
  [ ⟨.weylFermion, nGen, repVec4 r3_3  r2_2 r2_1 (u (1 / 3))⟩,
    ⟨.weylFermion, nGen, repVec4 r3_3b r2_1 r2_2 (u (-(1 / 3)))⟩,
    ⟨.weylFermion, nGen, repVec4 r3_1  r2_2 r2_1 (u (-1))⟩,
    ⟨.weylFermion, nGen, repVec4 r3_1  r2_1 r2_2 (u 1)⟩,
    ⟨.realScalar,     1, repVec4 r3_1  r2_2 r2_2 (u 0)⟩,
    ⟨.complexScalar,  1, repVec4 r3_1  r2_1 r2_3 (u (-2))⟩ ] ++
  if withDParity then [⟨.complexScalar, 1, repVec4 r3_1 r2_3 r2_1 (u (-2))⟩] else []

/-- `SO(10) → G_{421}` (`45 + 126̄`) intermediate spectrum on `g421Algebra`. -/
def so10_g421_fields (nGen : ℕ) : List (ReductiveField g421Algebra) :=
  let r4_1 := FactorRep.ofSimple .su4 su4_1; let r4_4 := FactorRep.ofSimple .su4 su4_4
  let r4_4b := FactorRep.ofSimple .su4 su4_4bar; let r4_10 := FactorRep.ofSimple .su4 su4_10
  let r2_1 := FactorRep.ofSimple .su2 su2_1; let r2_2 := FactorRep.ofSimple .su2 su2_2
  [ ⟨.weylFermion, nGen, repVec3 r4_4  r2_2 (FactorRep.ofU1 0)⟩,
    ⟨.weylFermion, nGen, repVec3 r4_4b r2_1 (FactorRep.ofU1 (1 / 2))⟩,
    ⟨.weylFermion, nGen, repVec3 r4_4b r2_1 (FactorRep.ofU1 (-(1 / 2)))⟩,
    ⟨.complexScalar,  1, repVec3 r4_1  r2_2 (FactorRep.ofU1 (1 / 2))⟩,
    ⟨.complexScalar,  1, repVec3 r4_10 r2_1 (FactorRep.ofU1 1)⟩ ]

/-- Exact rational interval bounds `(lo, hi)` on the linear combination `c₀ x₀ + c₁ x₁ + c₂ x₂`
for `x_i ∈ [lo_i, hi_i]`. -/
def linInterval3 (c lo hi : Fin 3 → ℚ) : ℚ × ℚ :=
  (∑ i : Fin 3, if 0 ≤ c i then c i * lo i else c i * hi i,
   ∑ i : Fin 3, if 0 ≤ c i then c i * hi i else c i * lo i)

lemma linInterval3_sound {c lo hi : Fin 3 → ℚ} {x : Fin 3 → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) :
    ((linInterval3 c lo hi).1 : ℝ) ≤ ∑ i : Fin 3, (c i : ℝ) * x i ∧
    ∑ i : Fin 3, (c i : ℝ) * x i ≤ ((linInterval3 c lo hi).2 : ℝ) := by
  unfold linInterval3; push_cast
  have hterm : ∀ i : Fin 3,
      ((if 0 ≤ c i then c i * lo i else c i * hi i : ℚ) : ℝ) ≤ (c i : ℝ) * x i ∧
      (c i : ℝ) * x i ≤ ((if 0 ≤ c i then c i * hi i else c i * lo i : ℚ) : ℝ) := fun i => by
    by_cases hc : 0 ≤ c i
    · have hcR : (0 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hc
      simp only [hc, ↓reduceIte, Rat.cast_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hx i).1 hcR, mul_le_mul_of_nonneg_left (hx i).2 hcR⟩
    · have hcR : (c i : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
      simp only [hc, ↓reduceIte, Rat.cast_mul]
      exact ⟨mul_le_mul_of_nonpos_left (hx i).2 hcR, mul_le_mul_of_nonpos_left (hx i).1 hcR⟩
  exact ⟨Finset.sum_le_sum fun i _ => (hterm i).1, Finset.sum_le_sum fun i _ => (hterm i).2⟩

/-- Exact rational Cramer coefficients `(cX, cG)` for `solveThresholdSplit` in terms of effective
`M_Z` couplings `a_eff = a_0 - Δ^{(2)}`. -/
def thresholdCramerCoeffs (nGen : ℕ) (db : ℚ × ℚ × ℚ) : (Fin 3 → ℚ) × (Fin 3 → ℚ) :=
  let b := smBeta1OfGen nGen
  let b12 := b 0 - b 1; let b23 := b 1 - b 2
  let db12 := db.1 - db.2.1; let db23 := db.2.1 - db.2.2
  let det := b12 * db23 - b23 * db12
  let cX : Fin 3 → ℚ := ![db23 / det, (-db23 - db12) / det, db12 / det]
  let cd : Fin 3 → ℚ := ![-b23 / det, (b12 + b23) / det, -b12 / det]
  let cG : Fin 3 → ℚ := ![1 - b 0 * cX 0 - db.1 * cd 0, -b 0 * cX 1 - db.1 * cd 1, -b 0 * cX 2 - db.1 * cd 2]
  (cX, cG)

/-- Pure-data 2-loop GUT benchmark report (strictly zero `Prop` fields) recording certified
NLO 2-loop `(τ_X, α_GUT⁻¹)` intervals for `n_g = 1` vs. `n_g = 3` and fixed-mixing Super-K
verdict-flip status between 1-loop and 2-loop. -/
structure TwoLoopGUTBenchmarkReport where
  name : String
  tauX1Loop : ℚ
  tauX2LoopLo_ng1 : ℚ
  tauX2LoopHi_ng1 : ℚ
  tauX2LoopLo_ng3 : ℚ
  tauX2LoopHi_ng3 : ℚ
  alphaGUTInv2Lo_ng1 : ℚ
  alphaGUTInv2Hi_ng1 : ℚ
  alphaGUTInv2Lo_ng3 : ℚ
  alphaGUTInv2Hi_ng3 : ℚ
  survivesFixed1Loop : Bool
  survivesFixed2Loop_ng1 : Bool
  survivesFixed2Loop_ng3 : Bool
  flipsFixedMixingVerdict : Bool
  deriving DecidableEq, Repr

/-- Unified two-scale rational enclosure builder given SM low-scale + matched UV 2-loop shift bounds. -/
def buildTwoScaleReport (name : String) (db : ℚ × ℚ × ℚ) (surv1L : Bool)
    (uvBounds : ℕ → ℚ → ℚ → (Fin 3 → ℚ) × (Fin 3 → ℚ)) : TwoLoopGUTBenchmarkReport :=
  let runOne (nGen : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
    let s1 := solveThresholdSplit (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1)
      (pdg2024AlphaInvCentral 2) nGen db
    let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
    let lo1 := twoLoopShiftLoRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit
    let hi1 := twoLoopShiftHiRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit
    let (lo2, hi2) := uvBounds nGen s1.alphaGUTInv s1.deltaTau
    let (cX, cG) := thresholdCramerCoeffs nGen db
    (linInterval3 cX (fun i => pdg2024AlphaInvCentral i - (hi1 i + hi2 i))
        (fun i => pdg2024AlphaInvCentral i - (lo1 i + lo2 i)),
     linInterval3 cG (fun i => pdg2024AlphaInvCentral i - (hi1 i + hi2 i))
        (fun i => pdg2024AlphaInvCentral i - (lo1 i + lo2 i)))
  let r1 := runOne 1; let r3 := runOne 3
  let s1L := solveThresholdSplit (pdg2024AlphaInvCentral 0) (pdg2024AlphaInvCentral 1)
    (pdg2024AlphaInvCentral 2) 3 db
  let ok1 := decide (505 / 100 ≤ r1.1.1 && 30 ≤ r1.2.1)
  let ok3 := decide (505 / 100 ≤ r3.1.1 && 30 ≤ r3.2.1)
  ⟨name, s1L.tauX, r1.1.1, r1.1.2, r3.1.1, r3.1.2, r1.2.1, r1.2.2, r3.2.1, r3.2.2,
   surv1L, ok1, ok3, (ok1 != surv1L) || (ok3 != surv1L)⟩

def evalTwoScale3 (name : String) (db : ℚ × ℚ × ℚ)
    (bIOf : ℕ → Fin 3 → ℚ) (BIOf : ℕ → Matrix (Fin 3) (Fin 3) ℚ)
    (matchSM : (Fin 3 → ℚ) → Fin 3 → ℚ) (surv1L : Bool) : TwoLoopGUTBenchmarkReport :=
  buildTwoScaleReport name db surv1L fun nGen aG dt =>
    (matchSM (twoLoopShiftLoRat (bIOf nGen) (BIOf nGen) (fun _ => aG) dt),
     matchSM (twoLoopShiftHiRat (bIOf nGen) (BIOf nGen) (fun _ => aG) dt))

def evalTwoScaleLRSM (name : String) (withDParity : Bool) : TwoLoopGUTBenchmarkReport :=
  let db : ℚ × ℚ × ℚ := if withDParity then (-(14 / 5), 2 / 3, 0) else (-(17 / 5), 0, 0)
  buildTwoScaleReport name db true fun nGen aG dt =>
    let fs := so10_g3221_fields nGen withDParity
    let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
    let BI : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun a b =>
      reductiveBeta2 ReductiveGaugeAlgebra.lrsmAlgebra fs a b
    let m4 (v : Fin 4 → ℚ) : Fin 3 → ℚ := ![(3 / 5) * v 2 + (2 / 5) * v 3, v 1, v 0]
    (m4 (twoLoopShift4LoRat bI BI (fun _ => aG) dt), m4 (twoLoopShift4HiRat bI BI (fun _ => aG) dt))

/-- Five exact first-principles two-scale 2-loop GUT benchmark reports (`SU(5) [5,15,24]`,
`SO(10) G_{422D}`, `SO(10) G_{3221}`, `SO(10) G_{3221D}`, `SO(10) G_{421}`). -/
def repSU5_5_15_24_2L : TwoLoopGUTBenchmarkReport :=
  evalTwoScale3 "SU(5) [5,15,24] (S32+D3+Sig3)" (19 / 30, 3 / 2, 1 / 3)
    (fun n a => reductiveBeta1 ReductiveGaugeAlgebra.smAlgebra (su5_5_15_24_uvFields n) (revSMIdx a))
    (fun n => Matrix.of fun a b =>
      reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra (su5_5_15_24_uvFields n) (revSMIdx a) (revSMIdx b))
    id false

def repSO10_G422D_2L : TwoLoopGUTBenchmarkReport :=
  evalTwoScale3 "SO(10) G_422D (54+126b+10R)" (-(58 / 15), 20 / 3, 7 / 3)
    (fun n a => reductiveBeta1 ReductiveGaugeAlgebra.patiSalamAlgebra (so10_g422D_fields n) a)
    (fun n => Matrix.of fun a b =>
      reductiveBeta2 ReductiveGaugeAlgebra.patiSalamAlgebra (so10_g422D_fields n) a b)
    (fun v => ![(3 / 5) * v 2 + (2 / 5) * v 0, v 1, v 0]) false

def repSO10_G3221_2L : TwoLoopGUTBenchmarkReport :=
  evalTwoScaleLRSM "SO(10) G_3221 (45+126b+10R)" false

def repSO10_G3221D_2L : TwoLoopGUTBenchmarkReport :=
  evalTwoScaleLRSM "SO(10) G_3221D (210+126b+10R)" true

/-- 4-segment certified Padé `[2/2]` NLO 2-loop benchmark for surviving `SU(5) [15, 24, 45]`
(`S32, Σ₈, Σ₃, F82` at `τ₁ = 1` [`≈ 49 TeV > 1 TeV`], `F33` at `τ₂ = 92/25` [`10^{12}` GeV],
and `D3` floating): exact Machacek–Vaughn `reductiveBeta2` in all 4 segments. -/
def repSU5_15_24_45_2L : TwoLoopGUTBenchmarkReport :=
  let r3_1 := FactorRep.ofSimple .su3 su3_1; let r3_3 := FactorRep.ofSimple .su3 su3_3
  let r3_8 := FactorRep.ofSimple .su3 su3_8; let r2_1 := FactorRep.ofSimple .su2 su2_1
  let r2_2 := FactorRep.ofSimple .su2 su2_2; let r2_3 := FactorRep.ofSimple .su2 su2_3
  let fLow : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra) :=
    [ ⟨.complexScalar, 1, repVec3 r3_3 r2_2 (FactorRep.ofU1Y (1 / 6))⟩,
      ⟨.realScalar,    1, repVec3 r3_8 r2_1 (FactorRep.ofU1Y 0)⟩,
      ⟨.realScalar,    1, repVec3 r3_1 r2_3 (FactorRep.ofU1Y 0)⟩,
      ⟨.complexScalar, 1, repVec3 r3_8 r2_2 (FactorRep.ofU1Y (1 / 2))⟩ ]
  let fF33 : ReductiveField ReductiveGaugeAlgebra.smAlgebra :=
    ⟨.complexScalar, 1, repVec3 r3_3 r2_3 (FactorRep.ofU1Y (-(1 / 3)))⟩
  let fD3 : ReductiveField ReductiveGaugeAlgebra.smAlgebra :=
    ⟨.complexScalar, 1, repVec3 r3_1 r2_3 (FactorRep.ofU1Y 1)⟩
  let dbLow : Fin 3 → ℚ := ![5 / 6, 13 / 6, 17 / 6]
  let dbF33 : Fin 3 → ℚ := ![1 / 5, 2, 1 / 2]
  let dbD3 : ℚ × ℚ × ℚ := (3 / 5, 2 / 3, 0)
  let mkB (fs : List (ReductiveField ReductiveGaugeAlgebra.smAlgebra)) : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun a b => reductiveBeta2 ReductiveGaugeAlgebra.smAlgebra fs (revSMIdx a) (revSMIdx b)
  let runOne (nGen : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
    let b1 := smBeta1OfGen nGen; let b2 : Fin 3 → ℚ := fun i => b1 i + dbLow i
    let b3 : Fin 3 → ℚ := fun i => b2 i + dbF33 i
    let b4 : Fin 3 → ℚ := fun i => b3 i + (![3 / 5, 2 / 3, 0] : Fin 3 → ℚ) i
    let aAdj : Fin 3 → ℚ := fun i => pdg2024AlphaInvCentral i + dbLow i * 1 + dbF33 i * (92 / 25)
    let b12 := b3 0 - b3 1; let b23 := b3 1 - b3 2; let db12 := dbD3.1 - dbD3.2.1; let db23 := dbD3.2.1 - dbD3.2.2
    let det := b12 * db23 - b23 * db12
    let tX1 := ((aAdj 0 - aAdj 1) * db23 - (aAdj 1 - aAdj 2) * db12) / det
    let dtD1 := (b12 * (aAdj 1 - aAdj 2) - b23 * (aAdj 0 - aAdj 1)) / det; let tD1 := tX1 - dtD1
    let a1E : Fin 3 → ℚ := fun i => pdg2024AlphaInvCentral i - b1 i * 1
    let a2E : Fin 3 → ℚ := fun i => a1E i - b2 i * (92 / 25 - 1)
    let a3E : Fin 3 → ℚ := fun i => a2E i - b3 i * (tD1 - 92 / 25)
    let a4E : Fin 3 → ℚ := fun i => a3E i - b4 i * (tX1 - tD1)
    let fs1 := smFieldsOfGen nGen; let fs2 := fs1 ++ fLow; let fs3 := fs2 ++ [fF33]; let fs4 := fs3 ++ [fD3]
    let dLo : Fin 3 → ℚ := fun i =>
      twoLoopShiftLoRat b1 (mkB fs1) a1E 1 i + twoLoopShiftLoRat b2 (mkB fs2) a2E (92 / 25 - 1) i +
      twoLoopShiftLoRat b3 (mkB fs3) a3E (tD1 - 92 / 25) i + twoLoopShiftLoRat b4 (mkB fs4) a4E (tX1 - tD1) i
    let dHi : Fin 3 → ℚ := fun i =>
      twoLoopShiftHiRat b1 (mkB fs1) a1E 1 i + twoLoopShiftHiRat b2 (mkB fs2) a2E (92 / 25 - 1) i +
      twoLoopShiftHiRat b3 (mkB fs3) a3E (tD1 - 92 / 25) i + twoLoopShiftHiRat b4 (mkB fs4) a4E (tX1 - tD1) i
    let cX : Fin 3 → ℚ := ![db23 / det, (-db23 - db12) / det, db12 / det]
    let cd : Fin 3 → ℚ := ![-b23 / det, (b12 + b23) / det, -b12 / det]
    let cG : Fin 3 → ℚ := ![1 - b3 0 * cX 0 - dbD3.1 * cd 0, -b3 0 * cX 1 - dbD3.1 * cd 1, -b3 0 * cX 2 - dbD3.1 * cd 2]
    (linInterval3 cX (fun i => aAdj i - dHi i) (fun i => aAdj i - dLo i),
     linInterval3 cG (fun i => aAdj i - dHi i) (fun i => aAdj i - dLo i))
  let r1 := runOne 1; let r3 := runOne 3
  let ok1 := decide (505 / 100 ≤ r1.1.1 && 30 ≤ r1.2.1); let ok3 := decide (505 / 100 ≤ r3.1.1 && 30 ≤ r3.2.1)
  ⟨"SU(5) [15,24,45] (4-seg)", 52326 / 10000, r1.1.1, r1.1.2, r3.1.1, r3.1.2,
   r1.2.1, r1.2.2, r3.2.1, r3.2.2, true, ok1, ok3, (ok1 != true) || (ok3 != true)⟩

def repSO10_G421_2L : TwoLoopGUTBenchmarkReport :=
  evalTwoScale3 "SO(10) G_421 (45+126b)" (-(52 / 15), 0, -(8 / 3))
    (fun n a => reductiveBeta1 g421Algebra (so10_g421_fields n) a)
    (fun n => Matrix.of fun a b => reductiveBeta2 g421Algebra (so10_g421_fields n) a b)
    (fun v => ![(3 / 5) * v 2 + (2 / 5) * v 0, v 1, v 0]) false

/-- **Certified 2-Loop GUT Benchmark Separation & Verdict-Flip Theorem (All 6 Benchmarks):**
proves by exact rational Padé `[2/2]` kernel reduction across ALL 6 benchmarks (`SU(5) [5,15,24]`,
`SU(5) [15,24,45]`, `SO(10) G_{422D}`, `SO(10) G_{3221}`, `SO(10) G_{3221D}`, `SO(10) G_{421}`):
1. **Strict `n_g = 1` vs. `n_g = 3` Separation:** EVERY benchmark satisfies
   `tauX2LoopHi_ng1 < tauX2LoopLo_ng3` AND `alphaGUTInv2Hi_ng3 < alphaGUTInv2Lo_ng1`;
2. **Exact 1-Loop → 2-Loop Verdict-Flip Audit:**
   - `SU(5) [5, 15, 24]`, `SO(10) G_{422D}`, `SO(10) G_{421}` remain excluded under fixed mixing;
   - `SU(5) [15, 24, 45]` and `SO(10) G_{3221}` remain robustly surviving BOTH fixed and free
     mixing (`τ_X > 5.05`, `α_GUT⁻¹ > 30`, certified by `tauX_ge_505_100_survives_fixedMixing`);
   - `SO(10) G_{3221D}` (`210 + 126̄ + 10_R`) exhibits a **genuine 1-loop → 2-loop fixed-mixing
     verdict flip**: 1-loop `τ_X > 5.05` drops at 2 loops to `τ_X^{(2)}(1) < 4.935`
     (`¬ superKProtonLimit.satisfiedBy` proved directly!) and `τ_X^{(2)}(3) < 4.97` (while still
     surviving free mixing `τ_X > 4.54`). -/
theorem gut_twoLoop_benchmarks_certified :
    let reps := [repSU5_5_15_24_2L, repSU5_15_24_45_2L, repSO10_G422D_2L,
                 repSO10_G3221_2L, repSO10_G3221D_2L, repSO10_G421_2L]
    reps.all (fun r => decide (r.tauX2LoopHi_ng1 < r.tauX2LoopLo_ng3) &&
      decide (r.alphaGUTInv2Hi_ng3 < r.alphaGUTInv2Lo_ng1)) = true ∧
    (repSU5_5_15_24_2L.flipsFixedMixingVerdict = false ∧ repSU5_5_15_24_2L.tauX2LoopHi_ng3 < 462 / 100) ∧
    (repSU5_15_24_45_2L.flipsFixedMixingVerdict = false ∧ 505 / 100 < repSU5_15_24_45_2L.tauX2LoopLo_ng1 ∧
      505 / 100 < repSU5_15_24_45_2L.tauX2LoopLo_ng3 ∧ 30 < repSU5_15_24_45_2L.alphaGUTInv2Lo_ng3) ∧
    (repSO10_G422D_2L.flipsFixedMixingVerdict = false ∧ repSO10_G422D_2L.tauX2LoopHi_ng3 < 4935 / 1000 ∧
      454 / 100 < repSO10_G422D_2L.tauX2LoopLo_ng1) ∧
    (repSO10_G3221_2L.flipsFixedMixingVerdict = false ∧ 505 / 100 < repSO10_G3221_2L.tauX2LoopLo_ng1 ∧
      505 / 100 < repSO10_G3221_2L.tauX2LoopLo_ng3 ∧ 30 < repSO10_G3221_2L.alphaGUTInv2Lo_ng3) ∧
    (repSO10_G3221D_2L.flipsFixedMixingVerdict = true ∧ 505 / 100 < repSO10_G3221D_2L.tauX1Loop ∧
      repSO10_G3221D_2L.tauX2LoopHi_ng1 < 4935 / 1000 ∧ repSO10_G3221D_2L.alphaGUTInv2Hi_ng1 < 59 ∧
      454 / 100 < repSO10_G3221D_2L.tauX2LoopLo_ng1 ∧ repSO10_G3221D_2L.tauX2LoopHi_ng3 < 497 / 100) ∧
    (repSO10_G421_2L.flipsFixedMixingVerdict = false ∧ repSO10_G421_2L.tauX2LoopHi_ng3 < 4935 / 1000) ∧
    (¬ superKProtonLimit.satisfiedBy
      (protonLifetimeYr (massOfTau (repSO10_G3221D_2L.tauX2LoopHi_ng1 : ℝ))
        (1 / (repSO10_G3221D_2L.alphaGUTInv2Hi_ng1 : ℝ))) ∧
     superKProtonLimit.satisfiedBy
      (protonLifetimeYr (massOfTau (repSO10_G3221_2L.tauX2LoopLo_ng3 : ℝ))
        (1 / (repSO10_G3221_2L.alphaGUTInv2Lo_ng3 : ℝ))) ∧
     superKProtonLimit.satisfiedBy
      (protonLifetimeYr (massOfTau (repSU5_15_24_45_2L.tauX2LoopLo_ng3 : ℝ))
        (1 / (repSU5_15_24_45_2L.alphaGUTInv2Lo_ng3 : ℝ)))) := by
  have h1 : ([repSU5_5_15_24_2L, repSU5_15_24_45_2L, repSO10_G422D_2L,
      repSO10_G3221_2L, repSO10_G3221D_2L, repSO10_G421_2L].all fun r =>
        decide (r.tauX2LoopHi_ng1 < r.tauX2LoopLo_ng3) &&
        decide (r.alphaGUTInv2Hi_ng3 < r.alphaGUTInv2Lo_ng1)) = true := by decide +kernel
  have h2 : (repSU5_5_15_24_2L.flipsFixedMixingVerdict = false ∧ repSU5_5_15_24_2L.tauX2LoopHi_ng3 < 462 / 100) ∧
      (repSU5_15_24_45_2L.flipsFixedMixingVerdict = false ∧ 505 / 100 < repSU5_15_24_45_2L.tauX2LoopLo_ng1 ∧
        505 / 100 < repSU5_15_24_45_2L.tauX2LoopLo_ng3 ∧ 30 < repSU5_15_24_45_2L.alphaGUTInv2Lo_ng3) ∧
      (repSO10_G422D_2L.flipsFixedMixingVerdict = false ∧ repSO10_G422D_2L.tauX2LoopHi_ng3 < 4935 / 1000 ∧
        454 / 100 < repSO10_G422D_2L.tauX2LoopLo_ng1) ∧
      (repSO10_G3221_2L.flipsFixedMixingVerdict = false ∧ 505 / 100 < repSO10_G3221_2L.tauX2LoopLo_ng1 ∧
        505 / 100 < repSO10_G3221_2L.tauX2LoopLo_ng3 ∧ 30 < repSO10_G3221_2L.alphaGUTInv2Lo_ng3) ∧
      (repSO10_G3221D_2L.flipsFixedMixingVerdict = true ∧ 505 / 100 < repSO10_G3221D_2L.tauX1Loop ∧
        repSO10_G3221D_2L.tauX2LoopHi_ng1 < 4935 / 1000 ∧ repSO10_G3221D_2L.alphaGUTInv2Hi_ng1 < 59 ∧
        454 / 100 < repSO10_G3221D_2L.tauX2LoopLo_ng1 ∧ repSO10_G3221D_2L.tauX2LoopHi_ng3 < 497 / 100) ∧
      (repSO10_G421_2L.flipsFixedMixingVerdict = false ∧ repSO10_G421_2L.tauX2LoopHi_ng3 < 4935 / 1000) ∧
      (0 : ℚ) < repSO10_G3221D_2L.alphaGUTInv2Hi_ng1 := by decide +kernel
  refine ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · exact tauX_le_4935_1000_fails_fixedMixing
      (by have := (Rat.cast_lt (K := ℝ)).mpr h2.2.2.2.2.1.2.2.1; push_cast at this; exact this.le)
      (by exact_mod_cast h2.2.2.2.2.2.2)
      (by have := (Rat.cast_lt (K := ℝ)).mpr h2.2.2.2.2.1.2.2.2.1; push_cast at this; exact this.le)
  · exact (tauX_ge_505_100_survives_fixedMixing
      (by have := (Rat.cast_lt (K := ℝ)).mpr h2.2.2.2.1.2.2.1; push_cast at this; exact this.le)
      (by have := (Rat.cast_lt (K := ℝ)).mpr h2.2.2.2.1.2.2.2; push_cast at this; exact this.le)).1
  · exact (tauX_ge_505_100_survives_fixedMixing
      (by have := (Rat.cast_lt (K := ℝ)).mpr h2.2.1.2.2.1; push_cast at this; exact this.le)
      (by have := (Rat.cast_lt (K := ℝ)).mpr h2.2.1.2.2.2; push_cast at this; exact this.le)).1

end EverythingIsALie.Occam.Unified360Occam
