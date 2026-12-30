/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360Occam.GUTTwoLoopSeparation
import EverythingIsALie.Occam.Runs.Unified360Occam.Unified360OccamReports

/-!
# Full Two-Loop Gauge RG Audit of All 22 `SO(10) G_{3221D}` Models (Three-Way Classification)

Extends `GUTTwoLoopSeparation` from single benchmarks to **every one of the 22 surviving
`SO(10) G_{3221D}` models** in `all288GUTModels.zip all288GUTReports` (`11` with `n_g = 1` and
`11` with `n_g = 3`, spanning all 4 intermediate chains `g3221D_126_real10`, `g3221D_126_cx10`,
`g3221D_16_real10`, `g3221D_16_no10`):

1. **Exact 2-Loop Machacek–Vaughn Gauge RG (`lrsmAlgebra`):**
   compiles exact 1-loop (`reductiveBeta1`) and 2-loop (`reductiveBeta2`) beta matrices for all 4
   `G_{3221D}` intermediate scalar spectra (`10_R + Δ_R + Δ_L`, `10_C + Δ_R + Δ_L`,
   `10_R + χ_R + χ_L`, `χ_R + χ_L`), verifies exact 1-loop consistency with
   `SO10IntermediateChain.bEff`, and computes certified rational Padé `[2/2]` enclosures for
   `(τ_X^{(2)}, α_GUT^{-1,(2)})` directly for each of the 22 models.
2. **Three-Way Verdict (`allowed` / `excluded` / `undecided`) Across Omitted-Physics Uncertainty:**
   all 2-loop calculations here are **gauge-only NLO**, explicitly omitting top-Yukawa `y_t`
   (`~0.002`–`0.007` decades on `M_X`, as computed in `SO10TwoLoopYukawa22Audit.lean`) and `O(1)`
   heavy-threshold matching (`~0.2`–`0.5` decades). Whenever the
   pre-stated uncertainty half-band (`δτ = 11/100 ≈ ±0.30` decades primary; the verdicts are the
   same for the first two bands `±0.30` and `15/100 ≈ ±0.41` decades, while widening to the third
   band `18/100 ≈ ±0.50` decades moves two `n_g = 3` models into `undecided`) crosses the
   fixed-mixing Super-K 2020 boundary, the model is classified **`undecided`** rather than forcing
   a binary verdict:
   - **`n_g = 1` (`11` models):** `3 allowed`, `0 excluded`, `8 undecided` at the primary `±0.30`
     decade band (`6` flip at the pure gauge-only central value; `2` pass centrally but dip below
     `5.05` at `-0.30` dec; all `11/11` survive free mixing).
   - **`n_g = 3` (`11` models):** `5 allowed`, `0 excluded`, `6 undecided` at `±0.30` / `±0.41`
     decades (`6` flip at the pure gauge-only central value; widening to `±0.50` decades moves `2`
     borderline `g3221D_16_real10` models into `undecided`, giving `3 allowed / 8 undecided`; all
     `11/11` survive free mixing).
   - **Combined (`22` models):** `8 allowed`, `0 excluded`, `14 undecided` at `±0.30` / `±0.41`
     decades (`6 allowed`, `0 excluded`, `16 undecided` at `±0.50` decades).
   - **Non-vacuous `excluded` witness:** `SU(5) [5, 15, 24]` remains robustly `excluded` even at
     the widest `±0.50` decade half-band (`τ_X^{(2)} + 18/100 < 4.935`).
   - The gauge-only `n_g = 1` vs. `n_g = 3` separation (`τ_X^{(2)}(1) < τ_X^{(2)}(3)`) is strictly
     a model-prediction difference, NOT a preference of the data for three generations.
-/

open SymmetryPhysics.Gauge.RG
open SymmetryPhysics.Gauge.CertifiedReductive
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.Lie.Representations
open EverythingIsALie.AutomatedTheorySearch
open EverythingIsALie.Data EverythingIsALie.Likelihood
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360
open EverythingIsALie.Occam.Unified360Occam

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Three-Way Two-Loop Verdict Type & Certified Proton-Decay Helper -/

/-- Three-way fixed-mixing 2-loop proton-decay classification accounting for omitted top-Yukawa
and `O(1)` heavy-threshold matching uncertainties (pure data, zero `Prop` fields). -/
inductive TwoLoopVerdict3 where
  | allowed
  | excluded
  | undecided
  deriving DecidableEq, Repr

/-- Pre-stated omitted-physics half-bands in `τ_X = ln(M_X / M_Z) / (2π)`:
`11/100` (`±0.30` dec primary), `15/100` (`±0.41` dec), and `18/100` (`±0.50` dec). -/
def twoLoopBandPrimary : ℚ := 11 / 100
def twoLoopBandMid : ℚ := 15 / 100
def twoLoopBandWide : ℚ := 18 / 100

/-- Three-way band-aware classifier backed by real-valued Super-K bounds:
- `.allowed` iff even the pessimistic lower edge `tauLo - deltaBand ≥ 5.05` (`α_GUT⁻¹ ≥ 30`)
  passes fixed-mixing Super-K;
- `.excluded` iff even the optimistic upper edge `tauHi + deltaBand ≤ 4.935` (`α_GUT⁻¹ ≤ 59`)
  fails fixed-mixing Super-K;
- `.undecided` whenever the omitted Yukawa + threshold uncertainty band crosses Super-K. -/
def classifyTwoLoop3 (tauLo tauHi aLo aHi deltaBand : ℚ) : TwoLoopVerdict3 :=
  if 505 / 100 ≤ tauLo - deltaBand ∧ 30 ≤ aLo then .allowed
  else if tauHi + deltaBand ≤ 4935 / 1000 ∧ aHi ≤ 59 then .excluded
  else .undecided

/-- Real-valued Super-K exclusion for the `n_g = 3` `G_{3221D}` gauge-only central point
(`τ_X ≤ 4.96`, `0 < α_GUT⁻¹ ≤ 44`): `M_X ≤ 3.15 × 10^{15}` GeV gives
`τ_p(p → e⁺ π⁰) < 2.4 × 10^{34}` yr under fixed mixing. -/
theorem tauX_le_496_100_alpha_le_44_fails_fixedMixing {τX αInv : ℝ} (hτ : τX ≤ 496 / 100)
    (hα0 : 0 < αInv) (hα : αInv ≤ 44) :
    ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h0τ : 2 * Real.pi * τX ≤ (31 : ℝ) + 17 / 100 := by
    have ha : 2 * Real.pi * τX ≤ 2 * Real.pi * (496 / 100) :=
      mul_le_mul_of_nonneg_left hτ (by linarith [Real.pi_pos])
    nlinarith
  have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  have hbd := (exp_split_bounds 31 (r := 17 / 100) (by norm_num) (by norm_num)).2
  have hnumM : (pdg2024MZGeV : ℝ) * ((271829 / 100000 : ℝ) ^ 31 * ((1 - (17 / 100 : ℝ) / 16)⁻¹) ^ 16) ≤
      315 * 10 ^ 13 := by unfold pdg2024MZGeV; norm_num
  have hM : massOfTau τX ≤ 315 * 10 ^ 13 := by
    unfold massOfTau
    exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h0τ).trans hbd) hMZ.le).trans hnumM
  have hrew : ∀ (M a : ℝ), a ≠ 0 →
      protonLifetimeYr M (1 / a) = M ^ 4 * a ^ 2 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5) := by
    intro M a ha; unfold protonLifetimeYr; field_simp [ha]
  have hc : (0 : ℝ) < (protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5 := by
    unfold protonCHadYr protonMassGeV; positivity
  have htau_le : protonLifetimeYr (massOfTau τX) (1 / αInv) ≤ protonLifetimeYr (315 * 10 ^ 13) (1 / 44) := by
    rw [hrew _ _ hα0.ne', hrew _ _ (by norm_num)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (massOfTau_pos τX).le hM 4) (pow_le_pow_left₀ hα0.le hα 2)
        (sq_nonneg αInv) (by positivity)) hc.le
  have hlt : protonLifetimeYr (315 * 10 ^ 13) (1 / 44) < (superKProtonLimit.bound : ℝ) := by
    unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num
  rw [superK_satisfiedBy_iff]; linarith

/-- Real-valued Super-K survival at large `α_GUT⁻¹ ≥ 56` (`n_g = 1` upper band edge):
`494/100 ≤ τ_X` (`M_X ≥ 2.80 × 10^{15}` GeV) and `56 ≤ α_GUT⁻¹` gives `τ_p ≥ 2.4 × 10^{34}` yr. -/
theorem tauX_ge_4949_1000_alpha_ge_56_survives_fixedMixing {τX αInv : ℝ} (hτ : 4949 / 1000 ≤ τX)
    (hα : 56 ≤ αInv) :
    superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau τX) (1 / αInv)) := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h0τ : (31 : ℝ) + 9 / 100 ≤ 2 * Real.pi * τX := by
    have ha : 2 * Real.pi * (4949 / 1000) ≤ 2 * Real.pi * τX :=
      mul_le_mul_of_nonneg_left hτ (by linarith [Real.pi_pos])
    nlinarith
  have hMZ : (0 : ℝ) < (pdg2024MZGeV : ℝ) := by unfold pdg2024MZGeV; norm_num
  have hbd := (exp_split_bounds 31 (r := 9 / 100) (by norm_num) (by norm_num)).1
  have hnumM : (289 * 10 ^ 13 : ℝ) ≤ (pdg2024MZGeV : ℝ) * ((271828 / 100000 : ℝ) ^ 31 * (1 + (9 / 100 : ℝ) / 16) ^ 16) := by
    unfold pdg2024MZGeV; norm_num
  have hM : (289 * 10 ^ 13 : ℝ) ≤ massOfTau τX := by
    unfold massOfTau
    exact hnumM.trans (mul_le_mul_of_nonneg_left (hbd.trans (Real.exp_le_exp.mpr h0τ)) hMZ.le)
  have hrew : ∀ (M a : ℝ), a ≠ 0 →
      protonLifetimeYr M (1 / a) = M ^ 4 * a ^ 2 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5) := by
    intro M a ha; unfold protonLifetimeYr; field_simp [ha]
  have hc : (0 : ℝ) < (protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5 := by
    unfold protonCHadYr protonMassGeV; positivity
  have htau_ge : protonLifetimeYr (289 * 10 ^ 13) (1 / 56) ≤ protonLifetimeYr (massOfTau τX) (1 / αInv) := by
    rw [hrew _ _ (by norm_num), hrew _ _ (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hM 4) (pow_le_pow_left₀ (by norm_num) hα 2)
        (by norm_num) (pow_nonneg (massOfTau_pos τX).le 4)) hc.le
  have hgt : (superKProtonLimit.bound : ℝ) ≤ protonLifetimeYr (289 * 10 ^ 13) (1 / 56) := by
    unfold protonLifetimeYr protonCHadYr protonMassGeV superKProtonLimit; norm_num
  rw [superK_satisfiedBy_iff]; linarith

/-! ## 2. Exact `lrsmAlgebra` Spectra & Certified 2-Loop Evaluator for All 4 `G_{3221D}` Chains -/

/-- Exact `lrsmAlgebra` (`SU(3)_c × SU(2)_L × SU(2)_R × U(1)_{B-L}`) intermediate field list for
each of the 4 `SO(10) → G_{3221D}` chains selected by `selectSO10Chain`. -/
def so10G3221DFields (c : SO10IntermediateChain) (nGen : ℕ) :
    List (ReductiveField ReductiveGaugeAlgebra.lrsmAlgebra) :=
  let r3_1 := FactorRep.ofSimple .su3 su3_1; let r3_3 := FactorRep.ofSimple .su3 su3_3
  let r3_3b := FactorRep.ofSimple .su3 su3_3bar
  let r2_1 := FactorRep.ofSimple .su2 su2_1; let r2_2 := FactorRep.ofSimple .su2 su2_2
  let r2_3 := FactorRep.ofSimple .su2 su2_3
  let u (q : ℚ) := FactorRep.ofU1Norm (3 / 8) q
  let ferms : List (ReductiveField ReductiveGaugeAlgebra.lrsmAlgebra) :=
    [ ⟨.weylFermion, nGen, repVec4 r3_3  r2_2 r2_1 (u (1 / 3))⟩,
      ⟨.weylFermion, nGen, repVec4 r3_3b r2_1 r2_2 (u (-(1 / 3)))⟩,
      ⟨.weylFermion, nGen, repVec4 r3_1  r2_2 r2_1 (u (-1))⟩,
      ⟨.weylFermion, nGen, repVec4 r3_1  r2_1 r2_2 (u 1)⟩ ]
  let bidoubR : ReductiveField ReductiveGaugeAlgebra.lrsmAlgebra :=
    ⟨.realScalar, 1, repVec4 r3_1 r2_2 r2_2 (u 0)⟩
  let bidoubC : ReductiveField ReductiveGaugeAlgebra.lrsmAlgebra :=
    ⟨.complexScalar, 1, repVec4 r3_1 r2_2 r2_2 (u 0)⟩
  let deltaRL : List (ReductiveField ReductiveGaugeAlgebra.lrsmAlgebra) :=
    [ ⟨.complexScalar, 1, repVec4 r3_1 r2_1 r2_3 (u (-2))⟩,
      ⟨.complexScalar, 1, repVec4 r3_1 r2_3 r2_1 (u (-2))⟩ ]
  let chiRL : List (ReductiveField ReductiveGaugeAlgebra.lrsmAlgebra) :=
    [ ⟨.complexScalar, 1, repVec4 r3_1 r2_1 r2_2 (u (-1))⟩,
      ⟨.complexScalar, 1, repVec4 r3_1 r2_2 r2_1 (u (-1))⟩ ]
  match c with
  | .g3221D_126_real10 => ferms ++ [bidoubR] ++ deltaRL
  | .g3221D_126_cx10   => ferms ++ [bidoubC] ++ deltaRL
  | .g3221D_16_real10  => ferms ++ [bidoubR] ++ chiRL
  | .g3221D_16_no10    => ferms ++ chiRL
  | _                  => ferms ++ [bidoubR] ++ deltaRL

/-- All four `G_{3221D}` intermediate chains encountered across the 22 `210_H` `SO(10)` models. -/
def allG3221DChains : List SO10IntermediateChain :=
  [.g3221D_126_real10, .g3221D_126_cx10, .g3221D_16_real10, .g3221D_16_no10]

/-- Exact 1-loop consistency check: `reductiveBeta1 lrsmAlgebra` of `so10G3221DFields c nGen`
matches `SO10IntermediateChain.bEff c nGen` identically for all 4 chains and `nGen ∈ {1, 3}`. -/
theorem lrsm_g3221D_beta1_matches_bEff :
    ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      let fs := so10G3221DFields c nGen
      let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
      ((3 / 5 : ℚ) * bI 2 + (2 / 5 : ℚ) * bI 3, bI 1, bI 0) = c.bEff nGen := by
  decide +kernel

/-- Exact rational 2-loop gauge-only Padé `[2/2]` interval evaluator for a single `(c, nGen)`
`SO(10) G_{3221D}` chain, returning `((τ_X^{lo}, τ_X^{hi}), (α_GUT^{-1,lo}, α_GUT^{-1,hi}))`. -/
def evalG3221DTwoLoop (c : SO10IntermediateChain) (nGen : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let db := c.deltaBetaEff nGen
  let s1 := solveSO10Chain c nGen
  let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
  let lo1 := twoLoopShiftLoRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit
  let hi1 := twoLoopShiftHiRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit
  let fs := so10G3221DFields c nGen
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let BI : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun a b =>
    reductiveBeta2 ReductiveGaugeAlgebra.lrsmAlgebra fs a b
  let m4 (v : Fin 4 → ℚ) : Fin 3 → ℚ := ![(3 / 5) * v 2 + (2 / 5) * v 3, v 1, v 0]
  let lo2 := m4 (twoLoopShift4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau)
  let hi2 := m4 (twoLoopShift4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau)
  let (cX, cG) := thresholdCramerCoeffs nGen db
  (linInterval3 cX (fun i => pdg2024AlphaInvCentral i - (hi1 i + hi2 i))
      (fun i => pdg2024AlphaInvCentral i - (lo1 i + lo2 i)),
   linInterval3 cG (fun i => pdg2024AlphaInvCentral i - (hi1 i + hi2 i))
      (fun i => pdg2024AlphaInvCentral i - (lo1 i + lo2 i)))

/-- Real-valued exact NLO 2-loop `(τ_X^{(2)}, α_GUT^{-1,(2)})` for `(c, nGen)` (using
`twoLoopShift` below `M_I` and `twoLoopShift4` on `lrsmAlgebra` above `M_I`). -/
noncomputable def g3221DTwoLoopReal (c : SO10IntermediateChain) (nGen : ℕ) : ℝ × ℝ :=
  let db := c.deltaBetaEff nGen
  let s1 := solveSO10Chain c nGen
  let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
  let d1 : Fin 3 → ℝ := fun a =>
    twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
      (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) a
  let fs := so10G3221DFields c nGen
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let BI : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun a b =>
    reductiveBeta2 ReductiveGaugeAlgebra.lrsmAlgebra fs a b
  let d4 : Fin 4 → ℝ := fun a =>
    twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ))
      (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) a
  let d2 : Fin 3 → ℝ := ![(3 / 5 : ℝ) * d4 2 + (2 / 5 : ℝ) * d4 3, d4 1, d4 0]
  let aEff : Fin 3 → ℝ := fun i => (pdg2024AlphaInvCentral i : ℝ) - (d1 i + d2 i)
  let (cX, cG) := thresholdCramerCoeffs nGen db
  (∑ i : Fin 3, (cX i : ℝ) * aEff i, ∑ i : Fin 3, (cG i : ℝ) * aEff i)

/-- **Certified Real-Valued Padé `[2/2]` Enclosure for All 4 `G_{3221D}` Chains (`n_g ∈ {1, 3}`):**
proves that `g3221DTwoLoopReal c nGen` lies strictly inside the exact rational interval
`evalG3221DTwoLoop c nGen`. -/
theorem g3221DTwoLoopReal_mem_ratBounds :
    ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      let r := evalG3221DTwoLoop c nGen
      let v := g3221DTwoLoopReal c nGen
      (r.1.1 : ℝ) ≤ v.1 ∧ v.1 ≤ (r.1.2 : ℝ) ∧ (r.2.1 : ℝ) ≤ v.2 ∧ v.2 ≤ (r.2.2 : ℝ) := by
  have hpos : ∀ c ∈ allG3221DChains, ∀ nGen ∈ ([1, 3] : List ℕ),
      let s1 := solveSO10Chain c nGen
      let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
      let fs := so10G3221DFields c nGen
      let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
      (∀ j : Fin 3, 0 < aMid j ∧ 0 < aMid j + smBeta1OfGen nGen j * s1.tauSplit ∧
        0 ≤ segLogLoRat (aMid j) (smBeta1OfGen nGen j) s1.tauSplit) ∧
      (∀ j : Fin 4, 0 < s1.alphaGUTInv ∧ 0 < s1.alphaGUTInv + bI j * s1.deltaTau ∧
        0 ≤ segLogLoRat s1.alphaGUTInv (bI j) s1.deltaTau) := by
    decide +kernel
  intro c hc nGen hn
  have hp := hpos c hc nGen hn
  let s1 := solveSO10Chain c nGen
  let aMid : Fin 3 → ℚ := fun j => pdg2024AlphaInvCentral j - smBeta1OfGen nGen j * s1.tauSplit
  let fs := so10G3221DFields c nGen
  let bI : Fin 4 → ℚ := fun a => reductiveBeta1 ReductiveGaugeAlgebra.lrsmAlgebra fs a
  let BI : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun a b =>
    reductiveBeta2 ReductiveGaugeAlgebra.lrsmAlgebra fs a b
  have h1 : ∀ a : Fin 3,
      (twoLoopShiftLoRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit a : ℝ) ≤
        twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
          (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) a ∧
      twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
        (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) a ≤
        (twoLoopShiftHiRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit a : ℝ) :=
    fun a => twoLoopShift_mem_ratBounds (fun j => (hp.1 j).1) (fun j => (hp.1 j).2.1) (fun j => (hp.1 j).2.2) a
  have h4 : ∀ a : Fin 4,
      (twoLoopShift4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau a : ℝ) ≤
        twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ))
          (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) a ∧
      twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ))
        (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) a ≤
        (twoLoopShift4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau a : ℝ) :=
    fun a => twoLoopShift4_mem_ratBounds (fun j => (hp.2 j).1) (fun j => (hp.2 j).2.1) (fun j => (hp.2 j).2.2) a
  have haEff : ∀ i : Fin 3,
      ((pdg2024AlphaInvCentral i - (twoLoopShiftHiRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit i +
        (![(3 / 5 : ℚ) * twoLoopShift4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 2 +
           (2 / 5 : ℚ) * twoLoopShift4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 3,
           twoLoopShift4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 1,
           twoLoopShift4HiRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 0] : Fin 3 → ℚ) i) : ℚ) : ℝ) ≤
      ((pdg2024AlphaInvCentral i : ℝ) - (twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
          (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) i +
        (![(3 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 2 +
           (2 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 3,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 1,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 0] : Fin 3 → ℝ) i)) ∧
      ((pdg2024AlphaInvCentral i : ℝ) - (twoLoopShift (fun j => (smBeta1OfGen nGen j : ℝ)) (matToReal (smBeta2OfGen nGen))
          (fun j => (aMid j : ℝ)) (s1.tauSplit : ℝ) i +
        (![(3 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 2 +
           (2 / 5 : ℝ) * twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 3,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 1,
           twoLoopShift4 (fun j => (bI j : ℝ)) (fun i j => (BI i j : ℝ)) (fun _ => (s1.alphaGUTInv : ℝ)) (s1.deltaTau : ℝ) 0] : Fin 3 → ℝ) i)) ≤
      ((pdg2024AlphaInvCentral i - (twoLoopShiftLoRat (smBeta1OfGen nGen) (smBeta2OfGen nGen) aMid s1.tauSplit i +
        (![(3 / 5 : ℚ) * twoLoopShift4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 2 +
           (2 / 5 : ℚ) * twoLoopShift4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 3,
           twoLoopShift4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 1,
           twoLoopShift4LoRat bI BI (fun _ => s1.alphaGUTInv) s1.deltaTau 0] : Fin 3 → ℚ) i) : ℚ) : ℝ) := by
    intro i; fin_cases i
    · dsimp only [Matrix.cons_val_zero]; push_cast
      exact ⟨by linarith [(h1 0).2, (h4 2).2, (h4 3).2], by linarith [(h1 0).1, (h4 2).1, (h4 3).1]⟩
    · dsimp only [Matrix.cons_val_one]; push_cast
      exact ⟨by linarith [(h1 1).2, (h4 1).2], by linarith [(h1 1).1, (h4 1).1]⟩
    · dsimp only [Matrix.cons_val]; push_cast
      exact ⟨by linarith [(h1 2).2, (h4 0).2], by linarith [(h1 2).1, (h4 0).1]⟩
  have hX := linInterval3_sound (c := (thresholdCramerCoeffs nGen (c.deltaBetaEff nGen)).1) haEff
  have hG := linInterval3_sound (c := (thresholdCramerCoeffs nGen (c.deltaBetaEff nGen)).2) haEff
  exact ⟨hX.1, hX.2, hG.1, hG.2⟩

/-! ## 3. Full 22-Model `SO(10) G_{3221D}` Report Table & Certified Partition Theorem -/

/-- Pure-data 2-loop audit report for one of the `22` surviving `SO(10) G_{3221D}` models
(zero `Prop` fields). Separately records the 3-way band-aware verdict (`verdictPrimary`,
`verdictMid`, `verdictWide`) and the gauge-only central-value flip status. -/
structure SO10TwoLoopModelReport where
  globalIdx : ℕ
  gutIdx : ℕ
  nGen : ℕ
  chain : SO10IntermediateChain
  tauX1Loop : ℚ
  tauX2LoopLo : ℚ
  tauX2LoopHi : ℚ
  alphaGUTInv2Lo : ℚ
  alphaGUTInv2Hi : ℚ
  survivesFixed1Loop : Bool
  survivesGaugeOnlyFixed2Loop : Bool
  flipsAtGaugeOnlyCentral : Bool
  survivesFreeMixing2Loop : Bool
  verdictPrimary : TwoLoopVerdict3
  verdictMid : TwoLoopVerdict3
  verdictWide : TwoLoopVerdict3
  deriving DecidableEq, Repr

/-- Extract the selected `SO(10)` chain for a model in `all288GUTModels` (when `m.gauge = so10Group`). -/
def extractSO10Chain (m : LieModelSpec) : Option SO10IntermediateChain :=
  if hG : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
    let hasTag (t : SO10RepTag) := m.scalars.any fun s => classifySO10Rep (s.reps i0) == some t
    some (selectSO10Chain (hasTag .r10) (hasTag .r16) (hasTag .r126bar)
      (hasTag .r45) (hasTag .r54) (hasTag .r120) (hasTag .r210)).1
  else none

/-- Cached evaluation of the `4 × 2 = 8` distinct `(chain, nGen)` `G_{3221D}` 2-loop intervals
(definitionally equal to `evalG3221DTwoLoop` on every valid `G_{3221D}` chain and `nGen ∈ {1, 3}`). -/
def g3221D_126_real10_ng1 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_126_real10 1
def g3221D_126_real10_ng3 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_126_real10 3
def g3221D_126_cx10_ng1 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_126_cx10 1
def g3221D_126_cx10_ng3 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_126_cx10 3
def g3221D_16_real10_ng1 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_16_real10 1
def g3221D_16_real10_ng3 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_16_real10 3
def g3221D_16_no10_ng1 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_16_no10 1
def g3221D_16_no10_ng3 : (ℚ × ℚ) × (ℚ × ℚ) := evalG3221DTwoLoop .g3221D_16_no10 3

def evalG3221DTwoLoopCached (c : SO10IntermediateChain) (nGen : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  match c, nGen with
  | .g3221D_126_real10, 1 => g3221D_126_real10_ng1
  | .g3221D_126_real10, 3 => g3221D_126_real10_ng3
  | .g3221D_126_cx10,   1 => g3221D_126_cx10_ng1
  | .g3221D_126_cx10,   3 => g3221D_126_cx10_ng3
  | .g3221D_16_real10,  1 => g3221D_16_real10_ng1
  | .g3221D_16_real10,  3 => g3221D_16_real10_ng3
  | .g3221D_16_no10,    1 => g3221D_16_no10_ng1
  | .g3221D_16_no10,    3 => g3221D_16_no10_ng3
  | _, _                  => evalG3221DTwoLoop c nGen

/-- Build the 2-loop audit report for a single `SO(10) G_{3221D}` model directly from
`all288GUTModels.zip all288GUTReports`. -/
def mkSO10TwoLoopReport (gutIdx : ℕ) (m : LieModelSpec) (r : GUTUnificationReport) :
    Option SO10TwoLoopModelReport :=
  if !isSO10G3221DSensitive m r.vacuumStatus then none
  else
    match extractSO10Chain m with
    | none => none
    | some c =>
        let s1 := solveSO10Chain c r.nGen
        let ((tLo, tHi), (aLo, aHi)) := evalG3221DTwoLoopCached c r.nGen
        let survGauge := decide (505 / 100 ≤ tLo ∧ 30 ≤ aLo)
        let survFree := decide (454 / 100 ≤ tLo ∧ 25 ≤ aLo)
        some ⟨48 + gutIdx, gutIdx, r.nGen, c, s1.tauX, tLo, tHi, aLo, aHi,
          r.survivesSuperKFixedMixing, survGauge, survGauge != r.survivesSuperKFixedMixing, survFree,
          classifyTwoLoop3 tLo tHi aLo aHi twoLoopBandPrimary,
          classifyTwoLoop3 tLo tHi aLo aHi twoLoopBandMid,
          classifyTwoLoop3 tLo tHi aLo aHi twoLoopBandWide⟩

/-- Complete list of all `22` `SO(10) G_{3221D}` 2-loop reports compiled directly from
`all288GUTModels.zip all288GUTReports`. -/
def all22SO10G3221DTwoLoopReports : List SO10TwoLoopModelReport :=
  ((all288GUTModels.zip all288GUTReports).zipIdx).filterMap fun ((m, r), i) =>
    mkSO10TwoLoopReport i m r

/-- Lookup the 3-way 2-loop verdict (`allowed` / `excluded` / `undecided`) for any global index
in the 360-model menu (returning `some v` for the `22` `SO(10) G_{3221D}` models). -/
def lookupSO10G3221DTwoLoopReport (globalIdx : ℕ) : Option SO10TwoLoopModelReport :=
  all22SO10G3221DTwoLoopReports.find? fun r => r.globalIdx == globalIdx

/-- Pure-data 3-way partition summary for a cohort of `SO(10) G_{3221D}` models. -/
structure TwoLoopCohortPartition where
  total : ℕ
  allowedCount : ℕ
  excludedCount : ℕ
  undecidedCount : ℕ
  gaugeOnlyFlipsCount : ℕ
  freeMixingSurvivesCount : ℕ
  deriving DecidableEq, Repr

def summarizeTwoLoopCohort (rs : List SO10TwoLoopModelReport) : TwoLoopCohortPartition :=
  let cnt (p : SO10TwoLoopModelReport → Bool) := (rs.filter p).length
  ⟨rs.length, cnt fun r => r.verdictPrimary == .allowed,
   cnt fun r => r.verdictPrimary == .excluded, cnt fun r => r.verdictPrimary == .undecided,
   cnt fun r => r.flipsAtGaugeOnlyCentral, cnt fun r => r.survivesFreeMixing2Loop⟩

/-- **Certified Full 22-Model `SO(10) G_{3221D}` Two-Loop Audit Theorem:**
1. Iterating directly over `all288GUTModels.zip all288GUTReports` yields exactly `22` models
   (`11` with `n_g = 1` + `11` with `n_g = 3`), all surviving at 1 loop (`τ_X^{(1)} ≥ 5.05`).
2. **Exact Three-Way Partition Across Pre-Stated Omitted-Physics Uncertainty Bands:**
   - Primary (`±0.30` dec) & Mid (`±0.41` dec):
     - `n_g = 1` (`11`): `3 allowed`, `0 excluded`, `8 undecided` (`6` flip at gauge-only central point, `11/11` survive free mixing);
     - `n_g = 3` (`11`): `5 allowed`, `0 excluded`, `6 undecided` (`6` flip at gauge-only central point, `11/11` survive free mixing);
     - Combined (`22`): `8 allowed`, `0 excluded`, `14 undecided` (`12` flip at gauge-only central point, `22/22` survive free mixing).
   - Wide (`±0.50` dec): `6 allowed` (`3 + 3`), `0 excluded`, `16 undecided` (`8 + 8`).
3. **Real-Valued Super-K Certificates Across All 22 Models:**
   - Every `.allowed` model (`8` at primary `±0.30` dec) satisfies `superKProtonLimit` even at its
     pessimistic edge `τ_X^{(2)} - 11/100` (`±0.30` dec);
   - Every `.undecided` model (`14`) survives `SatisfiesFreeMixingSK2004` & `SatisfiesFreeMixingSK2020`,
     and either flips to failing fixed-mixing `superKProtonLimit` at its exact gauge-only 2-loop
     central value while crossing back above `5.05` at `+11/100` (`12` models), OR passes centrally
     while its pessimistic edge dips below `5.05` (`2` models) — justifying `.undecided` rather
     than forcing a binary verdict!
4. **Strict `n_g = 1` vs. `n_g = 3` Model-Prediction Separation & Non-Vacuous `excluded` Witness:**
   every one of the 4 chains satisfies `tauX2LoopHi(n_g = 1) < tauX2LoopLo(n_g = 3)` (strictly a
   model-prediction shift, NOT a data preference for `n_g = 3`), and `SU(5) [5, 15, 24]` is a
   non-vacuous `.excluded` witness even at the widest `±0.50` decade half-band. -/
theorem so10_g3221D_22_twoLoop_audit_certified :
    let reps := all22SO10G3221DTwoLoopReports
    let ng1 := reps.filter fun r => r.nGen == 1
    let ng3 := reps.filter fun r => r.nGen == 3
    (reps.length = 22 ∧ ng1.length = 11 ∧ ng3.length = 11 ∧
     summarizeTwoLoopCohort ng1 = ⟨11, 3, 0, 8, 6, 11⟩ ∧
     summarizeTwoLoopCohort ng3 = ⟨11, 5, 0, 6, 6, 11⟩ ∧
     summarizeTwoLoopCohort reps = ⟨22, 8, 0, 14, 12, 22⟩ ∧
     reps.all (fun r => r.verdictPrimary == r.verdictMid) = true ∧
     (reps.filter fun r => r.verdictWide == .allowed).length = 6 ∧
     (reps.filter fun r => r.verdictWide == .undecided).length = 16) ∧
    (∀ c ∈ allG3221DChains,
      (evalG3221DTwoLoop c 1).1.2 < (evalG3221DTwoLoop c 3).1.1 ∧
      (evalG3221DTwoLoop c 3).2.2 < (evalG3221DTwoLoop c 1).2.1) ∧
    (∀ r ∈ reps,
      let v := g3221DTwoLoopReal r.chain r.nGen
      SatisfiesFreeMixingSK2004 (massOfTau v.1) (1 / v.2) ∧
      SatisfiesFreeMixingSK2020 (massOfTau v.1) (1 / v.2) ∧
      (r.verdictPrimary = .allowed →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 - (twoLoopBandPrimary : ℝ))) (1 / v.2))) ∧
      (r.verdictPrimary = .undecided → r.flipsAtGaugeOnlyCentral = true →
        ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau v.1) (1 / v.2)) ∧
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 + (twoLoopBandPrimary : ℝ))) (1 / v.2))) ∧
      (r.verdictPrimary = .undecided → r.flipsAtGaugeOnlyCentral = false →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau v.1) (1 / v.2)) ∧
        (r.tauX2LoopLo : ℝ) - (twoLoopBandPrimary : ℝ) < 505 / 100)) ∧
    (classifyTwoLoop3 repSU5_5_15_24_2L.tauX2LoopLo_ng3 repSU5_5_15_24_2L.tauX2LoopHi_ng3
      repSU5_5_15_24_2L.alphaGUTInv2Lo_ng3 repSU5_5_15_24_2L.alphaGUTInv2Hi_ng3 twoLoopBandWide = .excluded) := by
  have hdec :
      let reps := all22SO10G3221DTwoLoopReports
      let ng1 := reps.filter fun r => r.nGen == 1
      let ng3 := reps.filter fun r => r.nGen == 3
      (reps.length = 22 ∧ ng1.length = 11 ∧ ng3.length = 11 ∧
       summarizeTwoLoopCohort ng1 = ⟨11, 3, 0, 8, 6, 11⟩ ∧
       summarizeTwoLoopCohort ng3 = ⟨11, 5, 0, 6, 6, 11⟩ ∧
       summarizeTwoLoopCohort reps = ⟨22, 8, 0, 14, 12, 22⟩ ∧
       reps.all (fun r => r.verdictPrimary == r.verdictMid) = true ∧
       (reps.filter fun r => r.verdictWide == .allowed).length = 6 ∧
       (reps.filter fun r => r.verdictWide == .undecided).length = 16) ∧
      (∀ c ∈ allG3221DChains,
        (evalG3221DTwoLoopCached c 1).1.2 < (evalG3221DTwoLoopCached c 3).1.1 ∧
        (evalG3221DTwoLoopCached c 3).2.2 < (evalG3221DTwoLoopCached c 1).2.1) ∧
      (reps.all fun r =>
        allG3221DChains.contains r.chain && (r.nGen == 1 || r.nGen == 3) &&
        decide (454 / 100 ≤ r.tauX2LoopLo ∧ 25 ≤ r.alphaGUTInv2Lo) &&
        (if r.verdictPrimary == .allowed then
           decide (505 / 100 ≤ r.tauX2LoopLo - twoLoopBandPrimary ∧ 30 ≤ r.alphaGUTInv2Lo)
         else if r.verdictPrimary == .undecided then
           if r.flipsAtGaugeOnlyCentral then
             decide (0 < r.alphaGUTInv2Lo ∧
               ((r.tauX2LoopHi ≤ 4935 / 1000 ∧ r.alphaGUTInv2Hi ≤ 59) ∨
                (r.tauX2LoopHi ≤ 496 / 100 ∧ r.alphaGUTInv2Hi ≤ 44)) ∧
               ((14507 / 2900 ≤ r.tauX2LoopLo + twoLoopBandPrimary ∧ 31 ≤ r.alphaGUTInv2Lo) ∨
                (4949 / 1000 ≤ r.tauX2LoopLo + twoLoopBandPrimary ∧ 56 ≤ r.alphaGUTInv2Lo)))
           else
             decide (505 / 100 ≤ r.tauX2LoopLo ∧ 30 ≤ r.alphaGUTInv2Lo ∧
               r.tauX2LoopLo - twoLoopBandPrimary < 505 / 100)
         else false)) = true ∧
      (classifyTwoLoop3 repSU5_5_15_24_2L.tauX2LoopLo_ng3 repSU5_5_15_24_2L.tauX2LoopHi_ng3
        repSU5_5_15_24_2L.alphaGUTInv2Lo_ng3 repSU5_5_15_24_2L.alphaGUTInv2Hi_ng3 twoLoopBandWide = .excluded) ∧
      (reps.all fun r =>
        r.tauX2LoopLo == (evalG3221DTwoLoopCached r.chain r.nGen).1.1 &&
        r.tauX2LoopHi == (evalG3221DTwoLoopCached r.chain r.nGen).1.2 &&
        r.alphaGUTInv2Lo == (evalG3221DTwoLoopCached r.chain r.nGen).2.1 &&
        r.alphaGUTInv2Hi == (evalG3221DTwoLoopCached r.chain r.nGen).2.2) = true := by
    decide +kernel
  have hcache_eq : ∀ c ∈ allG3221DChains, ∀ n ∈ ([1, 3] : List ℕ),
      evalG3221DTwoLoopCached c n = evalG3221DTwoLoop c n := by
    intro c hc n hn
    simp only [allG3221DChains, List.mem_cons, List.not_mem_nil, or_false] at hc hn
    rcases hc with h | h | h | h <;> rcases hn with h' | h' <;> rw [h, h'] <;> rfl
  refine ⟨hdec.1, fun c hc => ?_, ?_, hdec.2.2.2.1⟩
  · have hsep := hdec.2.1 c hc
    rw [hcache_eq c hc 1 (by simp), hcache_eq c hc 3 (by simp)] at hsep
    exact hsep
  · intro r hr
    have hall := List.all_eq_true.mp hdec.2.2.1 r hr
    have heq := List.all_eq_true.mp hdec.2.2.2.2 r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    simp only [Bool.and_eq_true, List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    have hc : r.chain ∈ allG3221DChains := hall.1.1.1
    have hn : r.nGen ∈ ([1, 3] : List ℕ) := by simpa using hall.1.1.2
    have hcache := hcache_eq r.chain hc r.nGen hn
    have hmem := g3221DTwoLoopReal_mem_ratBounds r.chain hc r.nGen hn
    dsimp only at hmem
    rw [← hcache, ← heq.1.1.1, ← heq.1.1.2, ← heq.1.2, ← heq.2] at hmem
    have h454 : (454 / 100 : ℝ) ≤ (r.tauX2LoopLo : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hall.1.2.1; push_cast at h; exact h
    have h25 : (25 : ℝ) ≤ (r.alphaGUTInv2Lo : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hall.1.2.2; push_cast at h; exact h
    have hfree := tauX_ge_454_100_survives_freeMixing (h454.trans hmem.1) (h25.trans hmem.2.2.1)
    refine ⟨hfree.1, hfree.2, ?_, ?_, ?_⟩
    · intro ha
      have hb := hall.2; simp only [ha, ↓reduceIte, decide_eq_true_eq] at hb
      have h1 : (505 / 100 : ℝ) ≤ (r.tauX2LoopLo : ℝ) - (twoLoopBandPrimary : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hb.1; push_cast at h; exact h
      have h2 : (30 : ℝ) ≤ (r.alphaGUTInv2Lo : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hb.2; push_cast at h; exact h
      exact (tauX_ge_505_100_survives_fixedMixing (by linarith [hmem.1]) (by linarith [hmem.2.2.1])).1
    · intro hu hf
      have hb := hall.2; simp only [hu, hf, reduceCtorEq, ↓reduceIte, decide_eq_true_eq] at hb
      have ha0 : (0 : ℝ) < (g3221DTwoLoopReal r.chain r.nGen).2 :=
        lt_of_lt_of_le (by have h := (Rat.cast_lt (K := ℝ)).mpr hb.1; push_cast at h; exact h) hmem.2.2.1
      have hfail : ¬ superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (g3221DTwoLoopReal r.chain r.nGen).1)
            (1 / (g3221DTwoLoopReal r.chain r.nGen).2)) := by
        rcases hb.2.1 with ⟨ht, ha⟩ | ⟨ht, ha⟩
        · exact tauX_le_4935_1000_fails_fixedMixing
            (hmem.2.1.trans (by have h := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at h; exact h)) ha0
            (hmem.2.2.2.trans (by have h := (Rat.cast_le (K := ℝ)).mpr ha; push_cast at h; exact h))
        · exact tauX_le_496_100_alpha_le_44_fails_fixedMixing
            (hmem.2.1.trans (by have h := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at h; exact h)) ha0
            (hmem.2.2.2.trans (by have h := (Rat.cast_le (K := ℝ)).mpr ha; push_cast at h; exact h))
      have hpass : superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau ((g3221DTwoLoopReal r.chain r.nGen).1 + (twoLoopBandPrimary : ℝ)))
            (1 / (g3221DTwoLoopReal r.chain r.nGen).2)) := by
        rcases hb.2.2 with ⟨ht, ha⟩ | ⟨ht, ha⟩
        · have h1 : (14507 / 2900 : ℝ) ≤ (r.tauX2LoopLo : ℝ) + (twoLoopBandPrimary : ℝ) := by
            have h := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at h; exact h
          have h2 : (31 : ℝ) ≤ (r.alphaGUTInv2Lo : ℝ) := by
            have h := (Rat.cast_le (K := ℝ)).mpr ha; push_cast at h; exact h
          exact (tauX_ge_14507_2900_survives_fixedMixing (by linarith [hmem.1]) (by linarith [hmem.2.2.1])).1
        · have h1 : (4949 / 1000 : ℝ) ≤ (r.tauX2LoopLo : ℝ) + (twoLoopBandPrimary : ℝ) := by
            have h := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at h; exact h
          have h2 : (56 : ℝ) ≤ (r.alphaGUTInv2Lo : ℝ) := by
            have h := (Rat.cast_le (K := ℝ)).mpr ha; push_cast at h; exact h
          exact tauX_ge_4949_1000_alpha_ge_56_survives_fixedMixing (by linarith [hmem.1]) (by linarith [hmem.2.2.1])
      exact ⟨hfail, hpass⟩
    · intro hu hf
      have hb := hall.2; simp only [hu, hf, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hb
      have h1 : (505 / 100 : ℝ) ≤ (r.tauX2LoopLo : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hb.1; push_cast at h; exact h
      have h2 : (30 : ℝ) ≤ (r.alphaGUTInv2Lo : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hb.2.1; push_cast at h; exact h
      have h3 : (r.tauX2LoopLo : ℝ) - (twoLoopBandPrimary : ℝ) < 505 / 100 := by
        have h := (Rat.cast_lt (K := ℝ)).mpr hb.2.2; push_cast at h; exact h
      exact ⟨(tauX_ge_505_100_survives_fixedMixing (h1.trans hmem.1) (h2.trans hmem.2.2.1)).1, h3⟩

end EverythingIsALie.Occam.Unified360V2
