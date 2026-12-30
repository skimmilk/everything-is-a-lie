/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.WeinbergHallThresholds
import EverythingIsALie.Occam.Runs.SO10TwoLoopYukawa.SO10TwoLoopYukawa22Audit

/-!
# Multiplet-Derived Weinberg–Hall Threshold Bands Across All 22 `SO(10) G_{3221D}` Models (`R ∈ {2, 5, 10}`)

Re-classifies every one of the `22` `SO(10) G_{3221D}` models in
`all288GUTModels.zip all288GUTReports` under physical Weinberg–Hall multiplet-derived threshold
bands across all three pre-stated heavy-spectrum splitting boxes `R ∈ {2, 5, 10}` (`M_k ∈ [μ/R, R·μ]`),
keeping the earlier pre-stated generic `±0.30/±0.41/±0.50` dec results completely separate and
untouched:

1. **Exact Derived Maximal Shifts (`Δτ_max(model, R) = S_X(model) · ln(R) / (2π)`):**
   - Adds the exact positive `MS̄` constant gauge-boson matching shift `δτ_X^{const} =
     (c_X · Λ^{const}) / (12π)` (`≈ +0.019` decades) to the certified Yukawa-coupled 2-loop
     enclosures `evalG3221DTwoLoopYukawaCached`.
   - Evaluates ALL THREE pre-stated splitting boxes `R ∈ {2, 5, 10}` under both:
     - **Degenerate heavy gauge bosons (`M_V = μ`) + D-parity-paired heavy scalars**:
       - `R = 2`: **`10 allowed (5 + 5), 0 excluded, 12 undecided (6 + 6)`** (free-mixing: `22/22`);
       - `R = 5`: **`2 allowed (1 + 1: strictly {16_H, 210_H}), 0 excluded, 20 undecided (10 + 10)`** (free-mixing: `10/22`);
       - `R = 10`: **`0 allowed, 0 excluded, 22 undecided (11 + 11)`** (free-mixing: `8/22`).
     - **Relative gauge-boson splitting (`M_X ≡ M_{V(3,2,2)}`, `M_I ≡ M_{W_R}`, `M_{V(3,1,1)}/M_X ∈ [1/R, R]`) + D-parity scalars**:
       - `R = 2`: **`6 allowed (2 + 4), 0 excluded, 16 undecided (9 + 7)`** (free-mixing: `22/22`);
       - `R = 5`: **`0 allowed, 0 excluded, 22 undecided`** (free-mixing: `9/22`);
       - `R = 10`: **`0 allowed, 0 excluded, 22 undecided`** (free-mixing: `1/22`).
     - **Unpaired heavy scalars (no D-parity mass degeneracy)** and **full independent gauge-boson splitting** are also reported explicitly (`6/0/16 → 0/0/22 → 0/0/22` and `0/0/22` across `R = 2, 5, 10`).
2. **Honest Resolution Verdict & Non-Tuning Principle:**
   - **Zero of the 12 previously `undecided` `126̄_H` models resolve** (neither `.allowed` nor
     `.excluded`) at `R = 2`, `R = 5`, OR `R = 10`: heavy `126̄_H + 210_H` yields `S_D ≥ 1.932`,
     giving `Δ_max ≥ ±0.582` decades even at `R = 2` (and `> 4.2` units in `α₃⁻¹` at `R = 10`!).
   - Whenever a splitting box `[μ/R, R·μ]` contains both allowed and excluded spectra, the verdict
     is strictly `.undecided`: selecting a surviving corner of the box uses the heavy splittings
     as free parameters rather than a parameter-free prediction.
   - Proves exact monotonicity `Δτ_max(model, R₁) ≤ Δτ_max(model, R₂)` for `1 ≤ R₁ ≤ R₂`:
     **tightening `R` is strictly a modeling assumption about the unmeasured heavy spectrum, not a
     reduction of experimental error**.
-/

open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator
open SymmetryPhysics.Gauge.CertifiedReductive
open EverythingIsALie.AutomatedTheorySearch
open EverythingIsALie.Data EverythingIsALie.Likelihood
open EverythingIsALie.Occam
open EverythingIsALie.Translators EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360 EverythingIsALie.Occam.Unified360Occam
open EverythingIsALie.Occam.Unified360V2
open EverythingIsALie.Occam.SO10TwoLoopYukawa

namespace EverythingIsALie.Occam.SO10ThresholdsAndBTau

/-! ## 1. Certified Real Bounds on `ln(R) / (2π)` (`R ∈ {2, 5, 10}`) and `1 / (12π)` -/

/-- Certified rational upper/lower bounds on `ln(2) / (2π)`, `ln(5) / (2π)`, `ln(10) / (2π)`. -/
def ln2Over2PiLo : ℚ := 11031 / 100000
def ln2Over2PiHi : ℚ := 11033 / 100000
def ln5Over2PiLo : ℚ := 25613 / 100000
def ln5Over2PiHi : ℚ := 25617 / 100000
def ln10Over2PiLo : ℚ := 36644 / 100000
def ln10Over2PiHi : ℚ := 36650 / 100000

/-- Pre-stated heavy-spectrum splitting box factor `R ∈ {2, 5, 10}` (`M_k ∈ [μ/R, R·μ]`). -/
inductive SplittingBoxR where
  | r2 | r5 | r10
  deriving DecidableEq, Repr

def SplittingBoxR.valReal : SplittingBoxR → ℝ
  | .r2 => 2 | .r5 => 5 | .r10 => 10

def SplittingBoxR.lnOver2PiLo : SplittingBoxR → ℚ
  | .r2 => ln2Over2PiLo | .r5 => ln5Over2PiLo | .r10 => ln10Over2PiLo

def SplittingBoxR.lnOver2PiHi : SplittingBoxR → ℚ
  | .r2 => ln2Over2PiHi | .r5 => ln5Over2PiHi | .r10 => ln10Over2PiHi

/-- Certified real-number enclosures for `Real.log R / (2 * Real.pi)` across `R ∈ {2, 5, 10}`,
proved directly from Mathlib's `Real.log_two_gt_d9`, `Real.log_two_lt_d9`, `Real.pi_gt_d4`,
`Real.pi_lt_d4`, and the 4-subinterval Padé `[2/2]` bound `segLogSplit4_rat_bounds` on `ln(5/4)`. -/
theorem lnR_over_2pi_certified :
    ((ln2Over2PiLo : ℝ) ≤ Real.log 2 / (2 * Real.pi) ∧
      Real.log 2 / (2 * Real.pi) ≤ (ln2Over2PiHi : ℝ)) ∧
    ((ln5Over2PiLo : ℝ) ≤ Real.log 5 / (2 * Real.pi) ∧
      Real.log 5 / (2 * Real.pi) ≤ (ln5Over2PiHi : ℝ)) ∧
    ((ln10Over2PiLo : ℝ) ≤ Real.log 10 / (2 * Real.pi) ∧
      Real.log 10 / (2 * Real.pi) ≤ (ln10Over2PiHi : ℝ)) := by
  have hpiLo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hl2Lo : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2Hi : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h54 := segLogSplit4_rat_bounds (aHi := 1) (b := 1) (dt := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hseg : segLogTerm ((1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ((1 / 4 : ℚ) : ℝ) = Real.log (5 / 4) := by
    unfold segLogTerm; push_cast; norm_num
  rw [hseg] at h54
  have h54LoQ : (22314 / 100000 : ℚ) ≤ segLogSplit4LoRat 1 1 (1 / 4) := by decide +kernel
  have h54HiQ : segLogSplit4HiRat 1 1 (1 / 4) ≤ (22315 / 100000 : ℚ) := by decide +kernel
  have h54Lo : (22314 / 100000 : ℝ) ≤ Real.log (5 / 4) :=
    le_trans (by have := (Rat.cast_le (K := ℝ)).mpr h54LoQ; push_cast at this; exact this) h54.1
  have h54Hi : Real.log (5 / 4) ≤ (22315 / 100000 : ℝ) :=
    le_trans h54.2 (by have := (Rat.cast_le (K := ℝ)).mpr h54HiQ; push_cast at this; exact this)
  have hlog5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h4]; ring
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl5Lo : (160943 / 100000 : ℝ) < Real.log 5 := by linarith
  have hl5Hi : Real.log 5 < (160945 / 100000 : ℝ) := by linarith
  have hl10Lo : (230257 / 100000 : ℝ) < Real.log 10 := by linarith
  have hl10Hi : Real.log 10 < (230260 / 100000 : ℝ) := by linarith
  have h2piPos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold ln2Over2PiLo; push_cast; rw [le_div_iff₀ h2piPos]; nlinarith
  · unfold ln2Over2PiHi; push_cast; rw [div_le_iff₀ h2piPos]; nlinarith
  · unfold ln5Over2PiLo; push_cast; rw [le_div_iff₀ h2piPos]; nlinarith
  · unfold ln5Over2PiHi; push_cast; rw [div_le_iff₀ h2piPos]; nlinarith
  · unfold ln10Over2PiLo; push_cast; rw [le_div_iff₀ h2piPos]; nlinarith
  · unfold ln10Over2PiHi; push_cast; rw [div_le_iff₀ h2piPos]; nlinarith

/-- Real-valued Weinberg–Hall maximal threshold half-band in `τ_X` units:
`Δτ_max(S, R) = S · ln(R) / (2π)`. -/
noncomputable def deltaTauMaxReal (S : ℚ) (R : ℝ) : ℝ :=
  (S : ℝ) * (Real.log R / (2 * Real.pi))

/-- **Monotonicity of Multiplet Threshold Bands in `R`:**
For any non-negative linear response sum `S ≥ 0` and any `1 ≤ R₁ ≤ R₂`,
`0 ≤ Δτ_max(S, R₁) ≤ Δτ_max(S, R₂)`. Tightening `R` strictly shrinks the band and is purely a
modeling assumption about the unmeasured heavy spectrum, never a reduction of experimental error. -/
theorem threshold_band_monotone_in_R {S : ℚ} (hS : 0 ≤ S) {R₁ R₂ : ℝ}
    (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂) :
    0 ≤ deltaTauMaxReal S R₁ ∧ deltaTauMaxReal S R₁ ≤ deltaTauMaxReal S R₂ := by
  have hSR : (0 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hlog1 : 0 ≤ Real.log R₁ := Real.log_nonneg h1
  have hlog12 : Real.log R₁ ≤ Real.log R₂ := Real.log_le_log (by linarith) h12
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold deltaTauMaxReal
  exact ⟨mul_nonneg hSR (div_nonneg hlog1 h2pi.le),
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog12 h2pi.le) hSR⟩

/-- Exact real-valued `MS̄` constant gauge-boson matching shift `δτ_X^{const}(c) = (c_X · Λ^{const}) / (12π)`
and its certified rational lower/upper enclosures. -/
noncomputable def constDeltaTauXReal (c : SO10IntermediateChain) : ℝ :=
  (constShift12PiTauX c : ℝ) / (12 * Real.pi)

def constDeltaTauXLoRat (c : SO10IntermediateChain) : ℚ :=
  constShift12PiTauX c / (12 * (31416 / 10000 : ℚ))

def constDeltaTauXHiRat (c : SO10IntermediateChain) : ℚ :=
  constShift12PiTauX c / (12 * (31415 / 10000 : ℚ))

theorem constDeltaTauXReal_mem_ratBounds :
    ∀ c ∈ allG3221DChains,
      (constDeltaTauXLoRat c : ℝ) ≤ constDeltaTauXReal c ∧
      constDeltaTauXReal c ≤ (constDeltaTauXHiRat c : ℝ) := by
  have hpos : ∀ c ∈ allG3221DChains, 0 < constShift12PiTauX c :=
    fun c hc => (constant_gauge_matching_telescopes.2.2.2.2.2.2.2 c hc).1
  intro c hc
  have hqR : (0 : ℝ) < (constShift12PiTauX c : ℝ) := by exact_mod_cast hpos c hc
  have hpiLo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  unfold constDeltaTauXLoRat constDeltaTauXHiRat constDeltaTauXReal
  push_cast
  exact ⟨div_le_div_of_nonneg_left hqR.le (by positivity) (by linarith),
    div_le_div_of_nonneg_left hqR.le (by positivity) (by linarith)⟩

/-- Heavy `126̄_H` inverse-coupling shift certificate at `R = 10`:
`70 · ln(10) / (12π) > 42 / 10` (`> 4.2` units in `α₃⁻¹`!). -/
theorem heavy_126bar_alpha3_shift_at_R10_gt_42_10 :
    (42 / 10 : ℝ) < (70 : ℝ) * Real.log 10 / (12 * Real.pi) := by
  have h10 := lnR_over_2pi_certified.2.2.1
  unfold ln10Over2PiLo at h10
  push_cast at h10
  have heq : (70 : ℝ) * Real.log 10 / (12 * Real.pi) = (70 / 6 : ℝ) * (Real.log 10 / (2 * Real.pi)) := by
    ring
  rw [heq]; linarith

/-! ## 2. Direct Algorithmic Extraction of All 22 Models' Multiplet Threshold Reports -/

/-- Extract the exact `List SO10ScalarTag` directly from `m : LieModelSpec` (preserving the
canonical order of `allSO10Scalars`, zero hardcoded indices). -/
def extractSO10ScalarTags (m : LieModelSpec) : List SO10ScalarTag :=
  if hG : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
    let hasTag (t : SO10RepTag) := m.scalars.any fun s => classifySO10Rep (s.reps i0) == some t
    let tagOf : SO10ScalarTag → SO10RepTag
      | .s10 => .r10 | .s16 => .r16 | .s126b => .r126bar | .s45 => .r45
      | .s54 => .r54 | .s120 => .r120 | .s210 => .r210
    allSO10Scalars.filter fun s => hasTag (tagOf s)
  else []

/-- Pure-data Weinberg–Hall multiplet-derived threshold report for one of the `22` `SO(10) G_{3221D}`
models (strictly zero `Prop` fields). Keeps the exact multiplet response sums, constant `MS̄`
gauge matching shift, and all three pre-stated `R ∈ {2, 5, 10}` verdicts across degenerate-gauge
D-parity scalars (`D`), relative `V_{311}` gauge-splitting (`DV311`), unpaired scalars (`NoD`),
and full independent gauge-splitting (`DVAll`) clearly separate from the generic `±0.30/±0.41/±0.50`
dec baseline! -/
structure SO10MultipletThresholdReport where
  globalIdx : ℕ
  gutIdx : ℕ
  nGen : ℕ
  scalarTags : List SO10ScalarTag
  chain : SO10IntermediateChain
  sScalarDParity : ℚ
  sScalarUnpaired : ℚ
  sRelGaugeV311 : ℚ
  sAllVectors : ℚ
  tauXWithConstLo : ℚ
  tauXWithConstHi : ℚ
  alphaGUTInvLo : ℚ
  alphaGUTInvHi : ℚ
  -- Primary derived verdicts: D-parity scalars + degenerate heavy gauge bosons (`M_V = μ`)
  verdictD_R2 : TwoLoopVerdict3
  verdictD_R5 : TwoLoopVerdict3
  verdictD_R10 : TwoLoopVerdict3
  freeMixD_R2 : Bool
  freeMixD_R5 : Bool
  freeMixD_R10 : Bool
  -- Relative gauge-boson splitting (`M_X ≡ M_{V(3,2,2)}`, `M_I ≡ M_{W_R}`, `M_{V(3,1,1)}/M_X ∈ [1/R, R]`)
  verdictDV311_R2 : TwoLoopVerdict3
  verdictDV311_R5 : TwoLoopVerdict3
  verdictDV311_R10 : TwoLoopVerdict3
  freeMixDV311_R2 : Bool
  freeMixDV311_R5 : Bool
  freeMixDV311_R10 : Bool
  -- Unpaired scalars (no D-parity degeneracy at `M_X`) + degenerate heavy gauge bosons
  verdictNoD_R2 : TwoLoopVerdict3
  verdictNoD_R5 : TwoLoopVerdict3
  verdictNoD_R10 : TwoLoopVerdict3
  -- Full independent heavy gauge-boson splitting + D-parity scalars
  verdictDVAll_R2 : TwoLoopVerdict3
  verdictDVAll_R5 : TwoLoopVerdict3
  verdictDVAll_R10 : TwoLoopVerdict3
  deriving DecidableEq, Repr

/-- Build one multiplet-derived threshold report directly from `(m, r)` in
`all288GUTModels.zip all288GUTReports`. -/
def mkSO10MultipletThresholdReport (gutIdx : ℕ) (m : LieModelSpec) (r : GUTUnificationReport) :
    Option SO10MultipletThresholdReport :=
  if !isSO10G3221DSensitive m r.vacuumStatus then none
  else
    match extractSO10Chain m with
    | none => none
    | some c =>
        let tags := extractSO10ScalarTags m
        let b := evalG3221DTwoLoopYukawaCached c r.nGen .primary
        let tLo := b.tauXLo + constDeltaTauXLoRat c
        let tHi := b.tauXHi + constDeltaTauXHiRat c
        let sD := maxRespScalarDParityX tags c
        let sNoD := maxRespScalarUnpairedX tags c
        let sV311 := respRelGaugeV311X c
        let sVAll := maxRespAllVectorsX c
        let cl (S : ℚ) (R : SplittingBoxR) :=
          classifyTwoLoopExactSK tLo tHi b.alphaGUTInvLo b.alphaGUTInvHi (S * R.lnOver2PiHi)
        let fm (S : ℚ) (R : SplittingBoxR) :=
          decide (454 / 100 ≤ tLo - S * R.lnOver2PiHi ∧ 25 ≤ b.alphaGUTInvLo)
        some ⟨48 + gutIdx, gutIdx, r.nGen, tags, c, sD, sNoD, sV311, sVAll,
          tLo, tHi, b.alphaGUTInvLo, b.alphaGUTInvHi,
          cl sD .r2, cl sD .r5, cl sD .r10,
          fm sD .r2, fm sD .r5, fm sD .r10,
          cl (sD + sV311) .r2, cl (sD + sV311) .r5, cl (sD + sV311) .r10,
          fm (sD + sV311) .r2, fm (sD + sV311) .r5, fm (sD + sV311) .r10,
          cl sNoD .r2, cl sNoD .r5, cl sNoD .r10,
          cl (sD + sVAll) .r2, cl (sD + sVAll) .r5, cl (sD + sVAll) .r10⟩

/-- Complete list of all `22` `SO(10) G_{3221D}` multiplet-threshold reports compiled directly from
`all288GUTModels.zip all288GUTReports`. -/
def all22SO10MultipletThresholdReports : List SO10MultipletThresholdReport :=
  ((all288GUTModels.zip all288GUTReports).zipIdx).filterMap fun ((m, r), i) =>
    mkSO10MultipletThresholdReport i m r

/-- Lookup the multiplet-threshold report for any global index in the 360-model menu. -/
def lookupSO10MultipletThresholdReport (globalIdx : ℕ) : Option SO10MultipletThresholdReport :=
  all22SO10MultipletThresholdReports.find? fun r => r.globalIdx == globalIdx

/-- Pure-data 3-way cohort summary for a multiplet-derived threshold view. -/
structure MultipletThresholdPartition where
  total : ℕ
  allowedCount : ℕ
  excludedCount : ℕ
  undecidedCount : ℕ
  freeMixingSurvivesCount : ℕ
  deriving DecidableEq, Repr

def summarizeMultipletCohort (vOf : SO10MultipletThresholdReport → TwoLoopVerdict3)
    (fmOf : SO10MultipletThresholdReport → Bool)
    (rs : List SO10MultipletThresholdReport) : MultipletThresholdPartition :=
  let cnt (p : SO10MultipletThresholdReport → Bool) := (rs.filter p).length
  ⟨rs.length, cnt fun r => vOf r == .allowed,
   cnt fun r => vOf r == .excluded, cnt fun r => vOf r == .undecided,
   cnt fmOf⟩

/-! ## 3. Certified 22-Model Multiplet-Derived Threshold Audit Theorem (`R ∈ {2, 5, 10}`) -/

/-- **Certified Full 22-Model `SO(10) G_{3221D}` Weinberg–Hall Multiplet Threshold Audit:**
1. **Exact Derived Counts Across Pre-Stated Splitting Boxes `R ∈ {2, 5, 10}`:**
   - **Degenerate heavy gauge bosons + D-parity-paired heavy scalars:**
     - `R = 2`: `(22, 10, 0, 12, 22)` (`n_g = 1`: `5/0/6`, `n_g = 3`: `5/0/6`);
     - `R = 5`: `(22, 2, 0, 20, 10)` (`n_g = 1`: `1/0/10`, `n_g = 3`: `1/0/10`; solely `{16_H, 210_H}`);
     - `R = 10`: `(22, 0, 0, 22, 8)` (`n_g = 1`: `0/0/11`, `n_g = 3`: `0/0/11`).
   - **Relative gauge-boson splitting (`M_{V(3,1,1)}/M_{V(3,2,2)} ∈ [1/R, R]`) + D-parity scalars:**
     - `R = 2`: `(22, 6, 0, 16, 22)` (`n_g = 1`: `2/0/9`, `n_g = 3`: `4/0/7`);
     - `R = 5`: `(22, 0, 0, 22, 9)`; `R = 10`: `(22, 0, 0, 22, 1)`.
   - **Unpaired scalars (degenerate gauge):** `R = 2`: `6/0/16`; `R = 5`: `0/0/22`; `R = 10`: `0/0/22`.
   - **Full independent gauge splitting:** `0/0/22` across all `R ∈ {2, 5, 10}`.
2. **None of the 12 Previously `undecided` `126̄_H` Models Resolve:**
   Every model containing `126̄_H` (`12` models) remains strictly `.undecided` across ALL `R ∈ {2, 5, 10}`
   and ALL four threshold prescriptions (`D`, `DV311`, `NoD`, `DVAll`).
3. **Real-Valued Super-K Soundness Certificates Across All 22 Models:**
   For every model and every `R ∈ {2, 5, 10}`, `.allowed` proves fixed-mixing Super-K 2020
   survival across the ENTIRE heavy-spectrum splitting box `[μ/R, R·μ]` at the true real-valued
   `τ_X^{(2,y)} + δτ_X^{const} - Δτ_max(model, R)`, and `freeMix = true` proves BOTH
   `SatisfiesFreeMixingSK2004` and `SatisfiesFreeMixingSK2020` across the entire box!
4. **Non-Vacuous Concrete Witnesses:**
   - `{16_H, 210_H}` (`n_g = 3`): `.allowed` at `R = 2` and `R = 5`, `.undecided` at `R = 10`;
   - `{16_H, 45_H, 210_H}` (`n_g = 3`): `.allowed` at `R = 2` (even with `V_{311}` splitting),
     `.undecided` at `R = 5`;
   - `{126̄_H, 210_H}` (`n_g = 3`): `.undecided` across all `R ∈ {2, 5, 10}`. -/
theorem so10_g3221D_22_multiplet_threshold_audit_certified :
    let reps := all22SO10MultipletThresholdReports
    let ng1 := reps.filter fun r => r.nGen == 1
    let ng3 := reps.filter fun r => r.nGen == 3
    (reps.length = 22 ∧ ng1.length = 11 ∧ ng3.length = 11 ∧
     summarizeMultipletCohort (·.verdictD_R2) (·.freeMixD_R2) ng1 = ⟨11, 5, 0, 6, 11⟩ ∧
     summarizeMultipletCohort (·.verdictD_R2) (·.freeMixD_R2) ng3 = ⟨11, 5, 0, 6, 11⟩ ∧
     summarizeMultipletCohort (·.verdictD_R2) (·.freeMixD_R2) reps = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeMultipletCohort (·.verdictD_R5) (·.freeMixD_R5) ng1 = ⟨11, 1, 0, 10, 5⟩ ∧
     summarizeMultipletCohort (·.verdictD_R5) (·.freeMixD_R5) ng3 = ⟨11, 1, 0, 10, 5⟩ ∧
     summarizeMultipletCohort (·.verdictD_R5) (·.freeMixD_R5) reps = ⟨22, 2, 0, 20, 10⟩ ∧
     summarizeMultipletCohort (·.verdictD_R10) (·.freeMixD_R10) reps = ⟨22, 0, 0, 22, 8⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R2) (·.freeMixDV311_R2) ng1 = ⟨11, 2, 0, 9, 11⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R2) (·.freeMixDV311_R2) ng3 = ⟨11, 4, 0, 7, 11⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R2) (·.freeMixDV311_R2) reps = ⟨22, 6, 0, 16, 22⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R5) (·.freeMixDV311_R5) reps = ⟨22, 0, 0, 22, 9⟩ ∧
     summarizeMultipletCohort (·.verdictDV311_R10) (·.freeMixDV311_R10) reps = ⟨22, 0, 0, 22, 1⟩ ∧
     (reps.filter fun r => r.verdictNoD_R2 == .allowed).length = 6 ∧
     (reps.filter fun r => r.verdictNoD_R5 == .undecided).length = 22 ∧
     (reps.filter fun r => r.verdictNoD_R10 == .undecided).length = 22 ∧
     (reps.filter fun r => r.verdictDVAll_R2 == .undecided).length = 22 ∧
     (reps.filter fun r => r.verdictDVAll_R5 == .undecided).length = 22 ∧
     (reps.filter fun r => r.verdictDVAll_R10 == .undecided).length = 22) ∧
    ((reps.filter fun r => r.scalarTags.contains .s126b).length = 12 ∧
     (reps.all fun r =>
       if r.scalarTags.contains .s126b then
         r.verdictD_R2 == .undecided && r.verdictD_R5 == .undecided && r.verdictD_R10 == .undecided &&
         r.verdictDV311_R2 == .undecided && r.verdictNoD_R2 == .undecided && r.verdictDVAll_R2 == .undecided
       else true) = true) ∧
    (∀ r ∈ reps,
      let v := g3221DTwoLoopYukawaReal r.chain r.nGen .primary
      let τ0 := v.1 + constDeltaTauXReal r.chain
      (r.verdictD_R2 = .allowed →
        superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 2)) (1 / v.2.2))) ∧
      (r.verdictD_R5 = .allowed →
        superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 5)) (1 / v.2.2))) ∧
      (r.verdictDV311_R2 = .allowed →
        superKProtonLimit.satisfiedBy
          (protonLifetimeYr (massOfTau (τ0 - deltaTauMaxReal (r.sScalarDParity + r.sRelGaugeV311) 2)) (1 / v.2.2))) ∧
      (r.freeMixD_R2 = true →
        SatisfiesFreeMixingSK2004 (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 2)) (1 / v.2.2) ∧
        SatisfiesFreeMixingSK2020 (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 2)) (1 / v.2.2)) ∧
      (r.freeMixD_R5 = true →
        SatisfiesFreeMixingSK2004 (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 5)) (1 / v.2.2) ∧
        SatisfiesFreeMixingSK2020 (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 5)) (1 / v.2.2)) ∧
      (r.freeMixD_R10 = true →
        SatisfiesFreeMixingSK2004 (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 10)) (1 / v.2.2) ∧
        SatisfiesFreeMixingSK2020 (massOfTau (τ0 - deltaTauMaxReal r.sScalarDParity 10)) (1 / v.2.2))) ∧
    ((∃ r ∈ reps, r.scalarTags = [.s16, .s210] ∧ r.nGen = 3 ∧
        r.verdictD_R2 = .allowed ∧ r.verdictD_R5 = .allowed ∧ r.verdictD_R10 = .undecided) ∧
     (∃ r ∈ reps, r.scalarTags = [.s16, .s45, .s210] ∧ r.nGen = 3 ∧
        r.verdictD_R2 = .allowed ∧ r.verdictDV311_R2 = .allowed ∧ r.verdictD_R5 = .undecided) ∧
     (∃ r ∈ reps, r.scalarTags = [.s126b, .s210] ∧ r.nGen = 3 ∧
        r.verdictD_R2 = .undecided ∧ r.verdictD_R5 = .undecided ∧ r.verdictD_R10 = .undecided)) := by
  have hdec :
      let reps := all22SO10MultipletThresholdReports
      let ng1 := reps.filter fun r => r.nGen == 1
      let ng3 := reps.filter fun r => r.nGen == 3
      (reps.length = 22 ∧ ng1.length = 11 ∧ ng3.length = 11 ∧
       summarizeMultipletCohort (·.verdictD_R2) (·.freeMixD_R2) ng1 = ⟨11, 5, 0, 6, 11⟩ ∧
       summarizeMultipletCohort (·.verdictD_R2) (·.freeMixD_R2) ng3 = ⟨11, 5, 0, 6, 11⟩ ∧
       summarizeMultipletCohort (·.verdictD_R2) (·.freeMixD_R2) reps = ⟨22, 10, 0, 12, 22⟩ ∧
       summarizeMultipletCohort (·.verdictD_R5) (·.freeMixD_R5) ng1 = ⟨11, 1, 0, 10, 5⟩ ∧
       summarizeMultipletCohort (·.verdictD_R5) (·.freeMixD_R5) ng3 = ⟨11, 1, 0, 10, 5⟩ ∧
       summarizeMultipletCohort (·.verdictD_R5) (·.freeMixD_R5) reps = ⟨22, 2, 0, 20, 10⟩ ∧
       summarizeMultipletCohort (·.verdictD_R10) (·.freeMixD_R10) reps = ⟨22, 0, 0, 22, 8⟩ ∧
       summarizeMultipletCohort (·.verdictDV311_R2) (·.freeMixDV311_R2) ng1 = ⟨11, 2, 0, 9, 11⟩ ∧
       summarizeMultipletCohort (·.verdictDV311_R2) (·.freeMixDV311_R2) ng3 = ⟨11, 4, 0, 7, 11⟩ ∧
       summarizeMultipletCohort (·.verdictDV311_R2) (·.freeMixDV311_R2) reps = ⟨22, 6, 0, 16, 22⟩ ∧
       summarizeMultipletCohort (·.verdictDV311_R5) (·.freeMixDV311_R5) reps = ⟨22, 0, 0, 22, 9⟩ ∧
       summarizeMultipletCohort (·.verdictDV311_R10) (·.freeMixDV311_R10) reps = ⟨22, 0, 0, 22, 1⟩ ∧
       (reps.filter fun r => r.verdictNoD_R2 == .allowed).length = 6 ∧
       (reps.filter fun r => r.verdictNoD_R5 == .undecided).length = 22 ∧
       (reps.filter fun r => r.verdictNoD_R10 == .undecided).length = 22 ∧
       (reps.filter fun r => r.verdictDVAll_R2 == .undecided).length = 22 ∧
       (reps.filter fun r => r.verdictDVAll_R5 == .undecided).length = 22 ∧
       (reps.filter fun r => r.verdictDVAll_R10 == .undecided).length = 22) ∧
      ((reps.filter fun r => r.scalarTags.contains .s126b).length = 12 ∧
       (reps.all fun r =>
         if r.scalarTags.contains .s126b then
           r.verdictD_R2 == .undecided && r.verdictD_R5 == .undecided && r.verdictD_R10 == .undecided &&
           r.verdictDV311_R2 == .undecided && r.verdictNoD_R2 == .undecided && r.verdictDVAll_R2 == .undecided
         else true) = true) ∧
      (reps.all fun r =>
        let b := evalG3221DTwoLoopYukawaCached r.chain r.nGen .primary
        let tLo := b.tauXLo + constDeltaTauXLoRat r.chain
        let tHi := b.tauXHi + constDeltaTauXHiRat r.chain
        allG3221DChains.contains r.chain && (r.nGen == 1 || r.nGen == 3) &&
        decide (0 < b.alphaGUTInvLo ∧ 0 ≤ r.sScalarDParity ∧ 0 ≤ r.sRelGaugeV311 ∧
          r.tauXWithConstLo = tLo ∧ r.tauXWithConstHi = tHi ∧
          r.alphaGUTInvLo = b.alphaGUTInvLo ∧ r.alphaGUTInvHi = b.alphaGUTInvHi ∧
          r.verdictD_R2 = classifyTwoLoopExactSK tLo tHi b.alphaGUTInvLo b.alphaGUTInvHi (r.sScalarDParity * ln2Over2PiHi) ∧
          r.verdictD_R5 = classifyTwoLoopExactSK tLo tHi b.alphaGUTInvLo b.alphaGUTInvHi (r.sScalarDParity * ln5Over2PiHi) ∧
          r.verdictDV311_R2 = classifyTwoLoopExactSK tLo tHi b.alphaGUTInvLo b.alphaGUTInvHi ((r.sScalarDParity + r.sRelGaugeV311) * ln2Over2PiHi) ∧
          r.freeMixD_R2 = decide (454 / 100 ≤ tLo - r.sScalarDParity * ln2Over2PiHi ∧ 25 ≤ b.alphaGUTInvLo) ∧
          r.freeMixD_R5 = decide (454 / 100 ≤ tLo - r.sScalarDParity * ln5Over2PiHi ∧ 25 ≤ b.alphaGUTInvLo) ∧
          r.freeMixD_R10 = decide (454 / 100 ≤ tLo - r.sScalarDParity * ln10Over2PiHi ∧ 25 ≤ b.alphaGUTInvLo))) = true ∧
      ((reps.any fun r => r.scalarTags == [.s16, .s210] && r.nGen == 3 &&
          r.verdictD_R2 == .allowed && r.verdictD_R5 == .allowed && r.verdictD_R10 == .undecided) = true ∧
       (reps.any fun r => r.scalarTags == [.s16, .s45, .s210] && r.nGen == 3 &&
          r.verdictD_R2 == .allowed && r.verdictDV311_R2 == .allowed && r.verdictD_R5 == .undecided) = true ∧
       (reps.any fun r => r.scalarTags == [.s126b, .s210] && r.nGen == 3 &&
          r.verdictD_R2 == .undecided && r.verdictD_R5 == .undecided && r.verdictD_R10 == .undecided) = true) := by
    decide +kernel
  refine ⟨hdec.1, hdec.2.1, fun r hr => ?_, ?_⟩
  · have hall := List.all_eq_true.mp hdec.2.2.1 r hr
    simp only [Bool.and_eq_true, List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨hc, hn⟩, hf⟩
    have hnMem : r.nGen ∈ ([1, 3] : List ℕ) := by simpa using hn
    have hmem := g3221DTwoLoopYukawaReal_mem_ratBounds r.chain hc r.nGen hnMem .primary (by simp [allYukawaMatchingModes])
    rw [← evalG3221DTwoLoopYukawaCached_eq r.chain hc r.nGen hnMem] at hmem
    have hconst := constDeltaTauXReal_mem_ratBounds r.chain hc
    set b := evalG3221DTwoLoopYukawaCached r.chain r.nGen .primary
    set v := g3221DTwoLoopYukawaReal r.chain r.nGen .primary
    set τ0 := v.1 + constDeltaTauXReal r.chain
    have ha0 : (0 : ℝ) < v.2.2 := lt_of_lt_of_le (by exact_mod_cast hf.1) hmem.2.2.2.2.1
    have htLo : ((b.tauXLo + constDeltaTauXLoRat r.chain : ℚ) : ℝ) ≤ τ0 := by
      push_cast; linarith [hmem.1, hconst.1]
    have htHi : τ0 ≤ ((b.tauXHi + constDeltaTauXHiRat r.chain : ℚ) : ℝ) := by
      push_cast; linarith [hmem.2.1, hconst.2]
    have hSDnn : (0 : ℝ) ≤ (r.sScalarDParity : ℝ) := by exact_mod_cast hf.2.1
    have hSVnn : (0 : ℝ) ≤ (r.sScalarDParity : ℝ) + (r.sRelGaugeV311 : ℝ) := by
      have : (0 : ℚ) ≤ r.sScalarDParity + r.sRelGaugeV311 := by linarith [hf.2.1, hf.2.2.1]
      have hR := (Rat.cast_le (K := ℝ)).mpr this; push_cast at hR; exact hR
    have hln := lnR_over_2pi_certified
    have hle2 : deltaTauMaxReal r.sScalarDParity 2 ≤ ((r.sScalarDParity * ln2Over2PiHi : ℚ) : ℝ) := by
      unfold deltaTauMaxReal; push_cast; exact mul_le_mul_of_nonneg_left hln.1.2 hSDnn
    have hle5 : deltaTauMaxReal r.sScalarDParity 5 ≤ ((r.sScalarDParity * ln5Over2PiHi : ℚ) : ℝ) := by
      unfold deltaTauMaxReal; push_cast; exact mul_le_mul_of_nonneg_left hln.2.1.2 hSDnn
    have hle10 : deltaTauMaxReal r.sScalarDParity 10 ≤ ((r.sScalarDParity * ln10Over2PiHi : ℚ) : ℝ) := by
      unfold deltaTauMaxReal; push_cast; exact mul_le_mul_of_nonneg_left hln.2.2.2 hSDnn
    have hle2V : deltaTauMaxReal (r.sScalarDParity + r.sRelGaugeV311) 2 ≤
        (((r.sScalarDParity + r.sRelGaugeV311) * ln2Over2PiHi : ℚ) : ℝ) := by
      unfold deltaTauMaxReal; push_cast; exact mul_le_mul_of_nonneg_left hln.1.2 hSVnn
    have hmonoSK : ∀ {x y a : ℝ}, x ≤ y → 0 < a →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau x) (1 / a)) →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau y) (1 / a)) := by
      intro x y a hxy ha hsat
      rw [superK_satisfiedBy_iff] at hsat ⊢
      have hM := massOfTau_mono hxy
      have hposM := massOfTau_pos x
      have hrew : ∀ M : ℝ, protonLifetimeYr M (1 / a) =
          M ^ 4 * a ^ 2 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5) := by
        intro M; unfold protonLifetimeYr; field_simp [ha.ne']
      rw [hrew] at hsat; rw [hrew]
      have hc : (0 : ℝ) < (protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5 := by
        unfold protonCHadYr protonMassGeV; push_cast; norm_num
      have hle : (massOfTau x) ^ 4 * a ^ 2 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5) ≤
          (massOfTau y) ^ 4 * a ^ 2 * ((protonCHadYr : ℝ) / (protonMassGeV : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hposM.le hM 4) (sq_nonneg a)) hc.le
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ha
      have hcl := (classifyTwoLoopExactSK_sound htLo htHi ha0 hmem.2.2.2.2.1 hmem.2.2.2.2.2.1
        (deltaBand := r.sScalarDParity * ln2Over2PiHi)).1 (by rw [← hf.2.2.2.2.2.2.2.1]; exact ha)
      exact hmonoSK (by linarith) ha0 hcl
    · intro ha
      have hcl := (classifyTwoLoopExactSK_sound htLo htHi ha0 hmem.2.2.2.2.1 hmem.2.2.2.2.2.1
        (deltaBand := r.sScalarDParity * ln5Over2PiHi)).1 (by rw [← hf.2.2.2.2.2.2.2.2.1]; exact ha)
      exact hmonoSK (by linarith) ha0 hcl
    · intro ha
      have hcl := (classifyTwoLoopExactSK_sound htLo htHi ha0 hmem.2.2.2.2.1 hmem.2.2.2.2.2.1
        (deltaBand := (r.sScalarDParity + r.sRelGaugeV311) * ln2Over2PiHi)).1
        (by rw [← hf.2.2.2.2.2.2.2.2.2.1]; exact ha)
      exact hmonoSK (by linarith) ha0 hcl
    · intro hfm
      rw [hf.2.2.2.2.2.2.2.2.2.2.1, decide_eq_true_eq] at hfm
      have h1 : (454 / 100 : ℝ) ≤ ((b.tauXLo + constDeltaTauXLoRat r.chain : ℚ) : ℝ) -
          ((r.sScalarDParity * ln2Over2PiHi : ℚ) : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr hfm.1; push_cast at this ⊢; exact this
      have h2 : (25 : ℝ) ≤ (b.alphaGUTInvLo : ℝ) := by exact_mod_cast hfm.2
      exact tauX_ge_454_100_survives_freeMixing (by linarith) (by linarith [hmem.2.2.2.2.1])
    · intro hfm
      rw [hf.2.2.2.2.2.2.2.2.2.2.2.1, decide_eq_true_eq] at hfm
      have h1 : (454 / 100 : ℝ) ≤ ((b.tauXLo + constDeltaTauXLoRat r.chain : ℚ) : ℝ) -
          ((r.sScalarDParity * ln5Over2PiHi : ℚ) : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr hfm.1; push_cast at this ⊢; exact this
      have h2 : (25 : ℝ) ≤ (b.alphaGUTInvLo : ℝ) := by exact_mod_cast hfm.2
      exact tauX_ge_454_100_survives_freeMixing (by linarith) (by linarith [hmem.2.2.2.2.1])
    · intro hfm
      rw [hf.2.2.2.2.2.2.2.2.2.2.2.2, decide_eq_true_eq] at hfm
      have h1 : (454 / 100 : ℝ) ≤ ((b.tauXLo + constDeltaTauXLoRat r.chain : ℚ) : ℝ) -
          ((r.sScalarDParity * ln10Over2PiHi : ℚ) : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr hfm.1; push_cast at this ⊢; exact this
      have h2 : (25 : ℝ) ≤ (b.alphaGUTInvLo : ℝ) := by exact_mod_cast hfm.2
      exact tauX_ge_454_100_survives_freeMixing (by linarith) (by linarith [hmem.2.2.2.2.1])
  · rcases List.any_eq_true.mp hdec.2.2.2.1 with ⟨r1, hr1, h1⟩
    rcases List.any_eq_true.mp hdec.2.2.2.2.1 with ⟨r2, hr2, h2⟩
    rcases List.any_eq_true.mp hdec.2.2.2.2.2 with ⟨r3, hr3, h3⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 h3
    exact ⟨⟨r1, hr1, h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩,
           ⟨r2, hr2, h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩,
           ⟨r3, hr3, h3.1.1.1.1, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩⟩

end EverythingIsALie.Occam.SO10ThresholdsAndBTau
