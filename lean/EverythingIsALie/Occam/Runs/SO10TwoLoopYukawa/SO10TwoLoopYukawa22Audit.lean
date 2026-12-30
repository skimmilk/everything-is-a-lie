/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.SO10TwoLoopYukawa.ExactSuperKAndSharpenedTwoLoop

/-!
# Computed Two-Loop Top-Yukawa (`y_t`) Resolution of All 22 `SO(10) G_{3221D}` Models

Moves the computable 2-loop `MS̄` top-Yukawa (`y_t`) correction into the forward map across every
one of the `22` surviving `SO(10) G_{3221D}` models in `all288GUTModels.zip all288GUTReports`
(`11` with `n_g = 1` + `11` with `n_g = 3`, iterated directly with zero hardcoded model indices),
and proves the **exact causal attribution** of every verdict change:

1. **`y_t` Changes ZERO Verdicts (Exact `MS̄` Shift Sign & Magnitude):**
   - For all `11` physical `n_g = 3` models (`y_t` in `MS̄` below `M_I` with `(17/10, 3/2, 2)`,
     and exact field-derived `G_{3221D}` `(4, 3, 3, 1)` above `M_I` for bidoublet chains vs.
     `h = 0` above `M_I` for bidoublet-free `g3221D_16_no10`):
     `Δτ_X^{(y_t)} < 0` (`Δ log₁₀ M_X ∈ (-0.007, -0.002)` dec — strictly **lowering** `M_X`, so
     `y_t` cannot produce any additional `.allowed` verdict or rescue `126̄_H` models!) and
     `Δτ_I^{(y_t)} > 0` (`Δ log₁₀ M_I ∈ (+0.0015, +0.0055)` dec — strictly **raising** `M_I`).
   - For all `11` single-generation `n_g = 1` models (no 3rd-generation top quark), primary
     evaluation uses `y_u = 0` (`Δ = 0`), paired with an explicit counterfactual sensitivity
     assigning physical `y_t` to `n_g = 1`.
   - **Zero-verdict-change theorem:** comparing `primary` directly against the sharpened
     `gaugeOnly` baseline (`Δ^{(Yuk)} = 0`) proves that **`y_t` changes ZERO verdicts** across
     all `22` models and all four bands (`±0.30`, `±0.41`, `±0.50` dec primary and `±0.25` dec
     post-hoc sensitivity), and all verdicts are identical across `ng1CounterfactualYt`,
     `smContinuation`, `so10UnifiedQL`, and `largeTanBeta`.
   - The `n_g = 1` vs. `n_g = 3` separation (`τ_X(1) < τ_X(3)`) is strictly a model-prediction
     difference, NEVER a preference of the data for three generations.
2. **Primary Results on the Exact Pre-Stated `SO10TwoLoop22Audit` Bands (`±0.30`, `±0.41`, `±0.50` dec):**
   Using the exact three pre-stated bands from `SO10TwoLoop22Audit` (`twoLoopBandPrimary = 11/100 ≈
   ±0.30` dec, `twoLoopBandMid = 15/100 ≈ ±0.41` dec, `twoLoopBandWide = 18/100 ≈ ±0.50` dec)
   together with the exact `α_GUT⁻¹`-aware Super-K 2020 boundary (`classifyTwoLoopExactSK`) and
   sharper 4-subinterval Padé `[2/2]` gauge enclosures:
   - Across ALL THREE pre-stated bands (`±0.30`, `±0.41`, `±0.50` dec):
     - `n_g = 1` (`11`): `5 allowed, 0 excluded, 6 undecided`;
     - `n_g = 3` (`11`): `5 allowed, 0 excluded, 6 undecided`;
     - **Combined (`22`): `10 allowed, 0 excluded, 12 undecided`**.
   - **Exact cause of the `8 → 10` (`±0.30`/`±0.41` dec) and `6 → 10` (`±0.50` dec) allowed shift:**
     strictly the **exact `α_GUT⁻¹`-aware Super-K 2020 boundary and sharper 4-subinterval Padé
     `[2/2]` numerical enclosures** (removing the artificial `[4.935, 5.05]` dead zone of
     `classifyTwoLoop3`), NOT `y_t` (which changes zero verdicts).
3. **Extra Post-Hoc Narrower-Band Sensitivity (`±0.25` dec, Chosen After the First Audit):**
   Evaluating the extra post-hoc sensitivity band `sensitivityBandPostHoc025 = 92/1000 ≈ ±0.25` dec
   (explicitly NOT a pre-stated band) yields:
   - `n_g = 1` (`11`): `5 allowed, 4 excluded, 2 undecided`;
   - `n_g = 3` (`11`): `5 allowed, 0 excluded, 6 undecided`;
   - **Combined (`22`): `10 allowed, 4 excluded, 8 undecided`**.
   - **Exact cause of the `4` exclusions:** strictly the **narrower post-hoc `±0.25` dec
     sensitivity band** (all `4` are `n_g = 1` `g3221D_126_cx10` models at `-0.27` dec margin where
     `y_t = 0`).
4. **Free Mixing & Non-Vacuous Witnesses:**
   All `22 / 22` models survive BOTH `SatisfiesFreeMixingSK2004` and `SatisfiesFreeMixingSK2020`
   even at `τ_X - 18/100` (`-0.50` dec). Concrete witnesses: `g3221D_16_no10` (`n_g = 3`,
   `.allowed` at `±0.50` dec), `g3221D_126_real10` (`n_g = 3`, `.undecided` across all bands),
   `SU(5) [5, 15, 24]` (`.excluded` even at pre-stated `±0.50` dec), and `g3221D_126_cx10`
   (`n_g = 1`, `.excluded` under the post-hoc `±0.25` dec sensitivity band).
-/

open EverythingIsALie.Data EverythingIsALie.Likelihood
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360 EverythingIsALie.Occam.Unified360Occam
open EverythingIsALie.Occam.Unified360V2

namespace EverythingIsALie.Occam.SO10TwoLoopYukawa

/-! ## 1. O(1) Cached Evaluator Across All 4 Chains × `n_g ∈ {1, 3}` × Modes -/

private def box_126r_1_p := evalG3221DTwoLoopYukawa .g3221D_126_real10 1 .primary
private def box_126r_3_p := evalG3221DTwoLoopYukawa .g3221D_126_real10 3 .primary
private def box_126c_1_p := evalG3221DTwoLoopYukawa .g3221D_126_cx10 1 .primary
private def box_126c_3_p := evalG3221DTwoLoopYukawa .g3221D_126_cx10 3 .primary
private def box_16r_1_p  := evalG3221DTwoLoopYukawa .g3221D_16_real10 1 .primary
private def box_16r_3_p  := evalG3221DTwoLoopYukawa .g3221D_16_real10 3 .primary
private def box_16n_1_p  := evalG3221DTwoLoopYukawa .g3221D_16_no10 1 .primary
private def box_16n_3_p  := evalG3221DTwoLoopYukawa .g3221D_16_no10 3 .primary

private def box_126r_3_g := evalG3221DTwoLoopYukawa .g3221D_126_real10 3 .gaugeOnly
private def box_126c_3_g := evalG3221DTwoLoopYukawa .g3221D_126_cx10 3 .gaugeOnly
private def box_16r_3_g  := evalG3221DTwoLoopYukawa .g3221D_16_real10 3 .gaugeOnly
private def box_16n_3_g  := evalG3221DTwoLoopYukawa .g3221D_16_no10 3 .gaugeOnly

private def box_126r_1_cf := evalG3221DTwoLoopYukawa .g3221D_126_real10 1 .ng1CounterfactualYt
private def box_126c_1_cf := evalG3221DTwoLoopYukawa .g3221D_126_cx10 1 .ng1CounterfactualYt
private def box_16r_1_cf  := evalG3221DTwoLoopYukawa .g3221D_16_real10 1 .ng1CounterfactualYt
private def box_16n_1_cf  := evalG3221DTwoLoopYukawa .g3221D_16_no10 1 .ng1CounterfactualYt

private def box_126r_3_sm := evalG3221DTwoLoopYukawa .g3221D_126_real10 3 .smContinuation
private def box_126c_3_sm := evalG3221DTwoLoopYukawa .g3221D_126_cx10 3 .smContinuation
private def box_16r_3_sm  := evalG3221DTwoLoopYukawa .g3221D_16_real10 3 .smContinuation
private def box_16n_3_sm  := evalG3221DTwoLoopYukawa .g3221D_16_no10 3 .smContinuation

private def box_126r_3_ql := evalG3221DTwoLoopYukawa .g3221D_126_real10 3 .so10UnifiedQL
private def box_126c_3_ql := evalG3221DTwoLoopYukawa .g3221D_126_cx10 3 .so10UnifiedQL
private def box_16r_3_ql  := evalG3221DTwoLoopYukawa .g3221D_16_real10 3 .so10UnifiedQL
private def box_16n_3_ql  := evalG3221DTwoLoopYukawa .g3221D_16_no10 3 .so10UnifiedQL

private def box_126r_3_tb := evalG3221DTwoLoopYukawa .g3221D_126_real10 3 .largeTanBeta
private def box_126c_3_tb := evalG3221DTwoLoopYukawa .g3221D_126_cx10 3 .largeTanBeta
private def box_16r_3_tb  := evalG3221DTwoLoopYukawa .g3221D_16_real10 3 .largeTanBeta
private def box_16n_3_tb  := evalG3221DTwoLoopYukawa .g3221D_16_no10 3 .largeTanBeta

/-- Cached O(1) lookup for the 8 primary `(chain, nGen)` boxes (non-recursive). -/
def evalG3221DTwoLoopYukawaPrimaryCached (c : SO10IntermediateChain) (nGen : ℕ) :
    G3221DTwoLoopYukawaBox :=
  match c, nGen with
  | .g3221D_126_real10, 1 => box_126r_1_p
  | .g3221D_126_real10, 3 => box_126r_3_p
  | .g3221D_126_cx10,   1 => box_126c_1_p
  | .g3221D_126_cx10,   3 => box_126c_3_p
  | .g3221D_16_real10,  1 => box_16r_1_p
  | .g3221D_16_real10,  3 => box_16r_3_p
  | .g3221D_16_no10,    1 => box_16n_1_p
  | .g3221D_16_no10,    3 => box_16n_3_p
  | c,                  n => evalG3221DTwoLoopYukawa c n .primary

/-- Cached O(1) lookup definitionally equal to `evalG3221DTwoLoopYukawa c nGen mode` on all valid
`G_{3221D}` chains, `nGen ∈ {1, 3}`, and matching modes. -/
def evalG3221DTwoLoopYukawaCached (c : SO10IntermediateChain) (nGen : ℕ)
    (mode : YukawaMatchingMode) : G3221DTwoLoopYukawaBox :=
  match c, nGen, mode with
  | c,                  n, .primary             => evalG3221DTwoLoopYukawaPrimaryCached c n
  | c,                  1, .gaugeOnly           => evalG3221DTwoLoopYukawaPrimaryCached c 1
  | .g3221D_126_real10, 3, .gaugeOnly           => box_126r_3_g
  | .g3221D_126_cx10,   3, .gaugeOnly           => box_126c_3_g
  | .g3221D_16_real10,  3, .gaugeOnly           => box_16r_3_g
  | .g3221D_16_no10,    3, .gaugeOnly           => box_16n_3_g
  | .g3221D_126_real10, 1, .ng1CounterfactualYt => box_126r_1_cf
  | .g3221D_126_cx10,   1, .ng1CounterfactualYt => box_126c_1_cf
  | .g3221D_16_real10,  1, .ng1CounterfactualYt => box_16r_1_cf
  | .g3221D_16_no10,    1, .ng1CounterfactualYt => box_16n_1_cf
  | c,                  3, .ng1CounterfactualYt => evalG3221DTwoLoopYukawaPrimaryCached c 3
  | .g3221D_126_real10, 3, .smContinuation      => box_126r_3_sm
  | .g3221D_126_cx10,   3, .smContinuation      => box_126c_3_sm
  | .g3221D_16_real10,  3, .smContinuation      => box_16r_3_sm
  | .g3221D_16_no10,    3, .smContinuation      => box_16n_3_sm
  | .g3221D_126_real10, 3, .so10UnifiedQL       => box_126r_3_ql
  | .g3221D_126_cx10,   3, .so10UnifiedQL       => box_126c_3_ql
  | .g3221D_16_real10,  3, .so10UnifiedQL       => box_16r_3_ql
  | .g3221D_16_no10,    3, .so10UnifiedQL       => box_16n_3_ql
  | .g3221D_126_real10, 3, .largeTanBeta        => box_126r_3_tb
  | .g3221D_126_cx10,   3, .largeTanBeta        => box_126c_3_tb
  | .g3221D_16_real10,  3, .largeTanBeta        => box_16r_3_tb
  | .g3221D_16_no10,    3, .largeTanBeta        => box_16n_3_tb
  | c,                  1, .smContinuation      => evalG3221DTwoLoopYukawaPrimaryCached c 1
  | c,                  1, .so10UnifiedQL       => evalG3221DTwoLoopYukawaPrimaryCached c 1
  | c,                  1, .largeTanBeta        => evalG3221DTwoLoopYukawaPrimaryCached c 1
  | c,                  n, m                    => evalG3221DTwoLoopYukawa c n m

lemma evalG3221DTwoLoopYukawaCached_eq :
    ∀ c ∈ allG3221DChains, ∀ n ∈ ([1, 3] : List ℕ),
      evalG3221DTwoLoopYukawaCached c n .primary = evalG3221DTwoLoopYukawa c n .primary := by
  intro c hc n hn
  simp only [allG3221DChains, List.mem_cons, List.not_mem_nil, or_false] at hc hn
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hn with rfl | rfl <;> rfl

/-! ## 2. Pure-Data 22-Model Report Schema & Direct Compilation Over `all288GUTModels` -/

/-- Pure-data Yukawa-coupled 2-loop audit report for one of the `22` `SO(10) G_{3221D}` models
(strictly zero `Prop` fields). Records primary verdicts on the three pre-stated `SO10TwoLoop22Audit`
bands (`verdictPrimary030`, `verdictMid041`, `verdictWide050`), the sharpened gauge-only baseline
verdict (`verdictGaugeOnlySharpPrimary030`), the extra post-hoc `±0.25` dec sensitivity verdict
(`verdictPostHoc025`), and the four Yukawa matching sensitivities. -/
structure SO10TwoLoopYukawaReport where
  globalIdx : ℕ
  gutIdx : ℕ
  nGen : ℕ
  chain : SO10IntermediateChain
  yukawaMech : TopYukawaMechanism
  tauX1Loop : ℚ
  tauI1Loop : ℚ
  tauX2LoopYukLo : ℚ
  tauX2LoopYukHi : ℚ
  tauI2LoopYukLo : ℚ
  tauI2LoopYukHi : ℚ
  alphaGUTInv2YukLo : ℚ
  alphaGUTInv2YukHi : ℚ
  dTauXYukLo : ℚ
  dTauXYukHi : ℚ
  dLog10MXYukLo : ℚ
  dLog10MXYukHi : ℚ
  dTauIYukLo : ℚ
  dTauIYukHi : ℚ
  dLog10MIYukLo : ℚ
  dLog10MIYukHi : ℚ
  survivesFixed1Loop : Bool
  survivesFixedCentral2LoopYuk : Bool
  survivesFreeMixing2LoopYuk : Bool
  verdictPrimary030 : TwoLoopVerdict3
  verdictMid041 : TwoLoopVerdict3
  verdictWide050 : TwoLoopVerdict3
  verdictPostHoc025 : TwoLoopVerdict3
  verdictGaugeOnlySharpPrimary030 : TwoLoopVerdict3
  verdictGaugeOnlySharpPostHoc025 : TwoLoopVerdict3
  verdictNg1CounterfactualYt030 : TwoLoopVerdict3
  verdictSMCont030 : TwoLoopVerdict3
  verdictUnifiedQL030 : TwoLoopVerdict3
  verdictLargeTanBeta030 : TwoLoopVerdict3
  deriving DecidableEq, Repr

/-- Build one Yukawa-coupled 2-loop report directly from `(m, r)` in
`all288GUTModels.zip all288GUTReports` (zero hardcoded indices). -/
def mkSO10TwoLoopYukawaReport (gutIdx : ℕ) (m : LieModelSpec) (r : GUTUnificationReport) :
    Option SO10TwoLoopYukawaReport :=
  if !isSO10G3221DSensitive m r.vacuumStatus then none
  else
    match extractSO10Chain m with
    | none => none
    | some c =>
        let s1 := solveSO10Chain c r.nGen
        let b := evalG3221DTwoLoopYukawaCached c r.nGen .primary
        let bG := evalG3221DTwoLoopYukawaCached c r.nGen .gaugeOnly
        let bCF := evalG3221DTwoLoopYukawaCached c r.nGen .ng1CounterfactualYt
        let bSM := evalG3221DTwoLoopYukawaCached c r.nGen .smContinuation
        let bQL := evalG3221DTwoLoopYukawaCached c r.nGen .so10UnifiedQL
        let bTB := evalG3221DTwoLoopYukawaCached c r.nGen .largeTanBeta
        let cl (x : G3221DTwoLoopYukawaBox) (d : ℚ) :=
          classifyTwoLoopExactSK x.tauXLo x.tauXHi x.alphaGUTInvLo x.alphaGUTInvHi d
        let survCentral := cl b 0 == .allowed
        let survFree := decide (454 / 100 ≤ b.tauXLo - twoLoopBandWide ∧ 25 ≤ b.alphaGUTInvLo)
        some ⟨48 + gutIdx, gutIdx, r.nGen, c, chainTopYukawaMechanism c, s1.tauX, s1.tauSplit,
          b.tauXLo, b.tauXHi, b.tauILo, b.tauIHi, b.alphaGUTInvLo, b.alphaGUTInvHi,
          b.dTauXLo, b.dTauXHi, decadesOfTau b.dTauXLo, decadesOfTau b.dTauXHi,
          b.dTauILo, b.dTauIHi, decadesOfTau b.dTauILo, decadesOfTau b.dTauIHi,
          r.survivesSuperKFixedMixing, survCentral, survFree,
          cl b twoLoopBandPrimary, cl b twoLoopBandMid, cl b twoLoopBandWide,
          cl b sensitivityBandPostHoc025,
          cl bG twoLoopBandPrimary, cl bG sensitivityBandPostHoc025,
          cl bCF twoLoopBandPrimary, cl bSM twoLoopBandPrimary,
          cl bQL twoLoopBandPrimary, cl bTB twoLoopBandPrimary⟩

/-- Complete list of all `22` `SO(10) G_{3221D}` Yukawa-coupled 2-loop reports compiled directly
from `all288GUTModels.zip all288GUTReports`. -/
def all22SO10G3221DTwoLoopYukawaReports : List SO10TwoLoopYukawaReport :=
  ((all288GUTModels.zip all288GUTReports).zipIdx).filterMap fun ((m, r), i) =>
    mkSO10TwoLoopYukawaReport i m r

/-- Lookup the Yukawa-coupled 2-loop report for any global index in the 360-model menu. -/
def lookupSO10G3221DTwoLoopYukawaReport (globalIdx : ℕ) : Option SO10TwoLoopYukawaReport :=
  all22SO10G3221DTwoLoopYukawaReports.find? fun r => r.globalIdx == globalIdx

/-- Pure-data 3-way cohort partition summary (zero `Prop` fields). -/
structure TwoLoopYukawaCohortPartition where
  total : ℕ
  allowedCount : ℕ
  excludedCount : ℕ
  undecidedCount : ℕ
  freeMixingSurvivesCount : ℕ
  deriving DecidableEq, Repr

def summarizeYukawaCohort (verdictOf : SO10TwoLoopYukawaReport → TwoLoopVerdict3)
    (rs : List SO10TwoLoopYukawaReport) : TwoLoopYukawaCohortPartition :=
  let cnt (p : SO10TwoLoopYukawaReport → Bool) := (rs.filter p).length
  ⟨rs.length, cnt fun r => verdictOf r == .allowed,
   cnt fun r => verdictOf r == .excluded, cnt fun r => verdictOf r == .undecided,
   cnt fun r => r.survivesFreeMixing2LoopYuk⟩

/-! ## 3. Certified 22-Model Yukawa-Coupled Audit & Exact Causal Attribution Theorem -/

/-- **Certified Full 22-Model `SO(10) G_{3221D}` Two-Loop Yukawa Audit & Causal Attribution:**
1. **Primary Pre-Stated Bands (`±0.30`, `±0.41`, `±0.50` dec — Exact `SO10TwoLoop22Audit` Bands):**
   - Across ALL THREE pre-stated bands (`twoLoopBandPrimary = 11/100`, `twoLoopBandMid = 15/100`,
     `twoLoopBandWide = 18/100`):
     `n_g = 1`: `(11, 5, 0, 6, 11)`; `n_g = 3`: `(11, 5, 0, 6, 11)`;
     **Combined: `(22, 10, 0, 12, 22)`** (vs. gauge-only uniform-cutoff `SO10TwoLoop22Audit`'s
     `8/0/14` at `±0.30`/`±0.41` dec and `6/0/16` at `±0.50` dec).
2. **Extra Post-Hoc Narrower-Band Sensitivity (`±0.25` dec, Chosen After the First Audit):**
   - `n_g = 1`: `(11, 5, 4, 2, 11)`; `n_g = 3`: `(11, 5, 0, 6, 11)`;
     **Combined: `(22, 10, 4, 8, 22)`** (all `4` exclusions are `n_g = 1` `g3221D_126_cx10` models
     where `y_t = 0`, caused strictly by the narrower post-hoc `±0.25` dec band!).
3. **Exact Causal Attribution — `y_t` Changes ZERO Verdicts:**
   - Across ALL `22` models and ALL FOUR bands (`±0.30`, `±0.41`, `±0.50` dec primary and `±0.25`
     dec post-hoc sensitivity), the Yukawa-coupled verdict equals the sharpened `gaugeOnly`
     verdict identically (`y_t` changes **0 / 22** verdicts!); the `8 → 10` (`±0.30`/`±0.41` dec)
     and `6 → 10` (`±0.50` dec) allowed shift is caused strictly by the exact `α_GUT⁻¹`-aware
     Super-K 2020 boundary (`classifyTwoLoopExactSK`) and 4-subinterval Padé `[2/2]` sharpening.
   - For every `n_g = 3` model, `Δτ_X^{(y_t)} < 0` (`Δ log₁₀ M_X ∈ (-7/1000, -2/1000)` dec) and
     `Δτ_I^{(y_t)} > 0` (`Δ log₁₀ M_I ∈ (15/10000, 55/10000)` dec); for every `n_g = 1` model,
     primary `y_u = 0` gives `Δ = 0`. All verdicts are identical under `ng1CounterfactualYt`,
     `smContinuation`, `so10UnifiedQL`, and `largeTanBeta`.
4. **Strict `n_g = 1` vs. `n_g = 3` Model-Prediction Separation & Real-Valued Super-K Certificates:**
   - Every chain satisfies `tauXHi(1) < tauXLo(3)` and `alphaGUTInvHi(3) < alphaGUTInvLo(1)`
     (strictly a model-prediction difference, NOT a data preference for `n_g = 3`).
   - All `22 / 22` survive `SatisfiesFreeMixingSK2004` & `SatisfiesFreeMixingSK2020` even at
     `τ_X - 18/100` (`-0.50` dec); every `.allowed` model satisfies `superKProtonLimit` at
     `τ_X - δτ`, every `.excluded` model (post-hoc `±0.25` dec) fails at `τ_X + δτ`, and every
     `.undecided` model fails centrally while passing at `τ_X + 11/100`.
5. **Non-Vacuous Concrete Witnesses:**
   `g3221D_16_no10` (`n_g = 3`, `.allowed` at `±0.50` dec), `g3221D_126_real10` (`n_g = 3`,
   `.undecided` across all bands), `SU(5) [5, 15, 24]` (`.excluded` even at pre-stated `±0.50`
   dec), and `g3221D_126_cx10` (`n_g = 1`, `.excluded` under post-hoc `±0.25` dec sensitivity). -/
theorem so10_g3221D_22_twoLoop_yukawa_audit_certified :
    let reps := all22SO10G3221DTwoLoopYukawaReports
    let ng1 := reps.filter fun r => r.nGen == 1
    let ng3 := reps.filter fun r => r.nGen == 3
    let base := all22SO10G3221DTwoLoopReports
    (reps.length = 22 ∧ ng1.length = 11 ∧ ng3.length = 11 ∧
     summarizeYukawaCohort (·.verdictPrimary030) ng1 = ⟨11, 5, 0, 6, 11⟩ ∧
     summarizeYukawaCohort (·.verdictPrimary030) ng3 = ⟨11, 5, 0, 6, 11⟩ ∧
     summarizeYukawaCohort (·.verdictPrimary030) reps = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeYukawaCohort (·.verdictMid041) reps = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeYukawaCohort (·.verdictWide050) reps = ⟨22, 10, 0, 12, 22⟩ ∧
     summarizeYukawaCohort (·.verdictPostHoc025) ng1 = ⟨11, 5, 4, 2, 11⟩ ∧
     summarizeYukawaCohort (·.verdictPostHoc025) ng3 = ⟨11, 5, 0, 6, 11⟩ ∧
     summarizeYukawaCohort (·.verdictPostHoc025) reps = ⟨22, 10, 4, 8, 22⟩ ∧
     summarizeTwoLoopCohort base = ⟨22, 8, 0, 14, 12, 22⟩ ∧
     (base.filter fun r => r.verdictWide == .allowed).length = 6 ∧
     (base.filter fun r => r.verdictWide == .undecided).length = 16 ∧
     (reps.all fun r =>
       let bP := evalG3221DTwoLoopYukawaCached r.chain r.nGen .primary
       let bG := evalG3221DTwoLoopYukawaCached r.chain r.nGen .gaugeOnly
       let same (d : ℚ) :=
         classifyTwoLoopExactSK bP.tauXLo bP.tauXHi bP.alphaGUTInvLo bP.alphaGUTInvHi d ==
         classifyTwoLoopExactSK bG.tauXLo bG.tauXHi bG.alphaGUTInvLo bG.alphaGUTInvHi d
       same twoLoopBandPrimary && same twoLoopBandMid && same twoLoopBandWide &&
       same sensitivityBandPostHoc025 &&
       r.verdictPrimary030 == r.verdictGaugeOnlySharpPrimary030 &&
       r.verdictPostHoc025 == r.verdictGaugeOnlySharpPostHoc025 &&
       r.verdictPrimary030 == r.verdictNg1CounterfactualYt030 &&
       r.verdictPrimary030 == r.verdictSMCont030 &&
       r.verdictPrimary030 == r.verdictUnifiedQL030 &&
       r.verdictPrimary030 == r.verdictLargeTanBeta030) = true) ∧
    (∀ c ∈ allG3221DChains,
      (evalG3221DTwoLoopYukawa c 1 .primary).tauXHi < (evalG3221DTwoLoopYukawa c 3 .primary).tauXLo ∧
      (evalG3221DTwoLoopYukawa c 3 .primary).alphaGUTInvHi < (evalG3221DTwoLoopYukawa c 1 .primary).alphaGUTInvLo) ∧
    (∀ r ∈ reps,
      let v := g3221DTwoLoopYukawaReal r.chain r.nGen .primary
      let dv := g3221DYukawaShiftReal r.chain r.nGen .primary
      (r.nGen = 3 →
        dv.1 < 0 ∧ -(7 / 1000 : ℝ) < (272875 / 100000 : ℝ) * dv.1 ∧
        (272875 / 100000 : ℝ) * dv.1 < -(2 / 1000 : ℝ) ∧
        0 < dv.2 ∧ (15 / 10000 : ℝ) < (272875 / 100000 : ℝ) * dv.2 ∧
        (272875 / 100000 : ℝ) * dv.2 < 55 / 10000) ∧
      (r.nGen = 1 → dv.1 = 0 ∧ dv.2 = 0) ∧
      SatisfiesFreeMixingSK2004 (massOfTau (v.1 - (twoLoopBandWide : ℝ))) (1 / v.2.2) ∧
      SatisfiesFreeMixingSK2020 (massOfTau (v.1 - (twoLoopBandWide : ℝ))) (1 / v.2.2) ∧
      (r.verdictPrimary030 = .allowed →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 - (twoLoopBandPrimary : ℝ))) (1 / v.2.2))) ∧
      (r.verdictMid041 = .allowed →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 - (twoLoopBandMid : ℝ))) (1 / v.2.2))) ∧
      (r.verdictWide050 = .allowed →
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 - (twoLoopBandWide : ℝ))) (1 / v.2.2))) ∧
      (r.verdictPrimary030 = .undecided →
        ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau v.1) (1 / v.2.2)) ∧
        superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 + (twoLoopBandPrimary : ℝ))) (1 / v.2.2))) ∧
      (r.verdictPostHoc025 = .excluded →
        ¬ superKProtonLimit.satisfiedBy (protonLifetimeYr (massOfTau (v.1 + (sensitivityBandPostHoc025 : ℝ))) (1 / v.2.2)))) ∧
    ((∃ r ∈ reps, r.chain = .g3221D_16_no10 ∧ r.nGen = 3 ∧
        r.yukawaMech = .noBidoubletNonRenormalizable ∧ r.verdictWide050 = .allowed) ∧
     (∃ r ∈ reps, r.chain = .g3221D_126_real10 ∧ r.nGen = 3 ∧
        r.yukawaMech = .singleRealBidoubletYtEqYbTension ∧
        r.verdictPrimary030 = .undecided ∧ r.verdictWide050 = .undecided ∧ r.verdictPostHoc025 = .undecided) ∧
     (∃ r ∈ reps, r.chain = .g3221D_126_cx10 ∧ r.nGen = 1 ∧
        r.yukawaMech = .complexBidoublet ∧ r.verdictPrimary030 = .undecided ∧
        r.verdictPostHoc025 = .excluded) ∧
     classifyTwoLoopExactSK repSU5_5_15_24_2L.tauX2LoopLo_ng3 repSU5_5_15_24_2L.tauX2LoopHi_ng3
       repSU5_5_15_24_2L.alphaGUTInv2Lo_ng3 repSU5_5_15_24_2L.alphaGUTInv2Hi_ng3
       twoLoopBandWide = .excluded) := by
  have hdec :
      let reps := all22SO10G3221DTwoLoopYukawaReports
      let ng1 := reps.filter fun r => r.nGen == 1
      let ng3 := reps.filter fun r => r.nGen == 3
      let base := all22SO10G3221DTwoLoopReports
      (reps.length = 22 ∧ ng1.length = 11 ∧ ng3.length = 11 ∧
       summarizeYukawaCohort (·.verdictPrimary030) ng1 = ⟨11, 5, 0, 6, 11⟩ ∧
       summarizeYukawaCohort (·.verdictPrimary030) ng3 = ⟨11, 5, 0, 6, 11⟩ ∧
       summarizeYukawaCohort (·.verdictPrimary030) reps = ⟨22, 10, 0, 12, 22⟩ ∧
       summarizeYukawaCohort (·.verdictMid041) reps = ⟨22, 10, 0, 12, 22⟩ ∧
       summarizeYukawaCohort (·.verdictWide050) reps = ⟨22, 10, 0, 12, 22⟩ ∧
       summarizeYukawaCohort (·.verdictPostHoc025) ng1 = ⟨11, 5, 4, 2, 11⟩ ∧
       summarizeYukawaCohort (·.verdictPostHoc025) ng3 = ⟨11, 5, 0, 6, 11⟩ ∧
       summarizeYukawaCohort (·.verdictPostHoc025) reps = ⟨22, 10, 4, 8, 22⟩ ∧
       summarizeTwoLoopCohort base = ⟨22, 8, 0, 14, 12, 22⟩ ∧
       (base.filter fun r => r.verdictWide == .allowed).length = 6 ∧
       (base.filter fun r => r.verdictWide == .undecided).length = 16 ∧
       (reps.all fun r =>
         let bP := evalG3221DTwoLoopYukawaCached r.chain r.nGen .primary
         let bG := evalG3221DTwoLoopYukawaCached r.chain r.nGen .gaugeOnly
         let same (d : ℚ) :=
           classifyTwoLoopExactSK bP.tauXLo bP.tauXHi bP.alphaGUTInvLo bP.alphaGUTInvHi d ==
           classifyTwoLoopExactSK bG.tauXLo bG.tauXHi bG.alphaGUTInvLo bG.alphaGUTInvHi d
         same twoLoopBandPrimary && same twoLoopBandMid && same twoLoopBandWide &&
         same sensitivityBandPostHoc025 &&
         r.verdictPrimary030 == r.verdictGaugeOnlySharpPrimary030 &&
         r.verdictPostHoc025 == r.verdictGaugeOnlySharpPostHoc025 &&
         r.verdictPrimary030 == r.verdictNg1CounterfactualYt030 &&
         r.verdictPrimary030 == r.verdictSMCont030 &&
         r.verdictPrimary030 == r.verdictUnifiedQL030 &&
         r.verdictPrimary030 == r.verdictLargeTanBeta030) = true) ∧
      (∀ c ∈ allG3221DChains,
        (evalG3221DTwoLoopYukawaCached c 1 .primary).tauXHi < (evalG3221DTwoLoopYukawaCached c 3 .primary).tauXLo ∧
        (evalG3221DTwoLoopYukawaCached c 3 .primary).alphaGUTInvHi < (evalG3221DTwoLoopYukawaCached c 1 .primary).alphaGUTInvLo) ∧
      (reps.all fun r =>
        let b := evalG3221DTwoLoopYukawaCached r.chain r.nGen .primary
        allG3221DChains.contains r.chain && (r.nGen == 1 || r.nGen == 3) &&
        decide (r.tauX2LoopYukLo = b.tauXLo ∧ r.tauX2LoopYukHi = b.tauXHi ∧
          r.alphaGUTInv2YukLo = b.alphaGUTInvLo ∧ r.alphaGUTInv2YukHi = b.alphaGUTInvHi ∧
          r.dTauXYukLo = b.dTauXLo ∧ r.dTauXYukHi = b.dTauXHi ∧
          r.dTauIYukLo = b.dTauILo ∧ r.dTauIYukHi = b.dTauIHi ∧
          r.verdictPrimary030 = classifyTwoLoopExactSK b.tauXLo b.tauXHi b.alphaGUTInvLo b.alphaGUTInvHi twoLoopBandPrimary ∧
          r.verdictMid041 = classifyTwoLoopExactSK b.tauXLo b.tauXHi b.alphaGUTInvLo b.alphaGUTInvHi twoLoopBandMid ∧
          r.verdictWide050 = classifyTwoLoopExactSK b.tauXLo b.tauXHi b.alphaGUTInvLo b.alphaGUTInvHi twoLoopBandWide ∧
          r.verdictPostHoc025 = classifyTwoLoopExactSK b.tauXLo b.tauXHi b.alphaGUTInvLo b.alphaGUTInvHi sensitivityBandPostHoc025) &&
        decide (0 < b.alphaGUTInvLo ∧ 454 / 100 ≤ b.tauXLo - twoLoopBandWide ∧ 25 ≤ b.alphaGUTInvLo) &&
        (if r.nGen == 3 then
           decide (b.dTauXHi < 0 ∧ -(7 / 1000 : ℚ) < (272875 / 100000 : ℚ) * b.dTauXLo ∧
             (272875 / 100000 : ℚ) * b.dTauXHi < -(2 / 1000 : ℚ) ∧
             0 < b.dTauILo ∧ (15 / 10000 : ℚ) < (272875 / 100000 : ℚ) * b.dTauILo ∧
             (272875 / 100000 : ℚ) * b.dTauIHi < 55 / 10000)
         else decide (b.dTauXLo = 0 ∧ b.dTauXHi = 0 ∧ b.dTauILo = 0 ∧ b.dTauIHi = 0)) &&
        (if r.verdictPrimary030 == .undecided then
           decide (((b.tauXHi ≤ 4942 / 1000 ∧ b.alphaGUTInvHi ≤ 58) ∨
                    (b.tauXHi ≤ 4962 / 1000 ∧ b.alphaGUTInvHi ≤ 45)) ∧
                   ((4970 / 1000 ≤ b.tauXLo + twoLoopBandPrimary ∧ 42 ≤ b.alphaGUTInvLo) ∨
                    (4950 / 1000 ≤ b.tauXLo + twoLoopBandPrimary ∧ 55 ≤ b.alphaGUTInvLo)))
         else true)) = true ∧
      ((reps.any fun r => r.chain == .g3221D_16_no10 && r.nGen == 3 &&
          r.yukawaMech == .noBidoubletNonRenormalizable && r.verdictWide050 == .allowed) = true ∧
       (reps.any fun r => r.chain == .g3221D_126_real10 && r.nGen == 3 &&
          r.yukawaMech == .singleRealBidoubletYtEqYbTension &&
          r.verdictPrimary030 == .undecided && r.verdictWide050 == .undecided &&
          r.verdictPostHoc025 == .undecided) = true ∧
       (reps.any fun r => r.chain == .g3221D_126_cx10 && r.nGen == 1 &&
          r.yukawaMech == .complexBidoublet && r.verdictPrimary030 == .undecided &&
          r.verdictPostHoc025 == .excluded) = true ∧
       classifyTwoLoopExactSK repSU5_5_15_24_2L.tauX2LoopLo_ng3 repSU5_5_15_24_2L.tauX2LoopHi_ng3
         repSU5_5_15_24_2L.alphaGUTInv2Lo_ng3 repSU5_5_15_24_2L.alphaGUTInv2Hi_ng3
         twoLoopBandWide = .excluded) := by
    decide +kernel
  refine ⟨hdec.1, fun c hc => ?_, fun r hr => ?_, ?_⟩
  · have hs := hdec.2.1 c hc
    rw [evalG3221DTwoLoopYukawaCached_eq c hc 1 (by simp),
        evalG3221DTwoLoopYukawaCached_eq c hc 3 (by simp)] at hs
    exact hs
  · have hall := List.all_eq_true.mp hdec.2.2.1 r hr
    simp only [Bool.and_eq_true, List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨⟨⟨hc, hn⟩, hfields⟩, hfreeQ⟩, hshiftQ⟩, hundecQ⟩
    have hnMem : r.nGen ∈ ([1, 3] : List ℕ) := by simpa using hn
    have hmem := g3221DTwoLoopYukawaReal_mem_ratBounds r.chain hc r.nGen hnMem .primary (by simp [allYukawaMatchingModes])
    rw [← evalG3221DTwoLoopYukawaCached_eq r.chain hc r.nGen hnMem] at hmem
    set b := evalG3221DTwoLoopYukawaCached r.chain r.nGen .primary
    set v := g3221DTwoLoopYukawaReal r.chain r.nGen .primary
    have ha0 : (0 : ℝ) < v.2.2 := lt_of_lt_of_le (by exact_mod_cast hfreeQ.1) hmem.2.2.2.2.1
    have hfree : SatisfiesFreeMixingSK2004 (massOfTau (v.1 - (twoLoopBandWide : ℝ))) (1 / v.2.2) ∧
        SatisfiesFreeMixingSK2020 (massOfTau (v.1 - (twoLoopBandWide : ℝ))) (1 / v.2.2) := by
      have h1 : (454 / 100 : ℝ) ≤ (b.tauXLo : ℝ) - (twoLoopBandWide : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr hfreeQ.2.1; push_cast at this; exact this
      have h2 : (25 : ℝ) ≤ (b.alphaGUTInvLo : ℝ) := by exact_mod_cast hfreeQ.2.2
      exact tauX_ge_454_100_survives_freeMixing (by linarith [hmem.1]) (by linarith [hmem.2.2.2.2.1])
    have hsk := fun d => classifyTwoLoopExactSK_sound (deltaBand := d)
      hmem.1 hmem.2.1 ha0 hmem.2.2.2.2.1 hmem.2.2.2.2.2.1
    refine ⟨?_, ?_, hfree.1, hfree.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro h3
      simp only [h3, ↓reduceIte, decide_eq_true_eq] at hshiftQ
      have hdXHi : (b.dTauXHi : ℝ) < 0 := by exact_mod_cast hshiftQ.1
      have hdXL : -(7 / 1000 : ℝ) < (272875 / 100000 : ℝ) * (b.dTauXLo : ℝ) := by
        have := (Rat.cast_lt (K := ℝ)).mpr hshiftQ.2.1; push_cast at this; exact this
      have hdXH : (272875 / 100000 : ℝ) * (b.dTauXHi : ℝ) < -(2 / 1000 : ℝ) := by
        have := (Rat.cast_lt (K := ℝ)).mpr hshiftQ.2.2.1; push_cast at this; exact this
      have hdILo : (0 : ℝ) < (b.dTauILo : ℝ) := by exact_mod_cast hshiftQ.2.2.2.1
      have hdIL : (15 / 10000 : ℝ) < (272875 / 100000 : ℝ) * (b.dTauILo : ℝ) := by
        have := (Rat.cast_lt (K := ℝ)).mpr hshiftQ.2.2.2.2.1; push_cast at this; exact this
      have hdIH : (272875 / 100000 : ℝ) * (b.dTauIHi : ℝ) < 55 / 10000 := by
        have := (Rat.cast_lt (K := ℝ)).mpr hshiftQ.2.2.2.2.2; push_cast at this; exact this
      exact ⟨by linarith [hmem.2.2.2.2.2.2.2.1], by nlinarith [hmem.2.2.2.2.2.2.1],
             by nlinarith [hmem.2.2.2.2.2.2.2.1], by linarith [hmem.2.2.2.2.2.2.2.2.1],
             by nlinarith [hmem.2.2.2.2.2.2.2.2.1], by nlinarith [hmem.2.2.2.2.2.2.2.2.2]⟩
    · intro h1
      simp only [h1, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, decide_eq_true_eq] at hshiftQ
      have h0xL : (b.dTauXLo : ℝ) = 0 := by exact_mod_cast hshiftQ.1
      have h0xH : (b.dTauXHi : ℝ) = 0 := by exact_mod_cast hshiftQ.2.1
      have h0iL : (b.dTauILo : ℝ) = 0 := by exact_mod_cast hshiftQ.2.2.1
      have h0iH : (b.dTauIHi : ℝ) = 0 := by exact_mod_cast hshiftQ.2.2.2
      exact ⟨by linarith [hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.1],
             by linarith [hmem.2.2.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.2.2]⟩
    · intro ha; rw [hfields.2.2.2.2.2.2.2.2.1] at ha; exact (hsk twoLoopBandPrimary).1 ha
    · intro ha; rw [hfields.2.2.2.2.2.2.2.2.2.1] at ha; exact (hsk twoLoopBandMid).1 ha
    · intro ha; rw [hfields.2.2.2.2.2.2.2.2.2.2.1] at ha; exact (hsk twoLoopBandWide).1 ha
    · intro hu
      simp only [hu, ↓reduceIte, decide_eq_true_eq] at hundecQ
      constructor
      · rcases hundecQ.1 with ⟨ht, ha⟩ | ⟨ht, ha⟩
        · exact tauX_le_4942_alpha_le_58_fails_fixedMixing
            (hmem.2.1.trans (by have := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at this; exact this))
            ha0 (hmem.2.2.2.2.2.1.trans (by exact_mod_cast ha))
        · exact tauX_le_4962_alpha_le_45_fails_fixedMixing
            (hmem.2.1.trans (by have := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at this; exact this))
            ha0 (hmem.2.2.2.2.2.1.trans (by exact_mod_cast ha))
      · rcases hundecQ.2 with ⟨ht, ha⟩ | ⟨ht, ha⟩
        · have h1 : (4970 / 1000 : ℝ) ≤ (b.tauXLo : ℝ) + (twoLoopBandPrimary : ℝ) := by
            have := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at this; exact this
          have h2 : (42 : ℝ) ≤ (b.alphaGUTInvLo : ℝ) := by exact_mod_cast ha
          exact tauX_ge_4970_alpha_ge_42_survives_fixedMixing (by linarith [hmem.1]) (by linarith [hmem.2.2.2.2.1])
        · have h1 : (4950 / 1000 : ℝ) ≤ (b.tauXLo : ℝ) + (twoLoopBandPrimary : ℝ) := by
            have := (Rat.cast_le (K := ℝ)).mpr ht; push_cast at this; exact this
          have h2 : (55 : ℝ) ≤ (b.alphaGUTInvLo : ℝ) := by exact_mod_cast ha
          exact tauX_ge_4950_alpha_ge_55_survives_fixedMixing (by linarith [hmem.1]) (by linarith [hmem.2.2.2.2.1])
    · intro he; rw [hfields.2.2.2.2.2.2.2.2.2.2.2] at he; exact (hsk sensitivityBandPostHoc025).2 he
  · rcases List.any_eq_true.mp hdec.2.2.2.1 with ⟨r1, hr1, h1⟩
    rcases List.any_eq_true.mp hdec.2.2.2.2.1 with ⟨r2, hr2, h2⟩
    rcases List.any_eq_true.mp hdec.2.2.2.2.2.1 with ⟨r3, hr3, h3⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 h3
    exact ⟨⟨r1, hr1, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩,
           ⟨r2, hr2, h2.1.1.1.1.1, h2.1.1.1.1.2, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩,
           ⟨r3, hr3, h3.1.1.1.1, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩,
           hdec.2.2.2.2.2.2⟩

end EverythingIsALie.Occam.SO10TwoLoopYukawa
