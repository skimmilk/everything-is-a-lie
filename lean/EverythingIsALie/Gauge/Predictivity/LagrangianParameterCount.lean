/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# First-Principles Lagrangian Moduli-Space Parameter Counting

Computes exact Santamaria orbit–stabilizer parameter counts from a gauge theory's representation
content and compiles a data-only `GaugeLagrangianSpec` into a `ParamBudget`:
- Arbitrary-generation quark (`Ng² + 1`) and charged-lepton (`Ng`) Yukawa counts,
  Kobayashi–Maskawa 3-generation CP minimality (`0 < (Ng - 1)(Ng - 2)/2 ↔ 3 ≤ Ng`),
  and total SM continuous count (`19` with `θ_QCD`, `18` without).
- Exact Type-I seesaw (`2 Ng nR + nR - Ng`, matching `7 nR - 3` at `Ng = 3`) and
  dimension-5 Weinberg (`Ng²`, `9` at `Ng = 3`) orbit–stabilizer extra parameter counts.
- Direct `GaugeLagrangianSpec.compiledBudget : ParamBudget` compiler proving pure SM compiles
  to zero extra parameters while any of nine concrete BSM ingredients compiles to positive count.
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie

/-! ### 1. Lie-Group & Matrix Representation Real Dimensions -/

/-- Real dimension `dim_ℝ U(n) = n²` of the compact unitary flavor group `U(n)`. -/
def dimUnitary (n : ℕ) : ℕ :=
  n * n

/-- Real dimension `dim_ℝ M_{m × n}(ℂ) = 2 m n` of general complex `m × n` Yukawa matrices. -/
def dimComplexMat (m n : ℕ) : ℕ :=
  2 * m * n

/-- Real dimension `dim_ℝ Sym_n(ℂ) = n(n + 1)` of complex symmetric `n × n` Majorana/Weinberg
matrices (`2 × n(n+1)/2 = n(n+1)`). -/
def dimSymComplexMat (n : ℕ) : ℕ :=
  n * (n + 1)

theorem dimUnitary_eq_sq (n : ℕ) : dimUnitary n = n ^ 2 := by
  unfold dimUnitary
  ring

theorem dimSymComplexMat_eq_two_mul_tri (n : ℕ) :
    dimSymComplexMat n = 2 * (n * (n + 1) / 2) := by
  unfold dimSymComplexMat
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h : (r + r) * (r + r + 1) = 2 * (r * (2 * r + 1)) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  · have h : (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) := by ring
    rw [h, Nat.mul_div_cancel_left _ (by omega)]

/-! ### 2. Exact Santamaria Orbit–Stabilizer Formulas for Arbitrary `Ng` -/

/-- Bare real Yukawa parameters in the `Ng`-generation quark sector `(Y_u, Y_d)`:
`dim_ℝ M_{Ng × Ng}(ℂ) + dim_ℝ M_{Ng × Ng}(ℂ) = 4 Ng²`. -/
def quarkYukawaBareCount (Ng : ℕ) : ℕ :=
  dimComplexMat Ng Ng + dimComplexMat Ng Ng

/-- Broken flavor generators in the `Ng`-generation quark sector `U(Ng)³ / U(1)_B`:
`3 dim_ℝ U(Ng) - 1 = 3 Ng² - 1` (exact stabilizer dimension `1` for `Ng ≥ 1`). -/
def quarkFlavorBrokenCount (Ng : ℕ) : ℕ :=
  3 * dimUnitary Ng - 1

/-- Physical real parameters in the `Ng`-generation quark Yukawa sector via orbit–stabilizer:
`4 Ng² - (3 Ng² - 1)`. -/
def quarkYukawaPhysicalCount (Ng : ℕ) : ℕ :=
  4 * Ng ^ 2 - (3 * Ng ^ 2 - 1)

/-- Number of real CKM mixing angles `Ng(Ng - 1)/2` (= `dim_ℝ SO(Ng)`). -/
def ckmAngleCount (Ng : ℕ) : ℕ :=
  Ng * (Ng - 1) / 2

/-- Number of physical CKM CP-violating phases `(Ng - 1)(Ng - 2)/2`. -/
def ckmCPPhaseCount (Ng : ℕ) : ℕ :=
  (Ng - 1) * (Ng - 2) / 2

private lemma ckm_angle_plus_phase_eq_pred_sq (k : ℕ) :
    (k + 1) * k / 2 + k * (k - 1) / 2 = k ^ 2 := by
  cases k with
  | zero => decide
  | succ m =>
    have htri : ∃ a : ℕ, (m + 1) * m = 2 * a := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(2 * r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    rcases htri with ⟨a, ha⟩
    have htri2 : (m + 2) * (m + 1) = 2 * (a + m + 1) := by
      have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [this, ha]
      ring
    simp only [Nat.add_sub_cancel]
    rw [htri2, ha, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    have hsum : a + m + 1 + a = (m + 1) * m + (m + 1) := by omega
    rw [hsum]
    ring

/-- **Santamaria Quark Yukawa Orbit–Stabilizer Decomposition (`1 ≤ Ng`):**
For every generation count `Ng ≥ 1`:
1. `quarkYukawaBareCount Ng - quarkFlavorBrokenCount Ng = quarkYukawaPhysicalCount Ng`;
2. `quarkYukawaPhysicalCount Ng = Ng² + 1`;
3. `quarkYukawaPhysicalCount Ng = 2 Ng + ckmAngleCount Ng + ckmCPPhaseCount Ng`
   (`2 Ng` quark masses + `Ng(Ng - 1)/2` mixing angles + `(Ng - 1)(Ng - 2)/2` CP phases). -/
theorem quark_yukawa_santamaria_decomposition (Ng : ℕ) (hNg : 1 ≤ Ng) :
    quarkYukawaBareCount Ng - quarkFlavorBrokenCount Ng = quarkYukawaPhysicalCount Ng ∧
    quarkYukawaPhysicalCount Ng = Ng ^ 2 + 1 ∧
    quarkYukawaPhysicalCount Ng = 2 * Ng + ckmAngleCount Ng + ckmCPPhaseCount Ng ∧
    2 * Ng + Ng * (Ng - 1) / 2 + (Ng - 1) * (Ng - 2) / 2 = Ng ^ 2 + 1 := by
  have hbare : quarkYukawaBareCount Ng = 4 * Ng ^ 2 := by
    unfold quarkYukawaBareCount dimComplexMat
    ring
  have hbrok : quarkFlavorBrokenCount Ng = 3 * Ng ^ 2 - 1 := by
    unfold quarkFlavorBrokenCount dimUnitary
    rw [show Ng * Ng = Ng ^ 2 by ring]
  have hsq_pos : 1 ≤ Ng ^ 2 := by nlinarith
  have hphys : quarkYukawaPhysicalCount Ng = Ng ^ 2 + 1 := by
    unfold quarkYukawaPhysicalCount
    omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, Ng = k + 1 := ⟨Ng - 1, by omega⟩
  have hckm : (k + 1) * (k + 1 - 1) / 2 + (k + 1 - 1) * (k + 1 - 2) / 2 = k ^ 2 := by
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k + 1 - 2 = k - 1 := by omega
    rw [h1, h2]
    exact ckm_angle_plus_phase_eq_pred_sq k
  have hdecomp : 2 * (k + 1) + (k + 1) * (k + 1 - 1) / 2 + (k + 1 - 1) * (k + 1 - 2) / 2 =
      (k + 1) ^ 2 + 1 := by
    have : 2 * (k + 1) + ((k + 1) * (k + 1 - 1) / 2 + (k + 1 - 1) * (k + 1 - 2) / 2) =
        2 * (k + 1) + k ^ 2 := by rw [hckm]
    linarith [show 2 * (k + 1) + k ^ 2 = (k + 1) ^ 2 + 1 by ring]
  refine ⟨?_, hphys, ?_, hdecomp⟩
  · rw [hbare, hbrok]
    rfl
  · unfold ckmAngleCount ckmCPPhaseCount
    omega

/-- **Kobayashi–Maskawa 3-Generation Minimality Theorem:**
For any generation count `Ng ≥ 1`, a physical CKM CP-violating phase exists
(`0 < (Ng - 1)(Ng - 2)/2`) **if and only if** `3 ≤ Ng`.
At `Ng = 3`: `6` quark masses + `3` mixing angles + `1` CP phase = `10` physical quark
Yukawa parameters (`Ng = 1` gives `2 + 0 + 0 = 2`; `Ng = 2` gives `4 + 1 + 0 = 5`). -/
theorem ckm_cp_phase_iff_three_generations :
    (∀ Ng : ℕ, 1 ≤ Ng → (0 < (Ng - 1) * (Ng - 2) / 2 ↔ 3 ≤ Ng)) ∧
    (∀ Ng : ℕ, 1 ≤ Ng → (0 < ckmCPPhaseCount Ng ↔ 3 ≤ Ng)) ∧
    (2 * 3 = 6 ∧ ckmAngleCount 3 = 3 ∧ ckmCPPhaseCount 3 = 1 ∧
      quarkYukawaPhysicalCount 3 = 10) ∧
    (ckmCPPhaseCount 1 = 0 ∧ ckmCPPhaseCount 2 = 0 ∧
      quarkYukawaPhysicalCount 1 = 2 ∧ quarkYukawaPhysicalCount 2 = 5) := by
  have hiff : ∀ Ng : ℕ, 1 ≤ Ng → (0 < (Ng - 1) * (Ng - 2) / 2 ↔ 3 ≤ Ng) := by
    intro Ng hNg
    constructor
    · intro hpos
      by_contra hlt
      have hle2 : Ng ≤ 2 := by omega
      have hzero : (Ng - 1) * (Ng - 2) = 0 := by
        have : Ng - 2 = 0 := by omega
        rw [this, mul_zero]
      rw [hzero] at hpos
      omega
    · intro hge3
      have h1 : 2 ≤ Ng - 1 := by omega
      have h2 : 1 ≤ Ng - 2 := by omega
      have hprod : 2 ≤ (Ng - 1) * (Ng - 2) := by
        calc 2 = 2 * 1 := by norm_num
          _ ≤ (Ng - 1) * (Ng - 2) := Nat.mul_le_mul h1 h2
      omega
  exact ⟨hiff, fun Ng hNg => hiff Ng hNg, by decide, by decide⟩

/-- Bare real Yukawa parameters in the `Ng`-generation charged-lepton sector (massless
neutrinos): `dim_ℝ M_{Ng × Ng}(ℂ) = 2 Ng²`. -/
def leptonYukawaBareCount (Ng : ℕ) : ℕ :=
  dimComplexMat Ng Ng

/-- Broken flavor generators in the `Ng`-generation charged-lepton sector
`U(Ng)² / U(1)_L^{Ng}`: `2 dim_ℝ U(Ng) - Ng = 2 Ng² - Ng`. -/
def leptonFlavorBrokenCount (Ng : ℕ) : ℕ :=
  2 * dimUnitary Ng - Ng

/-- Physical real parameters in the `Ng`-generation charged-lepton sector (massless
neutrinos): `2 Ng² - (2 Ng² - Ng)`. -/
def leptonYukawaPhysicalCount (Ng : ℕ) : ℕ :=
  2 * Ng ^ 2 - (2 * Ng ^ 2 - Ng)

/-- **Santamaria Charged-Lepton Orbit–Stabilizer Theorem:**
With massless neutrinos, `U(Ng)² / U(1)_L^{Ng}` removes all mixing angles and phases,
leaving exactly `Ng` physical charged-lepton masses (`3` at `Ng = 3`). -/
theorem lepton_yukawa_santamaria_exact :
    (∀ Ng : ℕ,
      leptonYukawaBareCount Ng - leptonFlavorBrokenCount Ng = leptonYukawaPhysicalCount Ng ∧
      leptonYukawaPhysicalCount Ng = Ng) ∧
    leptonYukawaPhysicalCount 3 = 3 := by
  refine ⟨?_, by decide⟩
  intro Ng
  have hbare : leptonYukawaBareCount Ng = 2 * Ng ^ 2 := by
    unfold leptonYukawaBareCount dimComplexMat
    ring
  have hbrok : leptonFlavorBrokenCount Ng = 2 * Ng ^ 2 - Ng := by
    unfold leptonFlavorBrokenCount dimUnitary
    rw [show Ng * Ng = Ng ^ 2 by ring]
  have hle : Ng ≤ 2 * Ng ^ 2 := by nlinarith
  refine ⟨by rw [hbare, hbrok]; rfl, ?_⟩
  unfold leptonYukawaPhysicalCount
  omega

/-- Number of pure Standard Model continuous gauge couplings (`g_s, g, g'`), read directly
from `ReductiveGaugeAlgebra.smAlgebra.minGaugeCouplingCount = 3`. -/
def smGaugeCouplingCount : ℕ :=
  ReductiveGaugeAlgebra.smAlgebra.minGaugeCouplingCount

/-- Number of pure Standard Model Higgs potential continuous parameters (`μ², λ`). -/
def smHiggsPotentialCount : ℕ := 2

/-- Number of QCD topological `θ`-vacuum parameters (`θ_QCD`). -/
def smThetaQCDCount : ℕ := 1

/-- Total pure Standard Model continuous real parameter count for `Ng` generations,
optionally including `θ_QCD`. -/
def smTotalContinuousParamCount (Ng : ℕ) (includeThetaQCD : Bool) : ℕ :=
  quarkYukawaPhysicalCount Ng +
  leptonYukawaPhysicalCount Ng +
  smGaugeCouplingCount +
  smHiggsPotentialCount +
  (if includeThetaQCD then smThetaQCDCount else 0)

/-- **Total Pure SM Continuous Parameter Count Theorem:**
From first-principles orbit–stabilizer counting at `Ng = 3`:
- `10` quark Yukawa + `3` charged-lepton Yukawa = `13` flavor parameters;
- `3` gauge couplings (`g_3, g_2, g_1`) + `2` Higgs potential (`μ², λ`) + `1` `θ_QCD`;
- Total = `19` continuous parameters (`18` excluding `θ_QCD`).
For arbitrary `Ng ≥ 1`, the total is `Ng² + Ng + 7` (`Ng² + Ng + 6` without `θ_QCD`). -/
theorem sm_total_continuous_param_count :
    (quarkYukawaPhysicalCount 3 + leptonYukawaPhysicalCount 3 = 13 ∧
      smGaugeCouplingCount = 3 ∧
      smTotalContinuousParamCount 3 true = 19 ∧
      smTotalContinuousParamCount 3 false = 18) ∧
    (∀ Ng : ℕ, 1 ≤ Ng →
      smTotalContinuousParamCount Ng true = Ng ^ 2 + Ng + 7 ∧
      smTotalContinuousParamCount Ng false = Ng ^ 2 + Ng + 6) := by
  refine ⟨by decide, ?_⟩
  intro Ng hNg
  have hq : quarkYukawaPhysicalCount Ng = Ng ^ 2 + 1 :=
    (quark_yukawa_santamaria_decomposition Ng hNg).2.1
  have hl : leptonYukawaPhysicalCount Ng = Ng :=
    (lepton_yukawa_santamaria_exact.1 Ng).2
  have hg : smGaugeCouplingCount = 3 := by decide
  unfold smTotalContinuousParamCount smHiggsPotentialCount smThetaQCDCount
  rw [hq, hl, hg]
  constructor <;> simp <;> ring

/-! ### 3. Type-I Seesaw & Dimension-5 Weinberg Orbit–Stabilizer Formulas -/

/-- Exact count of physical continuous real parameters in the 3-generation Type-I seesaw
with `nR` right-handed neutrinos coupled to the 3 SM lepton doublets:
`nR` real Majorana mass eigenvalues + `6 * nR` real Yukawa entries minus `3` charged-lepton
phase redefinitions `U(1)³` = `7 * nR - 3` (for `nR ≥ 1`; `0` when `nR = 0`). -/
def typeISeesawParamCount (nR : ℕ) : ℕ :=
  if nR = 0 then 0 else 7 * nR - 3

/-- Exact count of physical real parameters in the `3 × 3` symmetric complex dimension-5
Weinberg operator `(c_ij / Λ) (L_i H)(L_j H)` modulo `U(1)³` charged-lepton phase
redefinitions: `12 - 3 = 9` (`3` masses + `3` mixing angles + `1` Dirac + `2` Majorana phases). -/
def weinbergDim5ParamCount : ℕ :=
  2 * (3 * (3 + 1) / 2) - 3

/-- Exact Santamaria orbit–stabilizer extra continuous parameter count from adding `nR`
right-handed sterile neutrinos to an `Ng`-generation Standard Model:
- Bare additions: Dirac Yukawa `Y_ν ∈ M_{Ng × nR}(ℂ)` (`2 Ng nR`) + Majorana mass
  `M_R ∈ Sym_{nR}(ℂ)` (`nR(nR + 1)`).
- Flavor-symmetry quotient: enlarged `U(nR)` (`nR²` broken generators) plus breaking of
  all `Ng` previously conserved lepton-number phases `U(1)_{L_i}` (when `nR ≥ 1`). -/
def seesawOrbitStabilizerExtraParams (Ng nR : ℕ) : ℕ :=
  if nR = 0 then 0
  else (dimComplexMat Ng nR + dimSymComplexMat nR) - (dimUnitary nR + Ng)

/-- **Type-I Seesaw Exact Santamaria Identity:**
For every `1 ≤ Ng` and `1 ≤ nR`:
1. No truncated-subtraction artifact: `nR² + Ng ≤ 2 Ng nR + nR(nR + 1)`;
2. Exact orbit–stabilizer simplification:
   `(2 Ng nR + nR(nR + 1)) - (nR² + Ng) = 2 Ng nR + nR - Ng`;
3. Strictly positive lower bound: `Ng + 1 ≤ seesawOrbitStabilizerExtraParams Ng nR`
   (hence `1 ≤ seesawOrbitStabilizerExtraParams Ng nR`);
4. At `Ng = 3`, `seesawOrbitStabilizerExtraParams 3 nR = typeISeesawParamCount nR` for EVERY
   `nR : ℕ` (`0, 4, 11, 18` at `nR = 0, 1, 2, 3`), proving from first principles that
   `typeISeesawParamCount` is exact. -/
theorem seesaw_orbit_stabilizer_exact :
    (∀ Ng nR : ℕ, 1 ≤ Ng → 1 ≤ nR →
      nR ^ 2 + Ng ≤ 2 * Ng * nR + nR * (nR + 1) ∧
      (2 * Ng * nR + nR * (nR + 1)) - (nR ^ 2 + Ng) = 2 * Ng * nR + nR - Ng ∧
      seesawOrbitStabilizerExtraParams Ng nR = 2 * Ng * nR + nR - Ng ∧
      Ng + 1 ≤ seesawOrbitStabilizerExtraParams Ng nR) ∧
    (∀ nR : ℕ, seesawOrbitStabilizerExtraParams 3 nR = typeISeesawParamCount nR) ∧
    (seesawOrbitStabilizerExtraParams 3 1 = 4 ∧
      seesawOrbitStabilizerExtraParams 3 2 = 11 ∧
      seesawOrbitStabilizerExtraParams 3 3 = 18) := by
  have hgen : ∀ Ng nR : ℕ, 1 ≤ Ng → 1 ≤ nR →
      nR ^ 2 + Ng ≤ 2 * Ng * nR + nR * (nR + 1) ∧
      (2 * Ng * nR + nR * (nR + 1)) - (nR ^ 2 + Ng) = 2 * Ng * nR + nR - Ng ∧
      seesawOrbitStabilizerExtraParams Ng nR = 2 * Ng * nR + nR - Ng ∧
      Ng + 1 ≤ seesawOrbitStabilizerExtraParams Ng nR := by
    intro Ng nR hNg hnR
    have hne : nR ≠ 0 := by omega
    have hsq : nR * (nR + 1) = nR ^ 2 + nR := by ring
    have hmul : Ng ≤ Ng * nR := Nat.le_mul_of_pos_right Ng hnR
    have h2mul : 2 * Ng * nR = 2 * (Ng * nR) := by ring
    have hle : nR ^ 2 + Ng ≤ 2 * Ng * nR + nR * (nR + 1) := by omega
    have hsub : (2 * Ng * nR + nR * (nR + 1)) - (nR ^ 2 + Ng) = 2 * Ng * nR + nR - Ng := by
      omega
    have hparams : seesawOrbitStabilizerExtraParams Ng nR = 2 * Ng * nR + nR - Ng := by
      unfold seesawOrbitStabilizerExtraParams dimComplexMat dimSymComplexMat dimUnitary
      simp only [hne, ↓reduceIte]
      have hdu : nR * nR = nR ^ 2 := by ring
      rw [hdu]
      exact hsub
    refine ⟨hle, hsub, hparams, ?_⟩
    rw [hparams]
    omega
  refine ⟨hgen, ?_, by decide⟩
  intro nR
  cases nR with
  | zero => decide
  | succ m =>
    have h := (hgen 3 (m + 1) (by omega) (by omega)).2.2.1
    rw [h]
    unfold typeISeesawParamCount
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    omega

/-- Exact Santamaria orbit–stabilizer extra continuous parameter count of the dimension-5
Weinberg operator `(c_{ij} / Λ) (L_i H)(L_j H)`: complex symmetric `Ng × Ng` matrix
(`Ng(Ng + 1)` real entries) breaking the `Ng` individual lepton-number phases `U(1)_{L_i}`. -/
def weinbergOrbitStabilizerExtraParams (Ng : ℕ) : ℕ :=
  dimSymComplexMat Ng - Ng

/-- **Weinberg Dimension-5 Exact Santamaria Identity:**
1. For every `Ng : ℕ`, `weinbergOrbitStabilizerExtraParams Ng = Ng²`;
2. For every `1 ≤ Ng`, exact physical decomposition into `Ng` neutrino masses +
   `Ng(Ng - 1)/2` PMNS angles + `(Ng - 1)(Ng - 2)/2` Dirac CP phases + `(Ng - 1)`
   Majorana CP phases = `Ng²`;
3. At `Ng = 3`, `weinbergOrbitStabilizerExtraParams 3 = 9 = weinbergDim5ParamCount`
   (`3` masses + `3` angles + `1` Dirac + `2` Majorana phases). -/
theorem weinberg_orbit_stabilizer_exact :
    (∀ Ng : ℕ, weinbergOrbitStabilizerExtraParams Ng = Ng ^ 2) ∧
    (∀ Ng : ℕ, 1 ≤ Ng →
      Ng + ckmAngleCount Ng + ckmCPPhaseCount Ng + (Ng - 1) =
        weinbergOrbitStabilizerExtraParams Ng) ∧
    (weinbergOrbitStabilizerExtraParams 3 = 9 ∧
      weinbergOrbitStabilizerExtraParams 3 = weinbergDim5ParamCount) := by
  have hsq : ∀ Ng : ℕ, weinbergOrbitStabilizerExtraParams Ng = Ng ^ 2 := by
    intro Ng
    unfold weinbergOrbitStabilizerExtraParams dimSymComplexMat
    have h : Ng * (Ng + 1) = Ng ^ 2 + Ng := by ring
    omega
  refine ⟨hsq, ?_, by decide⟩
  intro Ng hNg
  rw [hsq Ng]
  have hq := (quark_yukawa_santamaria_decomposition Ng hNg).2.2.2
  unfold ckmAngleCount ckmCPPhaseCount
  omega

/-! ### 4. Direct Lagrangian-to-`ParamBudget` Compiler (`GaugeLagrangianSpec → ParamBudget`) -/

/-- Breakdown of continuous and discrete parameters added to `SM + GR`. -/
structure ParamBudget where
  pGauge : ℕ
  pMatter : ℕ
  pThresh : ℕ
  pDiscrete : ℕ
  deriving DecidableEq, Repr

namespace ParamBudget

/-- Total new continuous free parameters `pGauge + pMatter + pThresh`. -/
def continuousCount (b : ParamBudget) : ℕ := b.pGauge + b.pMatter + b.pThresh

/-- Zero-continuous-parameter budget (`continuousCount = 0`). -/
def IsZeroContinuous (b : ParamBudget) : Prop := b.continuousCount = 0

/-- Pure SM+GR baseline budget (`0` new parameters of any kind). -/
def pureSM : ParamBudget := ⟨0, 0, 0, 0⟩

end ParamBudget

/-- Concrete, strictly data-only specification of a 4D gauge theory Lagrangian extending
`G_SM + GR`. Its `ParamBudget` is computed directly by `compiledBudget` from its Lie
algebra and field/operator multiplicities via the Santamaria orbit–stabilizer formulas above. -/
structure GaugeLagrangianSpec where
  /-- Compact reductive gauge algebra `𝔤 = (⨁_i 𝔤_i) ⊕ 𝔲(1)^k` with quotient order `|Γ|`. -/
  algebra : ReductiveGaugeAlgebra
  /-- Number of chiral fermion generations `Ng` (`3` for the observed Standard Model). -/
  nGenerations : ℕ
  /-- Number of gauge-singlet right-handed sterile neutrinos `n_R` (Type-I seesaw). -/
  nSterileNu : ℕ
  /-- Whether an EFT dimension-5 Weinberg neutrino-mass operator `(c_{ij}/Λ)(L_i H)(L_j H)`
  is included when `nSterileNu = 0`. -/
  hasWeinbergDim5 : Bool
  /-- Number of extra `SU(2)_L` Higgs doublets beyond the single SM doublet (e.g. `1` for DFSZ/2HDM). -/
  nExtraHiggsDoublets : ℕ
  /-- Number of vectorlike colored quark pairs `(Q_L, Q_R)` (e.g. `1` for minimal KSVZ). -/
  nVectorlikeQuarkPairs : ℕ
  /-- Number of extra complex gauge-singlet scalars (e.g. PQ axion field `Φ`, inflaton, scalar DM). -/
  nComplexSinglets : ℕ
  /-- Number of independent split-multiplet / intermediate mass-ratio thresholds. -/
  nSplitThresholds : ℕ
  /-- Whether a non-minimal curvature/higher-curvature gravitational coupling (`ξ H†H R` or
  Starobinsky `α R²`) is introduced. -/
  hasNonMinimalGravityCoupling : Bool
  /-- Discrete structural choices (extra Lie factor, irrep assignments, `ℤ_N` charge table). -/
  discreteChoices : ℕ
  deriving DecidableEq, Repr

namespace GaugeLagrangianSpec

/-- **Direct Lagrangian-to-`ParamBudget` Compiler:**
Computes the minimum extra continuous and discrete parameters over `PureSMGR` directly
from the gauge algebra and representation/operator content:
- `pGauge`: extra diagonal gauge couplings beyond the 3 of `G_SM`, plus `k(k-1)/2` Abelian
  kinetic-mixing parameters;
- `pMatter`: exact Santamaria orbit–stabilizer neutrino-sector extra parameters (Type-I seesaw when
  `nSterileNu > 0`, else Weinberg dim-5 when `hasWeinbergDim5 = true`), plus at least `2`
  real parameters per extra Higgs doublet (`μ_2², λ_2`), per vectorlike quark pair
  (`M_Q` + portal/Yukawa), and per complex singlet (`μ_S², λ_S`), plus `1` for a
  non-minimal gravitational coupling (`ξ` or `α`);
- `pThresh`: explicit split-multiplet threshold mass ratios;
- `pDiscrete`: discrete structural choices. -/
def compiledBudget (spec : GaugeLagrangianSpec) : ParamBudget :=
  { pGauge := (spec.algebra.minGaugeCouplingCount - 3) + spec.algebra.kineticMixingCount
    pMatter :=
      (if 0 < spec.nSterileNu then
         seesawOrbitStabilizerExtraParams spec.nGenerations spec.nSterileNu
       else if spec.hasWeinbergDim5 then
         weinbergOrbitStabilizerExtraParams spec.nGenerations
       else 0) +
      2 * spec.nExtraHiggsDoublets +
      2 * spec.nVectorlikeQuarkPairs +
      2 * spec.nComplexSinglets +
      (if spec.hasNonMinimalGravityCoupling then 1 else 0)
    pThresh := spec.nSplitThresholds
    pDiscrete := spec.discreteChoices }

/-- Pure Standard Model (`G_SM`, `Ng = 3`, zero BSM fields/operators/thresholds). -/
def pureSM : GaugeLagrangianSpec :=
  { algebra := ReductiveGaugeAlgebra.smAlgebra
    nGenerations := 3
    nSterileNu := 0
    hasWeinbergDim5 := false
    nExtraHiggsDoublets := 0
    nVectorlikeQuarkPairs := 0
    nComplexSinglets := 0
    nSplitThresholds := 0
    hasNonMinimalGravityCoupling := false
    discreteChoices := 0 }

/-- Concrete compiled witness: minimal KSVZ + `3 ν_R` Type-I seesaw + Starobinsky/non-minimal
Higgs inflation (`pGauge = 0, pMatter = 18 + 2 + 2 + 1 = 23`). -/
def minimalKSVZSeesawSpec : GaugeLagrangianSpec :=
  { pureSM with
    nSterileNu := 3
    nVectorlikeQuarkPairs := 1
    nComplexSinglets := 1
    hasNonMinimalGravityCoupling := true
    discreteChoices := 2 }

/-- Concrete compiled witness: minimal DFSZ + Weinberg dim-5 EFT (`pMatter = 9 + 2 + 2 = 13`). -/
def minimalDFSZWeinbergSpec : GaugeLagrangianSpec :=
  { pureSM with
    hasWeinbergDim5 := true
    nExtraHiggsDoublets := 1
    nComplexSinglets := 1
    discreteChoices := 2 }

/-- Concrete compiled witness: Left–Right Symmetric Model (`SU(3) × SU(2)_L × SU(2)_R × U(1)_{B-L}`)
with `3 ν_R` (`pGauge = 1, pMatter = 18`). -/
def minimalLRSMSeesawSpec : GaugeLagrangianSpec :=
  { pureSM with
    algebra := ReductiveGaugeAlgebra.lrsmAlgebra
    nSterileNu := 3
    nSplitThresholds := 1
    discreteChoices := 1 }

/-- Concrete compiled witness: Pure SM + Starobinsky `α R²` / non-minimal Higgs `ξ H†H R`
(`pGauge = 0, pMatter = 1, pThresh = 0, pDiscrete = 0`). -/
def minimalNonMinimalGravitySpec : GaugeLagrangianSpec :=
  { pureSM with
    hasNonMinimalGravityCoupling := true }

end GaugeLagrangianSpec

/-- **Pure SM Compilation Theorem:**
The pure Standard Model Lagrangian specification (`G_SM`, `Ng = 3`, zero BSM fields or
operators) compiles identically to `ParamBudget.pureSM = ⟨0, 0, 0, 0⟩`. -/
theorem compiledBudget_pureSM_eq_zero :
    GaugeLagrangianSpec.pureSM.compiledBudget = ParamBudget.pureSM ∧
    GaugeLagrangianSpec.pureSM.compiledBudget.IsZeroContinuous := by
  exact ⟨rfl, rfl⟩

/-- **Automatic Positivity of Compiled Budget Under Any BSM Extension:**
For ANY `GaugeLagrangianSpec` with `1 ≤ spec.nGenerations`, activating ANY of the nine
concrete BSM Lagrangian ingredients—
1. enlarged gauge coupling count (`4 ≤ algebra.minGaugeCouplingCount`),
2. extra Abelian factor (`2 ≤ algebra.u1Count`, triggering kinetic mixing),
3. sterile right-handed neutrinos (`1 ≤ nSterileNu`),
4. dimension-5 Weinberg neutrino operator (`hasWeinbergDim5 = true`),
5. extra Higgs doublet (`1 ≤ nExtraHiggsDoublets`, e.g. DFSZ/2HDM),
6. vectorlike quark pair (`1 ≤ nVectorlikeQuarkPairs`, e.g. KSVZ),
7. complex gauge-singlet scalar (`1 ≤ nComplexSinglets`, e.g. PQ/inflaton/DM),
8. split-multiplet GUT threshold (`1 ≤ nSplitThresholds`), or
9. non-minimal gravitational coupling (`hasNonMinimalGravityCoupling = true`, e.g. `ξ H†H R` / `α R²`)—
automatically compiles to strictly positive continuous free parameters
(`0 < spec.compiledBudget.continuousCount`). -/
theorem compiledBudget_positive_of_any_bsm_extension
    (spec : GaugeLagrangianSpec) (hNg : 1 ≤ spec.nGenerations)
    (hBSM :
      4 ≤ spec.algebra.minGaugeCouplingCount ∨
      2 ≤ spec.algebra.u1Count ∨
      1 ≤ spec.nSterileNu ∨
      spec.hasWeinbergDim5 = true ∨
      1 ≤ spec.nExtraHiggsDoublets ∨
      1 ≤ spec.nVectorlikeQuarkPairs ∨
      1 ≤ spec.nComplexSinglets ∨
      1 ≤ spec.nSplitThresholds ∨
      spec.hasNonMinimalGravityCoupling = true) :
    0 < spec.compiledBudget.continuousCount := by
  unfold ParamBudget.continuousCount GaugeLagrangianSpec.compiledBudget
  dsimp only
  rcases hBSM with hG | hU1 | hNu | hW | hH | hQ | hS | hT | hGrav
  · omega
  · have hkm : 1 ≤ spec.algebra.kineticMixingCount := by
      unfold ReductiveGaugeAlgebra.kineticMixingCount
      have h1 : 1 ≤ spec.algebra.u1Count - 1 := by omega
      have hprod : 2 ≤ spec.algebra.u1Count * (spec.algebra.u1Count - 1) := by
        calc 2 = 2 * 1 := by norm_num
          _ ≤ spec.algebra.u1Count * (spec.algebra.u1Count - 1) := Nat.mul_le_mul hU1 h1
      omega
    omega
  · have hpos : 0 < spec.nSterileNu := by omega
    have hparams : spec.nGenerations + 1 ≤
        seesawOrbitStabilizerExtraParams spec.nGenerations spec.nSterileNu :=
      (seesaw_orbit_stabilizer_exact.1 spec.nGenerations spec.nSterileNu hNg hNu).2.2.2
    simp only [hpos, ↓reduceIte]
    omega
  · by_cases hpos : 0 < spec.nSterileNu
    · have hparams : spec.nGenerations + 1 ≤
          seesawOrbitStabilizerExtraParams spec.nGenerations spec.nSterileNu :=
        (seesaw_orbit_stabilizer_exact.1 spec.nGenerations spec.nSterileNu hNg (by omega)).2.2.2
      simp only [hpos, ↓reduceIte]
      omega
    · have hw : weinbergOrbitStabilizerExtraParams spec.nGenerations = spec.nGenerations ^ 2 :=
        weinberg_orbit_stabilizer_exact.1 spec.nGenerations
      have hsq : 1 ≤ spec.nGenerations ^ 2 := by nlinarith
      simp only [hpos, hW, ↓reduceIte]
      omega
  · omega
  · omega
  · omega
  · omega
  · simp only [hGrav, ↓reduceIte]
    omega

/-- Non-vacuity check on concrete compiled BSM Lagrangian witnesses. -/
theorem compiled_lagrangian_witnesses_exact :
    GaugeLagrangianSpec.minimalKSVZSeesawSpec.compiledBudget = ⟨0, 23, 0, 2⟩ ∧
    GaugeLagrangianSpec.minimalDFSZWeinbergSpec.compiledBudget = ⟨0, 13, 0, 2⟩ ∧
    GaugeLagrangianSpec.minimalLRSMSeesawSpec.compiledBudget = ⟨1, 18, 1, 1⟩ ∧
    GaugeLagrangianSpec.minimalNonMinimalGravitySpec.compiledBudget = ⟨0, 1, 0, 0⟩ ∧
    0 < GaugeLagrangianSpec.minimalKSVZSeesawSpec.compiledBudget.continuousCount ∧
    0 < GaugeLagrangianSpec.minimalDFSZWeinbergSpec.compiledBudget.continuousCount ∧
    0 < GaugeLagrangianSpec.minimalLRSMSeesawSpec.compiledBudget.continuousCount ∧
    0 < GaugeLagrangianSpec.minimalNonMinimalGravitySpec.compiledBudget.continuousCount := by
  decide

end EverythingIsALie.Gauge.Predictivity