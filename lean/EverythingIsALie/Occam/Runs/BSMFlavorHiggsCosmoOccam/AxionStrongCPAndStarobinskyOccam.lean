/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.CosmologyAndAxionParameters
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.BSMCorrelatedDatasets
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# QCD Axion (KSVZ / DFSZ), Strong-CP Prior Analysis, and Starobinsky `R + R²` Inflation

Evaluates the QCD axion and Starobinsky `R + R²` inflation under strict observable-vs-limit
and `.rawDirect`-vs-`.modelInferred` discipline:

1. **QCD Axion (KSVZ `E/N = 0` vs. DFSZ `E/N = 8/3`) on `Obs (0 + 2) = (m_a, g_{aγγ})`:**
   - Because `|d_n| ≤ 1.8 × 10⁻²⁶ e·cm` (`.rawDirect`) and `|θ̄| ≤ 10⁻¹⁰` (`.modelInferred`)
     are one-sided exclusion limits, they stay strictly outside `χ²` and outside `Obs N`.
   - On `Obs (0 + 2) = (m_a, g_{aγγ})`, both KSVZ (`E/N = 0`) and DFSZ (`E/N = 8/3`) have
     exact output-side counts `paramsOn = 1` (the PQ scale `f_a > 0`), `testedParamsOn 0 2 = 0`,
     `testedPredictionsOn 0 2 = 0` (**future-testable only**), `futurePredictionsOn 0 2 = 1`
     (`g_{aγγ} = (c_em · (E/N - 1.92) / Λ_QCD²) · m_a`), and `volume = 0`.
   - KSVZ and DFSZ predict strictly disjoint rays in `(m_a, g_{aγγ})` for `m_a > 0`, so a
     future haloscope discovery separates them.
2. **Strong-CP Prior, Misalignment Cosmology, and PQ-Quality Caveats:**
   - **Flat prior ≠ frequentist exclusion of `SM₃`:** On `[-π, π]`, the uniform Lebesgue measure
     assigns `[-1.8 × 10⁻¹⁰, 1.8 × 10⁻¹⁰]` (matching `|d_n| ≤ 1.8 × 10⁻²⁶ e·cm` divided by
     `10⁻¹⁶ e·cm`) probability `1.8 × 10⁻¹⁰ / π < 10⁻¹⁰`, whereas a concentrated prior
     (Dirac mass at `0`) assigns probability `1`. Meanwhile `SM₃` at `θ̄ = 0` satisfies both
     `nedm2020Limit` and `strongCPThetaLimit` with zero statistical tension.
   - **Misalignment dark matter (`.modelInferred`):** Matching Planck 2018 `Ω_DM h² = 0.1200 ±
     0.0012` (`.modelInferred`, flat `ΛCDM`) adds the new scale `f_a` and depends on the free
     initial misalignment angle `θ_i` (`paramsOn = 1`, `testedPredictionsOn 1 0 = 0`,
     `volume ≠ 0` on `Obs (1 + 0) = (Ω_DM h²)`).
   - **PQ quality problem:** Adding a dimension-`d` Planck-suppressed PQ-breaking operator
     shifts the effective minimum `|θ̄_eff| = λ_eff · f_a^d / (χ_QCD · M_Pl^{d - 4})`. At
     `f_a = 10¹¹ GeV`, `M_Pl = 2.4 × 10¹⁸ GeV`, `χ_QCD = (0.0755 GeV)⁴`, both `d = 5` and
     `d = 9` with `λ_eff = 1` overshoot `|θ̄| ≤ 1.8 × 10⁻¹⁰` by orders of magnitude, proving the
     PQ solution strictly assumes higher-dimensional PQ-breaking operators are absent.
3. **Starobinsky `R + R²` Inflation on `Obs (2 + 1) = (A_s, n_s | r)` & ACT DR6 Pressure:**
   - Two parameters `(M, N_e)` give `paramsOn = 2`, `testedParamsOn 2 1 = 2`,
     `testedPredictionsOn 2 1 = 0` (since `r ≤ 0.036` / `r ≤ 0.032` is a one-sided
     `.modelInferred` limit!), `futurePredictionsOn 2 1 = 1` (`r = 3 (1 - n_s)²`), `volume = 0`.
   - Under `.modelInferred` 2025 `P-ACT-LB` / ACT DR6 (`n_s = 0.9743 ± 0.0034`), standard
     reheating `N_e ∈ [50, 60]` spans **`2.2σ` to `4.2σ`** tension (`N_e = 50`: `n_s = 0.96`,
     `χ² ≈ 17.69 > 17.64 = 4.2²`; `N_e = 55`: `χ² ≈ 9.84 > 9`; `N_e = 60`: `χ² ≈ 5.04 > 4.84 = 2.2²`),
     while entering the `2σ` ACT DR6 box forces `N_e ≥ 800 / 13 ≈ 61.54` (with `N_e = 78` fitting
     ACT DR6 at `χ² < 1/100` while raising Planck 2018 `χ² > 3.84`).
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters

namespace EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
noncomputable section

/-! ## 1. QCD Axion (KSVZ & DFSZ) on `Obs (0 + 2) = (m_a, g_{aγγ})` -/

/-- QCD pion-mixing constant `2/3 · (4 m_d + m_u) / (m_u + m_d) ≈ 1.92`
(Grilli di Cortona et al., *JHEP* **01**, 034 (2016), `arXiv:1511.02867`). -/
def qcdAxionPionConst : ℝ := 192 / 100

/-- KSVZ electromagnetic-to-color anomaly ratio `E / N = 0`. -/
def ksvzEOverN : ℝ := 0

/-- DFSZ electromagnetic-to-color anomaly ratio `E / N = 8 / 3`. -/
def dfszEOverN : ℝ := 8 / 3

/-- Fixed-`E/N` QCD axion map on strictly future continuous observables `Obs (0 + 2) = (m_a, g_{aγγ})`:
`f_a ↦ (Λ_QCD² / f_a, c_em · (E/N - 1.92) / f_a)`.
The nEDM Strong-CP bound stays strictly as a one-sided limit outside `Obs (0 + 2)`. -/
def qcdAxionObs2Map (Λ_sq c_em eOverN : ℝ) (p : Fin 1 → ℝ) : Obs (0 + 2) :=
  ![Λ_sq / p 0, c_em * (eOverN - qcdAxionPionConst) / p 0]

/-- KSVZ QCD axion (`E / N = 0`) on `Obs (0 + 2) = (m_a, g_{aγγ})`. -/
def ksvzAxionObs2Map (Λ_sq c_em : ℝ) : (Fin 1 → ℝ) → Obs (0 + 2) :=
  qcdAxionObs2Map Λ_sq c_em ksvzEOverN

/-- DFSZ QCD axion (`E / N = 8 / 3`) on `Obs (0 + 2) = (m_a, g_{aγγ})`. -/
def dfszAxionObs2Map (Λ_sq c_em : ℝ) : (Fin 1 → ℝ) → Obs (0 + 2) :=
  qcdAxionObs2Map Λ_sq c_em dfszEOverN

/-- **QCD Axion Output-Side Theorem on `Obs (0 + 2)` (Strict Limit Discipline):**
For any `Λ_sq > 0` and fixed `E / N` (including KSVZ `0` and DFSZ `8 / 3`):
- `paramsOn = 1` (single continuous PQ scale `f_a > 0`),
- `testedParamsOn 0 2 = 0`, `testedPredictionsOn 0 2 = 0` (future-testable ONLY!),
- `futurePredictionsOn 0 2 = 1` (`g_{aγγ} = (c_em · (E/N - 1.92) / Λ_sq) · m_a`),
- `predictionsOn = 1`, `volume = 0`, with explicit witness at `f_a = 10¹¹ GeV`. -/
theorem qcdAxion_obs2_exact_params (Λ_sq c_em eOverN : ℝ) (hΛ : 0 < Λ_sq) :
    paramsOn (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 1 ∧
    testedParamsOn 0 2 (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 0 ∧
    testedPredictionsOn 0 2 (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 0 ∧
    futurePredictionsOn 0 2 (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 1 ∧
    predictionsOn (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 1 ∧
    volume (qcdAxionObs2Map Λ_sq c_em eOverN '' D_Axion) = 0 ∧
    (∀ p ∈ D_Axion, qcdAxionObs2Map Λ_sq c_em eOverN p 1 =
      (c_em * (eOverN - qcdAxionPionConst) / Λ_sq) * qcdAxionObs2Map Λ_sq c_em eOverN p 0) ∧
    (![(10 : ℝ) ^ 11] ∈ D_Axion ∧ 0 < qcdAxionObs2Map Λ_sq c_em eOverN ![(10 : ℝ) ^ 11] 0) := by
  have hDiff : DifferentiableOn ℝ (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion := fun p hp => by
    have hp0 : p 0 ≠ 0 := hp.ne'
    have hproj : DifferentiableAt ℝ (fun q : Fin 1 → ℝ => q 0) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).differentiableAt
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((differentiableAt_const Λ_sq).mul (hproj.inv hp0)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [qcdAxionObs2Map, div_eq_mul_inv])
    · exact ((differentiableAt_const (c_em * (eOverN - qcdAxionPionConst))).mul
        (hproj.inv hp0)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [qcdAxionObs2Map, div_eq_mul_inv])
  let π0 : Obs (0 + 2) →L[ℝ] Obs 1 :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (0 : Fin (0 + 2))
  have hSub : {w : Obs 1 | 0 < w 0} ⊆ π0 '' (qcdAxionObs2Map Λ_sq c_em eOverN '' D_Axion) := by
    intro w hw0
    have hw : 0 < w 0 := hw0
    set fa : ℝ := Λ_sq / w 0
    refine ⟨qcdAxionObs2Map Λ_sq c_em eOverN ![fa], ⟨![fa], div_pos hΛ hw, rfl⟩, ?_⟩
    funext i; fin_cases i
    change Λ_sq / fa = w 0; dsimp [fa]; field_simp [hΛ.ne', hw.ne']
  have hNhds : π0 '' (qcdAxionObs2Map Λ_sq c_em eOverN '' D_Axion) ∈ 𝓝 (![1] : Obs 1) :=
    Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)) hSub
  have hPar : paramsOn (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 1 := le_antisymm
    (paramsOn_le_of_factorOn (qcdAxionObs2Map Λ_sq c_em eOverN) hDiff id fun _ hx => hx)
    (calc 1 = paramDim (π0 '' (qcdAxionObs2Map Λ_sq c_em eOverN '' D_Axion)) :=
          (paramDim_eq_of_mem_nhds hNhds).symm
      _ ≤ paramsOn (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion :=
          paramDim_image_le _ π0.differentiable)
  have hTest : testedParamsOn 0 2 (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 0 :=
    Nat.eq_zero_of_le_zero (paramDim_le _)
  have ⟨hTP, hFP⟩ := futurePredictionsOn_eq_of_exact hPar hTest
  have hTot : predictionsOn (qcdAxionObs2Map Λ_sq c_em eOverN) D_Axion = 1 := by
    unfold predictionsOn; omega
  have hRel : ∀ p ∈ D_Axion, qcdAxionObs2Map Λ_sq c_em eOverN p 1 =
      (c_em * (eOverN - qcdAxionPionConst) / Λ_sq) * qcdAxionObs2Map Λ_sq c_em eOverN p 0 :=
    fun p hp => by
      have hp0 : p 0 ≠ 0 := hp.ne'
      simp only [qcdAxionObs2Map, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hΛ.ne', hp0]
  exact ⟨hPar, hTest, by simpa using hTP, by simpa using hFP, hTot,
    volume_image_eq_zero_of_predictionsOn_pos (by omega), hRel,
    ⟨by simp [D_Axion], by simp [qcdAxionObs2Map]; positivity⟩⟩

/-- **KSVZ vs. DFSZ Disjointness Theorem:** for `Λ_sq > 0` and `c_em ≠ 0`, the KSVZ (`E/N = 0`)
and DFSZ (`E/N = 8/3`) axion lines in `(m_a, g_{aγγ})` are strictly disjoint (`-1.92 ≠ 56/75`). -/
theorem ksvz_dfsz_lines_disjoint (Λ_sq c_em : ℝ) (hΛ : 0 < Λ_sq) (hcem : c_em ≠ 0) :
    Disjoint (ksvzAxionObs2Map Λ_sq c_em '' D_Axion)
      (dfszAxionObs2Map Λ_sq c_em '' D_Axion) := by
  rw [Set.disjoint_left]
  rintro y ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
  have hp0 : 0 < p 0 := hp
  have hq0 : 0 < q 0 := hq
  have h0 : Λ_sq / q 0 = Λ_sq / p 0 := congrFun hEq 0
  have h1 : c_em * (dfszEOverN - qcdAxionPionConst) / q 0 =
      c_em * (ksvzEOverN - qcdAxionPionConst) / p 0 := congrFun hEq 1
  have hpq : q 0 = p 0 := by
    have hmul : Λ_sq * p 0 = Λ_sq * q 0 := by
      have h0' := h0
      rw [div_eq_div_iff hq0.ne' hp0.ne'] at h0'
      exact h0'
    exact (mul_left_cancel₀ hΛ.ne' hmul).symm
  rw [hpq] at h1
  have hnum : c_em * (dfszEOverN - qcdAxionPionConst) =
      c_em * (ksvzEOverN - qcdAxionPionConst) := by
    have := congrArg (· * p 0) h1
    simpa [div_mul_cancel₀ _ hp0.ne'] using this
  have hEN : dfszEOverN = ksvzEOverN := by
    have := mul_left_cancel₀ hcem hnum; linarith
  norm_num [dfszEOverN, ksvzEOverN] at hEN

/-! ## 2. Strong-CP Prior Analysis, Misalignment Cosmology, and PQ-Quality Problem -/

/-- **Strong-CP Flat-Prior vs. Frequentist Theorem:**
1. Under the uniform Lebesgue probability measure on `[-π, π]`, the nEDM-allowed interval
   `[-1.8 × 10⁻¹⁰, 1.8 × 10⁻¹⁰]` (matching `strongCPThetaLimit.bound = 1.8 × 10⁻¹⁰`) has
   probability `1.8 × 10⁻¹⁰ / π < 10⁻¹⁰`.
2. Under a concentrated prior (`Measure.dirac 0`), the exact same interval has probability `1`.
3. In `SM₃`, `θ̄ = 0` satisfies both the `.rawDirect` limit `nedm2020Limit` (`|d_n| = 0`) and
   the `.modelInferred` limit `strongCPThetaLimit` (`|θ̄| = 0`).
Hence the `10⁻¹⁰` smallness figure is strictly a statement about the flat prior, NOT a
frequentist exclusion of `SM₃`. -/
theorem strong_cp_flat_prior_not_frequentist_exclusion :
    let eps : ℝ := 18 / (10 ^ 11 : ℝ)
    volume (Set.Icc (-eps) eps) / volume (Set.Icc (-Real.pi) Real.pi) =
      ENNReal.ofReal (eps / Real.pi) ∧
    eps / Real.pi < 1 / (10 ^ 10 : ℝ) ∧
    (Measure.dirac (0 : ℝ)) (Set.Icc (-eps) eps) = 1 ∧
    nedm2020Limit.satisfiedByRat 0 = true ∧
    strongCPThetaLimit.satisfiedByRat 0 = true := by
  intro eps
  have heps : 0 < eps := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hVol : volume (Set.Icc (-eps) eps) / volume (Set.Icc (-Real.pi) Real.pi) =
      ENNReal.ofReal (eps / Real.pi) := by
    rw [Real.volume_Icc, Real.volume_Icc,
      show eps - -eps = 2 * eps by ring, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; field_simp [hpi.ne']
  have hLt : eps / Real.pi < 1 / (10 ^ 10 : ℝ) := (div_lt_iff₀ hpi).mpr (by dsimp [eps]; nlinarith)
  have hDirac : (Measure.dirac (0 : ℝ)) (Set.Icc (-eps) eps) = 1 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc]
    have h0mem : (0 : ℝ) ∈ Set.Icc (-eps) eps := ⟨by linarith, by linarith⟩
    simp [Set.indicator_of_mem h0mem]
  exact ⟨hVol, hLt, hDirac, by decide +kernel, by decide +kernel⟩

/-- Misalignment domain `f_a > 0` and initial misalignment angle `0 < θ_i < π`. -/
def D_AxionMisalignment : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 1 < Real.pi}

/-- Misalignment axion dark-matter relic density map `(f_a, θ_i) ↦ Ω_a h² = c_mis · θ_i² · f_a`
into `Obs (1 + 0) = (Ω_DM h²)`. -/
def axionMisalignmentRelicMap (c_mis : ℝ) (p : Fin 2 → ℝ) : Obs (1 + 0) :=
  ![c_mis * p 1 ^ 2 * p 0]

/-- **Axion Misalignment Cosmology Caveat:** matching Planck 2018 `.modelInferred`
`Ω_DM h² = 0.1200 ± 0.0012` via `(f_a, θ_i)` has `paramsOn = 1`, `testedPredictionsOn 1 0 = 0`,
and nonzero volume on `Obs 1` — the relic abundance depends on the free initial misalignment
angle `θ_i` and `.modelInferred` `ΛCDM` cosmology. -/
theorem axion_misalignment_relic_caveat {c_mis : ℝ} (hc : 0 < c_mis) :
    paramsOn (axionMisalignmentRelicMap c_mis) D_AxionMisalignment = 1 ∧
    testedPredictionsOn 1 0 (axionMisalignmentRelicMap c_mis) D_AxionMisalignment = 0 ∧
    volume (axionMisalignmentRelicMap c_mis '' D_AxionMisalignment) ≠ 0 ∧
    planck2018RelicDensity.provenance.isModelInferred = true := by
  have hSub : {w : Obs 1 | 0 < w 0} ⊆ axionMisalignmentRelicMap c_mis '' D_AxionMisalignment := by
    intro w hw0
    have hw : 0 < w 0 := hw0
    refine ⟨![w 0 / c_mis, 1], ⟨div_pos hw hc, by simp, by simp; linarith [Real.pi_gt_three]⟩, ?_⟩
    ext i; fin_cases i
    change c_mis * (1 : ℝ) ^ 2 * (w 0 / c_mis) = w 0
    field_simp [hc.ne']
  have hNhds : axionMisalignmentRelicMap c_mis '' D_AxionMisalignment ∈ 𝓝 (![1] : Obs 1) :=
    Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)) hSub
  have hPar : paramsOn (axionMisalignmentRelicMap c_mis) D_AxionMisalignment = 1 :=
    paramDim_eq_of_mem_nhds hNhds
  have hTest : testedParamsOn 1 0 (axionMisalignmentRelicMap c_mis) D_AxionMisalignment = 1 := by
    have hproj : testedProj 1 0 = id := by funext y i; rfl
    simpa [testedParamsOn, hproj] using hPar
  have ⟨hTP, _⟩ := futurePredictionsOn_eq_of_exact hPar hTest
  exact ⟨hPar, by simpa using hTP, (Measure.measure_pos_of_mem_nhds volume hNhds).ne', by decide⟩

/-- Effective Strong-CP minimum shift `|θ̄_eff| = λ_eff · f_a^d / (χ_QCD · M_Pl^{d - 4})`
induced by a dimension-`d` Planck-suppressed PQ-breaking operator. -/
def pqQualityShiftRat (d : ℕ) (faGeV mPlGeV chiQcdGeV4 lamEff : ℚ) : ℚ :=
  lamEff * faGeV ^ d / (chiQcdGeV4 * mPlGeV ^ (d - 4))

/-- **PQ-Quality Problem Theorem:** at `f_a = 10¹¹ GeV`, reduced Planck mass
`M_Pl = 2.4 × 10¹⁸ GeV`, topological susceptibility `χ_QCD = (0.0755 GeV)⁴`, and `λ_eff = 1`:
both dimension-5 and dimension-9 PQ-breaking operators shift `|θ̄_eff|` far above `10⁻¹⁰`
(failing `strongCPThetaLimit`). Hence the PQ axion strictly assumes higher-dimensional
PQ-breaking operators are absent or suppressed to `d ≥ 10`. -/
theorem pq_quality_operators_violate_nedm :
    let fa : ℚ := 10 ^ 11
    let mPl : ℚ := 24 * (10 ^ 17 : ℚ)
    let chiQcd : ℚ := (755 / 10000) ^ 4
    (10 ^ 30 : ℚ) < pqQualityShiftRat 5 fa mPl chiQcd 1 ∧
    strongCPThetaLimit.satisfiedByRat (pqQualityShiftRat 5 fa mPl chiQcd 1) = false ∧
    strongCPThetaLimit.satisfiedByRat (pqQualityShiftRat 9 fa mPl chiQcd 1) = false ∧
    strongCPThetaLimit.satisfiedByRat (pqQualityShiftRat 12 fa mPl chiQcd 1) = true := by
  intro fa mPl chiQcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pqQualityShiftRat; dsimp [fa, mPl, chiQcd]; norm_num
  · rw [Bool.eq_false_iff, ne_eq, OneSidedLimit.satisfiedByRat_eq_true_iff]
    unfold OneSidedLimit.satisfiedBy strongCPThetaLimit pqQualityShiftRat
    dsimp [fa, mPl, chiQcd]; norm_num
  · rw [Bool.eq_false_iff, ne_eq, OneSidedLimit.satisfiedByRat_eq_true_iff]
    unfold OneSidedLimit.satisfiedBy strongCPThetaLimit pqQualityShiftRat
    dsimp [fa, mPl, chiQcd]; norm_num
  · rw [OneSidedLimit.satisfiedByRat_eq_true_iff]
    unfold OneSidedLimit.satisfiedBy strongCPThetaLimit pqQualityShiftRat
    dsimp [fa, mPl, chiQcd]; norm_num

/-! ## 3. Starobinsky `R + R²` Inflation on `Obs (2 + 1)` & ACT DR6 Pressure -/

/-- Exact rational Starobinsky scalar tilt `n_s(N_e) = 1 - 2 / N_e` and tensor ratio
`r(N_e) = 12 / N_e²`. -/
def starobinskyNsRat (Ne : ℚ) : ℚ := 1 - 2 / Ne

/-- Exact rational Starobinsky tensor-to-scalar ratio `r(N_e) = 12 / N_e²`. -/
def starobinskyRRat (Ne : ℚ) : ℚ := 12 / Ne ^ 2

/-- **Starobinsky `R + R²` Output-Side & ACT DR6 Pressure Theorem:**
1. On `Obs (2 + 1) = (A_s, n_s | r)` with `r ≤ 0.036` / `r ≤ 0.032` treated strictly as
   `.modelInferred` one-sided limits: `paramsOn = 2`, `testedParamsOn 2 1 = 2`,
   `testedPredictionsOn 2 1 = 0`, `futurePredictionsOn 2 1 = 1` (`r = 3 (1 - n_s)²`),
   `volume = 0`.
2. Standard reheating `N_e ∈ [50, 60]` spans **`2.2σ` to `4.2σ`** tension with
   `.modelInferred` ACT DR6 (`P-ACT-LB`, `n_s = 0.9743 ± 0.0034`):
   - `N_e = 50` (`n_s = 0.96`): `χ² ≈ 17.69 > (42/10)² = 17.64` (`> 4.2σ`),
   - `N_e = 55` (`n_s = 53/55`): passes Planck 2018 (`χ² < 1 < 3.84`) and BK18/PR4 tensor
     limits (`r = 12/3025`), yet `χ² ≈ 9.84 > 9` (`> 3.1σ`),
   - `N_e = 60` (`n_s = 29/30`): passes Planck 2018 (`χ² < 1 < 3.84`), yet `χ² ≈ 5.04 > (22/10)² = 4.84` (`> 2.2σ`).
3. Entering the ACT DR6 `2σ` window (`InACTDR6SpectralBox`) forces `N_e ≥ 800 / 13 ≈ 61.54`;
   `N_e = 78` fits ACT DR6 (`χ² < 1 / 100`) while raising Planck 2018 `χ² > 3.84`. -/
theorem starobinsky_occam_and_act_dr6_pressure (c : ℝ) (hc : 0 < c) :
    paramsOn (starobinskyMap c) D_Star = 2 ∧
    testedParamsOn 2 1 (starobinskyMap c) D_Star = 2 ∧
    testedPredictionsOn 2 1 (starobinskyMap c) D_Star = 0 ∧
    futurePredictionsOn 2 1 (starobinskyMap c) D_Star = 1 ∧
    volume (starobinskyMap c '' D_Star) = 0 ∧
    actDR6SpectralIndex.provenance.isModelInferred = true ∧
    bk18TensorLimit.provenance.isModelInferred = true ∧
    ((42 / 10 : ℚ) ^ 2 < actDR6SpectralIndex.chi2 (starobinskyNsRat 50)) ∧
    (bk18TensorLimit.satisfiedByRat (starobinskyRRat 55) = true ∧
      bk18PR4TensorLimit.satisfiedByRat (starobinskyRRat 55) = true ∧
      planck2018SpectralIndex.chi2 (starobinskyNsRat 55) < 1 ∧
      chi2CritOfDof 1 .alpha3sigma < actDR6SpectralIndex.chi2 (starobinskyNsRat 55)) ∧
    (planck2018SpectralIndex.chi2 (starobinskyNsRat 60) < 1 ∧
      (22 / 10 : ℚ) ^ 2 < actDR6SpectralIndex.chi2 (starobinskyNsRat 60)) ∧
    (∀ N_e : ℝ, 0 < N_e → InACTDR6SpectralBox (starobinskyMap c ![1, N_e]) → (800 / 13 : ℝ) ≤ N_e) ∧
    (actDR6SpectralIndex.chi2 (starobinskyNsRat 78) < 1 / 100 ∧
      chi2CritOfDof 1 .alpha005 < planck2018SpectralIndex.chi2 (starobinskyNsRat 78)) := by
  have hSt := starobinsky_twoParam_tested_future c hc
  have hNe := (starobinsky_act_dr6_requires_large_Ne c 1).1
  refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.2.1,
    by decide, by decide, ?_,
    ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩,
    ⟨?_, ?_⟩, hNe, ⟨?_, ?_⟩⟩ <;>
    (simp only [TaggedScalarDatum.chi2, planck2018SpectralIndex, actDR6SpectralIndex,
       starobinskyNsRat, chi2CritOfDof]
     norm_num)

end
end EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
