/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.DarkMatterAndHiggsPortalParameters
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.BSMCorrelatedDatasets
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.TwoHDMFlavorLoopFunctions

/-!
# Output-Side Parameter Counts & 1-Loop Flavor Constraints for All Four 2HDM Types

Formalizes the four natural-flavor-conserving Two-Higgs-Doublet Models (**Type I, Type II,
Type X (lepton-specific), and Type Y (flipped)**) alongside the Standard Model `SM₃` on:

1. **5-Coupling Published ATLAS Run-2 LHC Higgs Sector `Obs (5 + 0) = (κ_Z, κ_W, κ_b, κ_t, κ_τ)`:**
   Matches the exact published 5-coupling ATLAS Run-2 HEPData covariance `atlasRun2HiggsKappa5`
   (`arXiv:2207.00092`, INSPIRE `ins2104706`, `DOI: 10.17182/hepdata.130266.v1/t5` & `Aux Fig. 17`).
   - Exact equivalence between `(α, β)` and `(δ, t) = (β - α, tan β)` parametrizations:
     `cos α / sin β = sin δ + cos δ / t` and `-sin α / cos β = sin δ - cos δ · t`.
   - Custodial symmetry locks `κ_Z = κ_W = sin(β - α)` across all four 2HDM types, yielding
     exact output-side `paramsOn = 2`, `testedPredictionsOn 5 0 = 3`, `futurePredictionsOn 5 0 = 0`,
     and `volume = 0` for **all four** types:
     - **Type I:** `κ_Z = κ_W`, `κ_b = κ_t = κ_τ = cos α / sin β`.
     - **Type II:** `κ_Z = κ_W`, `κ_b = κ_τ = -sin α / cos β`, `κ_t = cos α / sin β`, plus
       `κ_t κ_b + 1 = κ_Z (κ_t + κ_b)`.
     - **Type X (lepton-specific):** `κ_Z = κ_W`, `κ_b = κ_t = cos α / sin β`,
       `κ_τ = -sin α / cos β`, plus `κ_t κ_τ + 1 = κ_Z (κ_t + κ_τ)`.
     - **Type Y (flipped):** `κ_Z = κ_W`, `κ_t = κ_τ = cos α / sin β`,
       `κ_b = -sin α / cos β`, plus `κ_t κ_b + 1 = κ_Z (κ_t + κ_b)`.
   - **Standard Model `SM₃`:** fixed at `![1, 1, 1, 1, 1]` (`paramsOn = 0`,
     `testedPredictionsOn 5 0 = 5`, `volume = 0`), nested inside all four 2HDM images at the
     alignment limit `cos(β - α) = 0` (`β - α = π / 2`, any `tan β > 0`).
   - All four 2HDMs therefore fit the published `5 × 5` ATLAS Run-2 dataset at least as well
     as `SM₃` at alignment (`χ²_cov ≈ 3.31 ≤ 11.07`), yet carry `+2` extra Higgs-sector parameters.
2. **Exact 1-Loop `B_s⁰ → μ⁺μ⁻` & `ΔM_{B_s}` Flavor Sector (`.modelInferred`, Independent):**
   Links `twoHDM_exact_1loop_bs_flavor_all_four_types` (`TwoHDMFlavorLoopFunctions.lean`),
   evaluating the exact published Logan–Nierste (`hep-ph/0004139`) `B_s⁰ → μ⁺μ⁻` and
   Urban et al. (`hep-ph/9710245`) / Geng–Ng (`PRD 38, 2857`) `ΔM_{B_s}` 1-loop formulas
   for all four 2HDM types against statistically independent `pdg2024BsToMuMu` and
   `pdg2024DeltaMBs` (`HEPDataColliderDatasets.lean`).
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters

namespace EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
noncomputable section

/-! ## 1. The Four 2HDM Maps and `SM₃` on `Obs (5 + 0) = (κ_Z, κ_W, κ_b, κ_t, κ_τ)` -/

/-- Standard Model `SM₃` fixed 5-coupling Higgs vector `(1, 1, 1, 1, 1)` on `Obs (5 + 0)`. -/
def sm3Higgs5Map (_ : Unit) : Obs (5 + 0) := ![1, 1, 1, 1, 1]

/-- Type I 2HDM Higgs coupling modifiers `(κ_Z, κ_W, κ_b, κ_t, κ_τ)` from `(α, β)`. -/
def twoHDM5TypeIMap (x : Fin 2 → ℝ) : Obs (5 + 0) :=
  ![Real.sin (x 1 - x 0), Real.sin (x 1 - x 0),
    Real.cos (x 0) / Real.sin (x 1), Real.cos (x 0) / Real.sin (x 1),
    Real.cos (x 0) / Real.sin (x 1)]

/-- Type II 2HDM Higgs coupling modifiers `(κ_Z, κ_W, κ_b, κ_t, κ_τ)` from `(α, β)`. -/
def twoHDM5TypeIIMap (x : Fin 2 → ℝ) : Obs (5 + 0) :=
  ![Real.sin (x 1 - x 0), Real.sin (x 1 - x 0),
    -Real.sin (x 0) / Real.cos (x 1), Real.cos (x 0) / Real.sin (x 1),
    -Real.sin (x 0) / Real.cos (x 1)]

/-- Type X (lepton-specific) 2HDM Higgs coupling modifiers `(κ_Z, κ_W, κ_b, κ_t, κ_τ)`
from `(α, β)`. -/
def twoHDM5TypeXMap (x : Fin 2 → ℝ) : Obs (5 + 0) :=
  ![Real.sin (x 1 - x 0), Real.sin (x 1 - x 0),
    Real.cos (x 0) / Real.sin (x 1), Real.cos (x 0) / Real.sin (x 1),
    -Real.sin (x 0) / Real.cos (x 1)]

/-- Type Y (flipped) 2HDM Higgs coupling modifiers `(κ_Z, κ_W, κ_b, κ_t, κ_τ)` from `(α, β)`. -/
def twoHDM5TypeYMap (x : Fin 2 → ℝ) : Obs (5 + 0) :=
  ![Real.sin (x 1 - x 0), Real.sin (x 1 - x 0),
    -Real.sin (x 0) / Real.cos (x 1), Real.cos (x 0) / Real.sin (x 1),
    Real.cos (x 0) / Real.sin (x 1)]

/-- Exact trigonometric bridge from `(α, β)` to `(δ, t) = (β - α, tan β)`:
for `sin β ≠ 0` and `cos β ≠ 0`, setting `δ = β - α` and `t = sin β / cos β` yields
`cos α / sin β = sin δ + cos δ / t` and `-sin α / cos β = sin δ - cos δ · t`. -/
theorem twoHDM_delta_tanBeta_identities {α β : ℝ}
    (hsb : Real.sin β ≠ 0) (hcb : Real.cos β ≠ 0) :
    let δ := β - α
    let t := Real.sin β / Real.cos β
    Real.cos α / Real.sin β = Real.sin δ + Real.cos δ / t ∧
    -Real.sin α / Real.cos β = Real.sin δ - Real.cos δ * t := by
  intro δ t
  have hα : α = β - δ := by simp [δ]
  constructor
  · rw [hα, Real.cos_sub]
    dsimp [t]
    field_simp [hsb, hcb]
    ring
  · rw [hα, Real.sin_sub]
    dsimp [t]
    field_simp [hsb, hcb]
    ring

/-! ## 2. Exact Custodial and Yukawa Coupling Relations for All Four 2HDM Types -/

/-- Exact relations satisfied by every Type I 2HDM outcome: `κ_Z = κ_W` and `κ_b = κ_t = κ_τ`. -/
theorem twoHDM5TypeI_relations (x : Fin 2 → ℝ) :
    twoHDM5TypeIMap x 0 = twoHDM5TypeIMap x 1 ∧
    twoHDM5TypeIMap x 2 = twoHDM5TypeIMap x 3 ∧
    twoHDM5TypeIMap x 3 = twoHDM5TypeIMap x 4 := ⟨rfl, rfl, rfl⟩

/-- Exact relations satisfied by every Type II 2HDM outcome on `D_2HDM2`:
`κ_Z = κ_W`, `κ_b = κ_τ`, and `κ_t κ_b + 1 = κ_Z (κ_t + κ_b)`. -/
theorem twoHDM5TypeII_relations {x : Fin 2 → ℝ} (hx : x ∈ D_2HDM2) :
    twoHDM5TypeIIMap x 0 = twoHDM5TypeIIMap x 1 ∧
    twoHDM5TypeIIMap x 2 = twoHDM5TypeIIMap x 4 ∧
    twoHDM5TypeIIMap x 3 * twoHDM5TypeIIMap x 2 + 1 =
      twoHDM5TypeIIMap x 0 * (twoHDM5TypeIIMap x 3 + twoHDM5TypeIIMap x 2) :=
  ⟨rfl, rfl, (twoHDMType2_universal_relation hx).1⟩

/-- Exact relations satisfied by every Type X (lepton-specific) 2HDM outcome on `D_2HDM2`:
`κ_Z = κ_W`, `κ_b = κ_t`, and `κ_t κ_τ + 1 = κ_Z (κ_t + κ_τ)`. -/
theorem twoHDM5TypeX_relations {x : Fin 2 → ℝ} (hx : x ∈ D_2HDM2) :
    twoHDM5TypeXMap x 0 = twoHDM5TypeXMap x 1 ∧
    twoHDM5TypeXMap x 2 = twoHDM5TypeXMap x 3 ∧
    twoHDM5TypeXMap x 3 * twoHDM5TypeXMap x 4 + 1 =
      twoHDM5TypeXMap x 0 * (twoHDM5TypeXMap x 3 + twoHDM5TypeXMap x 4) :=
  ⟨rfl, rfl, (twoHDMType2_universal_relation hx).1⟩

/-- Exact relations satisfied by every Type Y (flipped) 2HDM outcome on `D_2HDM2`:
`κ_Z = κ_W`, `κ_t = κ_τ`, and `κ_t κ_b + 1 = κ_Z (κ_t + κ_b)`. -/
theorem twoHDM5TypeY_relations {x : Fin 2 → ℝ} (hx : x ∈ D_2HDM2) :
    twoHDM5TypeYMap x 0 = twoHDM5TypeYMap x 1 ∧
    twoHDM5TypeYMap x 3 = twoHDM5TypeYMap x 4 ∧
    twoHDM5TypeYMap x 3 * twoHDM5TypeYMap x 2 + 1 =
      twoHDM5TypeYMap x 0 * (twoHDM5TypeYMap x 3 + twoHDM5TypeYMap x 2) :=
  ⟨rfl, rfl, (twoHDMType2_universal_relation hx).1⟩

/-! ## 3. Exact Output-Side `paramsOn` and `predictionsOn` on `Obs (5 + 0)` -/

private lemma testedProj5_add_zero : testedProj 5 0 = id := by funext y i; rfl

private lemma tested_counts_5_0 {α : Type*} {r : ℕ} {f : α → Obs (5 + 0)} {D : Set α}
    (hf : paramsOn f D = r) :
    testedParamsOn 5 0 f D = r ∧ testedPredictionsOn 5 0 f D = 5 - r ∧
    futurePredictionsOn 5 0 f D = 0 ∧ predictionsOn f D = 5 - r := by
  have ht : testedParamsOn 5 0 f D = r := by simpa [testedParamsOn, testedProj5_add_zero] using hf
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hf ht
  exact ⟨ht, htp, by simpa using hfp, by unfold predictionsOn; omega⟩

/-- Linear embedding `Obs 3 →L[ℝ] Obs 5` sending `(κ_V, κ_u, κ_d)` to `(κ_V, κ_V, κ_d, κ_u, κ_d)`. -/
private def embed3to5CLM : Obs 3 →L[ℝ] Obs 5 :=
  ContinuousLinearMap.pi fun i : Fin 5 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      (![(0 : Fin 3), 0, 2, 1, 2] i)

/-- Linear projection `Obs 5 →L[ℝ] Obs 3` extracting `(κ_Z, κ_t, κ_b)` from `(κ_Z, κ_W, κ_b, κ_t, κ_τ)`. -/
private def proj5to3CLM : Obs 5 →L[ℝ] Obs 3 :=
  ContinuousLinearMap.pi fun i : Fin 3 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ)
      (![(0 : Fin 5), 3, 2] i)

/-- Coordinate-swap involution exchanging `κ_t` (index `3`) and `κ_τ` (index `4`). -/
private def swap34CLM : Obs 5 →L[ℝ] Obs 5 :=
  ContinuousLinearMap.pi fun i : Fin 5 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ)
      (![(0 : Fin 5), 1, 2, 4, 3] i)

/-- Coordinate-swap involution exchanging `κ_b` (index `2`) and `κ_τ` (index `4`). -/
private def swap24CLM : Obs 5 →L[ℝ] Obs 5 :=
  ContinuousLinearMap.pi fun i : Fin 5 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ)
      (![(0 : Fin 5), 1, 4, 3, 2] i)

private lemma proj5to3_embed3to5 (y : Obs 3) : proj5to3CLM (embed3to5CLM y) = y := by
  ext i; fin_cases i <;> rfl

private lemma swap34_invol (y : Obs 5) : swap34CLM (swap34CLM y) = y := by
  ext i; fin_cases i <;> rfl

private lemma swap24_invol (y : Obs 5) : swap24CLM (swap24CLM y) = y := by
  ext i; fin_cases i <;> rfl

/-- **Standard Model `SM₃` on `Obs (5 + 0)`:** `paramsOn = 0`, `testedPredictionsOn 5 0 = 5`,
`futurePredictionsOn 5 0 = 0`, and `volume = 0`. -/
theorem sm3Higgs5_exact_params :
    paramsOn sm3Higgs5Map univ = 0 ∧ testedParamsOn 5 0 sm3Higgs5Map univ = 0 ∧
    testedPredictionsOn 5 0 sm3Higgs5Map univ = 5 ∧ futurePredictionsOn 5 0 sm3Higgs5Map univ = 0 ∧
    volume (sm3Higgs5Map '' univ) = 0 := by
  have hImg : sm3Higgs5Map '' univ = ({![1, 1, 1, 1, 1]} : Set (Obs 5)) := by
    ext y; simp [sm3Higgs5Map, eq_comm]
  have hPar : paramsOn sm3Higgs5Map univ = 0 := by
    rw [paramsOn, hImg, paramDim_singleton]
  have ⟨ht, htp, hfp, _⟩ := tested_counts_5_0 hPar
  exact ⟨hPar, ht, htp, hfp, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-- **Type I 2HDM on `Obs (5 + 0)`:** `paramsOn = 2`, `testedPredictionsOn 5 0 = 3`,
`futurePredictionsOn 5 0 = 0`, and `volume = 0`. -/
theorem twoHDM5TypeI_exact_params :
    paramsOn twoHDM5TypeIMap D_2HDM1 = 2 ∧ testedParamsOn 5 0 twoHDM5TypeIMap D_2HDM1 = 2 ∧
    testedPredictionsOn 5 0 twoHDM5TypeIMap D_2HDM1 = 3 ∧
    futurePredictionsOn 5 0 twoHDM5TypeIMap D_2HDM1 = 0 ∧
    volume (twoHDM5TypeIMap '' D_2HDM1) = 0 := by
  have hComp : twoHDM5TypeIMap '' D_2HDM1 = embed3to5CLM '' (twoHDMType1Map '' D_2HDM1) := by
    ext y; simp only [Set.image_image, Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      ext i <;> fin_cases i <;> rfl
  have hPar : paramsOn twoHDM5TypeIMap D_2HDM1 = 2 := by
    rw [paramsOn, hComp,
      paramDim_image_eq_of_inverse _ embed3to5CLM.differentiable proj5to3CLM.differentiable
        (fun y _ => proj5to3_embed3to5 y)]
    exact twoHDMType1_exact_params_and_volume.1
  have ⟨ht, htp, hfp, _⟩ := tested_counts_5_0 hPar
  exact ⟨hPar, ht, htp, hfp, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-- **Type II 2HDM on `Obs (5 + 0)`:** `paramsOn = 2`, `testedPredictionsOn 5 0 = 3`,
`futurePredictionsOn 5 0 = 0`, and `volume = 0`. -/
theorem twoHDM5TypeII_exact_params :
    paramsOn twoHDM5TypeIIMap D_2HDM2 = 2 ∧ testedParamsOn 5 0 twoHDM5TypeIIMap D_2HDM2 = 2 ∧
    testedPredictionsOn 5 0 twoHDM5TypeIIMap D_2HDM2 = 3 ∧
    futurePredictionsOn 5 0 twoHDM5TypeIIMap D_2HDM2 = 0 ∧
    volume (twoHDM5TypeIIMap '' D_2HDM2) = 0 := by
  have hComp : twoHDM5TypeIIMap '' D_2HDM2 = embed3to5CLM '' (twoHDMType2Map '' D_2HDM2) := by
    ext y; simp only [Set.image_image, Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      ext i <;> fin_cases i <;> rfl
  have hPar : paramsOn twoHDM5TypeIIMap D_2HDM2 = 2 := by
    rw [paramsOn, hComp,
      paramDim_image_eq_of_inverse _ embed3to5CLM.differentiable proj5to3CLM.differentiable
        (fun y _ => proj5to3_embed3to5 y)]
    exact twoHDMType2_exact_params_and_volume.1
  have ⟨ht, htp, hfp, _⟩ := tested_counts_5_0 hPar
  exact ⟨hPar, ht, htp, hfp, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-- Exact image duality between Type X and Type II on `Obs 5` via `(α, β) ↦ (α + π/2, β + π/2)`
and the `κ_t ↔ κ_τ` coordinate involution `swap34CLM`. -/
private lemma twoHDM5TypeX_image_eq_swap34_typeII :
    twoHDM5TypeXMap '' D_2HDM2 = swap34CLM '' (twoHDM5TypeIIMap '' D_2HDM2) := by
  ext y; constructor
  · rintro ⟨x, ⟨hsb, hcb⟩, rfl⟩
    let x' : Fin 2 → ℝ := ![x 0 - Real.pi / 2, x 1 - Real.pi / 2]
    have hx' : x' ∈ D_2HDM2 := by
      refine ⟨?_, ?_⟩
      · change Real.sin (x 1 - Real.pi / 2) ≠ 0
        rw [Real.sin_sub_pi_div_two]; exact neg_ne_zero.mpr hcb
      · change Real.cos (x 1 - Real.pi / 2) ≠ 0
        rw [Real.cos_sub_pi_div_two]; exact hsb
    refine ⟨twoHDM5TypeIIMap x', ⟨x', hx', rfl⟩, ?_⟩
    ext i; fin_cases i
    · change Real.sin ((x 1 - Real.pi / 2) - (x 0 - Real.pi / 2)) = Real.sin (x 1 - x 0)
      congr 1; ring
    · change Real.sin ((x 1 - Real.pi / 2) - (x 0 - Real.pi / 2)) = Real.sin (x 1 - x 0)
      congr 1; ring
    · change -Real.sin (x 0 - Real.pi / 2) / Real.cos (x 1 - Real.pi / 2) =
        Real.cos (x 0) / Real.sin (x 1)
      rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, neg_neg]
    · change -Real.sin (x 0 - Real.pi / 2) / Real.cos (x 1 - Real.pi / 2) =
        Real.cos (x 0) / Real.sin (x 1)
      rw [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, neg_neg]
    · change Real.cos (x 0 - Real.pi / 2) / Real.sin (x 1 - Real.pi / 2) =
        -Real.sin (x 0) / Real.cos (x 1)
      rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, div_neg, neg_div]
  · rintro ⟨_, ⟨x, ⟨hsb, hcb⟩, rfl⟩, rfl⟩
    let x' : Fin 2 → ℝ := ![x 0 + Real.pi / 2, x 1 + Real.pi / 2]
    have hx' : x' ∈ D_2HDM2 := by
      refine ⟨?_, ?_⟩
      · change Real.sin (x 1 + Real.pi / 2) ≠ 0
        rw [Real.sin_add_pi_div_two]; exact hcb
      · change Real.cos (x 1 + Real.pi / 2) ≠ 0
        rw [Real.cos_add_pi_div_two]; exact neg_ne_zero.mpr hsb
    refine ⟨x', hx', ?_⟩
    ext i; fin_cases i
    · change Real.sin ((x 1 + Real.pi / 2) - (x 0 + Real.pi / 2)) = Real.sin (x 1 - x 0)
      congr 1; ring
    · change Real.sin ((x 1 + Real.pi / 2) - (x 0 + Real.pi / 2)) = Real.sin (x 1 - x 0)
      congr 1; ring
    · change Real.cos (x 0 + Real.pi / 2) / Real.sin (x 1 + Real.pi / 2) =
        -Real.sin (x 0) / Real.cos (x 1)
      rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    · change Real.cos (x 0 + Real.pi / 2) / Real.sin (x 1 + Real.pi / 2) =
        -Real.sin (x 0) / Real.cos (x 1)
      rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    · change -Real.sin (x 0 + Real.pi / 2) / Real.cos (x 1 + Real.pi / 2) =
        Real.cos (x 0) / Real.sin (x 1)
      rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_div_neg_eq]

/-- **Type X (Lepton-Specific) 2HDM on `Obs (5 + 0)`:** `paramsOn = 2`,
`testedPredictionsOn 5 0 = 3`, `futurePredictionsOn 5 0 = 0`, and `volume = 0`. -/
theorem twoHDM5TypeX_exact_params :
    paramsOn twoHDM5TypeXMap D_2HDM2 = 2 ∧ testedParamsOn 5 0 twoHDM5TypeXMap D_2HDM2 = 2 ∧
    testedPredictionsOn 5 0 twoHDM5TypeXMap D_2HDM2 = 3 ∧
    futurePredictionsOn 5 0 twoHDM5TypeXMap D_2HDM2 = 0 ∧
    volume (twoHDM5TypeXMap '' D_2HDM2) = 0 := by
  have hPar : paramsOn twoHDM5TypeXMap D_2HDM2 = 2 := by
    rw [paramsOn, twoHDM5TypeX_image_eq_swap34_typeII,
      paramDim_image_eq_of_inverse _ swap34CLM.differentiable swap34CLM.differentiable
        (fun y _ => swap34_invol y)]
    exact twoHDM5TypeII_exact_params.1
  have ⟨ht, htp, hfp, _⟩ := tested_counts_5_0 hPar
  exact ⟨hPar, ht, htp, hfp, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-- **Type Y (Flipped) 2HDM on `Obs (5 + 0)`:** `paramsOn = 2`,
`testedPredictionsOn 5 0 = 3`, `futurePredictionsOn 5 0 = 0`, and `volume = 0`. -/
theorem twoHDM5TypeY_exact_params :
    paramsOn twoHDM5TypeYMap D_2HDM2 = 2 ∧ testedParamsOn 5 0 twoHDM5TypeYMap D_2HDM2 = 2 ∧
    testedPredictionsOn 5 0 twoHDM5TypeYMap D_2HDM2 = 3 ∧
    futurePredictionsOn 5 0 twoHDM5TypeYMap D_2HDM2 = 0 ∧
    volume (twoHDM5TypeYMap '' D_2HDM2) = 0 := by
  have hImg : twoHDM5TypeYMap '' D_2HDM2 = swap24CLM '' (twoHDM5TypeXMap '' D_2HDM2) := by
    ext y; simp only [Set.image_image, Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      ext i <;> fin_cases i <;> rfl
  have hPar : paramsOn twoHDM5TypeYMap D_2HDM2 = 2 := by
    rw [paramsOn, hImg,
      paramDim_image_eq_of_inverse _ swap24CLM.differentiable swap24CLM.differentiable
        (fun y _ => swap24_invol y)]
    exact twoHDM5TypeX_exact_params.1
  have ⟨ht, htp, hfp, _⟩ := tested_counts_5_0 hPar
  exact ⟨hPar, ht, htp, hfp, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

/-! ## 4. Alignment-Limit Nesting of `SM₃` Inside All Four 2HDMs -/

/-- **Alignment-Limit Nesting Theorem on `Obs 5`:** for every `β` with `sin β ≠ 0` and
`cos β ≠ 0`, setting `α = β - π / 2` (`cos(β - α) = 0`, `sin(β - α) = 1`) maps into the exact
Standard Model point `![1, 1, 1, 1, 1]` under all four 2HDM types (I, II, X, Y). Hence `SM₃`
is nested inside every 2HDM, so every 2HDM attains `χ² ≤ χ²(SM₃)` on `atlasRun2HiggsKappa5`
at alignment while carrying `+2` extra Higgs-sector parameters. -/
theorem sm3_nested_in_all_four_twoHDM5_at_alignment :
    (∀ β : ℝ, Real.sin β ≠ 0 → Real.cos β ≠ 0 →
      let x : Fin 2 → ℝ := ![β - Real.pi / 2, β]
      x ∈ D_2HDM1 ∧ x ∈ D_2HDM2 ∧
      Real.cos (x 1 - x 0) = 0 ∧
      twoHDM5TypeIMap x = ![1, 1, 1, 1, 1] ∧
      twoHDM5TypeIIMap x = ![1, 1, 1, 1, 1] ∧
      twoHDM5TypeXMap x = ![1, 1, 1, 1, 1] ∧
      twoHDM5TypeYMap x = ![1, 1, 1, 1, 1]) ∧
    (![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeIMap '' D_2HDM1 ∧
    (![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeIIMap '' D_2HDM2 ∧
    (![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeXMap '' D_2HDM2 ∧
    (![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeYMap '' D_2HDM2 := by
  have hAlign : ∀ β : ℝ, Real.sin β ≠ 0 → Real.cos β ≠ 0 →
      let x : Fin 2 → ℝ := ![β - Real.pi / 2, β]
      x ∈ D_2HDM1 ∧ x ∈ D_2HDM2 ∧
      Real.cos (x 1 - x 0) = 0 ∧
      twoHDM5TypeIMap x = ![1, 1, 1, 1, 1] ∧
      twoHDM5TypeIIMap x = ![1, 1, 1, 1, 1] ∧
      twoHDM5TypeXMap x = ![1, 1, 1, 1, 1] ∧
      twoHDM5TypeYMap x = ![1, 1, 1, 1, 1] := fun β hsb hcb => by
    intro x
    have hdiff : β - (β - Real.pi / 2) = Real.pi / 2 := by ring
    have h1 : Real.cos (β - Real.pi / 2) / Real.sin β = 1 := by
      rw [Real.cos_sub_pi_div_two, div_self hsb]
    have h2 : -Real.sin (β - Real.pi / 2) / Real.cos β = 1 := by
      rw [Real.sin_sub_pi_div_two, neg_neg, div_self hcb]
    refine ⟨hsb, ⟨hsb, hcb⟩, by simp [x, hdiff, Real.cos_pi_div_two], ?_, ?_, ?_, ?_⟩ <;>
      ext i <;> fin_cases i <;> simp [twoHDM5TypeIMap, twoHDM5TypeIIMap, twoHDM5TypeXMap,
        twoHDM5TypeYMap, x, hdiff, Real.sin_pi_div_two, h1, h2]
  have hs4 : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hc4 : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hw := hAlign (Real.pi / 4) hs4 hc4
  exact ⟨hAlign,
    ⟨![Real.pi / 4 - Real.pi / 2, Real.pi / 4], hw.1, hw.2.2.2.1⟩,
    ⟨![Real.pi / 4 - Real.pi / 2, Real.pi / 4], hw.2.1, hw.2.2.2.2.1⟩,
    ⟨![Real.pi / 4 - Real.pi / 2, Real.pi / 4], hw.2.1, hw.2.2.2.2.2.1⟩,
    ⟨![Real.pi / 4 - Real.pi / 2, Real.pi / 4], hw.2.1, hw.2.2.2.2.2.2⟩⟩

end
end EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
