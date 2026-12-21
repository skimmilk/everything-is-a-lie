/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Foundations.Translators.PredictivityCompiler
import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Data.NeutrinoOscillation
import EverythingIsALie.Data.ExperimentalBenchmarks
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# General Coupled Multi-Sector Predictivity Compiler and Versioned Dataset Bridge

Extends independent-sector composition (`PredictivityCompiler.lean`) to coupled multi-sector
theories sharing arbitrary parameters across sectors, anchored to `Parameter.lean`,
`ParameterBridge.lean`, and `EverythingIsALie/Data/`:
1. **Shared-Dial Coupled Composition (`coupledMap`):** ceiling `paramsOn ≤ s + d₁ + d₂`,
   measure-zero prediction bound, strict coupling advantage (`s`-dial reduction + `s = 1` witness),
   and tested-fixes-shared-dial future prediction gain (`m_f - d₂ ≤ futurePredictionsOn`).
2. **Block-Bordered Jacobian Rank Theorem (`coupledJac`):** `rank ≤ s + rank B + rank D`,
   `rank ≤ rank (fromCols A B) + rank (fromCols C D)`, zero-coupling additivity, strict rank drop
   for `s = 1` (plus pure-shared corollary and private-dial absorption counterexample).
3. **Versioned Experimental-Data Coupled Compiler (`CoupledModelReport`, `compileCoupledReport_sound`):**
   pure-data report (zero `Prop` fields) with compatibility predicates anchored to `pactlb2025`,
   `litebirdCMB`, `cmbs4CMB`, `InPDG2024MeasuredGaugeBox`, `particlePrecision2025`, and
   `ClearsNuFIT60IC24DESIDR2Phys`, certified across an illustrative shared-scale PQ–inflation toy
   (`s = 1`), minimal `SU(5)` + proton decay (`s = 2`, PDG 2024 falsified), and a decoupled
   baseline (`s = 0`).
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix
namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 1. General Shared-Dial Coupled Multi-Sector Composition -/

def sharedProjL (s d₁ d₂ : ℕ) : (Fin (s + d₁ + d₂) → ℝ) →L[ℝ] (Fin s → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i.1, by omega⟩
def priv1ProjL (s d₁ d₂ : ℕ) : (Fin (s + d₁ + d₂) → ℝ) →L[ℝ] (Fin d₁ → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨s + i.1, by omega⟩
def priv2ProjL (s d₁ d₂ : ℕ) : (Fin (s + d₁ + d₂) → ℝ) →L[ℝ] (Fin d₂ → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨s + d₁ + i.1, by omega⟩
def joinParams3L (s d₁ d₂ : ℕ) : (Fin s → ℝ) × (Fin d₁ → ℝ) × (Fin d₂ → ℝ) →L[ℝ] (Fin (s + d₁ + d₂) → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin (s + d₁ + d₂) =>
    if h₁ : k.1 < s then (ContinuousLinearMap.proj ⟨k.1, h₁⟩).comp (ContinuousLinearMap.fst ℝ _ _)
    else if h₂ : k.1 < s + d₁ then (ContinuousLinearMap.proj ⟨k.1 - s, by omega⟩).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    else (ContinuousLinearMap.proj ⟨k.1 - (s + d₁), by omega⟩).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

theorem sharedProjL_joinParams3L (s d₁ d₂ : ℕ) (u : Fin s → ℝ) (v : Fin d₁ → ℝ) (w : Fin d₂ → ℝ) :
    sharedProjL s d₁ d₂ (joinParams3L s d₁ d₂ (u, v, w)) = u := by funext i; simp [sharedProjL, joinParams3L, i.isLt]
theorem priv1ProjL_joinParams3L (s d₁ d₂ : ℕ) (u : Fin s → ℝ) (v : Fin d₁ → ℝ) (w : Fin d₂ → ℝ) :
    priv1ProjL s d₁ d₂ (joinParams3L s d₁ d₂ (u, v, w)) = v := by
  funext i; simp [priv1ProjL, joinParams3L, show ¬ s + i.1 < s by omega, show s + i.1 < s + d₁ by omega]
theorem priv2ProjL_joinParams3L (s d₁ d₂ : ℕ) (u : Fin s → ℝ) (v : Fin d₁ → ℝ) (w : Fin d₂ → ℝ) :
    priv2ProjL s d₁ d₂ (joinParams3L s d₁ d₂ (u, v, w)) = w := by
  funext i; simp [priv2ProjL, joinParams3L, show ¬ s + d₁ + i.1 < s by omega, show ¬ s + d₁ + i.1 < s + d₁ by omega]

/-- General coupled multi-sector map with `s` shared dials and `d₁, d₂` private dials. -/
def coupledMap {s d₁ d₂ m₁ m₂ : ℕ} (F₁ : (Fin s → ℝ) → (Fin d₁ → ℝ) → Obs m₁)
    (F₂ : (Fin s → ℝ) → (Fin d₂ → ℝ) → Obs m₂) (z : Fin (s + d₁ + d₂) → ℝ) : Obs (m₁ + m₂) :=
  joinObsL m₁ m₂ (F₁ (sharedProjL s d₁ d₂ z) (priv1ProjL s d₁ d₂ z), F₂ (sharedProjL s d₁ d₂ z) (priv2ProjL s d₁ d₂ z))

theorem testedProj_coupledMap {s d₁ d₂ m₁ m₂ : ℕ} (F₁ : (Fin s → ℝ) → (Fin d₁ → ℝ) → Obs m₁)
    (F₂ : (Fin s → ℝ) → (Fin d₂ → ℝ) → Obs m₂) (z : Fin (s + d₁ + d₂) → ℝ) :
    testedProj m₁ m₂ (coupledMap F₁ F₂ z) = F₁ (sharedProjL s d₁ d₂ z) (priv1ProjL s d₁ d₂ z) := by
  funext i; simp [testedProj, coupledMap, joinObsL, i.isLt]
theorem futureProj_coupledMap {s d₁ d₂ m₁ m₂ : ℕ} (F₁ : (Fin s → ℝ) → (Fin d₁ → ℝ) → Obs m₁)
    (F₂ : (Fin s → ℝ) → (Fin d₂ → ℝ) → Obs m₂) (z : Fin (s + d₁ + d₂) → ℝ) :
    futureProj m₁ m₂ (coupledMap F₁ F₂ z) = F₂ (sharedProjL s d₁ d₂ z) (priv2ProjL s d₁ d₂ z) := by
  funext j; simp [futureProj, coupledMap, joinObsL, show ¬ m₁ + j.1 < m₁ by omega]

private lemma paramDim_uncurry_le {a b m : ℕ} {F : (Fin a → ℝ) → (Fin b → ℝ) → Obs m}
    {D₀ : Set ((Fin a → ℝ) × (Fin b → ℝ))} (hF : DifferentiableOn ℝ (Function.uncurry F) D₀) :
    paramDim (Function.uncurry F '' D₀) ≤ a + b := by
  refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => splitObsL a b ⁻¹' D₀,
    fun _ w => Function.uncurry F (splitObsL a b w), fun _ => hF.comp (splitObsL a b).differentiableOn (mapsTo_preimage _ _), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact mem_iUnion.2 ⟨(), joinObsL a b p, by show splitObsL a b (joinObsL a b p) ∈ D₀; rw [splitObsL_joinObsL]; exact hp, by dsimp only; rw [splitObsL_joinObsL]⟩

section CoupledBounds
variable {s d₁ d₂ m₁ m₂ : ℕ} {F₁ : (Fin s → ℝ) → (Fin d₁ → ℝ) → Obs m₁} {F₂ : (Fin s → ℝ) → (Fin d₂ → ℝ) → Obs m₂}
variable {D₁ : Set ((Fin s → ℝ) × (Fin d₁ → ℝ))} {D₂ : Set ((Fin s → ℝ) × (Fin d₂ → ℝ))} {D : Set (Fin (s + d₁ + d₂) → ℝ)}
variable (hF₁ : DifferentiableOn ℝ (Function.uncurry F₁) D₁) (hF₂ : DifferentiableOn ℝ (Function.uncurry F₂) D₂)
variable (hD₁ : ∀ z ∈ D, (sharedProjL s d₁ d₂ z, priv1ProjL s d₁ d₂ z) ∈ D₁) (hD₂ : ∀ z ∈ D, (sharedProjL s d₁ d₂ z, priv2ProjL s d₁ d₂ z) ∈ D₂)
include hF₁ hF₂ hD₁ hD₂

theorem coupledMap_differentiableOn : DifferentiableOn ℝ (coupledMap F₁ F₂) D :=
  (joinObsL m₁ m₂).differentiable.comp_differentiableOn
    ((hF₁.comp ((sharedProjL s d₁ d₂).prod (priv1ProjL s d₁ d₂)).differentiableOn fun z hz => hD₁ z hz).prodMk
      (hF₂.comp ((sharedProjL s d₁ d₂).prod (priv2ProjL s d₁ d₂)).differentiableOn fun z hz => hD₂ z hz))

/-- **Shared-Dial Parameter Ceiling:** `paramsOn (coupledMap F₁ F₂) D ≤ s + d₁ + d₂`. -/
theorem coupledMap_paramsOn_le : paramsOn (coupledMap F₁ F₂) D ≤ s + d₁ + d₂ :=
  paramsOn_le_of_factorOn (coupledMap F₁ F₂) (coupledMap_differentiableOn hF₁ hF₂ hD₁ hD₂) id fun _ hz => hz

theorem coupledMap_predictionsOn_ge_and_volume_zero (hlt : s + d₁ + d₂ < m₁ + m₂) :
    (m₁ + m₂) - (s + d₁ + d₂) ≤ predictionsOn (coupledMap F₁ F₂) D ∧ volume (coupledMap F₁ F₂ '' D) = 0 := by
  have hpar := coupledMap_paramsOn_le hF₁ hF₂ hD₁ hD₂
  have hpred : (m₁ + m₂) - (s + d₁ + d₂) ≤ predictionsOn (coupledMap F₁ F₂) D := by unfold predictionsOn; omega
  exact ⟨hpred, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩

/-- **Shared-Dial Parameter Reduction vs. Independent Product:** exact `s`-parameter savings. -/
theorem coupledMap_shared_dial_reduction :
    (s + d₁) + (s + d₂) - (s + d₁ + d₂) = s ∧
      coupledMap F₁ F₂ '' D ⊆ prodObs (Function.uncurry F₁ '' D₁) (Function.uncurry F₂ '' D₂) ∧
      paramsOn (coupledMap F₁ F₂) D ≤ s + d₁ + d₂ ∧
      paramsOn id (prodObs (Function.uncurry F₁ '' D₁) (Function.uncurry F₂ '' D₂)) ≤ (s + d₁) + (s + d₂) := by
  refine ⟨by omega, ?_, coupledMap_paramsOn_le hF₁ hF₂ hD₁ hD₂, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; change splitObsL m₁ m₂ (coupledMap F₁ F₂ z) ∈ _ ×ˢ _
    simp only [coupledMap, splitObsL_joinObsL]; exact ⟨⟨(_, _), hD₁ z hz, rfl⟩, ⟨(_, _), hD₂ z hz, rfl⟩⟩
  · simpa [paramsOn] using (paramDim_prodObs_le _ _).trans (Nat.add_le_add (paramDim_uncurry_le hF₁) (paramDim_uncurry_le hF₂))

/-- **Tested-Fixes-Shared-Dial Future Prediction Gain:** `testedParamsOn ≤ s + d₁` and
`m₂ - (s + d₂) ≤ futurePredictionsOn`; when `testedParamsOn = s + d₁`, `m₂ - d₂ ≤ futurePredictionsOn`. -/
theorem coupledMap_tested_fixes_shared_dial_gain :
    testedParamsOn m₁ m₂ (coupledMap F₁ F₂) D ≤ s + d₁ ∧ m₂ - (s + d₂) ≤ futurePredictionsOn m₁ m₂ (coupledMap F₁ F₂) D ∧
      (testedParamsOn m₁ m₂ (coupledMap F₁ F₂) D = s + d₁ → m₂ - d₂ ≤ futurePredictionsOn m₁ m₂ (coupledMap F₁ F₂) D) := by
  have hTLe : testedParamsOn m₁ m₂ (coupledMap F₁ F₂) D ≤ s + d₁ :=
    (paramDim_mono (by rintro _ ⟨z, hz, rfl⟩; exact ⟨(_, _), hD₁ z hz, (testedProj_coupledMap F₁ F₂ z).symm⟩)).trans (paramDim_uncurry_le hF₁)
  have hProdSub : coupledMap F₁ F₂ '' D ⊆ prodObs ((testedProj m₁ m₂ ∘ coupledMap F₁ F₂) '' D) (Function.uncurry F₂ '' D₂) := by
    rintro _ ⟨z, hz, rfl⟩; change splitObsL m₁ m₂ (coupledMap F₁ F₂ z) ∈ _ ×ˢ _
    simp only [coupledMap, splitObsL_joinObsL]; exact ⟨⟨z, hz, testedProj_coupledMap F₁ F₂ z⟩, ⟨(_, _), hD₂ z hz, rfl⟩⟩
  have hParAdd : paramsOn (coupledMap F₁ F₂) D ≤ testedParamsOn m₁ m₂ (coupledMap F₁ F₂) D + (s + d₂) :=
    (paramDim_mono hProdSub).trans ((paramDim_prodObs_le _ _).trans (Nat.add_le_add_left (paramDim_uncurry_le hF₂) _))
  have hParLe := coupledMap_paramsOn_le hF₁ hF₂ hD₁ hD₂; have hTL := testedParamsOn_le_paramsOn m₁ m₂ (coupledMap F₁ F₂) D
  have hTm : testedParamsOn m₁ m₂ (coupledMap F₁ F₂) D ≤ m₁ := paramDim_le _; have hTotLe : paramsOn (coupledMap F₁ F₂) D ≤ m₁ + m₂ := paramDim_le _
  refine ⟨hTLe, ?_, fun hPin => ?_⟩ <;> (unfold futurePredictionsOn testedPredictionsOn predictionsOn testedParamsOn at *; omega)

theorem coupledMap_future_gain_of_tested_proj_nhds
    (hNhds : HasProjNhds ((testedProj m₁ m₂ ∘ coupledMap F₁ F₂) '' D) (s + d₁)) :
    testedParamsOn m₁ m₂ (coupledMap F₁ F₂) D = s + d₁ ∧ m₂ - d₂ ≤ futurePredictionsOn m₁ m₂ (coupledMap F₁ F₂) D := by
  have ⟨hTLe, _, hGain⟩ := coupledMap_tested_fixes_shared_dial_gain hF₁ hF₂ hD₁ hD₂
  have hEq := le_antisymm hTLe hNhds.le_paramDim; exact ⟨hEq, hGain hEq⟩

end CoupledBounds

/-- **Strict Coupling Advantage Witness (`s = 1`):** independent product has `predictionsOn = 0`
and positive volume, whereas coupling through one shared dial gives `predictionsOn = 1` and volume `0`. -/
theorem strict_coupling_advantage_witness :
    let F₁ : (Fin 1 → ℝ) → (Fin 0 → ℝ) → Obs 1 := fun p _ => p; let F₂ : (Fin 1 → ℝ) → (Fin 0 → ℝ) → Obs 1 := fun p _ => p
    let S_ind := prodObs (range (Function.uncurry F₁)) (range (Function.uncurry F₂))
    ((1 + 0) + (1 + 0) - (1 + 0 + 0) = 1) ∧ (paramsOn id S_ind = 2 ∧ predictionsOn id S_ind = 0 ∧ volume S_ind ≠ 0) ∧
      (paramsOn (coupledMap F₁ F₂) univ = 1 ∧ 1 ≤ predictionsOn (coupledMap F₁ F₂) univ ∧
        predictionsOn (coupledMap F₁ F₂) univ = 1 ∧ volume (coupledMap F₁ F₂ '' univ) = 0) := by
  intro F₁ F₂ S_ind
  have hIndUniv : S_ind = univ := eq_univ_of_forall fun y =>
    ⟨⟨((splitObsL 1 1 y).1, fun i => Fin.elim0 i), rfl⟩, ⟨((splitObsL 1 1 y).2, fun i => Fin.elim0 i), rfl⟩⟩
  have hIndPar : paramsOn id S_ind = 2 := by unfold paramsOn; rw [image_id, hIndUniv]; exact paramDim_univ
  have hIndVol : volume S_ind ≠ 0 := by rw [hIndUniv]; exact (Measure.measure_pos_of_mem_nhds (μ := volume) (x := 0) univ_mem).ne'
  have hDiffF : DifferentiableOn ℝ (Function.uncurry F₁) univ := (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 0 → ℝ)).differentiableOn
  have hUp : paramsOn (coupledMap F₁ F₂) univ ≤ 1 := coupledMap_paramsOn_le hDiffF hDiffF (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  have hLow : 1 ≤ paramsOn (coupledMap F₁ F₂) univ := by
    have hEq : (testedProj 1 1 ∘ coupledMap F₁ F₂) '' univ = univ := eq_univ_of_forall fun y =>
      ⟨joinParams3L 1 0 0 (y, fun i => Fin.elim0 i, fun i => Fin.elim0 i), mem_univ _,
        by rw [Function.comp_apply, testedProj_coupledMap, sharedProjL_joinParams3L]⟩
    exact (by unfold testedParamsOn paramsOn; rw [hEq, paramDim_univ] : 1 = testedParamsOn 1 1 (coupledMap F₁ F₂) univ).trans_le
      (testedParamsOn_le_paramsOn 1 1 _ _)
  have hCPar : paramsOn (coupledMap F₁ F₂) univ = 1 := by omega
  have hCPred : predictionsOn (coupledMap F₁ F₂) univ = 1 := by unfold predictionsOn; omega
  exact ⟨rfl, ⟨hIndPar, by unfold predictionsOn; omega, hIndVol⟩, ⟨hCPar, by omega, hCPred, volume_image_eq_zero_of_predictionsOn_pos (by omega)⟩⟩

/-! ## 2. General Block-Bordered Jacobian Rank Theorem -/

/-- Horizontal block concatenation `[M, N]` of shape `m × (p + q)`. -/
def fromCols {m p q : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin m) (Fin q) ℝ) : Matrix (Fin m) (Fin (p + q)) ℝ :=
  Matrix.of fun i j => if h : j.1 < p then M i ⟨j.1, h⟩ else N i ⟨j.1 - p, by omega⟩

/-- Block-bordered coupled Jacobian `[[A, B, 0], [C, 0, D]]` of shape `(m₁ + m₂) × (s + d₁ + d₂)`. -/
def coupledJac {m₁ m₂ s d₁ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin s) ℝ) (B : Matrix (Fin m₁) (Fin d₁) ℝ)
    (C : Matrix (Fin m₂) (Fin s) ℝ) (D : Matrix (Fin m₂) (Fin d₂) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin (s + d₁ + d₂)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.1 < m₁ then
      if hj₁ : j.1 < s then A ⟨i.1, hi⟩ ⟨j.1, hj₁⟩ else if hj₂ : j.1 < s + d₁ then B ⟨i.1, hi⟩ ⟨j.1 - s, by omega⟩ else 0
    else
      if hj₁ : j.1 < s then C ⟨i.1 - m₁, by omega⟩ ⟨j.1, hj₁⟩ else if hj₂ : j.1 < s + d₁ then 0 else D ⟨i.1 - m₁, by omega⟩ ⟨j.1 - (s + d₁), by omega⟩

private def embTopL (m₁ m₂ : ℕ) : (Fin m₁ → ℝ) →ₗ[ℝ] (Fin (m₁ + m₂) → ℝ) :=
  ((joinObsL m₁ m₂).comp ((ContinuousLinearMap.id ℝ (Obs m₁)).prod 0)).toLinearMap
private def embBotL (m₁ m₂ : ℕ) : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin (m₁ + m₂) → ℝ) :=
  ((joinObsL m₁ m₂).comp ((0 : Obs m₂ →L[ℝ] Obs m₁).prod (ContinuousLinearMap.id ℝ (Obs m₂)))).toLinearMap
private lemma embTopL_inj (m₁ m₂ : ℕ) : Function.Injective (embTopL m₁ m₂) := fun _ _ h => by
  simpa [embTopL, splitObsL_joinObsL] using congrArg (fun y => (splitObsL m₁ m₂ y).1) h
private lemma embBotL_inj (m₁ m₂ : ℕ) : Function.Injective (embBotL m₁ m₂) := fun _ _ h => by
  simpa [embBotL, splitObsL_joinObsL] using congrArg (fun y => (splitObsL m₁ m₂ y).2) h
private lemma finrank_sup_le {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (U V : Submodule ℝ E) :
    Module.finrank ℝ (U ⊔ V : Submodule ℝ E) ≤ Module.finrank ℝ U + Module.finrank ℝ V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V; omega
private lemma finrank_map_of_inj {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (U : Submodule ℝ E) :
    Module.finrank ℝ (U.map f) = Module.finrank ℝ U := (Submodule.equivMapOfInjective f hf U).finrank_eq.symm
private lemma disjoint_embTopL_embBotL (m₁ m₂ : ℕ) (U : Submodule ℝ (Fin m₁ → ℝ)) (V : Submodule ℝ (Fin m₂ → ℝ)) :
    Disjoint (U.map (embTopL m₁ m₂)) (V.map (embBotL m₁ m₂)) := by
  rw [Submodule.disjoint_def]; rintro x ⟨u, _, rfl⟩ ⟨v, _, hv⟩
  have h1 : (0 : Fin m₁ → ℝ) = u := by simpa [embTopL, embBotL, splitObsL_joinObsL] using congrArg (fun y => (splitObsL m₁ m₂ y).1) hv
  subst h1; exact map_zero (embTopL m₁ m₂)

private lemma fromCols_mulVec {m p q : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (N : Matrix (Fin m) (Fin q) ℝ) (z : Fin (p + q) → ℝ) :
    fromCols M N *ᵥ z = M *ᵥ (splitObsL p q z).1 + N *ᵥ (splitObsL p q z).2 := by
  funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, splitObsL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by simp [fromCols, k.isLt])
    (Finset.sum_congr rfl fun k _ => by simp [fromCols, show ¬ p + k.1 < p by omega])

private lemma coupledJac_mulVec {m₁ m₂ s d₁ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin s) ℝ) (B : Matrix (Fin m₁) (Fin d₁) ℝ)
    (C : Matrix (Fin m₂) (Fin s) ℝ) (D : Matrix (Fin m₂) (Fin d₂) ℝ) (z : Fin (s + d₁ + d₂) → ℝ) :
    coupledJac A B C D *ᵥ z =
      joinObsL m₁ m₂ (A *ᵥ sharedProjL s d₁ d₂ z + B *ᵥ priv1ProjL s d₁ d₂ z, C *ᵥ sharedProjL s d₁ d₂ z + D *ᵥ priv2ProjL s d₁ d₂ z) := by
  funext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  by_cases hi : i.1 < m₁
  · have hR : joinObsL m₁ m₂ (A *ᵥ sharedProjL s d₁ d₂ z + B *ᵥ priv1ProjL s d₁ d₂ z, C *ᵥ sharedProjL s d₁ d₂ z + D *ᵥ priv2ProjL s d₁ d₂ z) i =
        (∑ k : Fin s, A ⟨i.1, hi⟩ k * z ⟨k.1, by omega⟩) + (∑ k : Fin d₁, B ⟨i.1, hi⟩ k * z ⟨s + k.1, by omega⟩) := by simp [joinObsL, hi, Matrix.mulVec, dotProduct, sharedProjL, priv1ProjL]
    have h1 : ∑ k : Fin s, coupledJac A B C D i (Fin.castAdd d₂ (Fin.castAdd d₁ k)) * z (Fin.castAdd d₂ (Fin.castAdd d₁ k)) = ∑ k : Fin s, A ⟨i.1, hi⟩ k * z ⟨k.1, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by simp only [coupledJac, Matrix.of_apply, hi, show (Fin.castAdd d₂ (Fin.castAdd d₁ k)).1 < s from k.isLt, ↓reduceDIte]; rfl
    have h2 : ∑ k : Fin d₁, coupledJac A B C D i (Fin.castAdd d₂ (Fin.natAdd s k)) * z (Fin.castAdd d₂ (Fin.natAdd s k)) = ∑ k : Fin d₁, B ⟨i.1, hi⟩ k * z ⟨s + k.1, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        simp only [coupledJac, Matrix.of_apply, hi, show ¬ (Fin.castAdd d₂ (Fin.natAdd s k)).1 < s by simp, show (Fin.castAdd d₂ (Fin.natAdd s k)).1 < s + d₁ by simp, ↓reduceDIte]
        congr 2; exact Fin.ext (by simp)
    have h3 : ∑ k : Fin d₂, coupledJac A B C D i (Fin.natAdd (s + d₁) k) * z (Fin.natAdd (s + d₁) k) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp only [coupledJac, Matrix.of_apply, hi, show ¬ (Fin.natAdd (s + d₁) k).1 < s by simp; omega, show ¬ (Fin.natAdd (s + d₁) k).1 < s + d₁ by simp, ↓reduceDIte, zero_mul]
    rw [hR, h1, h2, h3, add_zero]
  · have hR : joinObsL m₁ m₂ (A *ᵥ sharedProjL s d₁ d₂ z + B *ᵥ priv1ProjL s d₁ d₂ z, C *ᵥ sharedProjL s d₁ d₂ z + D *ᵥ priv2ProjL s d₁ d₂ z) i =
        (∑ k : Fin s, C ⟨i.1 - m₁, by omega⟩ k * z ⟨k.1, by omega⟩) + (∑ k : Fin d₂, D ⟨i.1 - m₁, by omega⟩ k * z ⟨s + d₁ + k.1, by omega⟩) := by simp [joinObsL, hi, Matrix.mulVec, dotProduct, sharedProjL, priv2ProjL]
    have h1 : ∑ k : Fin s, coupledJac A B C D i (Fin.castAdd d₂ (Fin.castAdd d₁ k)) * z (Fin.castAdd d₂ (Fin.castAdd d₁ k)) = ∑ k : Fin s, C ⟨i.1 - m₁, by omega⟩ k * z ⟨k.1, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by simp only [coupledJac, Matrix.of_apply, hi, show (Fin.castAdd d₂ (Fin.castAdd d₁ k)).1 < s from k.isLt, ↓reduceDIte]; rfl
    have h2 : ∑ k : Fin d₁, coupledJac A B C D i (Fin.castAdd d₂ (Fin.natAdd s k)) * z (Fin.castAdd d₂ (Fin.natAdd s k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp only [coupledJac, Matrix.of_apply, hi, show ¬ (Fin.castAdd d₂ (Fin.natAdd s k)).1 < s by simp, show (Fin.castAdd d₂ (Fin.natAdd s k)).1 < s + d₁ by simp, ↓reduceDIte, zero_mul]
    have h3 : ∑ k : Fin d₂, coupledJac A B C D i (Fin.natAdd (s + d₁) k) * z (Fin.natAdd (s + d₁) k) = ∑ k : Fin d₂, D ⟨i.1 - m₁, by omega⟩ k * z ⟨s + d₁ + k.1, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        simp only [coupledJac, Matrix.of_apply, hi, show ¬ (Fin.natAdd (s + d₁) k).1 < s by simp; omega, show ¬ (Fin.natAdd (s + d₁) k).1 < s + d₁ by simp, ↓reduceDIte]
        congr 2; exact Fin.ext (by simp)
    rw [hR, h1, h2, h3, add_zero]

/-- **Block-Bordered Jacobian Shared-Dial Rank Bound:** `rank [[A, B, 0], [C, 0, D]] ≤ s + rank B + rank D`. -/
theorem coupledJac_rank_le_shared_add {m₁ m₂ s d₁ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin s) ℝ) (B : Matrix (Fin m₁) (Fin d₁) ℝ)
    (C : Matrix (Fin m₂) (Fin s) ℝ) (D : Matrix (Fin m₂) (Fin d₂) ℝ) :
    Matrix.rank (coupledJac A B C D) ≤ s + Matrix.rank B + Matrix.rank D := by
  let L_s : (Fin s → ℝ) →ₗ[ℝ] (Fin (m₁ + m₂) → ℝ) := (joinObsL m₁ m₂).toLinearMap ∘ₗ (A.mulVecLin.prod C.mulVecLin)
  let U : Submodule ℝ (Fin (m₁ + m₂) → ℝ) := LinearMap.range L_s ⊔ (LinearMap.range B.mulVecLin).map (embTopL m₁ m₂)
  let V : Submodule ℝ (Fin (m₁ + m₂) → ℝ) := (LinearMap.range D.mulVecLin).map (embBotL m₁ m₂)
  have hSub : LinearMap.range (coupledJac A B C D).mulVecLin ≤ U ⊔ V := by
    rintro _ ⟨z, rfl⟩
    have hEq : coupledJac A B C D *ᵥ z =
        L_s (sharedProjL s d₁ d₂ z) + embTopL m₁ m₂ (B *ᵥ priv1ProjL s d₁ d₂ z) + embBotL m₁ m₂ (D *ᵥ priv2ProjL s d₁ d₂ z) := by
      rw [coupledJac_mulVec]; change joinObsL m₁ m₂ _ = joinObsL m₁ m₂ (A *ᵥ _, C *ᵥ _) + joinObsL m₁ m₂ (B *ᵥ _, 0) + joinObsL m₁ m₂ (0, D *ᵥ _)
      rw [← map_add, ← map_add]; congr 1; ext <;> simp
    rw [Matrix.mulVecLin_apply, hEq]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨sharedProjL s d₁ d₂ z, rfl⟩ ⟨_, ⟨_, rfl⟩, rfl⟩) ⟨_, ⟨_, rfl⟩, rfl⟩
  have hLs : Module.finrank ℝ (LinearMap.range L_s) ≤ s := by simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le L_s
  exact (Submodule.finrank_mono hSub).trans <| (finrank_sup_le U V).trans <| (Nat.add_le_add_right (finrank_sup_le _ _) _).trans <|
    Nat.add_le_add (Nat.add_le_add hLs (Submodule.finrank_map_le _ _)) (Submodule.finrank_map_le _ _)

/-- **Block-Bordered Jacobian Sector-Sum Bound:** `rank [[A, B, 0], [C, 0, D]] ≤ rank (fromCols A B) + rank (fromCols C D)`. -/
theorem coupledJac_rank_le_sectors {m₁ m₂ s d₁ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin s) ℝ) (B : Matrix (Fin m₁) (Fin d₁) ℝ)
    (C : Matrix (Fin m₂) (Fin s) ℝ) (D : Matrix (Fin m₂) (Fin d₂) ℝ) :
    Matrix.rank (coupledJac A B C D) ≤ Matrix.rank (fromCols A B) + Matrix.rank (fromCols C D) := by
  let U : Submodule ℝ (Fin (m₁ + m₂) → ℝ) := (LinearMap.range (fromCols A B).mulVecLin).map (embTopL m₁ m₂)
  let V : Submodule ℝ (Fin (m₁ + m₂) → ℝ) := (LinearMap.range (fromCols C D).mulVecLin).map (embBotL m₁ m₂)
  have hSub : LinearMap.range (coupledJac A B C D).mulVecLin ≤ U ⊔ V := by
    rintro _ ⟨z, rfl⟩
    have hEq : coupledJac A B C D *ᵥ z =
        embTopL m₁ m₂ (fromCols A B *ᵥ joinObsL s d₁ (sharedProjL s d₁ d₂ z, priv1ProjL s d₁ d₂ z)) +
        embBotL m₁ m₂ (fromCols C D *ᵥ joinObsL s d₂ (sharedProjL s d₁ d₂ z, priv2ProjL s d₁ d₂ z)) := by
      rw [coupledJac_mulVec, fromCols_mulVec, fromCols_mulVec, splitObsL_joinObsL, splitObsL_joinObsL]
      change joinObsL m₁ m₂ _ = joinObsL m₁ m₂ (_, 0) + joinObsL m₁ m₂ (0, _); rw [← map_add]; congr 1; ext <;> simp
    rw [Matrix.mulVecLin_apply, hEq]; exact Submodule.add_mem_sup ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono hSub).trans <| (finrank_sup_le U V).trans <| Nat.add_le_add (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _)

/-- **Exact Rank Additivity under Zero Coupling (`A = 0, C = 0`):** `rank [[0, B, 0], [0, 0, D]] = rank B + rank D`. -/
theorem coupledJac_rank_zero_coupling {m₁ m₂ s d₁ d₂ : ℕ} (B : Matrix (Fin m₁) (Fin d₁) ℝ) (D : Matrix (Fin m₂) (Fin d₂) ℝ) :
    Matrix.rank (coupledJac (0 : Matrix (Fin m₁) (Fin s) ℝ) B (0 : Matrix (Fin m₂) (Fin s) ℝ) D) = Matrix.rank B + Matrix.rank D := by
  have hRange : LinearMap.range (coupledJac (0 : Matrix (Fin m₁) (Fin s) ℝ) B (0 : Matrix (Fin m₂) (Fin s) ℝ) D).mulVecLin =
      (LinearMap.range B.mulVecLin).map (embTopL m₁ m₂) ⊔ (LinearMap.range D.mulVecLin).map (embBotL m₁ m₂) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      have hEq : coupledJac (0 : Matrix (Fin m₁) (Fin s) ℝ) B (0 : Matrix (Fin m₂) (Fin s) ℝ) D *ᵥ z =
          embTopL m₁ m₂ (B *ᵥ priv1ProjL s d₁ d₂ z) + embBotL m₁ m₂ (D *ᵥ priv2ProjL s d₁ d₂ z) := by
        rw [coupledJac_mulVec]; change joinObsL m₁ m₂ _ = joinObsL m₁ m₂ (_, 0) + joinObsL m₁ m₂ (0, _); rw [← map_add]; congr 1; ext <;> simp
      rw [Matrix.mulVecLin_apply, hEq]; exact Submodule.add_mem_sup ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨joinParams3L s d₁ d₂ (0, v, 0), by rw [Matrix.mulVecLin_apply, coupledJac_mulVec, priv1ProjL_joinParams3L, priv2ProjL_joinParams3L]; simp [embTopL]⟩
      · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨joinParams3L s d₁ d₂ (0, 0, w), by rw [Matrix.mulVecLin_apply, coupledJac_mulVec, priv1ProjL_joinParams3L, priv2ProjL_joinParams3L]; simp [embBotL]⟩
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq ((LinearMap.range B.mulVecLin).map (embTopL m₁ m₂)) ((LinearMap.range D.mulVecLin).map (embBotL m₁ m₂))
  rw [(disjoint_embTopL_embBotL m₁ m₂ _ _).eq_bot, finrank_bot, add_zero] at hSup
  rw [Matrix.rank, hRange, hSup, finrank_map_of_inj _ (embTopL_inj m₁ m₂), finrank_map_of_inj _ (embBotL_inj m₁ m₂)]; rfl

private lemma rank_fromCols_one_of_notMem {m d : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ) (B : Matrix (Fin m) (Fin d) ℝ)
    (hA : A *ᵥ ![1] ∉ LinearMap.range B.mulVecLin) : Matrix.rank (fromCols A B) = Matrix.rank B + 1 := by
  set a : Fin m → ℝ := A *ᵥ ![1]; have ha0 : a ≠ 0 := fun h => hA (h ▸ Submodule.zero_mem _)
  have hRange : LinearMap.range (fromCols A B).mulVecLin = Submodule.span ℝ {a} ⊔ LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hMul : fromCols A B *ᵥ x = (x 0) • a + B *ᵥ (splitObsL 1 d x).2 := by
        rw [fromCols_mulVec]; congr 1; funext i; have h0 : Fin.castAdd d (0 : Fin 1) = (0 : Fin (1 + d)) := Fin.ext rfl
        simp [a, Matrix.mulVec, dotProduct, splitObsL, h0, mul_comm]
      rw [Matrix.mulVecLin_apply, hMul]; exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ⟨_, rfl⟩
    · refine sup_le (by rw [Submodule.span_singleton_le_iff_mem]; exact ⟨joinObsL 1 d (![1], 0), by rw [Matrix.mulVecLin_apply, fromCols_mulVec, splitObsL_joinObsL]; simp [a]⟩) ?_
      rintro _ ⟨v, rfl⟩; exact ⟨joinObsL 1 d (0, v), by rw [Matrix.mulVecLin_apply, fromCols_mulVec, splitObsL_joinObsL]; simp⟩
  have hDisj : Disjoint (Submodule.span ℝ {a}) (LinearMap.range B.mulVecLin) := by
    rw [Submodule.disjoint_def]; intro y hy1 hy2; rcases Submodule.mem_span_singleton.mp hy1 with ⟨c, rfl⟩
    by_cases hc : c = 0; · simp [hc]
    · exfalso; exact hA (by simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hy2)
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {a}) (LinearMap.range B.mulVecLin)
  rw [hDisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton ha0] at hSup; rw [Matrix.rank, Matrix.rank, hRange, hSup]; omega

/-- **Strict Rank Drop Theorem (`s = 1`):** when the shared column is linearly independent of each
sector's private dials `B, D`, coupling strictly lowers total Jacobian rank. -/
theorem coupledJac_strict_rank_drop {m₁ m₂ d₁ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin 1) ℝ) (B : Matrix (Fin m₁) (Fin d₁) ℝ)
    (C : Matrix (Fin m₂) (Fin 1) ℝ) (D : Matrix (Fin m₂) (Fin d₂) ℝ)
    (hA : A *ᵥ ![1] ∉ LinearMap.range B.mulVecLin) (hC : C *ᵥ ![1] ∉ LinearMap.range D.mulVecLin) :
    Matrix.rank (coupledJac A B C D) < Matrix.rank (fromCols A B) + Matrix.rank (fromCols C D) := by
  have hUp := coupledJac_rank_le_shared_add A B C D
  have h1 := rank_fromCols_one_of_notMem A B hA; have h2 := rank_fromCols_one_of_notMem C D hC; omega

theorem coupledJac_strict_rank_drop_pure_shared {m₁ m₂ d₁ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin 1) ℝ) (C : Matrix (Fin m₂) (Fin 1) ℝ)
    (hA : A ≠ 0) (hC : C ≠ 0) :
    Matrix.rank (coupledJac A (0 : Matrix (Fin m₁) (Fin d₁) ℝ) C (0 : Matrix (Fin m₂) (Fin d₂) ℝ)) <
      Matrix.rank (fromCols A (0 : Matrix (Fin m₁) (Fin d₁) ℝ)) + Matrix.rank (fromCols C (0 : Matrix (Fin m₂) (Fin d₂) ℝ)) := by
  have hNotMem : ∀ {m d : ℕ} (M : Matrix (Fin m) (Fin 1) ℝ), M ≠ 0 →
      M *ᵥ ![1] ∉ LinearMap.range (0 : Matrix (Fin m) (Fin d) ℝ).mulVecLin := fun M hM ⟨v, hv⟩ => by
    apply hM; ext i j; fin_cases j; simpa [Matrix.mulVec, dotProduct] using (congrFun hv i).symm
  exact coupledJac_strict_rank_drop A 0 C 0 (hNotMem A hA) (hNotMem C hC)

/-- **Sanity-Check Counterexample:** when `A ≠ 0, C ≠ 0` lie in `range B, range D`, no rank drop occurs. -/
theorem coupledJac_no_rank_drop_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
    M ≠ 0 ∧ Matrix.rank (coupledJac M M M M) = Matrix.rank (fromCols M M) + Matrix.rank (fromCols M M) := by
  intro M
  have hM0 : M ≠ 0 := fun h => by have := congrFun (congrFun h 0) 0; simp [M] at this
  have h1 : Matrix.rank (fromCols M M) = 1 := le_antisymm ((Submodule.finrank_le _).trans (by simp)) <|
    Nat.one_le_iff_ne_zero.mpr <| mt Submodule.finrank_eq_zero.mp fun h => by
      have hmem : fromCols M M *ᵥ ![1, 0] ∈ LinearMap.range (fromCols M M).mulVecLin := ⟨_, rfl⟩
      rw [h, Submodule.mem_bot] at hmem; have := congrFun hmem 0; simp [M, fromCols, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  have hFull : LinearMap.range (coupledJac M M M M).mulVecLin = ⊤ := LinearMap.range_eq_top.mpr fun y =>
    ⟨![0, y 0, y 1], funext fun i => by fin_cases i <;> simp [coupledJac, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  have h2 : Matrix.rank (coupledJac M M M M) = 2 := by rw [Matrix.rank, hFull, finrank_top, Module.finrank_fin_fun]
  exact ⟨hM0, by omega⟩

/-! ## 3. Versioned Experimental-Data Coupled Compiler (`EverythingIsALie/Data/`) -/

def CompatibleWithPACTLB2025 (ns r : ℝ) : Prop := |ns - pactlb2025.nsCentral| ≤ pactlb2025.nsSigma ∧ 0 < r ∧ r < pactlb2025.rMax95
def AboveLiteBIRDSensitivity (r : ℝ) : Prop := litebirdCMB.rMax95 < r
def AboveCMBS4Sensitivity (r : ℝ) : Prop := cmbs4CMB.rMax95 < r
def CompatibleWithPDG2024Gauge (y : Obs 3) : Prop := InPDG2024MeasuredGaugeBox y
def BelowSuperKProtonBound (tauP : ℝ) : Prop := tauP < particlePrecision2025.protonLifetimeMinYr
def CompatibleWithNuFIT60DESIDR2 (y : Obs 9) : Prop := ClearsNuFIT60IC24DESIDR2Phys y

inductive DatasetAnchor : Type | pactlbLitebirdCMBS4 | pdg2024SuperK | pdg2024PactlbDecoupled deriving DecidableEq, Repr

/-- Pure-data coupled predictivity report (zero `Prop` fields). -/
structure CoupledModelReport where
  sharedParams      : ℕ
  testedObs         : ℕ
  futureObs         : ℕ
  totalParams       : ℕ
  testedParams      : ℕ
  testedPredictions : ℕ
  futurePredictions : ℕ
  totalPredictions  : ℕ
  datasetAnchor     : DatasetAnchor
  deriving DecidableEq, Repr

inductive CoupledBenchmarkId : Type | smashPQInflation | minimalSU5ProtonDecay | decoupledBaseline deriving DecidableEq, Repr

def compileCoupledReport : CoupledBenchmarkId → CoupledModelReport
  | .smashPQInflation      => ⟨1, 3, 3, 3, 2, 1, 2, 3, .pactlbLitebirdCMBS4⟩
  | .minimalSU5ProtonDecay => ⟨2, 3, 1, 2, 2, 1, 1, 2, .pdg2024SuperK⟩
  | .decoupledBaseline     => ⟨0, 3, 3, 6, 3, 0, 0, 0, .pdg2024PactlbDecoupled⟩

private lemma diffFstCoord {a b : ℕ} (i : Fin a) (p : (Fin a → ℝ) × (Fin b → ℝ)) : DifferentiableAt ℝ (fun q : (Fin a → ℝ) × (Fin b → ℝ) => q.1 i) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => ℝ) i).differentiableAt.comp p differentiableAt_fst
private lemma diffSndCoord {a b : ℕ} (j : Fin b) (p : (Fin a → ℝ) × (Fin b → ℝ)) : DifferentiableAt ℝ (fun q : (Fin a → ℝ) × (Fin b → ℝ) => q.2 j) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b => ℝ) j).differentiableAt.comp p differentiableAt_snd
private lemma diffDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := (hf.mul (hg.inv hgx)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [div_eq_mul_inv])
private lemma isOpen_pdgGauge : IsOpen PDG2024MeasuredGaugeBox :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter <| (isOpen_lt (continuous_apply 0) continuous_const).inter <|
  (isOpen_lt continuous_const (continuous_apply 1)).inter <| (isOpen_lt (continuous_apply 1) continuous_const).inter <|
  (isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt (continuous_apply 2) continuous_const)

/-! ### Benchmark 1: Illustrative Shared-Scale PQ–Inflation Toy (`s = 1`)

This benchmark is an illustrative toy linking the inflation e-fold number and a PQ-like scale
via the linear ansatz `N_e = 50 + 10 * p_s` (with witness at `N_e = 70`), not the physical SMASH
model. -/

def smashTestedF (p_s : Fin 1 → ℝ) (p₁ : Fin 1 → ℝ) : Obs 3 := ![pactlb2025.AsCentral * p₁ 0 ^ 2 * (50 + 10 * p_s 0) ^ 2, 1 - 2 / (50 + 10 * p_s 0), 0]
def smashFutureF (p_s : Fin 1 → ℝ) (p₂ : Fin 1 → ℝ) : Obs 3 := ![12 / (50 + 10 * p_s 0) ^ 2, 1 / p_s 0, (p₂ 0 - 192 / 100) / p_s 0]
def smashCoupledMap : (Fin (1 + 1 + 1) → ℝ) → Obs (3 + 3) := coupledMap smashTestedF smashFutureF
def D_SMASH : Set (Fin (1 + 1 + 1) → ℝ) := {z | 0 < z 0 ∧ 0 < z 1}
def smashWitness : Fin (1 + 1 + 1) → ℝ := ![2, 1 / 70, 2 / 3]

/-- **Benchmark 1 (Illustrative Shared-Scale PQ–Inflation Toy):** exact `s = 1` reduction (`4 → 3`),
`paramsOn = 3`, `testedParamsOn = 2`, `1` tested + `2` future predictions, `volume = 0`, and a
`P-ACT-LB` witness (at `N_e = 70`) strictly above LiteBIRD and CMB-S4 sensitivity. -/
theorem smashCoupled_exact_and_benchmarks :
    paramsOn smashCoupledMap D_SMASH = 3 ∧ testedParamsOn 3 3 smashCoupledMap D_SMASH = 2 ∧
      testedPredictionsOn 3 3 smashCoupledMap D_SMASH = 1 ∧ futurePredictionsOn 3 3 smashCoupledMap D_SMASH = 2 ∧
      predictionsOn smashCoupledMap D_SMASH = 3 ∧ volume (smashCoupledMap '' D_SMASH) = 0 ∧ ((1 + 1) + (1 + 1) - (1 + 1 + 1) = 1) ∧
      (smashWitness ∈ D_SMASH ∧ CompatibleWithPACTLB2025 (smashCoupledMap smashWitness 1) (smashCoupledMap smashWitness 3) ∧
        InACTDR6SpectralBox ![smashCoupledMap smashWitness 0, smashCoupledMap smashWitness 1, smashCoupledMap smashWitness 3] ∧
        AboveLiteBIRDSensitivity (smashCoupledMap smashWitness 3) ∧ AboveCMBS4Sensitivity (smashCoupledMap smashWitness 3) ∧
        InNEDMBox ![smashCoupledMap smashWitness 2, smashCoupledMap smashWitness 4, smashCoupledMap smashWitness 5]) := by
  let D₁ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {p | 0 < p.1 0 ∧ 0 < p.2 0}; let D₂ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {p | 0 < p.1 0}
  have hDiff1 : DifferentiableOn ℝ (Function.uncurry smashTestedF) D₁ := fun p hp => by
    have hNe : DifferentiableAt ℝ (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => 50 + 10 * q.1 0) p := (differentiableAt_const (50 : ℝ)).add ((diffFstCoord 0 p).const_mul 10)
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_); fin_cases i
    · exact (((diffSndCoord 0 p).pow 2).const_mul _).mul (hNe.pow 2)
    · exact (differentiableAt_const _).sub (diffDiv (differentiableAt_const _) hNe (by linarith [hp.1]))
    · exact differentiableAt_const _
  have hDiff2 : DifferentiableOn ℝ (Function.uncurry smashFutureF) D₂ := fun p hp => by
    have hp0 : 0 < p.1 0 := hp
    have hNe : DifferentiableAt ℝ (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => 50 + 10 * q.1 0) p := (differentiableAt_const (50 : ℝ)).add ((diffFstCoord 0 p).const_mul 10)
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_); fin_cases i
    · exact diffDiv (differentiableAt_const _) (hNe.pow 2) (pow_ne_zero 2 (by linarith))
    · exact diffDiv (differentiableAt_const _) (diffFstCoord 0 p) hp0.ne'
    · exact diffDiv ((diffSndCoord 0 p).sub (differentiableAt_const _)) (diffFstCoord 0 p) hp0.ne'
  have hD₁ : ∀ z ∈ D_SMASH, (sharedProjL 1 1 1 z, priv1ProjL 1 1 1 z) ∈ D₁ := fun _ hz => hz
  have hD₂ : ∀ z ∈ D_SMASH, (sharedProjL 1 1 1 z, priv2ProjL 1 1 1 z) ∈ D₂ := fun _ hz => hz.1
  have hParLe : paramsOn smashCoupledMap D_SMASH ≤ 3 := coupledMap_paramsOn_le hDiff1 hDiff2 hD₁ hD₂
  have hAsPos : 0 < pactlb2025.AsCentral := by unfold pactlb2025; norm_num
  let π₃ : Obs (3 + 3) → Obs 3 := fun y => ![y 0, y 1, y 5]; let U₃ : Set (Obs 3) := {w | 0 < w 0 ∧ (24 / 25 : ℝ) < w 1 ∧ w 1 < 1}
  have hSub₃ : U₃ ⊆ π₃ '' (smashCoupledMap '' D_SMASH) := fun w ⟨hw0, hw1lo, hw1hi⟩ => by
    have h1w : 0 < 1 - w 1 := by linarith
    set Ne : ℝ := 2 / (1 - w 1); have hNe50 : 50 < Ne := by dsimp [Ne]; rw [lt_div_iff₀ h1w]; linarith
    have hNe0 : 0 < Ne := by linarith
    set fa : ℝ := (Ne - 50) / 10; have hfa0 : 0 < fa := by dsimp [fa]; linarith
    set M : ℝ := Real.sqrt (w 0 / pactlb2025.AsCentral) / Ne; have hM0 : 0 < M := div_pos (Real.sqrt_pos.mpr (div_pos hw0 hAsPos)) hNe0
    set en : ℝ := w 2 * fa + 192 / 100
    refine ⟨smashCoupledMap ![fa, M, en], ⟨![fa, M, en], ⟨hfa0, hM0⟩, rfl⟩, funext fun i => ?_⟩
    have h50 : 50 + 10 * fa = Ne := by dsimp [fa]; ring
    fin_cases i
    · change pactlb2025.AsCentral * M ^ 2 * (50 + 10 * fa) ^ 2 = w 0; rw [h50]; dsimp [M]; rw [div_pow, Real.sq_sqrt (div_pos hw0 hAsPos).le]; field_simp [hAsPos.ne', hNe0.ne']
    · change 1 - 2 / (50 + 10 * fa) = w 1; rw [h50]; dsimp [Ne]; field_simp [h1w.ne']; ring
    · change (en - 192 / 100) / fa = w 2; dsimp [en]; field_simp [hfa0.ne']; ring
  have hOpenU₃ : IsOpen U₃ := (isOpen_lt continuous_const (continuous_apply 0)).inter ((isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) continuous_const))
  have hParGe : 3 ≤ paramsOn smashCoupledMap D_SMASH :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset (hOpenU₃.mem_nhds (by simp [U₃]; norm_num : (![1, 34 / 35, 0] : Obs 3) ∈ U₃)) hSub₃)).symm.trans_le
      (paramDim_image_le _ (differentiable_pi.mpr fun i => by fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) _).differentiable))
  let π₂ : Obs 3 → Obs 2 := fun y => ![y 0, y 1]
  have hSub₂ : {w : Obs 2 | 0 < w 0 ∧ (24 / 25 : ℝ) < w 1 ∧ w 1 < 1} ⊆ π₂ '' ((testedProj 3 3 ∘ smashCoupledMap) '' D_SMASH) := fun w hw => by
    obtain ⟨_, ⟨z, hz, rfl⟩, hEq⟩ := hSub₃ (show (![w 0, w 1, 0] : Obs 3) ∈ U₃ from hw)
    refine ⟨testedProj 3 3 (smashCoupledMap z), ⟨z, hz, rfl⟩, funext fun i => ?_⟩
    fin_cases i
    · simpa [π₂, π₃, testedProj] using congrFun hEq 0
    · simpa [π₂, π₃, testedProj] using congrFun hEq 1
  have ⟨hTPar, _⟩ := coupledMap_future_gain_of_tested_proj_nhds hDiff1 hDiff2 hD₁ hD₂
    ⟨π₂, ![1, 34 / 35], differentiable_pi.mpr fun i => by fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) _).differentiable,
      Filter.mem_of_superset (((isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) continuous_const))).mem_nhds (by simp; norm_num)) hSub₂⟩
  have hPar : paramsOn smashCoupledMap D_SMASH = 3 := by omega
  have ⟨hTP, hFP⟩ := futurePredictionsOn_eq_of_exact hPar hTPar
  have hTot : predictionsOn smashCoupledMap D_SMASH = 3 := by rw [predictionsOn_eq_tested_add_future 3 3, hTP, hFP]
  refine ⟨hPar, hTPar, hTP, hFP, hTot, volume_image_eq_zero_of_predictionsOn_pos (by omega), rfl, ⟨by simp [D_SMASH, smashWitness], ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [CompatibleWithPACTLB2025, InACTDR6SpectralBox, AboveLiteBIRDSensitivity, AboveCMBS4Sensitivity,
    InNEDMBox, smashCoupledMap, coupledMap, smashTestedF, smashFutureF, smashWitness, joinObsL, sharedProjL, priv1ProjL, priv2ProjL, pactlb2025, litebirdCMB, cmbs4CMB]; norm_num

/-! ### Benchmark 2: Shared-Scale Minimal `SU(5)` + Proton Decay (`s = 2`) -/

def su5TestedF (p_s : Fin 2 → ℝ) (_ : Fin 0 → ℝ) : Obs 3 := su5MeasuredMap p_s
def su5ProtonFutureF (p_s : Fin 2 → ℝ) (_ : Fin 0 → ℝ) : Obs 1 := ![(2 / (10 ^ 24 : ℝ)) * p_s 0 ^ 2 * Real.exp (8 * Real.pi * p_s 1)]
def su5ProtonCoupledMap : (Fin (2 + 0 + 0) → ℝ) → Obs (3 + 1) := coupledMap su5TestedF su5ProtonFutureF
def D_SU5Coupled : Set (Fin (2 + 0 + 0) → ℝ) := {z | sharedProjL 2 0 0 z ∈ D_SU5}
def su5ProtonWitness : Fin (2 + 0 + 0) → ℝ := ![41, 46 / 10]

/-- **Benchmark 2 (Minimal `SU(5)` + Proton Decay):** shared `(α_GUT⁻¹, M_GUT)` yields `paramsOn = 2`,
`1` tested prediction (exact `B`-ratio `218 / 115`, PDG 2024 falsified), `1` future prediction (`τ_p`),
`volume = 0`, and a witness below Super-K. -/
theorem su5ProtonCoupled_exact_and_falsified :
    paramsOn su5ProtonCoupledMap D_SU5Coupled = 2 ∧ testedParamsOn 3 1 su5ProtonCoupledMap D_SU5Coupled = 2 ∧
      testedPredictionsOn 3 1 su5ProtonCoupledMap D_SU5Coupled = 1 ∧ futurePredictionsOn 3 1 su5ProtonCoupledMap D_SU5Coupled = 1 ∧
      predictionsOn su5ProtonCoupledMap D_SU5Coupled = 2 ∧ volume (su5ProtonCoupledMap '' D_SU5Coupled) = 0 ∧
      (∀ z ∈ D_SU5Coupled, ¬ CompatibleWithPDG2024Gauge (testedProj 3 1 (su5ProtonCoupledMap z))) ∧
      (∀ z : Fin (2 + 0 + 0) → ℝ, 115 * ((z 0 + (41 / 10 : ℝ) * z 1) - (z 0 - (19 / 6 : ℝ) * z 1)) =
        218 * ((z 0 - (19 / 6 : ℝ) * z 1) - (z 0 - 7 * z 1))) ∧
      (su5ProtonWitness ∈ D_SU5Coupled ∧ BelowSuperKProtonBound (futureProj 3 1 (su5ProtonCoupledMap su5ProtonWitness) 0)) := by
  let D₁ : Set ((Fin 2 → ℝ) × (Fin 0 → ℝ)) := {p | p.1 ∈ D_SU5}
  have hDiff1 : DifferentiableOn ℝ (Function.uncurry su5TestedF) D₁ := fun p hp => by
    have ha2 : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 0 → ℝ) => q.1 0 - (19 / 6 : ℝ) * q.1 1) p := (diffFstCoord 0 p).sub ((diffFstCoord 1 p).const_mul (19 / 6 : ℝ))
    have haem : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 0 → ℝ) => (5 / 3 : ℝ) * (q.1 0 + (41 / 10 : ℝ) * q.1 1) + (q.1 0 - (19 / 6 : ℝ) * q.1 1)) p :=
      (((diffFstCoord 0 p).add ((diffFstCoord 1 p).const_mul (41 / 10 : ℝ))).const_mul (5 / 3 : ℝ)).add ha2
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_); fin_cases i
    · exact haem
    · exact diffDiv ha2 haem (by rcases hp with ⟨h1', h2', _⟩; linarith)
    · exact (diffFstCoord 0 p).sub ((diffFstCoord 1 p).const_mul 7)
  have hDiff2 : DifferentiableOn ℝ (Function.uncurry su5ProtonFutureF) univ := fun p _ => by
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.mpr fun i => ?_); fin_cases i
    exact (((diffFstCoord 0 p).pow 2).const_mul _).mul (Real.differentiableAt_exp.comp p ((diffFstCoord 1 p).const_mul _))
  have hParLe : paramsOn su5ProtonCoupledMap D_SU5Coupled ≤ 2 := coupledMap_paramsOn_le hDiff1 hDiff2 (fun _ hz => hz) (fun _ _ => mem_univ _)
  have hTestedImg : (testedProj 3 1 ∘ su5ProtonCoupledMap) '' D_SU5Coupled = su5MeasuredMap '' D_SU5 := by
    ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨sharedProjL 2 0 0 z, hz, (testedProj_coupledMap su5TestedF su5ProtonFutureF z).symm⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨joinParams3L 2 0 0 (x, fun i => Fin.elim0 i, fun i => Fin.elim0 i),
        by show sharedProjL 2 0 0 (joinParams3L 2 0 0 _) ∈ D_SU5; rw [sharedProjL_joinParams3L]; exact hx,
        by rw [Function.comp_apply, su5ProtonCoupledMap, testedProj_coupledMap, sharedProjL_joinParams3L]; rfl⟩⟩
  have hTPar : testedParamsOn 3 1 su5ProtonCoupledMap D_SU5Coupled = 2 := by
    unfold testedParamsOn paramsOn; rw [hTestedImg]; exact su5_measured_exact_params_volume_and_falsification.1
  have hTL := testedParamsOn_le_paramsOn 3 1 su5ProtonCoupledMap D_SU5Coupled; have hPar : paramsOn su5ProtonCoupledMap D_SU5Coupled = 2 := by omega
  have ⟨hTP, hFP⟩ := futurePredictionsOn_eq_of_exact hPar hTPar; have hTot : predictionsOn su5ProtonCoupledMap D_SU5Coupled = 2 := by rw [predictionsOn_eq_tested_add_future 3 1, hTP, hFP]
  have hFals : ∀ z ∈ D_SU5Coupled, ¬ CompatibleWithPDG2024Gauge (testedProj 3 1 (su5ProtonCoupledMap z)) := fun z hz => by
    rw [su5ProtonCoupledMap, testedProj_coupledMap]; exact su5_measured_exact_params_volume_and_falsification.2.2.2 (sharedProjL 2 0 0 z) hz
  have hWitMem : su5ProtonWitness ∈ D_SU5Coupled := by change sharedProjL 2 0 0 su5ProtonWitness ∈ D_SU5; simp [D_SU5, sharedProjL, su5ProtonWitness]; norm_num
  have hSuperK : BelowSuperKProtonBound (futureProj 3 1 (su5ProtonCoupledMap su5ProtonWitness) 0) := by
    rw [BelowSuperKProtonBound, su5ProtonCoupledMap, futureProj_coupledMap]
    change (2 / (10 ^ 24 : ℝ)) * (41 : ℝ) ^ 2 * Real.exp (8 * Real.pi * (46 / 10 : ℝ)) < 24 * (10 ^ 33 : ℝ)
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hExpLt : Real.exp (8 * Real.pi * (46 / 10 : ℝ)) < (28 / 10 : ℝ) ^ 116 :=
      (Real.exp_lt_exp.mpr (by push_cast; linarith : 8 * Real.pi * (46 / 10 : ℝ) < (116 : ℕ) * (1 : ℝ))).trans <|
        (Real.exp_nat_mul 1 116).trans_lt (pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num))
    have hPow : (28 / 10 : ℝ) ^ 116 < 10 ^ 52 := by
      rw [show (28 / 10 : ℝ) ^ 116 = ((28 / 10 : ℝ) ^ 4) ^ 29 by rw [← pow_mul]]
      exact (pow_lt_pow_left₀ (by norm_num : (28 / 10 : ℝ) ^ 4 < 62) (by positivity) (by norm_num)).trans (by norm_num)
    nlinarith
  exact ⟨hPar, hTPar, hTP, hFP, hTot, volume_image_eq_zero_of_predictionsOn_pos (by omega), hFals, fun z => by ring, ⟨hWitMem, hSuperK⟩⟩

/-! ### Benchmark 3: Unconstrained Decoupled Baseline (Counterexample, `s = 0`) -/

def decoupledBaselineMap : (Fin (0 + 3 + 3) → ℝ) → Obs (3 + 3) :=
  coupledMap (fun (_ : Fin 0 → ℝ) (p₁ : Fin 3 → ℝ) => p₁) (fun (_ : Fin 0 → ℝ) (p₂ : Fin 3 → ℝ) => p₂)
def D_DecoupledBaseline : Set (Fin (0 + 3 + 3) → ℝ) :=
  {z | priv1ProjL 0 3 3 z ∈ PDG2024MeasuredGaugeBox ∧ 0 < (priv2ProjL 0 3 3 z) 0 ∧ (priv2ProjL 0 3 3 z) 0 < pactlb2025.rMax95 ∧ 0 < (priv2ProjL 0 3 3 z) 1}

/-- **Benchmark 3 (Unconstrained Decoupled Baseline Counterexample):** `0` tested + `0` future
predictions with positive Lebesgue volume on both tested and full observable spaces. -/
theorem decoupledBaseline_exact_positive_volume :
    paramsOn decoupledBaselineMap D_DecoupledBaseline = 6 ∧ testedParamsOn 3 3 decoupledBaselineMap D_DecoupledBaseline = 3 ∧
      testedPredictionsOn 3 3 decoupledBaselineMap D_DecoupledBaseline = 0 ∧ futurePredictionsOn 3 3 decoupledBaselineMap D_DecoupledBaseline = 0 ∧
      predictionsOn decoupledBaselineMap D_DecoupledBaseline = 0 ∧ volume (decoupledBaselineMap '' D_DecoupledBaseline) ≠ 0 ∧
      volume ((testedProj 3 3 ∘ decoupledBaselineMap) '' D_DecoupledBaseline) ≠ 0 ∧
      (∃ z ∈ D_DecoupledBaseline, CompatibleWithPDG2024Gauge (testedProj 3 3 (decoupledBaselineMap z))) := by
  have hMapId : decoupledBaselineMap = id := funext fun z => funext fun k => by
    by_cases h : k.1 < 3; · simp [decoupledBaselineMap, coupledMap, joinObsL, priv1ProjL, h]
    · simp [decoupledBaselineMap, coupledMap, joinObsL, priv2ProjL, h]; exact congrArg z (Fin.ext (by dsimp; omega))
  let z₀ : Fin (0 + 3 + 3) → ℝ := ![12793 / 100, 23129 / 100000, 847 / 100, 1 / 1000, 1, 0]
  have hOpenD : IsOpen D_DecoupledBaseline := (isOpen_pdgGauge.preimage (priv1ProjL 0 3 3).continuous).inter <|
    (isOpen_lt continuous_const ((continuous_apply 0).comp (priv2ProjL 0 3 3).continuous)).inter <|
    (isOpen_lt ((continuous_apply 0).comp (priv2ProjL 0 3 3).continuous) continuous_const).inter (isOpen_lt continuous_const ((continuous_apply 1).comp (priv2ProjL 0 3 3).continuous))
  have hz₀ : z₀ ∈ D_DecoupledBaseline := by simp [D_DecoupledBaseline, PDG2024MeasuredGaugeBox, priv1ProjL, priv2ProjL, z₀, pactlb2025]; norm_num
  have hMem : decoupledBaselineMap '' D_DecoupledBaseline ∈ 𝓝 z₀ := by rw [hMapId, image_id]; exact hOpenD.mem_nhds hz₀
  have hTestedMem : (testedProj 3 3 ∘ decoupledBaselineMap) '' D_DecoupledBaseline ∈ 𝓝 (![12793 / 100, 23129 / 100000, 847 / 100] : Obs 3) :=
    Filter.mem_of_superset (isOpen_pdgGauge.mem_nhds (by simp [PDG2024MeasuredGaugeBox]; norm_num)) fun y hy => by
      let u0 : Fin 0 → ℝ := fun i => Fin.elim0 i; let w0 : Fin 3 → ℝ := ![1 / 1000, 1, 0]
      refine ⟨joinParams3L 0 3 3 (u0, y, w0), ?_, by rw [Function.comp_apply, decoupledBaselineMap, testedProj_coupledMap, priv1ProjL_joinParams3L]⟩
      change priv1ProjL 0 3 3 (joinParams3L 0 3 3 (u0, y, w0)) ∈ PDG2024MeasuredGaugeBox ∧ _
      rw [priv1ProjL_joinParams3L, priv2ProjL_joinParams3L]; exact ⟨hy, by simp [w0], by simp [w0, pactlb2025]; norm_num, by simp [w0]⟩
  have hPar : paramsOn decoupledBaselineMap D_DecoupledBaseline = 6 := paramDim_eq_of_mem_nhds hMem
  have hTPar : testedParamsOn 3 3 decoupledBaselineMap D_DecoupledBaseline = 3 := paramDim_eq_of_mem_nhds hTestedMem
  have ⟨hTP, hFP⟩ := futurePredictionsOn_eq_of_exact hPar hTPar; have hTot : predictionsOn decoupledBaselineMap D_DecoupledBaseline = 0 := by rw [predictionsOn_eq_tested_add_future 3 3, hTP, hFP]
  refine ⟨hPar, hTPar, hTP, hFP, hTot, (Measure.measure_pos_of_mem_nhds volume hMem).ne', (Measure.measure_pos_of_mem_nhds volume hTestedMem).ne', z₀, hz₀, ?_⟩
  simp [CompatibleWithPDG2024Gauge, InPDG2024MeasuredGaugeBox, hMapId, testedProj, z₀]; norm_num

/-- Exact soundness of `compileCoupledReport` against output-side `Parameter.lean` dimensions. -/
theorem compileCoupledReport_sound :
    let r1 := compileCoupledReport .smashPQInflation; let r2 := compileCoupledReport .minimalSU5ProtonDecay; let r3 := compileCoupledReport .decoupledBaseline
    (r1.totalParams = paramsOn smashCoupledMap D_SMASH ∧ r1.testedParams = testedParamsOn 3 3 smashCoupledMap D_SMASH ∧ r1.testedPredictions = testedPredictionsOn 3 3 smashCoupledMap D_SMASH ∧
      r1.futurePredictions = futurePredictionsOn 3 3 smashCoupledMap D_SMASH ∧ r1.totalPredictions = predictionsOn smashCoupledMap D_SMASH) ∧
    (r2.totalParams = paramsOn su5ProtonCoupledMap D_SU5Coupled ∧ r2.testedParams = testedParamsOn 3 1 su5ProtonCoupledMap D_SU5Coupled ∧ r2.testedPredictions = testedPredictionsOn 3 1 su5ProtonCoupledMap D_SU5Coupled ∧
      r2.futurePredictions = futurePredictionsOn 3 1 su5ProtonCoupledMap D_SU5Coupled ∧ r2.totalPredictions = predictionsOn su5ProtonCoupledMap D_SU5Coupled) ∧
    (r3.totalParams = paramsOn decoupledBaselineMap D_DecoupledBaseline ∧ r3.testedParams = testedParamsOn 3 3 decoupledBaselineMap D_DecoupledBaseline ∧ r3.testedPredictions = testedPredictionsOn 3 3 decoupledBaselineMap D_DecoupledBaseline ∧
      r3.futurePredictions = futurePredictionsOn 3 3 decoupledBaselineMap D_DecoupledBaseline ∧ r3.totalPredictions = predictionsOn decoupledBaselineMap D_DecoupledBaseline) := by
  have h1 := smashCoupled_exact_and_benchmarks; have h2 := su5ProtonCoupled_exact_and_falsified; have h3 := decoupledBaseline_exact_positive_volume
  exact ⟨⟨h1.1.symm, h1.2.1.symm, h1.2.2.1.symm, h1.2.2.2.1.symm, h1.2.2.2.2.1.symm⟩, ⟨h2.1.symm, h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.1.symm, h2.2.2.2.2.1.symm⟩,
    ⟨h3.1.symm, h3.2.1.symm, h3.2.2.1.symm, h3.2.2.2.1.symm, h3.2.2.2.2.1.symm⟩⟩

/-! ## 4. Master Theorem and Sanity Checks -/

/-- **Master Coupled Multi-Sector Predictivity Compiler Theorem:** bundles strict coupling
advantage, block-bordered Jacobian rank drop and counterexample, compiled soundness across all
three benchmarks, experimental checks, and a NuFIT 6.0 + DESI DR2 compatibility witness. -/
theorem coupled_sector_predictivity_compiler_master :
    (let F₁ : (Fin 1 → ℝ) → (Fin 0 → ℝ) → Obs 1 := fun p _ => p; let F₂ : (Fin 1 → ℝ) → (Fin 0 → ℝ) → Obs 1 := fun p _ => p
     predictionsOn id (prodObs (range (Function.uncurry F₁)) (range (Function.uncurry F₂))) = 0 ∧
       volume (prodObs (range (Function.uncurry F₁)) (range (Function.uncurry F₂))) ≠ 0 ∧
       predictionsOn (coupledMap F₁ F₂) univ = 1 ∧ volume (coupledMap F₁ F₂ '' univ) = 0) ∧
    (∀ {m₁ m₂ d₁ d₂ : ℕ} (A : Matrix (Fin m₁) (Fin 1) ℝ) (B : Matrix (Fin m₁) (Fin d₁) ℝ) (C : Matrix (Fin m₂) (Fin 1) ℝ) (D : Matrix (Fin m₂) (Fin d₂) ℝ),
      A *ᵥ ![1] ∉ LinearMap.range B.mulVecLin → C *ᵥ ![1] ∉ LinearMap.range D.mulVecLin →
      Matrix.rank (coupledJac A B C D) < Matrix.rank (fromCols A B) + Matrix.rank (fromCols C D)) ∧
    (let M : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]; Matrix.rank (coupledJac M M M M) = Matrix.rank (fromCols M M) + Matrix.rank (fromCols M M)) ∧
    (paramsOn smashCoupledMap D_SMASH = 3 ∧ testedPredictionsOn 3 3 smashCoupledMap D_SMASH = 1 ∧ futurePredictionsOn 3 3 smashCoupledMap D_SMASH = 2 ∧
      volume (smashCoupledMap '' D_SMASH) = 0 ∧ CompatibleWithPACTLB2025 (smashCoupledMap smashWitness 1) (smashCoupledMap smashWitness 3) ∧
      AboveLiteBIRDSensitivity (smashCoupledMap smashWitness 3) ∧ AboveCMBS4Sensitivity (smashCoupledMap smashWitness 3)) ∧
    (paramsOn su5ProtonCoupledMap D_SU5Coupled = 2 ∧ testedPredictionsOn 3 1 su5ProtonCoupledMap D_SU5Coupled = 1 ∧
      futurePredictionsOn 3 1 su5ProtonCoupledMap D_SU5Coupled = 1 ∧ volume (su5ProtonCoupledMap '' D_SU5Coupled) = 0 ∧
      (∀ z ∈ D_SU5Coupled, ¬ CompatibleWithPDG2024Gauge (testedProj 3 1 (su5ProtonCoupledMap z))) ∧
      BelowSuperKProtonBound (futureProj 3 1 (su5ProtonCoupledMap su5ProtonWitness) 0)) ∧
    (paramsOn decoupledBaselineMap D_DecoupledBaseline = 6 ∧ testedPredictionsOn 3 3 decoupledBaselineMap D_DecoupledBaseline = 0 ∧
      futurePredictionsOn 3 3 decoupledBaselineMap D_DecoupledBaseline = 0 ∧ volume (decoupledBaselineMap '' D_DecoupledBaseline) ≠ 0) ∧
    CompatibleWithNuFIT60DESIDR2 a1DR2PhysWitness := by
  have hAdv := strict_coupling_advantage_witness; have hSm := smashCoupled_exact_and_benchmarks
  have hSu := su5ProtonCoupled_exact_and_falsified; have hDc := decoupledBaseline_exact_positive_volume
  exact ⟨⟨hAdv.2.1.2.1, hAdv.2.1.2.2, hAdv.2.2.2.2.1, hAdv.2.2.2.2.2⟩,
    fun A B C D hA hC => coupledJac_strict_rank_drop A B C D hA hC, coupledJac_no_rank_drop_counterexample.2,
    ⟨hSm.1, hSm.2.2.1, hSm.2.2.2.1, hSm.2.2.2.2.2.1, hSm.2.2.2.2.2.2.2.2.1, hSm.2.2.2.2.2.2.2.2.2.2.1, hSm.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hSu.1, hSu.2.2.1, hSu.2.2.2.1, hSu.2.2.2.2.2.1, hSu.2.2.2.2.2.2.1, hSu.2.2.2.2.2.2.2.2.2⟩,
    ⟨hDc.1, hDc.2.2.1, hDc.2.2.2.1, hDc.2.2.2.2.2.1⟩, a1_desi_dr2_surviving_witness_and_window_cut.2.1⟩

end
end EverythingIsALie.Foundations.Translators