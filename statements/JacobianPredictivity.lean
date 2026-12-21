/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.Predictivity.JacobianPredictivityRank
import EverythingIsALie.Gauge.Predictivity.SMAndGUTJacobianRank

/-!
# Unbiased Jacobian-Rank Predictivity Statement & Sector Summary

Formalizes the unbiased Jacobian-rank predictivity criterion
`#observables − Matrix.rank (Jacobian of param → obs)` directly over exact Mathlib
`HasFDerivAt` Fréchet derivatives and `Matrix.rank`, with no hand-entered `ℕ` parameter-count
fields or arbitrary universe predicates.

## Sector-by-Sector Summary
1. **Unbiased Sector Predicate & Invariance (`HasNonPositiveJacobianPredCount`):**
   - `unused_params_do_not_bias_predCount`: appending zero columns (parameters that do not enter a
     sector's observables) preserves `Matrix.rank`, `jacobianPredCount`, and
     `HasNonPositiveJacobianPredCount`.
   - `matched_multisector_predCount_additive`: decoupled block-diagonal multi-sector maps add ranks
     and prediction counts cleanly; unobservable seesaw-scale scalar VEVs and quartics are not counted as
     observables.
2. **SM Gauge & Charged-Fermion GUT Sectors (`gut_positive_jacobian_mechanisms_falsified`):**
   Every minimal GUT unification mechanism with strictly positive Jacobian prediction count (`SU(5)`
   single-scale gauge `+1`, `SU(5)` `5_H` Yukawa `+3`, `SO(10)` `10_H` 3rd-gen Yukawa `+3`) is
   falsified by PDG 2024 data, whereas every minimal data-restoring extension (`24_F` split
   threshold, Flipped `SU(5)`, `5_H + 45_H` Georgi–Jarlskog, `10_H + 126_H`) satisfies
   `HasNonPositiveJacobianPredCount` (`predCount = 0`).
3. **Neutrino-Only UV Sector (`gjl_A1_positive_neutrino_jacobian_predictivity`):**
   While unconstrained generic Majorana seesaw has `rank = 9` (`predCount = 0`), the UV-complete
   `k = 1` complex-singlet GJL Type-I seesaw realization of Two-Zero `A₁` evaluated directly at the
   exact data-compatible NuFIT 6.0 IC24 + DESI `massA1` pre-image (`gjlMassA1Preimage`) has
   kernel-verified `HasFDerivAt` Jacobian `gjlNuJacobianAt gjlMassA1Preimage` with
   **`¬ HasNonPositiveJacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage)`** (`rank = 5`,
   neutrino-only **`predCount = +4`**), matching the algebraic witness `gjlWitness` (`rank = 5`,
   `predCount = +4`). Seesaw-scale scalar VEVs/quartics are excluded, demonstrating strictly positive
   neutrino-sector Jacobian predictivity (`+4`) for a UV-complete renormalizable model.
-/

namespace EverythingIsALie.Statements
open EverythingIsALie.Gauge.RG
open EverythingIsALie.Gauge.Predictivity

open EverythingIsALie.Gauge EverythingIsALie.Data
open Matrix

/-! ### 1. Unbiased Sector Jacobian Predictivity Predicate & Invariance Laws -/

/-- Unbiased sector Jacobian predictivity ceiling: `#observables - Matrix.rank J ≤ 0`
(equivalently, the local image dimension `Matrix.rank J` covers all `m` observables). -/
def HasNonPositiveJacobianPredCount {K : Type*} [Field K] {m n : ℕ} (J : Matrix (Fin m) (Fin n) K) : Prop :=
  jacobianPredCount J ≤ 0

/-- Smooth-map formulation: `F : ℝ^n → ℝ^m` has exact rational Fréchet derivative `J` at `p₀`
satisfying `HasNonPositiveJacobianPredCount J`. -/
def HasNonPositiveSectorMapAt {m n : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ))
    (J : Matrix (Fin m) (Fin n) ℚ) (p₀ : Fin n → ℝ) : Prop :=
  HasFDerivAt F (matrixRatCLM J) p₀ ∧ HasNonPositiveJacobianPredCount J

/-- Equivalence between `HasNonPositiveJacobianPredCount J` and `m ≤ Matrix.rank J`. -/
theorem hasNonPositiveJacobianPredCount_iff_le_rank {K : Type*} [Field K] {m n : ℕ} (J : Matrix (Fin m) (Fin n) K) :
    HasNonPositiveJacobianPredCount J ↔ m ≤ Matrix.rank J := by
  unfold HasNonPositiveJacobianPredCount jacobianPredCount
  rw [Fintype.card_fin]
  omega

/-- Exact agreement between `JacobianPredictivityRank.jacobianPredCount` and
`SMAndGUTJacobianRank.sectorJacobianPredCount` on `Fin m × Fin n`. -/
theorem jacobianPredCount_eq_sectorJacobianPredCount {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) :
    jacobianPredCount J = sectorJacobianPredCount J := by
  unfold jacobianPredCount sectorJacobianPredCount
  rw [Fintype.card_fin]

/-- Exact definitional identity between `matrixRatCLM` and `ratJacobianCLM`. -/
theorem matrixRatCLM_eq_ratJacobianCLM {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℚ) :
    matrixRatCLM J = ratJacobianCLM J := rfl

/-- **Invariance Law 1 (`unused_params_do_not_bias_predCount`):**
Appending `k` zero columns (Lagrangian parameters that do not enter the sector's observables)
leaves `Matrix.rank`, `jacobianPredCount`, and `HasNonPositiveJacobianPredCount` invariant. -/
theorem unused_params_do_not_bias_predCount {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℚ) (J' : Matrix (Fin m) (Fin (n + k)) ℚ)
    (hLeft : ∀ i (j : Fin n), J' i (Fin.castAdd k j) = J i j)
    (hZero : ∀ i (j : Fin k), J' i (Fin.natAdd n j) = 0) :
    Matrix.rank J' = Matrix.rank J ∧
    jacobianPredCount J' = jacobianPredCount J ∧
    (HasNonPositiveJacobianPredCount J' ↔ HasNonPositiveJacobianPredCount J) := by
  have h := jacobianPredCount_append_zero_cols J J' hLeft hZero
  exact ⟨h.1, h.2, by unfold HasNonPositiveJacobianPredCount; rw [h.2]⟩

/-- **Invariance Law 2 (`matched_multisector_predCount_additive`):**
For any block-diagonal multi-sector Jacobian `fromBlocks J₁ 0 0 J₂` (and its `Fin`-reindexed
form `BFin`), `Matrix.rank` and `jacobianPredCount` add cleanly across matched sectors. -/
theorem matched_multisector_predCount_additive {m₁ m₂ n₁ n₂ : ℕ}
    (J₁ : Matrix (Fin m₁) (Fin n₁) ℚ) (J₂ : Matrix (Fin m₂) (Fin n₂) ℚ) :
    let B := Matrix.fromBlocks J₁ 0 0 J₂
    let BFin : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℚ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv B
    Matrix.rank B = Matrix.rank J₁ + Matrix.rank J₂ ∧
    jacobianPredCount B = jacobianPredCount J₁ + jacobianPredCount J₂ ∧
    Matrix.rank BFin = Matrix.rank J₁ + Matrix.rank J₂ ∧
    jacobianPredCount BFin = jacobianPredCount J₁ + jacobianPredCount J₂ ∧
    (HasNonPositiveJacobianPredCount J₁ → HasNonPositiveJacobianPredCount J₂ →
      HasNonPositiveJacobianPredCount BFin) := by
  dsimp only
  have hB := jacobianPredCount_blockDiag_add J₁ J₂
  have hRkFin :
      Matrix.rank (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks J₁ 0 0 J₂)) =
        Matrix.rank J₁ + Matrix.rank J₂ := by
    rw [matrix_rank_reindex, hB.1]
  have hPredFin :
      jacobianPredCount
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks J₁ 0 0 J₂)) =
        jacobianPredCount J₁ + jacobianPredCount J₂ := by
    unfold jacobianPredCount
    rw [hRkFin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨hB.1, hB.2, hRkFin, hPredFin, fun h₁ h₂ => ?_⟩
  unfold HasNonPositiveJacobianPredCount at h₁ h₂ ⊢
  rw [hPredFin]
  omega

/-! ### 2. Exact Proved Sector-by-Sector Verdict -/

/-- **Verdict Part A — Gauge & Charged-Fermion GUT Sectors
(`gut_positive_jacobian_mechanisms_falsified`):**
Directly from `SMAndGUTJacobianRank.lean`:
1. Every minimal GUT unification with strictly positive Jacobian prediction count (`SU(5)` single-scale
   gauge `+1`, `SU(5)` `5_H` Yukawa `+3`, `SO(10)` `10_H` 3rd-gen Yukawa `+3`) violates
   `HasNonPositiveJacobianPredCount` AND is empirically falsified by PDG 2024 data.
2. SM electroweak gauge (`rank = 3`) and every minimal data-restoring GUT extension (`24_F`
   split threshold, Flipped `SU(5)`, `5_H + 45_H` Georgi–Jarlskog, `10_H + 126_H`) have exact
   `HasFDerivAt` Jacobians satisfying `HasNonPositiveJacobianPredCount` (`predCount = 0`). -/
theorem gut_positive_jacobian_mechanisms_falsified :
    -- Positive-prediction minimal GUTs: falsified by PDG 2024
    ((∀ p, HasFDerivAt gutSingleScaleMap (matrixRatCLM gutSingleScaleJacobian) p) ∧
      jacobianPredCount gutSingleScaleJacobian = 1 ∧
      ¬ HasNonPositiveJacobianPredCount gutSingleScaleJacobian ∧
      (∀ p, ¬ InPDG2024GaugeBoxReal (gutSingleScaleMap p))) ∧
    ((∀ y, HasFDerivAt su5Min5HYukawaMap (matrixRatCLM su5Min5HJacobian) y) ∧
      jacobianPredCount su5Min5HJacobian = 3 ∧
      ¬ HasNonPositiveJacobianPredCount su5Min5HJacobian ∧
      (∀ y : Fin 3 → ℚ,
        let m : Fin 6 → ℚ := ![y 0, y 1, y 2, y 0, y 1, y 2]
        ¬ ((1 / 25 : ℚ) ≤ m 0 / m 1 ∧ m 0 / m 1 ≤ 1 / 17 ∧
           (48 / 10000 : ℚ) ≤ m 3 / m 4 ∧ m 3 / m 4 ≤ 49 / 10000))) ∧
    ((∀ y, HasFDerivAt so10Min10HYukawaMap (matrixRatCLM so10Min10HJacobian) y) ∧
      jacobianPredCount so10Min10HJacobian = 3 ∧
      ¬ HasNonPositiveJacobianPredCount so10Min10HJacobian ∧
      (40 : ℚ) < pdg2024TopMassGeV / pdg2024BottomMassGeV ∧
      (∀ y : Fin 1 → ℚ, ¬ (y 0 = pdg2024TopMassGeV ∧ y 0 = pdg2024BottomMassGeV))) ∧
    -- SM gauge & minimal data-restoring GUT extensions: predCount = 0
    (HasNonPositiveSectorMapAt smGaugeObsMap smGaugeJacobian smGaugeWitness ∧
      jacobianPredCount smGaugeJacobian = 0) ∧
    ((∀ p, HasNonPositiveSectorMapAt gutSplitThresholdMap gutSplitThresholdJacobian p) ∧
      jacobianPredCount gutSplitThresholdJacobian = 0) ∧
    ((∀ p, HasNonPositiveSectorMapAt flippedSU5Map flippedSU5Jacobian p) ∧
      jacobianPredCount flippedSU5Jacobian = 0) ∧
    ((∀ y, HasNonPositiveSectorMapAt su5GJ45HYukawaMap su5GJ45HJacobian y) ∧
      jacobianPredCount su5GJ45HJacobian = 0) ∧
    ((∀ p, HasNonPositiveSectorMapAt so10Ext126HYukawaMap so10Ext126HJacobian p) ∧
      jacobianPredCount so10Ext126HJacobian = 0) := by
  have hSM := smGauge_jacobian_rank_eq_three
  have hGUT := gutGauge_jacobian_predCount_vs_pdg_box
  have hSU5 := su5Yukawa_jacobian_rank_and_falsification
  have hSO10 := so10Yukawa_jacobian_rank_and_falsification
  have hSM_s : jacobianPredCount smGaugeJacobian = 0 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hSM.2.2.2.2
  have hSS_s : jacobianPredCount gutSingleScaleJacobian = 1 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hGUT.1.2.2.1
  have hSplit_s : jacobianPredCount gutSplitThresholdJacobian = 0 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hGUT.2.1.2.2.2.2
  have hFlip_s : jacobianPredCount flippedSU5Jacobian = 0 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hGUT.2.2.2.2.2.2
  have h5_s : jacobianPredCount su5Min5HJacobian = 3 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hSU5.1.2.2.1
  have h45_s : jacobianPredCount su5GJ45HJacobian = 0 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hSU5.2.2.2.2.2.1
  have h10_s : jacobianPredCount so10Min10HJacobian = 3 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hSO10.1.2.2.1
  have h126_s : jacobianPredCount so10Ext126HJacobian = 0 := by
    rw [jacobianPredCount_eq_sectorJacobianPredCount]; exact hSO10.2.2.2.2.2.2
  refine ⟨⟨hGUT.1.1, hSS_s, by unfold HasNonPositiveJacobianPredCount; omega, hGUT.1.2.2.2.2⟩,
    ⟨hSU5.1.1, h5_s, by unfold HasNonPositiveJacobianPredCount; omega, hSU5.1.2.2.2⟩,
    ⟨hSO10.1.1, h10_s, by unfold HasNonPositiveJacobianPredCount; omega,
      hSO10.1.2.2.2.1, hSO10.1.2.2.2.2⟩,
    ⟨⟨hSM.1, by unfold HasNonPositiveJacobianPredCount; omega⟩, hSM_s⟩,
    ⟨fun p => ⟨hGUT.2.1.1 p, by unfold HasNonPositiveJacobianPredCount; omega⟩, hSplit_s⟩,
    ⟨fun p => ⟨hGUT.2.2.1 p, by unfold HasNonPositiveJacobianPredCount; omega⟩, hFlip_s⟩,
    ⟨fun y => ⟨hSU5.2.1 y, by unfold HasNonPositiveJacobianPredCount; omega⟩, h45_s⟩,
    ⟨fun p => ⟨hSO10.2.2.1 p, by unfold HasNonPositiveJacobianPredCount; omega⟩, h126_s⟩⟩

/-- **Part B — Neutrino-Only UV Sector Witness at Exact Data-Compatible `massA1`
(`gjl_A1_positive_neutrino_jacobian_predictivity`):**
1. Unconstrained generic Majorana seesaw satisfies `HasNonPositiveJacobianPredCount` (`rank = 9`,
   `predCount = 0`).
2. The UV-complete `k = 1` complex-singlet GJL Type-I seesaw realization of Two-Zero `A₁`,
   evaluated directly at the exact data-compatible NuFIT 6.0 IC24 + DESI `massA1` pre-image
   (`gjlMassA1Preimage`), has kernel-verified `HasFDerivAt` Jacobian
   `gjlNuJacobianAt gjlMassA1Preimage` with **`Matrix.rank = 5`**, **neutrino-only prediction count `+4 > 0`**,
   and **`¬ HasNonPositiveJacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage)`** (matching the
   algebraic witness `gjlWitness`), contrasting with the single-sector scalar-penalized accounting
   number `gjlUVNeutrinoMargin 1 = -2 < 0`. Seesaw-scale scalar VEVs/quartics are not counted as
   observables.
3. Consequently, no universal ceiling asserting `HasNonPositiveJacobianPredCount` holds for all smooth
   renormalizable UV-complete BSM observable maps. -/
theorem gjl_A1_positive_neutrino_jacobian_predictivity :
    -- 1. Unconstrained generic Majorana baseline: rank = 9, predCount = 0
    ((∀ p, HasNonPositiveSectorMapAt genericMajoranaObsMap (1 : Matrix (Fin 9) (Fin 9) ℚ) p) ∧
      Matrix.rank (1 : Matrix (Fin 9) (Fin 9) ℚ) = 9 ∧
      jacobianPredCount (1 : Matrix (Fin 9) (Fin 9) ℚ) = 0) ∧
    -- 2. UV-complete k = 1 complex-singlet GJL A₁ realization & exact NuFIT 6.0 IC24 + DESI data bridge
    (GJLComplexSingletRealizes (G := ℤ) ![1, -1, -3] ![2] ∧
      gjlInvObsMap gjlMassA1Preimage = invObsChart9 massA1 ∧
      MatchesNuFIT60IC24DESI (gjlSeesawMass (gjlDiracD gjlMassA1Preimage) (gjlMajoranaMR gjlMassA1Preimage))
        pmnsA1Rephased m1sqA1 m2sqA1 m3sqA1) ∧
    -- 3. GJL neutrino-only Jacobian AT exact data-compatible massA1 pre-image: rank = 5, predCount = +4
    (HasFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt gjlMassA1Preimage)) gjlMassA1Preimage ∧
      Matrix.rank (gjlNuJacobianAt gjlMassA1Preimage) = 5 ∧
      jacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage) = 4 ∧
      ¬ HasNonPositiveJacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage)) ∧
    -- 4. GJL neutrino-only Jacobian at algebraic point gjlWitness: rank = 5, predCount = +4
    (HasFDerivAt gjlObsMap (matrixRatCLM gjlNuJacobian) gjlWitness ∧
      Matrix.rank gjlNuJacobian = 5 ∧ jacobianPredCount gjlNuJacobian = 4 ∧
      ¬ HasNonPositiveJacobianPredCount gjlNuJacobian) ∧
    -- 5. Contrast with single-sector scalar-penalized accounting (nExtraColliderObs = 0)
    (gjlUVNeutrinoMargin 1 = -2 ∧ gjlUVNeutrinoMargin 1 < 0) := by
  have hGen := genericMajorana_jacobian_rank_eq_nine
  have hNuFD := gjlObsMap_hasFDerivAt
  have hNuRk := gjlNuJacobian_rank_eq_five
  have hA1 := gjlObsMap_massA1_hasFDerivAt_and_rank_five
  have hUnb := unbiased_jacobian_gjl_A1_positive_predictivity
  refine ⟨⟨fun p => ⟨hGen.2.2.1 p, by unfold HasNonPositiveJacobianPredCount; rw [hGen.2.2.2.2.2]⟩,
      hGen.2.2.2.2.1, hGen.2.2.2.2.2⟩,
    ⟨hUnb.1, hA1.2.1, hA1.2.2.1⟩,
    ⟨hA1.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.1, hA1.2.2.2.2.2.2.2.2.2.1,
      by unfold HasNonPositiveJacobianPredCount; rw [hA1.2.2.2.2.2.2.2.2.2.1]; norm_num⟩,
    ⟨hNuFD.1, hNuRk.2.1, hNuRk.2.2.2.1,
      by unfold HasNonPositiveJacobianPredCount; rw [hNuRk.2.2.2.1]; norm_num⟩,
    hUnb.2.2.2.2⟩

/-! ### 3. Non-Vacuity & Anti-Circularity Checks -/

/-- **Non-Vacuity & Anti-Circularity Check (`jacobian_predictivity_nonvacuity_and_anticircularity`):**
Both `HasNonPositiveJacobianPredCount` (witnessed by generic Majorana `rank = 9` and SM gauge
`rank = 3`) AND `¬ HasNonPositiveJacobianPredCount` (witnessed by UV-complete GJL `A₁` neutrino-only
`rank = 5`, `predCount = +4` at both the exact data-compatible `massA1` pre-image and `gjlWitness`)
are concretely inhabited by real `HasFDerivAt` physical observable maps. -/
theorem jacobian_predictivity_nonvacuity_and_anticircularity :
    (HasNonPositiveSectorMapAt genericMajoranaObsMap (1 : Matrix (Fin 9) (Fin 9) ℚ) 0 ∧
      HasNonPositiveSectorMapAt smGaugeObsMap smGaugeJacobian smGaugeWitness) ∧
    ((HasFDerivAt gjlInvObsMap (matrixRealCLM (gjlNuJacobianAt gjlMassA1Preimage)) gjlMassA1Preimage ∧
        ¬ HasNonPositiveJacobianPredCount (gjlNuJacobianAt gjlMassA1Preimage)) ∧
      (HasFDerivAt gjlObsMap (matrixRatCLM gjlNuJacobian) gjlWitness ∧
        ¬ HasNonPositiveJacobianPredCount gjlNuJacobian)) := by
  have hG := gut_positive_jacobian_mechanisms_falsified
  have hN := gjl_A1_positive_neutrino_jacobian_predictivity
  exact ⟨⟨hN.1.1 0, hG.2.2.2.1.1⟩,
    ⟨⟨hN.2.2.1.1, hN.2.2.1.2.2.2⟩, ⟨hN.2.2.2.1.1, hN.2.2.2.1.2.2.2⟩⟩⟩

end EverythingIsALie.Statements
