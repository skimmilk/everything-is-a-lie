/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.DescriptionLengthOccamRun
import EverythingIsALie.Foundations.Occam.LieVsStructurelessBenchmarks
import EverythingIsALie.Foundations.RGAndLikelihood.GUTRunningAndMassGates

/-!
# Three-Generation Occam Benchmark Under the Unified Prefix-Free Prior

Evaluates three-generation Standard Model and broken `SU(5)`/`SO(10)` GUT benchmarks under the
single project-wide prefix-free prior `lieModelEncoder` (`descriptionLength m = 1 + min(L_raw, L_rle)`),
the uniform reading-set policy (`ReadingSetRule`), and **one joint Stage-1 `χ²` test per model per
view** (`passesJointStage1`) with true one-sided limits kept as hard bounds outside `χ²`:
1. Species-grouped three-generation SM models (`SM_3 + H`, `SM_3 + 1 ν_R + H`, `SM_3 + 2 ν_R + H`,
   `SM_3 + 3 ν_R + H`, Dirac `SM_3 + 3 ν_R + H` with gauged `U(1)_{B-L}`) alongside unbroken
   `SO(10) 3 × 16` (`.cannotScore`), realistic broken `SO(10)` (`10_H + 126̄_H + 45_H`,
   `10_H + 126̄_H + 210_H`, and Witten 1980 `10_H + 16_H + 45_H`), and broken `SU(5)` (`5_H + 24_H`
   with `0, 2, 3` sterile singlets `1_F`).
2. Kernel-checked anomaly freedom, stored-certificate SM two-sided lepton-number checks, branching-
   gated and `IntegerRowDuality`-certified GUT translations (zero hardcoded GUT verdicts; scored
   assuming the SM-preserving vacuum with explicit `M_GUT` and `M_{B-L}` breaking-scale dials),
   and the exact Type-I seesaw rank-1 oscillation no-go theorem (`seesaw_one_nuR_cannot_give_two_splittings`).
3. Shared 100%-laboratory `rawDirect` `α = 0.05` neutrality regions and bounds imported from
   `GroupTheoryTranslator.lean` inside `[-1, 1]³` (`q_n = (-0.4 ± 1.1) × 10⁻²¹ e`,
   `q_p + q_e = (-0.1 ± 1.1) × 10⁻²¹ e`, GEMMA reactor `|q_ν/e| ≤ 1.5 × 10⁻¹²`):
   0-dial `1087185 / 10^59` (`171`-bit direct / `182` bits with `M_W`), 1-dial Dirac `33 / 10^34`
   (`103`-bit direct / `114` bits with `M_W`); stellar-cooling `4 × 10⁻¹⁷` adds `+15` bits.
4. All three uniform reading-set views scored under `passesJointStage1` with every per-model verdict
   and dial count derived directly from `translateLieModel`, `evalGUTExtendedGate`, and
   `hasEnoughSterileSingletsFor3GenOsc` (`threeGen_directVerdict_matches_translator`):
   - **View 1 (`directOnly`, 100% lab `rawDirect`):** `2` neutrality dof (`17/121` 0-dial; `1` dof, `1/121` Dirac) + reactor `|q_ν|` and two-splitting oscillation hard bounds.
   - **View 2 (`allPredictedNoCKM`):** adds Awramik `M_W` (`18225/19289`, `1` dof), PDG 2024 gauge running + running-derived Super-K (`desert` vs. `+1` threshold), and `Y_d = Y_e` (`2191831489/406250`, `1` dof).
   - **View 3 (`allPredictedWithCKM`, `+1` threshold):** adds `ckmFirstRowChi2MinRat` (`2706025/528804`, `1` dof) directly to View 2b's joint `(χ², dof)`.
-/

open MeasureTheory Set EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive EverythingIsALie.Foundations
namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Gauge.RG

/-! ## 1. Three-Generation SM and Broken `SU(5)` / `SO(10)` Benchmark Models -/

def smQ     : ChiralMultiplet smGroup := ⟨![hwSUFund, hwSUFund], ![1]⟩
def smUc    : ChiralMultiplet smGroup := ⟨![hwSUAntifund 3, hwTrivial], ![-4]⟩
def smDc    : ChiralMultiplet smGroup := ⟨![hwSUAntifund 3, hwTrivial], ![2]⟩
def smL     : ChiralMultiplet smGroup := ⟨![hwTrivial, hwSUFund], ![-3]⟩
def smEc    : ChiralMultiplet smGroup := ⟨![hwTrivial, hwTrivial], ![6]⟩
def smNuR   : ChiralMultiplet smGroup := ⟨![hwTrivial, hwTrivial], ![0]⟩
def smHiggs : ScalarMultipletSpec smGroup 0 := ⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩

/-- Three-generation SM chiral fermion spectrum (15 multiplets) in species-grouped canonical order. -/
def sm3GenFermions : List (ChiralMultiplet smGroup) :=
  List.replicate 3 smQ ++ List.replicate 3 smUc ++ List.replicate 3 smDc ++
  List.replicate 3 smL ++ List.replicate 3 smEc

def sm3GenModel : LieModelSpec := ⟨smGroup, 0, sm3GenFermions, [], [smHiggs]⟩
def sm3Gen1NuRModel : LieModelSpec := ⟨smGroup, 0, sm3GenFermions ++ [smNuR], [], [smHiggs]⟩
def sm3Gen2NuRModel : LieModelSpec := ⟨smGroup, 0, sm3GenFermions ++ List.replicate 2 smNuR, [], [smHiggs]⟩
def sm3Gen3NuRModel : LieModelSpec := ⟨smGroup, 0, sm3GenFermions ++ List.replicate 3 smNuR, [], [smHiggs]⟩
def sm3Gen3NuRDiracModel : LieModelSpec :=
  ⟨smBmLGroup, 0,
   List.replicate 3 ⟨![hwSUFund, hwSUFund], ![1, 1]⟩ ++
   List.replicate 3 ⟨![hwSUAntifund 3, hwTrivial], ![-4, -1]⟩ ++
   List.replicate 3 ⟨![hwSUAntifund 3, hwTrivial], ![2, -1]⟩ ++
   List.replicate 3 ⟨![hwTrivial, hwSUFund], ![-3, -3]⟩ ++
   List.replicate 3 ⟨![hwTrivial, hwTrivial], ![6, 3]⟩ ++
   List.replicate 3 ⟨![hwTrivial, hwTrivial], ![0, 3]⟩,
   [], [⟨false, ![hwTrivial, hwSUFund], ![3, 0], Fin.elim0⟩]⟩

private def so10Sc10   : ScalarMultipletSpec so10Group 0 := ⟨true, ![hwSO10_10], Fin.elim0, Fin.elim0⟩
private def so10Sc16   : ScalarMultipletSpec so10Group 0 := ⟨false, ![hwSO10Spinor], Fin.elim0, Fin.elim0⟩
private def so10Sc45   : ScalarMultipletSpec so10Group 0 := ⟨true, ![hwSO10_45], Fin.elim0, Fin.elim0⟩
private def so10Sc126b : ScalarMultipletSpec so10Group 0 := ⟨false, ![hwSO10_126bar], Fin.elim0, Fin.elim0⟩
private def so10Sc210  : ScalarMultipletSpec so10Group 0 := ⟨true, ![hwSO10_210], Fin.elim0, Fin.elim0⟩
private def so10F3     : List (ChiralMultiplet so10Group) := List.replicate 3 ⟨![hwSO10Spinor], Fin.elim0⟩

/-- Unbroken `SO(10)` three-generation chiral spinor (`3 × 16`, no scalars → `.cannotScore`). -/
def so10ThreeGenModel : LieModelSpec := ⟨so10Group, 0, so10F3, [], []⟩
/-- Realistic broken 3-gen `SO(10)` (`3 × 16 + 10_H + 126̄_H + 45_H`, renormalizable seesaw).
Note: the `SO(10)` `10_H + 126̄_H + 45_H` path to `G_{3221}` has a tachyonic vacuum at tree level
and requires one-loop corrections to stabilize (Bertolini, Di Luzio, and Malinský 2010); this is
covered by the Standard-Model-preserving vacuum assumption. -/
def so10Realistic3Gen : LieModelSpec := ⟨so10Group, 0, so10F3, [], [so10Sc10, so10Sc126b, so10Sc45]⟩
/-- Realistic broken 3-gen `SO(10)` (`3 × 16 + 10_H + 126̄_H + 210_H`, minimal renormalizable `210_H`). -/
def so10Realistic210_3Gen : LieModelSpec := ⟨so10Group, 0, so10F3, [], [so10Sc10, so10Sc126b, so10Sc210]⟩
/-- Witten 1980 radiative two-loop 3-gen `SO(10)` (`3 × 16 + 10_H + 16_H + 45_H`). Note: the
`SO(10)` `10_H + 16_H + 45_H` path to `G_{3221}` has a tachyonic vacuum at tree level and requires
one-loop corrections to stabilize (Bertolini, Di Luzio, and Malinský 2010); this is covered by
the Standard-Model-preserving vacuum assumption. -/
def so10Witten3Gen : LieModelSpec := ⟨so10Group, 0, so10F3, [], [so10Sc10, so10Sc16, so10Sc45]⟩

private def su5F5b : ChiralMultiplet su5Group := ⟨![hwSUAntifund 5], Fin.elim0⟩
private def su5F10 : ChiralMultiplet su5Group := ⟨![hwSUAntisym2], Fin.elim0⟩
private def su5F1  : ChiralMultiplet su5Group := ⟨![hwTrivial], Fin.elim0⟩
private def su5S5  : ScalarMultipletSpec su5Group 0 := ⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩
private def su5S24 : ScalarMultipletSpec su5Group 0 := ⟨true, ![hwSUAdjoint 5], Fin.elim0, Fin.elim0⟩

/-- Broken 3-gen minimal `SU(5)` (`3 × (5̄ + 10) + 5_H + 24_H`, `U(1)_{B-L}` conserved → Stage 1 FAIL). -/
def su5Broken3Gen : LieModelSpec := ⟨su5Group, 0, List.replicate 3 su5F5b ++ List.replicate 3 su5F10, [], [su5S5, su5S24]⟩
/-- Broken 3-gen `SU(5)` with `2` sterile singlets (`3 × (5̄ + 10) + 2 × 1_F + 5_H + 24_H`). -/
def su5Broken2NuR3Gen : LieModelSpec := ⟨su5Group, 0, List.replicate 3 su5F5b ++ List.replicate 3 su5F10 ++ List.replicate 2 su5F1, [], [su5S5, su5S24]⟩
/-- Broken 3-gen `SU(5)` with `3` sterile singlets (`3 × (5̄ + 10) + 3 × 1_F + 5_H + 24_H`). -/
def su5Broken3NuR3Gen : LieModelSpec := ⟨su5Group, 0, List.replicate 3 su5F5b ++ List.replicate 3 su5F10 ++ List.replicate 3 su5F1, [], [su5S5, su5S24]⟩
/-- Duplicate-free three-generation benchmark menu (12 models: 5 SM + 4 `SO(10)` + 3 `SU(5)`). -/
def threeGenBenchmarkModels : List LieModelSpec :=
  [sm3GenModel, sm3Gen1NuRModel, sm3Gen2NuRModel, sm3Gen3NuRModel, sm3Gen3NuRDiracModel,
   so10ThreeGenModel, so10Realistic3Gen, so10Realistic210_3Gen, so10Witten3Gen,
   su5Broken3Gen, su5Broken2NuR3Gen, su5Broken3NuR3Gen]
/-- Full 14-model benchmark menu pairing 1-gen references with all 12 three-gen models. -/
def fullDiagnosticBenchmarkMenu : List LieModelSpec := [sm1GenNuRModel, so10Realistic1Gen] ++ threeGenBenchmarkModels
/-! ## 2. Anomaly Freedom, Stored-Certificate SM & Certified GUT Verdicts, and Seesaw Rank-1 No-Go -/
/-- All twelve three-generation benchmark models are anomaly-free (`IsReductiveAnomalyFree`). -/
theorem threeGen_models_anomalyFree :
    IsReductiveAnomalyFree sm3GenModel.gauge sm3GenModel.fermions ∧ IsReductiveAnomalyFree sm3Gen1NuRModel.gauge sm3Gen1NuRModel.fermions ∧
    IsReductiveAnomalyFree sm3Gen2NuRModel.gauge sm3Gen2NuRModel.fermions ∧ IsReductiveAnomalyFree sm3Gen3NuRModel.gauge sm3Gen3NuRModel.fermions ∧
    IsReductiveAnomalyFree sm3Gen3NuRDiracModel.gauge sm3Gen3NuRDiracModel.fermions ∧ IsReductiveAnomalyFree so10ThreeGenModel.gauge so10ThreeGenModel.fermions ∧
    IsReductiveAnomalyFree so10Realistic3Gen.gauge so10Realistic3Gen.fermions ∧ IsReductiveAnomalyFree so10Realistic210_3Gen.gauge so10Realistic210_3Gen.fermions ∧
    IsReductiveAnomalyFree so10Witten3Gen.gauge so10Witten3Gen.fermions ∧ IsReductiveAnomalyFree su5Broken3Gen.gauge su5Broken3Gen.fermions ∧
    IsReductiveAnomalyFree su5Broken2NuR3Gen.gauge su5Broken2NuR3Gen.fermions ∧ IsReductiveAnomalyFree su5Broken3NuR3Gen.gauge su5Broken3NuR3Gen.fermions := by
  have hSO : IsReductiveAnomalyFree so10Group so10F3 :=
    isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    hSO, hSO, hSO, hSO, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Sparse 3-term Type-I integer row combination `2·(L_l ν_R H) - 1·(ν_R ν_R) - 2·(H) = 2 e_l`. -/
def typeISparseRowComb (m : LieModelSpec) (lIdx nuRIdx : ℕ) : List ℤ :=
  let n := m.fermions.length + m.scalars.length; let rows := opConstraintRows m [0]
  let iD := rows.idxOf (buildIntRow n [(lIdx, 1), (nuRIdx, 1), (m.fermions.length, 1)])
  let iM := rows.idxOf (buildIntRow n [(nuRIdx, 1), (nuRIdx, 1)])
  let iH := rows.idxOf (buildIntRow n [(m.fermions.length, 1)])
  (List.range rows.length).map fun idx =>
    (if idx == iD then (2 : ℤ) else 0) + (if idx == iM then (-1 : ℤ) else 0) + (if idx == iH then (-2 : ℤ) else 0)

def sm3GenU1LFermionWitness : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1]
def sm3GenDiracU1LFermionWitness : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, -1, -1]

/-- **Two-Sided Certified Lepton-Number & GUT Branching Verification for All 3-Gen Models.** -/
theorem threeGen_lepton_number_and_gut_certificates :
    (RenormOpsPreserveU1L sm3GenModel (fun i => sm3GenU1LFermionWitness.getD i 0) (fun j => ([0] : List ℤ).getD j 0) ∧
      ∀ l ∈ ([9, 10, 11] : List ℕ), 0 < sm3GenU1LFermionWitness.getD l 0) ∧
    (RenormOpsPreserveU1L sm3Gen3NuRDiracModel (fun i => sm3GenDiracU1LFermionWitness.getD i 0) (fun j => ([0] : List ℤ).getD j 0) ∧
      ⟨9, 15, .scalar 0⟩ ∈ sm3Gen3NuRDiracModel.compiledYukawas ∧ ⟨15, 15, .bare⟩ ∉ sm3Gen3NuRDiracModel.compiledYukawas) ∧
    (∀ l ∈ ([9, 10, 11] : List ℕ),
      checkIntRowComb (opConstraintRows sm3Gen1NuRModel [0]) (typeISparseRowComb sm3Gen1NuRModel l 15) (majoranaTargetVec 17 l l) = true ∧
      checkIntRowComb (opConstraintRows sm3Gen2NuRModel [0]) (typeISparseRowComb sm3Gen2NuRModel l 15) (majoranaTargetVec 18 l l) = true ∧
      checkIntRowComb (opConstraintRows sm3Gen3NuRModel [0]) (typeISparseRowComb sm3Gen3NuRModel l 15) (majoranaTargetVec 19 l l) = true) ∧
    (∀ (G : Type) [AddCommGroup G] (qF qS : ℕ → G),
      RenormOpsPreserveAbelian sm3Gen3NuRModel qF qS → qS 0 = 0 →
      qF 9 + qF 9 = 0 ∧ qF 10 + qF 10 = 0 ∧ qF 11 + qF 11 = 0) ∧
    ((translateLieModel so10ThreeGenModel).isTranslated = false ∧
     translateLieModel so10Realistic3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
     translateLieModel so10Realistic210_3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
     translateLieModel so10Witten3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
     translateLieModel su5Broken3Gen = .translated ⟨.exactZeroDials, .noMassAtAnyRenormOrder, gutBreakingProtonStatus, .forbidden, gutTripletVevPred⟩ 0 1 ∧
     translateLieModel su5Broken2NuR3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_R / neutrino mass scale (assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
     translateLieModel su5Broken3NuR3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_R / neutrino mass scale (assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2) := by
  have hU1_sm3 : checksRenormOpsPreserveU1L sm3GenModel sm3GenU1LFermionWitness [0] = true := by decide +kernel
  have hU1_dir : checksRenormOpsPreserveU1L sm3Gen3NuRDiracModel sm3GenDiracU1LFermionWitness [0] = true := by decide +kernel
  have hCert1 : ∀ l ∈ ([9, 10, 11] : List ℕ), checkIntRowComb (opConstraintRows sm3Gen1NuRModel [0]) (typeISparseRowComb sm3Gen1NuRModel l 15) (majoranaTargetVec 17 l l) = true := by decide +kernel
  have hCert2 : ∀ l ∈ ([9, 10, 11] : List ℕ), checkIntRowComb (opConstraintRows sm3Gen2NuRModel [0]) (typeISparseRowComb sm3Gen2NuRModel l 15) (majoranaTargetVec 18 l l) = true := by decide +kernel
  have hCert3 : ∀ l ∈ ([9, 10, 11] : List ℕ), checkIntRowComb (opConstraintRows sm3Gen3NuRModel [0]) (typeISparseRowComb sm3Gen3NuRModel l 15) (majoranaTargetVec 19 l l) = true := by decide +kernel
  have ⟨_, _, _, _, _, hAF6, hAF7, hAF8, hAF9, hAF10, hAF11, hAF12⟩ := threeGen_models_anomalyFree
  have hGUT : (translateLieModel so10ThreeGenModel).isTranslated = false ∧
      translateLieModel so10Realistic3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
      translateLieModel so10Realistic210_3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
      translateLieModel so10Witten3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_{B-L} / M_R (B-L breaking & neutrino mass scale; assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
      translateLieModel su5Broken3Gen = .translated ⟨.exactZeroDials, .noMassAtAnyRenormOrder, gutBreakingProtonStatus, .forbidden, gutTripletVevPred⟩ 0 1 ∧
      translateLieModel su5Broken2NuR3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_R / neutrino mass scale (assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 ∧
      translateLieModel su5Broken3NuR3Gen = .translated ⟨.exactZeroDials, .majoranaAllowed, gutBreakingProtonStatus, .allowedFreeParams "M_R / neutrino mass scale (assuming SM-preserving vacuum)" 1, gutTripletVevPred⟩ 0 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold translateLieModel; rw [decide_eq_true hAF6]; decide +kernel
    · unfold translateLieModel; rw [decide_eq_true hAF7]; decide +kernel
    · unfold translateLieModel; rw [decide_eq_true hAF8]; decide +kernel
    · unfold translateLieModel; rw [decide_eq_true hAF9]; decide +kernel
    · unfold translateLieModel; rw [decide_eq_true hAF10]; decide +kernel
    · unfold translateLieModel; rw [decide_eq_true hAF11]; decide +kernel
    · unfold translateLieModel; rw [decide_eq_true hAF12]; decide +kernel
  refine ⟨⟨leptonNumberWitness_satisfies_renormOpsPreserveU1L _ _ _ hU1_sm3, by decide⟩,
    ⟨leptonNumberWitness_satisfies_renormOpsPreserveU1L _ _ _ hU1_dir, by decide +kernel, by decide +kernel⟩,
    fun l hl => ⟨hCert1 l hl, hCert2 l hl, hCert3 l hl⟩, fun G _ qF qS hPres hH => ?_, hGUT⟩
  have hFix : ∀ j ∈ ([0] : List ℕ), qS j = 0 := fun j hj => by rw [List.mem_singleton.mp hj]; exact hH
  have h19 : sm3Gen3NuRModel.fermions.length + sm3Gen3NuRModel.scalars.length = 19 := rfl
  exact ⟨intRowComb_rules_out_all_abelian_symmetries sm3Gen3NuRModel [0] 9 9 _ qF qS hPres hFix (by decide) (by decide) (h19 ▸ hCert3 9 (by decide)),
    intRowComb_rules_out_all_abelian_symmetries sm3Gen3NuRModel [0] 10 10 _ qF qS hPres hFix (by decide) (by decide) (h19 ▸ hCert3 10 (by decide)),
    intRowComb_rules_out_all_abelian_symmetries sm3Gen3NuRModel [0] 11 11 _ qF qS hPres hFix (by decide) (by decide) (h19 ▸ hCert3 11 (by decide))⟩

def seesawRank1Matrix (y : Fin 3 → ℝ) (invM : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => y i * (invM * y j)
def seesawRank2Matrix (y₁ y₂ : Fin 3 → ℝ) (invM₁ invM₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => y₁ i * (invM₁ * y₁ j) + y₂ i * (invM₂ * y₂ j)

/-- **Type-I Seesaw Rank-1 Oscillation No-Go Theorem:** any three linearly independent eigenvectors
of a single-`ν_R` seesaw matrix have at least two zero eigenvalues, ruling out two distinct nonzero
measured splittings `0 < Δm²_sol < Δm²_atm` in both normal and inverted orderings. -/
theorem seesaw_one_nuR_cannot_give_two_splittings (y : Fin 3 → ℝ) (invM : ℝ)
    (v : Fin 3 → (Fin 3 → ℝ)) (m : Fin 3 → ℝ) (hli : LinearIndependent ℝ v)
    (heig : ∀ k : Fin 3, (seesawRank1Matrix y invM).mulVec (v k) = m k • v k) :
    (∃ a b : Fin 3, a ≠ b ∧ m a = 0 ∧ m b = 0) ∧
    ¬ (m 0 ^ 2 ≠ m 1 ^ 2 ∧ m 1 ^ 2 ≠ m 2 ^ 2 ∧ m 0 ^ 2 ≠ m 2 ^ 2) := by
  have hmul : ∀ k : Fin 3, m k • v k = (invM * dotProduct y (v k)) • y := fun k => by
    rw [← heig k]; funext i; simp [seesawRank1Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hpair : ∀ a b : Fin 3, a ≠ b → m a = 0 ∨ m b = 0 := fun a b hab => by
    by_contra hne; rcases not_or.mp hne with ⟨hma, hmb⟩
    set ca : ℝ := invM * dotProduct y (v a); set cb : ℝ := invM * dotProduct y (v b)
    have hcb : cb ≠ 0 := fun h0 => hli.ne_zero b ((smul_eq_zero.mp (by rw [hmul b]; change cb • y = 0; rw [h0, zero_smul])).resolve_left hmb)
    let g : Fin 3 → ℝ := fun i => if i = a then cb * m a else if i = b then -(ca * m b) else 0
    have hsum : ∑ i : Fin 3, g i • v i = 0 := by
      have h1 : ∀ x : Fin 3, g x • v x = (if x = a then (cb * m a) • v a else 0) + (if x = b then (-(ca * m b)) • v b else 0) := fun x => by
        by_cases hxa : x = a
        · subst hxa; simp [g, hab]
        · by_cases hxb : x = b
          · subst hxb; simp [g, hxa]
          · simp [g, hxa, hxb]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [mul_smul cb (m a), neg_smul, mul_smul ca (m b), hmul a, hmul b]
      change cb • (ca • y) + -(ca • (cb • y)) = 0; rw [smul_smul, smul_smul, mul_comm cb ca, add_neg_cancel]
    have hga : g a = 0 := Fintype.linearIndependent_iff.mp hli g hsum a
    simp only [g, ↓reduceIte] at hga; exact mul_ne_zero hcb hma hga
  have htwo : ∃ a b : Fin 3, a ≠ b ∧ m a = 0 ∧ m b = 0 := by
    by_cases h0 : m 0 = 0
    · rcases hpair 1 2 (by decide) with h1 | h2; exact ⟨0, 1, by decide, h0, h1⟩; exact ⟨0, 2, by decide, h0, h2⟩
    · exact ⟨1, 2, by decide, (hpair 0 1 (by decide)).resolve_left h0, (hpair 0 2 (by decide)).resolve_left h0⟩
  refine ⟨htwo, fun hdist => ?_⟩; rcases htwo with ⟨a, b, hab, hma, hmb⟩; fin_cases a <;> fin_cases b <;> simp_all

theorem seesaw_two_nuR_realizes_two_splittings :
    ∃ (y₁ y₂ : Fin 3 → ℝ) (invM₁ invM₂ : ℝ) (v : Fin 3 → (Fin 3 → ℝ)) (m : Fin 3 → ℝ),
      LinearIndependent ℝ v ∧ (∀ k : Fin 3, (seesawRank2Matrix y₁ y₂ invM₁ invM₂).mulVec (v k) = m k • v k) ∧
      0 = m 0 ^ 2 ∧ m 0 ^ 2 < m 1 ^ 2 ∧ m 1 ^ 2 < m 2 ^ 2 := by
  refine ⟨![0, 1, 0], ![0, 0, 1], 1, 2, Pi.basisFun ℝ (Fin 3), ![0, 1, 2],
    (Pi.basisFun ℝ (Fin 3)).linearIndependent, ?_, by simp, by simp, by simp⟩
  intro k; fin_cases k <;> funext i <;> fin_cases i <;>
    simp [seesawRank2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.basisFun_apply]

/-! ## 3. One Joint Stage-1 `χ²` Test Across All Three Uniform Views -/

/-- Single uniform Stage-1 rule: hard one-sided limits (`hardLimitsOk`) must hold AND the joint
continuous `χ²` over all tested central-value readings (`dofTotal`) must satisfy
`χ² ≤ χ²_crit(dofTotal, α = 0.05)`. -/
def passesJointStage1 (hardLimitsOk : Bool) (chi2Total : ℚ) (dofTotal : ℕ) : Bool :=
  hardLimitsOk && (dofTotal == 0 || decide (chi2Total ≤ chi2CritOfDof dofTotal .alpha005))

/-- Pure-data benchmark report across all three uniform reading-set views under `lieModelEncoder`
and `passesJointStage1`, recording exact joint `(χ², dof, crit)` for View 2a, View 2b, and View 3. -/
structure ThreeGenModelReport where
  modelName                    : String
  rawBits                      : ℕ
  rleBits                      : ℕ
  descLenBits                  : ℕ
  alphaShare                   : ℚ
  scored                       : Bool
  directStage1Passes           : Bool
  directChanceFit              : ℚ
  headlineBeatsBaselineDirect  : Bool
  desertSuperKHardPasses       : Bool
  thresholdSuperKHardPasses    : Bool
  forcesYdEqYe                 : Bool
  noCKMDesertChi2              : ℚ
  noCKMDesertDof               : ℕ
  noCKMDesertCrit              : ℚ
  noCKMDesertStage1Passes      : Bool
  noCKMThresholdChi2           : ℚ
  noCKMThresholdDof            : ℕ
  noCKMThresholdCrit           : ℚ
  noCKMThresholdStage1Passes   : Bool
  noCKMChanceFit               : ℚ
  noCKMDesertBeatsBaseline     : Bool
  noCKMThresholdBeatsBaseline  : Bool
  noCKMDesertTestedDials       : ℕ
  noCKMDesertEffectiveDials    : ℕ
  noCKMThresholdTestedDials    : ℕ
  noCKMThresholdEffectiveDials : ℕ
  fullWithCKMChi2              : ℚ
  fullWithCKMDof               : ℕ
  fullWithCKMCrit              : ℚ
  fullWithCKMStage1Passes      : Bool
  fullWithCKMBeatsBaseline     : Bool
  ckmSensitivityNote           : String
  deriving DecidableEq, Repr

/-- Structural generation check (`≥ 3` chiral families: lepton doublets, `5̄`, or `16`). -/
def isThreeGenModel (m : LieModelSpec) : Bool :=
  if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
    let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
    3 ≤ (m.fermions.filter fun f => suNormPart 3 (f.reps i3) == List.replicate 3 0 && (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 1).length
  else if h5 : m.gauge = su5Group then
    3 ≤ (m.fermions.filter fun f => classifySU5Rep (f.reps ⟨0, by rw [h5]; decide⟩) == some .r5bar).length
  else if h10 : m.gauge = so10Group then
    3 ≤ (m.fermions.filter fun f => classifySO10Rep (f.reps ⟨0, by rw [h10]; decide⟩) == some .r16).length
  else false

/-- Computable 3-generation Type-I seesaw rank-1 oscillation check (`seesaw_one_nuR_cannot_give_two_splittings`):
a 3-gen SM or `SU(5)` model with only a single sterile singlet `ν_R` and no Type-II scalar or
Type-III fermion triplet has rank `≤ 1` and cannot produce two distinct nonzero mass splittings. -/
def hasEnoughSterileSingletsFor3GenOsc (m : LieModelSpec) : Bool :=
  if !isThreeGenModel m then true
  else if hF : m.gauge.simpleFactors = [.su 3, .su 2] then
    if hU : 1 ≤ m.gauge.numU1 then
      let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
      let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
      let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
      let isTriv3 (lam : HighestWeight) : Bool := suNormPart 3 lam == List.replicate 3 0
      let twoI (lam : HighestWeight) : ℕ := (suDynkinLabels 2 lam).getD 0 0
      let nSterile := (m.fermions.filter fun f => isTriv3 (f.reps i3) && twoI (f.reps i2) == 0 && f.u1Charges u0 == 0).length
      let hasTypeII := m.scalars.any fun s => !s.isReal && isTriv3 (s.reps i3) && twoI (s.reps i2) == 2
      let hasTypeIII := m.fermions.any fun f => isTriv3 (f.reps i3) && twoI (f.reps i2) == 2 && f.u1Charges u0 == 0
      !(nSterile == 1 && !hasTypeII && !hasTypeIII)
    else true
  else if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    let nSterile := (m.fermions.filter fun f => classifySU5Rep (f.reps i0) == some .r1).length
    let hasTypeII := m.scalars.any fun s => let t := classifySU5Rep (s.reps i0); t == some .r15 || t == some .r15bar
    let hasTypeIII := m.fermions.any fun f => classifySU5Rep (f.reps i0) == some .r24
    !(nSterile == 1 && !hasTypeII && !hasTypeIII)
  else true

def ckmSensitivityDesc3Gen : String :=
  "allPredictedWithCKM: adds exact CKM first-row chi2_min ≈ 5.12 (1 dof) to the joint Stage-1 chi2 test (passes jointly alongside neutrality and M_W, while failing alone on 1 dof > 3.84); modelInferred and sensitive to nuclear radiative corrections in |V_ud|."
def ckmNotApplicableDesc1Gen : String := "1-generation diagnostic reference (3-generation CKM unitarity not applicable)."
def unbrokenGUTNote : String := "Unbroken GUT (no symmetry-breaking Higgs sector): cannotScore."

/-- Build a `ThreeGenModelReport` purely from `translateLieModel m`, `evalGUTExtendedGate m`,
`isThreeGenModel m`, `hasEnoughSterileSingletsFor3GenOsc m`, and `descriptionLength m`, using ONE
joint Stage-1 `χ²` test per view. -/
def mkThreeGenReport (name : String) (m : LieModelSpec) : ThreeGenModelReport :=
  let share := modelAlphaShare preRegisteredAlpha m; let ext := evalGUTExtendedGate m; let is3Gen := isThreeGenModel m
  match translateLieModel m with
  | .cannotScore _ =>
      ⟨name, rawDescriptionLength m, rleDescriptionLength m, descriptionLength m, share, false, false, 1, false,
       ext.desertSuperKHardPasses, ext.thresholdSuperKHardPasses, ext.forcesYdEqYe,
       0, 0, 0, false, 0, 0, 0, false, 1, false, false, 0, 0, 0, 0, 0, 0, 0, false, false,
       if is3Gen then unbrokenGUTNote else ckmNotApplicableDesc1Gen⟩
  | .translated sig _ extraFreeParams =>
      let directHardLimitsOk := passesDirectGroupTheoryGate sig && hasEnoughSterileSingletsFor3GenOsc m
      let chargeDials := sig.chargeNeutrality.directDials; let directCF := sig.chargeNeutrality.unitBoxChanceFit
      let neutChi2 := sig.chargeNeutrality.publishedChi2; let neutDof := sig.chargeNeutrality.testedDof
      let hasCustodialMW := sig.custodialRho == .custodialDoubletsOnly
      let ewDials : ℕ := match sig.custodialRho with | .custodialDoubletsOnly => 0 | .allowedExtraVevDial _ => 1 | .noElectroweakSector => 0
      let extraScalesDesert : ℕ := extraFreeParams - (if ext.isGUT then sig.protonDecay.paramCount else 0)
      let extraScalesThreshold : ℕ := extraScalesDesert - (if m.gauge == so10Group then ext.extraThresholdDialUsed else 0)
      let directS1 := passesJointStage1 directHardLimitsOk neutChi2 neutDof
      let mwChi2 : ℚ := if hasCustodialMW then awramikMWChi2Rat else 0; let mwDof : ℕ := if hasCustodialMW then 1 else 0
      let desertChi2 : ℚ := neutChi2 + mwChi2 + ext.desertGaugeChi2 + ext.massRatioChi2
      let desertDof : ℕ := neutDof + mwDof + ext.desertGaugeDof + ext.massRatioDof
      let threshChi2 : ℚ := neutChi2 + mwChi2 + ext.thresholdGaugeChi2 + ext.massRatioChi2
      let threshDof : ℕ := neutDof + mwDof + ext.thresholdGaugeDof + ext.massRatioDof
      let fullChi2 : ℚ := threshChi2 + if is3Gen then ckmFirstRowChi2MinRat else 0
      let fullDof : ℕ := threshDof + if is3Gen then 1 else 0
      let tdDesert := chargeDials + ewDials + (if ext.isGUT then 2 else 3)
      let tdThresh := chargeDials + ewDials + (if ext.isGUT then 2 + ext.extraThresholdDialUsed else 3)
      let noCKMDesertS1 := passesJointStage1 (directHardLimitsOk && ext.desertSuperKHardPasses) desertChi2 desertDof
      let noCKMThreshS1 := passesJointStage1 (directHardLimitsOk && ext.thresholdSuperKHardPasses) threshChi2 threshDof
      let fullWithCKMS1 := passesJointStage1 (directHardLimitsOk && ext.thresholdSuperKHardPasses) fullChi2 fullDof
      let noCKMCF := if hasCustodialMW then directCF * mw95CLPriorFraction else directCF
      ⟨name, rawDescriptionLength m, rleDescriptionLength m, descriptionLength m, share, true,
       directS1, directCF, directS1 && decide (directCF < share),
       ext.desertSuperKHardPasses, ext.thresholdSuperKHardPasses, ext.forcesYdEqYe,
       desertChi2, desertDof, chi2CritOfDof desertDof .alpha005, noCKMDesertS1,
       threshChi2, threshDof, chi2CritOfDof threshDof .alpha005, noCKMThreshS1,
       noCKMCF, noCKMDesertS1 && decide (noCKMCF < share), noCKMThreshS1 && decide (noCKMCF < share),
       tdDesert, tdDesert + extraScalesDesert, tdThresh, tdThresh + extraScalesThreshold,
       fullChi2, fullDof, chi2CritOfDof fullDof .alpha005, fullWithCKMS1, fullWithCKMS1 && decide (noCKMCF < share),
       if is3Gen then ckmSensitivityDesc3Gen else ckmNotApplicableDesc1Gen⟩

private abbrev cf0Lab : ℚ := ChargeNeutralityPred.exactZeroDials.unitBoxChanceFit

def rep1GenSMNuR         : ThreeGenModelReport := mkThreeGenReport "SM_1 + nu_R + H (1-gen)" sm1GenNuRModel
def rep1GenSO10Realistic : ThreeGenModelReport := mkThreeGenReport "SO(10) 16 + 10_H + 126bar_H + 45_H (1-gen)" so10Realistic1Gen
def rep3GenSM            : ThreeGenModelReport := mkThreeGenReport "SM_3 + H" sm3GenModel
def rep3GenSM1NuR        : ThreeGenModelReport := mkThreeGenReport "SM_3 + 1 nu_R + H" sm3Gen1NuRModel
def rep3GenSM2NuR        : ThreeGenModelReport := mkThreeGenReport "SM_3 + 2 nu_R + H" sm3Gen2NuRModel
def rep3GenSM3NuR        : ThreeGenModelReport := mkThreeGenReport "SM_3 + 3 nu_R + H" sm3Gen3NuRModel
def rep3GenSM3NuRDirac   : ThreeGenModelReport := mkThreeGenReport "SM_3 + 3 nu_R + H (Dirac, U(1)_{B-L})" sm3Gen3NuRDiracModel
def rep3GenSO10Unbroken  : ThreeGenModelReport := mkThreeGenReport "SO(10) 3 x 16 (unbroken)" so10ThreeGenModel
def rep3GenSO10Realistic : ThreeGenModelReport := mkThreeGenReport "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H" so10Realistic3Gen
def rep3GenSO10_210      : ThreeGenModelReport := mkThreeGenReport "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H" so10Realistic210_3Gen
def rep3GenSO10Witten    : ThreeGenModelReport := mkThreeGenReport "SO(10) 3 x 16 + 10_H + 16_H + 45_H (Witten 1980)" so10Witten3Gen
def rep3GenSU5Broken     : ThreeGenModelReport := mkThreeGenReport "SU(5) 3 x (5bar + 10) + 5_H + 24_H" su5Broken3Gen
def rep3GenSU5_2NuR      : ThreeGenModelReport := mkThreeGenReport "SU(5) 3 x (5bar + 10) + 2 x 1_F + 5_H + 24_H" su5Broken2NuR3Gen
def rep3GenSU5_3NuR      : ThreeGenModelReport := mkThreeGenReport "SU(5) 3 x (5bar + 10) + 3 x 1_F + 5_H + 24_H" su5Broken3NuR3Gen

def threeGenBenchmarkReports : List ThreeGenModelReport :=
  [rep3GenSM, rep3GenSM1NuR, rep3GenSM2NuR, rep3GenSM3NuR, rep3GenSM3NuRDirac,
   rep3GenSO10Unbroken, rep3GenSO10Realistic, rep3GenSO10_210, rep3GenSO10Witten,
   rep3GenSU5Broken, rep3GenSU5_2NuR, rep3GenSU5_3NuR]
def directOnlyWinners3Gen : List String := (threeGenBenchmarkReports.filter (·.headlineBeatsBaselineDirect)).map (·.modelName)
def allPredictedNoCKMDesertWinners3Gen : List String := (threeGenBenchmarkReports.filter (·.noCKMDesertBeatsBaseline)).map (·.modelName)
def allPredictedNoCKMThresholdWinners3Gen : List String := (threeGenBenchmarkReports.filter (·.noCKMThresholdBeatsBaseline)).map (·.modelName)
def allPredictedWithCKMWinners3Gen : List String := (threeGenBenchmarkReports.filter (·.fullWithCKMBeatsBaseline)).map (·.modelName)

/-- 100%-laboratory direct-readings `TranslatorVerdict` derived directly from `translateLieModel m`
and the 3-generation Type-I seesaw rank-1 oscillation check `hasEnoughSterileSingletsFor3GenOsc m`. -/
def threeGenDirectVerdict (m : LieModelSpec) : TranslatorVerdict :=
  match translateLieModel m with
  | .cannotScore reason => .cannotScore reason
  | .translated sig td es =>
      .scored td (td + es) sig.chargeNeutrality.testedDof sig.chargeNeutrality.publishedChi2
        (passesDirectGroupTheoryGate sig && hasEnoughSterileSingletsFor3GenOsc m) sig.chargeNeutrality.unitBoxChanceFit

/-- Exact `α = 0.05` Stage-1 direct-readings acceptance region in `Obs 3`, derived from `translateLieModel m`. -/
def threeGenDirectTube (m : LieModelSpec) : Set (Obs 3) := directNeutralityAcceptanceTube m

theorem threeGen_sm_and_unbroken_translations :
    translateLieModel sm3GenModel = .translated ⟨.exactZeroDials, .noMassAtAnyRenormOrder, .forbidden, .forbidden, .custodialDoubletsOnly⟩ 0 0 ∧
    translateLieModel sm3Gen1NuRModel = .translated ⟨.exactZeroDials, .majoranaAllowed, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 0 1 ∧
    translateLieModel sm3Gen2NuRModel = .translated ⟨.exactZeroDials, .majoranaAllowed, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 0 1 ∧
    translateLieModel sm3Gen3NuRModel = .translated ⟨.exactZeroDials, .majoranaAllowed, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 0 1 ∧
    translateLieModel sm3Gen3NuRDiracModel = .translated ⟨.oneFreeBmLDial, .diracOnly, .forbidden, .allowedFreeParams "M_R / neutrino mass scale" 1, .custodialDoubletsOnly⟩ 1 1 ∧
    translateLieModel so10ThreeGenModel = .cannotScore "SO(10) scalar sector lacks a GUT-breaking SM singlet (45_H, 54_H, or 210_H)" := by
  have ⟨hAF1, hAF2, hAF3, hAF4, hAF5, hAF6, _⟩ := threeGen_models_anomalyFree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold translateLieModel; rw [decide_eq_true hAF1]; decide +kernel
  · unfold translateLieModel; rw [decide_eq_true hAF2]; decide +kernel
  · unfold translateLieModel; rw [decide_eq_true hAF3]; decide +kernel
  · unfold translateLieModel; rw [decide_eq_true hAF4]; decide +kernel
  · unfold translateLieModel; rw [decide_eq_true hAF5]; decide +kernel
  · unfold translateLieModel; rw [decide_eq_true hAF6]; decide +kernel

/-- **Translator Agreement Theorem:** for every `m : LieModelSpec`, `mkThreeGenReport name m` and
`threeGenDirectVerdict m` agree identically with `translateLieModel m` and `evalGUTExtendedGate m`;
across all 14 models in `fullDiagnosticBenchmarkMenu`, `threeGenDirectVerdict m` equals
`directGroupTheoryVerdict m` everywhere except `sm3Gen1NuRModel`, where `seesaw_one_nuR_cannot_give_two_splittings`
flips the Stage-1 oscillation gate to `false`. -/
theorem threeGen_directVerdict_matches_translator :
    (∀ (name : String) (m : LieModelSpec),
      (mkThreeGenReport name m).scored = (translateLieModel m).isTranslated ∧
      (mkThreeGenReport name m).directStage1Passes = passesUniformFitGate (fun d => chi2CritOfDof d .alpha005) (threeGenDirectVerdict m) ∧
      (mkThreeGenReport name m).headlineBeatsBaselineDirect = beatsBaselineByMDL preRegisteredAlpha (fun d => chi2CritOfDof d .alpha005) m (threeGenDirectVerdict m) ∧
      (mkThreeGenReport name m).desertSuperKHardPasses = (evalGUTExtendedGate m).desertSuperKHardPasses ∧
      (mkThreeGenReport name m).thresholdSuperKHardPasses = (evalGUTExtendedGate m).thresholdSuperKHardPasses ∧
      (mkThreeGenReport name m).forcesYdEqYe = (evalGUTExtendedGate m).forcesYdEqYe) ∧
    (∀ m ∈ fullDiagnosticBenchmarkMenu,
      hasEnoughSterileSingletsFor3GenOsc m = (m != sm3Gen1NuRModel) ∧
      (m ≠ sm3Gen1NuRModel → threeGenDirectVerdict m = directGroupTheoryVerdict m)) ∧
    (directGroupTheoryVerdict sm3Gen1NuRModel = .scored 0 1 2 neutralityChi2ZeroDialRat true cf0Lab ∧
     threeGenDirectVerdict sm3Gen1NuRModel = .scored 0 1 2 neutralityChi2ZeroDialRat false cf0Lab) := by
  have h14 : ∀ m ∈ fullDiagnosticBenchmarkMenu, hasEnoughSterileSingletsFor3GenOsc m = (m != sm3Gen1NuRModel) := by
    have hraw : ∀ m ∈ fullDiagnosticBenchmarkMenu, m ≠ sm3Gen1NuRModel → (m != sm3Gen1NuRModel) = true :=
      fun _ _ h => bne_iff_ne.mpr h
    have hne : ∀ m₁ m₂ : LieModelSpec, m₁.gauge ≠ m₂.gauge ∨ m₁.fermions.length ≠ m₂.fermions.length ∨
        m₁.scalars.length ≠ m₂.scalars.length ∨ rawDescriptionLength m₁ ≠ rawDescriptionLength m₂ → m₁ ≠ m₂ := by
      intro m₁ m₂ h heq; subst heq; rcases h with h | h | h | h <;> exact h rfl
    intro m hm
    simp only [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inr (Or.inl (by decide))))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inr (Or.inl (by decide))))]; decide +kernel
    · simp only [bne_self_eq_false]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inr (Or.inl (by decide))))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inr (Or.inl (by decide))))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
    · rw [hraw _ (by simp [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels]) (hne _ _ (Or.inl (by decide)))]; decide +kernel
  have htr1 := threeGen_sm_and_unbroken_translations.2.1
  refine ⟨fun name m => ?_, fun m hm => ⟨h14 m hm, fun hne => ?_⟩, ?_⟩
  · unfold mkThreeGenReport threeGenDirectVerdict
    cases translateLieModel m with
    | cannotScore reason => simp [TranslationOutcome.isTranslated, passesUniformFitGate, beatsBaselineByMDL]
    | translated sig td es =>
        simp only [TranslationOutcome.isTranslated, passesJointStage1, passesUniformFitGate, beatsBaselineByMDL, true_and]
        cases hcn : sig.chargeNeutrality with
        | exactZeroDials | oneFreeBmLDial => simp [ChargeNeutralityPred.testedDof]
        | cannotQuantize _ => simp [passesDirectGroupTheoryGate, hcn]
  · have hok : hasEnoughSterileSingletsFor3GenOsc m = true := by rw [h14 m hm]; exact bne_iff_ne.mpr hne
    unfold threeGenDirectVerdict directGroupTheoryVerdict
    cases translateLieModel m <;> simp [TranslationOutcome.toTranslatorVerdict, hok]
  · unfold directGroupTheoryVerdict threeGenDirectVerdict; rw [htr1]; decide +kernel

/-- Exact `(rawBits, rleBits, descriptionLength)` table for all 14 benchmark models under `lieModelEncoder`. -/
theorem threeGen_exact_bit_lengths :
    (rawDescriptionLength sm1GenNuRModel, rleDescriptionLength sm1GenNuRModel, descriptionLength sm1GenNuRModel) = (127, 134, 128) ∧
    (rawDescriptionLength so10Realistic1Gen, rleDescriptionLength so10Realistic1Gen, descriptionLength so10Realistic1Gen) = (140, 144, 141) ∧
    (rawDescriptionLength sm3GenModel, rleDescriptionLength sm3GenModel, descriptionLength sm3GenModel) = (285, 139, 140) ∧
    (rawDescriptionLength sm3Gen1NuRModel, rleDescriptionLength sm3Gen1NuRModel, descriptionLength sm3Gen1NuRModel) = (289, 144, 145) ∧
    (rawDescriptionLength sm3Gen2NuRModel, rleDescriptionLength sm3Gen2NuRModel, descriptionLength sm3Gen2NuRModel) = (293, 146, 147) ∧
    (rawDescriptionLength sm3Gen3NuRModel, rleDescriptionLength sm3Gen3NuRModel, descriptionLength sm3Gen3NuRModel) = (297, 146, 147) ∧
    (rawDescriptionLength sm3Gen3NuRDiracModel, rleDescriptionLength sm3Gen3NuRDiracModel, descriptionLength sm3Gen3NuRDiracModel) = (371, 172, 173) ∧
    (rawDescriptionLength so10ThreeGenModel, rleDescriptionLength so10ThreeGenModel, descriptionLength so10ThreeGenModel) = (141, 62, 63) ∧
    (rawDescriptionLength so10Realistic3Gen, rleDescriptionLength so10Realistic3Gen, descriptionLength so10Realistic3Gen) = (222, 146, 147) ∧
    (rawDescriptionLength so10Realistic210_3Gen, rleDescriptionLength so10Realistic210_3Gen, descriptionLength so10Realistic210_3Gen) = (226, 150, 151) ∧
    (rawDescriptionLength so10Witten3Gen, rleDescriptionLength so10Witten3Gen, descriptionLength so10Witten3Gen) = (234, 158, 159) ∧
    (rawDescriptionLength su5Broken3Gen, rleDescriptionLength su5Broken3Gen, descriptionLength su5Broken3Gen) = (170, 100, 101) ∧
    (rawDescriptionLength su5Broken2NuR3Gen, rleDescriptionLength su5Broken2NuR3Gen, descriptionLength su5Broken2NuR3Gen) = (174, 106, 107) ∧
    (rawDescriptionLength su5Broken3NuR3Gen, rleDescriptionLength su5Broken3NuR3Gen, descriptionLength su5Broken3NuR3Gen) = (175, 106, 107) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def mkThreeGenReportEval (name : String) (rawBits rleBits descBits : ℕ)
    (ext : GUTExtendedGateVerdict) (is3Gen oscOk isSO10 : Bool)
    (tr : TranslationOutcome) : ThreeGenModelReport :=
  let share := preRegisteredAlpha * (2 : ℚ)⁻¹ ^ descBits
  match tr with
  | .cannotScore _ =>
      ⟨name, rawBits, rleBits, descBits, share, false, false, 1, false,
       ext.desertSuperKHardPasses, ext.thresholdSuperKHardPasses, ext.forcesYdEqYe,
       0, 0, 0, false, 0, 0, 0, false, 1, false, false, 0, 0, 0, 0, 0, 0, 0, false, false,
       if is3Gen then unbrokenGUTNote else ckmNotApplicableDesc1Gen⟩
  | .translated sig _ extraFreeParams =>
      let directHardLimitsOk := passesDirectGroupTheoryGate sig && oscOk
      let chargeDials := sig.chargeNeutrality.directDials; let directCF := sig.chargeNeutrality.unitBoxChanceFit
      let neutChi2 := sig.chargeNeutrality.publishedChi2; let neutDof := sig.chargeNeutrality.testedDof
      let hasCustodialMW := sig.custodialRho == .custodialDoubletsOnly
      let ewDials : ℕ := match sig.custodialRho with | .custodialDoubletsOnly => 0 | .allowedExtraVevDial _ => 1 | .noElectroweakSector => 0
      let extraScalesDesert : ℕ := extraFreeParams - (if ext.isGUT then sig.protonDecay.paramCount else 0)
      let extraScalesThreshold : ℕ := extraScalesDesert - (if isSO10 then ext.extraThresholdDialUsed else 0)
      let directS1 := passesJointStage1 directHardLimitsOk neutChi2 neutDof
      let mwChi2 : ℚ := if hasCustodialMW then 18225 / 19289 else 0; let mwDof : ℕ := if hasCustodialMW then 1 else 0
      let desertChi2 : ℚ := neutChi2 + mwChi2 + ext.desertGaugeChi2 + ext.massRatioChi2
      let desertDof : ℕ := neutDof + mwDof + ext.desertGaugeDof + ext.massRatioDof
      let threshChi2 : ℚ := neutChi2 + mwChi2 + ext.thresholdGaugeChi2 + ext.massRatioChi2
      let threshDof : ℕ := neutDof + mwDof + ext.thresholdGaugeDof + ext.massRatioDof
      let fullChi2 : ℚ := threshChi2 + if is3Gen then 2706025 / 528804 else 0
      let fullDof : ℕ := threshDof + if is3Gen then 1 else 0
      let tdDesert := chargeDials + ewDials + (if ext.isGUT then 2 else 3)
      let tdThresh := chargeDials + ewDials + (if ext.isGUT then 2 + ext.extraThresholdDialUsed else 3)
      let noCKMDesertS1 := passesJointStage1 (directHardLimitsOk && ext.desertSuperKHardPasses) desertChi2 desertDof
      let noCKMThreshS1 := passesJointStage1 (directHardLimitsOk && ext.thresholdSuperKHardPasses) threshChi2 threshDof
      let fullWithCKMS1 := passesJointStage1 (directHardLimitsOk && ext.thresholdSuperKHardPasses) fullChi2 fullDof
      let noCKMCF := if hasCustodialMW then directCF * mw95CLPriorFraction else directCF
      ⟨name, rawBits, rleBits, descBits, share, true,
       directS1, directCF, directS1 && decide (directCF < share),
       ext.desertSuperKHardPasses, ext.thresholdSuperKHardPasses, ext.forcesYdEqYe,
       desertChi2, desertDof, chi2CritOfDof desertDof .alpha005, noCKMDesertS1,
       threshChi2, threshDof, chi2CritOfDof threshDof .alpha005, noCKMThreshS1,
       noCKMCF, noCKMDesertS1 && decide (noCKMCF < share), noCKMThreshS1 && decide (noCKMCF < share),
       tdDesert, tdDesert + extraScalesDesert, tdThresh, tdThresh + extraScalesThreshold,
       fullChi2, fullDof, chi2CritOfDof fullDof .alpha005, fullWithCKMS1, fullWithCKMS1 && decide (noCKMCF < share),
       if is3Gen then ckmSensitivityDesc3Gen else ckmNotApplicableDesc1Gen⟩

private theorem mkThreeGenReport_eq (name : String) (isSO10 : Bool) {m : LieModelSpec}
    {rawBits rleBits descBits : ℕ} {ext : GUTExtendedGateVerdict}
    {is3Gen oscOk : Bool} {tr : TranslationOutcome}
    (hRaw : rawDescriptionLength m = rawBits)
    (hRle : rleDescriptionLength m = rleBits)
    (hDesc : descriptionLength m = descBits)
    (hExt : evalGUTExtendedGate m = ext)
    (h3g : isThreeGenModel m = is3Gen)
    (hOsc : hasEnoughSterileSingletsFor3GenOsc m = oscOk)
    (hSO10 : (m.gauge == so10Group) = isSO10)
    (hTr : translateLieModel m = tr) :
    mkThreeGenReport name m =
      mkThreeGenReportEval name rawBits rleBits descBits ext is3Gen oscOk isSO10 tr := by
  have hshare : modelAlphaShare preRegisteredAlpha m = preRegisteredAlpha * (2 : ℚ)⁻¹ ^ descBits := by
    change preRegisteredAlpha * (2 : ℚ)⁻¹ ^ descriptionLength m = _; rw [hDesc]
  unfold mkThreeGenReport mkThreeGenReportEval
  rw [hshare, hRaw, hRle, hDesc, hExt, h3g, hOsc, hSO10, hTr, awramikMWChi2Rat_exact.1, ckmFirstRowChi2MinRat_exact.1]

/-- **Kernel-Certified Three-Generation Occam Headline Theorem (One Joint Stage-1 `χ²` Per View):**
1. **View 1 (`directOnly`, 100% lab `rawDirect`, `171`-bit 0-dial / `103`-bit Dirac horizon):** `7`
   models beat baseline (`SU(5) + 2/3 ν_R` at `107`, `SM_3 + 2/3 ν_R` & `SO(10) 45_H` at `147`,
   `SO(10) 210_H` at `151`, Witten `SO(10)` at `159`); Dirac `SM_3 + 3 ν_R` (`173`) passes Stage 1
   (`1/121 ≤ 3.84`) without beating baseline (`173 > 103`).
2. **View 2 (`allPredictedNoCKM`):** desert leaves only `SM_3 + 2/3 ν_R` (`χ² ≈ 1.085`, `3` dof);
   `+1` intermediate threshold admits `SM_3 + 2/3 ν_R` and realistic `SO(10)` (`45_H`, `210_H`,
   `χ² = 17/121`, `2` dof) while ruling out Witten `SO(10)` (`χ² ≈ 5395.4`, `3` dof) and `SU(5)`
   (`χ² ≈ 5395.4` + Super-K `t_G < 5`).
3. **View 3 (`allPredictedWithCKM`, `+1` threshold):** under the single joint Stage-1 `χ²` test,
   `SM_3 + 2/3 ν_R` (`χ² ≈ 6.203 ≤ 9.49`, `4` dof) and two-scale `SO(10)` `45_H` / `210_H`
   (`χ² ≈ 5.258 ≤ 7.81`, `3` dof) PASS and BEAT BASELINE; Dirac `SM_3 + 3 ν_R` (`χ² ≈ 6.070 ≤ 7.81`,
   `3` dof) passes Stage 1 and fails Stage 2 MDL; Witten `SO(10)` and `SU(5)` fail (`χ² > 5400`),
   while CKM alone fails at `1` dof (`5.12 > 3.84`).
4. **Global Soundness:** Kraft inequality, infinite-tail union bound, and 100%-lab Lebesgue
   family-wise union bound `< ENNReal.ofReal (1/20)` under `lieModelEncoder`. -/
theorem threeGen_occam_headline_certified :
    (rep1GenSMNuR.descLenBits = 128 ∧ rep1GenSMNuR.headlineBeatsBaselineDirect = true ∧
     rep1GenSO10Realistic.descLenBits = 141 ∧ rep1GenSO10Realistic.headlineBeatsBaselineDirect = true ∧
     rep3GenSM.descLenBits = 140 ∧ rep3GenSM.headlineBeatsBaselineDirect = false ∧
     rep3GenSM1NuR.descLenBits = 145 ∧ rep3GenSM1NuR.headlineBeatsBaselineDirect = false ∧
     rep3GenSM2NuR.descLenBits = 147 ∧ rep3GenSM2NuR.headlineBeatsBaselineDirect = true ∧
     rep3GenSM3NuR.descLenBits = 147 ∧ rep3GenSM3NuR.headlineBeatsBaselineDirect = true ∧
     rep3GenSM3NuRDirac.descLenBits = 173 ∧ rep3GenSM3NuRDirac.directStage1Passes = true ∧ rep3GenSM3NuRDirac.headlineBeatsBaselineDirect = false ∧
     rep3GenSO10Unbroken.descLenBits = 63 ∧ rep3GenSO10Unbroken.scored = false ∧ rep3GenSO10Unbroken.headlineBeatsBaselineDirect = false ∧
     rep3GenSO10Realistic.descLenBits = 147 ∧ rep3GenSO10Realistic.descLenBits = rep3GenSM3NuR.descLenBits ∧ rep3GenSO10Realistic.headlineBeatsBaselineDirect = true ∧
     rep3GenSO10_210.descLenBits = 151 ∧ rep3GenSO10_210.headlineBeatsBaselineDirect = true ∧
     rep3GenSO10Witten.descLenBits = 159 ∧ rep3GenSO10Witten.headlineBeatsBaselineDirect = true ∧
     rep3GenSU5Broken.descLenBits = 101 ∧ rep3GenSU5Broken.directStage1Passes = false ∧ rep3GenSU5Broken.headlineBeatsBaselineDirect = false ∧
     rep3GenSU5_2NuR.descLenBits = 107 ∧ rep3GenSU5_2NuR.headlineBeatsBaselineDirect = true ∧
     rep3GenSU5_3NuR.descLenBits = 107 ∧ rep3GenSU5_3NuR.headlineBeatsBaselineDirect = true ∧
     rep3GenSU5_2NuR.descLenBits < rep3GenSM2NuR.descLenBits ∧
     directOnlyWinners3Gen =
       ["SM_3 + 2 nu_R + H", "SM_3 + 3 nu_R + H", "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H",
        "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H", "SO(10) 3 x 16 + 10_H + 16_H + 45_H (Witten 1980)",
        "SU(5) 3 x (5bar + 10) + 2 x 1_F + 5_H + 24_H", "SU(5) 3 x (5bar + 10) + 3 x 1_F + 5_H + 24_H"]) ∧
    (allPredictedNoCKMDesertWinners3Gen = ["SM_3 + 2 nu_R + H", "SM_3 + 3 nu_R + H"] ∧
     allPredictedNoCKMThresholdWinners3Gen =
       ["SM_3 + 2 nu_R + H", "SM_3 + 3 nu_R + H", "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H", "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H"] ∧
     rep3GenSM2NuR.noCKMThresholdTestedDials = 3 ∧ rep3GenSM2NuR.noCKMThresholdEffectiveDials = 4 ∧
     rep3GenSM3NuRDirac.noCKMThresholdStage1Passes = true ∧ rep3GenSM3NuRDirac.noCKMThresholdBeatsBaseline = false ∧
       rep3GenSM3NuRDirac.noCKMThresholdTestedDials = 4 ∧ rep3GenSM3NuRDirac.noCKMThresholdEffectiveDials = 5 ∧
     rep3GenSO10Realistic.noCKMDesertStage1Passes = false ∧ rep3GenSO10Realistic.noCKMThresholdBeatsBaseline = true ∧
       rep3GenSO10Realistic.noCKMThresholdTestedDials = 4 ∧ rep3GenSO10Realistic.noCKMThresholdEffectiveDials = 4 ∧
     rep3GenSO10_210.noCKMDesertStage1Passes = false ∧ rep3GenSO10_210.noCKMThresholdBeatsBaseline = true ∧
       rep3GenSO10_210.noCKMThresholdTestedDials = 4 ∧ rep3GenSO10_210.noCKMThresholdEffectiveDials = 4 ∧
     rep3GenSO10Witten.thresholdSuperKHardPasses = true ∧ rep3GenSO10Witten.forcesYdEqYe = true ∧ rep3GenSO10Witten.noCKMThresholdStage1Passes = false ∧
     rep3GenSU5_2NuR.thresholdSuperKHardPasses = false ∧ rep3GenSU5_2NuR.forcesYdEqYe = true ∧ rep3GenSU5_2NuR.noCKMThresholdStage1Passes = false ∧
     rep3GenSU5_3NuR.thresholdSuperKHardPasses = false ∧ rep3GenSU5_3NuR.forcesYdEqYe = true ∧ rep3GenSU5_3NuR.noCKMThresholdStage1Passes = false) ∧
    ((allPredictedWithCKMWinners3Gen =
        ["SM_3 + 2 nu_R + H", "SM_3 + 3 nu_R + H", "SO(10) 3 x 16 + 10_H + 126bar_H + 45_H", "SO(10) 3 x 16 + 10_H + 126bar_H + 210_H"] ∧
      rep3GenSM2NuR.fullWithCKMDof = 4 ∧ rep3GenSM2NuR.fullWithCKMChi2 = 7655311970177 / 1234212143076 ∧
        rep3GenSM2NuR.fullWithCKMCrit = 949 / 100 ∧ rep3GenSM2NuR.fullWithCKMStage1Passes = true ∧ rep3GenSM2NuR.fullWithCKMBeatsBaseline = true ∧
      rep3GenSM3NuR.fullWithCKMDof = 4 ∧ rep3GenSM3NuR.fullWithCKMChi2 = 7655311970177 / 1234212143076 ∧
        rep3GenSM3NuR.fullWithCKMStage1Passes = true ∧ rep3GenSM3NuR.fullWithCKMBeatsBaseline = true ∧
      rep3GenSM3NuRDirac.fullWithCKMDof = 3 ∧ rep3GenSM3NuRDirac.fullWithCKMChi2 = 7492110364481 / 1234212143076 ∧
        rep3GenSM3NuRDirac.fullWithCKMCrit = 781 / 100 ∧ rep3GenSM3NuRDirac.fullWithCKMStage1Passes = true ∧ rep3GenSM3NuRDirac.fullWithCKMBeatsBaseline = false ∧
      rep3GenSO10Realistic.fullWithCKMDof = 3 ∧ rep3GenSO10Realistic.fullWithCKMChi2 = 336418693 / 63985284 ∧
        rep3GenSO10Realistic.fullWithCKMCrit = 781 / 100 ∧ rep3GenSO10Realistic.fullWithCKMStage1Passes = true ∧ rep3GenSO10Realistic.fullWithCKMBeatsBaseline = true ∧
      rep3GenSO10_210.fullWithCKMDof = 3 ∧ rep3GenSO10_210.fullWithCKMChi2 = 336418693 / 63985284 ∧
        rep3GenSO10_210.fullWithCKMStage1Passes = true ∧ rep3GenSO10_210.fullWithCKMBeatsBaseline = true ∧
      rep3GenSO10Witten.fullWithCKMDof = 4 ∧ 5400 < rep3GenSO10Witten.fullWithCKMChi2 ∧ rep3GenSO10Witten.fullWithCKMStage1Passes = false ∧
      rep3GenSU5_2NuR.fullWithCKMDof = 4 ∧ 5400 < rep3GenSU5_2NuR.fullWithCKMChi2 ∧ rep3GenSU5_2NuR.fullWithCKMStage1Passes = false ∧
      rep3GenSU5_3NuR.fullWithCKMDof = 4 ∧ 5400 < rep3GenSU5_3NuR.fullWithCKMChi2 ∧ rep3GenSU5_3NuR.fullWithCKMStage1Passes = false) ∧
     hasModelInferredInput ckmTaggedDataset = true ∧
     Disjoint (Set.range ckmUnitarityMap) (chi2Ellipsoid ckmTaggedDataset.toMeasurementWithTh (chi2ThresholdRadius 1 .alpha005))) ∧
    ((fullDiagnosticBenchmarkMenu.map fun m => (2 : ℚ)⁻¹ ^ descriptionLength m).sum ≤ 1 ∧
     (∀ ext : List LieModelSpec, ext.Nodup → fullDiagnosticBenchmarkMenu.Disjoint ext →
       (ext.map (modelAlphaShare preRegisteredAlpha)).sum ≤ remainingAlpha preRegisteredAlpha fullDiagnosticBenchmarkMenu ∧
       ((fullDiagnosticBenchmarkMenu ++ ext).map (modelAlphaShare preRegisteredAlpha)).sum ≤ preRegisteredAlpha) ∧
     let winners := fullDiagnosticBenchmarkMenu.filter fun m =>
       beatsBaselineByMDL preRegisteredAlpha (fun d => chi2CritOfDof d .alpha005) m (threeGenDirectVerdict m)
     volume (chargeNeutralityUnitBox ∩ ⋃ m ∈ winners, threeGenDirectTube m) / volume chargeNeutralityUnitBox <
       ENNReal.ofReal (preRegisteredAlpha : ℝ)) := by
  have hα : (0 : ℚ) < preRegisteredAlpha := by norm_num [preRegisteredAlpha]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := threeGen_exact_bit_lengths
  simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hnd : fullDiagnosticBenchmarkMenu.Nodup := by
    apply List.Nodup.of_map rawDescriptionLength
    simp only [fullDiagnosticBenchmarkMenu, threeGenBenchmarkModels, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1]
    decide
  let smGate : GUTExtendedGateVerdict := ⟨false, true, true, 0, 0, 0, 0, "SM gauge group: 3 independent gauge couplings (no GUT unification constraint or X,Y proton decay)", false, 0, 0, 0⟩
  let so10G3221 : GUTExtendedGateVerdict := ⟨true, false, true, desertGaugeChi2MinRat, 1, 0, 0, "SO(10) intermediate G_3221 (t_G in [5.40, 5.62]) passes PDG 2024 + Super-K (+1 M_I dial)", false, 0, 0, 1⟩
  let su5Gate : GUTExtendedGateVerdict := ⟨true, false, false, desertGaugeChi2MinRat, 1, 0, 0, "SU(5) 5_H+24_H: desert and light-24_H (1,3,0)/(8,1,0) thresholds all fail PDG 2024 + Super-K (t_G < 5)", true, massRatioYdEqYeChi2Rat, 1, 1⟩
  have hgate : evalGUTExtendedGate sm1GenNuRModel = smGate ∧ evalGUTExtendedGate so10Realistic1Gen = so10G3221 ∧
      evalGUTExtendedGate sm3GenModel = smGate ∧ evalGUTExtendedGate sm3Gen1NuRModel = smGate ∧
      evalGUTExtendedGate sm3Gen2NuRModel = smGate ∧ evalGUTExtendedGate sm3Gen3NuRModel = smGate ∧
      evalGUTExtendedGate sm3Gen3NuRDiracModel = smGate ∧
      evalGUTExtendedGate so10ThreeGenModel = ⟨true, false, false, desertGaugeChi2MinRat, 1, 0, 0, "Unbroken SO(10): cannot score", false, 0, 0, 0⟩ ∧
      evalGUTExtendedGate so10Realistic3Gen = so10G3221 ∧
      evalGUTExtendedGate so10Realistic210_3Gen = ⟨true, false, true, desertGaugeChi2MinRat, 1, 0, 0, "SO(10) intermediate G_224 (t_G in [5.13, 5.31]) or G_3221 (t_G in [5.40, 5.62]) passes PDG 2024 + Super-K (+1 M_I dial)", false, 0, 0, 1⟩ ∧
      evalGUTExtendedGate so10Witten3Gen = ⟨true, false, true, desertGaugeChi2MinRat, 1, 0, 0, "SO(10) intermediate G_3221 (t_G in [5.40, 5.62]) passes PDG 2024 + Super-K (+1 M_I dial)", true, massRatioYdEqYeChi2Rat, 1, 1⟩ ∧
      evalGUTExtendedGate su5Broken3Gen = su5Gate ∧ evalGUTExtendedGate su5Broken2NuR3Gen = su5Gate ∧
      evalGUTExtendedGate su5Broken3NuR3Gen = su5Gate := by decide +kernel
  simp only [smGate, so10G3221, su5Gate, desertGaugeChi2MinRat_exact.1, massRatioYdEqYeChi2Rat_exact.1] at hgate
  obtain ⟨t1, t2, t3, t4, t5, t8⟩ := threeGen_sm_and_unbroken_translations
  have ⟨_, _, _, _, t0, _, _, _, _, _, t0b, _, _, _, _⟩ := translator_benchmark_suite
  have ⟨_, _, _, _, _, t9, t10, t11, t12, t13, t14⟩ := threeGen_lepton_number_and_gut_certificates
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hgate
  have hcfSound : ∀ m : LieModelSpec, 0 ≤ (threeGenDirectVerdict m).chanceFit ∧
      volume (chargeNeutralityUnitBox ∩ threeGenDirectTube m) / volume chargeNeutralityUnitBox ≤
        ENNReal.ofReal (((threeGenDirectVerdict m).chanceFit : ℚ) : ℝ) := fun m => by
    have hEq : (threeGenDirectVerdict m).chanceFit = (directGroupTheoryVerdict m).chanceFit := by
      unfold threeGenDirectVerdict directGroupTheoryVerdict; cases translateLieModel m <;> rfl
    rw [hEq, threeGenDirectTube]; exact directGroupTheoryVerdict_chanceFit_sound m
  have h3g : isThreeGenModel sm1GenNuRModel = false ∧ isThreeGenModel so10Realistic1Gen = false ∧
      isThreeGenModel sm3GenModel = true ∧ isThreeGenModel sm3Gen1NuRModel = true ∧
      isThreeGenModel sm3Gen2NuRModel = true ∧ isThreeGenModel sm3Gen3NuRModel = true ∧
      isThreeGenModel sm3Gen3NuRDiracModel = true ∧ isThreeGenModel so10ThreeGenModel = true ∧
      isThreeGenModel so10Realistic3Gen = true ∧ isThreeGenModel so10Realistic210_3Gen = true ∧
      isThreeGenModel so10Witten3Gen = true ∧ isThreeGenModel su5Broken3Gen = true ∧
      isThreeGenModel su5Broken2NuR3Gen = true ∧ isThreeGenModel su5Broken3NuR3Gen = true :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hosc : hasEnoughSterileSingletsFor3GenOsc sm1GenNuRModel = true ∧ hasEnoughSterileSingletsFor3GenOsc so10Realistic1Gen = true ∧
      hasEnoughSterileSingletsFor3GenOsc sm3GenModel = true ∧ hasEnoughSterileSingletsFor3GenOsc sm3Gen1NuRModel = false ∧
      hasEnoughSterileSingletsFor3GenOsc sm3Gen2NuRModel = true ∧ hasEnoughSterileSingletsFor3GenOsc sm3Gen3NuRModel = true ∧
      hasEnoughSterileSingletsFor3GenOsc sm3Gen3NuRDiracModel = true ∧ hasEnoughSterileSingletsFor3GenOsc so10ThreeGenModel = true ∧
      hasEnoughSterileSingletsFor3GenOsc so10Realistic3Gen = true ∧ hasEnoughSterileSingletsFor3GenOsc so10Realistic210_3Gen = true ∧
      hasEnoughSterileSingletsFor3GenOsc so10Witten3Gen = true ∧ hasEnoughSterileSingletsFor3GenOsc su5Broken3Gen = true ∧
      hasEnoughSterileSingletsFor3GenOsc su5Broken2NuR3Gen = true ∧ hasEnoughSterileSingletsFor3GenOsc su5Broken3NuR3Gen = true :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
     by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨tg1, tg2, tg3, tg4, tg5, tg6, tg7, tg8, tg9, tg10, tg11, tg12, tg13, tg14⟩ := h3g
  obtain ⟨os1, os2, os3, os4, os5, os6, os7, os8, os9, os10, os11, os12, os13, os14⟩ := hosc
  have hr1  : rep1GenSMNuR         = _ := mkThreeGenReport_eq _ false h1.1 h1.2.1 h1.2.2 g1 tg1 os1 (by decide) t0
  have hr2  : rep1GenSO10Realistic = _ := mkThreeGenReport_eq _ true  h2.1 h2.2.1 h2.2.2 g2 tg2 os2 (by decide) t0b
  have hr3  : rep3GenSM            = _ := mkThreeGenReport_eq _ false h3.1 h3.2.1 h3.2.2 g3 tg3 os3 (by decide) t1
  have hr4  : rep3GenSM1NuR        = _ := mkThreeGenReport_eq _ false h4.1 h4.2.1 h4.2.2 g4 tg4 os4 (by decide) t2
  have hr5  : rep3GenSM2NuR        = _ := mkThreeGenReport_eq _ false h5.1 h5.2.1 h5.2.2 g5 tg5 os5 (by decide) t3
  have hr6  : rep3GenSM3NuR        = _ := mkThreeGenReport_eq _ false h6.1 h6.2.1 h6.2.2 g6 tg6 os6 (by decide) t4
  have hr7  : rep3GenSM3NuRDirac   = _ := mkThreeGenReport_eq _ false h7.1 h7.2.1 h7.2.2 g7 tg7 os7 (by decide) t5
  have hr8  : rep3GenSO10Unbroken  = _ := mkThreeGenReport_eq _ true  h8.1 h8.2.1 h8.2.2 g8 tg8 os8 (by decide) t8
  have hr9  : rep3GenSO10Realistic = _ := mkThreeGenReport_eq _ true  h9.1 h9.2.1 h9.2.2 g9 tg9 os9 (by decide) t9
  have hr10 : rep3GenSO10_210      = _ := mkThreeGenReport_eq _ true  h10.1 h10.2.1 h10.2.2 g10 tg10 os10 (by decide) t10
  have hr11 : rep3GenSO10Witten    = _ := mkThreeGenReport_eq _ true  h11.1 h11.2.1 h11.2.2 g11 tg11 os11 (by decide) t11
  have hr12 : rep3GenSU5Broken     = _ := mkThreeGenReport_eq _ false h12.1 h12.2.1 h12.2.2 g12 tg12 os12 (by decide) t12
  have hr13 : rep3GenSU5_2NuR      = _ := mkThreeGenReport_eq _ false h13.1 h13.2.1 h13.2.2 g13 tg13 os13 (by decide) t13
  have hr14 : rep3GenSU5_3NuR      = _ := mkThreeGenReport_eq _ false h14.1 h14.2.1 h14.2.2 g14 tg14 os14 (by decide) t14
  refine ⟨?_, ?_, ?_, lieModel_kraft_sum_le_one hnd,
    fun ext hndE hdisj => infinite_menu_false_discovery_le_alpha hα.le hnd hndE hdisj,
    (twoStage_familyWise_chanceFit_le_alpha hα (fun d => chi2CritOfDof d .alpha005)
      hnd threeGenDirectVerdict chargeNeutralityUnitBox threeGenDirectTube
      (fun m _ => (hcfSound m).1) (fun m _ => (hcfSound m).2)).2⟩
  · simp only [directOnlyWinners3Gen, threeGenBenchmarkReports,
      hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14]; decide +kernel
  · simp only [allPredictedNoCKMDesertWinners3Gen, allPredictedNoCKMThresholdWinners3Gen, threeGenBenchmarkReports,
      hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14]; decide +kernel
  · refine ⟨?_, by decide +kernel, ckmUnitarity_params_and_fails_alpha005.2.2⟩
    simp only [allPredictedWithCKMWinners3Gen, threeGenBenchmarkReports,
      hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14]; decide +kernel

end EverythingIsALie.Foundations.Occam