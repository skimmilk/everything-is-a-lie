/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Translators.TwoLoopTopYukawaWindows
import EverythingIsALie.Foundations.Parameters.ElectroweakAndFlavorParameters
import EverythingIsALie.Foundations.Translators.GUTBreakingAndYukawa
import EverythingIsALie.Foundations.Occam.LieVsStructurelessBenchmarks

/-!
# Uniform Reading-Set Policy, GUT Running-Coupling & `M_X` Gates, `Y_d = Y_e` Ratios, and Exact `χ²` Components

1. **Uniform Reading-Set Policy (`ReadingSetRule`, `readingSetPolicyOf`):** every model faces every
   reading in the active rule (`directOnly`, `allPredictedNoCKM`, `allPredictedWithCKM`; no opt-outs).
2. **Desert & Two-Scale GUT Running:** `desertOneLoop_exact_params`, `desertGaugeChi2MinRat_exact`
   (`≈ 34.58`), `desert_singleScale_chi2_excluded`, `desert_running_MX_violates_superK`,
   `su5_24H_twoScale_excluded`, and `so10_twoScale_windows_and_witnesses`.
3. **Exact Continuous `χ²` Components & One-Sided `q_ν` Limits:** published PDG 2024 neutrality `χ²`
   on `2` readings (`17/121` 0-dial; `1/121` Dirac `B-L`), lab reactor (`1.5 × 10⁻¹²`, `rawDirect`)
   vs. astrophysical (`4 × 10⁻¹⁷`, `modelInferred`) `|q_ν/e|` limits, 2-loop Awramik `M_W`
   (`18225/19289`), CKM unitarity (`2706025/528804`), and `Y_d = Y_e` (`2191831489/406250`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Data EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Foundations.AutomatedTheorySearch

namespace EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
open EverythingIsALie.Gauge.RG

/-! ## 1. Fixed Uniform Reading-Set Policy -/

inductive ReadingSetRule where | directOnly | allPredictedNoCKM | allPredictedWithCKM deriving DecidableEq, Repr

structure ReadingSetPolicySpec where
  rule                  : ReadingSetRule
  includesModelInferred : Bool
  mdlBitHorizon         : ℕ
  includedReadings      : List String
  policyDesc            : String
  deriving DecidableEq, Repr

def readingSetPolicyOf : ReadingSetRule → ReadingSetPolicySpec
  | .directOnly => ⟨.directOnly, false, 171, ["ChargeNeutrality_LabReactor", "NeutrinoOscillations_2Splitting", "SuperK_FreeMX", "MEGII_MuToEGamma"],
      "100% laboratory rawDirect readings only (171-bit alpha = 0.05 horizon with GEMMA reactor |q_nu| <= 1.5e-12; 103-bit 1-dial Dirac horizon); direct readings alone cannot distinguish broken SU(5) + 2/3 nu_R from SM_3 + 2/3 nu_R."⟩
  | .allPredictedNoCKM => ⟨.allPredictedNoCKM, true, 182,
      ["ChargeNeutrality_LabReactor", "NeutrinoOscillations_2Splitting", "MEGII_MuToEGamma", "Awramik_2Loop_MW", "PDG2024_GaugeCouplings_RunningMX_SuperK", "FLAG_PDG2024_YdEqYe_MassRatio"],
      "Uniform rawDirect + modelInferred readings excluding 3-gen CKM unitarity (182-bit 0-dial / 114-bit Dirac horizon with Awramik M_W); every GUT is evaluated under both single-scale desert and +1 intermediate-threshold running."⟩
  | .allPredictedWithCKM => ⟨.allPredictedWithCKM, true, 182,
      ["ChargeNeutrality_LabReactor", "NeutrinoOscillations_2Splitting", "MEGII_MuToEGamma", "Awramik_2Loop_MW", "PDG2024_GaugeCouplings_RunningMX_SuperK", "FLAG_PDG2024_YdEqYe_MassRatio", "CKM_FirstRow_Unitarity"],
      "Adds modelInferred 3-gen CKM first-row unitarity (chi2_min ≈ 5.12 on 1 dof; fails alone at alpha = 0.05, enters the joint Stage-1 chi2 test; sensitive to nuclear radiative corrections in |V_ud|)."⟩

/-! ## 2. Single-Scale Desert Gauge Unification & Running-Derived `M_X` -/

theorem chi2_ge_of_linear_gap (D : RatMeasurement 3) (sigmaTh c : ℚ × ℚ × ℚ)
    (hth : ∀ i, 0 ≤ tripleToFin3 sigmaTh i) {y : Obs 3} {g : ℝ} (hg : 0 ≤ g)
    (hgap : g ≤ |∑ i : Fin 3, (tripleToFin3 c i : ℝ) * (y i - (D.mean i : ℝ))|) :
    g ^ 2 ≤ chi2 (ratMeasWithTheoryErr D sigmaTh hth) y * (chi2LinVar D sigmaTh c : ℝ) := by
  set M := ratMeasWithTheoryErr D sigmaTh hth
  have hchi_nn : 0 ≤ chi2 M y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := chi2Ellipsoid_linear_coord_bounds M (fun i => (tripleToFin3 c i : ℝ)) (Real.sqrt_nonneg _)
    (show chi2 M y ≤ Real.sqrt (chi2 M y) ^ 2 by rw [Real.sq_sqrt hchi_nn])
  have hvar : ∑ i : Fin 3, ((tripleToFin3 c i : ℝ) * M.sigma i) ^ 2 = (chi2LinVar D sigmaTh c : ℝ) := by
    simp only [chi2LinVar]; push_cast
    exact Finset.sum_congr rfl fun i _ => by dsimp only [M, ratMeasWithTheoryErr]; rw [mul_pow, Measurement.sigma_withTheoryError_sq]; rfl
  have hvar_nn : 0 ≤ (chi2LinVar D sigmaTh c : ℝ) := hvar ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : g ^ 2 ≤ (Real.sqrt (chi2 M y) * Real.sqrt (chi2LinVar D sigmaTh c : ℝ)) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; exact hgap.trans (hvar ▸ hcs))
  rwa [mul_pow, Real.sq_sqrt hchi_nn, Real.sq_sqrt hvar_nn] at hsq

def desertOrthVec : ℚ × ℚ × ℚ := (23 / 6, -(111 / 10), 109 / 15)
def desertOneLoopMap (x : Fin 2 → ℝ) : Obs 3 := fun i => x 0 + ((smBeta1Vec i : ℚ) : ℝ) * x 1
def D_Desert : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}

/-- Exact Cauchy–Schwarz `χ²` lower bound on the single-scale SM desert line (`dof = 1`, `broadResidualTh`). -/
def desertGaugeChi2MinRat : ℚ :=
  (chi2LinMid pdg2024GaugeTwoLoopRatMeas (0, 0, 0) desertOrthVec) ^ 2 /
    chi2LinVar pdg2024GaugeTwoLoopRatMeas broadResidualTh desertOrthVec

lemma desert_orth_annihilates (aG tG : ℝ) :
    ∑ i : Fin 3, (tripleToFin3 desertOrthVec i : ℝ) * (aG + ((smBeta1Vec i : ℚ) : ℝ) * tG) = 0 := by
  simp only [Fin.sum_univ_three, tripleToFin3, desertOrthVec, smBeta1Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

theorem desertOneLoop_exact_params :
    paramsOn desertOneLoopMap D_Desert = 2 ∧ predictionsOn desertOneLoopMap D_Desert = 1 ∧ volume (desertOneLoopMap '' D_Desert) = 0 := by
  have hDiff : Differentiable ℝ desertOneLoopMap := differentiable_pi.mpr fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiable).add
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiable).const_mul _)
  let π : Obs 3 → Obs 2 := fun y => ![y 0, y 1]
  have hπ : Differentiable ℝ π := differentiable_pi.mpr fun i => by fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) _).differentiable
  let U : Set (Obs 2) := {z | 0 < z 1 ∧ z 1 < z 0}
  have hOpenU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) (continuous_apply 0))
  have hnhds : π '' (desertOneLoopMap '' D_Desert) ∈ 𝓝 (![59, 30] : Obs 2) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num)) fun z ⟨hz1, hzlt⟩ => by
      let t : ℝ := (z 0 - z 1) * (15 / 109); let a : ℝ := z 1 + (19 / 6) * t
      refine ⟨desertOneLoopMap ![a, t], ⟨![a, t], ⟨by dsimp [a, t]; linarith, by dsimp [t]; linarith⟩, rfl⟩, funext fun i => ?_⟩
      fin_cases i
      · simp [π, desertOneLoopMap, smBeta1Vec, a, t]; ring
      · simp [π, desertOneLoopMap, smBeta1Vec, a, t]
  have hPar : paramsOn desertOneLoopMap D_Desert = 2 := le_antisymm
    (paramsOn_le_of_factorOn desertOneLoopMap hDiff.differentiableOn id fun _ hx => hx)
    (calc 2 = paramDim (π '' (desertOneLoopMap '' D_Desert)) := (paramDim_eq_of_mem_nhds hnhds).symm
      _ ≤ paramDim (desertOneLoopMap '' D_Desert) := paramDim_image_le _ hπ)
  exact ⟨hPar, by unfold predictionsOn; omega, volume_image_eq_zero_of_predictionsOn_pos (by unfold predictionsOn; omega)⟩

private lemma desert_chi2_lower_of_shift (sigmaTh : ℚ × ℚ × ℚ) (hth : ∀ i, 0 ≤ tripleToFin3 sigmaTh i) {eps lb : ℚ}
    (hgapPos : 0 ≤ -(chi2LinMid pdg2024GaugeTwoLoopRatMeas (0, 0, 0) desertOrthVec) - chi2LinErr2 (eps, eps, eps) desertOrthVec)
    (hlb : lb * chi2LinVar pdg2024GaugeTwoLoopRatMeas sigmaTh desertOrthVec ≤
      (-(chi2LinMid pdg2024GaugeTwoLoopRatMeas (0, 0, 0) desertOrthVec) - chi2LinErr2 (eps, eps, eps) desertOrthVec) ^ 2)
    (hvarPos : 0 < chi2LinVar pdg2024GaugeTwoLoopRatMeas sigmaTh desertOrthVec) (aG tG : ℝ) (δ : Fin 3 → ℝ) (hδ : ∀ i, |δ i| ≤ (eps : ℝ)) :
    (lb : ℝ) ≤ chi2 (ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas sigmaTh hth) (fun i => aG + ((smBeta1Vec i : ℚ) : ℝ) * tG + δ i) := by
  set gQ : ℚ := -(chi2LinMid pdg2024GaugeTwoLoopRatMeas (0, 0, 0) desertOrthVec) - chi2LinErr2 (eps, eps, eps) desertOrthVec
  have hsum : ∑ i : Fin 3, (tripleToFin3 desertOrthVec i : ℝ) * ((aG + ((smBeta1Vec i : ℚ) : ℝ) * tG + δ i) - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)) =
      (∑ i : Fin 3, (tripleToFin3 desertOrthVec i : ℝ) * δ i) - (chi2LinMid pdg2024GaugeTwoLoopRatMeas (0, 0, 0) desertOrthVec : ℝ) := by
    have h0 := desert_orth_annihilates aG tG
    simp only [Fin.sum_univ_three, chi2LinMid, tripleToFin3, desertOrthVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 ⊢; push_cast at h0 ⊢; linarith
  have hδb : |∑ i : Fin 3, (tripleToFin3 desertOrthVec i : ℝ) * δ i| ≤ (chi2LinErr2 (eps, eps, eps) desertOrthVec : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ => show |(tripleToFin3 desertOrthVec i : ℝ) * δ i| ≤ |(tripleToFin3 desertOrthVec i : ℝ)| * (eps : ℝ) by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg _)).trans_eq (by simp [Fin.sum_univ_three, chi2LinErr2, tripleToFin3, desertOrthVec])
  have habs_ge : (gQ : ℝ) ≤ |∑ i : Fin 3, (tripleToFin3 desertOrthVec i : ℝ) * ((aG + ((smBeta1Vec i : ℚ) : ℝ) * tG + δ i) - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ))| := by
    rw [hsum]; have hlo := (abs_le.mp hδb).1
    have hpos := le_abs_self ((∑ i : Fin 3, (tripleToFin3 desertOrthVec i : ℝ) * δ i) - (chi2LinMid pdg2024GaugeTwoLoopRatMeas (0, 0, 0) desertOrthVec : ℝ))
    simp only [gQ, Rat.cast_sub, Rat.cast_neg]; linarith
  have hcs := chi2_ge_of_linear_gap pdg2024GaugeTwoLoopRatMeas sigmaTh desertOrthVec hth (by exact_mod_cast hgapPos) habs_ge
  have hlbR : (lb : ℝ) * (chi2LinVar pdg2024GaugeTwoLoopRatMeas sigmaTh desertOrthVec : ℝ) ≤ (gQ : ℝ) ^ 2 := by exact_mod_cast hlb
  have hvpR : (0 : ℝ) < (chi2LinVar pdg2024GaugeTwoLoopRatMeas sigmaTh desertOrthVec : ℝ) := by exact_mod_cast hvarPos
  nlinarith

/-- Exact rational `desertGaugeChi2MinRat = 297538496820 / 8604585629` (`≈ 34.58 > χ²_crit(6, 0.05)`)
lower-bounds `chi2 pdg2024GaugeBroadThMeas` on every point of the single-scale SM desert line. -/
theorem desertGaugeChi2MinRat_exact :
    desertGaugeChi2MinRat = 297538496820 / 8604585629 ∧ chi2CritOfDof 6 .alpha005 < desertGaugeChi2MinRat ∧
    (∀ aG tG : ℝ, (desertGaugeChi2MinRat : ℝ) ≤ chi2 pdg2024GaugeBroadThMeas (desertOneLoopMap ![aG, tG])) :=
  ⟨by decide +kernel, by decide +kernel, fun aG tG => by
    have h := desert_chi2_lower_of_shift broadResidualTh broadResidualTh_nonneg (eps := 0) (lb := desertGaugeChi2MinRat)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) aG tG 0 (fun _ => by simp)
    rw [show desertOneLoopMap ![aG, tG] = fun i => aG + ((smBeta1Vec i : ℚ) : ℝ) * tG + (0 : Fin 3 → ℝ) i from funext fun i => by simp [desertOneLoopMap]]
    exact h⟩

/-- **Single-Scale Non-SUSY Desert Gauge Unification Exclusion (1-Loop & 2-Loop + Top-Yukawa).** -/
theorem desert_singleScale_chi2_excluded :
    (∀ aG tG : ℝ, ((813 : ℚ) : ℝ) ≤ chi2 pdg2024GaugeTightThMeas (desertOneLoopMap ![aG, tG]) ∧
      ((345 / 10 : ℚ) : ℝ) ≤ chi2 pdg2024GaugeBroadThMeas (desertOneLoopMap ![aG, tG])) ∧
    Disjoint (Set.range desertOneLoopMap) (chi2Ellipsoid pdg2024GaugeBroadThMeas (Real.sqrt (chi2Crit3_95 : ℝ))) ∧
    (∀ aG tG : ℝ, ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ (1 / 2 : ℝ)) →
      ((18 : ℚ) : ℝ) ≤ chi2 pdg2024GaugeBroadThMeas (fun i => desertOneLoopMap ![aG, tG] i + δ i) ∧
      (fun i => desertOneLoopMap ![aG, tG] i + δ i) ∉ chi2Ellipsoid pdg2024GaugeBroadThMeas (Real.sqrt (chi2Crit3_95 : ℝ))) ∧
    (∀ a : Fin 3,
      |twoLoopShift (fun j => (smBeta1Vec j : ℝ)) (matToReal smBeta2Matrix) (fun _ => (41 : ℝ)) ((43 / 10 : ℚ) : ℝ) a +
       twoLoopTopYukawaShift (fun j => (smTopYukawaCoeffs j : ℝ)) (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ)
         ((smBeta1Vec 2 : ℚ) : ℝ) (41 : ℝ) ((43 / 10 : ℚ) : ℝ) a| ≤ (1 / 2 : ℝ)) := by
  have hmap : ∀ aG tG : ℝ, desertOneLoopMap ![aG, tG] = fun i => aG + ((smBeta1Vec i : ℚ) : ℝ) * tG :=
    fun aG tG => funext fun i => by simp [desertOneLoopMap]
  have h1 : ∀ aG tG : ℝ, ((813 : ℚ) : ℝ) ≤ chi2 pdg2024GaugeTightThMeas (desertOneLoopMap ![aG, tG]) ∧
      ((345 / 10 : ℚ) : ℝ) ≤ chi2 pdg2024GaugeBroadThMeas (desertOneLoopMap ![aG, tG]) := fun aG tG => by
    have hT := desert_chi2_lower_of_shift tightResidualTh tightResidualTh_nonneg (eps := 0) (lb := 813)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) aG tG 0 (fun _ => by simp)
    rw [hmap]
    exact ⟨by simpa [pdg2024GaugeTightThMeas] using hT,
      ((Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (345 / 10 : ℚ) ≤ desertGaugeChi2MinRat)).trans (by simpa [hmap] using desertGaugeChi2MinRat_exact.2.2 aG tG)⟩
  refine ⟨h1, ?_, fun aG tG δ hδ => ?_, fun a => ?_⟩
  · rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]; rintro ⟨_, ⟨x, rfl⟩, hmem⟩
    have hB := (h1 (x 0) (x 1)).2
    rw [show desertOneLoopMap ![x 0, x 1] = desertOneLoopMap x from funext fun i => by simp [desertOneLoopMap]] at hB
    have hsq : chi2 pdg2024GaugeBroadThMeas (desertOneLoopMap x) ≤ (chi2Crit3_95 : ℝ) := by
      simpa [chi2Ellipsoid, Real.sq_sqrt (by norm_num [chi2Crit3_95] : (0 : ℝ) ≤ (chi2Crit3_95 : ℝ))] using hmem
    norm_num [chi2Crit3_95] at hB hsq; linarith
  · have hB' : ((18 : ℚ) : ℝ) ≤ chi2 pdg2024GaugeBroadThMeas (fun i => desertOneLoopMap ![aG, tG] i + δ i) := by
      simpa [hmap, pdg2024GaugeBroadThMeas] using desert_chi2_lower_of_shift broadResidualTh broadResidualTh_nonneg
        (eps := 1 / 2) (lb := 18) (by decide +kernel) (by decide +kernel) (by decide +kernel) aG tG δ (fun i => by simpa using hδ i)
    refine ⟨hB', fun hmem => ?_⟩
    have hsq : chi2 pdg2024GaugeBroadThMeas (fun i => desertOneLoopMap ![aG, tG] i + δ i) ≤ (chi2Crit3_95 : ℝ) := by
      simpa [chi2Ellipsoid, Real.sq_sqrt (by norm_num [chi2Crit3_95] : (0 : ℝ) ≤ (chi2Crit3_95 : ℝ))] using hmem
    norm_num [chi2Crit3_95] at hB' hsq; linarith
  · have hg := twoLoopShift_mem_ratBounds (b := smBeta1Vec) (B := smBeta2Matrix) (aHi := fun _ => 41) (dt := 43 / 10)
      (fun _ => by decide +kernel) (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) a
    have hy := twoLoopTopYukawaShift_mem_ratBounds (c := smTopYukawaCoeffs) (yt0Sq := pdg2024TopYukawaSq)
      (a3Ref := pdg2024Alpha3Inv) (b3 := smBeta1Vec 2) (aHi3 := 41) (dt := 43 / 10)
      (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) a
    have hloR := (Rat.cast_le (K := ℝ)).mpr (show (-(1 / 2 : ℚ)) ≤ twoLoopShiftLoRat smBeta1Vec smBeta2Matrix (fun _ => 41) (43 / 10) a +
      yukShiftLoRat smTopYukawaCoeffs pdg2024TopYukawaSq pdg2024Alpha3Inv (smBeta1Vec 2) 41 (43 / 10) a by fin_cases a <;> decide +kernel)
    have hhiR := (Rat.cast_le (K := ℝ)).mpr (show twoLoopShiftHiRat smBeta1Vec smBeta2Matrix (fun _ => 41) (43 / 10) a +
      yukShiftHiRat smTopYukawaCoeffs pdg2024TopYukawaSq pdg2024Alpha3Inv (smBeta1Vec 2) 41 (43 / 10) a ≤ (1 / 2 : ℚ) by fin_cases a <;> decide +kernel)
    push_cast at hloR hhiR; exact abs_le.mpr ⟨by linarith [hg.1, hy.1], by linarith [hg.2, hy.2]⟩

/-- **Running-Derived `M_X` Proton-Decay Exclusion for Single-Scale Desert Running (`t_G ≤ 4.47 < 5`).** -/
theorem desert_running_MX_violates_superK :
    (pdg2024GaugeTwoLoopRatMeas.mean 0 - pdg2024GaugeTwoLoopRatMeas.mean 1) / (smBeta1Vec 0 - smBeta1Vec 1) = 81 / 20 ∧
    (∀ aG tG : ℝ, ∀ δ : Fin 3 → ℝ, |δ 0 - δ 1| ≤ 1 →
      (fun i => desertOneLoopMap ![aG, tG] i + δ i) ∈ chi2Ellipsoid pdg2024GaugeBroadThMeas (Real.sqrt (chi2Crit3_95 : ℝ)) →
      tG ≤ (447 / 100 : ℝ) ∧ ¬ ((5 : ℝ) ≤ tG)) := by
  refine ⟨by decide +kernel, fun aG tG δ hδ hmem => ?_⟩
  let c12 : ℚ × ℚ × ℚ := (15 / 109, -(15 / 109), 0)
  have hcs := chi2Ellipsoid_linear_coord_bounds pdg2024GaugeBroadThMeas (fun i => (tripleToFin3 c12 i : ℝ)) (Real.sqrt_nonneg _) hmem
  have hrad := chi2Ellipsoid_rat_radius_le pdg2024GaugeTwoLoopRatMeas (tripleToFin3 broadResidualTh)
    broadResidualTh_nonneg (tripleToFin3 c12) (τSq := chi2Crit3_95) (R_rat := 273 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hlin : ∑ i : Fin 3, (tripleToFin3 c12 i : ℝ) * ((desertOneLoopMap ![aG, tG] i + δ i) - (pdg2024GaugeBroadThMeas.mean i : ℝ)) =
      tG + (15 / 109 : ℝ) * (δ 0 - δ 1) - (81 / 20 : ℝ) := by
    simp only [Fin.sum_univ_three, c12, tripleToFin3, desertOneLoopMap, smBeta1Vec, pdg2024GaugeBroadThMeas,
      ratMeasWithTheoryErr, Measurement.withTheoryError, RatMeasurement.toMeasurement, pdg2024GaugeTwoLoopRatMeas,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have hbound : |tG + (15 / 109 : ℝ) * (δ 0 - δ 1) - (81 / 20 : ℝ)| ≤ (273 / 1000 : ℝ) := by
    rw [← hlin]; exact hcs.trans (by simpa [pdg2024GaugeBroadThMeas, ratMeasWithTheoryErr] using hrad)
  have hup := (abs_le.mp hbound).2; have hδlo := (abs_le.mp hδ).1; exact ⟨by linarith, by linarith⟩

/-! ## 3. Equal Intermediate-Threshold Two-Scale Running (`+1` Dial) for `SU(5)` and `SO(10)` -/

def su5LightTriplet24Theory : SMGaugeBSMTheory := ⟨"SM + (1,3,0)_R from SU(5) 24_H", smBaseFermions, smBaseHiggs ++ [⟨hwTrivial, hwSUAdjoint 2, 0, true⟩]⟩
def su5LightOctet24Theory : SMGaugeBSMTheory := ⟨"SM + (8,1,0)_R from SU(5) 24_H", smBaseFermions, smBaseHiggs ++ [⟨hwSUAdjoint 3, hwTrivial, 0, true⟩]⟩
def su5LightTripletOctet24Theory : SMGaugeBSMTheory :=
  ⟨"SM + (1,3,0)_R + (8,1,0)_R from SU(5) 24_H", smBaseFermions, smBaseHiggs ++ [⟨hwTrivial, hwSUAdjoint 2, 0, true⟩, ⟨hwSUAdjoint 3, hwTrivial, 0, true⟩]⟩

theorem su5_24H_betas_compiled :
    compileBeta1 su5LightTriplet24Theory = (41 / 10, -(17 / 6), -7) ∧ compileBeta1 su5LightOctet24Theory = (41 / 10, -(19 / 6), -(13 / 2)) ∧
    compileBeta1 su5LightTripletOctet24Theory = (41 / 10, -(17 / 6), -(13 / 2)) := by decide +kernel

private abbrev thOf (bI : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := citedOneLoopThresholdErrTriple smBeta1Vec (tripleToFin3 bI)
private abbrev hthOf (bI : ℚ × ℚ × ℚ) := citedOneLoopThresholdErr_nonneg smBeta1Vec (tripleToFin3 bI)

/-- **Equal-Dial `SU(5)` `24_H` Intermediate-Threshold Exclusion (`t_G ≤ 4.68 < 5`).** -/
theorem su5_24H_twoScale_excluded :
    let z0 : ℚ × ℚ × ℚ := (0, 0, 0)
    (∀ aG tG tI : ℝ, ∀ δ : Fin 3 → ℝ, ¬ FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 su5LightTriplet24Theory)
        pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf (compileBeta1 su5LightTriplet24Theory)) (hthOf (compileBeta1 su5LightTriplet24Theory)) chi2Crit3_95 lhc2TeVFloor 5 aG tG tI δ) ∧
    (∀ aG tG tI : ℝ, ∀ δ : Fin 3 → ℝ, ¬ FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 su5LightOctet24Theory)
        pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf (compileBeta1 su5LightOctet24Theory)) (hthOf (compileBeta1 su5LightOctet24Theory)) chi2Crit3_95 lhc2TeVFloor 5 aG tG tI δ) ∧
    (∀ aG tG tI : ℝ, ∀ δ : Fin 3 → ℝ, ¬ FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 su5LightTripletOctet24Theory)
        pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf (compileBeta1 su5LightTripletOctet24Theory)) (hthOf (compileBeta1 su5LightTripletOctet24Theory)) chi2Crit3_95 lhc2TeVFloor 5 aG tG tI δ) ∧
    (∀ aG tG t3 t8 : ℝ, ∀ δ : Fin 3 → ℝ, 0 ≤ t3 → |δ 0 - δ 1| ≤ 1 →
      (![aG + (41 / 10 : ℝ) * tG + δ 0, aG + (-(19 / 6) : ℝ) * tG + (1 / 3 : ℝ) * (tG - t3) + δ 1,
         aG + (-7 : ℝ) * tG + (1 / 2 : ℝ) * (tG - t8) + δ 2] : Obs 3) ∈
        chi2Ellipsoid pdg2024GaugeBroadThMeas (Real.sqrt (chi2Crit3_95 : ℝ)) → tG ≤ (468 / 100 : ℝ) ∧ ¬ ((5 : ℝ) ≤ tG)) := by
  refine ⟨twoLoop_chi2_falsified_of_upper_lt_floor (by decide +kernel) _ _ _ _ _ (rS := 107 / 100) (rG := 19 / 500) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel),
    twoLoop_chi2_falsified_of_upper_lt_floor (by decide +kernel) _ _ _ _ _ (rS := 1057 / 1000) (rG := 7 / 125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel),
    twoLoop_chi2_falsified_of_upper_lt_floor (by decide +kernel) _ _ _ _ _ (rS := 7134 / 125) (rG := 2701 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel),
    fun aG tG t3 t8 δ ht3 hδ hmem => ?_⟩
  let c : ℚ × ℚ × ℚ := (15 / 104, -(15 / 104), 0)
  have hcs := chi2Ellipsoid_linear_coord_bounds pdg2024GaugeBroadThMeas (fun i => (tripleToFin3 c i : ℝ)) (Real.sqrt_nonneg _) hmem
  have hrad := chi2Ellipsoid_rat_radius_le pdg2024GaugeTwoLoopRatMeas (tripleToFin3 broadResidualTh)
    broadResidualTh_nonneg (tripleToFin3 c) (τSq := chi2Crit3_95) (R_rat := 286 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hlin : ∑ i : Fin 3, (tripleToFin3 c i : ℝ) *
      ((![aG + (41 / 10 : ℝ) * tG + δ 0, aG + (-(19 / 6) : ℝ) * tG + (1 / 3 : ℝ) * (tG - t3) + δ 1,
          aG + (-7 : ℝ) * tG + (1 / 2 : ℝ) * (tG - t8) + δ 2] : Obs 3) i - (pdg2024GaugeBroadThMeas.mean i : ℝ)) =
      tG + (5 / 104 : ℝ) * t3 + (15 / 104 : ℝ) * (δ 0 - δ 1) - (8829 / 2080 : ℝ) := by
    simp only [Fin.sum_univ_three, c, tripleToFin3, pdg2024GaugeBroadThMeas, ratMeasWithTheoryErr,
      Measurement.withTheoryError, RatMeasurement.toMeasurement, pdg2024GaugeTwoLoopRatMeas, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have hbound : |tG + (5 / 104 : ℝ) * t3 + (15 / 104 : ℝ) * (δ 0 - δ 1) - (8829 / 2080 : ℝ)| ≤ (286 / 1000 : ℝ) := by
    rw [← hlin]; exact hcs.trans (by simpa [pdg2024GaugeBroadThMeas, ratMeasWithTheoryErr] using hrad)
  have hup := (abs_le.mp hbound).2; have hδlo := (abs_le.mp hδ).1; exact ⟨by linarith, by linarith⟩

/-- 1-loop effective SM-normalized beta vector for Pati–Salam `G_{224}` (Deshpande, Keith & Pal 1992). -/
def compileG224EffBeta1 (scalars : List (HighestWeight × HighestWeight × HighestWeight × Bool)) : ℚ × ℚ × ℚ :=
  let f3 := List.replicate 3 (hwSUFund, hwSUFund, hwTrivial) ++ List.replicate 3 (hwSUAntifund 4, hwTrivial, hwSUFund)
  let sF (b : Bool) : ℚ := if b then 1 / 6 else 1 / 3
  let b4 := -(44 / 3) + (f3.map fun m => (2 / 3) * repDynkinIndex (.su 4) m.1 * repDim (.su 2) m.2.1 * repDim (.su 2) m.2.2).sum + (scalars.map fun s => sF s.2.2.2 * repDynkinIndex (.su 4) s.1 * repDim (.su 2) s.2.1 * repDim (.su 2) s.2.2.1).sum
  let b2L := -(22 / 3) + (f3.map fun m => (2 / 3) * repDim (.su 4) m.1 * repDynkinIndex (.su 2) m.2.1 * repDim (.su 2) m.2.2).sum + (scalars.map fun s => sF s.2.2.2 * repDim (.su 4) s.1 * repDynkinIndex (.su 2) s.2.1 * repDim (.su 2) s.2.2.1).sum
  let b2R := -(22 / 3) + (f3.map fun m => (2 / 3) * repDim (.su 4) m.1 * repDim (.su 2) m.2.1 * repDynkinIndex (.su 2) m.2.2).sum + (scalars.map fun s => sF s.2.2.2 * repDim (.su 4) s.1 * repDim (.su 2) s.2.1 * repDynkinIndex (.su 2) s.2.2.1).sum
  ((3 / 5) * b2R + (2 / 5) * b4, b2L, b4)

/-- 1-loop effective SM-normalized beta vector for Left–Right `G_{3221}` (`Q_{B-L} = √(3/8)(B-L)`). -/
def compileG3221EffBeta1 (scalars : List (HighestWeight × HighestWeight × HighestWeight × ℤ × Bool)) : ℚ × ℚ × ℚ :=
  let f1 : List (HighestWeight × HighestWeight × HighestWeight × ℤ) :=
    [(hwSUFund, hwSUFund, hwTrivial, 1), (hwSUAntifund 3, hwTrivial, hwSUFund, -1), (hwTrivial, hwSUFund, hwTrivial, -3), (hwTrivial, hwTrivial, hwSUFund, 3)]
  let f3 := f1 ++ f1 ++ f1; let sF (b : Bool) : ℚ := if b then 1 / 6 else 1 / 3
  let b3 := -11 + (f3.map fun m => (2 / 3) * repDynkinIndex (.su 3) m.1 * repDim (.su 2) m.2.1 * repDim (.su 2) m.2.2.1).sum + (scalars.map fun s => sF s.2.2.2.2 * repDynkinIndex (.su 3) s.1 * repDim (.su 2) s.2.1 * repDim (.su 2) s.2.2.1).sum
  let b2L := -(22 / 3) + (f3.map fun m => (2 / 3) * repDim (.su 3) m.1 * repDynkinIndex (.su 2) m.2.1 * repDim (.su 2) m.2.2.1).sum + (scalars.map fun s => sF s.2.2.2.2 * repDim (.su 3) s.1 * repDynkinIndex (.su 2) s.2.1 * repDim (.su 2) s.2.2.1).sum
  let b2R := -(22 / 3) + (f3.map fun m => (2 / 3) * repDim (.su 3) m.1 * repDim (.su 2) m.2.1 * repDynkinIndex (.su 2) m.2.2.1).sum + (scalars.map fun s => sF s.2.2.2.2 * repDim (.su 3) s.1 * repDim (.su 2) s.2.1 * repDynkinIndex (.su 2) s.2.2.1).sum
  let bBL := (f3.map fun m => (2 / 3) * (3 / 8) * (((m.2.2.2 : ℚ) / 3) ^ 2) * repDim (.su 3) m.1 * repDim (.su 2) m.2.1 * repDim (.su 2) m.2.2.1).sum + (scalars.map fun s => sF s.2.2.2.2 * (3 / 8) * (((s.2.2.2.1 : ℚ) / 3) ^ 2) * repDim (.su 3) s.1 * repDim (.su 2) s.2.1 * repDim (.su 2) s.2.2.1).sum
  ((3 / 5) * b2R + (2 / 5) * bBL, b2L, b3)

def so10G224Beta1 : ℚ × ℚ × ℚ := compileG224EffBeta1 [(hwTrivial, hwSUFund, hwSUFund, true), (hwSUSym2, hwTrivial, hwSUAdjoint 2, false)]
def so10G224Complex10Beta1 : ℚ × ℚ × ℚ := compileG224EffBeta1 [(hwTrivial, hwSUFund, hwSUFund, false), (hwSUSym2, hwTrivial, hwSUAdjoint 2, false)]
def so10G3221Beta1 : ℚ × ℚ × ℚ := compileG3221EffBeta1 [(hwTrivial, hwSUFund, hwSUFund, 0, true), (hwTrivial, hwTrivial, hwSUAdjoint 2, -6, false)]
def so10WittenG3221Beta1 : ℚ × ℚ × ℚ := compileG3221EffBeta1 [(hwTrivial, hwSUFund, hwSUFund, 0, true), (hwTrivial, hwTrivial, hwSUFund, -3, false)]

theorem so10_intermediate_betas_compiled :
    so10G224Beta1 = (-(29 / 30), -(19 / 6), -(23 / 3)) ∧ so10G224Complex10Beta1 = (-(13 / 15), -3, -(23 / 3)) ∧
    so10G3221Beta1 = (7 / 10, -(19 / 6), -7) ∧ so10WittenG3221Beta1 = (-(1 / 10), -(19 / 6), -7) := by decide +kernel

private lemma twoScale_exact_witness {bI : ℚ × ℚ × ℚ} {aG tG tI : ℚ} (hF : lhc2TeVFloor ≤ tI) (hIG : tI ≤ tG) (hP : 5 ≤ tG)
    (heq0 : aG + bI.1 * (tG - tI) + (41 / 10 : ℚ) * tI = pdg2024GaugeTwoLoopRatMeas.mean 0)
    (heq1 : aG + bI.2.1 * (tG - tI) + (-(19 / 6) : ℚ) * tI = pdg2024GaugeTwoLoopRatMeas.mean 1)
    (heq2 : aG + bI.2.2 * (tG - tI) + (-7 : ℚ) * tI = pdg2024GaugeTwoLoopRatMeas.mean 2) :
    FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) bI pdg2024GaugeTwoLoopRatMeas (0, 0, 0) (0, 0, 0) (thOf bI) (hthOf bI) chi2Crit3_95 lhc2TeVFloor 5 (aG : ℝ) (tG : ℝ) (tI : ℝ) 0 := by
  have hsm : compileBeta1 smTheory = (41 / 10, -(19 / 6), -7) := by decide +kernel
  rw [FitsFloatingTwoLoopChi2, hsm]; refine ⟨by exact_mod_cast hF, by exact_mod_cast hIG, by exact_mod_cast hP, by simp, by simp, by simp, ?_⟩
  have hvec : (![(aG : ℝ) + (bI.1 : ℝ) * ((tG : ℝ) - (tI : ℝ)) + ((41 / 10 : ℚ) : ℝ) * (tI : ℝ) + (0 : Fin 3 → ℝ) 0,
      (aG : ℝ) + (bI.2.1 : ℝ) * ((tG : ℝ) - (tI : ℝ)) + ((-(19 / 6) : ℚ) : ℝ) * (tI : ℝ) + (0 : Fin 3 → ℝ) 1,
      (aG : ℝ) + (bI.2.2 : ℝ) * ((tG : ℝ) - (tI : ℝ)) + ((-7 : ℚ) : ℝ) * (tI : ℝ) + (0 : Fin 3 → ℝ) 2] : Obs 3) =
      (ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas (thOf bI) (hthOf bI)).mean := by
    funext i; fin_cases i <;> simp only [ratMeasWithTheoryErr, Measurement.withTheoryError, RatMeasurement.toMeasurement, Pi.zero_apply, add_zero]
    · change (aG : ℝ) + (bI.1 : ℝ) * ((tG : ℝ) - (tI : ℝ)) + ((41 / 10 : ℚ) : ℝ) * (tI : ℝ) = (pdg2024GaugeTwoLoopRatMeas.mean 0 : ℝ); exact_mod_cast heq0
    · change (aG : ℝ) + (bI.2.1 : ℝ) * ((tG : ℝ) - (tI : ℝ)) + ((-(19 / 6) : ℚ) : ℝ) * (tI : ℝ) = (pdg2024GaugeTwoLoopRatMeas.mean 1 : ℝ); exact_mod_cast heq1
    · change (aG : ℝ) + (bI.2.2 : ℝ) * ((tG : ℝ) - (tI : ℝ)) + ((-7 : ℚ) : ℝ) * (tI : ℝ) = (pdg2024GaugeTwoLoopRatMeas.mean 2 : ℝ); exact_mod_cast heq2
  show chi2 _ _ ≤ (Real.sqrt (chi2Crit3_95 : ℝ)) ^ 2
  rw [hvec, chi2, Real.sq_sqrt (by norm_num [chi2Crit3_95])]; simp only [sub_self, zero_div, zero_pow two_ne_zero, Finset.sum_const_zero]; norm_num [chi2Crit3_95]

private lemma twoScale_win {bI : ℚ × ℚ × ℚ} {rS rG sLo sHi gLo gHi : ℚ} (hdet : floatingThresholdDet (compileBeta1 smTheory) bI ≠ 0) (hrS : 0 ≤ rS) (hrG : 0 ≤ rG)
    (hS : chi2Crit3_95 * chi2LinVar pdg2024GaugeTwoLoopRatMeas (thOf bI) (floatingTSCoeffs (compileBeta1 smTheory) bI) ≤ rS ^ 2)
    (hG : chi2Crit3_95 * chi2LinVar pdg2024GaugeTwoLoopRatMeas (thOf bI) (floatingTGCoeffs (compileBeta1 smTheory) bI) ≤ rG ^ 2)
    (hw : floatingChi2FutureWindow (compileBeta1 smTheory) bI pdg2024GaugeTwoLoopRatMeas (0, 0, 0) (0, 0, 0) rS rG lhc2TeVFloor 5 = (sLo, sHi, gLo, gHi))
    {aG tG tI : ℝ} {δ : Fin 3 → ℝ} (hf : FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) bI pdg2024GaugeTwoLoopRatMeas (0, 0, 0) (0, 0, 0) (thOf bI) (hthOf bI) chi2Crit3_95 lhc2TeVFloor 5 aG tG tI δ) :
    (sLo : ℝ) ≤ tI ∧ tI ≤ (sHi : ℝ) ∧ (gLo : ℝ) ≤ tG ∧ tG ≤ (gHi : ℝ) := by
  have hs := floating_chi2_future_window_sound hdet pdg2024GaugeTwoLoopRatMeas (0, 0, 0) (0, 0, 0) (thOf bI) (hthOf bI) (by decide +kernel) hrS hrG hS hG lhc2TeVFloor 5 hf
  dsimp only at hs; rwa [hw] at hs

/-- **Equal-Dial `SO(10)` Intermediate-Scale Windows & Witnesses (`G_{224}` & `G_{3221}`):**
`G_{224}` (`210_H`), `G_{3221}` (`45_H`), and Witten `G_{3221}` all pass `t_G ≥ 5` with `χ² = 0` witnesses.
Note: the `SO(10)` `10_H + 126̄_H + 45_H` (and `10_H + 16_H + 45_H`) path to `G_{3221}` has a tachyonic
vacuum at tree level and requires one-loop corrections to stabilize (Bertolini, Di Luzio, and Malinský
2010); this is covered by the Standard-Model-preserving vacuum assumption. -/
theorem so10_twoScale_windows_and_witnesses :
    let z0 : ℚ × ℚ × ℚ := (0, 0, 0)
    ((∀ aG tG tI : ℝ, ∀ δ : Fin 3 → ℝ, FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) so10G224Beta1 pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf so10G224Beta1) (hthOf so10G224Beta1) chi2Crit3_95 lhc2TeVFloor 5 aG tG tI δ →
        ((1180001 / 364000 : ℚ) : ℝ) ≤ tI ∧ tI ≤ ((1399129 / 364000 : ℚ) : ℝ) ∧ ((58299 / 11375 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((241659 / 45500 : ℚ) : ℝ)) ∧
      FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) so10G224Beta1 pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf so10G224Beta1) (hthOf so10G224Beta1) chi2Crit3_95 lhc2TeVFloor 5 ((1678559 / 36400 : ℚ) : ℝ) ((94971 / 18200 : ℚ) : ℝ) ((257913 / 72800 : ℚ) : ℝ) 0) ∧
    ((∀ aG tG tI : ℝ, ∀ δ : Fin 3 → ℝ, FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) so10G3221Beta1 pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf so10G3221Beta1) (hthOf so10G3221Beta1) chi2Crit3_95 lhc2TeVFloor 5 aG tG tI δ →
        ((198247 / 97750 : ℚ) : ℝ) ≤ tI ∧ tI ≤ ((134509 / 48875 : ℚ) : ℝ) ∧ ((124213 / 23000 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((129227 / 23000 : ℚ) : ℝ)) ∧
      FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) so10G3221Beta1 pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf so10G3221Beta1) (hthOf so10G3221Beta1) chi2Crit3_95 lhc2TeVFloor 5 ((21637 / 460 : ℚ) : ℝ) ((3168 / 575 : ℚ) : ℝ) ((93453 / 39100 : ℚ) : ℝ) 0) ∧
    ((∀ aG tG tI : ℝ, ∀ δ : Fin 3 → ℝ, FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) so10WittenG3221Beta1 pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf so10WittenG3221Beta1) (hthOf so10WittenG3221Beta1) chi2Crit3_95 lhc2TeVFloor 5 aG tG tI δ →
        ((9269 / 3500 : ℚ) : ℝ) ≤ tI ∧ tI ≤ ((11621 / 3500 : ℚ) : ℝ) ∧ ((124213 / 23000 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((129227 / 23000 : ℚ) : ℝ)) ∧
      FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) so10WittenG3221Beta1 pdg2024GaugeTwoLoopRatMeas z0 z0 (thOf so10WittenG3221Beta1) (hthOf so10WittenG3221Beta1) chi2Crit3_95 lhc2TeVFloor 5 ((21637 / 460 : ℚ) : ℝ) ((3168 / 575 : ℚ) : ℝ) ((2089 / 700 : ℚ) : ℝ) 0) :=
  ⟨⟨fun _ _ _ _ hf => twoScale_win (rS := 301 / 1000) (rG := 93 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoScale_exact_witness (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
   ⟨fun _ _ _ _ hf => twoScale_win (rS := 181 / 500) (rG := 109 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoScale_exact_witness (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
   ⟨fun _ _ _ _ hf => twoScale_win (rS := 42 / 125) (rG := 109 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoScale_exact_witness (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩⟩

/-! ## 4. Exact Rational Continuous `χ²` Components & One-Sided `q_ν` Limits -/

/-- Published PDG 2024 central-value charge-neutrality readings (`2` continuous dof):
`q_n / e = (-0.4 ± 1.1) × 10⁻²¹` (Baumann et al. 1988, *Phys. Rev. D* **37**, 3107; PDG 2024) and
`(q_p + q_e) / e = (-0.1 ± 1.1) × 10⁻²¹` (Bressi et al. 2011, *Phys. Rev. A* **83**, 052101; PDG 2024). -/
def neutralityPublishedRatMeas : RatMeasurement 2 :=
  ⟨![-(4 / (10 ^ 22 : ℚ)), -(1 / (10 ^ 22 : ℚ))], ![11 / (10 ^ 22 : ℚ), 11 / (10 ^ 22 : ℚ)], by intro i; fin_cases i <;> decide +kernel⟩

def neutralityChi2ZeroDialRat : ℚ := (4 / 11) ^ 2 + (1 / 11) ^ 2
def neutralityChi2DiracRat : ℚ := (1 / 11) ^ 2

theorem neutralityPublishedChi2_exact :
    neutralityChi2ZeroDialRat = 17 / 121 ∧ neutralityChi2DiracRat = 1 / 121 ∧
    chi2 neutralityPublishedRatMeas.toMeasurement 0 = (neutralityChi2ZeroDialRat : ℝ) ∧
    (∀ ε : ℝ, (neutralityChi2DiracRat : ℝ) ≤ chi2 neutralityPublishedRatMeas.toMeasurement ![ε, 0]) ∧
    chi2 neutralityPublishedRatMeas.toMeasurement ![-(4 / (10 ^ 22 : ℝ)), 0] = (neutralityChi2DiracRat : ℝ) ∧
    neutrinoChargeLimit.satisfiedBy (4 / (10 ^ 22 : ℝ)) ∧ astroNeutrinoChargeLimit.satisfiedBy (4 / (10 ^ 22 : ℝ)) ∧
    neutrinoChargeLimit.provenance.isDirectReading = true ∧ astroNeutrinoChargeLimit.provenance.isModelInferred = true := by
  refine ⟨by decide +kernel, by decide +kernel,
    by simp [chi2, Fin.sum_univ_two, neutralityPublishedRatMeas, RatMeasurement.toMeasurement, neutralityChi2ZeroDialRat]; norm_num,
    fun ε => by
      simp only [chi2, Fin.sum_univ_two, neutralityPublishedRatMeas, RatMeasurement.toMeasurement, Matrix.cons_val_zero, Matrix.cons_val_one, neutralityChi2DiracRat]
      have h0 := sq_nonneg ((ε - ((-(4 / (10 ^ 22 : ℚ)) : ℚ) : ℝ)) / ((11 / (10 ^ 22 : ℚ) : ℚ) : ℝ))
      push_cast at h0 ⊢; norm_num at h0 ⊢; linarith,
    by simp [chi2, Fin.sum_univ_two, neutralityPublishedRatMeas, RatMeasurement.toMeasurement, neutralityChi2DiracRat]; norm_num,
    by simp [neutrinoChargeLimit, OneSidedLimit.satisfiedBy]; norm_num,
    by simp [astroNeutrinoChargeLimit, OneSidedLimit.satisfiedBy]; norm_num, by decide +kernel, by decide +kernel⟩

/-- Conservative FLAG 2024 (`m_s/m_d = 19.5 ± 2.5`) + PDG 2024 (`m_μ/m_e = 206.768 ± 0.5`) dataset. -/
def lightMassRatioRatMeas : RatMeasurement 2 := ⟨![195 / 10, 206768 / 1000], ![5 / 2, 1 / 2], by intro i; fin_cases i <;> decide +kernel⟩
def massRatioYdEqYeChi2Rat : ℚ := (206768 / 1000 - 195 / 10) ^ 2 / ((5 / 2) ^ 2 + (1 / 2) ^ 2)

theorem massRatioYdEqYeChi2Rat_exact :
    massRatioYdEqYeChi2Rat = 2191831489 / 406250 ∧ chi2CritOfDof 6 .alpha005 < massRatioYdEqYeChi2Rat ∧
    (∀ r : ℝ, (massRatioYdEqYeChi2Rat : ℝ) ≤ chi2 lightMassRatioRatMeas.toMeasurement ![r, r]) ∧
    (∃ r : ℝ, chi2 lightMassRatioRatMeas.toMeasurement ![r, r] = (massRatioYdEqYeChi2Rat : ℝ)) := by
  refine ⟨by decide +kernel, by decide +kernel, fun r => ?_, ?_⟩
  · have hcs := chi2_ge_of_linear_constraint lightMassRatioRatMeas.toMeasurement ![1, -1] 0 (y := ![r, r]) (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, lightMassRatioRatMeas, RatMeasurement.toMeasurement, Matrix.cons_val_zero, Matrix.cons_val_one, massRatioYdEqYeChi2Rat] at hcs ⊢
    push_cast at hcs ⊢; linarith
  · obtain ⟨y, hy0, hchi⟩ := exists_linear_constraint_chi2_eq lightMassRatioRatMeas.toMeasurement ![1, -1] 0
      (by simp [Fin.sum_univ_two, lightMassRatioRatMeas, RatMeasurement.toMeasurement]; norm_num)
    have hy : y = ![y 0, y 0] := funext fun i => by fin_cases i; rfl; (simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hy0; change y 1 = y 0; linarith)
    exact ⟨y 0, by rw [← hy, hchi]; simp [Fin.sum_univ_two, lightMassRatioRatMeas, RatMeasurement.toMeasurement, massRatioYdEqYeChi2Rat]; norm_num⟩

/-- Exact rational minimum `χ²` of 3-gen CKM first-row unitarity (`dof = 1`), from `ckmTaggedDataset`. -/
def ckmFirstRowChi2MinRat : ℚ :=
  (1 - ∑ i : Fin 3, ckmTaggedDataset.base.mean i) ^ 2 / ∑ i : Fin 3, (ckmTaggedDataset.base.sigma i ^ 2 + ckmTaggedDataset.sigmaTh i ^ 2)

theorem ckmFirstRowChi2MinRat_exact :
    ckmFirstRowChi2MinRat = 2706025 / 528804 ∧
    (∀ x : Fin 2 → ℝ, (ckmFirstRowChi2MinRat : ℝ) ≤ chi2 ckmTaggedDataset.toMeasurementWithTh (ckmUnitarityMap x)) ∧
    (∃ x : Fin 2 → ℝ, chi2 ckmTaggedDataset.toMeasurementWithTh (ckmUnitarityMap x) = (ckmFirstRowChi2MinRat : ℝ)) ∧
    chi2CritOfDof 1 .alpha005 < ckmFirstRowChi2MinRat ∧
    ckmFirstRowChi2MinRat ≤ chi2CritOfDof 3 .alpha005 ∧ ckmFirstRowChi2MinRat ≤ chi2CritOfDof 4 .alpha005 := by
  have hval : ckmFirstRowChi2MinRat = 2706025 / 528804 := by decide +kernel
  have hsig : ∀ i : Fin 3, ckmTaggedDataset.toMeasurementWithTh.sigma i ^ 2 = (ckmTaggedDataset.base.sigma i : ℝ) ^ 2 + (ckmTaggedDataset.sigmaTh i : ℝ) ^ 2 :=
    fun i => Measurement.sigma_withTheoryError_sq _ _ _ i
  refine ⟨hval, fun x => ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have hcs := chi2_tagged_ge_of_linear_constraint ckmTaggedDataset (fun _ => 1) 1 (y := ckmUnitarityMap x) (by simp [Fin.sum_univ_three, ckmUnitarityMap])
    set ch : ℝ := chi2 ckmTaggedDataset.toMeasurementWithTh (ckmUnitarityMap x)
    rw [hval]; simp only [Fin.sum_univ_three, ckmTaggedDataset, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcs
    norm_num at hcs ⊢; linarith
  · obtain ⟨y, hy1, hchi⟩ := exists_linear_constraint_chi2_eq ckmTaggedDataset.toMeasurementWithTh (fun _ => 1) 1
      (by simp_rw [hsig]; simp [Fin.sum_univ_three, ckmTaggedDataset]; norm_num)
    have hy : ckmUnitarityMap ![y 0, y 1] = y := funext fun i => by fin_cases i <;> simp [ckmUnitarityMap]; simp [Fin.sum_univ_three] at hy1; linarith
    refine ⟨![y 0, y 1], ?_⟩; rw [hy, hchi, hval]; simp_rw [hsig]
    simp only [Fin.sum_univ_three, ckmTaggedDataset, TaggedMeasurement.toMeasurementWithTh, Measurement.withTheoryError, RatMeasurement.toMeasurement, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Rational 2-loop Awramik `M_W` `χ²` contribution (`dof = 1`, `σ_th = 4 MeV`) for custodial `ρ = 1` models. -/
def awramikMWChi2Rat : ℚ :=
  (803557 / 10000 - awramikPDG2024Dataset.base.mean 5) ^ 2 / (awramikPDG2024Dataset.base.sigma 5 ^ 2 + awramikPDG2024Dataset.sigmaTh 5 ^ 2)

theorem awramikMWChi2Rat_exact :
    awramikMWChi2Rat = 18225 / 19289 ∧
    chi2 awramikPDG2024Dataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) ≤ (awramikMWChi2Rat : ℝ) ∧
    ((93 / 100 : ℚ) : ℝ) ≤ chi2 awramikPDG2024Dataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) ∧
    awramikMWChi2Rat ≤ chi2CritOfDof 1 .alpha005 := by
  have hval : awramikMWChi2Rat = 18225 / 19289 := by decide +kernel
  have hlog := log_bounds_of_Icc (z := (313 / 250 : ℝ)) (by norm_num) (by norm_num); norm_num at hlog
  set dH : ℝ := Real.log (313 / 250)
  have hdH : (224742 / 1000000 : ℝ) ≤ dH ∧ dH ≤ 224743 / 1000000 := ⟨by linarith only [hlog.1], by linarith only [hlog.2]⟩
  have hdH2 : (50508 / 1000000 : ℝ) ≤ dH ^ 2 ∧ dH ^ 2 ≤ 50510 / 1000000 := ⟨by nlinarith only [hdH.1], by nlinarith only [hdH.1, hdH.2]⟩
  have hdH4 : (255 / 100000 : ℝ) ≤ dH ^ 4 ∧ dH ^ 4 ≤ 256 / 100000 := ⟨by nlinarith only [hdH2.1], by nlinarith only [hdH2.1, hdH2.2]⟩
  set mw : ℝ := awramikMW (911876 / 10000) (17257 / 100) (12520 / 100) (2768 / 100000) (1180 / 10000)
  have hmw : (803557 / 10000 : ℝ) ≤ mw ∧ mw ≤ 803558 / 10000 := by
    have h313 : (12520 / 100 : ℝ) / 100 = 313 / 250 := by norm_num
    dsimp only [mw]; unfold awramikMW pdg2024DeltaAlphaLep3Loop; push_cast; rw [h313]
    change (803557 / 10000 : ℝ) ≤ 803799 / 10000 - (5429 / 100000) * dH - (8939 / 1000000) * dH ^ 2 + (890 / 10000000) * dH ^ 4 +
      (161 / 1000000) * ((313 / 250) ^ 2 - 1) - (1070 / 1000) * ((314977 / 10000000 + 2768 / 100000) / (5907 / 100000) - 1) +
      (5256 / 10000) * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) - (678 / 10000) * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) ^ 2 -
      (179 / 100000) * dH * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) + (659 / 10000000) * (313 / 250) ^ 2 * ((17257 / 100 / (1743 / 10)) ^ 2 - 1) -
      (737 / 10000) * (1180 / 10000 / (119 / 1000) - 1) + (1149 / 10) * (911876 / 10000 / (911875 / 10000) - 1) ∧ _
    exact ⟨by linarith only [hdH.1, hdH.2, hdH2.1, hdH2.2, hdH4.1, hdH4.2], by linarith only [hdH.1, hdH.2, hdH2.1, hdH2.2, hdH4.1, hdH4.2]⟩
  have heq : chi2 awramikPDG2024Dataset.toMeasurementWithTh (awramikMWMap awramikPDGCentralInputs) =
      (mw - (803692 / 10000 : ℝ)) ^ 2 / ((133 / 10000 : ℝ) ^ 2 + (4 / 1000 : ℝ) ^ 2) := by
    rw [TaggedMeasurement.toMeasurementWithTh, chi2_withTheoryError]
    simp only [Fin.sum_univ_six, awramikMWMap, awramikPDG2024Dataset, awramikTheorySigmaGeV, RatMeasurement.toMeasurement, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change _ + _ + _ + _ + _ + (mw - _) ^ 2 / _ = _
    simp only [awramikPDGCentralInputs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  refine ⟨hval, ?_, ?_, by decide +kernel⟩
  · rw [heq, hval]; push_cast; rw [div_le_iff₀ (by norm_num)]; nlinarith only [hmw.1, hmw.2]
  · rw [heq]; push_cast; rw [le_div_iff₀ (by norm_num)]; nlinarith only [hmw.1, hmw.2]

/-! ## 5. Unconditional `Y_d = Y_e` Mass-Ratio Gate & Unified Extended GUT Gate -/

/-- Pure group-theory check: does `m` force `Y_d = Y_e` at `M_GUT` (`5_H`-only `SU(5)` or `10_H`-only `SO(10)`)? -/
def forcesMinimalDownLeptonRatio (m : LieModelSpec) : Bool :=
  if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    (m.fermions.any fun f => classifySU5Rep (f.reps i0) == some .r5bar) && (m.fermions.any fun f => classifySU5Rep (f.reps i0) == some .r10) &&
    (m.scalars.any fun s => let t := classifySU5Rep (s.reps i0); t == some .r5 || t == some .r5bar) &&
    !(m.scalars.any fun s => let t := classifySU5Rep (s.reps i0); t == some .r45 || t == some .r45bar)
  else if h10 : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h10]; decide⟩
    (m.fermions.any fun f => classifySO10Rep (f.reps i0) == some .r16) && (m.scalars.any fun s => classifySO10Rep (s.reps i0) == some .r10) &&
    !(m.scalars.any fun s => let t := classifySO10Rep (s.reps i0); t == some .r126bar || t == some .r126 || t == some .r120)
  else false

structure GUTExtendedGateVerdict where
  isGUT                     : Bool
  desertSuperKHardPasses    : Bool
  thresholdSuperKHardPasses : Bool
  desertGaugeChi2           : ℚ
  desertGaugeDof            : ℕ
  thresholdGaugeChi2        : ℚ
  thresholdGaugeDof         : ℕ
  thresholdPathDesc         : String
  forcesYdEqYe              : Bool
  massRatioChi2             : ℚ
  massRatioDof              : ℕ
  extraThresholdDialUsed    : ℕ
  deriving DecidableEq, Repr

def evalGUTExtendedGate (m : LieModelSpec) : GUTExtendedGateVerdict :=
  let ydYe := forcesMinimalDownLeptonRatio m
  let mrChi2 : ℚ := if ydYe then massRatioYdEqYeChi2Rat else 0; let mrDof : ℕ := if ydYe then 1 else 0
  if h5 : m.gauge = su5Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h5]; decide⟩
    let onlyMin := m.scalars.all fun s => let t := classifySU5Rep (s.reps i0); t == some .r5 || t == some .r5bar || t == some .r24
    ⟨true, false, !onlyMin, desertGaugeChi2MinRat, 1, 0, 0,
     if onlyMin then "SU(5) 5_H+24_H: desert and light-24_H (1,3,0)/(8,1,0) thresholds all fail PDG 2024 + Super-K (t_G < 5)"
     else "Extended SU(5) scalar spectrum beyond 5_H+24_H", ydYe, mrChi2, mrDof, 1⟩
  else if h10 : m.gauge = so10Group then
    let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [h10]; decide⟩
    let canInter := (m.scalars.any fun s => so10ScalarHasGUTSinglet (s.reps i0)) &&
      (m.scalars.any fun s => so10ScalarHasBmLSinglet (s.reps i0)) && (m.scalars.any fun s => so10ScalarHasEWDoublet (s.reps i0))
    let has210 := m.scalars.any fun s => classifySO10Rep (s.reps i0) == some .r210
    ⟨true, false, canInter, desertGaugeChi2MinRat, 1, 0, 0,
     if !canInter then "Unbroken SO(10): cannot score"
     else if has210 then "SO(10) intermediate G_224 (t_G in [5.13, 5.31]) or G_3221 (t_G in [5.40, 5.62]) passes PDG 2024 + Super-K (+1 M_I dial)"
     else "SO(10) intermediate G_3221 (t_G in [5.40, 5.62]) passes PDG 2024 + Super-K (+1 M_I dial)",
     ydYe, mrChi2, mrDof, if canInter then 1 else 0⟩
  else
    ⟨false, true, true, 0, 0, 0, 0,
     "SM gauge group: 3 independent gauge couplings (no GUT unification constraint or X,Y proton decay)", false, 0, 0, 0⟩

theorem minimal_down_lepton_ratio_gate_falsified :
    paramsOn su5MinimalMassMap D_Yuk3 = 3 ∧ predictionsOn su5MinimalMassMap D_Yuk3 = 3 ∧
    volume (su5MinimalMassMap '' D_Yuk3) = 0 ∧ (∀ x ∈ D_Yuk3, ¬ InObservedLightMassRatioWindow (su5MinimalMassMap x)) ∧
    forcesMinimalDownLeptonRatio su5BrokenModel = true ∧ forcesMinimalDownLeptonRatio su5BrokenNuRModel = true ∧
    forcesMinimalDownLeptonRatio so10Witten1Gen = true ∧ forcesMinimalDownLeptonRatio so10Realistic1Gen = false ∧
    forcesMinimalDownLeptonRatio sm1GenNuRModel = false :=
  ⟨su5_minimal_mass_unification_falsified.1, su5_minimal_mass_unification_falsified.2.1,
   su5_minimal_mass_unification_falsified.2.2.1, su5_minimal_mass_unification_falsified.2.2.2,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end EverythingIsALie.Foundations.RGAndLikelihood