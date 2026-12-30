/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.HEPDataSMEFTProfileCore

/-!
# Exact Profile-`χ²` Minimization & Linearized EFT Goodness-of-Fit Ranges for HEPData SMEFT

Continuous 1-parameter analysis of the **linearized dim-6 SMEFT forward maps** across all four
tree-level UV completions (`Singlet`, `Triplet`, `ZPrime`, `LeptoquarkS3`) on the 9 published
collider + flavor observables (`Obs 9`) and the `5 × 5` LEP/SLD `Z`-pole diagnostic (`Obs 5`):

1. **Exact Profile-`χ²` Minimization (Linearized Dim-6 Forward Maps):**
   - **Singlet `S ~ (1, 1)_0` (`θ = κ_S² / M_S⁴ ≥ 0`):** physical best fit is SM
     (`θ_phys* = 0`, `Δχ²_phys = 0`, minimal & 3-input); unconstrained `Δχ²_unc < 3.84`.
   - **Triplet `Ξ ~ (1, 3)_0` (`θ = κ_Ξ² / M_Ξ⁴ ≥ 0`, arbitrary `λ`):**
     `θ_phys* ∈ (4.67, 4.69) × 10⁻⁹ GeV⁻²`, `χ²_min ∈ (3.08, 3.10)`, `Δχ² ∈ (1.247, 1.250) < 3.84`.
   - **Heavy `Z'` (`B₁ ~ (1, 1)_0`, `θ = g_{Z'}² / M_{Z'}² ≥ 0`):**
     `θ_phys* ∈ (1.85, 1.87) × 10⁻⁸ GeV⁻²`, `χ²_min ∈ (3.10, 3.12)`, `Δχ² ∈ (1.231, 1.232) < 3.84`.
   - **Triplet Leptoquark `S₃ ~ (3̄, 3)_{1/3}` (`θ = y_{bμ} y_{sμ}^* / M_{S₃}² ∈ ℝ`, linearized
     small-`δ` regime near `C₁₀ ≈ C₁₀^{SM}`):** `θ* ∈ (3.07, 3.09) × 10⁻¹⁰ GeV⁻²`,
     `χ²_min ∈ (3.22, 3.24)`, `Δχ² ∈ (1.105, 1.108) < 3.84`. (In the full quadratic amplitude
     `BR / BR_SM = (1 - δ/2)²`, a second sign-flipped `C₁₀ ≈ -C₁₀^{SM}` window exists near
     `θ ≈ 1.41 × 10⁻⁸ GeV⁻²`, outside the linear EFT expansion.)
2. **Goodness-of-Fit Pass Ranges (`χ² ≤ 16.92` on `Obs 9`, `χ²_Z ≤ 11.07` on `Obs 5`):**
   - Inner pass intervals and outer exclusions for the linearized dim-6 maps in the heavy-mediator
     window (`M ≥ 500 GeV ≫ v`), distinct from narrower 1-parameter `Δχ² ≤ 3.84` 95% CL intervals
     (e.g. `θ ≲ 1.15 × 10⁻⁶ GeV⁻²` for the singlet).
3. **Profile-Fitted Occam Ranking & Finite-Grid Scan:**
   - Evaluates each UV family at `θ_phys*`, yielding `SM ≺ Triplet ≺ ZPrime ≺ LeptoquarkS3 ≺ Singlet`.
-/

open Matrix
open scoped Matrix

namespace EverythingIsALie.Occam
open EverythingIsALie.Parameters
open EverythingIsALie.Translators
open EverythingIsALie.Data
open EverythingIsALie.Likelihood

/-! ## 1. Tight Per-Profile `(a, b)` Coefficient Brackets -/

private lemma singletObs9Profile_coeffs :
    (1280 * 10 ^ 9 : ℚ) < singletObs9Profile.a ∧ singletObs9Profile.a < 1281 * 10 ^ 9 ∧
    (942 * 10 ^ 3 : ℚ) < singletObs9Profile.b ∧ singletObs9Profile.b < 943 * 10 ^ 3 ∧
    singletObs9Profile.c = jointObs9Chi2 smEntry := by
  refine ⟨?_, ?_, ?_, ?_, obs9QuadProfile_c_eq_sm _⟩ <;>
    (simp [singletObs9Profile, obs9QuadProfile, covQuadProfile, rareQuadProfile,
      RatQuadProfile.add, singletObs9DirQ, lhcRun2HiggsCouplingCov, smeftVevSqQ, ewVevGeV,
      Matrix.mulVec, dotProduct, Fin.sum_univ_five]; norm_num)

private lemma tripletObs9Profile_coeffs :
    (5699 * 10 ^ 13 : ℚ) < tripletObs9Profile.a ∧ tripletObs9Profile.a < 5700 * 10 ^ 13 ∧
    (-(2668 * 10 ^ 5) : ℚ) < tripletObs9Profile.b ∧ tripletObs9Profile.b < -(2667 * 10 ^ 5) ∧
    tripletObs9Profile.c = jointObs9Chi2 smEntry := by
  refine ⟨?_, ?_, ?_, ?_, obs9QuadProfile_c_eq_sm _⟩ <;>
    (simp [tripletObs9Profile, obs9QuadProfile, covQuadProfile, rareQuadProfile,
      RatQuadProfile.add, tripletObs9DirQ, lhcRun2HiggsCouplingCov, pdg2024WMass, smeftVevSqQ,
      smeftMWSchemeFactorQ, smeftSin2ThetaWQ, ewVevGeV, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]; norm_num)

private lemma tripletZPoleProfile_coeffs :
    (987 * 10 ^ 13 : ℚ) < tripletZPoleProfile.a ∧ tripletZPoleProfile.a < 988 * 10 ^ 13 ∧
    (-(473 * 10 ^ 5) : ℚ) < tripletZPoleProfile.b ∧ tripletZPoleProfile.b < -(472 * 10 ^ 5) ∧
    tripletZPoleProfile.c = zPoleDiagChi2 smEntry := by
  refine ⟨?_, ?_, ?_, ?_, zPoleQuadProfile_c_eq_sm _⟩ <;>
    (simp [tripletZPoleProfile, zPoleQuadProfile, covQuadProfile, tripletZPoleDirQ,
      ewZPoleObs5MatrixQ, ewZPoleRelMatrixQ, smZPoleBaselineQ, lepSldEWPrecision2006,
      lepSldEWSMBenchmark2006, smeftVevSqQ, ewVevGeV, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, Fin.sum_univ_five]; norm_num)

private lemma zPrimeObs9Profile_coeffs :
    (3561 * 10 ^ 12 : ℚ) < zPrimeObs9Profile.a ∧ zPrimeObs9Profile.a < 3562 * 10 ^ 12 ∧
    (-(6623 * 10 ^ 4) : ℚ) < zPrimeObs9Profile.b ∧ zPrimeObs9Profile.b < -(6622 * 10 ^ 4) ∧
    zPrimeObs9Profile.c = jointObs9Chi2 smEntry := by
  refine ⟨?_, ?_, ?_, ?_, obs9QuadProfile_c_eq_sm _⟩ <;>
    (simp [zPrimeObs9Profile, obs9QuadProfile, covQuadProfile, rareQuadProfile,
      RatQuadProfile.add, zPrimeObs9DirQ, lhcRun2HiggsCouplingCov, pdg2024WMass, smeftVevSqQ,
      smeftMWSchemeFactorQ, smeftSin2ThetaWQ, ewVevGeV, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]; norm_num)

private lemma zPrimeZPoleProfile_coeffs :
    (1061 * 10 ^ 12 : ℚ) < zPrimeZPoleProfile.a ∧ zPrimeZPoleProfile.a < 1062 * 10 ^ 12 ∧
    (-(2781 * 10 ^ 4) : ℚ) < zPrimeZPoleProfile.b ∧ zPrimeZPoleProfile.b < -(2780 * 10 ^ 4) ∧
    zPrimeZPoleProfile.c = zPoleDiagChi2 smEntry := by
  refine ⟨?_, ?_, ?_, ?_, zPoleQuadProfile_c_eq_sm _⟩ <;>
    (simp [zPrimeZPoleProfile, zPoleQuadProfile, covQuadProfile, zPrimeZPoleDirQ,
      ewZPoleObs5MatrixQ, ewZPoleRelMatrixQ, smZPoleBaselineQ, lepSldEWPrecision2006,
      lepSldEWSMBenchmark2006, smeftVevSqQ, ewVevGeV, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, Fin.sum_univ_five]; norm_num)

private lemma leptoquarkS3Obs9Profile_coeffs :
    (1165 * 10 ^ 16 : ℚ) < leptoquarkS3Obs9Profile.a ∧
    leptoquarkS3Obs9Profile.a < 1166 * 10 ^ 16 ∧
    (-(3592 * 10 ^ 6) : ℚ) < leptoquarkS3Obs9Profile.b ∧
    leptoquarkS3Obs9Profile.b < -(3591 * 10 ^ 6) ∧
    leptoquarkS3Obs9Profile.c = jointObs9Chi2 smEntry := by
  refine ⟨?_, ?_, ?_, ?_, obs9QuadProfile_c_eq_sm _⟩ <;>
    (simp [leptoquarkS3Obs9Profile, obs9QuadProfile, covQuadProfile, rareQuadProfile,
      RatQuadProfile.add, leptoquarkS3Obs9DirQ, hflavRareFlavor2024, pdg2024BsToMuMu,
      smeftBsMuMuFactorQ, alphaMZInvPDG, smeftVevSqQ, ewVevGeV, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]; norm_num)

private lemma chi2Crit1_eq : chi2CritOfDof 1 .alpha005 = 384 / 100 := rfl
private lemma pow4_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by
  have : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [this]; positivity

/-! ## 2. Exact Continuous Profile Minimization & Goodness-of-Fit Range Theorems -/

/-- **Real Scalar Singlet `S ~ (1, 1)_0` Exact Linearized Profile-`χ²` & Goodness-of-Fit Range:**
physical best fit is identically the Standard Model (`θ_phys* = 0`, `Δχ²_phys = 0`, for both
minimal and full 3-input singlets), unconstrained `Δχ²_unc < 3.84`, `[0, 2.48 × 10⁻⁶ GeV⁻²]`
lies inside the 9-dof goodness-of-fit pass range (`χ² < 16.92`), and every
`θ ≥ 2.49 × 10⁻⁶ GeV⁻²` (`500 GeV ≤ M_S ≤ 633 GeV` with `|κ_S| ≥ M_S` in the heavy-mediator
dim-6 EFT window) exceeds the 9-dof goodness-of-fit cutoff `16.92`. -/
theorem singlet_profile_scan_theorem :
    (singletObs9Profile.bestFitPhysQ = 0 ∧ singletObs9Profile.minChi2PhysQ = jointObs9Chi2 smEntry ∧
      singletObs9Profile.deltaChi2PhysQ = 0 ∧
      singletObs9Profile.deltaChi2UncQ < chi2CritOfDof 1 .alpha005) ∧
    (∀ kS lamS mS : ℝ,
      (jointObs9Chi2 smEntry : ℝ) ≤ jointObs9Chi2Real (bosonicObs9Map (matchSingletMin ![kS, mS])) ∧
      (jointObs9Chi2 smEntry : ℝ) ≤ jointObs9Chi2Real (bosonicObs9Map (matchSinglet ![kS, lamS, mS]))) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 248 / 10 ^ 8 → singletObs9Profile.evalR θ < (chi2Crit9 : ℝ)) ∧
    (∀ θ : ℝ, 249 / 10 ^ 8 ≤ θ → (chi2Crit9 : ℝ) < singletObs9Profile.evalR θ) ∧
    (∀ kS lamS mS : ℝ, 249 / 10 ^ 8 ≤ kS ^ 2 / mS ^ 4 →
      (chi2Crit9 : ℝ) < jointObs9Chi2Real (bosonicObs9Map (matchSingletMin ![kS, mS])) ∧
      (chi2Crit9 : ℝ) < jointObs9Chi2Real (bosonicObs9Map (matchSinglet ![kS, lamS, mS]))) ∧
    (∀ kS lamS mS : ℝ, 500 ≤ mS → mS ≤ 633 → mS ≤ |kS| →
      (chi2Crit9 : ℝ) < jointObs9Chi2Real (bosonicObs9Map (matchSinglet ![kS, lamS, mS]))) := by
  obtain ⟨ha1, ha2, hb1, hb2, hc⟩ := singletObs9Profile_coeffs
  have haPos : 0 < singletObs9Profile.a := by linarith
  have hbPos : 0 < singletObs9Profile.b := by linarith
  obtain ⟨hbf, hmin, hd0⟩ := singletObs9Profile.bestFitPhys_eq_zero_of_nonneg haPos hbPos.le
  rw [hc] at hmin
  have hdUnc : singletObs9Profile.deltaChi2UncQ < chi2CritOfDof 1 .alpha005 := by
    rw [chi2Crit1_eq]; unfold RatQuadProfile.deltaChi2UncQ; rw [div_lt_iff₀ haPos]; nlinarith
  obtain ⟨hAllow, hExcl⟩ := quad_right_partition (by norm_num) ha1 ha2 hb1 hb2
    (hc.symm ▸ sm_obs9_chi2_tight.1) (hc.symm ▸ sm_obs9_chi2_tight.2)
    (θA := 248 / 10 ^ 8) (θE := 249 / 10 ^ 8) (crit := chi2Crit9)
    (by norm_num) (by norm_num) (by norm_num) (by unfold chi2Crit9; norm_num)
    (by unfold chi2Crit9; norm_num) (by unfold chi2Crit9; norm_num)
  refine ⟨⟨hbf, hmin, hd0, hdUnc⟩, ?_, fun θ h0 hhi => hAllow θ h0 (by norm_num; linarith),
    fun θ hlo => hExcl θ (by norm_num; linarith), ?_, ?_⟩
  · intro kS lamS mS; obtain ⟨e1, e2⟩ := singlet_obs9_chi2_eq_profile kS lamS mS
    have hge := singletObs9Profile.evalR_ge_minChi2Phys haPos (div_nonneg (sq_nonneg kS) (pow4_nonneg mS))
    rw [hmin] at hge; exact ⟨e1.symm ▸ hge, e2.symm ▸ hge⟩
  · intro kS lamS mS hθ; obtain ⟨e1, e2⟩ := singlet_obs9_chi2_eq_profile kS lamS mS
    exact ⟨e1.symm ▸ hExcl _ (by norm_num; linarith), e2.symm ▸ hExcl _ (by norm_num; linarith)⟩
  · intro kS lamS mS hm500 hmLe hkGe
    have hmPos : 0 < mS := by linarith
    have hsqk : mS ^ 2 ≤ kS ^ 2 := by rw [← sq_abs kS]; nlinarith [abs_nonneg kS]
    have hrat : (249 / 10 ^ 8 : ℝ) ≤ kS ^ 2 / mS ^ 4 := by
      rw [le_div_iff₀ (pow_pos hmPos 4)]
      have hm2 : mS ^ 2 ≤ 633 ^ 2 := by nlinarith
      have : mS ^ 4 = mS ^ 2 * mS ^ 2 := by ring
      nlinarith [sq_nonneg mS]
    exact (singlet_obs9_chi2_eq_profile kS lamS mS).2.symm ▸ hExcl _ (by norm_num; linarith)

/-- **Real Scalar Triplet `Ξ ~ (1, 3)_0` Exact Linearized Profile-`χ²` & Goodness-of-Fit Range:**
uniformly for arbitrary quartic `lam : ℝ`, `θ_phys* ∈ (4.67, 4.69) × 10⁻⁹ GeV⁻²`,
`χ²_min ∈ (3.08, 3.10)`, `Δχ² ∈ (1.247, 1.250) < 3.84` (and `Δχ²_Z < 3.84`),
`[0, 2.02 × 10⁻⁸ GeV⁻²]` lies inside both the 9-dof `Obs 9` and 5-dof `Z`-pole goodness-of-fit
pass ranges, `θ ≥ 2.03 × 10⁻⁸ GeV⁻²` (`|κ_Ξ| ≥ 143 GeV` at `M_Ξ = 1 TeV`) exceeds `chi2Crit9`,
and `θ ≥ 3.23 × 10⁻⁸ GeV⁻²` exceeds `chi2CritZPole5`. -/
theorem triplet_profile_scan_theorem :
    ((467 / 10 ^ 11 : ℚ) < tripletObs9Profile.bestFitPhysQ ∧
      tripletObs9Profile.bestFitPhysQ < 469 / 10 ^ 11 ∧
      (308 / 100 : ℚ) < tripletObs9Profile.minChi2PhysQ ∧
      tripletObs9Profile.minChi2PhysQ < 310 / 100 ∧
      (1247 / 1000 : ℚ) < tripletObs9Profile.deltaChi2PhysQ ∧
      tripletObs9Profile.deltaChi2PhysQ < 1250 / 1000 ∧
      tripletObs9Profile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005 ∧
      tripletZPoleProfile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005) ∧
    (∀ lam kXi mXi : ℝ,
      (tripletObs9Profile.minChi2PhysQ : ℝ) ≤
        jointObs9Chi2Real (bosonicObs9Map (matchTriplet lam ![kXi, mXi]))) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 202 / 10 ^ 10 →
      tripletObs9Profile.evalR θ < (chi2Crit9 : ℝ) ∧
      tripletZPoleProfile.evalR θ < (chi2CritZPole5 : ℝ)) ∧
    (∀ θ : ℝ, 203 / 10 ^ 10 ≤ θ → (chi2Crit9 : ℝ) < tripletObs9Profile.evalR θ) ∧
    (∀ lam kXi mXi : ℝ, 203 / 10 ^ 10 ≤ kXi ^ 2 / mXi ^ 4 →
      (chi2Crit9 : ℝ) < jointObs9Chi2Real (bosonicObs9Map (matchTriplet lam ![kXi, mXi]))) ∧
    (∀ lam kXi : ℝ, 143 ≤ |kXi| →
      (chi2Crit9 : ℝ) < jointObs9Chi2Real (bosonicObs9Map (matchTriplet lam ![kXi, 1000]))) ∧
    (∀ lam kXi mXi : ℝ, 323 / 10 ^ 10 ≤ kXi ^ 2 / mXi ^ 4 →
      (chi2CritZPole5 : ℝ) < zPoleDiagChi2Real (ewZPoleObs5Map (tripletToEW8 lam ![kXi, mXi]))) := by
  obtain ⟨ha1, ha2, hb1, hb2, hc⟩ := tripletObs9Profile_coeffs
  obtain ⟨hza1, hza2, hzb1, hzb2, hzc⟩ := tripletZPoleProfile_coeffs
  obtain ⟨⟨hbf1, hbf2⟩, ⟨hd1, hd2⟩, ⟨hmin1, hmin2⟩, _⟩ :=
    quad_neg_b_bounds (by norm_num) ha1 ha2 hb1 hb2 (by norm_num)
      (hc.symm ▸ sm_obs9_chi2_tight.1) (hc.symm ▸ sm_obs9_chi2_tight.2)
  obtain ⟨_, ⟨_, hzd2⟩, _, _⟩ :=
    quad_neg_b_bounds (by norm_num) hza1 hza2 hzb1 hzb2 (by norm_num)
      (hzc.symm ▸ sm_zpole_chi2_tight.1) (hzc.symm ▸ sm_zpole_chi2_tight.2)
  obtain ⟨hAllow9, hExcl9⟩ := quad_right_partition (by norm_num) ha1 ha2 hb1 hb2
    (hc.symm ▸ sm_obs9_chi2_tight.1) (hc.symm ▸ sm_obs9_chi2_tight.2)
    (θA := 202 / 10 ^ 10) (θE := 203 / 10 ^ 10) (crit := chi2Crit9)
    (by norm_num) (by norm_num) (by norm_num) (by unfold chi2Crit9; norm_num)
    (by unfold chi2Crit9; norm_num) (by unfold chi2Crit9; norm_num)
  obtain ⟨hAllowZ, hExclZ⟩ := quad_right_partition (by norm_num) hza1 hza2 hzb1 hzb2
    (hzc.symm ▸ sm_zpole_chi2_tight.1) (hzc.symm ▸ sm_zpole_chi2_tight.2)
    (θA := 202 / 10 ^ 10) (θE := 323 / 10 ^ 10) (crit := chi2CritZPole5)
    (by norm_num) (by norm_num) (by norm_num) (by rw [chi2Crit9_lt_fallback.2.2]; norm_num)
    (by rw [chi2Crit9_lt_fallback.2.2]; norm_num) (by rw [chi2Crit9_lt_fallback.2.2]; norm_num)
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [chi2Crit1_eq]; linarith, by rw [chi2Crit1_eq]; linarith⟩,
    ?_, fun θ h0 hhi => ⟨hAllow9 θ h0 (by norm_num; linarith), hAllowZ θ h0 (by norm_num; linarith)⟩,
    fun θ hlo => hExcl9 θ (by norm_num; linarith), ?_, ?_, ?_⟩
  · intro lam kXi mXi; rw [(triplet_chi2_eq_profile lam kXi mXi).1]
    exact tripletObs9Profile.evalR_ge_minChi2Phys (by linarith)
      (div_nonneg (sq_nonneg kXi) (pow4_nonneg mXi))
  · intro lam kXi mXi hθ
    rw [(triplet_chi2_eq_profile lam kXi mXi).1]; exact hExcl9 _ (by norm_num; linarith)
  · intro lam kXi hk; rw [(triplet_chi2_eq_profile lam kXi 1000).1]
    have hsq : (143 : ℝ) ^ 2 ≤ kXi ^ 2 := by rw [← sq_abs kXi]; nlinarith [abs_nonneg kXi]
    exact hExcl9 _ (by norm_num; linarith)
  · intro lam kXi mXi hθ
    rw [(triplet_chi2_eq_profile lam kXi mXi).2]; exact hExclZ _ (by norm_num; linarith)

/-- **Heavy Hypercharge `Z'` (`B₁ ~ (1, 1)_0`) Exact Linearized Profile-`χ²` & Goodness-of-Fit
Range:** `θ_phys* ∈ (1.85, 1.87) × 10⁻⁸ GeV⁻²`, `χ²_min ∈ (3.10, 3.12)`,
`Δχ² ∈ (1.231, 1.232) < 3.84` (and `Δχ²_Z < 3.84`), `[0, 8.08 × 10⁻⁸ GeV⁻²]` lies inside both
goodness-of-fit pass ranges, `θ ≥ 8.09 × 10⁻⁸ GeV⁻²` (`500 GeV ≤ M_{Z'} ≤ 3515 GeV` for
`|g'| ≥ 1` in the heavy-mediator EFT window) exceeds `chi2Crit9`, and `θ ≥ 1.13 × 10⁻⁷ GeV⁻²`
(`500 GeV ≤ M_{Z'} ≤ 2974 GeV` for `|g'| ≥ 1`) exceeds `chi2CritZPole5`. -/
theorem zprime_profile_scan_theorem :
    ((185 / 10 ^ 10 : ℚ) < zPrimeObs9Profile.bestFitPhysQ ∧
      zPrimeObs9Profile.bestFitPhysQ < 187 / 10 ^ 10 ∧
      (310 / 100 : ℚ) < zPrimeObs9Profile.minChi2PhysQ ∧
      zPrimeObs9Profile.minChi2PhysQ < 312 / 100 ∧
      (1231 / 1000 : ℚ) < zPrimeObs9Profile.deltaChi2PhysQ ∧
      zPrimeObs9Profile.deltaChi2PhysQ < 1232 / 1000 ∧
      zPrimeObs9Profile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005 ∧
      zPrimeZPoleProfile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005) ∧
    (∀ gZ mZ : ℝ,
      (zPrimeObs9Profile.minChi2PhysQ : ℝ) ≤
        jointObs9Chi2Real (ewZPrimeObs9Map (matchZPrime ![gZ, mZ]))) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 808 / 10 ^ 10 →
      zPrimeObs9Profile.evalR θ < (chi2Crit9 : ℝ) ∧
      zPrimeZPoleProfile.evalR θ < (chi2CritZPole5 : ℝ)) ∧
    (∀ θ : ℝ, 809 / 10 ^ 10 ≤ θ → (chi2Crit9 : ℝ) < zPrimeObs9Profile.evalR θ) ∧
    (∀ gZ mZ : ℝ, 809 / 10 ^ 10 ≤ gZ ^ 2 / mZ ^ 2 →
      (chi2Crit9 : ℝ) < jointObs9Chi2Real (ewZPrimeObs9Map (matchZPrime ![gZ, mZ]))) ∧
    (∀ gZ mZ : ℝ, 500 ≤ mZ → mZ ≤ 3515 → 1 ≤ |gZ| →
      (chi2Crit9 : ℝ) < jointObs9Chi2Real (ewZPrimeObs9Map (matchZPrime ![gZ, mZ]))) ∧
    (∀ gZ mZ : ℝ, 500 ≤ mZ → mZ ≤ 2974 → 1 ≤ |gZ| →
      (chi2CritZPole5 : ℝ) < zPoleDiagChi2Real (ewZPoleObs5Map (matchZPrime ![gZ, mZ]))) := by
  obtain ⟨ha1, ha2, hb1, hb2, hc⟩ := zPrimeObs9Profile_coeffs
  obtain ⟨hza1, hza2, hzb1, hzb2, hzc⟩ := zPrimeZPoleProfile_coeffs
  obtain ⟨⟨hbf1, hbf2⟩, ⟨hd1, hd2⟩, ⟨hmin1, hmin2⟩, _⟩ :=
    quad_neg_b_bounds (by norm_num) ha1 ha2 hb1 hb2 (by norm_num)
      (hc.symm ▸ sm_obs9_chi2_tight.1) (hc.symm ▸ sm_obs9_chi2_tight.2)
  obtain ⟨_, ⟨_, hzd2⟩, _, _⟩ :=
    quad_neg_b_bounds (by norm_num) hza1 hza2 hzb1 hzb2 (by norm_num)
      (hzc.symm ▸ sm_zpole_chi2_tight.1) (hzc.symm ▸ sm_zpole_chi2_tight.2)
  obtain ⟨hAllow9, hExcl9⟩ := quad_right_partition (by norm_num) ha1 ha2 hb1 hb2
    (hc.symm ▸ sm_obs9_chi2_tight.1) (hc.symm ▸ sm_obs9_chi2_tight.2)
    (θA := 808 / 10 ^ 10) (θE := 809 / 10 ^ 10) (crit := chi2Crit9)
    (by norm_num) (by norm_num) (by norm_num) (by unfold chi2Crit9; norm_num)
    (by unfold chi2Crit9; norm_num) (by unfold chi2Crit9; norm_num)
  obtain ⟨hAllowZ, hExclZ⟩ := quad_right_partition (by norm_num) hza1 hza2 hzb1 hzb2
    (hzc.symm ▸ sm_zpole_chi2_tight.1) (hzc.symm ▸ sm_zpole_chi2_tight.2)
    (θA := 808 / 10 ^ 10) (θE := 113 / 10 ^ 9) (crit := chi2CritZPole5)
    (by norm_num) (by norm_num) (by norm_num) (by rw [chi2Crit9_lt_fallback.2.2]; norm_num)
    (by rw [chi2Crit9_lt_fallback.2.2]; norm_num) (by rw [chi2Crit9_lt_fallback.2.2]; norm_num)
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [chi2Crit1_eq]; linarith, by rw [chi2Crit1_eq]; linarith⟩,
    ?_, fun θ h0 hhi => ⟨hAllow9 θ h0 (by norm_num; linarith), hAllowZ θ h0 (by norm_num; linarith)⟩,
    fun θ hlo => hExcl9 θ (by norm_num; linarith), ?_, ?_, ?_⟩
  · intro gZ mZ; rw [(zprime_chi2_eq_profile gZ mZ).1]
    exact zPrimeObs9Profile.evalR_ge_minChi2Phys (by linarith) (div_nonneg (sq_nonneg gZ) (sq_nonneg mZ))
  · intro gZ mZ hθ; rw [(zprime_chi2_eq_profile gZ mZ).1]; exact hExcl9 _ (by norm_num; linarith)
  · intro gZ mZ hm500 hmLe hg
    have hmPos : 0 < mZ := by linarith
    rw [(zprime_chi2_eq_profile gZ mZ).1]; apply hExcl9
    have hg2 : (1 : ℝ) ≤ gZ ^ 2 := by rw [← sq_abs gZ]; nlinarith [abs_nonneg gZ]
    have hm2 : mZ ^ 2 ≤ 3515 ^ 2 := by nlinarith
    have hrat : (809 / 10 ^ 10 : ℝ) ≤ gZ ^ 2 / mZ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hmPos)]; nlinarith
    norm_num; linarith
  · intro gZ mZ hm500 hmLe hg
    have hmPos : 0 < mZ := by linarith
    rw [(zprime_chi2_eq_profile gZ mZ).2]; apply hExclZ
    have hg2 : (1 : ℝ) ≤ gZ ^ 2 := by rw [← sq_abs gZ]; nlinarith [abs_nonneg gZ]
    have hm2 : mZ ^ 2 ≤ 2974 ^ 2 := by nlinarith
    have hrat : (113 / 10 ^ 9 : ℝ) ≤ gZ ^ 2 / mZ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hmPos)]; nlinarith
    norm_num; linarith

/-- **Scalar Triplet Leptoquark `S₃ ~ (3̄, 3)_{1/3}` Linearized Small-`δ` Profile-`χ²` &
Goodness-of-Fit Range:** for the linearized dim-6 forward map `leptoquarkObs9Map`
(`BR / BR_SM = 1 - δ`, valid for small perturbations `|δ| ≪ 1` around the SM branch
`C₁₀ ≈ C₁₀^{SM}`), `θ* ∈ (3.07, 3.09) × 10⁻¹⁰ GeV⁻²`, `χ²_min ∈ (3.22, 3.24)`,
`Δχ² ∈ (1.105, 1.108) < 3.84`, `[-7.7 × 10⁻¹⁰, 1.39 × 10⁻⁹] GeV⁻²` lies inside the 9-dof
goodness-of-fit pass range, and `θ ≤ -7.8 × 10⁻¹⁰` or `θ ≥ 1.40 × 10⁻⁹` exceeds `chi2Crit9`
under the linearized forward map. (In the full quadratic amplitude `BR / BR_SM = (1 - δ/2)²`,
a second sign-flipped `C₁₀ ≈ -C₁₀^{SM}` window exists near `θ ≈ 1.41 × 10⁻⁸ GeV⁻²`, outside
the linear EFT regime, and the upper SM-branch edge shifts from `1.40` to `≈ 1.57 × 10⁻⁹`.) -/
theorem leptoquarkS3_profile_scan_theorem :
    ((307 / 10 ^ 12 : ℚ) < leptoquarkS3Obs9Profile.bestFitUncQ ∧
      leptoquarkS3Obs9Profile.bestFitUncQ < 309 / 10 ^ 12 ∧
      (322 / 100 : ℚ) < leptoquarkS3Obs9Profile.minChi2UncQ ∧
      leptoquarkS3Obs9Profile.minChi2UncQ < 324 / 100 ∧
      (1105 / 1000 : ℚ) < leptoquarkS3Obs9Profile.deltaChi2UncQ ∧
      leptoquarkS3Obs9Profile.deltaChi2UncQ < 1108 / 1000 ∧
      leptoquarkS3Obs9Profile.deltaChi2UncQ < chi2CritOfDof 1 .alpha005) ∧
    (∀ yProd mS3 : ℝ,
      (leptoquarkS3Obs9Profile.minChi2UncQ : ℝ) ≤
        jointObs9Chi2Real (leptoquarkObs9Map (matchLeptoquarkS3 ![yProd, mS3]))) ∧
    (∀ θ : ℝ, -(77 / 10 ^ 11) ≤ θ → θ ≤ 139 / 10 ^ 11 →
      leptoquarkS3Obs9Profile.evalR θ < (chi2Crit9 : ℝ)) ∧
    (∀ θ : ℝ, (θ ≤ -(78 / 10 ^ 11) ∨ 140 / 10 ^ 11 ≤ θ) →
      (chi2Crit9 : ℝ) < leptoquarkS3Obs9Profile.evalR θ) ∧
    (∀ yProd mS3 : ℝ, (yProd / mS3 ^ 2 ≤ -(78 / 10 ^ 11) ∨ 140 / 10 ^ 11 ≤ yProd / mS3 ^ 2) →
      (chi2Crit9 : ℝ) <
        jointObs9Chi2Real (leptoquarkObs9Map (matchLeptoquarkS3 ![yProd, mS3]))) := by
  obtain ⟨ha1, ha2, hb1, hb2, hc⟩ := leptoquarkS3Obs9Profile_coeffs
  have haPos : 0 < leptoquarkS3Obs9Profile.a := by linarith
  obtain ⟨⟨hbf1, hbf2⟩, ⟨hd1, hd2⟩, ⟨hmin1, hmin2⟩, ⟨hbfEq, hminEq, hdEq⟩⟩ :=
    quad_neg_b_bounds (by norm_num) ha1 ha2 hb1 hb2 (by norm_num)
      (hc.symm ▸ sm_obs9_chi2_tight.1) (hc.symm ▸ sm_obs9_chi2_tight.2)
  rw [hbfEq] at hbf1 hbf2; rw [hdEq] at hd1 hd2; rw [hminEq] at hmin1 hmin2
  have hAllowL : leptoquarkS3Obs9Profile.evalR ((-(77 / 10 ^ 11) : ℚ) : ℝ) < (chi2Crit9 : ℝ) := by
    rw [← RatQuadProfile.evalQ_cast]; exact_mod_cast (by
      unfold RatQuadProfile.evalQ chi2Crit9
      nlinarith [sm_obs9_chi2_tight.2] : leptoquarkS3Obs9Profile.evalQ (-(77 / 10 ^ 11)) < chi2Crit9)
  have hAllowR : leptoquarkS3Obs9Profile.evalR ((139 / 10 ^ 11 : ℚ) : ℝ) < (chi2Crit9 : ℝ) := by
    rw [← RatQuadProfile.evalQ_cast]; exact_mod_cast (by
      unfold RatQuadProfile.evalQ chi2Crit9
      nlinarith [sm_obs9_chi2_tight.2] : leptoquarkS3Obs9Profile.evalQ (139 / 10 ^ 11) < chi2Crit9)
  have hExclL : (chi2Crit9 : ℝ) < leptoquarkS3Obs9Profile.evalR ((-(78 / 10 ^ 11) : ℚ) : ℝ) := by
    rw [← RatQuadProfile.evalQ_cast]; exact_mod_cast (by
      unfold RatQuadProfile.evalQ chi2Crit9
      nlinarith [sm_obs9_chi2_tight.1] : chi2Crit9 < leptoquarkS3Obs9Profile.evalQ (-(78 / 10 ^ 11)))
  have hExclR : (chi2Crit9 : ℝ) < leptoquarkS3Obs9Profile.evalR ((140 / 10 ^ 11 : ℚ) : ℝ) := by
    rw [← RatQuadProfile.evalQ_cast]; exact_mod_cast (by
      unfold RatQuadProfile.evalQ chi2Crit9
      nlinarith [sm_obs9_chi2_tight.1] : chi2Crit9 < leptoquarkS3Obs9Profile.evalQ (140 / 10 ^ 11))
  have hExclAll : ∀ θ : ℝ, (θ ≤ -(78 / 10 ^ 11) ∨ 140 / 10 ^ 11 ≤ θ) →
      (chi2Crit9 : ℝ) < leptoquarkS3Obs9Profile.evalR θ := by
    intro θ hθ; rcases hθ with hL | hR
    · exact leptoquarkS3Obs9Profile.evalR_gt_of_le_left haPos
        (by exact_mod_cast (by linarith : -(78 / 10 ^ 11 : ℚ) ≤ leptoquarkS3Obs9Profile.bestFitUncQ))
        hExclL (by norm_num; linarith)
    · exact leptoquarkS3Obs9Profile.evalR_gt_of_ge_right haPos
        (by exact_mod_cast (by linarith : leptoquarkS3Obs9Profile.bestFitUncQ ≤ 140 / 10 ^ 11))
        hExclR (by norm_num; linarith)
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [chi2Crit1_eq]; linarith⟩, ?_, ?_, hExclAll, ?_⟩
  · intro yProd mS3; rw [leptoquarkS3_chi2_eq_profile]
    exact leptoquarkS3Obs9Profile.evalR_ge_minChi2Unc haPos _
  · intro θ hlo hhi
    exact leptoquarkS3Obs9Profile.evalR_lt_on_interval haPos hAllowL hAllowR
      (by norm_num; linarith) (by norm_num; linarith)
  · intro yProd mS3 hθ; rw [leptoquarkS3_chi2_eq_profile]; exact hExclAll _ hθ

/-! ## 3. Profile-Fitted Best-Fit Occam Suite, Finite-Grid Scan Witness, and Master Theorem -/

def singletBestFitEntry : HEPDataSMEFTEntry :=
  ⟨"Singlet_BestFit", .numericalComputed "Exact physical profile-chi2 minimum of matchSinglet on Obs 9 (theta* = 0)"
      "Linearized O(v^2/M_S^2) tree-level SMEFT truncation tolerance",
    obs9RayQ singletObs9DirQ singletObs9Profile.bestFitPhysQ, smZPoleBaselineQ, 1, 1⟩
def tripletBestFitEntry : HEPDataSMEFTEntry :=
  ⟨"Triplet_BestFit", .numericalComputed "Exact physical profile-chi2 minimum of matchTriplet on Obs 9"
      "Linearized {alpha, G_F, m_Z}-scheme custodial delta M_W and 1-loop triplet matching tolerance",
    obs9RayQ tripletObs9DirQ tripletObs9Profile.bestFitPhysQ,
    zPoleRayQ tripletZPoleDirQ tripletObs9Profile.bestFitPhysQ, 1, 1⟩
def zPrimeBestFitEntry : HEPDataSMEFTEntry :=
  ⟨"ZPrime_BestFit", .numericalComputed "Exact physical profile-chi2 minimum of matchZPrime on Obs 9"
      "Linearized {alpha, G_F, m_Z}-scheme EW/Z-pole SMEFT matching tolerance",
    obs9RayQ zPrimeObs9DirQ zPrimeObs9Profile.bestFitPhysQ,
    zPoleRayQ zPrimeZPoleDirQ zPrimeObs9Profile.bestFitPhysQ, 1, 1⟩
def leptoquarkS3BestFitEntry : HEPDataSMEFTEntry :=
  ⟨"LeptoquarkS3_BestFit", .numericalComputed "Exact unconstrained profile-chi2 minimum of matchLeptoquarkS3 on Obs 9"
      "Tree-level C_10 matching and SM B_s -> mu+ mu- theory tolerance",
    obs9RayQ leptoquarkS3Obs9DirQ leptoquarkS3Obs9Profile.bestFitUncQ, smZPoleBaselineQ, 1, 1⟩
def hepdataSMEFTProfileFittedSuite : List HEPDataSMEFTEntry :=
  [smEntry, singletBestFitEntry, tripletBestFitEntry, zPrimeBestFitEntry, leptoquarkS3BestFitEntry]

private lemma occamBetter_1dial_of_lt {a b : HEPDataSMEFTEntry}
    (ha : a.freeDials = 1 ∧ a.testedDials = 1) (hb : b.freeDials = 1 ∧ b.testedDials = 1)
    (hchi : jointObs9Chi2 a < jointObs9Chi2 b) :
    occamBetter (scoreHEPDataSMEFT a) (scoreHEPDataSMEFT b) = true := by
  rw [occamBetter_eq_true_iff]; right; right; right
  simp [scoreHEPDataSMEFT, OccamCandidateSummary.testedPredictions,
    OccamCandidateSummary.futurePredictions, ha.1, ha.2, hb.1, hb.2, hchi]

/-- **Profile-Fitted Occam Ranking Theorem:** evaluating every 1-parameter UV completion at its
exact global physical profile-`χ²` minimum yields five passing models with strict best-fit `χ²`
ordering `Triplet < ZPrime < LeptoquarkS3 < Singlet = SM`, yet lexicographic Occam selection
still selects the 0-parameter Standard Model. -/
theorem hepdata_smeft_profile_fitted_occam_ranking :
    (jointObs9Chi2 singletBestFitEntry = singletObs9Profile.minChi2PhysQ ∧
      jointObs9Chi2 tripletBestFitEntry = tripletObs9Profile.minChi2PhysQ ∧
      jointObs9Chi2 zPrimeBestFitEntry = zPrimeObs9Profile.minChi2PhysQ ∧
      jointObs9Chi2 leptoquarkS3BestFitEntry = leptoquarkS3Obs9Profile.minChi2UncQ) ∧
    (jointObs9Chi2 tripletBestFitEntry < jointObs9Chi2 zPrimeBestFitEntry ∧
      jointObs9Chi2 zPrimeBestFitEntry < jointObs9Chi2 leptoquarkS3BestFitEntry ∧
      jointObs9Chi2 leptoquarkS3BestFitEntry < jointObs9Chi2 singletBestFitEntry ∧
      jointObs9Chi2 singletBestFitEntry = jointObs9Chi2 smEntry) ∧
    (hepdataSMEFTProfileFittedSuite.all (·.hasValidProvenance) = true ∧
      hepdataSMEFTProfileFittedSuite.all (fun e =>
        decide (e.zPolePred 0 = lepSldEWSMBenchmark2006 0)) = true ∧
      passesHEPDataSMEFT singletBestFitEntry = true ∧ passesHEPDataSMEFT tripletBestFitEntry = true ∧
      passesHEPDataSMEFT zPrimeBestFitEntry = true ∧ passesHEPDataSMEFT leptoquarkS3BestFitEntry = true) ∧
    (occamRank (hepdataSMEFTProfileFittedSuite.map scoreHEPDataSMEFT) =
        [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT tripletBestFitEntry,
         scoreHEPDataSMEFT zPrimeBestFitEntry, scoreHEPDataSMEFT leptoquarkS3BestFitEntry,
         scoreHEPDataSMEFT singletBestFitEntry] ∧
      occamSelect (hepdataSMEFTProfileFittedSuite.map scoreHEPDataSMEFT) =
        some (scoreHEPDataSMEFT smEntry)) := by
  have hS_eq : jointObs9Chi2 singletBestFitEntry = singletObs9Profile.minChi2PhysQ :=
    obs9RayQ_jointChi2_eq singletObs9DirQ _ singletBestFitEntry rfl
  have hT_eq : jointObs9Chi2 tripletBestFitEntry = tripletObs9Profile.minChi2PhysQ :=
    obs9RayQ_jointChi2_eq tripletObs9DirQ _ tripletBestFitEntry rfl
  have hZ_eq : jointObs9Chi2 zPrimeBestFitEntry = zPrimeObs9Profile.minChi2PhysQ :=
    obs9RayQ_jointChi2_eq zPrimeObs9DirQ _ zPrimeBestFitEntry rfl
  have hL_eq : jointObs9Chi2 leptoquarkS3BestFitEntry = leptoquarkS3Obs9Profile.minChi2UncQ := by
    rw [obs9RayQ_jointChi2_eq leptoquarkS3Obs9DirQ _ leptoquarkS3BestFitEntry rfl]
    exact leptoquarkS3Obs9Profile.evalQ_at_bestFitUnc (by linarith [leptoquarkS3Obs9Profile_coeffs.1])
  have hS_sm : jointObs9Chi2 singletBestFitEntry = jointObs9Chi2 smEntry := by
    rw [hS_eq, singlet_profile_scan_theorem.1.2.1]
  have hT_lt_Z : jointObs9Chi2 tripletBestFitEntry < jointObs9Chi2 zPrimeBestFitEntry := by
    rw [hT_eq, hZ_eq]
    have hT : tripletObs9Profile.minChi2PhysQ = jointObs9Chi2 smEntry - tripletObs9Profile.deltaChi2PhysQ := by
      unfold RatQuadProfile.deltaChi2PhysQ; rw [tripletObs9Profile_coeffs.2.2.2.2]; ring
    have hZ : zPrimeObs9Profile.minChi2PhysQ = jointObs9Chi2 smEntry - zPrimeObs9Profile.deltaChi2PhysQ := by
      unfold RatQuadProfile.deltaChi2PhysQ; rw [zPrimeObs9Profile_coeffs.2.2.2.2]; ring
    rw [hT, hZ]
    linarith [triplet_profile_scan_theorem.1.2.2.2.2.1, zprime_profile_scan_theorem.1.2.2.2.2.2.1]
  have hZ_lt_L : jointObs9Chi2 zPrimeBestFitEntry < jointObs9Chi2 leptoquarkS3BestFitEntry := by
    rw [hZ_eq, hL_eq]; linarith [zprime_profile_scan_theorem.1.2.2.2.1, leptoquarkS3_profile_scan_theorem.1.2.2.1]
  have hL_lt_S : jointObs9Chi2 leptoquarkS3BestFitEntry < jointObs9Chi2 singletBestFitEntry := by
    rw [hL_eq, hS_sm]; linarith [leptoquarkS3_profile_scan_theorem.1.2.2.2.1, sm_obs9_chi2_tight.1]
  have hPassS : passesHEPDataSMEFT singletBestFitEntry = true := by
    have h9 : jointObs9Chi2 singletBestFitEntry ≤ chi2Crit9 := by rw [hS_sm]; exact sm_hepdata_verified.1.le
    have hZ : zPoleDiagChi2 singletBestFitEntry ≤ chi2CritZPole5 := sm_passes_lepSld_ew_2006
    simp [passesHEPDataSMEFT, decide_eq_true h9, decide_eq_true hZ]
  have hPassT : passesHEPDataSMEFT tripletBestFitEntry = true := by
    have h9 : jointObs9Chi2 tripletBestFitEntry ≤ chi2Crit9 := by
      rw [hT_eq]; unfold chi2Crit9; linarith [triplet_profile_scan_theorem.1.2.2.2.1]
    have hZ : zPoleDiagChi2 tripletBestFitEntry ≤ chi2CritZPole5 := by
      have hzeq := zPoleRayQ_chi2_eq tripletZPoleDirQ _ tripletBestFitEntry rfl
      have hR : (tripletObs9Profile.bestFitPhysQ : ℝ) < ((469 / 10 ^ 11 : ℚ) : ℝ) := by
        exact_mod_cast triplet_profile_scan_theorem.1.2.1
      have hlt := (triplet_profile_scan_theorem.2.2.1 (tripletObs9Profile.bestFitPhysQ : ℝ)
        (by exact_mod_cast tripletObs9Profile.bestFitPhysQ_nonneg) (by norm_num at hR; linarith)).2
      rw [← RatQuadProfile.evalQ_cast] at hlt; rw [hzeq]; exact_mod_cast hlt.le
    simp [passesHEPDataSMEFT, decide_eq_true h9, decide_eq_true hZ]
  have hPassZ : passesHEPDataSMEFT zPrimeBestFitEntry = true := by
    have h9 : jointObs9Chi2 zPrimeBestFitEntry ≤ chi2Crit9 := by
      rw [hZ_eq]; unfold chi2Crit9; linarith [zprime_profile_scan_theorem.1.2.2.2.1]
    have hZ : zPoleDiagChi2 zPrimeBestFitEntry ≤ chi2CritZPole5 := by
      have hzeq := zPoleRayQ_chi2_eq zPrimeZPoleDirQ _ zPrimeBestFitEntry rfl
      have hR : (zPrimeObs9Profile.bestFitPhysQ : ℝ) < ((187 / 10 ^ 10 : ℚ) : ℝ) := by
        exact_mod_cast zprime_profile_scan_theorem.1.2.1
      have hlt := (zprime_profile_scan_theorem.2.2.1 (zPrimeObs9Profile.bestFitPhysQ : ℝ)
        (by exact_mod_cast zPrimeObs9Profile.bestFitPhysQ_nonneg) (by norm_num at hR; linarith)).2
      rw [← RatQuadProfile.evalQ_cast] at hlt; rw [hzeq]; exact_mod_cast hlt.le
    simp [passesHEPDataSMEFT, decide_eq_true h9, decide_eq_true hZ]
  have hPassL : passesHEPDataSMEFT leptoquarkS3BestFitEntry = true := by
    have h9 : jointObs9Chi2 leptoquarkS3BestFitEntry ≤ chi2Crit9 := by
      rw [hL_eq]; unfold chi2Crit9; linarith [leptoquarkS3_profile_scan_theorem.1.2.2.2.1]
    have hZ : zPoleDiagChi2 leptoquarkS3BestFitEntry ≤ chi2CritZPole5 := sm_passes_lepSld_ew_2006
    simp [passesHEPDataSMEFT, decide_eq_true h9, decide_eq_true hZ]
  have hProv : hepdataSMEFTProfileFittedSuite.all (·.hasValidProvenance) = true := by decide
  have hmZ : hepdataSMEFTProfileFittedSuite.all (fun e =>
      decide (e.zPolePred 0 = lepSldEWSMBenchmark2006 0)) = true := by
    simp [hepdataSMEFTProfileFittedSuite, smEntry, singletBestFitEntry, tripletBestFitEntry,
      zPrimeBestFitEntry, leptoquarkS3BestFitEntry, smZPoleBaselineQ, zPoleRayQ_fixes_mZ]
  have hsurv : occamSurvivors (hepdataSMEFTProfileFittedSuite.map scoreHEPDataSMEFT) =
      [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT singletBestFitEntry,
       scoreHEPDataSMEFT tripletBestFitEntry, scoreHEPDataSMEFT zPrimeBestFitEntry,
       scoreHEPDataSMEFT leptoquarkS3BestFitEntry] := by
    simp only [occamSurvivors, hepdataSMEFTProfileFittedSuite, List.map_cons, List.map_nil,
      List.filter_cons, List.filter_nil,
      scoreHEPDataSMEFT_survives_eq _ (by decide : smEntry.hasValidProvenance = true),
      scoreHEPDataSMEFT_survives_eq _ (by decide : singletBestFitEntry.hasValidProvenance = true),
      scoreHEPDataSMEFT_survives_eq _ (by decide : tripletBestFitEntry.hasValidProvenance = true),
      scoreHEPDataSMEFT_survives_eq _ (by decide : zPrimeBestFitEntry.hasValidProvenance = true),
      scoreHEPDataSMEFT_survives_eq _ (by decide : leptoquarkS3BestFitEntry.hasValidProvenance = true),
      sm_hepdata_verified.2.2, hPassS, hPassT, hPassZ, hPassL, ↓reduceIte]
  have hSM_T : occamBetter (scoreHEPDataSMEFT smEntry) (scoreHEPDataSMEFT tripletBestFitEntry) = true := by
    simp [occamBetter, scoreHEPDataSMEFT, smEntry, tripletBestFitEntry]
  have hT_Z := occamBetter_1dial_of_lt (a := tripletBestFitEntry) (b := zPrimeBestFitEntry) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hT_lt_Z
  have hZ_L := occamBetter_1dial_of_lt (a := zPrimeBestFitEntry) (b := leptoquarkS3BestFitEntry) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hZ_lt_L
  have hL_S := occamBetter_1dial_of_lt (a := leptoquarkS3BestFitEntry) (b := singletBestFitEntry) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hL_lt_S
  have hT_S := occamBetter_1dial_of_lt (a := tripletBestFitEntry) (b := singletBestFitEntry) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (hT_lt_Z.trans (hZ_lt_L.trans hL_lt_S))
  have hZ_S := occamBetter_1dial_of_lt (a := zPrimeBestFitEntry) (b := singletBestFitEntry) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (hZ_lt_L.trans hL_lt_S)
  have hrank : occamRank (hepdataSMEFTProfileFittedSuite.map scoreHEPDataSMEFT) =
      [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT tripletBestFitEntry,
       scoreHEPDataSMEFT zPrimeBestFitEntry, scoreHEPDataSMEFT leptoquarkS3BestFitEntry,
       scoreHEPDataSMEFT singletBestFitEntry] := by
    unfold occamRank; rw [hsurv]
    simp [occamInsert, occamBetter_asymm hSM_T, occamBetter_asymm hT_Z,
      occamBetter_asymm hZ_L, hL_S, hT_S, hZ_S]
  exact ⟨⟨hS_eq, hT_eq, hZ_eq, hL_eq⟩, ⟨hT_lt_Z, hZ_lt_L, hL_lt_S, hS_sm⟩,
    ⟨hProv, hmZ, hPassS, hPassT, hPassZ, hPassL⟩, ⟨hrank, by simp [occamSelect, hrank]⟩⟩

/-- **Concrete Finite-Grid Profile Scan & Benchmark Containment Sanity Witness:** verifies
5-point scan grids across all four UV families (global minimality at `θ_phys*` and containment
of all 8 single-point benchmarks of `HEPDataSMEFTOccamRun` within the exact continuous allowed
and excluded zones). -/
theorem hepdata_smeft_finite_grid_scan_witness :
    ((∀ θ ∈ ([0, 200 ^ 2 / 2000 ^ 4, 248 / 10 ^ 8, 249 / 10 ^ 8, 600 ^ 2 / 500 ^ 4] : List ℝ),
        (singletObs9Profile.minChi2PhysQ : ℝ) ≤ singletObs9Profile.evalR θ) ∧
      singletObs9Profile.evalR (200 ^ 2 / 2000 ^ 4) < (chi2Crit9 : ℝ) ∧
      (chi2Crit9 : ℝ) < singletObs9Profile.evalR (600 ^ 2 / 500 ^ 4)) ∧
    ((∀ θ ∈ ([0, 50 ^ 2 / 1000 ^ 4, (tripletObs9Profile.bestFitPhysQ : ℝ), 202 / 10 ^ 10,
          250 ^ 2 / 1000 ^ 4] : List ℝ),
        (tripletObs9Profile.minChi2PhysQ : ℝ) ≤ tripletObs9Profile.evalR θ) ∧
      tripletObs9Profile.evalR (50 ^ 2 / 1000 ^ 4) < (chi2Crit9 : ℝ) ∧
      (chi2Crit9 : ℝ) < tripletObs9Profile.evalR (250 ^ 2 / 1000 ^ 4)) ∧
    ((∀ θ ∈ ([0, (1 / 3) ^ 2 / 5000 ^ 2, (zPrimeObs9Profile.bestFitPhysQ : ℝ), 808 / 10 ^ 10,
          (1 / 2) ^ 2 / 1000 ^ 2] : List ℝ),
        (zPrimeObs9Profile.minChi2PhysQ : ℝ) ≤ zPrimeObs9Profile.evalR θ) ∧
      zPrimeObs9Profile.evalR ((1 / 3) ^ 2 / 5000 ^ 2) < (chi2Crit9 : ℝ) ∧
      (chi2Crit9 : ℝ) < zPrimeObs9Profile.evalR ((1 / 2) ^ 2 / 1000 ^ 2)) ∧
    ((∀ θ ∈ ([-(1 / 400) / 1000 ^ 2, -(1 / 1000) / 3000 ^ 2, 0,
          (leptoquarkS3Obs9Profile.bestFitUncQ : ℝ), 140 / 10 ^ 11] : List ℝ),
        (leptoquarkS3Obs9Profile.minChi2UncQ : ℝ) ≤ leptoquarkS3Obs9Profile.evalR θ) ∧
      leptoquarkS3Obs9Profile.evalR (-(1 / 1000) / 3000 ^ 2) < (chi2Crit9 : ℝ) ∧
      (chi2Crit9 : ℝ) < leptoquarkS3Obs9Profile.evalR (-(1 / 400) / 1000 ^ 2)) := by
  have hSa : 0 < singletObs9Profile.a := by linarith [singletObs9Profile_coeffs.1]
  have hTa : 0 < tripletObs9Profile.a := by linarith [tripletObs9Profile_coeffs.1]
  have hZa : 0 < zPrimeObs9Profile.a := by linarith [zPrimeObs9Profile_coeffs.1]
  have hLa : 0 < leptoquarkS3Obs9Profile.a := by linarith [leptoquarkS3Obs9Profile_coeffs.1]
  refine ⟨⟨fun θ hθ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
        rcases hθ with rfl | rfl | rfl | rfl | rfl <;> exact singletObs9Profile.evalR_ge_minChi2Phys hSa (by norm_num),
      singlet_profile_scan_theorem.2.2.1 _ (by norm_num) (by norm_num),
      singlet_profile_scan_theorem.2.2.2.1 _ (by norm_num)⟩,
    ⟨fun θ hθ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
        rcases hθ with rfl | rfl | rfl | rfl | rfl <;>
          exact tripletObs9Profile.evalR_ge_minChi2Phys hTa (by first | (norm_num; done) | exact_mod_cast tripletObs9Profile.bestFitPhysQ_nonneg),
      (triplet_profile_scan_theorem.2.2.1 _ (by norm_num) (by norm_num)).1,
      triplet_profile_scan_theorem.2.2.2.1 _ (by norm_num)⟩,
    ⟨fun θ hθ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
        rcases hθ with rfl | rfl | rfl | rfl | rfl <;>
          exact zPrimeObs9Profile.evalR_ge_minChi2Phys hZa (by first | (norm_num; done) | exact_mod_cast zPrimeObs9Profile.bestFitPhysQ_nonneg),
      (zprime_profile_scan_theorem.2.2.1 _ (by norm_num) (by norm_num)).1,
      zprime_profile_scan_theorem.2.2.2.1 _ (by norm_num)⟩,
    ⟨fun θ _ => leptoquarkS3Obs9Profile.evalR_ge_minChi2Unc hLa θ,
      leptoquarkS3_profile_scan_theorem.2.2.1 _ (by norm_num) (by norm_num),
      leptoquarkS3_profile_scan_theorem.2.2.2.1 _ (Or.inl (by norm_num))⟩⟩

/-- **Master Linearized Profile-`χ²` & Goodness-of-Fit Range Theorem:** unites exact continuous
profile minimization of the linearized dim-6 forward maps, 1-dof no-significance (`Δχ² < 3.84`
across all four UV families), heavy-mediator (`M ≥ 500 GeV`) 9-dof / 5-dof goodness-of-fit
exclusions (and small-`δ` linearized SM-branch exclusion for `S₃`), and profile-fitted
`occamRank` / `occamSelect` selecting the 0-parameter Standard Model. -/
theorem hepdata_smeft_profile_scan_master :
    (singletObs9Profile.bestFitPhysQ = 0 ∧ singletObs9Profile.deltaChi2PhysQ = 0 ∧
      singletObs9Profile.deltaChi2UncQ < chi2CritOfDof 1 .alpha005 ∧
      tripletObs9Profile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005 ∧
      tripletZPoleProfile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005 ∧
      zPrimeObs9Profile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005 ∧
      zPrimeZPoleProfile.deltaChi2PhysQ < chi2CritOfDof 1 .alpha005 ∧
      leptoquarkS3Obs9Profile.deltaChi2UncQ < chi2CritOfDof 1 .alpha005) ∧
    ((∀ kS lamS mS : ℝ, 500 ≤ mS → mS ≤ 633 → mS ≤ |kS| →
        (chi2Crit9 : ℝ) < jointObs9Chi2Real (bosonicObs9Map (matchSinglet ![kS, lamS, mS]))) ∧
      (∀ lam kXi : ℝ, 143 ≤ |kXi| →
        (chi2Crit9 : ℝ) < jointObs9Chi2Real (bosonicObs9Map (matchTriplet lam ![kXi, 1000]))) ∧
      (∀ gZ mZ : ℝ, 500 ≤ mZ → mZ ≤ 3515 → 1 ≤ |gZ| →
        (chi2Crit9 : ℝ) < jointObs9Chi2Real (ewZPrimeObs9Map (matchZPrime ![gZ, mZ]))) ∧
      (∀ gZ mZ : ℝ, 500 ≤ mZ → mZ ≤ 2974 → 1 ≤ |gZ| →
        (chi2CritZPole5 : ℝ) < zPoleDiagChi2Real (ewZPoleObs5Map (matchZPrime ![gZ, mZ]))) ∧
      (∀ yProd mS3 : ℝ, (yProd / mS3 ^ 2 ≤ -(78 / 10 ^ 11) ∨ 140 / 10 ^ 11 ≤ yProd / mS3 ^ 2) →
        (chi2Crit9 : ℝ) <
          jointObs9Chi2Real (leptoquarkObs9Map (matchLeptoquarkS3 ![yProd, mS3])))) ∧
    (occamRank (hepdataSMEFTProfileFittedSuite.map scoreHEPDataSMEFT) =
        [scoreHEPDataSMEFT smEntry, scoreHEPDataSMEFT tripletBestFitEntry,
         scoreHEPDataSMEFT zPrimeBestFitEntry, scoreHEPDataSMEFT leptoquarkS3BestFitEntry,
         scoreHEPDataSMEFT singletBestFitEntry] ∧
      occamSelect (hepdataSMEFTProfileFittedSuite.map scoreHEPDataSMEFT) =
        some (scoreHEPDataSMEFT smEntry)) :=
  ⟨⟨singlet_profile_scan_theorem.1.1, singlet_profile_scan_theorem.1.2.2.1,
    singlet_profile_scan_theorem.1.2.2.2, triplet_profile_scan_theorem.1.2.2.2.2.2.2.1,
    triplet_profile_scan_theorem.1.2.2.2.2.2.2.2, zprime_profile_scan_theorem.1.2.2.2.2.2.2.1,
    zprime_profile_scan_theorem.1.2.2.2.2.2.2.2, leptoquarkS3_profile_scan_theorem.1.2.2.2.2.2.2⟩,
   ⟨singlet_profile_scan_theorem.2.2.2.2.2, triplet_profile_scan_theorem.2.2.2.2.2.1,
    zprime_profile_scan_theorem.2.2.2.2.2.1, zprime_profile_scan_theorem.2.2.2.2.2.2,
    leptoquarkS3_profile_scan_theorem.2.2.2.2⟩,
   hepdata_smeft_profile_fitted_occam_ranking.2.2.2⟩

end EverythingIsALie.Occam
