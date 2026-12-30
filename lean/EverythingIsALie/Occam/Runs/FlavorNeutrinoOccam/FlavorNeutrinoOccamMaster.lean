/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.FlavorNeutrinoOccamAudit

/-!
# Full Quark & Neutrino Flavor Texture Occam Audit Master

Unified entry point bundling the output-side (`Parameters.paramsOn` / `predictionsOn` /
tested-vs-future split), PDG 2024 / NuFIT 6.0 / DESI DR2 data tests, and constructive
self-delimiting Kraft description-length audit across quark and neutrino flavor textures:

1. **Neutrino Two-Zero Majorana Textures (`A₁`, `A₂`) vs. Unconstrained 3-Majorana Seesaw:**
   - On the `5` well-measured oscillation observables `(Δm²₂₁, Δm²₃₁, θ₁₂, θ₂₃, θ₁₃)` alone:
     `A₁` and `A₂` have `paramsOn = 5`, `testedPredictionsOn = 0`, and nonzero Lebesgue volume.
   - On `Obs (5 + 3)` (adding `(δ_CP, Σm_ν, m_{ββ}²)`): `A₁` and `A₂` have `paramsOn = 5`,
     `testedPredictionsOn = 0`, `futurePredictionsOn = 3` (`volume = 0`), versus `paramsOn = 8`,
     `predictionsOn = 0` (`volume ≠ 0`) for unconstrained 3-Majorana seesaw (`paramsOn = 9` on
     `Obs 9`). On `Obs (6 + 2)` (moving weakly constrained `δ_CP` to the measured side),
     `testedPredictionsOn = 1` and `futurePredictionsOn = 2`.
   - **Scope of the 15-Texture Neutrino Classification:** The count of `13` excluded and `2`
     viable (`{A₁, A₂}`) two-zero Majorana textures holds **for Normal Ordering under a
     `.modelInferred` flat `ΛCDM` cosmological mass-sum limit** (Planck 2018 `< 0.120 eV`,
     DESI DR1 `< 0.072 eV`, and DESI DR2 `< 0.0642 eV` are ALL tagged `.modelInferred`).
     Specifically, `3` classes (`E₁, E₂, E₃`) are excluded by oscillation data alone via
     generation decoupling, while the remaining `10` excluded classes (`B₁..B₄, C, D₁, D₂, F₁..F₃`)
     use Normal Ordering plus a `.modelInferred` `ΛCDM` mass-sum ceiling (oscillation-only
     exclusion of those `10` without cosmology is not proved here).
   - **DR1-vs-DR2 `A₂` Witness Contrast:** Contrasts the older `0.0671 eV` `A₂` witness
     (`massA2` / `a2PhysWitnessDR1Only`, passing DESI DR1 `< 0.072 eV` yet failing DESI DR2
     `< 0.0642 eV`) against the DR2-surviving `0.0640 eV` witnesses inside `A₁` `(0.0631, 0.0642) eV`
     and `A₂` `(0.0625, 0.0642) eV` with cosmology-independent `m_{ββ} = 0`.
2. **Quark Sector Basis Zeros vs. Hermitian Textures (`Obs 10` = 6 Masses + 4 CKM):**
   - **Branco–Lavoura–Mota NNI weak-basis theorem:** Every nonsingular pair `(M_u, M_d)` transforms
     by weak-basis bi-unitary transformation to 8-zero NNI form preserving all 6 masses and the
     entire CKM matrix (`paramDim = 10`, `predictions = 0`, `volume ≠ 0`).
   - **4-Zero Hermitian texture:** `paramsOn = 10`, `predictionsOn = 0`, `volume ≠ 0` (Hermiticity
     plus 4 zeros yields zero mass-mixing predictions).
   - **5-Zero Hermitian (Ramond–Roberts–Ross) & Weinberg–GST (`|V_us|² = m_d / m_s`):**
     `paramsOn = 9`, `predictionsOn = 1`, `volume = 0` (with PDG 2024 `M_Z`-scale GST witness).
   - **6-Zero Hermitian Fritzsch (`D_u = D_d = 0`):** `paramsOn = 8`, `predictionsOn = 2`,
     `volume = 0`, **EXCLUDED by PDG 2024 `|V_cb|`** across the entire `InPDG2024QuarkMassRatioBox`
     (`|V_cb| ≥ 0.055` vs. `0.0418 ± 0.0008`, pull `≥ 16.5σ`, `χ² ≥ 272.25 > 11.83`).
3. **Unified `Obs 18` Output-Side Table & Constructive Prefix-Free Kraft Occam Audit:**
   NNI (`3` bits) and 4-zero Hermitian (`5` bits) are strictly Occam-dominated by unconstrained
   `SM₃ + 3 ν_R` (`2` bits, `0` predictions); 6-zero Fritzsch (`5` bits) is excluded by `|V_cb|`;
   `A₁`/`A₂` (`6` bits = `+4` post-hoc texture-selection bits, `16×` smaller `α`-share) have
   `0` tested predictions on `Obs 15` (so they do not beat `SM₃ + 3 ν_R` on tested-only
   well-measured observables) yet yield `3` falsifiable predictions on future-testable `Obs 18`.
-/

open MeasureTheory Set
open EverythingIsALie.Data EverythingIsALie.Parameters EverythingIsALie.Predictivity
open EverythingIsALie.Likelihood EverythingIsALie.Occam
open EverythingIsALie.Occam.FlavorNeutrinoOccam

namespace EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam

/-- **Master Theorem for the Quark & Neutrino Flavor Texture Occam Audit:**
Bundles the verified output-side parameter counts, tested-vs-future splits, weak-basis NNI
reduction, Hermitian texture hierarchy, PDG 2024 `|V_cb|` exclusion of 6-zero Fritzsch,
Normal-Ordering + `.modelInferred` ΛCDM DESI DR2 neutrino provenance and witness contrast,
combined `Obs 18` table, and constructive prefix-free Kraft description-length audit. -/
theorem flavor_neutrino_occam_master :
    -- 1. Neutrino two-zero tested-vs-future parameter split (`Obs 5`, `Obs (5+3)`, `Obs (6+2)`)
    ((paramsOn obs9ToMeasured5 A1PhysicalLocus = 5 ∧ predictionsOn obs9ToMeasured5 A1PhysicalLocus = 0 ∧
        testedPredictionsOn 5 3 obs9ToPhys8 A1PhysicalLocus = 0 ∧
        futurePredictionsOn 5 3 obs9ToPhys8 A1PhysicalLocus = 3 ∧
        testedPredictionsOn 6 2 obs9ToPhys8SixTwo A1PhysicalLocus = 1) ∧
      (paramsOn obs9ToMeasured5 A2PhysicalLocus = 5 ∧ predictionsOn obs9ToMeasured5 A2PhysicalLocus = 0 ∧
        testedPredictionsOn 5 3 obs9ToPhys8 A2PhysicalLocus = 0 ∧
        futurePredictionsOn 5 3 obs9ToPhys8 A2PhysicalLocus = 3 ∧
        testedPredictionsOn 6 2 obs9ToPhys8SixTwo A2PhysicalLocus = 1) ∧
      (paramsOn obs9ToPhys8 A1PhysRegion = 8 ∧ predictionsOn obs9ToPhys8 A1PhysRegion = 0 ∧
        paramsOn id A1PhysRegion = 9)) ∧
    -- 2. Cosmological `.modelInferred` provenance, NO + ΛCDM 15-texture split (3 osc-only + 10 NO+ΛCDM / 2 viable), & DR1-vs-DR2 witness contrast
    (planck2018LambdaCDMLimit.provenance.isModelInferred = true ∧
      desiDR1LambdaCDMLimit.provenance.isModelInferred = true ∧
      desiDR2LambdaCDMLimit.provenance.isModelInferred = true ∧
      Fintype.card TwoZeroClass = 15 ∧
      Fintype.card { c : TwoZeroClass // c = .E1 ∨ c = .E2 ∨ c = .E3 } = 3 ∧
      Fintype.card { c : TwoZeroClass // c ≠ .A1 ∧ c ≠ .A2 ∧ c ≠ .E1 ∧ c ≠ .E2 ∧ c ≠ .E3 } = 10 ∧
      Fintype.card { c : TwoZeroClass // c = .A1 ∨ c = .A2 } = 2 ∧
      ¬ ClearsNuFIT60IC24DESIDR2Phys a2PhysWitnessDR1Only ∧
      ClearsNuFIT60IC24DESIDR2Phys a1DR2PhysWitness ∧ ‖a1MEE a1DR2PhysWitness‖ = 0 ∧
      ClearsNuFIT60IC24DESIDR2Phys a2DR2PhysWitness ∧ ‖a2MEE a2DR2PhysWitness‖ = 0) ∧
    -- 3. Quark basis zeros (Branco–Lavoura–Mota NNI): 0 predictions
    ((∀ Mu Md : Matrix (Fin 3) (Fin 3) ℂ, Mu.det ≠ 0 → Md.det ≠ 0 →
        ∃ UL Vu Vd : Matrix (Fin 3) (Fin 3) ℂ,
          IsUnitary3 UL ∧ IsUnitary3 Vu ∧ IsUnitary3 Vd ∧
          IsNNIMatrix (UL.conjTranspose * Mu * Vu) ∧
          IsNNIMatrix (UL.conjTranspose * Md * Vd)) ∧
      paramDim NNIRealizableObs10 = 10 ∧ volume NNIRealizableObs10 ≠ 0) ∧
    -- 4. Hermitian quark texture hierarchy on `Obs 10` & PDG 2024 `|V_cb|` exclusion of 6-zero Fritzsch
    ((paramsOn herm4ZeroObs10Map D_Herm4Zero = 10 ∧ predictionsOn herm4ZeroObs10Map D_Herm4Zero = 0 ∧
        volume (herm4ZeroObs10Map '' D_Herm4Zero) ≠ 0) ∧
      (paramsOn herm5ZeroObs10Map D_Herm5Zero = 9 ∧ predictionsOn herm5ZeroObs10Map D_Herm5Zero = 1 ∧
        volume (herm5ZeroObs10Map '' D_Herm5Zero) = 0) ∧
      (paramsOn gstObs10Map D_GST10 = 9 ∧ predictionsOn gstObs10Map D_GST10 = 1 ∧
        volume (gstObs10Map '' D_GST10) = 0) ∧
      (paramsOn fritzsch6ZeroObs10Map D_Fritzsch6Zero = 8 ∧
        predictionsOn fritzsch6ZeroObs10Map D_Fritzsch6Zero = 2 ∧
        volume (fritzsch6ZeroObs10Map '' D_Fritzsch6Zero) = 0) ∧
      (∀ p : Fin 8 → ℝ, InPDG2024QuarkMassRatioBox (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) →
        let Ou := herm2ZeroOrth (p 0) (p 1) (p 2) (p 2 - p 1 + p 0)
        let Od := herm2ZeroOrth (p 3) (p 4) (p 5) (p 5 - p 4 + p 3)
        let Vcb := hermCKMMatrix Ou Od (p 6) (p 7) 1 2
        (55 / 1000 : ℝ) ≤ ‖Vcb‖ ∧
        (chi2CritOfDof 2 .alpha3sigma : ℝ) < ((‖Vcb‖ - 418 / 10000) / (8 / 10000)) ^ 2)) ∧
    -- 5. Unified `Obs 18` table & prefix-free Kraft description-length audit
    (paramDim locusSM3Unconstrained18 = 18 ∧
      paramDim locusNNIUnconstrained18 = 18 ∧
      paramDim locusHerm4ZeroUnconstrained18 = 18 ∧
      paramDim locusGSTUnconstrained18 = 17 ∧
      paramDim locusSM3WithA1_18 = 15 ∧
      paramDim locusSM3WithA2_18 = 15 ∧
      (flavorAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ flavorModelEncoder.descLen m).sum ≤ 1 ∧
      0 < remainingAlphaOf flavorModelEncoder (1 / 20) flavorAuditMenu ∧
      flavorModelEncoder.descLen (.unconstrained, .unconstrainedMajorana) = 2 ∧
      flavorModelEncoder.descLen (.nniBasisZeros, .unconstrainedMajorana) = 3 ∧
      flavorModelEncoder.descLen (.herm4Zero, .unconstrainedMajorana) = 5 ∧
      flavorModelEncoder.descLen (.unconstrained, .twoZero .A1) = 6 ∧
      flavorModelEncoder.descLen (.unconstrained, .twoZero .A2) = 6) := by
  have hNu := a1_a2_tested_vs_future_predictions
  have hProv := neutrino_twoZero_desi_dr2_provenance_and_witness_contrast
  have hNNI := nni_quark_obs10_zero_predictions
  have h4 := herm4Zero_quark_obs10_params_and_zero_predictions
  have h5 := herm5Zero_quark_obs10_params_and_one_prediction
  have hGST := gst_quark_obs10_params_one_prediction_and_pdg2024_witness
  have h6 := fritzsch6Zero_quark_obs10_params_and_two_predictions
  have hFals := fritzsch6Zero_pdg2024_vcb_exclusion
  have h18 := combined_flavor_obs18_parameter_table
  have hKraft := flavor_occam_kraft_verdict
  refine ⟨⟨⟨hNu.1.1.1, hNu.1.1.2.1, hNu.1.2.1.2.2.1, hNu.1.2.1.2.2.2.1, hNu.1.2.2.2.1⟩,
      ⟨hNu.2.1.1.1, hNu.2.1.1.2.1, hNu.2.1.2.1.2.2.1, hNu.2.1.2.1.2.2.2.1, hNu.2.1.2.2.2.1⟩,
      ⟨hNu.2.2.1, hNu.2.2.2.1, hNu.2.2.2.2.2.1⟩⟩,
    ⟨hProv.1.1, hProv.1.2.1, hProv.1.2.2.1, hProv.2.1.1, hProv.2.1.2.1, hProv.2.1.2.2.1,
      hProv.2.1.2.2.2.1, hProv.2.2.1.2.2.2.2.2, hProv.2.2.2.1.2.1, hProv.2.2.2.1.2.2.2.2,
      hProv.2.2.2.2.2.1, hProv.2.2.2.2.2.2.2.2⟩,
    ⟨branco_lavoura_mota_nni_theorem, hNNI.2.1, hNNI.2.2.2⟩,
    ⟨h4, h5, ⟨hGST.1, hGST.2.1, hGST.2.2.1⟩, h6,
      fun p hp => ⟨(hFals.1 p hp).1, (hFals.1 p hp).2.2.2⟩⟩,
    ⟨h18.1.1, h18.2.1.1, h18.2.2.1.1, h18.2.2.2.1.1, h18.2.2.2.2.2.2.1.1, h18.2.2.2.2.2.2.2.1,
      hKraft.2.1, hKraft.2.2.1, hKraft.2.2.2.1, hKraft.2.2.2.2.1, hKraft.2.2.2.2.2.1,
      hKraft.2.2.2.2.2.2.2.2.2.1, hKraft.2.2.2.2.2.2.2.2.2.2.1⟩⟩

end EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam
