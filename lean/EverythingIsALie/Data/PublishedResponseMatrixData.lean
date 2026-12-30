/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.DetectorBinnedDatasets
import EverythingIsALie.Data.CorrelatedCovarianceData

/-!
# Published HEPData Collider Detector-Response and Migration Matrices

Exact digit-for-digit rational encodings of two published Run-2 ATLAS collider detector-response
and migration matrices downloaded verbatim from HEPData, together with their matching published
detector-level counts, backgrounds, SM truth-level bin predictions, and correlated covariance
matrices, maintaining strict `DataProvenance` separation between `rawDirect` detector-level
integer counts and `modelInferred` unfolded differential cross sections:

1. **General Invertible Forward-Folding Combinator (`forwardFoldRatCovDataset`):**
   - For any invertible rational response/migration matrix `M` with explicit rational inverse
     `M_inv` (`M_inv * M = 1`, `M * M_inv = 1`), lifts any `L D Lᵀ`-certified `RatCovDataset n`
     to its forward-folded detector-level dataset `mean = M *ᵥ D.mean`, `cov = M * D.cov * Mᵀ`,
     and proves exact `χ²` invariance `(forwardFoldRatCovDataset ... D).ratChi2Cov (M *ᵥ μ) =
     D.ratChi2Cov μ`.
2. **ATLAS Run-2 `pp → ZZ → 4ℓ` (`√s = 13 TeV`, `36.1 fb⁻¹`, `10.17182/hepdata.82224.v1`):**
   - Primary paper: ATLAS Collaboration, *"$ZZ \to \ell^+\ell^-\ell^{\prime +}\ell^{\prime -}$
     cross-section measurements and search for anomalous triple gauge couplings in 13 TeV $pp$
     collisions with the ATLAS detector"*, *Phys. Rev. D* **97**, 032005 (2018)
     [`arXiv:1709.07703`].
   - **`atlasZZ4lJets60Response`** (`10.17182/hepdata.82224.v1/t77`, `Table 77`): published
     `4 × 4` true detector-response matrix `R_{ij} = P(\text{reco } i \mid \text{true } j)` in
     bins of jet (`p_T > 60 GeV`) multiplicity `{0, 1, 2, ≥3}`, with genuine detector
     efficiencies `0.46 < ε_j = ∑_i R_{ij} < 0.61 ≤ 1`, strict row diagonal dominance
     (`det ≠ 0`), and non-negligible off-diagonal jet migration (`> 7%`).
   - **`atlasZZ4lJets60RawCounts`** (`10.17182/hepdata.82224.v1/t76`, `Table 76`, `.rawDirect`):
     raw integer detector-level counts `![860, 113, 34, 10]` (sum `= 1017`, matching Table 2 of
     `arXiv:1709.07703`), paired with published background counts `atlasZZ4lJets60Background`
     (`10.17182/hepdata.82224.v1/t75`, `Table 75`) and unfolded fiducial bin cross sections
     `atlasZZ4lJets60UnfoldedXS` (`10.17182/hepdata.82224.v1/t74`, `Table 74`, `.modelInferred`).
   - **`atlasZZ4lLeadZPtRawCounts`** (*Phys. Rev. D* **97**, 032005 (2018), Table 6,
     `.rawDirect`): raw integer detector-level counts `![998, 16, 3, 0]` across the four
     leading-`Z` `p_T` bins `[0, 295], [295, 415], [415, 555], [555, 3000] GeV` (sum `= 1017`,
     with a genuine zero-count high-`p_T` bin), paired with the published Table 6 SM total
     prediction `![950, 10.6, 2.50, 1.18]`, SM `ZZ` signal, and backgrounds.
3. **ATLAS Run-2 `ggF H → WW* → eνμν` (`√s = 13 TeV`, `139 fb⁻¹`, `10.17182/hepdata.144247.v1`):**
   - Primary paper: ATLAS Collaboration, *"Measurements of differential cross sections of Higgs
     boson production through gluon fusion in the $H \to WW^* \to e\nu\mu\nu$ final state at
     $\sqrt{s} = 13$ TeV with the ATLAS detector"*, *Eur. Phys. J. C* **83**, 774 (2023)
     [`arXiv:2301.06822`].
   - **`atlasHiggsWWPtHMigration`** (`10.17182/hepdata.144247.v1/t30`, `Table 30`): published
     `4 × 4` detector migration matrix `M_{ij} = P(\text{reco } i \mid \text{gen } j, \text{selected})`
     (conditioned on event selection, with column sums in `(0.9999999, 1]` and no overall selection
     efficiency factor) in `p_T^H ∈ {[0,30], [30,60], [60,120], [120,1000]} GeV`, with strong
     neutrino-induced off-diagonal smearing (`M_{01} > 50%`, `M_{12} > 38%`, `M_{23} > 27%`), and
     certified exact rational inverse `atlasHiggsWWPtHMigrationInv`.
   - **`atlasHiggsWWPtHUnfoldedCov`** & **`atlasHiggsWWPtHFoldedCov`**
     (`10.17182/hepdata.144247.v1/t1`, `t44`, `.modelInferred`): exact `4 × 4` correlated
     experimental + SM theory (`Powheg+Pythia8`) covariance certified via exact rational `L D Lᵀ`
     and forward-folded through `M` into detector-level `p_T^H` bins.
-/

open Finset Matrix
open scoped Matrix

namespace EverythingIsALie.Data
open EverythingIsALie.Likelihood
open EverythingIsALie.Parameters

/-! ## 1. General Invertible Forward-Folding Combinator for `RatCovDataset` -/

/-- Forward-fold any `L D Lᵀ`-certified `RatCovDataset n` through an invertible rational
detector-response or migration matrix `M` (`M_inv * M = 1`, `M * M_inv = 1`), yielding the
detector-level dataset `mean = M *ᵥ D.mean`, `cov = M * D.cov * Mᵀ` with exact factorization
`(M * D.factorL) * diagonal D.diagD * (M * D.factorL)ᵀ`. -/
def forwardFoldRatCovDataset {n : ℕ} (M M_inv : Matrix (Fin n) (Fin n) ℚ)
    (hMinv : M_inv * M = 1) (hM : M * M_inv = 1) (label : String)
    (prov : Fin n → DataProvenance) (D : RatCovDataset n) : RatCovDataset n where
  label := label
  mean := M *ᵥ D.mean
  cov := M * D.cov * Mᵀ
  factorL := M * D.factorL
  invL := D.invL * M_inv
  diagD := D.diagD
  diagD_pos := D.diagD_pos
  invL_mul_L := by
    calc (D.invL * M_inv) * (M * D.factorL)
        = D.invL * (M_inv * M) * D.factorL := by simp [Matrix.mul_assoc]
      _ = D.invL * D.factorL := by rw [hMinv, Matrix.mul_one]
      _ = 1 := D.invL_mul_L
  L_mul_invL := by
    calc (M * D.factorL) * (D.invL * M_inv)
        = M * (D.factorL * D.invL) * M_inv := by simp [Matrix.mul_assoc]
      _ = M * M_inv := by rw [D.L_mul_invL, Matrix.mul_one]
      _ = 1 := hM
  cov_eq_ldlt := by
    rw [D.cov_eq_ldlt, Matrix.transpose_mul]
    simp [Matrix.mul_assoc]
  tags := D.tags
  provenance := prov

/-- **Exact forward-folding `χ²` invariance:** evaluating the forward-folded correlated
detector-level covariance `M Σ Mᵀ` on a forward-folded prediction `M *ᵥ μ` agrees identically
with the truth-level correlated `χ²` on `μ`. -/
theorem forwardFoldRatCovDataset_ratChi2Cov_eq {n : ℕ} (M M_inv : Matrix (Fin n) (Fin n) ℚ)
    (hMinv : M_inv * M = 1) (hM : M * M_inv = 1) (label : String)
    (prov : Fin n → DataProvenance) (D : RatCovDataset n) (μ : Fin n → ℚ) :
    (forwardFoldRatCovDataset M M_inv hMinv hM label prov D).ratChi2Cov (M *ᵥ μ) =
      D.ratChi2Cov μ := by
  rw [RatCovDataset.ratChi2Cov_eq_sum_invL, RatCovDataset.ratChi2Cov_eq_sum_invL]
  have hvec : (D.invL * M_inv) *ᵥ (M *ᵥ μ - M *ᵥ D.mean) = D.invL *ᵥ (μ - D.mean) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc, hMinv, Matrix.mul_one]
  simpa [forwardFoldRatCovDataset] using congrArg
    (fun v : Fin n → ℚ => ∑ k : Fin n, (D.diagD k)⁻¹ * (v k) ^ 2) hvec

/-- Any rational square matrix with an explicit rational inverse has nonzero determinant after
casting entrywise to `ℝ`. -/
theorem det_map_ratCast_ne_zero_of_mul_eq_one {n : ℕ} (M M_inv : Matrix (Fin n) (Fin n) ℚ)
    (hMinv : M_inv * M = 1) : (M.map (Rat.cast : ℚ → ℝ)).det ≠ 0 := by
  have hcast : (M_inv.map (Rat.cast : ℚ → ℝ)) * (M.map (Rat.cast : ℚ → ℝ)) = 1 := by
    ext i j
    have h := congrFun (congrFun hMinv i) j
    have hR := congrArg (Rat.cast : ℚ → ℝ) h
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using hR
  have hdet : (M_inv.map (Rat.cast : ℚ → ℝ)).det * (M.map (Rat.cast : ℚ → ℝ)).det = 1 := by
    rw [← Matrix.det_mul, hcast, Matrix.det_one]
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-! ## 2. Published ATLAS Run-2 `ZZ → 4ℓ` Detector-Response Matrix and Raw Counts -/

/-- Exact published `4 × 4` ATLAS Run-2 `ZZ → 4ℓ` detector-response matrix `R_{ij} = P(reco i | true j)`
in bins of jet (`p_T > 60 GeV`) multiplicity `{0, 1, 2, ≥3}` (`√s = 13 TeV`, `L = 36.1 fb⁻¹`).
Every entry is verbatim `value / 100` from `response_jets60_N_binning0.yaml` in HEPData
`10.17182/hepdata.82224.v1/t77` (Table 77), ATLAS Collaboration, *Phys. Rev. D* **97**, 032005
(2018) [`arXiv:1709.07703`]. -/
def atlasZZ4lJets60ResponseMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![295240876701 / 500000000000, 53163701207 / 1000000000000,
     140706097627 / 50000000000000, 101163507427 / 1000000000000000;
     27114722611 / 2000000000000, 5087839707 / 10000000000,
     142688982383 / 2000000000000, 158781065363 / 20000000000000;
     25589008419 / 25000000000000, 204006503751 / 10000000000000,
     44868719499 / 100000000000, 5598652817 / 78125000000;
     62954063441 / 500000000000000, 27763930577 / 25000000000000,
     277173801 / 12500000000, 384905393621 / 1000000000000]

/-- Published `RatResponseMatrix 4 4` for ATLAS Run-2 `ZZ → 4ℓ` jet (`p_T > 60 GeV`)
multiplicity (`10.17182/hepdata.82224.v1/t77`, `L = 36.1 fb⁻¹`). -/
def atlasZZ4lJets60Response : RatResponseMatrix 4 4 where
  entry := atlasZZ4lJets60ResponseMatrix
  entry_nonneg := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [atlasZZ4lJets60ResponseMatrix] <;> norm_num
  colSum_le_one := fun j => by
    fin_cases j <;> simp [atlasZZ4lJets60ResponseMatrix, Fin.sum_univ_four] <;> norm_num
  lumi := 361 / 10
  lumi_pos := by norm_num

/-- Column-sum fiducial reconstruction efficiencies `ε_j = ∑_i R_{ij}` of the published ATLAS
`ZZ → 4ℓ` detector-response matrix all satisfy `0.46 < ε_j < 0.61 ≤ 1` (genuine 4-lepton
acceptance and reconstruction efficiency). -/
theorem atlasZZ4lJets60Response_eff_bounds :
    ∀ j : Fin 4,
      (46 / 100 : ℚ) < ∑ i : Fin 4, atlasZZ4lJets60Response.entry i j ∧
        ∑ i : Fin 4, atlasZZ4lJets60Response.entry i j < 61 / 100 := by
  intro j
  fin_cases j <;>
    simp [atlasZZ4lJets60Response, atlasZZ4lJets60ResponseMatrix, Fin.sum_univ_four] <;>
    norm_num

/-- The published ATLAS `ZZ → 4ℓ` detector-response matrix is strictly row-diagonally dominant
and genuinely non-diagonal (`R_{12} > 7%`, `R_{23} > 7%`). -/
theorem atlasZZ4lJets60Response_strictlyDiagDominant_and_nondiag :
    (∀ i : Fin 4,
        ∑ j ∈ Finset.univ.erase i, |atlasZZ4lJets60Response.entry i j| <
          |atlasZZ4lJets60Response.entry i i|) ∧
      (7 / 100 : ℚ) < atlasZZ4lJets60Response.entry 1 2 ∧
      (7 / 100 : ℚ) < atlasZZ4lJets60Response.entry 2 3 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [atlasZZ4lJets60Response, atlasZZ4lJets60ResponseMatrix,
        Finset.sum_erase_eq_sub, Fin.sum_univ_four] <;>
      norm_num
  · simp [atlasZZ4lJets60Response, atlasZZ4lJets60ResponseMatrix]; norm_num
  · simp [atlasZZ4lJets60Response, atlasZZ4lJets60ResponseMatrix]; norm_num

/-- Published raw integer detector-level observed data counts in the four jet (`p_T > 60 GeV`)
multiplicity bins `{0, 1, 2, ≥3}` (`860, 113, 34, 1.25 × 8 = 10`; sum `= 1017`).
Verbatim from `data_jets60_N_binning0.yaml`, HEPData `10.17182/hepdata.82224.v1/t76` (Table 76),
ATLAS Collaboration, *Phys. Rev. D* **97**, 032005 (2018) [`arXiv:1709.07703`]. -/
def atlasZZ4lJets60RawCounts : Fin 4 → ℚ := ![860, 113, 34, 10]

def atlasZZ4lJets60RawProvenance : DataProvenance :=
  .rawDirect
    "ATLAS Collaboration, Phys. Rev. D 97, 032005 (2018) [arXiv:1709.07703], HEPData 10.17182/hepdata.82224.v1/t76"

/-- Published detector-level predicted background counts (`dB/dN × width`) in the four jet
(`p_T > 60 GeV`) multiplicity bins (sum `≈ 21.389` events).
Verbatim from `bkg_jets60_N_binning0.yaml`, HEPData `10.17182/hepdata.82224.v1/t75` (Table 75),
ATLAS Collaboration, *Phys. Rev. D* **97**, 032005 (2018) [`arXiv:1709.07703`]. -/
def atlasZZ4lJets60Background : Fin 4 → ℚ :=
  ![62482067143 / 5000000000, 60516349947 / 10000000000,
    221803623553 / 100000000000, 778985717569 / 1250000000000]

/-- Published unfolded particle-level fiducial cross sections (`dσ/dN × width`, in `fb`; sum
`≈ 46.05 fb`) in the four jet (`p_T > 60 GeV`) multiplicity bins, tagged `.modelInferred`.
Verbatim from `xs_jets60_N_binning0.yaml`, HEPData `10.17182/hepdata.82224.v1/t74` (Table 74),
ATLAS Collaboration, *Phys. Rev. D* **97**, 032005 (2018) [`arXiv:1709.07703`]. -/
def atlasZZ4lJets60UnfoldedXS : Fin 4 → ℚ :=
  ![393305780461 / 10000000000, 92079556779 / 20000000000,
    19522301369 / 12500000000, 347661753387 / 625000000000]

def atlasZZ4lJets60UnfoldedProvenance : DataProvenance :=
  .modelInferred
    "Iterative Bayesian particle-level fiducial unfolding (ATLAS ZZ -> 4l)"
    "ATLAS Collaboration, Phys. Rev. D 97, 032005 (2018) [arXiv:1709.07703], HEPData 10.17182/hepdata.82224.v1/t74"

theorem atlasZZ4lJets60_counts_and_bkg_sanity :
    (∑ i : Fin 4, atlasZZ4lJets60RawCounts i = 1017) ∧
      (∀ i : Fin 4, 0 ≤ atlasZZ4lJets60RawCounts i) ∧
      (∀ i : Fin 4, 0 < atlasZZ4lJets60Background i) ∧
      (∀ i : Fin 4, 0 < atlasZZ4lJets60UnfoldedXS i) := by
  refine ⟨by simp [atlasZZ4lJets60RawCounts, Fin.sum_univ_four]; norm_num,
    fun i => by fin_cases i <;> simp [atlasZZ4lJets60RawCounts],
    fun i => by fin_cases i <;> simp [atlasZZ4lJets60Background],
    fun i => by fin_cases i <;> simp [atlasZZ4lJets60UnfoldedXS]⟩

/-- Published raw integer detector-level observed data counts (`![998, 16, 3, 0]`, sum `= 1017`)
in the four leading-`Z` `p_T` bins `[0, 295], [295, 415], [415, 555], [555, 3000] GeV` used for
the neutral anomalous triple-gauge-coupling (aTGC) search, paired with the published SM total
yield predictions (`![950, 10.6, 2.50, 1.18]`), SM `ZZ → 4ℓ` signal (`![930, 10.0, 2.34, 1.10]`),
and background estimates (`![21.2, 0.60, 0.15, 0.078]`).
Primary source: ATLAS Collaboration, *Phys. Rev. D* **97**, 032005 (2018) [`arXiv:1709.07703`],
Table 6 (same 1017-event Run-2 `36.1 fb⁻¹` dataset as HEPData `10.17182/hepdata.82224.v1`). -/
def atlasZZ4lLeadZPtRawCounts : BinnedCountDataset 4 where
  experimentName := "ATLAS Run-2 13 TeV ZZ -> 4l Leading-Z pT Raw Counts (36.1 fb^-1)"
  citation := "ATLAS Collaboration, Phys. Rev. D 97, 032005 (2018) [arXiv:1709.07703], Table 6"
  binLabels := !["0-295 GeV", "295-415 GeV", "415-555 GeV", "555-3000 GeV"]
  observed := ![998, 16, 3, 0]
  observed_nonneg := fun i => by fin_cases i <;> norm_num
  noSignalExpected := ![950, 106 / 10, 250 / 100, 118 / 100]
  noSignalExpected_pos := fun i => by fin_cases i <;> norm_num
  background := ![212 / 10, 60 / 100, 15 / 100, 78 / 1000]
  background_nonneg := fun i => by fin_cases i <;> norm_num
  sysFracError := ![42 / 1000, 85 / 1000, 132 / 1000, 178 / 1000]
  sysFracError_nonneg := fun i => by fin_cases i <;> norm_num
  provenance := .rawDirect
    "ATLAS Collaboration, Phys. Rev. D 97, 032005 (2018) [arXiv:1709.07703], Table 6"

theorem atlasZZ4lLeadZPt_total_counts_eq_1017 :
    ∑ i : Fin 4, atlasZZ4lLeadZPtRawCounts.observed i = 1017 ∧
      atlasZZ4lLeadZPtRawCounts.observed 3 = 0 := by
  constructor
  · simp [atlasZZ4lLeadZPtRawCounts, Fin.sum_univ_four]; norm_num
  · rfl

/-! ## 3. Published ATLAS Run-2 `ggF H → WW* → eνμν` `p_T^H` Migration Matrix and Covariance -/

/-- Exact published `4 × 4` ATLAS Run-2 `ggF H → WW* → eνμν` detector migration matrix
`M_{ij} = P(\text{reco } i \mid \text{gen } j, \text{selected})` (conditional migration given
event selection; columns sum to `1` with no overall selection-efficiency factor) in bins of Higgs
transverse momentum `p_T^H ∈ {[0, 30], [30, 60], [60, 120], [120, 1000]} GeV`
(`√s = 13 TeV`, `L = 139 fb⁻¹`). Every entry is verbatim `value / 100` from HEPData
`10.17182/hepdata.144247.v1/t30` (`Table 30`, `Migration Matrix for $p_{T}^{H}$`), ATLAS
Collaboration, *Eur. Phys. J. C* **83**, 774 (2023) [`arXiv:2301.06822`]. -/
def atlasHiggsWWPtHMigrationMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![911783676147461 / 1000000000000000, 2511393165588379 / 5000000000000000,
     14492898941040039 / 200000000000000000, 1803521765395999 / 100000000000000000000;
     4271139144897461 / 50000000000000000, 4582487487792969 / 10000000000000000,
     9506791114807129 / 25000000000000000, 5388985872268677 / 1000000000000000000;
     698385015130043 / 250000000000000000, 19670296907424927 / 500000000000000000,
     26730213165283203 / 50000000000000000, 13925440788269043 / 50000000000000000;
     68898443435141 / 31250000000000000000000000000, 2640455961227417 / 20000000000000000000,
     2531919002532959 / 200000000000000000, 3580420684814453 / 5000000000000000]

/-- Exact rational inverse `M⁻¹` of `atlasHiggsWWPtHMigrationMatrix`. -/
def atlasHiggsWWPtHMigrationInv : Matrix (Fin 4) (Fin 4) ℚ :=
  !![12743392458555535437408173434377017117651674888452487734375000000000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919,
     -(14724488288299727169538179199784392860582782514519394703906250000000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919),
     8825061287452464863612917907966801340273436682222419032031250000000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919,
     -(3321868221810886099495471222424454163623499171620698156250000000000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919);
     -(2471874709988373551855754612852187057797716389190630331810365450000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919),
     27007092377363782712679517109665014923778642831785787333560378561500000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919,
     -(19046076896916258017594779031237932775827641442602941933769073976500000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919),
     7204466342381244189370668628183997038507492657802931500000000000000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919;
     116143434461900090780460621246966963632185917237759163757246805000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919,
     -(1925603809433129748910099817835488593679333356440106300827629385350000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919),
     20974372035930253908335752446540879316353679955558252455782450572500000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919,
     -(8143138856320091977348137804722062012702180534453166343750000000000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919);
     -(1597556724099317061689993356892649446531239752203669788194400000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919),
     29063361977836245200687052763259452567340328480183728903455675000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919,
     -(367292788206904715977837751063934593336902300876488269820706250000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919),
     14646604725934867517811502628105959657696892216335671875000000000000000000000000000 /
       10386063618359810490391206941328083997744725320090040730291633593099866036216074919]

/-- Published `RatResponseMatrix 4 4` for ATLAS Run-2 `ggF H → WW* → eνμν` `p_T^H` migration
(`10.17182/hepdata.144247.v1/t30`, `L = 139 fb⁻¹`). -/
def atlasHiggsWWPtHMigration : RatResponseMatrix 4 4 where
  entry := atlasHiggsWWPtHMigrationMatrix
  entry_nonneg := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [atlasHiggsWWPtHMigrationMatrix] <;> norm_num
  colSum_le_one := fun j => by
    fin_cases j <;> simp [atlasHiggsWWPtHMigrationMatrix, Fin.sum_univ_four] <;> norm_num
  lumi := 139
  lumi_pos := by norm_num

theorem atlasHiggsWWPtHMigration_inv_left :
    atlasHiggsWWPtHMigrationInv * atlasHiggsWWPtHMigrationMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [atlasHiggsWWPtHMigrationInv, atlasHiggsWWPtHMigrationMatrix,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem atlasHiggsWWPtHMigration_inv_right :
    atlasHiggsWWPtHMigrationMatrix * atlasHiggsWWPtHMigrationInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [atlasHiggsWWPtHMigrationInv, atlasHiggsWWPtHMigrationMatrix,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Column probability conservation (`0.9999999 < ∑_i M_{ij} ≤ 1`), real invertibility
(`det M ≠ 0`), and strong neutrino-induced off-diagonal migration (`M_{01} > 1/2`, `M_{12} > 38%`,
`M_{23} > 27%`) for the published ATLAS `ggF H → WW*` `p_T^H` migration matrix. -/
theorem atlasHiggsWWPtHMigration_properties :
    (∀ j : Fin 4, (9999999 / 10000000 : ℚ) < ∑ i : Fin 4, atlasHiggsWWPtHMigration.entry i j) ∧
      (atlasHiggsWWPtHMigrationMatrix.map (Rat.cast : ℚ → ℝ)).det ≠ 0 ∧
      (1 / 2 : ℚ) < atlasHiggsWWPtHMigration.entry 0 1 ∧
      (38 / 100 : ℚ) < atlasHiggsWWPtHMigration.entry 1 2 ∧
      (27 / 100 : ℚ) < atlasHiggsWWPtHMigration.entry 2 3 := by
  refine ⟨fun j => ?_, det_map_ratCast_ne_zero_of_mul_eq_one _ _ atlasHiggsWWPtHMigration_inv_left,
    ?_, ?_, ?_⟩
  · fin_cases j <;>
      simp [atlasHiggsWWPtHMigration, atlasHiggsWWPtHMigrationMatrix, Fin.sum_univ_four] <;>
      norm_num
  · simp [atlasHiggsWWPtHMigration, atlasHiggsWWPtHMigrationMatrix]; norm_num
  · simp [atlasHiggsWWPtHMigration, atlasHiggsWWPtHMigrationMatrix]; norm_num
  · simp [atlasHiggsWWPtHMigration, atlasHiggsWWPtHMigrationMatrix]; norm_num

/-- Published SM truth-level bin cross sections (`w_i · dσ/dp_T^H` in `fb`, widths `[30, 30, 60,
880] GeV`, `Powheg+Pythia8`, sum `≈ 52.72 fb`) for ATLAS Run-2 `ggF H → WW* → eνμν` `p_T^H`.
Verbatim from HEPData `10.17182/hepdata.144247.v1/t1` (`Table 1`), ATLAS Collaboration,
*Eur. Phys. J. C* **83**, 774 (2023) [`arXiv:2301.06822`]. -/
def atlasHiggsWWPtHSMTruth : Fin 4 → ℚ :=
  ![7917385697364807 / 250000000000000, 139392793178558349 / 10000000000000000,
    29517757147550583 / 5000000000000000, 75439528445713223 / 62500000000000000]

/-- Published SM theory uncertainties (`w_i · δ(dσ/dp_T^H)` in `fb`, `Powheg+Pythia8`) matching
`atlasHiggsWWPtHSMTruth`, verbatim from HEPData `10.17182/hepdata.144247.v1/t1`. -/
def atlasHiggsWWPtHSMTheoryErr : Fin 4 → ℚ :=
  ![24854689950096159 / 10000000000000000, 117357068956113 / 100000000000000,
    40861885699581567 / 50000000000000000, 156099999441576377 / 625000000000000000]

/-- Published ATLAS Run-2 `ggF H → WW* → eνμν` unfolded `p_T^H` bin cross sections (`w_i · dσ/dp_T^H`
in `fb`) with exact `4 × 4` total covariance `Σ_tot = Σ_exp + diag(σ_th²)` constructed verbatim
from HEPData `10.17182/hepdata.144247.v1/t1` (`obs`, `sys+stat`, `Powheg+Pythia8` theory error)
and `10.17182/hepdata.144247.v1/t44` (exact `4 × 4` correlation matrix). Tagged `.modelInferred`
because particle-level unfolding depends on detector response simulation. -/
def atlasHiggsWWPtHUnfoldedCov : RatCovDataset 4 where
  label := "ATLAS Run-2 ggF H -> WW* -> e nu mu nu pT^H Unfolded Bin Cross-Sections (fb)"
  mean := ![17143120683087477 / 500000000000000, 225595629113049 / 15625000000000,
    8967613988505291 / 2500000000000000, 47738033172395379 / 25000000000000000]
  cov := !![
    4731524717472874247267836777115781 / 100000000000000000000000000000000,
    -(3861734538976744017679611144000156963 / 200000000000000000000000000000000000),
    11130441163278373085165641717248447 / 1562500000000000000000000000000000,
    1475558589294628469972899050673452987 / 12500000000000000000000000000000000000;
    -(3861734538976744017679611144000156963 / 200000000000000000000000000000000000),
    1382840430603935187038177617080309 / 25000000000000000000000000000000,
    -(2788810092212067888879271720333148217 / 195312500000000000000000000000000000),
    329328172602828692495581859583963399111 / 156250000000000000000000000000000000000;
    11130441163278373085165641717248447 / 1562500000000000000000000000000000,
    -(2788810092212067888879271720333148217 / 195312500000000000000000000000000000),
    40686514426399249405232054928677889 / 2500000000000000000000000000000000,
    -(86083281859090630155495898045715713017 / 195312500000000000000000000000000000000);
    1475558589294628469972899050673452987 / 12500000000000000000000000000000000000,
    329328172602828692495581859583963399111 / 156250000000000000000000000000000000000,
    -(86083281859090630155495898045715713017 / 195312500000000000000000000000000000000),
    579766567589044058129455312562734529 / 390625000000000000000000000000000000]
  factorL := !![
    1, 0, 0, 0;
    -(47675735049095605156538409185187123 / 116827770801799364130070043879402000), 1, 0, 0;
    1099302830941073884954631280715896 / 7301735675112460258129377742462625,
    -(29522940675151134524904712327905871063820275091280852812130900458124672 /
      123146920705140891058625319560022795823667984245391553993015501690845839), 1, 0;
    18216772707341092221887642600906827 / 7301735675112460258129377742462625000,
    2098881627830748855526984255700875733132608707400483955184644456252810774 /
      46180095264427834146984494835008548433875494092021832747380813134067189625,
    31174322221295744600501131205177854443375946197336077865428593311856284613863573533035504579373794600966173 /
      6668273268191525479476220822934461397361111975179243399442658287717965024501275881228047055315315983004287375,
    1]
  invL := !![
    1, 0, 0, 0;
    47675735049095605156538409185187123 / 116827770801799364130070043879402000, 1, 0, 0;
    -(811541034016547775324768637171768696032712507216771907964196105161817728 /
      15393365088142611382328164945002849477958498030673944249126937711355729875),
    29522940675151134524904712327905871063820275091280852812130900458124672 /
      123146920705140891058625319560022795823667984245391553993015501690845839, 1, 0;
    -(17334048439151242686919243737198312766769594250318914698342288526958681880761430796280196052667350064146708244 /
      833534158523940684934527602866807674670138996897405424930332285964745628062659485153505881914414497875535921875),
    -(931638423074994535640211253067992421053458812111432786410038322554024031734776593841821123559010708020586446 /
      20004819804574576438428662468803384192083335925537730198327974863153895073503827643684141165945947949012862125),
    -(31174322221295744600501131205177854443375946197336077865428593311856284613863573533035504579373794600966173 /
      6668273268191525479476220822934461397361111975179243399442658287717965024501275881228047055315315983004287375),
    1]
  diagD := ![
    4731524717472874247267836777115781 / 100000000000000000000000000000000,
    1108322286346268019527627876040205162413011858208523985937139515217612551 /
      23365554160359872826014008775880400000000000000000000000000000000000000,
    480115675309789834522287899251281220610000062212905524759871396715693481764091863448419387982702750776308691 /
      38483412720356528455820412362507123694896245076684860622817344278389324687500000000000000000000000000000000,
    180466787326564722878807755417090907269023917136742950150197917345800886067062955185634694676747379219917699867457543951741994213973666277487977521 /
      130239712269365732021019937947938699167209218265219597645364419681991504384790544555235294049127265293052487792968750000000000000000000000000000000]
  diagD_pos := by intro i; fin_cases i <;> norm_num
  invL_mul_L := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  L_mul_invL := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  cov_eq_ldlt := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four] <;> norm_num
  tags := ![.custom "ggFHiggsWW_pTH_0_30", .custom "ggFHiggsWW_pTH_30_60",
    .custom "ggFHiggsWW_pTH_60_120", .custom "ggFHiggsWW_pTH_120_1000"]
  provenance := fun _ =>
    .modelInferred
      "Profile-likelihood particle-level fiducial unfolding (ATLAS ggF H -> WW* -> e nu mu nu)"
      "ATLAS Collaboration, Eur. Phys. J. C 83 (2023) 774 [arXiv:2301.06822], HEPData 10.17182/hepdata.144247.v1/t1,t44"

/-- Exact forward-folded detector-level `4 × 4` correlated dataset for ATLAS Run-2
`ggF H → WW* → eνμν` `p_T^H`, obtained by folding `atlasHiggsWWPtHUnfoldedCov` through the
published `4 × 4` migration matrix `atlasHiggsWWPtHMigrationMatrix` (`t30`). Still tagged
`.modelInferred` because the underlying observed vector originates from the unfolded table `t1`
(never mislabeled `.rawDirect`). -/
def atlasHiggsWWPtHFoldedCov : RatCovDataset 4 :=
  forwardFoldRatCovDataset
    atlasHiggsWWPtHMigrationMatrix
    atlasHiggsWWPtHMigrationInv
    atlasHiggsWWPtHMigration_inv_left
    atlasHiggsWWPtHMigration_inv_right
    "ATLAS Run-2 ggF H -> WW* -> e nu mu nu Forward-Folded Detector-Level pT^H Spectrum (fb)"
    (fun _ =>
      .modelInferred
        "Forward-folded through published ATLAS pT^H migration matrix (HEPData t30) from unfolded t1/t44"
        "ATLAS Collaboration, Eur. Phys. J. C 83 (2023) 774 [arXiv:2301.06822], HEPData 10.17182/hepdata.144247.v1/t1,t30,t44")
    atlasHiggsWWPtHUnfoldedCov

theorem atlasHiggsWWPtH_folded_chi2_eq (μ : Fin 4 → ℚ) :
    atlasHiggsWWPtHFoldedCov.ratChi2Cov (atlasHiggsWWPtHMigrationMatrix *ᵥ μ) =
      atlasHiggsWWPtHUnfoldedCov.ratChi2Cov μ :=
  forwardFoldRatCovDataset_ratChi2Cov_eq _ _ _ _ _ _ _ μ

/-! ## 4. Master Certification Theorem -/

/-- **Master Certification Theorem for Published HEPData Detector-Response & Migration Data:**
certifies strict efficiency conservation `0.46 < ε_j < 0.61 ≤ 1` and strict diagonal dominance for
the published ATLAS `ZZ → 4ℓ` detector-response matrix (`10.17182/hepdata.82224.v1/t77`), exact
`1017` raw candidate count conservation across both raw `ZZ → 4ℓ` tables (`t76` and Table 6),
exact rational invertibility (`M⁻¹ M = I`, `det M ≠ 0`) and strong off-diagonal migration
(`> 50%`) for the published ATLAS `ggF H → WW*` `p_T^H` migration matrix
(`10.17182/hepdata.144247.v1/t30`), real positive-definiteness of both unfolded and forward-folded
`4 × 4` covariances, and strict `rawDirect` vs. `modelInferred` provenance hygiene. -/
theorem published_response_matrix_data_master :
    (∀ j : Fin 4, (46 / 100 : ℚ) < ∑ i : Fin 4, atlasZZ4lJets60Response.entry i j ∧
        ∑ i : Fin 4, atlasZZ4lJets60Response.entry i j < 61 / 100) ∧
      (∀ i : Fin 4,
        ∑ j ∈ Finset.univ.erase i, |atlasZZ4lJets60Response.entry i j| <
          |atlasZZ4lJets60Response.entry i i|) ∧
      (∑ i : Fin 4, atlasZZ4lJets60RawCounts i = 1017) ∧
      (∑ i : Fin 4, atlasZZ4lLeadZPtRawCounts.observed i = 1017) ∧
      atlasZZ4lJets60RawProvenance.isDirectReading = true ∧
      atlasZZ4lLeadZPtRawCounts.provenance.isDirectReading = true ∧
      atlasZZ4lJets60UnfoldedProvenance.isModelInferred = true ∧
      (∀ j : Fin 4, (9999999 / 10000000 : ℚ) < ∑ i : Fin 4, atlasHiggsWWPtHMigration.entry i j) ∧
      (atlasHiggsWWPtHMigrationMatrix.map (Rat.cast : ℚ → ℝ)).det ≠ 0 ∧
      (1 / 2 : ℚ) < atlasHiggsWWPtHMigration.entry 0 1 ∧
      atlasHiggsWWPtHUnfoldedCov.cov.IsSymm ∧
      atlasHiggsWWPtHUnfoldedCov.covReal.PosDef ∧
      atlasHiggsWWPtHFoldedCov.cov.IsSymm ∧
      atlasHiggsWWPtHFoldedCov.cov * atlasHiggsWWPtHFoldedCov.invCov = 1 ∧
      atlasHiggsWWPtHFoldedCov.covReal.PosDef ∧
      (∀ i : Fin 4, (atlasHiggsWWPtHUnfoldedCov.provenance i).isModelInferred = true) ∧
      (∀ i : Fin 4, (atlasHiggsWWPtHFoldedCov.provenance i).isModelInferred = true) :=
  ⟨atlasZZ4lJets60Response_eff_bounds,
   atlasZZ4lJets60Response_strictlyDiagDominant_and_nondiag.1,
   atlasZZ4lJets60_counts_and_bkg_sanity.1,
   atlasZZ4lLeadZPt_total_counts_eq_1017.1,
   rfl, rfl, rfl,
   atlasHiggsWWPtHMigration_properties.1,
   atlasHiggsWWPtHMigration_properties.2.1,
   atlasHiggsWWPtHMigration_properties.2.2.1,
   atlasHiggsWWPtHUnfoldedCov.cov_isSymm,
   atlasHiggsWWPtHUnfoldedCov.covReal_posDef,
   atlasHiggsWWPtHFoldedCov.cov_isSymm,
   atlasHiggsWWPtHFoldedCov.cov_mul_invCov,
   atlasHiggsWWPtHFoldedCov.covReal_posDef,
   fun i => by fin_cases i <;> rfl,
   fun i => by fin_cases i <;> rfl⟩

end EverythingIsALie.Data
