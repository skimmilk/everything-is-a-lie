/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Core.PrefixFreeKraft
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.BSMCorrelatedDatasets
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.TwoHDMFlavorLoopFunctions
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.TwoHDMFourTypesOccam
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.SeesawEquivalenceOccam
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.AxionStrongCPAndStarobinskyOccam

/-!
# Unified BSM Flavor, Higgs, Seesaw, Axion, and Inflation Occam Master Audit

Unifies classic BSM benchmarks alongside the Standard Model `SM₃` under a single output-side
`Parameters.paramsOn` / `predictionsOn` accounting rule, published HEPData `L D Lᵀ` correlated
covariance, exact 1-loop flavor functions, strict observable-vs-limit and `.rawDirect`-vs-
`.modelInferred` discipline, and a constructive Elias-gamma + uniform-variant prefix-free Kraft
encoder (`Occam/Core/PrefixFreeKraft.lean`):

1. **Audited 11-Model Menu (`BSMBenchmarkModel`) & Explicit Code-Convention Disclosure:**
   Models are encoded via `PrefixFreeEncoder.sigma` as `(familyIdx : ℕ, variant)` with
   `eliasGammaEncoder` on `familyIdx` (`0` = `SM₃` baseline, `1` = Starobinsky `R + R²`,
   `2` = QCD axion, `3` = 2HDM, `4` = seesaw) plus a uniform fixed-width variant code within
   each BSM family (`Unit` for `0, 1`; `Bool` for KSVZ/DFSZ; `Bool × Bool` for 2HDM I/II/X/Y
   and Seesaw I/II/III). **Code-convention note:** the resulting bit lengths (`SM₃`: `1`,
   `Starobinsky`: `3`, `KSVZ`/`DFSZ`: `4`, `2HDM I/II/X/Y`: `7`, `Seesaw I/II/III`: `7`) and
   `α`-share ordering are strictly **relative to this chosen prefix-free code convention**
   (which assigns the zero-extension baseline `SM₃` the shortest codeword `eliasGamma 0` and
   gives equal codeword lengths to sibling variants within every BSM family), not code-independent.
2. **Strict Observable vs. Limit & Provenance Discipline:**
   - Every one-sided bound (`|d_n| ≤ 1.8 × 10⁻²⁶ e·cm`, KATRIN `m_β ≤ 0.45 eV`, MEG II
     `μ → eγ ≤ 3.1 × 10⁻¹³`, LEP `m_{H⁺} ≥ 80 GeV` as `.rawDirect`; `|θ̄| ≤ 1.8 × 10⁻¹⁰`,
     BK18 `r ≤ 0.036`, BK18/PR4 `r ≤ 0.032` as `.modelInferred`) stays strictly outside `χ²`
     and contributes `0` tested predictions.
   - All model-inferred datasets (`atlasRun2HiggsKappa5`, `pdg2024BsToMuMu`, `pdg2024DeltaMBs`,
     `planck2018RelicDensity`, `actDR6SpectralIndex`) carry explicit `.modelInferred` provenance
     tags separated from `.rawDirect` limits.
3. **Key Physics Verdicts:**
   - **Published `5 × 5` ATLAS Run-2 HEPData Higgs (`(κ_Z, κ_W, κ_b, κ_t, κ_τ)`) & Exact 1-Loop
     `B_s` Flavor (`pdg2024BsToMuMu`, `pdg2024DeltaMBs`, independent):**
     `SM₃` (`0` Higgs params, `5` tested predictions, `χ²_Higgs ≈ 3.31 ≤ 11.07`,
     `χ²_flavor ≈ 1.39 ≤ 5.99`) is nested inside all four 2HDM types (`2` Higgs params, `3`
     tested predictions each) at alignment `cos(β - α) = 0`. In `B_s⁰ → μ⁺μ⁻` (Logan–Nierste),
     Type II is excluded beyond `3σ` both below (`tan β = 30, M_{H⁺} = 200 GeV`, destructive
     interference `R ≈ 0.51`) and above (`tan β = 50, M_{H⁺} = 200 GeV`, `R ≈ 1.46`), while
     Types I, X, and Y pass at `(tan β = 30, M_{H⁺} = 200 GeV)`. In `ΔM_{B_s}` (Inami–Lim /
     Urban et al.), all four types are excluded at low `tan β = 1/2, M_{H⁺} = 200 GeV` and
     pass at decoupling `(tan β = 5, M_{H⁺} = 2000 GeV)`. Under the chosen Elias-gamma code,
     all four 2HDMs carry strictly more parameters and longer codewords than `SM₃` at alignment.
   - **Type-I, Type-II, and Type-III Seesaw:** provably indistinguishable at low energy (`0` tested
     predictions on `Obs 5`, identical 9-parameter Weinberg image on `Obs (5 + 4)`).
   - **KSVZ / DFSZ QCD Axion & Starobinsky `R + R²` Inflation:**
     KSVZ / DFSZ (`1` future prediction on `Obs (0 + 2)`, `0` tested, disjoint `(m_a, g_{aγγ})`
     rays, Strong-CP flat-prior / misalignment / PQ-quality caveats) and Starobinsky `R + R²`
     (`1` future prediction on `Obs (2 + 1)`, `0` tested, **`2.2σ` to `4.2σ`** `.modelInferred`
     ACT DR6 pressure for `N_e ∈ [50, 60]`) remain future-testable benchmarks rather than tested
     wins over `SM₃`.
-/

open MeasureTheory Set
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam

namespace EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam

/-! ## 1. Unified 11-Model Benchmark Menu & Structural Elias-Gamma + Uniform-Variant Encoder -/

/-- The 11 benchmark models audited across Higgs, `B_s` flavor, neutrino seesaw, QCD axion,
and inflationary cosmology sectors. -/
inductive BSMBenchmarkModel where
  | sm3
  | twoHDMTypeI
  | twoHDMTypeII
  | twoHDMTypeX
  | twoHDMTypeY
  | seesawTypeI
  | seesawTypeII
  | seesawTypeIII
  | axionKSVZ
  | axionDFSZ
  | starobinsky
  deriving DecidableEq, Repr

/-- Dependent variant type indexed by structural extension family `k : ℕ`:
- `0` (`SM₃` baseline), `1` (`Starobinsky R + R²`): `Unit` (`0` variant bits),
- `2` (`QCD axion`): `Bool` (`1` uniform variant bit over KSVZ / DFSZ),
- `3` (`2HDM`), `4` (`Seesaw`): `Bool × Bool` (`2` uniform variant bits over discrete types),
- `k ≥ 5` (unseen infinite-tail families): `Unit`. -/
private def BSMVariantType : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | 2 => Bool
  | 3 => Bool × Bool
  | 4 => Bool × Bool
  | _ => Unit

/-- Uniform fixed-width prefix-free encoder for each family's discrete variant type. -/
private def bsmVariantEncoder : (k : ℕ) → PrefixFreeEncoder (BSMVariantType k)
  | 0 => unitEncoder
  | 1 => unitEncoder
  | 2 => boolEncoder
  | 3 => boolEncoder.prod boolEncoder
  | 4 => boolEncoder.prod boolEncoder
  | _ + 5 => unitEncoder

/-- Injective structural encoding `(familyIdx, variant)` mapping each of the 11 audited models
into `Σ k : ℕ, BSMVariantType k`:
- `sm3`: `⟨0, ()⟩` (`γ(0) + 0 = 1` bit, zero-extension baseline convention),
- `starobinsky`: `⟨1, ()⟩` (`γ(1) + 0 = 3` bits),
- `axionKSVZ` / `axionDFSZ`: `⟨2, false/true⟩` (`γ(2) + 1 = 4` bits each, equal length),
- `twoHDMTypeI/II/X/Y`: `⟨3, (b₁, b₂)⟩` (`γ(3) + 2 = 7` bits each, equal length),
- `seesawTypeI/II/III`: `⟨4, (b₁, b₂)⟩` (`γ(4) + 2 = 7` bits each, equal length). -/
private def bsmToSigmaSpec : BSMBenchmarkModel → Σ k : ℕ, BSMVariantType k
  | .sm3           => ⟨0, ()⟩
  | .starobinsky   => ⟨1, ()⟩
  | .axionKSVZ     => ⟨2, false⟩
  | .axionDFSZ     => ⟨2, true⟩
  | .twoHDMTypeI   => ⟨3, (false, false)⟩
  | .twoHDMTypeII  => ⟨3, (false, true)⟩
  | .twoHDMTypeX   => ⟨3, (true, false)⟩
  | .twoHDMTypeY   => ⟨3, (true, true)⟩
  | .seesawTypeI   => ⟨4, (false, false)⟩
  | .seesawTypeII  => ⟨4, (false, true)⟩
  | .seesawTypeIII => ⟨4, (true, false)⟩

private lemma bsmToSigmaSpec_inj : Function.Injective bsmToSigmaSpec := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (dsimp [bsmToSigmaSpec] at h; cases h)

/-- Constructive infinite-menu self-delimiting prefix-free encoder on `BSMBenchmarkModel`,
built from `eliasGammaEncoder.sigma bsmVariantEncoder`. Note that bit lengths depend on this
chosen structural prefix-free code convention (giving the baseline `SM₃` codeword `eliasGamma 0`
and equal codeword lengths to sibling variants within each BSM family). -/
def bsmModelEncoder : PrefixFreeEncoder BSMBenchmarkModel :=
  (eliasGammaEncoder.sigma bsmVariantEncoder).comap bsmToSigmaSpec bsmToSigmaSpec_inj

/-- Duplicate-free audited menu containing `SM₃` and all 10 classic BSM benchmarks. -/
def bsmAuditMenu : List BSMBenchmarkModel :=
  [.sm3, .twoHDMTypeI, .twoHDMTypeII, .twoHDMTypeX, .twoHDMTypeY,
   .seesawTypeI, .seesawTypeII, .seesawTypeIII, .axionKSVZ, .axionDFSZ, .starobinsky]

/-! ## 2. Pure-Data Sector Audit Ledger (Tested vs. Future, Provenance, and Kraft Budget) -/

/-- Pure-data summary row recording a model's sector observable dimension, verified output-side
parameter and tested/future prediction counts, description length under `bsmModelEncoder`,
`α`-share at `α₀ = 1/20`, and whether its sector dataset relies on `.modelInferred` inputs. -/
structure BSMAuditEntry where
  model : BSMBenchmarkModel
  sectorName : String
  obsDim : ℕ
  paramsDim : ℕ
  testedPred : ℕ
  futurePred : ℕ
  descBits : ℕ
  alphaShare005 : ℚ
  usesModelInferredObs : Bool
  clearsRawDirectLimits : Bool
  deriving DecidableEq, Repr

/-- Unified audit table for all 11 benchmark models at pre-registered `α₀ = 1 / 20`. -/
def bsmAuditEntryOf (m : BSMBenchmarkModel) : BSMAuditEntry :=
  let L := bsmModelEncoder.descLen m
  let ash := alphaShare bsmModelEncoder (1 / 20) m
  match m with
  | .sm3 =>
      ⟨.sm3, "Higgs5 (kappa_Z, kappa_W, kappa_b, kappa_t, kappa_tau) + indep Bs flavor",
       5, 0, 5, 0, L, ash, true, true⟩
  | .twoHDMTypeI =>
      ⟨.twoHDMTypeI, "Higgs5 + indep Bs flavor (Type I)",
       5, 2, 3, 0, L, ash, true, true⟩
  | .twoHDMTypeII =>
      ⟨.twoHDMTypeII, "Higgs5 + indep Bs flavor (Type II)",
       5, 2, 3, 0, L, ash, true, true⟩
  | .twoHDMTypeX =>
      ⟨.twoHDMTypeX, "Higgs5 + indep Bs flavor (Type X lepton-specific)",
       5, 2, 3, 0, L, ash, true, true⟩
  | .twoHDMTypeY =>
      ⟨.twoHDMTypeY, "Higgs5 + indep Bs flavor (Type Y flipped)",
       5, 2, 3, 0, L, ash, true, true⟩
  | .seesawTypeI =>
      ⟨.seesawTypeI, "Neutrino Obs (5 + 4) Weinberg dim-5 (Type I)",
       9, 9, 0, 0, L, ash, false, true⟩
  | .seesawTypeII =>
      ⟨.seesawTypeII, "Neutrino Obs (5 + 4) Weinberg dim-5 (Type II)",
       9, 9, 0, 0, L, ash, false, true⟩
  | .seesawTypeIII =>
      ⟨.seesawTypeIII, "Neutrino Obs (5 + 4) Weinberg dim-5 (Type III)",
       9, 9, 0, 0, L, ash, false, true⟩
  | .axionKSVZ =>
      ⟨.axionKSVZ, "QCD Axion Obs (0 + 2) = (m_a, g_agg) [E/N = 0]",
       2, 1, 0, 1, L, ash, false, true⟩
  | .axionDFSZ =>
      ⟨.axionDFSZ, "QCD Axion Obs (0 + 2) = (m_a, g_agg) [E/N = 8/3]",
       2, 1, 0, 1, L, ash, false, true⟩
  | .starobinsky =>
      ⟨.starobinsky, "Inflation Obs (2 + 1) = (A_s, n_s | r) [R + R²]",
       3, 2, 0, 1, L, ash, true, true⟩

/-! ## 3. Constructive Prefix-Free Kraft Ranking Theorem (Under `bsmModelEncoder`) -/

/-- **Constructive Prefix-Free Kraft Ranking for the 11-Model BSM Audit:**
Under the chosen structural Elias-gamma + uniform-variant prefix-free code `bsmModelEncoder`
(which assigns the baseline `SM₃` the shortest codeword `eliasGamma 0` by convention and gives
equal codeword lengths to sibling variants within each BSM family):
1. Exact duplicate-free menu (`bsmAuditMenu.Nodup`) and Kraft inequality `∑ 2^{-L(m)} = 103/128 ≤ 1`.
2. Strictly positive infinite-tail probability budget
   `remainingAlphaOf bsmModelEncoder (1/20) bsmAuditMenu = 5/512 > 0`.
3. Exact codeword lengths and `α`-share hierarchy at `α₀ = 1 / 20`:
   - `SM₃`: `L = 1` bit (`alphaShare = 1/40`),
   - `Starobinsky`: `L = 3` bits (`alphaShare = 1/160`), `0` tested + `1` future,
   - `KSVZ` / `DFSZ`: `L = 4` bits each (`alphaShare = 1/320`), `0` tested + `1` future,
   - `2HDM I/II/X/Y`: `L = 7` bits each (`alphaShare = 1/2560`), strictly more parameters and
     longer codewords than `SM₃` at alignment on `atlasRun2HiggsKappa5` + independent `B_s` flavor,
   - `Seesaw I/II/III`: `L = 7` bits each (`alphaShare = 1/2560`), mutually tied and
     indistinguishable at low energy (`0` tested predictions on `Obs 5`). -/
theorem bsm_occam_kraft_ranking :
    bsmAuditMenu.Nodup ∧
    bsmAuditMenu.length = 11 ∧
    (bsmAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ bsmModelEncoder.descLen m).sum = 103 / 128 ∧
    (bsmAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ bsmModelEncoder.descLen m).sum ≤ 1 ∧
    remainingAlphaOf bsmModelEncoder (1 / 20) bsmAuditMenu = 5 / 512 ∧
    0 < remainingAlphaOf bsmModelEncoder (1 / 20) bsmAuditMenu ∧
    bsmModelEncoder.descLen .sm3 = 1 ∧
    bsmModelEncoder.descLen .starobinsky = 3 ∧
    bsmModelEncoder.descLen .axionKSVZ = 4 ∧
    bsmModelEncoder.descLen .axionDFSZ = 4 ∧
    bsmModelEncoder.descLen .twoHDMTypeI = 7 ∧
    bsmModelEncoder.descLen .twoHDMTypeII = 7 ∧
    bsmModelEncoder.descLen .twoHDMTypeX = 7 ∧
    bsmModelEncoder.descLen .twoHDMTypeY = 7 ∧
    bsmModelEncoder.descLen .seesawTypeI = 7 ∧
    bsmModelEncoder.descLen .seesawTypeII = 7 ∧
    bsmModelEncoder.descLen .seesawTypeIII = 7 ∧
    (∀ m ∈ bsmAuditMenu, m ≠ .sm3 →
      bsmModelEncoder.descLen .sm3 < bsmModelEncoder.descLen m ∧
      alphaShare bsmModelEncoder (1 / 20) m < alphaShare bsmModelEncoder (1 / 20) .sm3) := by
  have hnd : bsmAuditMenu.Nodup := by decide
  have hKraft : (bsmAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ bsmModelEncoder.descLen m).sum ≤ 1 :=
    kraft_sum_list_le_one bsmModelEncoder hnd
  have hL0 : bsmModelEncoder.descLen .sm3 = 1 := by decide
  have hLSt : bsmModelEncoder.descLen .starobinsky = 3 := by decide
  have hLK : bsmModelEncoder.descLen .axionKSVZ = 4 := by decide
  have hLD : bsmModelEncoder.descLen .axionDFSZ = 4 := by decide
  have hL2I : bsmModelEncoder.descLen .twoHDMTypeI = 7 := by decide
  have hL2II : bsmModelEncoder.descLen .twoHDMTypeII = 7 := by decide
  have hL2X : bsmModelEncoder.descLen .twoHDMTypeX = 7 := by decide
  have hL2Y : bsmModelEncoder.descLen .twoHDMTypeY = 7 := by decide
  have hLSI : bsmModelEncoder.descLen .seesawTypeI = 7 := by decide
  have hLSII : bsmModelEncoder.descLen .seesawTypeII = 7 := by decide
  have hLSIII : bsmModelEncoder.descLen .seesawTypeIII = 7 := by decide
  have hSum : (bsmAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ bsmModelEncoder.descLen m).sum = 103 / 128 := by
    unfold bsmAuditMenu
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hL0, hL2I, hL2II, hL2X, hL2Y, hLSI, hLSII, hLSIII, hLK, hLD, hLSt]
    norm_num
  have hRem : remainingAlphaOf bsmModelEncoder (1 / 20) bsmAuditMenu = 5 / 512 := by
    unfold remainingAlphaOf; rw [hSum]; norm_num
  refine ⟨hnd, rfl, hSum, hKraft, hRem, by rw [hRem]; norm_num,
    hL0, hLSt, hLK, hLD, hL2I, hL2II, hL2X, hL2Y, hLSI, hLSII, hLSIII, ?_⟩
  intro m hm hne
  have hcases : m = .twoHDMTypeI ∨ m = .twoHDMTypeII ∨ m = .twoHDMTypeX ∨ m = .twoHDMTypeY ∨
      m = .seesawTypeI ∨ m = .seesawTypeII ∨ m = .seesawTypeIII ∨
      m = .axionKSVZ ∨ m = .axionDFSZ ∨ m = .starobinsky := by
    simp [bsmAuditMenu, hne] at hm; exact hm
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [hL0, hLSt, hLK, hLD, hL2I, hL2II, hL2X, hL2Y, hLSI, hLSII, hLSIII],
      by simp [alphaShare, hL0, hLSt, hLK, hLD, hL2I, hL2II, hL2X, hL2Y, hLSI, hLSII, hLSIII]; norm_num⟩

/-! ## 4. Master Theorem for the Unified BSM Flavor, Higgs, Seesaw, Axion, and Cosmology Audit -/

/-- **Master Theorem (`bsm_flavor_higgs_cosmo_occam_master`):**
Bundles every verified output-side parameter count, tested-vs-future split, exact published
`5 × 5` ATLAS Run-2 HEPData covariance certification, independent PDG 2024 `B_s` flavor
certification, `.rawDirect`-vs-`.modelInferred` provenance separation, all-four-type 2HDM
alignment & exact 1-loop Logan–Nierste / Inami–Lim flavor discrimination, Type-I/II/III seesaw
low-energy equivalence, KSVZ/DFSZ QCD axion & Strong-CP prior / PQ-quality analysis,
Starobinsky `R + R²` & `2.2σ–4.2σ` ACT DR6 pressure, and the constructive Elias-gamma +
uniform-variant prefix-free Kraft ranking of all 11 models. -/
theorem bsm_flavor_higgs_cosmo_occam_master
    {v scale muDelta mDelta cStar Λ_sq c_em c_mis : ℝ}
    (hv : v ≠ 0) (hscale : scale ≠ 0) (hmu : muDelta ≠ 0) (hmd : mDelta ≠ 0)
    (hcStar : 0 < cStar) (hΛ : 0 < Λ_sq) (hcem : c_em ≠ 0) (hcmis : 0 < c_mis) :
    -- 1. Published 5×5 ATLAS HEPData L D Lᵀ, independent B_s flavor, & strict provenance separation
    (atlasRun2HiggsKappa5.covReal.PosDef ∧
      atlasRun2HiggsKappa5.ratChi2Cov ![1, 1, 1, 1, 1] ≤ chi2CritOfDof 5 .alpha005 ∧
      bsFlavorIndepChi2Real 1 1 ≤ (chi2CritOfDof 2 .alpha005 : ℝ) ∧
      bsmRawDirectLimits.all (fun L => L.provenance.isDirectReading) = true ∧
      bsmModelInferredLimits.all (fun L => L.provenance.isModelInferred) = true ∧
      strongCPThetaLimit.bound = nedm2020Limit.bound * (10 ^ 16 : ℚ) ∧
      planck2018RelicDensity.provenance.isModelInferred = true ∧
      actDR6SpectralIndex.provenance.isModelInferred = true) ∧
    -- 2. All four 2HDM types (I, II, X, Y) vs SM₃ on Obs (5 + 0) + alignment + exact 1-loop B_s flavor
    ((paramsOn sm3Higgs5Map univ = 0 ∧ testedPredictionsOn 5 0 sm3Higgs5Map univ = 5) ∧
      (paramsOn twoHDM5TypeIMap D_2HDM1 = 2 ∧ testedPredictionsOn 5 0 twoHDM5TypeIMap D_2HDM1 = 3) ∧
      (paramsOn twoHDM5TypeIIMap D_2HDM2 = 2 ∧ testedPredictionsOn 5 0 twoHDM5TypeIIMap D_2HDM2 = 3) ∧
      (paramsOn twoHDM5TypeXMap D_2HDM2 = 2 ∧ testedPredictionsOn 5 0 twoHDM5TypeXMap D_2HDM2 = 3) ∧
      (paramsOn twoHDM5TypeYMap D_2HDM2 = 2 ∧ testedPredictionsOn 5 0 twoHDM5TypeYMap D_2HDM2 = 3) ∧
      ((![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeIMap '' D_2HDM1 ∧
        (![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeIIMap '' D_2HDM2 ∧
        (![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeXMap '' D_2HDM2 ∧
        (![1, 1, 1, 1, 1] : Obs 5) ∈ twoHDM5TypeYMap '' D_2HDM2) ∧
      (ratioBsToMuMu2HDM .typeII 30 200 < 55 / 100 ∧
        (chi2CritOfDof 2 .alpha3sigma : ℝ) <
          bsFlavorIndepChi2Real (ratioBsToMuMu2HDM .typeII 30 200) (ratioDeltaMs2HDM 30 200) ∧
        (135 / 100 : ℝ) < ratioBsToMuMu2HDM .typeII 50 200 ∧
        (chi2CritOfDof 2 .alpha3sigma : ℝ) <
          bsFlavorIndepChi2Real (ratioBsToMuMu2HDM .typeII 50 200) (ratioDeltaMs2HDM 50 200) ∧
        (∀ ty : TwoHDMFlavorType, ty ≠ .typeII →
          bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty 30 200) (ratioDeltaMs2HDM 30 200) ≤
            (chi2CritOfDof 2 .alpha005 : ℝ)) ∧
        (∀ ty : TwoHDMFlavorType,
          (chi2CritOfDof 2 .alpha3sigma : ℝ) <
            bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty (1 / 2) 200) (ratioDeltaMs2HDM (1 / 2) 200)) ∧
        (∀ ty : TwoHDMFlavorType,
          bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty 5 2000) (ratioDeltaMs2HDM 5 2000) ≤
            (chi2CritOfDof 2 .alpha005 : ℝ)))) ∧
    -- 3. Type-I / Type-II / Type-III seesaw exact low-energy equivalence to Weinberg dim-5
    (let S := seesawObs9Map '' D_PhysNu9;
      RealizableObs9TypeI v = S ∧
      RealizableObs9TypeII v muDelta mDelta = S ∧
      RealizableObs9TypeIII v = S ∧
      RealizableObs9Weinberg v scale = S ∧
      paramDim S = 9 ∧
      paramDim (testedProj 5 4 '' S) = 5 ∧
      5 - paramDim (testedProj 5 4 '' S) = 0 ∧
      katrin2025NuMassLimit.satisfiedByRat (15 / 1000) = true) ∧
    -- 4. KSVZ / DFSZ QCD axion (0 tested, 1 future), Strong-CP flat-prior, misalignment & PQ quality
    ((paramsOn (ksvzAxionObs2Map Λ_sq c_em) D_Axion = 1 ∧
        testedPredictionsOn 0 2 (ksvzAxionObs2Map Λ_sq c_em) D_Axion = 0 ∧
        futurePredictionsOn 0 2 (ksvzAxionObs2Map Λ_sq c_em) D_Axion = 1) ∧
      (paramsOn (dfszAxionObs2Map Λ_sq c_em) D_Axion = 1 ∧
        testedPredictionsOn 0 2 (dfszAxionObs2Map Λ_sq c_em) D_Axion = 0 ∧
        futurePredictionsOn 0 2 (dfszAxionObs2Map Λ_sq c_em) D_Axion = 1) ∧
      Disjoint (ksvzAxionObs2Map Λ_sq c_em '' D_Axion) (dfszAxionObs2Map Λ_sq c_em '' D_Axion) ∧
      (let eps : ℝ := 18 / (10 ^ 11 : ℝ);
        volume (Set.Icc (-eps) eps) / volume (Set.Icc (-Real.pi) Real.pi) =
          ENNReal.ofReal (eps / Real.pi) ∧
        (Measure.dirac (0 : ℝ)) (Set.Icc (-eps) eps) = 1 ∧
        nedm2020Limit.satisfiedByRat 0 = true) ∧
      testedPredictionsOn 1 0 (axionMisalignmentRelicMap c_mis) D_AxionMisalignment = 0 ∧
      strongCPThetaLimit.satisfiedByRat
        (pqQualityShiftRat 5 (10 ^ 11) (24 * 10 ^ 17) ((755 / 10000) ^ 4) 1) = false) ∧
    -- 5. Starobinsky R + R² inflation (0 tested, 1 future) & ACT DR6 2.2σ–4.2σ pressure
    (paramsOn (starobinskyMap cStar) D_Star = 2 ∧
      testedPredictionsOn 2 1 (starobinskyMap cStar) D_Star = 0 ∧
      futurePredictionsOn 2 1 (starobinskyMap cStar) D_Star = 1 ∧
      bk18TensorLimit.satisfiedByRat (starobinskyRRat 55) = true ∧
      (42 / 10 : ℚ) ^ 2 < actDR6SpectralIndex.chi2 (starobinskyNsRat 50) ∧
      chi2CritOfDof 1 .alpha3sigma < actDR6SpectralIndex.chi2 (starobinskyNsRat 55) ∧
      (22 / 10 : ℚ) ^ 2 < actDR6SpectralIndex.chi2 (starobinskyNsRat 60)) ∧
    -- 6. Constructive Elias-gamma + uniform-variant prefix-free Kraft ranking & positive tail budget
    ((bsmAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ bsmModelEncoder.descLen m).sum ≤ 1 ∧
      0 < remainingAlphaOf bsmModelEncoder (1 / 20) bsmAuditMenu ∧
      bsmModelEncoder.descLen .sm3 = 1 ∧
      (∀ m ∈ bsmAuditMenu, m ≠ .sm3 →
        alphaShare bsmModelEncoder (1 / 20) m < alphaShare bsmModelEncoder (1 / 20) .sm3)) := by
  have hData := bsm_correlated_datasets_and_provenance_certified
  have hSM := sm3Higgs5_exact_params
  have h2I := twoHDM5TypeI_exact_params
  have h2II := twoHDM5TypeII_exact_params
  have h2X := twoHDM5TypeX_exact_params
  have h2Y := twoHDM5TypeY_exact_params
  have hAl := sm3_nested_in_all_four_twoHDM5_at_alignment
  have hFl := twoHDM_exact_1loop_bs_flavor_all_four_types
  have hSS := seesaw_low_energy_equivalence_and_zero_tested_predictions hv hscale hmu hmd
  have hKV := qcdAxion_obs2_exact_params Λ_sq c_em ksvzEOverN hΛ
  have hDF := qcdAxion_obs2_exact_params Λ_sq c_em dfszEOverN hΛ
  have hCP := strong_cp_flat_prior_not_frequentist_exclusion
  have hMis := axion_misalignment_relic_caveat hcmis
  have hPQ := pq_quality_operators_violate_nedm
  have hSt := starobinsky_occam_and_act_dr6_pressure cStar hcStar
  have hKr := bsm_occam_kraft_ranking
  exact ⟨⟨hData.1, hData.2.2.1, hData.2.2.2.1,
      hData.2.2.2.2.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.2.2.2.2.1,
      hData.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hData.2.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.2.1⟩,
    ⟨⟨hSM.1, hSM.2.2.1⟩, ⟨h2I.1, h2I.2.2.1⟩, ⟨h2II.1, h2II.2.2.1⟩,
      ⟨h2X.1, h2X.2.2.1⟩, ⟨h2Y.1, h2Y.2.2.1⟩,
      ⟨hAl.2.1, hAl.2.2.1, hAl.2.2.2.1, hAl.2.2.2.2⟩,
      ⟨hFl.1.1, hFl.1.2, hFl.2.1.1, hFl.2.1.2, hFl.2.2.1, hFl.2.2.2.1.2, hFl.2.2.2.2.1⟩⟩,
    ⟨hSS.1, hSS.2.1, hSS.2.2.1, hSS.2.2.2.1, hSS.2.2.2.2.1.1,
      hSS.2.2.2.2.2.1, hSS.2.2.2.2.2.2.1, seesaw_nufit_katrin_witness.1⟩,
    ⟨⟨hKV.1, hKV.2.2.1, hKV.2.2.2.1⟩, ⟨hDF.1, hDF.2.2.1, hDF.2.2.2.1⟩,
      ksvz_dfsz_lines_disjoint Λ_sq c_em hΛ hcem,
      ⟨hCP.1, hCP.2.2.1, hCP.2.2.2.1⟩, hMis.2.1, hPQ.2.1⟩,
    ⟨hSt.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.2.2.2.2.1.1,
      hSt.2.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2.2.1.2.2.2, hSt.2.2.2.2.2.2.2.2.2.1.2⟩,
    ⟨hKr.2.2.2.1, hKr.2.2.2.2.2.1, hKr.2.2.2.2.2.2.1,
      fun m hm hne => (hKr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m hm hne).2⟩⟩

end EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
