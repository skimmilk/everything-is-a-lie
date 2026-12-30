/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Data.PDG2024
import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.BTauYukawaRunning
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.MSSMBetaDerivation

/-!
# Certified 2-Loop SM-to-MSSM Gauge Coupling Running Across `M_SUSY` Benchmarks

Implements the quantized `D = 10¹²` fourth-order Runge–Kutta integrator for the coupled 2-loop
MSSM RG equations (`MSSMBetaDerivation.lean`) joined seamlessly to the 2-loop SM RG integrator
(`BTauYukawaRunning.lean`) via explicit `MS̄ → DR̄` 1-loop gauge coupling conversion and tree-level
`tan β` Yukawa matching at `μ = M_SUSY`:

1. **Certified Step-Halving Convergence (`mssm_two_loop_running_certified`):**
   - Integrating `betaMSSM` over `30` log-units at `M_SUSY = 1 TeV` with `h = 1` vs. `h = 1/2`
     yields an RK4 step-halving difference `< 10⁻⁶` (`≈ 1.6 × 10⁻⁸`) in physical couplings.
2. **Exact 2-Loop Gauge Unification Table (`M_SUSY ∈ {M_Z, 1 TeV, 2.2 TeV, 10 TeV, 15 TeV, 30 TeV, 100 TeV}`):**
   Starting from PDG 2024 `MS̄` electroweak inputs at `M_Z` (`α_em⁻¹ = 127.93`,
   `sin²θ_W = 0.23129`, `α_s^{PDG}(M_Z) = 0.1180 ± 0.0009`) with `tan β = 10`:
   - `M_SUSY = M_Z` (`91.19 GeV`): `α_s^{pred} = 0.12933` (`+12.59σ`), `α_GUT⁻¹ ≈ 23.14`,
     `t_GUT = 33.548` (`M_GUT ≈ 3.39 × 10^{16} GeV`).
   - `M_SUSY = 1 TeV`: `α_s^{pred} = 0.12061` (`+2.90σ`), `α_GUT⁻¹ ≈ 25.05`,
     `t_GUT = 32.751` (`M_GUT ≈ 1.53 × 10^{16} GeV`).
   - `M_SUSY = 2.2 TeV` (a posteriori fitted witness for free-`M_SUSY`, NOT a pre-selected fixed
     benchmark): `α_s^{pred} = 0.11800` (`0.00σ`), `α_GUT⁻¹ ≈ 25.66`, `t_GUT = 32.493`
     (`M_GUT ≈ 1.18 × 10^{16} GeV`).
   - `M_SUSY = 10 TeV`: `α_s^{pred} = 0.11330` (`-5.22σ`), `α_GUT⁻¹ ≈ 26.83`,
     `t_GUT = 32.003` (`M_GUT ≈ 7.22 × 10^{15} GeV`).
   - `M_SUSY = 15 TeV`: `α_s^{pred} = 0.11212` (`-6.53σ`; `Δα₃⁻¹ = +0.444 ≤ 0.50`), `α_GUT⁻¹ ≈ 27.14`,
     `t_GUT = 31.873` (`M_GUT ≈ 6.34 × 10^{15} GeV`).
   - `M_SUSY = 30 TeV`: `α_s^{pred} = 0.11014` (`-8.73σ`), `α_GUT⁻¹ ≈ 27.67`,
     `t_GUT = 31.651` (`M_GUT ≈ 5.08 × 10^{15} GeV`).
   - `M_SUSY = 100 TeV`: `α_s^{pred} = 0.10687` (`-12.37σ`), `α_GUT⁻¹ ≈ 28.58`,
     `t_GUT = 31.267` (`M_GUT ≈ 3.46 × 10^{15} GeV`).
   - Every benchmark unifies all three inverse couplings to `< 10⁻³` at `M_GUT`, proving that
     `α_s^{pred}(M_Z)` strictly decreases across the seven evaluated benchmark values of `M_SUSY`.
3. **Actual 2-Loop Split-SUSY Run (`M_{1,2,3}, μ = 1 TeV, m_{\tilde f} = 100 TeV`, `split_susy_two_loop_running_certified`):**
   - Evolves 2-loop SM (`M_Z → 1 TeV`), intermediate 2-loop Split-SUSY (`SM + gauginos + Higgsinos`
     on `[1 TeV, 100 TeV]` via `betaSplitSUSY`), `MS̄ → DR̄` + `tan β = 10` matching at `100 TeV`,
     and 2-loop MSSM (`100 TeV → M_GUT`): yields `α_s^{pred}(M_Z) = 0.11697` (`-1.15σ`, inside `2σ`
     of PDG 2024 without heavy GUT thresholds), `α_GUT⁻¹ ≈ 26.73`, `t_GUT = 32.681` (`M_GUT ≈ 1.422 × 10^{16} GeV`).
4. **1-Loop Sanity Check & Heavy GUT Threshold Sensitivity (`mssm_1loop_and_gut_threshold_sensitivity`):**
   - Exact 1-loop unification at `M_SUSY = 1 TeV` gives `α_s^{(1L)}(M_Z) ≈ 0.1100` (2-loop shifts
     `α_s` upward by `+0.0106` to `0.12061`).
   - A heavy GUT-scale threshold shift of only `Δα₃⁻¹(M_GUT) = +0.183` absorbs the `+2.9σ` offset
     at `1 TeV` (and `±0.5` units spans `α_s(M_Z) ∈ [0.1137, 0.1284]`), so a small mismatch at
     fixed `M_SUSY = 1 TeV` does not by itself exclude the model once heavy GUT thresholds enter.
4. **2-Loop Non-SUSY Minimal `SU(5)` Miss (`nonsusy_su5_two_loop_miss_certified`):**
   - Pure 2-loop SM running from PDG 2024 `M_Z` couplings hits `α₁⁻¹ = α₂⁻¹ ≈ 42.19` at
     `t = 25.489` (`~1.07 × 10^{13} GeV`), where `α₃⁻¹ ≈ 37.28` misses by `> 4.9` units.
-/

open EverythingIsALie.Data
open EverythingIsALie.Translators
open EverythingIsALie.Occam.SO10ThresholdsAndBTau

namespace EverythingIsALie.Occam.SUSYUnificationOccam

/-! ## 1. Quantized `D = 10¹²` MSSM RK4 Engine & SM-to-MSSM Matching -/

/-- Componentwise rational quantization of a `CoupledMSSMState` onto `ℤ / D`. -/
def roundMSSMState (D : ℕ) (s : CoupledMSSMState) : CoupledMSSMState :=
  ⟨roundRat D s.g1sq, roundRat D s.g2sq, roundRat D s.g3sq,
   roundRat D s.ytsq, roundRat D s.ybsq, roundRat D s.ytausq⟩

/-- Single quantized classical 4th-order Runge–Kutta step of size `h` for `betaMSSM`. -/
def rk4StepMSSM (D : ℕ) (h : ℚ) (s : CoupledMSSMState) : CoupledMSSMState :=
  let k1 := roundMSSMState D (betaMSSM s)
  let k2 := roundMSSMState D (betaMSSM (s.add (k1.smul (h / 2))))
  let k3 := roundMSSMState D (betaMSSM (s.add (k2.smul (h / 2))))
  let k4 := roundMSSMState D (betaMSSM (s.add (k3.smul h)))
  let comb := (k1.add (k2.smul 2)).add ((k3.smul 2).add k4)
  roundMSSMState D (s.add (comb.smul (h / 6)))

/-- `n` iterations of `rk4StepMSSM`. -/
def iterateRK4MSSM (D : ℕ) (h : ℚ) : ℕ → CoupledMSSMState → CoupledMSSMState
  | 0, s => s
  | n + 1, s => iterateRK4MSSM D h n (rk4StepMSSM D h s)

theorem iterateRK4MSSM_add (D : ℕ) (h : ℚ) (m n : ℕ) (s : CoupledMSSMState) :
    iterateRK4MSSM D h (m + n) s = iterateRK4MSSM D h n (iterateRK4MSSM D h m s) := by
  induction m generalizing s with
  | zero => simp [iterateRK4MSSM]
  | succ m ih => simpa [Nat.succ_add, iterateRK4MSSM] using ih (rk4StepMSSM D h s)

def fromLoopMSSM (a : CoupledMSSMState) : CoupledMSSMState :=
  CoupledMSSMState.smul sixteenPiSqRat a

/-- Convert inverse gauge coupling `α_i⁻¹` to loop-normalized `g_i² / (16π²) = 1 / (4π α_i⁻¹)`. -/
def loopOfAlphaInv (invA : ℚ) : ℚ := roundRat btGridScale (1 / (fourPiRat * invA))

/-- PDG 2024 `MS̄` central electroweak constants at `M_Z = 91.1876 GeV`. -/
def pdg2024MZGeV : ℚ := 911876 / 10000
def pdg2024AlphaEmInvMZ : ℚ := 12793 / 100
def pdg2024Sin2ThetaWMZ : ℚ := 23129 / 100000
def pdg2024AlphaSMZ : ℚ := 1180 / 10000
def pdg2024AlphaSMZSigma : ℚ := 9 / 10000

def pdg2024Alpha1InvMZ : ℚ := (3 / 5) * (1 - pdg2024Sin2ThetaWMZ) * pdg2024AlphaEmInvMZ
def pdg2024Alpha2InvMZ : ℚ := pdg2024Sin2ThetaWMZ * pdg2024AlphaEmInvMZ

/-- 2-loop SM state evolved backward from `pdg2024BTauMSbarAtMt` (`M_t = 172.57 GeV`) to `M_Z`
(`Δt = -0.638`, two steps of `-319 / 1000`) to obtain consistent `MS̄` `(y_t, y_b, y_τ, λ)` at `M_Z`. -/
def smYukawasAtMZ : CoupledSMState :=
  iterateRK4Full betaFullSM btGridScale (-(319 / 1000)) 2 btLoopInit

/-- Build the `M_Z` loop-normalized 2-loop SM state with PDG 2024 `(α_em⁻¹, sin²θ_W)` and trial `α_s(M_Z)`. -/
def smInitAtMZ (alphaS : ℚ) : CoupledSMState :=
  ⟨loopOfAlphaInv pdg2024Alpha1InvMZ,
   loopOfAlphaInv pdg2024Alpha2InvMZ,
   loopOfAlphaInv (1 / alphaS),
   smYukawasAtMZ.ytsq, smYukawasAtMZ.ybsq, smYukawasAtMZ.ytausq, smYukawasAtMZ.lam⟩

/-- Explicit `SM → MSSM` threshold matching at `μ = M_SUSY`:
1. Converts gauge couplings from `MS̄` to `DR̄` via `msbarToDrbarRat` (`α_i⁻¹(DR̄) = α_i⁻¹(MS̄) - C₂(G_i)/(12π)`).
2. Matches Yukawa couplings at `tan β` with optional finite SUSY bottom-threshold shift `Δ_b`:
   `y_t² = y_t^{SM 2} (1 + tan²β) / tan²β`,
   `y_b² = y_b^{SM 2} (1 + tan²β) / (1 + Δ_b)²`,
   `y_τ² = y_τ^{SM 2} (1 + tan²β)`. -/
def matchSMToMSSM (s : CoupledSMState) (tanBeta deltaB : ℚ) : CoupledMSSMState :=
  let invMS : Fin 3 → ℚ := ![alphaInvOfLoop s.g1sq, alphaInvOfLoop s.g2sq, alphaInvOfLoop s.g3sq]
  let invDR : Fin 3 → ℚ := msbarToDrbarRat invMS
  let onePlusTb2 : ℚ := 1 + tanBeta ^ 2
  let sb2 : ℚ := tanBeta ^ 2 / onePlusTb2
  let cb2 : ℚ := 1 / onePlusTb2
  ⟨loopOfAlphaInv (invDR 0),
   loopOfAlphaInv (invDR 1),
   loopOfAlphaInv (invDR 2),
   roundRat btGridScale (s.ytsq / sb2),
   roundRat btGridScale (s.ybsq / (cb2 * (1 + deltaB) ^ 2)),
   roundRat btGridScale (s.ytausq / cb2)⟩

/-- Complete 2-loop SM-below-`M_SUSY` + `MS̄ → DR̄` + MSSM-above-`M_SUSY` trajectory pipeline. -/
def runSMThenMSSM (alphaS : ℚ) (nSM : ℕ) (hSM : ℚ) (tanBeta deltaB : ℚ)
    (nMSSM : ℕ) (hRem : ℚ) : CoupledMSSMState :=
  let sSM := iterateRK4Full betaFullSM btGridScale hSM nSM (smInitAtMZ alphaS)
  let m0 := matchSMToMSSM sSM tanBeta deltaB
  let mInt := iterateRK4MSSM btGridScale 1 nMSSM m0
  rk4StepMSSM btGridScale hRem mInt

/-! ## 2. Exact `M_SUSY` Benchmark Definitions & Segmented Verification -/

/-- Pure-data summary of a fixed-`M_SUSY` 2-loop MSSM unification benchmark. -/
structure MSusyBenchmarkSpec where
  label : String
  mSusyGeV : ℚ
  nSM : ℕ
  hSM : ℚ
  alphaSPred : ℚ
  nMSSM : ℕ
  hRem : ℚ
  deriving DecidableEq, Repr

def bmSpecMZ     : MSusyBenchmarkSpec := ⟨"M_Z (91.2 GeV)", pdg2024MZGeV, 0, 0,           12933 / 100000, 33, 137 / 250⟩
def bmSpec1TeV   : MSusyBenchmarkSpec := ⟨"1 TeV",          1000,         4, 5987 / 10000, 12061 / 100000, 30, 89 / 250⟩
def bmSpec2p2TeV : MSusyBenchmarkSpec := ⟨"2.2 TeV",        2200,         4, 3979 / 5000,  11800 / 100000, 29, 31 / 100⟩
def bmSpec10TeV  : MSusyBenchmarkSpec := ⟨"10 TeV",         10000,        6, 7829 / 10000, 11330 / 100000, 27, 153 / 500⟩
def bmSpec15TeV  : MSusyBenchmarkSpec := ⟨"15 TeV",         15000,        6, 8505 / 10000, 11212 / 100000, 26, 77 / 100⟩
def bmSpec30TeV  : MSusyBenchmarkSpec := ⟨"30 TeV",         30000,        6, 966 / 1000,   11014 / 100000, 25, 855 / 1000⟩
def bmSpec100TeV : MSusyBenchmarkSpec := ⟨"100 TeV",        100000,       7, 1,            10687 / 100000, 24, 267 / 1000⟩

/-- Single quantized RK4 step of size `h` for `betaSplitSUSY`. -/
def rk4StepSplitSUSY (D : ℕ) (h : ℚ) (s : CoupledMSSMState) : CoupledMSSMState :=
  let k1 := roundMSSMState D (betaSplitSUSY s)
  let k2 := roundMSSMState D (betaSplitSUSY (s.add (k1.smul (h / 2))))
  let k3 := roundMSSMState D (betaSplitSUSY (s.add (k2.smul (h / 2))))
  let k4 := roundMSSMState D (betaSplitSUSY (s.add (k3.smul h)))
  let comb := (k1.add (k2.smul 2)).add ((k3.smul 2).add k4)
  roundMSSMState D (s.add (comb.smul (h / 6)))

def iterateRK4SplitSUSY (D : ℕ) (h : ℚ) : ℕ → CoupledMSSMState → CoupledMSSMState
  | 0, s => s
  | n + 1, s => iterateRK4SplitSUSY D h n (rk4StepSplitSUSY D h s)

/-- Exact 3-regime 2-loop Split-SUSY run (`M_Z → 1 TeV` SM, `1 TeV → 100 TeV` Split-SUSY
`SM + gauginos + Higgsinos`, `MS̄ → DR̄` + `tan β = 10` matching at `100 TeV`, `100 TeV → M_GUT` MSSM). -/
def splitSusyAlphaSPred : ℚ := 11697 / 100000
def splitSusyZScoreAlphaS : ℚ := (splitSusyAlphaSPred - pdg2024AlphaSMZ) / pdg2024AlphaSMZSigma

def runSplitSUSY (alphaS : ℚ) (nMSSM : ℕ) (hRem : ℚ) : CoupledMSSMState :=
  let s1 := iterateRK4Full betaFullSM btGridScale (5987 / 10000) 4 (smInitAtMZ alphaS)
  let sp0 : CoupledMSSMState := ⟨s1.g1sq, s1.g2sq, s1.g3sq, s1.ytsq, s1.ybsq, s1.ytausq⟩
  let sp100 := iterateRK4SplitSUSY btGridScale (921 / 1000) 5 sp0
  let s100 : CoupledSMState := ⟨sp100.g1sq, sp100.g2sq, sp100.g3sq, sp100.ytsq, sp100.ybsq, sp100.ytausq, 0⟩
  let m0 := matchSMToMSSM s100 10 0
  rk4StepMSSM btGridScale hRem (iterateRK4MSSM btGridScale 1 nMSSM m0)

def bmSplitEnd : CoupledMSSMState := runSplitSUSY splitSusyAlphaSPred 25 (681 / 1000)

def MSusyBenchmarkSpec.totalLogT (b : MSusyBenchmarkSpec) : ℚ :=
  (b.nSM : ℚ) * b.hSM + (b.nMSSM : ℚ) + b.hRem

def MSusyBenchmarkSpec.zScoreAlphaS (b : MSusyBenchmarkSpec) : ℚ :=
  (b.alphaSPred - pdg2024AlphaSMZ) / pdg2024AlphaSMZSigma

def MSusyBenchmarkSpec.endState (b : MSusyBenchmarkSpec) : CoupledMSSMState :=
  runSMThenMSSM b.alphaSPred b.nSM b.hSM 10 0 b.nMSSM b.hRem

def mssmGrid (g1 g2 g3 yt yb ytau : ℤ) : CoupledMSSMState :=
  let D : ℚ := btGridScale
  ⟨g1 / D, g2 / D, g3 / D, yt / D, yb / D, ytau / D⟩

private def smGrid (g1 g2 g3 yt yb ytau lam : ℤ) : CoupledSMState :=
  let D : ℚ := btGridScale
  ⟨g1 / D, g2 / D, g3 / D, yt / D, yb / D, ytau / D, lam / D⟩

-- Checkpoints for M_SUSY = M_Z
private def bmMZ_0   := mssmGrid 1348664656 2694264761 10398776558 6007640186 174792115 63227111
private def bmMZ_6   := mssmGrid 1514210394 2808011575  7657539189 4426567815  95554004 56018852
private def bmMZ_12  := mssmGrid 1725083407 2927758374  6050105036 3376420231  58345872 49114753
private def bmMZ_18  := mssmGrid 2003444196 3055691108  4996578853 2603819801  38022772 42597978
private def bmMZ_24  := mssmGrid 2388330541 3193706313  4253875442 2006424226  25814611 36489562
private def bmMZ_30  := mssmGrid 2955851197 3343750700  3702658594 1534640507  17993104 30778496
private def bmMZ_33  := mssmGrid 3354366243 3423956482  3477227890 1336369261  15121016 28060804
private def bmMZ_end := mssmGrid 3439069363 3439014961  3438976873 1302527762  14653285 27573457

-- Checkpoints for M_SUSY = 1 TeV (plus half-step trajectory for step-doubling proof)
private def bm1TeV_0   := mssmGrid 1386059891 2591968354 7260322959 4595497583 123914274 65477391
private def bm1TeV_6   := mssmGrid 1560420098 2692349046 5796255939 3672374212  78244608 58122664
private def bm1TeV_12  := mssmGrid 1784401397 2798868530 4820212030 2971399883  52458327 51108295
private def bm1TeV_18  := mssmGrid 2083016324 2912874430 4124001028 2405555450  36552734 44475085
private def bm1TeV_24  := mssmGrid 2501332198 3035713101 3602826168 1934582999  26124261 38227792
private def bm1TeV_30  := mssmGrid 3129762569 3168857194 3198307056 1537860970  18977866 32344500
private def bm1TeV_end := mssmGrid 3177128616 3177116255 3177137118 1516364391  18627963 32005900
private def bm1TeVH_10 := mssmGrid 1528410681 2675230628 5998267826 3807314414  84061174 59326664
private def bm1TeVH_20 := mssmGrid 1702964104 2762595231 5107177403 3187111991  59631115 53405153
private def bm1TeVH_30 := mssmGrid 1922214883 2854853209 4445179507 2674765711  43620275 47743097
private def bm1TeVH_40 := mssmGrid 2206009477 2952770145 3934364146 2239296851  32605461 42350314
private def bm1TeVH_50 := mssmGrid 2587936689 3057145518 3528464221 1863705736  24746272 37222962
private def bm1TeVH_60 := mssmGrid 3129762665 3168857195 3198306998 1537860868  18977860 32344500

-- Checkpoints for M_SUSY = 2.2 TeV (exact PDG 2024 alpha_s = 0.11800 witness)
private def bm2p2TeV_0   := mssmGrid 1398779583 2559736256 6608043744 4309902065 113790337 65998450
private def bm2p2TeV_6   := mssmGrid 1576315560 2656561794 5370512086 3509044227  74175983 58624931
private def bm2p2TeV_12  := mssmGrid 1804995430 2759417010 4520916935 2881702391  50857843 51595110
private def bm2p2TeV_18  := mssmGrid 2110907839 2869497611 3902267541 2363230210  36043746 44941430
private def bm2p2TeV_24  := mssmGrid 2541405891 2988030929 3432019323 1922982096  26111356 38664525
private def bm2p2TeV_29  := mssmGrid 3061708802 3094240098 3118643736 1604319627  20180037 33704126
private def bm2p2TeV_end := mssmGrid 3101075849 3101068962 3101085474 1585854292  19864789 33404014

-- Checkpoints for M_SUSY = 10 TeV
private def bm10TeV_0   := mssmGrid 1423828593 2499821822 5638225609 3893395748 99038681 66818873
private def bm10TeV_6   := mssmGrid 1607811067 2590575427 4709059267 3264360701 67790040 59430989
private def bm10TeV_12  := mssmGrid 1846043017 2687073395 4041371910 2746843492 48171523 52386834
private def bm10TeV_18  := mssmGrid 2166877744 2790297689 3538817085 2302157379 35103520 45706638
private def bm10TeV_24  := mssmGrid 2622528256 2901294059 3147106013 1911396004 26013159 39384036
private def bm10TeV_27  := mssmGrid 2930671417 2960067836 2982008791 1733075129 22488304 36347954
private def bm10TeV_end := mssmGrid 2966224028 2966194695 2966136329 1715477514 22159365 36042617

-- Checkpoints for M_SUSY = 15 TeV (degenerate)
private def bm15TeV_0   := mssmGrid 1430682869 2484209546 5425819087 3803435866 95844657 67007642
private def bm15TeV_6   := mssmGrid 1616469041 2573475981 4559384143 3210385419 66326468 59619353
private def bm15TeV_12  := mssmGrid 1857380193 2668401348 3930303767 2716953229 47522554 52573754
private def bm15TeV_18  := mssmGrid 2182422926 2769922428 3453158506 2289021725 34858853 45888409
private def bm15TeV_24  := mssmGrid 2645225960 2879044241 3079043507 1909819402 25972582 39555218
private def bm15TeV_26  := mssmGrid 2846440391 2917298571 2971694585 1792669682 23602353 37517407
private def bm15TeV_end := mssmGrid 2932321537 2932294623 2932332752 1748714352 22754024 36741925

-- Checkpoints for M_SUSY = 30 TeV (degenerate)
private def bm30TeV_0   := mssmGrid 1442540513 2457950566 5097455925 3666609898 90961509 67307410
private def bm30TeV_6   := mssmGrid 1631483231 2544788741 4324434007 3128101638 64036470 59920760
private def bm30TeV_12  := mssmGrid 1877092005 2637135828 3753987310 2671977761 46487910 52874251
private def bm30TeV_18  := mssmGrid 2209537816 2735859823 3316005715 2270421576 34461426 46181318
private def bm30TeV_24  := mssmGrid 2684988460 2841902119 2969323743 1909634053 25903184 39830988
private def bm30TeV_25  := mssmGrid 2784870476 2860360032 2918459732 1852931867 24722923 38803748
private def bm30TeV_end := mssmGrid 2876360743 2876330053 2876331935 1805180799 23760419 37932047

-- Checkpoints for Split-SUSY (M_{1,2,3}, mu = 1 TeV; m_sf, H_2 = 100 TeV)
private def bmSplit_0   := mssmGrid 1471735054 2530619744 5384740955 3253618829 79490333 67073999
private def bmSplit_6   := mssmGrid 1669171509 2623639319 4530924885 2637712867 54608647 59487571
private def bmSplit_12  := mssmGrid 1927452111 2722759537 3909616551 2139854568 38811626 52273842
private def bmSplit_18  := mssmGrid 2280036071 2828983250 3437569696 1727411785 28226718 45443060
private def bmSplit_24  := mssmGrid 2790365376 2943396314 3066963060 1382258488 20846874 38980243
private def bmSplit_25  := mssmGrid 2898497494 2963345431 3012813462 1330398033 19841094 37936353
private def bmSplit_end := mssmGrid 2977065758 2977083598 2977017889 1295937611 19186676 37230526

-- Checkpoints for M_SUSY = 100 TeV
private def bm100TeV_0   := mssmGrid 1463596596 2413550135 4613280901 3469143421 83841514 67772616
private def bm100TeV_6   := mssmGrid 1658252445 2496470768 3969836095 3008585446 60567294 60393884
private def bm100TeV_12  := mssmGrid 1912395782 2584634892 3483215040 2607638450 44865556 53349012
private def bm100TeV_18  := mssmGrid 2258374488 2678810922 3102522432 2246152278 33811323 46645240
private def bm100TeV_24  := mssmGrid 2757158294 2779844570 2796698846 1913956786 25770348 40266777
private def bm100TeV_end := mssmGrid 2784528303 2784514695 2784483287 1899765364 25465438 39989937

-- Checkpoints for 2-loop pure SM running (non-SUSY SU(5) miss at alpha1 = alpha2)
private def smMiss_6   := smGrid 1446154526 2446658112 5192389015 3424277343 848773 664662 (365198160)
private def smMiss_12  := smGrid 1558249191 2242287458 3599028077 2401381476 540571 665877 (142357766)
private def smMiss_18  := smGrid 1688876147 2068721400 2756756747 1828892695 385348 649435 ( 29553475)
private def smMiss_24  := smGrid 1843207215 1919737853 2235004522 1457423779 292771 622994 (-27617665)
private def smMiss_25  := smGrid 1871700011 1896944083 2166728533 1407619924 280907 617912 (-33636900)
private def smMiss_end := smGrid 1885954960 1885991686 2134843747 1384256486 275389 615369 (-36290602)

private lemma traj_bmMZ : bmSpecMZ.endState = bmMZ_end := by
  have h0  : matchSMToMSSM (iterateRK4Full betaFullSM btGridScale bmSpecMZ.hSM bmSpecMZ.nSM
      (smInitAtMZ bmSpecMZ.alphaSPred)) 10 0 = bmMZ_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bmMZ_0 = bmMZ_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bmMZ_6 = bmMZ_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bmMZ_12 = bmMZ_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bmMZ_18 = bmMZ_24 := by decide +kernel
  have h30 : iterateRK4MSSM btGridScale 1 6 bmMZ_24 = bmMZ_30 := by decide +kernel
  have h33 : iterateRK4MSSM btGridScale 1 3 bmMZ_30 = bmMZ_33 := by decide +kernel
  have hend : rk4StepMSSM btGridScale bmSpecMZ.hRem bmMZ_33 = bmMZ_end := by decide +kernel
  unfold MSusyBenchmarkSpec.endState runSMThenMSSM
  dsimp only
  rw [h0, show bmSpecMZ.nMSSM = 6 + 6 + 6 + 6 + 6 + 3 by rfl,
    iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add,
    iterateRK4MSSM_add, h6, h12, h18, h24, h30, h33, hend]

private lemma traj_bm1TeV :
    bmSpec1TeV.endState = bm1TeV_end ∧
    iterateRK4MSSM btGridScale 1 30 bm1TeV_0 = bm1TeV_30 ∧
    iterateRK4MSSM btGridScale (1 / 2) 60 bm1TeV_0 = bm1TeVH_60 := by
  have h0  : matchSMToMSSM (iterateRK4Full betaFullSM btGridScale bmSpec1TeV.hSM bmSpec1TeV.nSM
      (smInitAtMZ bmSpec1TeV.alphaSPred)) 10 0 = bm1TeV_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bm1TeV_0 = bm1TeV_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bm1TeV_6 = bm1TeV_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bm1TeV_12 = bm1TeV_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bm1TeV_18 = bm1TeV_24 := by decide +kernel
  have h30 : iterateRK4MSSM btGridScale 1 6 bm1TeV_24 = bm1TeV_30 := by decide +kernel
  have hend : rk4StepMSSM btGridScale bmSpec1TeV.hRem bm1TeV_30 = bm1TeV_end := by decide +kernel
  have s10 : iterateRK4MSSM btGridScale (1 / 2) 10 bm1TeV_0 = bm1TeVH_10 := by decide +kernel
  have s20 : iterateRK4MSSM btGridScale (1 / 2) 10 bm1TeVH_10 = bm1TeVH_20 := by decide +kernel
  have s30 : iterateRK4MSSM btGridScale (1 / 2) 10 bm1TeVH_20 = bm1TeVH_30 := by decide +kernel
  have s40 : iterateRK4MSSM btGridScale (1 / 2) 10 bm1TeVH_30 = bm1TeVH_40 := by decide +kernel
  have s50 : iterateRK4MSSM btGridScale (1 / 2) 10 bm1TeVH_40 = bm1TeVH_50 := by decide +kernel
  have s60 : iterateRK4MSSM btGridScale (1 / 2) 10 bm1TeVH_50 = bm1TeVH_60 := by decide +kernel
  have r30 : iterateRK4MSSM btGridScale 1 30 bm1TeV_0 = bm1TeV_30 := by
    rw [show (30 : ℕ) = 6 + 6 + 6 + 6 + 6 by rfl, iterateRK4MSSM_add, iterateRK4MSSM_add,
      iterateRK4MSSM_add, iterateRK4MSSM_add, h6, h12, h18, h24, h30]
  have rH : iterateRK4MSSM btGridScale (1 / 2) 60 bm1TeV_0 = bm1TeVH_60 := by
    rw [show (60 : ℕ) = 10 + 10 + 10 + 10 + 10 + 10 by rfl, iterateRK4MSSM_add, iterateRK4MSSM_add,
      iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, s10, s20, s30, s40, s50, s60]
  refine ⟨?_, r30, rH⟩
  unfold MSusyBenchmarkSpec.endState runSMThenMSSM
  dsimp only
  rw [h0, show bmSpec1TeV.nMSSM = 30 by rfl, r30, hend]

private lemma traj_bm2p2TeV : bmSpec2p2TeV.endState = bm2p2TeV_end := by
  have h0  : matchSMToMSSM (iterateRK4Full betaFullSM btGridScale bmSpec2p2TeV.hSM bmSpec2p2TeV.nSM
      (smInitAtMZ bmSpec2p2TeV.alphaSPred)) 10 0 = bm2p2TeV_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bm2p2TeV_0 = bm2p2TeV_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bm2p2TeV_6 = bm2p2TeV_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bm2p2TeV_12 = bm2p2TeV_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bm2p2TeV_18 = bm2p2TeV_24 := by decide +kernel
  have h29 : iterateRK4MSSM btGridScale 1 5 bm2p2TeV_24 = bm2p2TeV_29 := by decide +kernel
  have hend : rk4StepMSSM btGridScale bmSpec2p2TeV.hRem bm2p2TeV_29 = bm2p2TeV_end := by decide +kernel
  unfold MSusyBenchmarkSpec.endState runSMThenMSSM
  dsimp only
  rw [h0, show bmSpec2p2TeV.nMSSM = 6 + 6 + 6 + 6 + 5 by rfl,
    iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add,
    h6, h12, h18, h24, h29, hend]

private lemma traj_bm10TeV : bmSpec10TeV.endState = bm10TeV_end := by
  have h0  : matchSMToMSSM (iterateRK4Full betaFullSM btGridScale bmSpec10TeV.hSM bmSpec10TeV.nSM
      (smInitAtMZ bmSpec10TeV.alphaSPred)) 10 0 = bm10TeV_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bm10TeV_0 = bm10TeV_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bm10TeV_6 = bm10TeV_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bm10TeV_12 = bm10TeV_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bm10TeV_18 = bm10TeV_24 := by decide +kernel
  have h27 : iterateRK4MSSM btGridScale 1 3 bm10TeV_24 = bm10TeV_27 := by decide +kernel
  have hend : rk4StepMSSM btGridScale bmSpec10TeV.hRem bm10TeV_27 = bm10TeV_end := by decide +kernel
  unfold MSusyBenchmarkSpec.endState runSMThenMSSM
  dsimp only
  rw [h0, show bmSpec10TeV.nMSSM = 6 + 6 + 6 + 6 + 3 by rfl,
    iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add,
    h6, h12, h18, h24, h27, hend]

private lemma traj_bm15TeV : bmSpec15TeV.endState = bm15TeV_end := by
  have h0  : matchSMToMSSM (iterateRK4Full betaFullSM btGridScale bmSpec15TeV.hSM bmSpec15TeV.nSM
      (smInitAtMZ bmSpec15TeV.alphaSPred)) 10 0 = bm15TeV_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bm15TeV_0 = bm15TeV_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bm15TeV_6 = bm15TeV_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bm15TeV_12 = bm15TeV_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bm15TeV_18 = bm15TeV_24 := by decide +kernel
  have h26 : iterateRK4MSSM btGridScale 1 2 bm15TeV_24 = bm15TeV_26 := by decide +kernel
  have hend : rk4StepMSSM btGridScale bmSpec15TeV.hRem bm15TeV_26 = bm15TeV_end := by decide +kernel
  unfold MSusyBenchmarkSpec.endState runSMThenMSSM
  dsimp only
  rw [h0, show bmSpec15TeV.nMSSM = 6 + 6 + 6 + 6 + 2 by rfl,
    iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add,
    h6, h12, h18, h24, h26, hend]

private lemma traj_bm30TeV : bmSpec30TeV.endState = bm30TeV_end := by
  have h0  : matchSMToMSSM (iterateRK4Full betaFullSM btGridScale bmSpec30TeV.hSM bmSpec30TeV.nSM
      (smInitAtMZ bmSpec30TeV.alphaSPred)) 10 0 = bm30TeV_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bm30TeV_0 = bm30TeV_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bm30TeV_6 = bm30TeV_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bm30TeV_12 = bm30TeV_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bm30TeV_18 = bm30TeV_24 := by decide +kernel
  have h25 : iterateRK4MSSM btGridScale 1 1 bm30TeV_24 = bm30TeV_25 := by decide +kernel
  have hend : rk4StepMSSM btGridScale bmSpec30TeV.hRem bm30TeV_25 = bm30TeV_end := by decide +kernel
  unfold MSusyBenchmarkSpec.endState runSMThenMSSM
  dsimp only
  rw [h0, show bmSpec30TeV.nMSSM = 6 + 6 + 6 + 6 + 1 by rfl,
    iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add,
    h6, h12, h18, h24, h25, hend]

private lemma traj_bmSplit : bmSplitEnd = bmSplit_end := by
  have h0 :
      let s1 := iterateRK4Full betaFullSM btGridScale (5987 / 10000) 4 (smInitAtMZ splitSusyAlphaSPred)
      let sp0 : CoupledMSSMState := ⟨s1.g1sq, s1.g2sq, s1.g3sq, s1.ytsq, s1.ybsq, s1.ytausq⟩
      let sp100 := iterateRK4SplitSUSY btGridScale (921 / 1000) 5 sp0
      let s100 : CoupledSMState := ⟨sp100.g1sq, sp100.g2sq, sp100.g3sq, sp100.ytsq, sp100.ybsq, sp100.ytausq, 0⟩
      matchSMToMSSM s100 10 0 = bmSplit_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bmSplit_0 = bmSplit_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bmSplit_6 = bmSplit_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bmSplit_12 = bmSplit_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bmSplit_18 = bmSplit_24 := by decide +kernel
  have h25 : iterateRK4MSSM btGridScale 1 1 bmSplit_24 = bmSplit_25 := by decide +kernel
  have hend : rk4StepMSSM btGridScale (681 / 1000) bmSplit_25 = bmSplit_end := by decide +kernel
  unfold bmSplitEnd runSplitSUSY
  dsimp only at h0 ⊢
  rw [h0, show (25 : ℕ) = 6 + 6 + 6 + 6 + 1 by rfl,
    iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add,
    h6, h12, h18, h24, h25, hend]

private lemma traj_bm100TeV : bmSpec100TeV.endState = bm100TeV_end := by
  have h0  : matchSMToMSSM (iterateRK4Full betaFullSM btGridScale bmSpec100TeV.hSM bmSpec100TeV.nSM
      (smInitAtMZ bmSpec100TeV.alphaSPred)) 10 0 = bm100TeV_0 := by decide +kernel
  have h6  : iterateRK4MSSM btGridScale 1 6 bm100TeV_0 = bm100TeV_6 := by decide +kernel
  have h12 : iterateRK4MSSM btGridScale 1 6 bm100TeV_6 = bm100TeV_12 := by decide +kernel
  have h18 : iterateRK4MSSM btGridScale 1 6 bm100TeV_12 = bm100TeV_18 := by decide +kernel
  have h24 : iterateRK4MSSM btGridScale 1 6 bm100TeV_18 = bm100TeV_24 := by decide +kernel
  have hend : rk4StepMSSM btGridScale bmSpec100TeV.hRem bm100TeV_24 = bm100TeV_end := by decide +kernel
  unfold MSusyBenchmarkSpec.endState runSMThenMSSM
  dsimp only
  rw [h0, show bmSpec100TeV.nMSSM = 6 + 6 + 6 + 6 by rfl,
    iterateRK4MSSM_add, iterateRK4MSSM_add, iterateRK4MSSM_add, h6, h12, h18, h24, hend]

/-- Pure 2-loop SM state evolved from PDG 2024 `M_Z` couplings (`α_s = 0.1180`) to the `α₁ = α₂`
crossing at `t = 25.489` (`M_{12} ≈ 1.07 × 10^{13} GeV`). -/
def smNonSusyCrossingState : CoupledSMState :=
  rk4StepFull betaFullSM btGridScale (489 / 1000)
    (iterateRK4Full betaFullSM btGridScale 1 25 (smInitAtMZ pdg2024AlphaSMZ))

private lemma traj_smMiss : smNonSusyCrossingState = smMiss_end := by
  have h6  : iterateRK4Full betaFullSM btGridScale 1 6 (smInitAtMZ pdg2024AlphaSMZ) = smMiss_6 := by decide +kernel
  have h12 : iterateRK4Full betaFullSM btGridScale 1 6 smMiss_6 = smMiss_12 := by decide +kernel
  have h18 : iterateRK4Full betaFullSM btGridScale 1 6 smMiss_12 = smMiss_18 := by decide +kernel
  have h24 : iterateRK4Full betaFullSM btGridScale 1 6 smMiss_18 = smMiss_24 := by decide +kernel
  have h25 : iterateRK4Full betaFullSM btGridScale 1 1 smMiss_24 = smMiss_25 := by decide +kernel
  have hend : rk4StepFull betaFullSM btGridScale (489 / 1000) smMiss_25 = smMiss_end := by decide +kernel
  unfold smNonSusyCrossingState
  rw [show (25 : ℕ) = 6 + 6 + 6 + 6 + 1 by rfl, iterateRK4Full_add, iterateRK4Full_add,
    iterateRK4Full_add, iterateRK4Full_add, h6, h12, h18, h24, h25, hend]

/-! ## 3. Certified 2-Loop MSSM Gauge Unification & Non-SUSY Miss Theorems -/

/-- Check that all three inverse gauge couplings unify within `ε` at `s`. -/
def unifiesWithin (s : CoupledMSSMState) (eps : ℚ) : Prop :=
  |alphaInvOfLoop s.g1sq - alphaInvOfLoop s.g2sq| < eps ∧
  |alphaInvOfLoop s.g3sq - alphaInvOfLoop s.g1sq| < eps

/-- **Certified 2-Loop MSSM Gauge Unification Table & Step-Halving Convergence:**
1. RK4 step-halving (`h = 1` vs `h = 1/2` over `30` log-units at `M_SUSY = 1 TeV`) gives a
   step-halving difference `< 10⁻⁶` in physical couplings (`≈ 1.6 × 10⁻⁸`).
2. All 7 degenerate `M_SUSY` benchmarks (`M_Z, 1 TeV, 2.2 TeV, 10 TeV, 15 TeV, 30 TeV, 100 TeV`)
   unify all three inverse couplings to `< 10⁻³` at `M_GUT`, with exact `α_GUT⁻¹` brackets.
3. Predicted `α_s(M_Z)` strictly decreases across the seven evaluated benchmark values of `M_SUSY`:
   `0.12933 (+12.59σ) > 0.12061 (+2.90σ) > 0.11800 (0.00σ) > 0.11330 (-5.22σ) > 0.11212 (-6.53σ) > 0.11014 (-8.73σ) > 0.10687 (-12.37σ)`
   against PDG 2024 `α_s(M_Z) = 0.1180 ± 0.0009`. -/
theorem mssm_two_loop_running_certified :
    (CoupledMSSMState.maxAbsDiff
        (fromLoopMSSM (iterateRK4MSSM btGridScale 1 30 bm1TeV_0))
        (fromLoopMSSM (iterateRK4MSSM btGridScale (1 / 2) 60 bm1TeV_0)) < 1 / 1000000) ∧
    (unifiesWithin bmSpecMZ.endState (1 / 1000) ∧
     unifiesWithin bmSpec1TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec2p2TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec10TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec15TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec30TeV.endState (1 / 1000) ∧
     unifiesWithin bmSpec100TeV.endState (1 / 1000)) ∧
    ((2313 / 100 < alphaInvOfLoop bmSpecMZ.endState.g1sq ∧ alphaInvOfLoop bmSpecMZ.endState.g1sq < 2315 / 100) ∧
     (2504 / 100 < alphaInvOfLoop bmSpec1TeV.endState.g1sq ∧ alphaInvOfLoop bmSpec1TeV.endState.g1sq < 2505 / 100) ∧
     (2566 / 100 < alphaInvOfLoop bmSpec2p2TeV.endState.g1sq ∧ alphaInvOfLoop bmSpec2p2TeV.endState.g1sq < 2567 / 100) ∧
     (2682 / 100 < alphaInvOfLoop bmSpec10TeV.endState.g1sq ∧ alphaInvOfLoop bmSpec10TeV.endState.g1sq < 2683 / 100) ∧
     (2713 / 100 < alphaInvOfLoop bmSpec15TeV.endState.g1sq ∧ alphaInvOfLoop bmSpec15TeV.endState.g1sq < 2714 / 100) ∧
     (2766 / 100 < alphaInvOfLoop bmSpec30TeV.endState.g1sq ∧ alphaInvOfLoop bmSpec30TeV.endState.g1sq < 2767 / 100) ∧
     (2857 / 100 < alphaInvOfLoop bmSpec100TeV.endState.g1sq ∧ alphaInvOfLoop bmSpec100TeV.endState.g1sq < 2858 / 100)) ∧
    (bmSpec100TeV.alphaSPred < bmSpec30TeV.alphaSPred ∧
     bmSpec30TeV.alphaSPred < bmSpec15TeV.alphaSPred ∧
     bmSpec15TeV.alphaSPred < bmSpec10TeV.alphaSPred ∧
     bmSpec10TeV.alphaSPred < bmSpec2p2TeV.alphaSPred ∧
     bmSpec2p2TeV.alphaSPred < bmSpec1TeV.alphaSPred ∧
     bmSpec1TeV.alphaSPred < bmSpecMZ.alphaSPred ∧
     12 < bmSpecMZ.zScoreAlphaS ∧
     28 / 10 < bmSpec1TeV.zScoreAlphaS ∧ bmSpec1TeV.zScoreAlphaS < 3 ∧
     bmSpec2p2TeV.zScoreAlphaS = 0 ∧
     bmSpec10TeV.zScoreAlphaS < -(52 / 10) ∧
     bmSpec15TeV.zScoreAlphaS < -(65 / 10) ∧
     bmSpec30TeV.zScoreAlphaS < -(87 / 10) ∧
     bmSpec100TeV.zScoreAlphaS < -12) := by
  rcases traj_bm1TeV with ⟨h1, h30, h60⟩
  rw [h30, h60, traj_bmMZ, h1, traj_bm2p2TeV, traj_bm10TeV, traj_bm15TeV, traj_bm30TeV, traj_bm100TeV]
  unfold unifiesWithin
  decide +kernel

/-- **Certified 3-Regime 2-Loop Split-SUSY Run (`M_{1,2,3}, μ = 1 TeV, m_{\tilde f} = 100 TeV`):**
1. Unifies all three inverse couplings to `< 10⁻³` at `t_GUT = 32.6808` (`M_GUT ≈ 1.422 × 10^{16} GeV`)
   with `α_GUT⁻¹ ∈ (26.72, 26.74)`.
2. Predicts `α_s(M_Z) = 0.11697` (`z = -1.14`, strictly inside `|z| < 2` of PDG 2024 `0.1180 ± 0.0009`
   WITHOUT requiring heavy GUT thresholds; `|Δα₃⁻¹| < 0.08` to hit `0.1180` centrally). -/
theorem split_susy_two_loop_running_certified :
    unifiesWithin bmSplitEnd (1 / 1000) ∧
    (2672 / 100 < alphaInvOfLoop bmSplitEnd.g1sq ∧ alphaInvOfLoop bmSplitEnd.g1sq < 2674 / 100) ∧
    |splitSusyZScoreAlphaS| < 12 / 10 ∧
    |((1 / pdg2024AlphaSMZ) - (1 / splitSusyAlphaSPred))| < 8 / 100 := by
  rw [traj_bmSplit]
  unfold unifiesWithin
  decide +kernel

/-- **Certified 2-Loop Non-SUSY Minimal `SU(5)` Failure:**
At the 2-loop SM `α₁ = α₂` crossing (`t = 25.489`, `M_{12} ≈ 1.07 × 10^{13} GeV`),
`|α₁⁻¹ - α₂⁻¹| < 10⁻³`, while `α₃⁻¹` misses `α₁⁻¹` by `> 4.9` units (`42.19` vs. `37.28`). -/
theorem nonsusy_su5_two_loop_miss_certified :
    |alphaInvOfLoop smNonSusyCrossingState.g1sq - alphaInvOfLoop smNonSusyCrossingState.g2sq| < 1 / 1000 ∧
    49 / 10 < alphaInvOfLoop smNonSusyCrossingState.g1sq - alphaInvOfLoop smNonSusyCrossingState.g3sq ∧
    4219 / 100 < alphaInvOfLoop smNonSusyCrossingState.g1sq ∧
    alphaInvOfLoop smNonSusyCrossingState.g3sq < 3728 / 100 := by
  rw [traj_smMiss]
  decide +kernel

/-- Exact 1-loop predicted `α_s(M_Z)` at fixed `M_SUSY` (`t_S = ln(M_SUSY / M_Z)`) from the
first-principles 1-loop beta vectors `mssmB1Derived` and `smGaugeB1`. -/
def oneLoopAlphaSPredAtTS (tS : ℚ) : ℚ :=
  let tauS := tS / (fourPiRat / 2)
  let db0 := smGaugeB1 0 - mssmB1Derived 0
  let db1 := smGaugeB1 1 - mssmB1Derived 1
  let db2 := smGaugeB1 2 - mssmB1Derived 2
  let tauG := ((pdg2024Alpha1InvMZ - pdg2024Alpha2InvMZ) - (db0 - db1) * tauS) /
    (mssmB1Derived 0 - mssmB1Derived 1)
  let aG := pdg2024Alpha1InvMZ - db0 * tauS - mssmB1Derived 0 * tauG
  let a3Inv := aG + mssmB1Derived 2 * tauG + db2 * tauS
  1 / a3Inv

/-- **1-Loop Sanity Check (`α_s ≈ 0.110` at `1 TeV`) & Heavy GUT Threshold Sensitivity:**
1. Exact 1-loop unification at `M_SUSY = 1 TeV` (`t_S = 2.3948`) gives `α_s^{(1L)}(M_Z) ∈ (0.109, 0.111)`,
   confirming the standard `+0.0106` upward 2-loop shift to `0.12061`.
2. At `M_SUSY = 1 TeV`, the heavy GUT-scale threshold shift `Δα₃⁻¹(M_GUT)` required to move
   `α_s(M_Z)` from `0.12061` to PDG 2024 central `0.11800` is `< 0.19` units (`+0.183`), and a
   modest `±0.5`-unit heavy GUT threshold spans `α_s(M_Z) ∈ (0.113, 0.129)` — bracketing PDG 2024
   with wide margin. Thus the `+2.9σ` offset at fixed `M_SUSY = 1 TeV` does not by itself exclude
   minimal SUSY `SU(5)` once heavy GUT thresholds are allowed. -/
theorem mssm_1loop_and_gut_threshold_sensitivity :
    let a1L := oneLoopAlphaSPredAtTS (23948 / 10000)
    let deltaA3Needed := (1 / pdg2024AlphaSMZ) - (1 / bmSpec1TeV.alphaSPred)
    let aSPlusHalf := 1 / (1 / bmSpec1TeV.alphaSPred + 1 / 2)
    let aSMinusHalf := 1 / (1 / bmSpec1TeV.alphaSPred - 1 / 2)
    (109 / 1000 < a1L ∧ a1L < 111 / 1000) ∧
    (1 / 100 < bmSpec1TeV.alphaSPred - a1L) ∧
    (0 < deltaA3Needed ∧ deltaA3Needed < 19 / 100) ∧
    (aSPlusHalf < pdg2024AlphaSMZ ∧ pdg2024AlphaSMZ < aSMinusHalf ∧
     aSPlusHalf < 114 / 1000 ∧ 128 / 1000 < aSMinusHalf) := by
  decide +kernel

end EverythingIsALie.Occam.SUSYUnificationOccam
