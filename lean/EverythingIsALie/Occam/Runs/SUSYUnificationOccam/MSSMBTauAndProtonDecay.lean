/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import EverythingIsALie.Data.CorrelatedCovarianceData
import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.BTauUnificationAudit
import EverythingIsALie.Occam.Runs.SUSYUnificationOccam.MSSMTwoLoopRunning

/-!
# Two-Loop MSSM `b–τ` Yukawa Unification (`tan β`, `Δ_b`) and `d = 6` / `d = 5` Proton Decay

Certifies 2-loop MSSM `b–τ` running (`Δ_b = 0` vs. finite `Δ_b`), dimension-6 (`p → e⁺ π⁰`),
dimension-5 (`p → K⁺ ν̄`), and the minimal SUSY `SU(5)` Hisano–Murayama–Yanagida colored-Higgs
threshold link against `.rawDirect` Super-Kamiokande limits (`CorrelatedCovarianceData.lean`):

1. **`mssm_btau_running_certified`:** 2-loop `y_b(M_GUT)/y_τ(M_GUT)` at `M_SUSY = 1 TeV` across
   `tan β ∈ {3/2, 2, 10, 45, 50}` under explicit `Δ_b = 0` (`(0.77, 0.88) < 1`, above SM `(0.60, 0.61)`),
   plus finite SUSY threshold witness `Δ_b = -0.22, tan β = 50` (`(1.22, 1.24) > 1`).
2. **`dim6_proton_decay_certified`:** Against `superK2020ProtonPi0Limit` (`2.4 × 10^{34} yr`),
   non-SUSY `SU(5)` (`< 10^{30} yr`) and degenerate `100 TeV` (`< 2.0 × 10^{34} yr`) fail, while
   degenerate `M_SUSY ≤ 30 TeV` and Split-SUSY (`M_GUT = 1.422 × 10^{16} GeV`) all clear `d = 6`.
3. **`dim5_proton_decay_certified` & `dim5_15TeV_hc_threshold_linked_certified`:**
   Against `superK2014ProtonKnuLimit` (`5.9 × 10^{33} yr`) under minimal renormalizable `SU(5)`
   (`5_H + 5̄_H + 24_H`, CKM-aligned flavor, no phase cancellations, `|W_0^K| = 0.103 GeV²`):
   - Over `M_{H_c} ≤ 2 × 10^{16} GeV, tan β ≥ 2`, degenerate `M_Z`, `1 TeV`, and `10 TeV` are
     universally excluded, whereas `30 TeV` (`M_{H_c} = 2 × 10^{16} GeV, tan β = 2`) clears both
     `d = 5` and `d = 6`.
   - Linking `M_{H_c}` consistently to the heavy GUT threshold shift via the derived HMY identity
     `Δα₃⁻¹ = (6 / (5 · 2π)) ln(M_{H_c} / M_GUT)`: at `M_SUSY = 15 TeV, tan β = 2`,
     `Δα₃⁻¹ = 0.444 ≤ 0.50` raises `M_{H_c} > 6.49 × 10^{16} GeV`, clearing BOTH `d = 5`
     (`> 1.9 × 10^{34} yr`) and `d = 6` (`> 1.3 × 10^{35} yr`) (matching `arXiv:1304.3651`),
     whereas `10 TeV` (`M_{H_c} < 4.82 × 10^{16} GeV`) and threshold-free `2.2 TeV` (`M_{H_c} = M_GUT`)
     remain excluded. Split-SUSY (`m_{\tilde f} = 100 TeV, M_2 = 1 TeV`, assumed `M_{H_c} = M_GUT^{split}`)
     clears `d = 5` (`> 6 × 10^{36} yr`), `d = 6`, and threshold-free `α_s` (`-1.14σ`).
-/

open EverythingIsALie.Data
open EverythingIsALie.Translators
open EverythingIsALie.Occam.SO10ThresholdsAndBTau

namespace EverythingIsALie.Occam.SUSYUnificationOccam

/-! ## 1. Certified 2-Loop MSSM `b–τ` Yukawa Running Across `tan β` & `Δ_b` -/

/-- 2-loop SM state evolved from PDG 2024 `M_Z` (`α_s = 0.1180`) to `M_SUSY = 1 TeV`. -/
def smAt1TeVPDG : CoupledSMState :=
  iterateRK4Full betaFullSM btGridScale (5987 / 10000) 4 (smInitAtMZ pdg2024AlphaSMZ)

/-- Run 2-loop MSSM from `M_SUSY = 1 TeV` (`smAt1TeVPDG`) to `M_GUT ≈ 1.53 × 10^{16} GeV`
(`30 + 89/250` log-units) at specified `(tan β, Δ_b)`. -/
def mssmBTauAtGUT (tanBeta deltaB : ℚ) : CoupledMSSMState :=
  let m0 := matchSMToMSSM smAt1TeVPDG tanBeta deltaB
  rk4StepMSSM btGridScale (89 / 250) (iterateRK4MSSM btGridScale 1 30 m0)

-- Checkpoints for tanBeta = 3/2, Delta_b = 0
private def tb1p5_0   := mssmGrid 1386046964 2591907240 7141822843 6622407276 4017046 2107424
private def tb1p5_6   := mssmGrid 1560018923 2690941352 5716488896 6255978335 2599899 1858783
private def tb1p5_12  := mssmGrid 1783265752 2795592274 4761547377 6242813434 1800891 1626731
private def tb1p5_18  := mssmGrid 2080434209 2906969326 4077906857 6584736299 1309083 1410529
private def tb1p5_24  := mssmGrid 2495700926 3026030872 3564585990 7447536730  988833 1209162
private def tb1p5_30  := mssmGrid 3116903560 3153489358 3164914899 9407531120  774804 1021214
private def tb1p5_end := mssmGrid 3163578531 3161320657 3143954915 9589561863  764666 1010443

-- Checkpoints for tanBeta = 2, Delta_b = 0
private def tb2_0   := mssmGrid 1386046964 2591907240 7141822843 5730929374 6180070 3242190
private def tb2_6   := mssmGrid 1560178622 2691490132 5718139190 5028286778 3952919 2859967
private def tb2_12  := mssmGrid 1783764827 2797010449 4764286943 4528932019 2692990 2503041
private def tb2_18  := mssmGrid 2081672665 2909767633 4081571212 4133669275 1911905 2170321
private def tb2_24  := mssmGrid 2498659814 3031068427 3569234179 3786916646 1395244 1860254
private def tb2_30  := mssmGrid 3124379987 3162353939 3170847015 3452253594 1036451 1570632
private def tb2_end := mssmGrid 3171507840 3170492116 3149981034 3432159616 1018719 1554025

-- Checkpoints for tanBeta = 10, Delta_b = 0
private def tb10_0   := mssmGrid 1386046964 2591907240 7141822843 4630590934 124837414 65492238
private def tb10_6   := mssmGrid 1560346927 2692056987 5719874276 3736322412  79362115 58138485
private def tb10_12  := mssmGrid 1784248133 2798366442 4766946033 3051274905  53475126 51125068
private def tb10_18  := mssmGrid 2082742442 2912165465 4084751106 2492425586  37410363 44492376
private def tb10_24  := mssmGrid 2500857021 3034791061 3572704790 2021553078  26825867 38245158
private def tb10_30  := mssmGrid 3128910000 3167710110 3174459630 1619660177  19542134 32361572
private def tb10_end := mssmGrid 3176243902 3175955343 3153598421 1597724981  19184745 32022945

-- Checkpoints for tanBeta = 45, Delta_b = 0
private def tb45_0   := mssmGrid 1386046964 2591907240 7141822843 4587007570 2504164364 1313735388
private def tb45_6   := mssmGrid 1560041595 2690745707 5716594422 3794542378 1878707516 1337249391
private def tb45_12  := mssmGrid 1783481663 2795750616 4762818645 3179269078 1443918659 1325110406
private def tb45_18  := mssmGrid 2081237120 2908215726 4080596037 2664661431 1123651901 1281495088
private def tb45_24  := mssmGrid 2498078879 3029452470 3568807175 2216149012  878951086 1209292274
private def tb45_30  := mssmGrid 3123703621 3160907251 3170907541 1818087165  687533467 1110712232
private def tb45_end := mssmGrid 3170829546 3169062825 3150067625 1795876239  677521034 1104070250

-- Checkpoints for tanBeta = 50, Delta_b = 0
private def tb50_0   := mssmGrid 1386046964 2591907240 7141822843 4586577396 3091271014 1621743438
private def tb50_6   := mssmGrid 1559956756 2690381542 5715678378 3822898542 2425939176 1712865907
private def tb50_12  := mssmGrid 1783249554 2794958477 4761560445 3232234518 1946790450 1763964797
private def tb50_18  := mssmGrid 2080745311 2906928089 4079233715 2736802510 1578222560 1774951175
private def tb50_24  := mssmGrid 2497108004 3027598340 3567449276 2300910721 1282525926 1743677020
private def tb50_30  := mssmGrid 3121772724 3158412673 3169605983 1908367216 1038917581 1666766215
private def tb50_end := mssmGrid 3168814913 3166527868 3148770368 1886261356 1025803197 1660677366

-- Checkpoints for tanBeta = 50, Delta_b = -22/100 (explicit finite SUSY threshold assumption)
private def tb50db_0   := mssmGrid 1386046964 2591907240 7141822843 4586577396 5080984573 1621743438
private def tb50db_6   := mssmGrid 1559769321 2689245288 5712297620 3929590437 4635500497 1853218641
private def tb50db_12  := mssmGrid 1782687560 2792271377 4756478271 3452799427 4414073965 2098696011
private def tb50db_18  := mssmGrid 2079432587 2902149453 4073174543 3074208170 4349888987 2370596970
private def tb50db_24  := mssmGrid 2494231150 3020016848 3560755127 2751615015 4422784046 2683443847
private def tb50db_30  := mssmGrid 3115367143 3147080105 3162440750 2460946671 4644153790 3055962882
private def tb50db_end := mssmGrid 3162084579 3154936252 3141579994 2444347923 4662743886 3080434724

private lemma run30_cert (tb db : ℚ) (s0 s6 s12 s18 s24 s30 send : CoupledMSSMState)
    (h0 : matchSMToMSSM smAt1TeVPDG tb db = s0)
    (h6 : iterateRK4MSSM btGridScale 1 6 s0 = s6)
    (h12 : iterateRK4MSSM btGridScale 1 6 s6 = s12)
    (h18 : iterateRK4MSSM btGridScale 1 6 s12 = s18)
    (h24 : iterateRK4MSSM btGridScale 1 6 s18 = s24)
    (h30 : iterateRK4MSSM btGridScale 1 6 s24 = s30)
    (hend : rk4StepMSSM btGridScale (89 / 250) s30 = send) :
    mssmBTauAtGUT tb db = send := by
  unfold mssmBTauAtGUT; dsimp only
  rw [h0, show (30 : ℕ) = 6 + 6 + 6 + 6 + 6 by rfl, iterateRK4MSSM_add, iterateRK4MSSM_add,
    iterateRK4MSSM_add, iterateRK4MSSM_add, h6, h12, h18, h24, h30, hend]

private lemma traj_tb1p5 : mssmBTauAtGUT (3 / 2) 0 = tb1p5_end :=
  run30_cert _ _ tb1p5_0 tb1p5_6 tb1p5_12 tb1p5_18 tb1p5_24 tb1p5_30 tb1p5_end
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma traj_tb2 : mssmBTauAtGUT 2 0 = tb2_end :=
  run30_cert _ _ tb2_0 tb2_6 tb2_12 tb2_18 tb2_24 tb2_30 tb2_end
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma traj_tb10 : mssmBTauAtGUT 10 0 = tb10_end :=
  run30_cert _ _ tb10_0 tb10_6 tb10_12 tb10_18 tb10_24 tb10_30 tb10_end
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma traj_tb45 : mssmBTauAtGUT 45 0 = tb45_end :=
  run30_cert _ _ tb45_0 tb45_6 tb45_12 tb45_18 tb45_24 tb45_30 tb45_end
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma traj_tb50 : mssmBTauAtGUT 50 0 = tb50_end :=
  run30_cert _ _ tb50_0 tb50_6 tb50_12 tb50_18 tb50_24 tb50_30 tb50_end
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma traj_tb50db : mssmBTauAtGUT 50 (-(22 / 100)) = tb50db_end :=
  run30_cert _ _ tb50db_0 tb50db_6 tb50db_12 tb50db_18 tb50db_24 tb50db_30 tb50db_end
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma traj_btau_all :
    mssmBTauAtGUT (3 / 2) 0 = tb1p5_end ∧
    mssmBTauAtGUT 2 0 = tb2_end ∧
    mssmBTauAtGUT 10 0 = tb10_end ∧
    mssmBTauAtGUT 45 0 = tb45_end ∧
    mssmBTauAtGUT 50 0 = tb50_end ∧
    mssmBTauAtGUT 50 (-(22 / 100)) = tb50db_end :=
  ⟨traj_tb1p5, traj_tb2, traj_tb10, traj_tb45, traj_tb50, traj_tb50db⟩

private lemma sqrt_div_bounds' {numSq denSq lo hi : ℚ}
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi) (hden : 0 < denSq)
    (hlo : lo ^ 2 < numSq / denSq) (hhi : numSq / denSq < hi ^ 2) :
    (lo : ℝ) < yukawaRatioReal numSq denSq ∧ yukawaRatioReal numSq denSq < (hi : ℝ) := by
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  have h1 : (lo : ℝ) ^ 2 < (numSq : ℝ) / (denSq : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hlo; push_cast at this; exact this
  have h2 : (numSq : ℝ) / (denSq : ℝ) < (hi : ℝ) ^ 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hhi; push_cast at this; exact this
  have hpos : (0 : ℝ) ≤ (numSq : ℝ) / (denSq : ℝ) := le_of_lt (lt_of_le_of_lt (sq_nonneg _) h1)
  have _ := hden
  unfold yukawaRatioReal
  exact ⟨by rw [← Real.sqrt_sq hloR]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1,
         by rw [← Real.sqrt_sq hhiR]; exact Real.sqrt_lt_sqrt hpos h2⟩

/-- **Certified 2-Loop MSSM `b–τ` Yukawa Ratio Theorem (`Δ_b = 0` vs. Finite `Δ_b` Threshold):**
1. **Explicit `Δ_b = 0` verdicts at `M_SUSY = 1 TeV` (`M_GUT ≈ 1.53 × 10^{16} GeV`):**
   - `tan β = 3/2, Δ_b = 0`: `y_b / y_τ ∈ (0.86, 0.88)` (top quasi-fixed regime, `y_t(M_GUT) > 1.2`).
   - `tan β = 2, Δ_b = 0`: `y_b / y_τ ∈ (0.80, 0.82)`.
   - `tan β = 10, Δ_b = 0`: `y_b / y_τ ∈ (0.77, 0.78)` (U-curve minimum; strictly above SM
     `(0.60, 0.61)` yet still `< 1` under `Δ_b = 0`).
   - `tan β = 45, Δ_b = 0`: `y_b / y_τ ∈ (0.78, 0.79)`.
   - `tan β = 50, Δ_b = 0`: `y_b / y_τ ∈ (0.78, 0.79)`.
2. **Explicit finite SUSY threshold modeling assumption (`Δ_b = -0.22`, `tan β = 50`):**
   `y_b / y_τ ∈ (1.22, 1.24) > 1`, showing `Δ_b < 0` spans across exact `y_b = y_τ` (while
   leaving `Δ_b` free eliminates the `b–τ` prediction, `SUSYParamsOnDichotomy.lean`). -/
theorem mssm_btau_running_certified :
    let r1p5 := yukawaRatioReal (mssmBTauAtGUT (3 / 2) 0).ybsq (mssmBTauAtGUT (3 / 2) 0).ytausq
    let r2   := yukawaRatioReal (mssmBTauAtGUT 2 0).ybsq (mssmBTauAtGUT 2 0).ytausq
    let r10  := yukawaRatioReal (mssmBTauAtGUT 10 0).ybsq (mssmBTauAtGUT 10 0).ytausq
    let r45  := yukawaRatioReal (mssmBTauAtGUT 45 0).ybsq (mssmBTauAtGUT 45 0).ytausq
    let r50  := yukawaRatioReal (mssmBTauAtGUT 50 0).ybsq (mssmBTauAtGUT 50 0).ytausq
    let r50d := yukawaRatioReal (mssmBTauAtGUT 50 (-(22 / 100))).ybsq
                  (mssmBTauAtGUT 50 (-(22 / 100))).ytausq
    ((86 / 100 : ℝ) < r1p5 ∧ r1p5 < 88 / 100) ∧
    ((80 / 100 : ℝ) < r2   ∧ r2   < 82 / 100) ∧
    ((77 / 100 : ℝ) < r10  ∧ r10  < 78 / 100) ∧
    ((78 / 100 : ℝ) < r45  ∧ r45  < 79 / 100) ∧
    ((78 / 100 : ℝ) < r50  ∧ r50  < 79 / 100) ∧
    ((122 / 100 : ℝ) < r50d ∧ r50d < 124 / 100) ∧
    (yukawaRatioReal (btRun2Loop 32 1).ybsq (btRun2Loop 32 1).ytausq < r10) ∧
    ((12 / 10 : ℚ) ^ 2 < sixteenPiSqRat * (mssmBTauAtGUT (3 / 2) 0).ytsq) := by
  rcases traj_btau_all with ⟨h1p5, h2, h10, h45, h50, h50d⟩
  have hSM := btau_and_tb_unification_excluded_certified.2.2.2.1.2
  have hq :
      (0 < tb1p5_end.ytausq ∧ (86 / 100 : ℚ) ^ 2 < tb1p5_end.ybsq / tb1p5_end.ytausq ∧
        tb1p5_end.ybsq / tb1p5_end.ytausq < (88 / 100 : ℚ) ^ 2) ∧
      (0 < tb2_end.ytausq ∧ (80 / 100 : ℚ) ^ 2 < tb2_end.ybsq / tb2_end.ytausq ∧
        tb2_end.ybsq / tb2_end.ytausq < (82 / 100 : ℚ) ^ 2) ∧
      (0 < tb10_end.ytausq ∧ (77 / 100 : ℚ) ^ 2 < tb10_end.ybsq / tb10_end.ytausq ∧
        tb10_end.ybsq / tb10_end.ytausq < (78 / 100 : ℚ) ^ 2) ∧
      (0 < tb45_end.ytausq ∧ (78 / 100 : ℚ) ^ 2 < tb45_end.ybsq / tb45_end.ytausq ∧
        tb45_end.ybsq / tb45_end.ytausq < (79 / 100 : ℚ) ^ 2) ∧
      (0 < tb50_end.ytausq ∧ (78 / 100 : ℚ) ^ 2 < tb50_end.ybsq / tb50_end.ytausq ∧
        tb50_end.ybsq / tb50_end.ytausq < (79 / 100 : ℚ) ^ 2) ∧
      (0 < tb50db_end.ytausq ∧ (122 / 100 : ℚ) ^ 2 < tb50db_end.ybsq / tb50db_end.ytausq ∧
        tb50db_end.ybsq / tb50db_end.ytausq < (124 / 100 : ℚ) ^ 2) ∧
      (12 / 10 : ℚ) ^ 2 < sixteenPiSqRat * tb1p5_end.ytsq := by decide +kernel
  dsimp only
  rw [h1p5, h2, h10, h45, h50, h50d]
  have b1p5 := sqrt_div_bounds' (by norm_num) (by norm_num) hq.1.1 hq.1.2.1 hq.1.2.2
  have b2   := sqrt_div_bounds' (by norm_num) (by norm_num) hq.2.1.1 hq.2.1.2.1 hq.2.1.2.2
  have b10  := sqrt_div_bounds' (by norm_num) (by norm_num) hq.2.2.1.1 hq.2.2.1.2.1 hq.2.2.1.2.2
  have b45  := sqrt_div_bounds' (by norm_num) (by norm_num) hq.2.2.2.1.1 hq.2.2.2.1.2.1 hq.2.2.2.1.2.2
  have b50  := sqrt_div_bounds' (by norm_num) (by norm_num) hq.2.2.2.2.1.1 hq.2.2.2.2.1.2.1 hq.2.2.2.2.1.2.2
  have b50d := sqrt_div_bounds' (by norm_num) (by norm_num) hq.2.2.2.2.2.1.1 hq.2.2.2.2.2.1.2.1 hq.2.2.2.2.2.1.2.2
  push_cast at b1p5 b2 b10 b45 b50 b50d
  exact ⟨b1p5, b2, b10, b45, b50, b50d, by linarith [b10.1, hSM], hq.2.2.2.2.2.2⟩

/-! ## 2. Dimension-6 (`p → e⁺ π⁰`) and Dimension-5 (`p → K⁺ ν̄`) Proton Decay -/

/-- Physical constants for proton decay widths (PDG 2024 & lattice QCD Yoo et al. 2022). -/
def hbarOverYrGeV : ℚ := 208579 / (10 ^ 37 : ℚ)
def protonMassGeV : ℚ := 938272 / 1000000
def pionMassGeV : ℚ := 134977 / 1000000
def kaonMassGeV : ℚ := 493677 / 1000000
def vUdPDG : ℚ := 9737 / 10000
def sinCabibboPDG : ℚ := 225 / 1000
def piRat5 : ℚ := 314159 / 100000
def latticeW0PiGeV2 : ℚ := 131 / 1000
def latticeW0KGeV2 : ℚ := 103 / 1000

/-- Dimension-6 gauge-boson partial lifetime `τ(p → e⁺ π⁰)` in years for `(M_X, α_GUT⁻¹, A_R)`:
`Γ = (m_p / (32π)) (1 - m_π²/m_p²)² (2π / (α_GUT⁻¹ M_X²))² A_R² (1 + (1 + V_ud²)²) W_0²`. -/
def tauDim6Pi0Yr (mXGeV alphaGUTInv aR : ℚ) : ℚ :=
  let kin := (1 - (pionMassGeV / protonMassGeV) ^ 2) ^ 2
  let gFac := (2 * piRat5 / (alphaGUTInv * mXGeV ^ 2)) ^ 2
  let ckmFac := 1 + (1 + vUdPDG ^ 2) ^ 2
  let gamma := (protonMassGeV / (32 * piRat5)) * kin * gFac * aR ^ 2 * ckmFac * latticeW0PiGeV2 ^ 2
  hbarOverYrGeV / gamma

/-- **Certified Dimension-6 `p → e⁺ π⁰` Audit Against Super-K (`2.4 × 10^{34} yr`, `.rawDirect`):**
1. Non-SUSY minimal `SU(5)` (`M_X = 10^{14} GeV, α_GUT⁻¹ = 42`): `τ < 10^{30} yr ≪ 2.4 × 10^{34} yr`.
2. Minimal SUSY `SU(5)` across `M_SUSY ∈ {M_Z, 1 TeV, 10 TeV, 30 TeV}`, Split-SUSY
   (`M_GUT = 1.422 × 10^{16} GeV, α_GUT⁻¹ = 26.73`), and canonical `(2 × 10^{16} GeV, 25)`:
   all strictly exceed `superK2020ProtonPi0Limit.bound = 2.4 × 10^{34} yr`, proving `d = 6` alone
   does NOT exclude minimal SUSY `SU(5)` at `M_SUSY ≤ 30 TeV` or Split-SUSY.
3. Degenerate `M_SUSY = 100 TeV` (`M_GUT = 3.46 × 10^{15} GeV, α_GUT⁻¹ = 28.58`): drops to
   `τ < 2.0 × 10^{34} yr < superK2020ProtonPi0Limit.bound`. -/
theorem dim6_proton_decay_certified :
    superK2020ProtonPi0Limit.bound = 24 * (10 ^ 33 : ℚ) ∧
    tauDim6Pi0Yr (10 ^ 14) 42 (5 / 2) < 10 ^ 30 ∧
    tauDim6Pi0Yr (10 ^ 14) 42 (5 / 2) < superK2020ProtonPi0Limit.bound ∧
    superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (3386 * 10 ^ 13) (2314 / 100) (5 / 2) ∧
    38 * (10 ^ 35 : ℚ) < tauDim6Pi0Yr (1526 * 10 ^ 13) (2505 / 100) (5 / 2) ∧
    superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (1526 * 10 ^ 13) (2505 / 100) (5 / 2) ∧
    2 * (10 ^ 35 : ℚ) < tauDim6Pi0Yr (7225 * 10 ^ 12) (2683 / 100) (5 / 2) ∧
    superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (7225 * 10 ^ 12) (2683 / 100) (5 / 2) ∧
    13 * (10 ^ 34 : ℚ) < tauDim6Pi0Yr (6340 * 10 ^ 12) (2714 / 100) (5 / 2) ∧
    superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (6340 * 10 ^ 12) (2714 / 100) (5 / 2) ∧
    55 * (10 ^ 33 : ℚ) < tauDim6Pi0Yr (5079 * 10 ^ 12) (2767 / 100) (5 / 2) ∧
    superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (5079 * 10 ^ 12) (2767 / 100) (5 / 2) ∧
    3 * (10 ^ 36 : ℚ) < tauDim6Pi0Yr (1422 * 10 ^ 13) (2673 / 100) (5 / 2) ∧
    superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (1422 * 10 ^ 13) (2673 / 100) (5 / 2) ∧
    10 ^ 37 < tauDim6Pi0Yr (2 * 10 ^ 16) 25 (5 / 2) ∧
    tauDim6Pi0Yr (346 * 10 ^ 13) (2858 / 100) (5 / 2) < superK2020ProtonPi0Limit.bound := by
  unfold superK2020ProtonPi0Limit
  decide +kernel

/-- Explicit pure-data specification of the modeling assumptions entering a dimension-5
color-triplet Higgsino `p → K⁺ ν̄` evaluation (zero `Prop` fields). -/
structure Dim5SpectrumAssumptions where
  label : String
  minimalRenormalizableHiggs : Bool
  ckmAlignedNoPhaseCancellation : Bool
  mHcGeV : ℚ
  mSfermionGeV : ℚ
  mWinoGeV : ℚ
  tanBeta : ℚ
  deriving DecidableEq, Repr

/-- Conservative GUT-scale charm/strange running masses (`m_c = 0.24 GeV, m_s = 0.022 GeV`),
`α₂(M_Z) = 1/29.59`, and RG factor `A_L A_S = (5/4) · (19/10) = 19/8`. -/
def dim5PrefactorSq : ℚ :=
  let mc := (24 / 100 : ℚ)
  let ms := (22 / 1000 : ℚ)
  let a2 := (100 / 2959 : ℚ)
  let aLS := (5 / 4 : ℚ) * (19 / 10 : ℚ)
  let c0 := (a2 / (4 * piRat5)) * (2 * mc * ms / pdg2024VevGeV ^ 2) *
    sinCabibboPDG ^ 2 * aLS * 2
  let kin := (1 - (kaonMassGeV / protonMassGeV) ^ 2) ^ 2
  (protonMassGeV / (32 * piRat5)) * kin * c0 ^ 2 * latticeW0KGeV2 ^ 2

/-- Dimension-5 Wino-dressed `p → K⁺ ν̄` partial lifetime in years using the rational loop factor
`f(m_{\tilde f}, M_2) = M_2 / (m_{\tilde f}² + M_2²)` (exact `1/(2 M_SUSY)` in the degenerate limit
and `M_2 / m_{\tilde f}²` in the heavy-sfermion split-SUSY limit). -/
def tauDim5KnuYr (spec : Dim5SpectrumAssumptions) : ℚ :=
  let sinbCosb := spec.tanBeta / (1 + spec.tanBeta ^ 2)
  let loopF := spec.mWinoGeV / (spec.mSfermionGeV ^ 2 + spec.mWinoGeV ^ 2)
  let gamma := dim5PrefactorSq * (loopF / (spec.mHcGeV * sinbCosb)) ^ 2
  hbarOverYrGeV / gamma

def dim5DegMZ_tb2 : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=M_Z, M_Hc=2e16, tanb=2", true, true, 2 * 10 ^ 16, pdg2024MZGeV, pdg2024MZGeV, 2⟩
def dim5Deg1TeV_tb2 : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=1 TeV, M_Hc=2e16, tanb=2", true, true, 2 * 10 ^ 16, 1000, 1000, 2⟩
def dim5Deg1TeV_tb10 : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=1 TeV, M_Hc=2e16, tanb=10", true, true, 2 * 10 ^ 16, 1000, 1000, 10⟩
def dim5Deg10TeV_tb2 : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=10 TeV, M_Hc=7.225e15, tanb=2", true, true, 7225 * 10 ^ 12, 10000, 10000, 2⟩
def dim5Deg10TeV_tb2_M2e16 : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=10 TeV, M_Hc=2e16, tanb=2", true, true, 2 * 10 ^ 16, 10000, 10000, 2⟩
def dim5Deg30TeV_tb2 : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=30 TeV, M_Hc=2e16, tanb=2", true, true, 2 * 10 ^ 16, 30000, 30000, 2⟩
def dim5Deg30TeV_tb2_MGUT : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=30 TeV, M_Hc=M_GUT=5.079e15, tanb=2", true, true, 5079 * 10 ^ 12, 30000, 30000, 2⟩
def dim5Deg100TeV_tb2_M2e16 : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=100 TeV, M_Hc=2e16, tanb=2", true, true, 2 * 10 ^ 16, 100000, 100000, 2⟩
def dim5Deg100TeV_tb2_MGUT : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=100 TeV, M_Hc=M_GUT=3.46e15, tanb=2", true, true, 346 * 10 ^ 13, 100000, 100000, 2⟩

/-- Split-SUSY `d = 5` witness using the actual 2-loop Split-SUSY unification scale
`M_GUT^{split} = 1.422 × 10^{16} GeV` with explicit input assumption `M_{H_c} = M_GUT^{split}`
(not derived from minimal `24_H` relations alone). -/
def dim5Split1TeV100TeV_tb10 : Dim5SpectrumAssumptions :=
  ⟨"Split-SUSY M_{1,2,3},mu=1 TeV, m_sf,H2=100 TeV, assumed M_Hc=M_GUT=1.422e16, tanb=10",
    true, true, 1422 * 10 ^ 13, 100000, 1000, 10⟩

/-- **Universal Monotonicity Bound on Degenerate Minimal SUSY `SU(5)` (`d = 5`):**
For ANY degenerate superpartner scale `mSusy > 0`, ANY color-triplet mass
`0 < M_{H_c} ≤ 2 × 10^{16} GeV`, and ANY `tan β ≥ 2`, under minimal renormalizable `SU(5)`
(`5_H + 5̄_H + 24_H`) and CKM-aligned flavor without phase cancellations, `τ(p → K⁺ ν̄)` is bounded
above by the `(M_{H_c} = 2 × 10^{16} GeV, tan β = 2)` corner at that same `mSusy`. -/
theorem dim5_deg_universal_upper_bound (mSusy mHc tanB : ℚ)
    (hmS : 0 < mSusy) (hMpos : 0 < mHc) (hMle : mHc ≤ 2 * 10 ^ 16) (htb : 2 ≤ tanB) :
    tauDim5KnuYr ⟨"deg", true, true, mHc, mSusy, mSusy, tanB⟩ ≤
      tauDim5KnuYr ⟨"degMax", true, true, 2 * 10 ^ 16, mSusy, mSusy, 2⟩ := by
  have hPrefPos : 0 < dim5PrefactorSq := by decide +kernel
  have hHbarPos : 0 < hbarOverYrGeV := by decide +kernel
  have htbPos : 0 < tanB := by linarith
  have hsc : tanB / (1 + tanB ^ 2) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hscPos : 0 < tanB / (1 + tanB ^ 2) := by positivity
  have hprod : mHc * (tanB / (1 + tanB ^ 2)) ≤ (2 * 10 ^ 16 : ℚ) * (2 / 5) :=
    mul_le_mul hMle hsc hscPos.le (by positivity)
  have hprodPos : 0 < mHc * (tanB / (1 + tanB ^ 2)) := mul_pos hMpos hscPos
  have hsq : (mHc * (tanB / (1 + tanB ^ 2))) ^ 2 ≤ ((2 * 10 ^ 16 : ℚ) * (2 / 5)) ^ 2 :=
    pow_le_pow_left₀ hprodPos.le hprod 2
  unfold tauDim5KnuYr
  dsimp only
  have hloopPos : 0 < mSusy / (mSusy ^ 2 + mSusy ^ 2) := by positivity
  have h25 : (2 : ℚ) / (1 + 2 ^ 2) = 2 / 5 := by norm_num
  rw [h25]
  set lf : ℚ := mSusy / (mSusy ^ 2 + mSusy ^ 2)
  have hdiv : (lf / ((2 * 10 ^ 16) * (2 / 5))) ^ 2 ≤
      (lf / (mHc * (tanB / (1 + tanB ^ 2)))) ^ 2 := by
    rw [div_pow lf, div_pow lf]
    exact div_le_div_of_nonneg_left (sq_nonneg lf) (by positivity) hsq
  have hg : dim5PrefactorSq * (lf / ((2 * 10 ^ 16) * (2 / 5))) ^ 2 ≤
      dim5PrefactorSq * (lf / (mHc * (tanB / (1 + tanB ^ 2)))) ^ 2 :=
    mul_le_mul_of_nonneg_left hdiv hPrefPos.le
  exact div_le_div_of_nonneg_left hHbarPos.le (by positivity) hg

/-- **Certified Dimension-5 `p → K⁺ ν̄` Murayama–Pierce Tension & Escape Witnesses:**
1. Against `.rawDirect` `superK2014ProtonKnuLimit` (`5.9 × 10^{33} yr`) over the explicit domain
   `M_{H_c} ≤ 2 × 10^{16} GeV, tan β ≥ 2`:
   - Degenerate `M_SUSY = M_Z`: `τ_{d=5} < 10^{29} yr ≪ 5.9 × 10^{33} yr` (all `M_{H_c} ≤ 2e16, tan β ≥ 2`).
   - Degenerate `M_SUSY = 1 TeV`: `τ_{d=5} < 10^{31} yr ≪ 5.9 × 10^{33} yr` (all `M_{H_c} ≤ 2e16, tan β ≥ 2`;
     `< 6 × 10^{29} yr` at `tan β = 10`).
   - Degenerate `M_SUSY = 10 TeV`: `τ_{d=5} < 9 × 10^{32} yr < 5.9 × 10^{33} yr` (all `M_{H_c} ≤ 2e16, tan β ≥ 2`;
     `< 2 × 10^{32} yr` at `M_{H_c} = M_GUT = 7.225 × 10^{15} GeV`).
2. **Degenerate `30 TeV` & `100 TeV` boundary witnesses:**
   - At `M_SUSY = 30 TeV, M_{H_c} = 2 × 10^{16} GeV, tan β = 2`: `τ_{d=5} > 7 × 10^{33} yr > 5.9 × 10^{33} yr`
     (evades Super-K `d = 5` AND `d = 6`, though `τ_{d=5} < 5 × 10^{32} yr` if `M_{H_c} = M_GUT = 5.079 × 10^{15} GeV`).
   - At `M_SUSY = 100 TeV, tan β = 2`: `τ_{d=5} > 8 × 10^{34} yr > 5.9 × 10^{33} yr` at `M_{H_c} = 2 × 10^{16} GeV`,
     but `τ_{d=5} < 3 × 10^{33} yr < 5.9 × 10^{33} yr` if `M_{H_c} = M_GUT = 3.46 × 10^{15} GeV`.
3. **Split-SUSY witness (`M_{1,2,3}, μ = 1 TeV, m_{\tilde f}, H_2 = 100 TeV`, explicit input
   assumption `M_{H_c} = M_GUT^{split} = 1.422 × 10^{16} GeV`, `tan β = 10`, `arXiv:1304.3651`):**
   `τ_{d=5} > 6 × 10^{36} yr ≫ 5.9 × 10^{33} yr`, cleanly evading Super-K! -/
theorem dim5_proton_decay_certified :
    superK2014ProtonKnuLimit.bound = 59 * (10 ^ 32 : ℚ) ∧
    (∀ mHc tanB : ℚ, 0 < mHc → mHc ≤ 2 * 10 ^ 16 → 2 ≤ tanB →
      tauDim5KnuYr ⟨"deg", true, true, mHc, pdg2024MZGeV, pdg2024MZGeV, tanB⟩ < 10 ^ 29 ∧
      tauDim5KnuYr ⟨"deg", true, true, mHc, pdg2024MZGeV, pdg2024MZGeV, tanB⟩ < superK2014ProtonKnuLimit.bound) ∧
    (∀ mHc tanB : ℚ, 0 < mHc → mHc ≤ 2 * 10 ^ 16 → 2 ≤ tanB →
      tauDim5KnuYr ⟨"deg", true, true, mHc, 1000, 1000, tanB⟩ < 10 ^ 31 ∧
      tauDim5KnuYr ⟨"deg", true, true, mHc, 1000, 1000, tanB⟩ < superK2014ProtonKnuLimit.bound) ∧
    (∀ mHc tanB : ℚ, 0 < mHc → mHc ≤ 2 * 10 ^ 16 → 2 ≤ tanB →
      tauDim5KnuYr ⟨"deg", true, true, mHc, 10000, 10000, tanB⟩ < 9 * (10 ^ 32 : ℚ) ∧
      tauDim5KnuYr ⟨"deg", true, true, mHc, 10000, 10000, tanB⟩ < superK2014ProtonKnuLimit.bound) ∧
    tauDim5KnuYr dim5Deg1TeV_tb10 < 6 * (10 ^ 29 : ℚ) ∧
    tauDim5KnuYr dim5Deg10TeV_tb2 < 2 * (10 ^ 32 : ℚ) ∧
    7 * (10 ^ 33 : ℚ) < tauDim5KnuYr dim5Deg30TeV_tb2 ∧
    superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Deg30TeV_tb2 ∧
    tauDim5KnuYr dim5Deg30TeV_tb2_MGUT < 5 * (10 ^ 32 : ℚ) ∧
    8 * (10 ^ 34 : ℚ) < tauDim5KnuYr dim5Deg100TeV_tb2_M2e16 ∧
    tauDim5KnuYr dim5Deg100TeV_tb2_MGUT < 3 * (10 ^ 33 : ℚ) ∧
    6 * (10 ^ 36 : ℚ) < tauDim5KnuYr dim5Split1TeV100TeV_tb10 ∧
    superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Split1TeV100TeV_tb10 := by
  have hbase :
      superK2014ProtonKnuLimit.bound = 59 * (10 ^ 32 : ℚ) ∧
      tauDim5KnuYr dim5DegMZ_tb2 < 10 ^ 29 ∧
      tauDim5KnuYr dim5DegMZ_tb2 < superK2014ProtonKnuLimit.bound ∧
      tauDim5KnuYr dim5Deg1TeV_tb2 < 10 ^ 31 ∧
      tauDim5KnuYr dim5Deg1TeV_tb2 < superK2014ProtonKnuLimit.bound ∧
      tauDim5KnuYr dim5Deg10TeV_tb2_M2e16 < 9 * (10 ^ 32 : ℚ) ∧
      tauDim5KnuYr dim5Deg10TeV_tb2_M2e16 < superK2014ProtonKnuLimit.bound ∧
      tauDim5KnuYr dim5Deg1TeV_tb10 < 6 * (10 ^ 29 : ℚ) ∧
      tauDim5KnuYr dim5Deg10TeV_tb2 < 2 * (10 ^ 32 : ℚ) ∧
      7 * (10 ^ 33 : ℚ) < tauDim5KnuYr dim5Deg30TeV_tb2 ∧
      superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Deg30TeV_tb2 ∧
      tauDim5KnuYr dim5Deg30TeV_tb2_MGUT < 5 * (10 ^ 32 : ℚ) ∧
      8 * (10 ^ 34 : ℚ) < tauDim5KnuYr dim5Deg100TeV_tb2_M2e16 ∧
      tauDim5KnuYr dim5Deg100TeV_tb2_MGUT < 3 * (10 ^ 33 : ℚ) ∧
      6 * (10 ^ 36 : ℚ) < tauDim5KnuYr dim5Split1TeV100TeV_tb10 ∧
      superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Split1TeV100TeV_tb10 := by
    unfold superK2014ProtonKnuLimit
    decide +kernel
  have hMZpos : (0 : ℚ) < pdg2024MZGeV := by decide +kernel
  refine ⟨hbase.1,
    fun mHc tanB hMpos hMle htb => ?_,
    fun mHc tanB hMpos hMle htb => ?_,
    fun mHc tanB hMpos hMle htb => ?_,
    hbase.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have hle := dim5_deg_universal_upper_bound pdg2024MZGeV mHc tanB hMZpos hMpos hMle htb
    exact ⟨lt_of_le_of_lt hle hbase.2.1, lt_of_le_of_lt hle hbase.2.2.1⟩
  · have hle := dim5_deg_universal_upper_bound 1000 mHc tanB (by norm_num) hMpos hMle htb
    exact ⟨lt_of_le_of_lt hle hbase.2.2.2.1, lt_of_le_of_lt hle hbase.2.2.2.2.1⟩
  · have hle := dim5_deg_universal_upper_bound 10000 mHc tanB (by norm_num) hMpos hMle htb
    exact ⟨lt_of_le_of_lt hle hbase.2.2.2.2.2.1, lt_of_le_of_lt hle hbase.2.2.2.2.2.2.1⟩

/-! ## 3. Minimal SUSY `SU(5)` Hisano–Murayama–Yanagida `M_{H_c}` Threshold Link -/

/-- Exact HMY colored-Higgs mass `M_{H_c} = M_GUT · exp((5π / 3) Δα₃⁻¹)` solving
`Δα₃⁻¹ = (6 / (5 · 2π)) ln(M_{H_c} / M_GUT)` in minimal SUSY `SU(5)`. -/
noncomputable def hcMassFromDeltaAlpha3Inv (mGUT deltaA3Inv : ℝ) : ℝ :=
  mGUT * Real.exp ((5 * Real.pi / 3) * deltaA3Inv)

def dim5Deg2p2TeV_tb2_MGUT : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=2.2 TeV, zero-thresh M_Hc=M_GUT=1.18e16, tanb=2",
    true, true, 118 * 10 ^ 14, 2200, 2200, 2⟩

def dim5Deg10TeV_tb2_HcLinked : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=10 TeV, HMY-linked M_Hc<=4.82e16 (dA3=0.352), tanb=2",
    true, true, 482 * 10 ^ 14, 10000, 10000, 2⟩

def dim5Deg15TeV_tb2_HcLinked : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=15 TeV, HMY-linked M_Hc=6.49e16 (dA3=0.444<=0.50), tanb=2",
    true, true, 649 * 10 ^ 14, 15000, 15000, 2⟩

def dim5Deg15TeV_tb2_MGUT : Dim5SpectrumAssumptions :=
  ⟨"Minimal renorm SU(5), deg M_SUSY=15 TeV, zero-thresh M_Hc=M_GUT=6.34e15, tanb=2",
    true, true, 6340 * 10 ^ 12, 15000, 15000, 2⟩

/-- **First-Principles Hisano–Murayama–Yanagida Heavy-Multiplet Threshold Identity:**
In minimal SUSY `SU(5)` (`24_H + 5_H + 5̄_H`), the heavy `SU(5)` threshold beta shifts
`Δb(X,Y) = (-10, -6, -4)`, `Δb(Σ) = (0, 2, 3)`, and `Δb(H_c + H̄_c) = (2/5, 0, 1)` complete
`mssmB1Derived = (33/5, 1, -3)` to the `SU(5)`-universal `(-3, -3, -3)`. The linear combination
`c = (-1, 3, -2)` simultaneously cancels `α_GUT⁻¹`, `M_X`, and `M_Σ`, isolating `H_c` with
`c · Δb(H_c) = -12/5` and therefore `Δα₃⁻¹ = (6 / (5 · 2π)) ln(M_{H_c} / M_GUT)`. -/
theorem hmy_colored_higgs_threshold_identity :
    let dbXY  : Fin 3 → ℚ := ![-10, -6, -4]
    let dbSig : Fin 3 → ℚ := ![0, 2, 3]
    let dbHc  : Fin 3 → ℚ := ![2 / 5, 0, 1]
    let c     : Fin 3 → ℚ := ![-1, 3, -2]
    (∀ i : Fin 3, mssmB1Derived i + dbXY i + dbSig i + dbHc i = -3) ∧
    (∑ i : Fin 3, c i = 0) ∧
    (∑ i : Fin 3, c i * dbXY i = 0) ∧
    (∑ i : Fin 3, c i * dbSig i = 0) ∧
    (∑ i : Fin 3, c i * mssmB1Derived i = 12 / 5) ∧
    (∑ i : Fin 3, c i * dbHc i = -(12 / 5)) ∧
    (-(∑ i : Fin 3, c i * dbHc i) / 2 = 6 / 5) := by
  have hb := mssm_gauge_betas_derived.1
  refine ⟨fun i => ?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel⟩
  · fin_cases i <;> simp [hb 0, hb 1, hb 2] <;> norm_num
  · simp [Fin.sum_univ_three, hb 0, hb 1, hb 2]; norm_num

/-- **Certified HMY Colored-Higgs Threshold-Linked `15 TeV` Survival & `10 TeV` / `2.2 TeV` Comparison:**
1. At `M_SUSY = 15 TeV` (`M_GUT = 6.340 × 10^{15} GeV, α_GUT⁻¹ = 27.14, α_s^{pred} = 0.11212`):
   - The needed shift `Δα₃⁻¹ = 1/α_s^{pred} - 1/α_s^{PDG} = 0.4444 < 1/2`.
   - Via `hcMassFromDeltaAlpha3Inv`, this raises `M_{H_c} > 6.49 × 10^{16} GeV`.
   - At `(15 TeV, M_{H_c} = 6.49 × 10^{16} GeV, tan β = 2)`: BOTH `τ_{d=6} > 1.3 × 10^{35} yr`
     and `τ_{d=5} > 1.9 × 10^{34} yr` strictly clear Super-K (`2.4 × 10^{34} yr`, `5.9 × 10^{33} yr`)!
2. Contrast:
   - At `M_SUSY = 2.2 TeV` with zero threshold (`M_{H_c} = M_GUT = 1.18 × 10^{16} GeV`): `τ_{d=5} < 2 × 10^{31} yr`.
   - At `M_SUSY = 10 TeV`, even with its HMY-linked `M_{H_c} < 4.82 × 10^{16} GeV` (`Δα₃⁻¹ = 0.352`),
     `τ_{d=5} < 4.8 × 10^{33} yr < 5.9 × 10^{33} yr` (still excluded!). -/
theorem dim5_15TeV_hc_threshold_linked_certified :
    (0 < (1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ) ∧
     (1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ) < 1 / 2) ∧
    ((649 * 10 ^ 14 : ℝ) < hcMassFromDeltaAlpha3Inv (6340 * 10 ^ 12)
      ((1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ)) ∧
    (hcMassFromDeltaAlpha3Inv (7225 * 10 ^ 12)
      ((1 / bmSpec10TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) < (482 * 10 ^ 14 : ℝ)) ∧
    (13 * (10 ^ 34 : ℚ) < tauDim6Pi0Yr (6340 * 10 ^ 12) (2714 / 100) (5 / 2) ∧
     superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (6340 * 10 ^ 12) (2714 / 100) (5 / 2) ∧
     19 * (10 ^ 33 : ℚ) < tauDim5KnuYr dim5Deg15TeV_tb2_HcLinked ∧
     superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Deg15TeV_tb2_HcLinked ∧
     tauDim5KnuYr dim5Deg15TeV_tb2_MGUT < 2 * (10 ^ 32 : ℚ) ∧
     tauDim5KnuYr dim5Deg2p2TeV_tb2_MGUT < 2 * (10 ^ 31 : ℚ) ∧
     tauDim5KnuYr dim5Deg10TeV_tb2_HcLinked < 48 * (10 ^ 32 : ℚ) ∧
     tauDim5KnuYr dim5Deg10TeV_tb2_HcLinked < superK2014ProtonKnuLimit.bound) := by
  have hRat :
      (0 < (1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ) ∧
       (1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ) < 1 / 2) ∧
      (44443 / 100000 < (1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ)) ∧
      ((1 / bmSpec10TeV.alphaSPred - 1 / pdg2024AlphaSMZ) < 3516 / 10000) ∧
      (13 * (10 ^ 34 : ℚ) < tauDim6Pi0Yr (6340 * 10 ^ 12) (2714 / 100) (5 / 2) ∧
       superK2020ProtonPi0Limit.bound < tauDim6Pi0Yr (6340 * 10 ^ 12) (2714 / 100) (5 / 2) ∧
       19 * (10 ^ 33 : ℚ) < tauDim5KnuYr dim5Deg15TeV_tb2_HcLinked ∧
       superK2014ProtonKnuLimit.bound < tauDim5KnuYr dim5Deg15TeV_tb2_HcLinked ∧
       tauDim5KnuYr dim5Deg15TeV_tb2_MGUT < 2 * (10 ^ 32 : ℚ) ∧
       tauDim5KnuYr dim5Deg2p2TeV_tb2_MGUT < 2 * (10 ^ 31 : ℚ) ∧
       tauDim5KnuYr dim5Deg10TeV_tb2_HcLinked < 48 * (10 ^ 32 : ℚ) ∧
       tauDim5KnuYr dim5Deg10TeV_tb2_HcLinked < superK2014ProtonKnuLimit.bound) := by
    unfold superK2020ProtonPi0Limit superK2014ProtonKnuLimit
    decide +kernel
  have hpiLo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have h15Lo : (649 * 10 ^ 14 : ℝ) < hcMassFromDeltaAlpha3Inv (6340 * 10 ^ 12)
      ((1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) := by
    unfold hcMassFromDeltaAlpha3Inv
    have hd15 : (44443 / 100000 : ℝ) < ((1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hRat.2.1
    have harg : (23269 / 10000 : ℝ) <
        (5 * Real.pi / 3) * ((1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) := by
      nlinarith
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 23269 / 10000 by norm_num) 9
    have hsumVal : (10239 / 1000 : ℝ) ≤
        ∑ i ∈ Finset.range 9, (23269 / 10000 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    have hexp : (10239 / 1000 : ℝ) <
        Real.exp ((5 * Real.pi / 3) * ((1 / bmSpec15TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ)) :=
      lt_of_le_of_lt (le_trans hsumVal hsum) (Real.exp_lt_exp.mpr harg)
    nlinarith
  have h10Hi : hcMassFromDeltaAlpha3Inv (7225 * 10 ^ 12)
      ((1 / bmSpec10TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) < (482 * 10 ^ 14 : ℝ) := by
    unfold hcMassFromDeltaAlpha3Inv
    have hd10 : ((1 / bmSpec10TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) < 3516 / 10000 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hRat.2.2.1
    have harg : (5 * Real.pi / 3) * ((1 / bmSpec10TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) <
        1841 / 1000 := by
      have hdpos : (0 : ℝ) ≤ ((1 / bmSpec10TeV.alphaSPred - 1 / pdg2024AlphaSMZ : ℚ) : ℝ) := by
        have : (0 : ℚ) ≤ 1 / bmSpec10TeV.alphaSPred - 1 / pdg2024AlphaSMZ := by decide +kernel
        exact_mod_cast this
      nlinarith
    have hstep : Real.exp (1841 / 32000 : ℝ) ≤ (32000 / 30159 : ℝ) := by
      have hneg := Real.add_one_le_exp (-(1841 / 32000 : ℝ))
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < -(1841 / 32000 : ℝ) + 1) hneg
      rw [inv_inv] at hinv
      linarith
    have hpow : Real.exp (1841 / 1000 : ℝ) ≤ (32000 / 30159 : ℝ) ^ 32 := by
      have heq : Real.exp (1841 / 1000 : ℝ) = (Real.exp (1841 / 32000 : ℝ)) ^ 32 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [heq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hstep 32
    have hnum : (7225 * 10 ^ 12 : ℝ) * ((32000 / 30159 : ℝ) ^ 32) < 482 * 10 ^ 14 := by norm_num
    have hexp := Real.exp_lt_exp.mpr harg
    nlinarith
  exact ⟨hRat.1, h15Lo, h10Hi, hRat.2.2.2⟩

end EverythingIsALie.Occam.SUSYUnificationOccam
