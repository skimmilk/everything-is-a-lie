/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.RGAndLikelihood.TwoLoopChi2Windows

/-!
# 2-Loop Top-Yukawa RG Forward Map, Cited 1-Loop Threshold Errors & `χ²`-Ellipsoid Verdicts

Moves the dominant 2-loop top-Yukawa contribution into the floating-threshold RG forward map and
fixes a single pre-registered, cited 1-loop threshold-matching error:

1. **First-Principles 2-Loop Top-Yukawa Coefficients (`topYukawaGaugeCoeffs`):**
   Compiles non-SUSY `c_SM = (17/10, 3/2, 2)` (Machacek–Vaughn 1983; Arason et al. 1992) and
   `N = 1` SUSY `c_MSSM = (26/5, 6, 4)` (Martin–Vaughn 1994) from `smMultipletC2` and `dimAlgOf`.
2. **Smooth 2-Loop + Top-Yukawa Forward Map (`gutTwoLoopWithYukawaMap`):**
   Adds `twoLoopTopYukawaShift` along the 1-loop QCD-tracking trajectory
   `α_t(t) = α_t(M_Z) · (α_3(t) / α_3(M_Z))` from PDG 2024 `m_t = 172.57 GeV`, `v = 246.22 GeV`,
   and `α_3⁻¹(M_Z) = 8.47`. Proves `DifferentiableOn ℝ` and exact output-side counts (`paramsOn = 3`,
   `testedParamsOn = 3`, `testedPredictionsOn = 0`, `futurePredictionsOn = 2`, `volume = 0` on
   `Obs 5`) for both MSSM and Minimal Split-SUSY.
3. **Pre-Registered Cited Threshold Error & Single Primary 3D Joint `α = 0.05` Verdict
   (`citedOneLoopThresholdErr`, `twoLoopWithYukawa_primary_verdicts`):**
   Fixes `citedOneLoopThresholdErr bSM bUV a := max(1/10, |bUV a - bSM a| · 11/100)` from 1-loop
   `O(2)` BSM splittings (`ln(2)/(2π) ≈ 11/100`) with a `1/10` GUT matching floor (Langacker &
   Polonsky 1993; Giudice & Romanino 2004), evaluating MSSM and Minimal Split-SUSY under the
   single pre-registered 3D joint 95% CL ellipsoid (`χ² ≤ 7.81`).
4. **Quarantined Sensitivity Checks (`splitSusy_1d_marginal_sensitivity_check`,
   `splitSusy_large_splitting_sensitivity_check`):**
   Separates the 1D marginal (`Δχ² ≤ 3.84`) check and the `O(10)` mass-splitting check
   (`σ_th = 0.5`) from the primary pre-registered verdict.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix
open EverythingIsALie.Data EverythingIsALie.Gauge.CertifiedReductive

namespace EverythingIsALie.Foundations.AutomatedTheorySearch
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Gauge.RG

/-! ### 1. First-Principles 2-Loop Top-Yukawa Coefficients & PDG 2024 Inputs -/

def smFactorDim : Fin 3 → ℚ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => dimAlgOf (.su 2) | ⟨2, _⟩ => dimAlgOf (.su 3)

/-- Exact 2-loop top-Yukawa gauge beta coefficients `c_a` compiled from quadratic Casimirs of
`Q_L = (3, 2, 1/6)`, `t_R^c = (3̄, 1, -2/3)`, and (for `N = 1` SUSY) `H_u = (1, 2, 1/2)`. -/
def topYukawaGaugeCoeffs (isSusy : Bool) (a : Fin 3) : ℚ :=
  let cQ := smMultipletC2 hwSUFund hwSUFund 1 a
  let ct := smMultipletC2 (hwSUAntifund 3) hwTrivial (-4) a
  let cH := smMultipletC2 hwTrivial hwSUFund 3 a
  if isSusy then (12 / smFactorDim a) * (cQ + ct + cH) else (6 / smFactorDim a) * (cQ + ct)

def smTopYukawaCoeffs : Fin 3 → ℚ := topYukawaGaugeCoeffs false
def mssmTopYukawaCoeffs : Fin 3 → ℚ := topYukawaGaugeCoeffs true

theorem topYukawaGaugeCoeffs_exact :
    smTopYukawaCoeffs = ![17 / 10, 3 / 2, 2] ∧ mssmTopYukawaCoeffs = ![26 / 5, 6, 4] := by
  constructor <;> (ext a; fin_cases a <;> decide +kernel)

/-- PDG 2024 electroweak VEV `v = 246.22 GeV`, `y_t(M_Z)² = 2 (m_t / v)²`, and `α_3⁻¹(M_Z) = 8.47`. -/
def pdg2024EWVevGeV : ℚ := 24622 / 100
def pdg2024TopYukawaSq : ℚ := 2 * (pdg2024TopMassGeV / pdg2024EWVevGeV) ^ 2
def pdg2024Alpha3Inv : ℚ := 847 / 100

/-- Analytic 2-loop top-Yukawa shift over a segment of width `dt`: from
`d(α_a⁻¹)/dt = -b_a - ∑_j (B_{aj}/4π) α_j + (c_a/4π) α_t` along `α_t(t) = (y_{t0}²/(4π)) ·
(a3Ref / α_3⁻¹(t))`, integrating down to `M_Z` yields `-(c_a · y_{t0}² · a3Ref / (16π²)) · segLogTerm`. -/
noncomputable def twoLoopTopYukawaShift (c : Fin 3 → ℝ) (yt0Sq a3Ref b3 aHi3 dt : ℝ) (a : Fin 3) : ℝ :=
  -(c a * yt0Sq * a3Ref / (16 * Real.pi ^ 2)) * segLogTerm aHi3 b3 dt

noncomputable def totalTwoLoopYukawaShift (b3SM b3UV : ℝ) (cSM cUV : Fin 3 → ℝ)
    (yt0Sq a3Ref aG tG tS : ℝ) (a : Fin 3) : ℝ :=
  twoLoopTopYukawaShift cUV yt0Sq a3Ref b3UV aG (tG - tS) a +
    twoLoopTopYukawaShift cSM yt0Sq a3Ref b3SM (aG + b3UV * (tG - tS)) tS a

noncomputable def totalTwoLoopWithYukawaShift (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref aG tG tS : ℝ) (a : Fin 3) : ℝ :=
  totalTwoLoopShift bSM bUV BSM BUV aG tG tS a +
    totalTwoLoopYukawaShift (bSM 2) (bUV 2) cSM cUV yt0Sq a3Ref aG tG tS a

/-! ### 2. Smooth 2-Loop + Top-Yukawa Forward Map & Exact Output-Side Parameter Counts -/

noncomputable def effBeta2WithYukawa (B : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ)
    (yt0Sq a3Ref : ℝ) (a j : Fin 3) : ℝ :=
  B a j - if j = 2 then c a * (yt0Sq * a3Ref / (4 * Real.pi)) else 0

noncomputable def gutTwoLoopWithYukawaTested (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ) (x : Fin 3 → ℝ) : Obs 3 :=
  fun a => gutTwoLoopTested bSM bUV BSM BUV x a +
    totalTwoLoopYukawaShift (bSM 2) (bUV 2) cSM cUV yt0Sq a3Ref (x 0) (x 1) (x 2) a

noncomputable def gutTwoLoopWithYukawaMap (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ) (x : Fin 3 → ℝ) : Obs (3 + 2) :=
  ![gutTwoLoopWithYukawaTested bSM bUV BSM BUV cSM cUV yt0Sq a3Ref x 0,
    gutTwoLoopWithYukawaTested bSM bUV BSM BUV cSM cUV yt0Sq a3Ref x 1,
    gutTwoLoopWithYukawaTested bSM bUV BSM BUV cSM cUV yt0Sq a3Ref x 2, x 1, x 2]

private lemma twoLoopShift_add_yukawa (b : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (c : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ) (aHi : Fin 3 → ℝ) (dt : ℝ) (a : Fin 3) :
    twoLoopShift b B aHi dt a + twoLoopTopYukawaShift c yt0Sq a3Ref (b 2) (aHi 2) dt a =
      twoLoopShift b (effBeta2WithYukawa B c yt0Sq a3Ref) aHi dt a := by
  simp only [twoLoopShift, twoLoopTopYukawaShift, effBeta2WithYukawa, Fin.sum_univ_three]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, sub_zero]; ring

theorem totalTwoLoopWithYukawaShift_eq_eff (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref aG tG tS : ℝ) (a : Fin 3) :
    totalTwoLoopWithYukawaShift bSM bUV BSM BUV cSM cUV yt0Sq a3Ref aG tG tS a =
      totalTwoLoopShift bSM bUV (effBeta2WithYukawa BSM cSM yt0Sq a3Ref)
        (effBeta2WithYukawa BUV cUV yt0Sq a3Ref) aG tG tS a := by
  simp only [totalTwoLoopWithYukawaShift, totalTwoLoopShift, totalTwoLoopYukawaShift]
  linarith [twoLoopShift_add_yukawa bUV BUV cUV yt0Sq a3Ref (fun _ => aG) (tG - tS) a,
    twoLoopShift_add_yukawa bSM BSM cSM yt0Sq a3Ref (fun j => aG + bUV j * (tG - tS)) tS a]

theorem gutTwoLoopWithYukawaTested_eq_floating (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ) :
    gutTwoLoopWithYukawaTested bSM bUV BSM BUV cSM cUV yt0Sq a3Ref =
      gutTwoLoopTested bSM bUV (effBeta2WithYukawa BSM cSM yt0Sq a3Ref)
        (effBeta2WithYukawa BUV cUV yt0Sq a3Ref) := by
  funext x a; simp only [gutTwoLoopWithYukawaTested, gutTwoLoopTested_apply]
  have h := totalTwoLoopWithYukawaShift_eq_eff bSM bUV BSM BUV cSM cUV yt0Sq a3Ref (x 0) (x 1) (x 2) a
  simp only [totalTwoLoopWithYukawaShift] at h; linarith

theorem gutTwoLoopWithYukawaMap_eq_floating (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ) :
    gutTwoLoopWithYukawaMap bSM bUV BSM BUV cSM cUV yt0Sq a3Ref =
      gutTwoLoopFloatingMap bSM bUV (effBeta2WithYukawa BSM cSM yt0Sq a3Ref)
        (effBeta2WithYukawa BUV cUV yt0Sq a3Ref) := by
  funext x i
  have h := congrFun (gutTwoLoopWithYukawaTested_eq_floating bSM bUV BSM BUV cSM cUV yt0Sq a3Ref) x
  fin_cases i <;> simp [gutTwoLoopWithYukawaMap, gutTwoLoopFloatingMap, h]

theorem gutTwoLoopWithYukawaTested_apply (bSM bUV : Fin 3 → ℝ) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    gutTwoLoopWithYukawaTested bSM bUV BSM BUV cSM cUV yt0Sq a3Ref x a =
      x 0 + bUV a * (x 1 - x 2) + bSM a * x 2 +
        totalTwoLoopWithYukawaShift bSM bUV BSM BUV cSM cUV yt0Sq a3Ref (x 0) (x 1) (x 2) a := by
  simp only [gutTwoLoopWithYukawaTested, gutTwoLoopTested_apply, totalTwoLoopWithYukawaShift]; ring

theorem gutTwoLoopWithYukawaMap_differentiableOn (bSM bUV : Fin 3 → ℝ)
    (BSM BUV : Fin 3 → Fin 3 → ℝ) (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref tFloor tP aGMin : ℝ) :
    DifferentiableOn ℝ (gutTwoLoopWithYukawaMap bSM bUV BSM BUV cSM cUV yt0Sq a3Ref)
      (FloatingTwoLoopDomain bSM bUV tFloor tP aGMin) := by
  rw [gutTwoLoopWithYukawaMap_eq_floating]; exact gutTwoLoopFloatingMap_differentiableOn bSM bUV _ _ tFloor tP aGMin
theorem gutTwoLoopWithYukawa_exact_counts_of_jacobian (bSM bUV : Fin 3 → ℝ)
    (BSM BUV : Fin 3 → Fin 3 → ℝ) (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ)
    {tFloor tP aGMin : ℝ} {D : Set (Fin 3 → ℝ)}
    (hD : D ⊆ FloatingTwoLoopDomain bSM bUV tFloor tP aGMin) {x₀ : Fin 3 → ℝ} (hx₀ : D ∈ 𝓝 x₀)
    (hdet : (gutTwoLoopTestedJacobian bSM bUV (effBeta2WithYukawa BSM cSM yt0Sq a3Ref)
      (effBeta2WithYukawa BUV cUV yt0Sq a3Ref) x₀).det ≠ 0) :
    let f := gutTwoLoopWithYukawaMap bSM bUV BSM BUV cSM cUV yt0Sq a3Ref
    testedParamsOn 3 2 f D = 3 ∧ testedPredictionsOn 3 2 f D = 0 ∧ paramsOn f D = 3 ∧
      futurePredictionsOn 3 2 f D = 2 ∧ predictionsOn f D = 2 ∧ volume (f '' D) = 0 := by
  dsimp only; rw [gutTwoLoopWithYukawaMap_eq_floating]; exact gutTwoLoopFloating_exact_counts_of_jacobian bSM bUV _ _ hD hx₀ hdet

/-! #### Rational Interval Arithmetic for Certified `3 × 3` Jacobian Nonvanishing -/

private def ivMem (I : ℚ × ℚ) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)
private def ivAdd (I J : ℚ × ℚ) : ℚ × ℚ := (I.1 + J.1, I.2 + J.2)
private def ivSub (I J : ℚ × ℚ) : ℚ × ℚ := (I.1 - J.2, I.2 - J.1)
private def ivScale (q : ℚ) (I : ℚ × ℚ) : ℚ × ℚ := if 0 ≤ q then (q * I.1, q * I.2) else (q * I.2, q * I.1)
private def ivMul (I J : ℚ × ℚ) : ℚ × ℚ :=
  (qMin (qMin (I.1 * J.1) (I.1 * J.2)) (qMin (I.2 * J.1) (I.2 * J.2)),
   qMax (qMax (I.1 * J.1) (I.1 * J.2)) (qMax (I.2 * J.1) (I.2 * J.2)))

private lemma ivMem_add {I J : ℚ × ℚ} {x y : ℝ} (hx : ivMem I x) (hy : ivMem J y) : ivMem (ivAdd I J) (x + y) := by
  simp only [ivMem, ivAdd, Rat.cast_add]; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
private lemma ivMem_sub {I J : ℚ × ℚ} {x y : ℝ} (hx : ivMem I x) (hy : ivMem J y) : ivMem (ivSub I J) (x - y) := by
  simp only [ivMem, ivSub, Rat.cast_sub]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
private lemma ivMem_scale (q : ℚ) {I : ℚ × ℚ} {x : ℝ} (hx : ivMem I x) : ivMem (ivScale q I) ((q : ℝ) * x) := by
  by_cases hq : 0 ≤ q
  · simp only [ivMem, ivScale, hq, ↓reduceIte, Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 (by exact_mod_cast hq), mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast hq)⟩
  · simp only [ivMem, ivScale, hq, ↓reduceIte, Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 (by exact_mod_cast (le_of_not_ge hq)),
      mul_le_mul_of_nonpos_left hx.1 (by exact_mod_cast (le_of_not_ge hq))⟩
private lemma ivMem_mul {I J : ℚ × ℚ} {x y : ℝ} (hx : ivMem I x) (hy : ivMem J y) : ivMem (ivMul I J) (x * y) := by
  have h1 : ∀ z : ℝ, min (z * (J.1 : ℝ)) (z * (J.2 : ℝ)) ≤ z * y ∧ z * y ≤ max (z * (J.1 : ℝ)) (z * (J.2 : ℝ)) := fun z => by
    rcases le_total 0 z with hz | hz
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hy.1 hz), le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hz)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hy.2 hz), le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hz)⟩
  have h2 : min ((I.1 : ℝ) * y) ((I.2 : ℝ) * y) ≤ x * y ∧ x * y ≤ max ((I.1 : ℝ) * y) ((I.2 : ℝ) * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy0), le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy0)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy0), le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy0)⟩
  simp only [ivMem, ivMul, qMin_eq_min, qMax_eq_max, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨(min_le_min (h1 _).1 (h1 _).1).trans h2.1, h2.2.trans (max_le_max (h1 _).2 (h1 _).2)⟩

def gutTwoLoopYukJacRat2 (bSM bUV cSM cUV : Fin 3 → ℚ) (yt0Sq a3Ref aG tG tS : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  let a3S := aG + bUV 2 * (tG - tS); let a3MZ := a3S + bSM 2 * tS; let fac := yt0Sq * a3Ref
  Matrix.of fun a k => match k with
    | ⟨0, _⟩ => (-cUV a * fac) * (-(tG - tS) / (aG * a3S)) + (-cSM a * fac) * (-tS / (a3S * a3MZ))
    | ⟨1, _⟩ => (-cUV a * fac) * (1 / a3S) + (-cSM a * fac) * (-tS * bUV 2 / (a3S * a3MZ))
    | ⟨2, _⟩ => (-cUV a * fac) * (-(1 / a3S)) + (-cSM a * fac) * ((tS * bUV 2 + a3S) / (a3S * a3MZ))

def yukawaJacDetIv (bSM bUV : Fin 3 → ℚ) (BSM BUV : Matrix (Fin 3) (Fin 3) ℚ)
    (cSM cUV : Fin 3 → ℚ) (yt0Sq a3Ref aG tG tS : ℚ) : ℚ × ℚ :=
  let J0 := gutTwoLoopJacRat0 bSM bUV; let J1 := gutTwoLoopJacRat1 bSM bUV BSM BUV aG tG tS
  let J2 := gutTwoLoopYukJacRat2 bSM bUV cSM cUV yt0Sq a3Ref aG tG tS
  let M : Fin 3 → Fin 3 → ℚ × ℚ := fun a k =>
    ivAdd (J0 a k, J0 a k) (ivAdd (ivScale (J1 a k) (795 / 10000, 796 / 10000))
      (ivScale (J2 a k) ((795 / 10000) ^ 2, (796 / 10000) ^ 2)))
  ivAdd (ivSub (ivMul (M 0 0) (ivSub (ivMul (M 1 1) (M 2 2)) (ivMul (M 1 2) (M 2 1))))
      (ivMul (M 0 1) (ivSub (ivMul (M 1 0) (M 2 2)) (ivMul (M 1 2) (M 2 0)))))
    (ivMul (M 0 2) (ivSub (ivMul (M 1 0) (M 2 1)) (ivMul (M 1 1) (M 2 0))))

theorem gutTwoLoopWithYukawa_det_ne_zero (bSM bUV : Fin 3 → ℚ) (BSM BUV : Matrix (Fin 3) (Fin 3) ℚ)
    (cSM cUV : Fin 3 → ℚ) (yt0Sq a3Ref aG tG tS : ℚ)
    (hneg : (yukawaJacDetIv bSM bUV BSM BUV cSM cUV yt0Sq a3Ref aG tG tS).2 < 0) :
    (gutTwoLoopTestedJacobian (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ))
      (effBeta2WithYukawa (matToReal BSM) (fun j => (cSM j : ℝ)) (yt0Sq : ℝ) (a3Ref : ℝ))
      (effBeta2WithYukawa (matToReal BUV) (fun j => (cUV j : ℝ)) (yt0Sq : ℝ) (a3Ref : ℝ))
      ![(aG : ℝ), (tG : ℝ), (tS : ℝ)]).det ≠ 0 := by
  set J := gutTwoLoopTestedJacobian (fun j => (bSM j : ℝ)) (fun j => (bUV j : ℝ))
    (effBeta2WithYukawa (matToReal BSM) (fun j => (cSM j : ℝ)) (yt0Sq : ℝ) (a3Ref : ℝ))
    (effBeta2WithYukawa (matToReal BUV) (fun j => (cUV j : ℝ)) (yt0Sq : ℝ) (a3Ref : ℝ)) ![(aG : ℝ), (tG : ℝ), (tS : ℝ)]
  set J0 := gutTwoLoopJacRat0 bSM bUV; set J1 := gutTwoLoopJacRat1 bSM bUV BSM BUV aG tG tS
  set J2 := gutTwoLoopYukJacRat2 bSM bUV cSM cUV yt0Sq a3Ref aG tG tS; set ε : ℝ := 1 / (4 * Real.pi)
  have hpiLo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hε : ivMem (795 / 10000, 796 / 10000) ε := by
    simp only [ivMem, ε]; push_cast
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith), (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hε2 : ivMem ((795 / 10000) ^ 2, (796 / 10000) ^ 2) (ε ^ 2) := by
    have ⟨h1, h2⟩ := hε; simp only [ivMem]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have hM : ∀ a k : Fin 3, ivMem (ivAdd (J0 a k, J0 a k) (ivAdd (ivScale (J1 a k) (795 / 10000, 796 / 10000))
      (ivScale (J2 a k) ((795 / 10000) ^ 2, (796 / 10000) ^ 2)))) (J a k) := fun a k => by
    have he : J a k = (J0 a k : ℝ) + ((J1 a k : ℝ) * ε + (J2 a k : ℝ) * ε ^ 2) := by
      fin_cases k <;> (simp only [J, J0, J1, J2, ε, gutTwoLoopTestedJacobian, gutTwoLoopJacRat0,
        gutTwoLoopJacRat1, gutTwoLoopYukJacRat2, effBeta2WithYukawa, matToReal, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, sub_zero]; push_cast; ring)
    rw [he]; exact ivMem_add ⟨le_rfl, le_rfl⟩ (ivMem_add (ivMem_scale _ hε) (ivMem_scale _ hε2))
  have hdet_mem : ivMem (yukawaJacDetIv bSM bUV BSM BUV cSM cUV yt0Sq a3Ref aG tG tS) J.det := by
    rw [show J.det = J 0 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) - J 0 1 * (J 1 0 * J 2 2 - J 1 2 * J 2 0) +
      J 0 2 * (J 1 0 * J 2 1 - J 1 1 * J 2 0) by rw [Matrix.det_fin_three]; ring]
    exact ivMem_add (ivMem_sub (ivMem_mul (hM 0 0) (ivMem_sub (ivMem_mul (hM 1 1) (hM 2 2)) (ivMem_mul (hM 1 2) (hM 2 1))))
        (ivMem_mul (hM 0 1) (ivMem_sub (ivMem_mul (hM 1 0) (hM 2 2)) (ivMem_mul (hM 1 2) (hM 2 0)))))
      (ivMem_mul (hM 0 2) (ivMem_sub (ivMem_mul (hM 1 0) (hM 2 1)) (ivMem_mul (hM 1 1) (hM 2 0))))
  exact ne_of_lt (lt_of_le_of_lt hdet_mem.2 (by exact_mod_cast hneg))

def smBeta1Vec : Fin 3 → ℚ := ![41 / 10, -(19 / 6), -7]
def mssmBeta1Vec : Fin 3 → ℚ := ![33 / 5, 1, -3]
def splitSusyBeta1Vec : Fin 3 → ℚ := ![9 / 2, -(7 / 6), -5]
private abbrev bCast (v : Fin 3 → ℚ) : Fin 3 → ℝ := fun j => (v j : ℝ)

noncomputable def mssmWithYukawaMap : (Fin 3 → ℝ) → Obs (3 + 2) :=
  gutTwoLoopWithYukawaMap (bCast smBeta1Vec) (bCast mssmBeta1Vec) (matToReal smBeta2Matrix)
    (matToReal mssmSusyBeta2Matrix) (bCast smTopYukawaCoeffs) (bCast mssmTopYukawaCoeffs)
    (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ)

noncomputable def splitSusyWithYukawaMap : (Fin 3 → ℝ) → Obs (3 + 2) :=
  gutTwoLoopWithYukawaMap (bCast smBeta1Vec) (bCast splitSusyBeta1Vec) (matToReal smBeta2Matrix)
    (matToReal splitSusyBeta2Matrix) (bCast smTopYukawaCoeffs) (bCast smTopYukawaCoeffs)
    (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ)

private theorem twoLoopWithYukawa_exact_counts_of_rat
    {bSM bUV : Fin 3 → ℚ} {BSM BUV : Matrix (Fin 3) (Fin 3) ℚ} {cSM cUV : Fin 3 → ℚ} {aG tG tS : ℚ}
    (h0 : 0 < aG) (haG : 1 < aG) (htF : lhc2TeVFloor < tS) (htSG : tS < tG) (htP : 5 < tG)
    (haS : ∀ j, 0 < aG + bUV j * (tG - tS)) (haMZ : ∀ j, 0 < aG + bUV j * (tG - tS) + bSM j * tS)
    (hneg : (yukawaJacDetIv bSM bUV BSM BUV cSM cUV pdg2024TopYukawaSq pdg2024Alpha3Inv aG tG tS).2 < 0) :
    let D := FloatingTwoLoopDomain (bCast bSM) (bCast bUV) (lhc2TeVFloor : ℝ) 5 1
    let f := gutTwoLoopWithYukawaMap (bCast bSM) (bCast bUV) (matToReal BSM) (matToReal BUV)
      (bCast cSM) (bCast cUV) (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ)
    testedParamsOn 3 2 f D = 3 ∧ testedPredictionsOn 3 2 f D = 0 ∧ paramsOn f D = 3 ∧
      futurePredictionsOn 3 2 f D = 2 ∧ predictionsOn f D = 2 ∧ volume (f '' D) = 0 :=
  gutTwoLoopWithYukawa_exact_counts_of_jacobian _ _ _ _ _ _ _ _ subset_rfl
    (floatingTwoLoopDomain_mem_nhds (x₀ := ![(aG : ℝ), (tG : ℝ), (tS : ℝ)]) (by dsimp; exact_mod_cast h0)
      (by dsimp; exact_mod_cast haG) (by dsimp; exact_mod_cast htF) (by dsimp; exact_mod_cast htSG)
      (by dsimp; exact_mod_cast htP) (fun j => by dsimp; exact_mod_cast haS j) (fun j => by dsimp; exact_mod_cast haMZ j))
    (gutTwoLoopWithYukawa_det_ne_zero bSM bUV BSM BUV cSM cUV _ _ aG tG tS hneg)

/-- Unconditional output-side counts (`paramsOn = 3`, `testedParamsOn = 3`, `testedPredictionsOn = 0`,
`futurePredictionsOn = 2`, `volume = 0` on `Obs 5`) for 2-loop + top-Yukawa MSSM and Split-SUSY. -/
theorem mssm_and_splitSusy_twoLoopWithYukawa_exact_counts :
    let DM := FloatingTwoLoopDomain (bCast smBeta1Vec) (bCast mssmBeta1Vec) (lhc2TeVFloor : ℝ) 5 1
    let DS := FloatingTwoLoopDomain (bCast smBeta1Vec) (bCast splitSusyBeta1Vec) (lhc2TeVFloor : ℝ) 5 1
    (testedParamsOn 3 2 mssmWithYukawaMap DM = 3 ∧ testedPredictionsOn 3 2 mssmWithYukawaMap DM = 0 ∧
     paramsOn mssmWithYukawaMap DM = 3 ∧ futurePredictionsOn 3 2 mssmWithYukawaMap DM = 2 ∧
     predictionsOn mssmWithYukawaMap DM = 2 ∧ volume (mssmWithYukawaMap '' DM) = 0) ∧
    (testedParamsOn 3 2 splitSusyWithYukawaMap DS = 3 ∧ testedPredictionsOn 3 2 splitSusyWithYukawaMap DS = 0 ∧
     paramsOn splitSusyWithYukawaMap DS = 3 ∧ futurePredictionsOn 3 2 splitSusyWithYukawaMap DS = 2 ∧
     predictionsOn splitSusyWithYukawaMap DS = 2 ∧ volume (splitSusyWithYukawaMap '' DS) = 0) :=
  ⟨twoLoopWithYukawa_exact_counts_of_rat (bSM := smBeta1Vec) (bUV := mssmBeta1Vec) (BSM := smBeta2Matrix)
     (BUV := mssmSusyBeta2Matrix) (cSM := smTopYukawaCoeffs) (cUV := mssmTopYukawaCoeffs) (aG := 26) (tG := 52 / 10) (tS := 6 / 10)
     (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
     (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) (by decide +kernel),
   twoLoopWithYukawa_exact_counts_of_rat (bSM := smBeta1Vec) (bUV := splitSusyBeta1Vec) (BSM := smBeta2Matrix)
     (BUV := splitSusyBeta2Matrix) (cSM := smTopYukawaCoeffs) (cUV := smTopYukawaCoeffs) (aG := 36) (tG := 52 / 10) (tS := 6 / 10)
     (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
     (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) (by decide +kernel)⟩

/-! ### 3. Certified Rational Enclosures for Top-Yukawa & Total 2-Loop Shifts -/

def yukShiftLoRat (c : Fin 3 → ℚ) (yt0Sq a3Ref b3 aHi3 dt : ℚ) (a : Fin 3) : ℚ :=
  -(c a * yt0Sq * a3Ref / (16 * (31415 / 10000 : ℚ) ^ 2)) * segLogHiRat aHi3 b3 dt
def yukShiftHiRat (c : Fin 3 → ℚ) (yt0Sq a3Ref b3 aHi3 dt : ℚ) (a : Fin 3) : ℚ :=
  -(c a * yt0Sq * a3Ref / (16 * (31416 / 10000 : ℚ) ^ 2)) * segLogLoRat aHi3 b3 dt

theorem twoLoopTopYukawaShift_mem_ratBounds {c : Fin 3 → ℚ} {yt0Sq a3Ref b3 aHi3 dt : ℚ}
    (hc : ∀ a, 0 ≤ c a) (hyt : 0 ≤ yt0Sq) (ha3 : 0 ≤ a3Ref)
    (ha : 0 < aHi3) (hlo : 0 < aHi3 + b3 * dt) (hnn : 0 ≤ segLogLoRat aHi3 b3 dt) (a : Fin 3) :
    (yukShiftLoRat c yt0Sq a3Ref b3 aHi3 dt a : ℝ) ≤
        twoLoopTopYukawaShift (bCast c) (yt0Sq : ℝ) (a3Ref : ℝ) (b3 : ℝ) (aHi3 : ℝ) (dt : ℝ) a ∧
      twoLoopTopYukawaShift (bCast c) (yt0Sq : ℝ) (a3Ref : ℝ) (b3 : ℝ) (aHi3 : ℝ) (dt : ℝ) a ≤
        (yukShiftHiRat c yt0Sq a3Ref b3 aHi3 dt a : ℝ) := by
  have hpiLo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have ⟨hsl, hsh⟩ := segLog_rat_bounds ha hlo
  have hnnR : (0 : ℝ) ≤ (segLogLoRat aHi3 b3 dt : ℝ) := by exact_mod_cast hnn
  have hnum : (0 : ℝ) ≤ (c a : ℝ) * (yt0Sq : ℝ) * (a3Ref : ℝ) := mul_nonneg (mul_nonneg (by exact_mod_cast hc a) (by exact_mod_cast hyt)) (by exact_mod_cast ha3)
  have hp_lo := mul_le_mul (div_le_div_of_nonneg_left hnum (by positivity) (show 16 * Real.pi ^ 2 ≤ 16 * (31416 / 10000 : ℝ) ^ 2 by nlinarith)) hsl hnnR (by positivity)
  have hp_hi := mul_le_mul (div_le_div_of_nonneg_left hnum (by positivity) (show 16 * (31415 / 10000 : ℝ) ^ 2 ≤ 16 * Real.pi ^ 2 by nlinarith)) hsh (hnnR.trans hsl) (by positivity)
  unfold yukShiftLoRat yukShiftHiRat twoLoopTopYukawaShift bCast; push_cast; exact ⟨by linarith, by linarith⟩

private lemma totalTwoLoopWithYukawaShift_abs_le {bSM bUV : Fin 3 → ℚ}
    {BSM BUV : Matrix (Fin 3) (Fin 3) ℚ} {cSM cUV : Fin 3 → ℚ} {aG tG tS : ℚ}
    (hcSM : ∀ a, 0 ≤ cSM a) (hcUV : ∀ a, 0 ≤ cUV a) (haG : 0 < aG)
    (haS : ∀ j, 0 < aG + bUV j * (tG - tS)) (haMZ : ∀ j, 0 < aG + bUV j * (tG - tS) + bSM j * tS)
    (hnnUV : ∀ j, 0 ≤ segLogLoRat aG (bUV j) (tG - tS))
    (hnnSM : ∀ j, 0 ≤ segLogLoRat (aG + bUV j * (tG - tS)) (bSM j) tS) (a : Fin 3) (yc ye tc te : ℚ)
    (hylo : yc - ye ≤ yukShiftLoRat cUV pdg2024TopYukawaSq pdg2024Alpha3Inv (bUV 2) aG (tG - tS) a +
      yukShiftLoRat cSM pdg2024TopYukawaSq pdg2024Alpha3Inv (bSM 2) (aG + bUV 2 * (tG - tS)) tS a)
    (hyhi : yukShiftHiRat cUV pdg2024TopYukawaSq pdg2024Alpha3Inv (bUV 2) aG (tG - tS) a +
      yukShiftHiRat cSM pdg2024TopYukawaSq pdg2024Alpha3Inv (bSM 2) (aG + bUV 2 * (tG - tS)) tS a ≤ yc + ye)
    (htlo : tc - te ≤ twoLoopShiftLoRat bUV BUV (fun _ => aG) (tG - tS) a +
      twoLoopShiftLoRat bSM BSM (fun j => aG + bUV j * (tG - tS)) tS a +
      yukShiftLoRat cUV pdg2024TopYukawaSq pdg2024Alpha3Inv (bUV 2) aG (tG - tS) a +
      yukShiftLoRat cSM pdg2024TopYukawaSq pdg2024Alpha3Inv (bSM 2) (aG + bUV 2 * (tG - tS)) tS a)
    (hthi : twoLoopShiftHiRat bUV BUV (fun _ => aG) (tG - tS) a +
      twoLoopShiftHiRat bSM BSM (fun j => aG + bUV j * (tG - tS)) tS a +
      yukShiftHiRat cUV pdg2024TopYukawaSq pdg2024Alpha3Inv (bUV 2) aG (tG - tS) a +
      yukShiftHiRat cSM pdg2024TopYukawaSq pdg2024Alpha3Inv (bSM 2) (aG + bUV 2 * (tG - tS)) tS a ≤ tc + te) :
    |totalTwoLoopYukawaShift (bSM 2 : ℝ) (bUV 2 : ℝ) (bCast cSM) (bCast cUV)
      (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) (aG : ℝ) (tG : ℝ) (tS : ℝ) a - (yc : ℝ)| ≤ (ye : ℝ) ∧
    |totalTwoLoopWithYukawaShift (bCast bSM) (bCast bUV) (matToReal BSM) (matToReal BUV) (bCast cSM)
      (bCast cUV) (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) (aG : ℝ) (tG : ℝ) (tS : ℝ) a - (tc : ℝ)| ≤ (te : ℝ) := by
  have hy1 := twoLoopTopYukawaShift_mem_ratBounds hcUV (by decide +kernel : (0 : ℚ) ≤ pdg2024TopYukawaSq)
    (by decide +kernel : (0 : ℚ) ≤ pdg2024Alpha3Inv) haG (haS 2) (hnnUV 2) a
  have hy2 := twoLoopTopYukawaShift_mem_ratBounds hcSM (by decide +kernel : (0 : ℚ) ≤ pdg2024TopYukawaSq)
    (by decide +kernel : (0 : ℚ) ≤ pdg2024Alpha3Inv) (haS 2) (haMZ 2) (hnnSM 2) a
  have hg1 := twoLoopShift_mem_ratBounds (b := bUV) (B := BUV) (aHi := fun _ => aG) (dt := tG - tS) (fun _ => haG) haS hnnUV a
  have hg2 := twoLoopShift_mem_ratBounds (b := bSM) (B := BSM) (aHi := fun j => aG + bUV j * (tG - tS)) (dt := tS) haS haMZ hnnSM a
  have hyl := (Rat.cast_le (K := ℝ)).mpr hylo; have hyh := (Rat.cast_le (K := ℝ)).mpr hyhi
  have htl := (Rat.cast_le (K := ℝ)).mpr htlo; have hth := (Rat.cast_le (K := ℝ)).mpr hthi
  simp only [Rat.cast_sub, Rat.cast_add] at hyl hyh htl hth
  rw [show ((tG - tS : ℚ) : ℝ) = (tG : ℝ) - (tS : ℝ) by push_cast; rfl] at hy1 hg1
  rw [show ((aG + bUV 2 * (tG - tS) : ℚ) : ℝ) = (aG : ℝ) + (bUV 2 : ℝ) * ((tG : ℝ) - (tS : ℝ)) by push_cast; rfl] at hy2
  rw [show (fun j => ((aG + bUV j * (tG - tS) : ℚ) : ℝ)) = fun j => (aG : ℝ) + (bUV j : ℝ) * ((tG : ℝ) - (tS : ℝ)) by funext j; push_cast; rfl] at hg2
  unfold totalTwoLoopWithYukawaShift totalTwoLoopShift totalTwoLoopYukawaShift
  exact ⟨abs_le.mpr ⟨by linarith [hy1.1, hy2.1], by linarith [hy1.2, hy2.2]⟩,
    abs_le.mpr ⟨by linarith [hg1.1, hg2.1, hy1.1, hy2.1], by linarith [hg1.2, hg2.2, hy1.2, hy2.2]⟩⟩

/-! ### 4. Pre-Registered Cited 1-Loop Threshold Error & Primary `α = 0.05` Verdicts -/

/-- **Pre-registered primary 1-loop threshold-matching error (`citedOneLoopThresholdErr`):**
1-loop `O(2)` mass-splitting threshold `|Δb_a| · ln(2)/(2π)` (`11/100 ≈ ln(2)/(2π)`) with a `1/10`
GUT-scale matching floor (Langacker & Polonsky 1993 *Phys. Rev. D* **47**, 4028; Giudice &
Romanino 2004 *Nucl. Phys. B* **699**, 65). Fixed prior to evaluating any model verdict. -/
def citedOneLoopThresholdErr (bSM bUV : Fin 3 → ℚ) (a : Fin 3) : ℚ :=
  qMax (1 / 10) (|bUV a - bSM a| * (11 / 100))
def citedOneLoopThresholdErrTriple (bSM bUV : Fin 3 → ℚ) : ℚ × ℚ × ℚ :=
  (citedOneLoopThresholdErr bSM bUV 0, citedOneLoopThresholdErr bSM bUV 1, citedOneLoopThresholdErr bSM bUV 2)
lemma citedOneLoopThresholdErr_nonneg (bSM bUV : Fin 3 → ℚ) :
    ∀ i, 0 ≤ tripleToFin3 (citedOneLoopThresholdErrTriple bSM bUV) i := fun i => by
  have hge : ∀ a, (0 : ℚ) ≤ citedOneLoopThresholdErr bSM bUV a := fun a => by
    unfold citedOneLoopThresholdErr qMax; split_ifs with h
    · exact le_trans (by norm_num) h
    · norm_num
  fin_cases i <;> exact hge _
theorem citedOneLoopThresholdErr_eval :
    citedOneLoopThresholdErrTriple smBeta1Vec mssmBeta1Vec = (11 / 40, 11 / 24, 11 / 25) ∧
      citedOneLoopThresholdErrTriple smBeta1Vec splitSusyBeta1Vec = (1 / 10, 11 / 50, 11 / 50) := by decide +kernel

private lemma twoLoopWithYukawa_witness_chi2 {bSM bUV : Fin 3 → ℚ}
    {BSM BUV : Fin 3 → Fin 3 → ℝ} {cSM cUV : Fin 3 → ℝ} {sigmaTh : ℚ × ℚ × ℚ}
    (hth : ∀ i, 0 ≤ tripleToFin3 sigmaTh i) {aG tG tS τSq ub : ℚ} {d e b : Fin 3 → ℚ}
    (h0 : 0 < aG) (haG : 1 ≤ aG) (htF : lhc2TeVFloor ≤ tS) (htSG : tS ≤ tG) (htP : 5 ≤ tG)
    (haS : ∀ j, 0 < aG + bUV j * (tG - tS)) (haMZ : ∀ j, 0 < aG + bUV j * (tG - tS) + bSM j * tS)
    (hd : ∀ i, |totalTwoLoopWithYukawaShift (bCast bSM) (bCast bUV) BSM BUV cSM cUV
      (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) (aG : ℝ) (tG : ℝ) (tS : ℝ) i - (d i : ℝ)| ≤ (e i : ℝ))
    (hgap : ∀ i, |aG + bUV i * (tG - tS) + bSM i * tS + d i - pdg2024GaugeTwoLoopRatMeas.mean i| + e i ≤ b i)
    (hub : ∑ i : Fin 3, (b i) ^ 2 / (pdg2024GaugeTwoLoopRatMeas.sigma i ^ 2 + tripleToFin3 sigmaTh i ^ 2) ≤ ub)
    (hτ : 0 ≤ τSq) (hubτ : ub ≤ τSq) :
    ∃ x ∈ FloatingTwoLoopDomain (bCast bSM) (bCast bUV) (lhc2TeVFloor : ℝ) 5 1,
      let y := testedProj 3 2 (gutTwoLoopWithYukawaMap (bCast bSM) (bCast bUV) BSM BUV cSM cUV
        (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) x)
      let M := ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas sigmaTh hth
      chi2 M y ≤ (ub : ℝ) ∧ y ∈ chi2Ellipsoid M (Real.sqrt (τSq : ℝ)) := by
  let x₀ : Fin 3 → ℝ := ![(aG : ℝ), (tG : ℝ), (tS : ℝ)]
  have hxDom : x₀ ∈ FloatingTwoLoopDomain (bCast bSM) (bCast bUV) (lhc2TeVFloor : ℝ) 5 1 := by
    simp only [FloatingTwoLoopDomain, Set.mem_ofPred_eq, x₀, bCast, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by exact_mod_cast h0, by exact_mod_cast haG, by exact_mod_cast htF, by exact_mod_cast htSG,
      by exact_mod_cast htP, fun j => by exact_mod_cast haS j, fun j => by exact_mod_cast haMZ j⟩
  set y := testedProj 3 2 (gutTwoLoopWithYukawaMap (bCast bSM) (bCast bUV) BSM BUV cSM cUV
    (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) x₀)
  have hchi : chi2 (ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas sigmaTh hth) y ≤ (ub : ℝ) := by
    rw [ratMeasWithTheoryErr, chi2_withTheoryError]
    have hubR : ∑ i : Fin 3, ((b i : ℝ) ^ 2 / ((pdg2024GaugeTwoLoopRatMeas.sigma i : ℝ) ^ 2 + (tripleToFin3 sigmaTh i : ℝ) ^ 2)) ≤ (ub : ℝ) := by exact_mod_cast hub
    refine (Finset.sum_le_sum fun i _ => ?_).trans hubR
    have hgiR : |(aG : ℝ) + (bUV i : ℝ) * ((tG : ℝ) - (tS : ℝ)) + (bSM i : ℝ) * (tS : ℝ) + (d i : ℝ) -
        (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)| + (e i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hgap i
    have hyt : y i - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ) =
        ((aG : ℝ) + (bUV i : ℝ) * ((tG : ℝ) - (tS : ℝ)) + (bSM i : ℝ) * (tS : ℝ) + (d i : ℝ) - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)) +
        (totalTwoLoopWithYukawaShift (bCast bSM) (bCast bUV) BSM BUV cSM cUV (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) (aG : ℝ) (tG : ℝ) (tS : ℝ) i - (d i : ℝ)) := by
      have hp : y i = gutTwoLoopWithYukawaTested (bCast bSM) (bCast bUV) BSM BUV cSM cUV (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) x₀ i := by fin_cases i <;> rfl
      rw [hp, gutTwoLoopWithYukawaTested_apply]; simp only [x₀, bCast, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have habs : |y i - (pdg2024GaugeTwoLoopRatMeas.mean i : ℝ)| ≤ (b i : ℝ) := by rw [hyt]; exact (abs_add_le _ _).trans (by linarith [hd i])
    exact div_le_div_of_nonneg_right (by rw [← sq_abs (y i - _)]; exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _)]; exact habs.trans (le_abs_self _))) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨x₀, hxDom, hchi, ?_⟩
  show chi2 _ y ≤ (Real.sqrt (τSq : ℝ)) ^ 2; rw [Real.sq_sqrt (by exact_mod_cast hτ)]; exact hchi.trans (by exact_mod_cast hubτ)

/-- `Set.Disjoint` falsification corollary directly on `gutTwoLoopWithYukawaTested`. -/
theorem twoLoopWithYukawa_chi2_disjoint_of_upper_lt_floor {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (BSM BUV : Fin 3 → Fin 3 → ℝ)
    (cSM cUV : Fin 3 → ℝ) (yt0Sq a3Ref : ℝ) (D : RatMeasurement 3)
    (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (hth : ∀ i, 0 ≤ tripleToFin3 sigmaResidualTh i)
    {τSq rS rG : ℚ} (hτSq : 0 ≤ τSq) (hrS : 0 ≤ rS) (hrG : 0 ≤ rG)
    (hcertS : τSq * chi2LinVar D sigmaResidualTh (floatingTSCoeffs bSM bUV) ≤ rS ^ 2)
    (hcertG : τSq * chi2LinVar D sigmaResidualTh (floatingTGCoeffs bSM bUV) ≤ rG ^ 2)
    (tFloor tP : ℚ) (hempty : let w := floatingChi2FutureWindow bSM bUV D delta2 err2 rS rG tFloor tP
      w.2.1 < w.1 ∨ w.2.2.2 < w.2.2.1) {S : Set (Fin 3 → ℝ)}
    (hS : ∀ x ∈ S, (tFloor : ℝ) ≤ x 2 ∧ x 2 ≤ x 1 ∧ (tP : ℝ) ≤ x 1 ∧
      let δ := totalTwoLoopWithYukawaShift (bCast (tripleToFin3 bSM)) (bCast (tripleToFin3 bUV))
        BSM BUV cSM cUV yt0Sq a3Ref (x 0) (x 1) (x 2)
      |δ 0 - (delta2.1 : ℝ)| ≤ (err2.1 : ℝ) ∧ |δ 1 - (delta2.2.1 : ℝ)| ≤ (err2.2.1 : ℝ) ∧ |δ 2 - (delta2.2.2 : ℝ)| ≤ (err2.2.2 : ℝ)) :
    Disjoint (gutTwoLoopWithYukawaTested (bCast (tripleToFin3 bSM)) (bCast (tripleToFin3 bUV)) BSM BUV cSM cUV yt0Sq a3Ref '' S)
      (chi2Ellipsoid (ratMeasWithTheoryErr D sigmaResidualTh hth) (Real.sqrt (τSq : ℝ))) := by
  rw [gutTwoLoopWithYukawaTested_eq_floating]
  refine twoLoop_chi2_disjoint_of_upper_lt_floor hdet _ _ D delta2 err2 sigmaResidualTh hth
    hτSq hrS hrG hcertS hcertG tFloor tP hempty fun x hx => ?_
  simpa only [← totalTwoLoopWithYukawaShift_eq_eff] using hS x hx

private abbrev dMSSM : ℚ × ℚ × ℚ := (476 / 1000, 813 / 1000, 269 / 1000)
private abbrev eMSSM : ℚ × ℚ × ℚ := (1 / 200, 1 / 200, 1 / 200)
private abbrev dSplit : ℚ × ℚ × ℚ := (246 / 1000, 660 / 1000, 322 / 1000)
private abbrev eSplit : ℚ × ℚ × ℚ := (1 / 100, 1 / 100, 1 / 100)
private abbrev thMSSM : ℚ × ℚ × ℚ := citedOneLoopThresholdErrTriple smBeta1Vec mssmBeta1Vec
private abbrev thSplit : ℚ × ℚ × ℚ := citedOneLoopThresholdErrTriple smBeta1Vec splitSusyBeta1Vec

/-- Certified rational enclosures of pure 2-loop top-Yukawa shifts and total 2-loop shifts:
- MSSM `(25.8, 5.16, 0.51)`: `δ_yuk = (-0.0756, -0.0860, -0.0600) ± 0.0005`, `δ_tot = (0.476, 0.813, 0.269) ± 0.005`.
- Split-SUSY `(35.5, 5.22, 0.49)`: `δ_yuk = (-0.0240, -0.0212, -0.0282) ± 0.0005`, `δ_tot = (0.246, 0.660, 0.322) ± 0.01`. -/
theorem mssm_and_splitSusy_topYukawa_shifts :
    let dyM := totalTwoLoopYukawaShift (-7 : ℝ) (-3 : ℝ) (bCast smTopYukawaCoeffs) (bCast mssmTopYukawaCoeffs)
      (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) ((258 / 10 : ℚ) : ℝ) ((516 / 100 : ℚ) : ℝ) ((51 / 100 : ℚ) : ℝ)
    let dtM := totalTwoLoopWithYukawaShift (bCast smBeta1Vec) (bCast mssmBeta1Vec) (matToReal smBeta2Matrix)
      (matToReal mssmSusyBeta2Matrix) (bCast smTopYukawaCoeffs) (bCast mssmTopYukawaCoeffs)
      (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) ((258 / 10 : ℚ) : ℝ) ((516 / 100 : ℚ) : ℝ) ((51 / 100 : ℚ) : ℝ)
    let dyS := totalTwoLoopYukawaShift (-7 : ℝ) (-5 : ℝ) (bCast smTopYukawaCoeffs) (bCast smTopYukawaCoeffs)
      (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) ((355 / 10 : ℚ) : ℝ) ((522 / 100 : ℚ) : ℝ) ((49 / 100 : ℚ) : ℝ)
    let dtS := totalTwoLoopWithYukawaShift (bCast smBeta1Vec) (bCast splitSusyBeta1Vec) (matToReal smBeta2Matrix)
      (matToReal splitSusyBeta2Matrix) (bCast smTopYukawaCoeffs) (bCast smTopYukawaCoeffs)
      (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) ((355 / 10 : ℚ) : ℝ) ((522 / 100 : ℚ) : ℝ) ((49 / 100 : ℚ) : ℝ)
    (|dyM 0 - ((-(756 / 10000) : ℚ) : ℝ)| ≤ ((5 / 10000 : ℚ) : ℝ) ∧ |dyM 1 - ((-(860 / 10000) : ℚ) : ℝ)| ≤ ((5 / 10000 : ℚ) : ℝ) ∧ |dyM 2 - ((-(600 / 10000) : ℚ) : ℝ)| ≤ ((5 / 10000 : ℚ) : ℝ)) ∧
    (|dtM 0 - ((476 / 1000 : ℚ) : ℝ)| ≤ ((1 / 200 : ℚ) : ℝ) ∧ |dtM 1 - ((813 / 1000 : ℚ) : ℝ)| ≤ ((1 / 200 : ℚ) : ℝ) ∧ |dtM 2 - ((269 / 1000 : ℚ) : ℝ)| ≤ ((1 / 200 : ℚ) : ℝ)) ∧
    (|dyS 0 - ((-(240 / 10000) : ℚ) : ℝ)| ≤ ((5 / 10000 : ℚ) : ℝ) ∧ |dyS 1 - ((-(212 / 10000) : ℚ) : ℝ)| ≤ ((5 / 10000 : ℚ) : ℝ) ∧ |dyS 2 - ((-(282 / 10000) : ℚ) : ℝ)| ≤ ((5 / 10000 : ℚ) : ℝ)) ∧
    (|dtS 0 - ((246 / 1000 : ℚ) : ℝ)| ≤ ((1 / 100 : ℚ) : ℝ) ∧ |dtS 1 - ((660 / 1000 : ℚ) : ℝ)| ≤ ((1 / 100 : ℚ) : ℝ) ∧ |dtS 2 - ((322 / 1000 : ℚ) : ℝ)| ≤ ((1 / 100 : ℚ) : ℝ)) := by
  dsimp only
  have hcSM : ∀ a, 0 ≤ smTopYukawaCoeffs a := fun a => by fin_cases a <;> decide +kernel
  have hcM : ∀ a, 0 ≤ mssmTopYukawaCoeffs a := fun a => by fin_cases a <;> decide +kernel
  have hM := fun a yc ye tc te h1 h2 h3 h4 => totalTwoLoopWithYukawaShift_abs_le (bSM := smBeta1Vec) (bUV := mssmBeta1Vec)
    (BSM := smBeta2Matrix) (BUV := mssmSusyBeta2Matrix) hcSM hcM (aG := 258 / 10) (tG := 516 / 100) (tS := 51 / 100)
    (by decide +kernel) (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) a yc ye tc te h1 h2 h3 h4
  have hS := fun a yc ye tc te h1 h2 h3 h4 => totalTwoLoopWithYukawaShift_abs_le (bSM := smBeta1Vec) (bUV := splitSusyBeta1Vec)
    (BSM := smBeta2Matrix) (BUV := splitSusyBeta2Matrix) hcSM hcSM (aG := 355 / 10) (tG := 522 / 100) (tS := 49 / 100)
    (by decide +kernel) (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
    (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel) a yc ye tc te h1 h2 h3 h4
  have m0 := hM 0 (-(756 / 10000)) (5 / 10000) (476 / 1000) (1 / 200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 := hM 1 (-(860 / 10000)) (5 / 10000) (813 / 1000) (1 / 200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m2 := hM 2 (-(600 / 10000)) (5 / 10000) (269 / 1000) (1 / 200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s0 := hS 0 (-(240 / 10000)) (5 / 10000) (246 / 1000) (1 / 100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s1 := hS 1 (-(212 / 10000)) (5 / 10000) (660 / 1000) (1 / 100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s2 := hS 2 (-(282 / 10000)) (5 / 10000) (322 / 1000) (1 / 100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨by simpa [smBeta1Vec, mssmBeta1Vec] using m0.1, by simpa [smBeta1Vec, mssmBeta1Vec] using m1.1, by simpa [smBeta1Vec, mssmBeta1Vec] using m2.1⟩, ⟨m0.2, m1.2, m2.2⟩,
    ⟨by simpa [smBeta1Vec, splitSusyBeta1Vec] using s0.1, by simpa [smBeta1Vec, splitSusyBeta1Vec] using s1.1, by simpa [smBeta1Vec, splitSusyBeta1Vec] using s2.1⟩, ⟨s0.2, s1.2, s2.2⟩⟩

private lemma chi2Win {bSM bUV : ℚ × ℚ × ℚ} (hdet : floatingThresholdDet bSM bUV ≠ 0) (D : RatMeasurement 3)
    (d e th : ℚ × ℚ × ℚ) (hth : ∀ i, 0 ≤ tripleToFin3 th i) {τSq rS rG tF tP sLo sHi gLo gHi : ℚ}
    (hτ : 0 ≤ τSq) (hrS : 0 ≤ rS) (hrG : 0 ≤ rG) (hS : τSq * chi2LinVar D th (floatingTSCoeffs bSM bUV) ≤ rS ^ 2)
    (hG : τSq * chi2LinVar D th (floatingTGCoeffs bSM bUV) ≤ rG ^ 2)
    (hw : floatingChi2FutureWindow bSM bUV D d e rS rG tF tP = (sLo, sHi, gLo, gHi)) {aG tG tS : ℝ} {δ : Fin 3 → ℝ}
    (hf : FitsFloatingTwoLoopChi2 bSM bUV D d e th hth τSq tF tP aG tG tS δ) :
    (sLo : ℝ) ≤ tS ∧ tS ≤ (sHi : ℝ) ∧ (gLo : ℝ) ≤ tG ∧ tG ≤ (gHi : ℝ) := by
  have hs := floating_chi2_future_window_sound hdet D d e th hth hτ hrS hrG hS hG tF tP hf; dsimp only at hs; rwa [hw] at hs

/-- **Single Pre-Registered Primary `α = 0.05` Verdict — 3D Joint 95% CL Ellipsoid (`χ² ≤ 7.81`,
2-Loop + Top-Yukawa + Cited `O(2)` Threshold Error):**
- **MSSM (`σ_th = (11/40, 11/24, 11/25)`):** survives cleanly (`t_S ∈ [49/100, 9193/3800]`
  `≈ [0.490, 2.419]`, `t_G ∈ [5, 1262951/228000] ≈ [5.000, 5.539]`, witness `(25.8, 5.16, 0.51)`
  with `χ² ≤ 1/10`).
- **Minimal Split-SUSY (`σ_th = (1/10, 11/50, 11/50)`):** survives only in a narrow `2.0–4.3 TeV`
  window (`t_S ∈ [49/100, 28231/46000] ≈ [0.490, 0.614]`, `t_G ∈ [59641/11500, 65051/11500]`
  `≈ [5.186, 5.657]`, witness `(35.5, 5.22, 0.49)` with `χ² ≤ 71/10 < 7.81`). -/
theorem twoLoopWithYukawa_primary_verdicts :
    let hthM := citedOneLoopThresholdErr_nonneg smBeta1Vec mssmBeta1Vec
    let hthS := citedOneLoopThresholdErr_nonneg smBeta1Vec splitSusyBeta1Vec
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ, FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 mssmTheory)
        pdg2024GaugeTwoLoopRatMeas dMSSM eMSSM thMSSM hthM chi2Crit3_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((9193 / 3800 : ℚ) : ℝ) ∧ ((5 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((1262951 / 228000 : ℚ) : ℝ)) ∧
    (∃ x ∈ FloatingTwoLoopDomain (bCast smBeta1Vec) (bCast mssmBeta1Vec) (lhc2TeVFloor : ℝ) 5 1,
      let y := testedProj 3 2 (mssmWithYukawaMap x); let M := ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas thMSSM hthM
      chi2 M y ≤ ((1 / 10 : ℚ) : ℝ) ∧ y ∈ chi2Ellipsoid M (Real.sqrt (chi2Crit3_95 : ℝ))) ∧
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ, FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
        pdg2024GaugeTwoLoopRatMeas dSplit eSplit thSplit hthS chi2Crit3_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((28231 / 46000 : ℚ) : ℝ) ∧ ((59641 / 11500 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((65051 / 11500 : ℚ) : ℝ)) ∧
    (∃ x ∈ FloatingTwoLoopDomain (bCast smBeta1Vec) (bCast splitSusyBeta1Vec) (lhc2TeVFloor : ℝ) 5 1,
      let y := testedProj 3 2 (splitSusyWithYukawaMap x); let M := ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas thSplit hthS
      chi2 M y ≤ ((71 / 10 : ℚ) : ℝ) ∧ y ∈ chi2Ellipsoid M (Real.sqrt (chi2Crit3_95 : ℝ))) := by
  dsimp only; have ⟨_, ⟨hm0, hm1, hm2⟩, _, ⟨hs0, hs1, hs2⟩⟩ := mssm_and_splitSusy_topYukawa_shifts
  refine ⟨
    fun _ _ _ _ hf => chi2Win (by decide +kernel) _ _ _ _ _ (rS := 1901 / 1000) (rG := 93 / 250) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoLoopWithYukawa_witness_chi2 (bSM := smBeta1Vec) (bUV := mssmBeta1Vec) (BSM := matToReal smBeta2Matrix)
      (BUV := matToReal mssmSusyBeta2Matrix) (cSM := bCast smTopYukawaCoeffs) (cUV := bCast mssmTopYukawaCoeffs)
      (citedOneLoopThresholdErr_nonneg _ _) (aG := 258 / 10) (tG := 516 / 100) (tS := 51 / 100) (τSq := chi2Crit3_95) (ub := 1 / 10)
      (d := ![476 / 1000, 813 / 1000, 269 / 1000]) (e := ![1 / 200, 1 / 200, 1 / 200]) (b := ![21 / 500, 63 / 1000, 21 / 250])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
      (fun i => by fin_cases i; exacts [hm0, hm1, hm2]) (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun _ _ _ _ hf => chi2Win (by decide +kernel) _ _ _ _ _ (rS := 1131 / 1000) (rG := 23 / 100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoLoopWithYukawa_witness_chi2 (bSM := smBeta1Vec) (bUV := splitSusyBeta1Vec) (BSM := matToReal smBeta2Matrix)
      (BUV := matToReal splitSusyBeta2Matrix) (cSM := bCast smTopYukawaCoeffs) (cUV := bCast smTopYukawaCoeffs)
      (citedOneLoopThresholdErr_nonneg _ _) (aG := 355 / 10) (tG := 522 / 100) (tS := 49 / 100) (τSq := chi2Crit3_95) (ub := 71 / 10)
      (d := ![246 / 1000, 660 / 1000, 322 / 1000]) (e := ![1 / 100, 1 / 100, 1 / 100]) (b := ![3 / 100, 51 / 100, 141 / 500])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
      (fun i => by fin_cases i; exacts [hs0, hs1, hs2]) (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ### 5. Quarantined Sensitivity Checks (1D Marginal `Δχ² ≤ 3.84` and Large `O(10)` Splitting) -/

/-- **Sensitivity Check Only (Non-Primary):** Under the narrower 1D marginal (`Δχ² ≤ 3.84`)
threshold with cited `O(2)` threshold error, 2-loop + top-Yukawa Minimal Split-SUSY is excluded
above `lhc2TeVFloor = 49/100` (`tS_hi = 12683/46000 ≈ 0.276 < 0.49`), with `Set.Disjoint`
exclusion on `gutTwoLoopWithYukawaTested`. Quarantined from the 3D joint primary verdict. -/
theorem splitSusy_1d_marginal_sensitivity_check :
    let hthS := citedOneLoopThresholdErr_nonneg smBeta1Vec splitSusyBeta1Vec
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ, ¬ FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
        pdg2024GaugeTwoLoopRatMeas dSplit eSplit thSplit hthS chi2Crit1_95 lhc2TeVFloor 5 aG tG tS δ) ∧
    (∀ S : Set (Fin 3 → ℝ), (∀ x ∈ S, (lhc2TeVFloor : ℝ) ≤ x 2 ∧ x 2 ≤ x 1 ∧ (5 : ℝ) ≤ x 1 ∧
        let δ := totalTwoLoopWithYukawaShift (bCast smBeta1Vec) (bCast splitSusyBeta1Vec) (matToReal smBeta2Matrix)
          (matToReal splitSusyBeta2Matrix) (bCast smTopYukawaCoeffs) (bCast smTopYukawaCoeffs) (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) (x 0) (x 1) (x 2)
        |δ 0 - (dSplit.1 : ℝ)| ≤ (eSplit.1 : ℝ) ∧ |δ 1 - (dSplit.2.1 : ℝ)| ≤ (eSplit.2.1 : ℝ) ∧ |δ 2 - (dSplit.2.2 : ℝ)| ≤ (eSplit.2.2 : ℝ)) →
      Disjoint (gutTwoLoopWithYukawaTested (bCast smBeta1Vec) (bCast splitSusyBeta1Vec) (matToReal smBeta2Matrix)
          (matToReal splitSusyBeta2Matrix) (bCast smTopYukawaCoeffs) (bCast smTopYukawaCoeffs) (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) '' S)
        (chi2Ellipsoid (ratMeasWithTheoryErr pdg2024GaugeTwoLoopRatMeas thSplit hthS) (Real.sqrt (chi2Crit1_95 : ℝ)))) :=
  ⟨twoLoop_chi2_falsified_of_upper_lt_floor (by decide +kernel) _ _ _ _ _ (rS := 793 / 1000) (rG := 161 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ _ (by decide +kernel),
   fun S hS => twoLoopWithYukawa_chi2_disjoint_of_upper_lt_floor (bSM := (41 / 10, -(19 / 6), -7)) (bUV := (9 / 2, -(7 / 6), -5))
     (by decide +kernel) (matToReal smBeta2Matrix) (matToReal splitSusyBeta2Matrix) (bCast smTopYukawaCoeffs) (bCast smTopYukawaCoeffs)
     (pdg2024TopYukawaSq : ℝ) (pdg2024Alpha3Inv : ℝ) pdg2024GaugeTwoLoopRatMeas dSplit eSplit thSplit (citedOneLoopThresholdErr_nonneg _ _)
     (rS := 793 / 1000) (rG := 161 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lhc2TeVFloor 5 (by decide +kernel) hS⟩

/-- **Sensitivity Check Only (Non-Primary):** Under large `O(10)` mass splittings (`σ_th = 1/2`,
`broadResidualTh`), 2-loop + top-Yukawa Minimal Split-SUSY re-opens under both 1D (`χ² ≤ 3.84`:
`t_S ∈ [49/100, 62363/46000]`) and 3D (`χ² ≤ 7.81`: `t_S ∈ [49/100, 99071/46000]`) ellipsoids,
with witness `(35.5, 5.22, 0.49)` satisfying `χ² ≤ 7/5`. Quarantined from primary verdicts. -/
theorem splitSusy_large_splitting_sensitivity_check :
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ, FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
        pdg2024GaugeTwoLoopRatMeas dSplit eSplit broadResidualTh broadResidualTh_nonneg chi2Crit1_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((62363 / 46000 : ℚ) : ℝ) ∧ ((116223 / 23000 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((133161 / 23000 : ℚ) : ℝ)) ∧
    (∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ, FitsFloatingTwoLoopChi2 (compileBeta1 smTheory) (compileBeta1 splitSusyTheory)
        pdg2024GaugeTwoLoopRatMeas dSplit eSplit broadResidualTh broadResidualTh_nonneg chi2Crit3_95 lhc2TeVFloor 5 aG tG tS δ →
      ((49 / 100 : ℚ) : ℝ) ≤ tS ∧ tS ≤ ((99071 / 46000 : ℚ) : ℝ) ∧ ((5 : ℚ) : ℝ) ≤ tG ∧ tG ≤ ((136703 / 23000 : ℚ) : ℝ)) ∧
    (∃ x ∈ FloatingTwoLoopDomain (bCast smBeta1Vec) (bCast splitSusyBeta1Vec) (lhc2TeVFloor : ℝ) 5 1,
      let y := testedProj 3 2 (splitSusyWithYukawaMap x)
      chi2 pdg2024GaugeBroadThMeas y ≤ ((7 / 5 : ℚ) : ℝ) ∧ y ∈ chi2Ellipsoid pdg2024GaugeBroadThMeas (Real.sqrt (chi2Crit1_95 : ℝ))) := by
  dsimp only; have ⟨_, _, _, ⟨hs0, hs1, hs2⟩⟩ := mssm_and_splitSusy_topYukawa_shifts
  refine ⟨
    fun _ _ _ _ hf => chi2Win (by decide +kernel) _ _ _ _ _ (rS := 1873 / 1000) (rG := 363 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    fun _ _ _ _ hf => chi2Win (by decide +kernel) _ _ _ _ _ (rS := 2671 / 1000) (rG := 517 / 1000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hf,
    twoLoopWithYukawa_witness_chi2 (bSM := smBeta1Vec) (bUV := splitSusyBeta1Vec) (BSM := matToReal smBeta2Matrix)
      (BUV := matToReal splitSusyBeta2Matrix) (cSM := bCast smTopYukawaCoeffs) (cUV := bCast smTopYukawaCoeffs)
      broadResidualTh_nonneg (aG := 355 / 10) (tG := 522 / 100) (tS := 49 / 100) (τSq := chi2Crit1_95) (ub := 7 / 5)
      (d := ![246 / 1000, 660 / 1000, 322 / 1000]) (e := ![1 / 100, 1 / 100, 1 / 100]) (b := ![3 / 100, 51 / 100, 141 / 500])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun j => by fin_cases j <;> decide +kernel) (fun j => by fin_cases j <;> decide +kernel)
      (fun i => by fin_cases i; exacts [hs0, hs1, hs2]) (fun i => by fin_cases i <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end EverythingIsALie.Foundations.AutomatedTheorySearch
