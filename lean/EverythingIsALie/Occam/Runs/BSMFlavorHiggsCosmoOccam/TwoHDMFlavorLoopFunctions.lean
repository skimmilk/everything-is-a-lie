/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam.BSMCorrelatedDatasets

/-!
# Exact 1-Loop 2HDM `B_s → μ⁺μ⁻` (Logan–Nierste) and `ΔM_s` (Inami–Lim / Urban et al.) Functions

Implements the published 1-loop flavor observables for all four natural-flavor-conserving
Two-Higgs-Doublet Models (**Type I, Type II, Type X, Type Y**) directly in `ℝ` using `Real.log`,
evaluated against the statistically independent PDG 2024 / HFLAV measurements (`pdg2024BsToMuMu`
and `pdg2024DeltaMBs` from `HEPDataColliderDatasets.lean`):

1. **Exact `B_s⁰ → μ⁺μ⁻` Ratio (Logan & Nierste, *Nucl. Phys. B* **586** (2000) 39,
   `hep-ph/0004139`, eqs. 20–24):**
   $$R_{B_s \to \mu^+\mu^-} = \left(1 - \frac{4 m_\mu^2}{m_{B_s}^2}\right)\left(\frac{\delta}{Y(x_t)}\right)^2 + \left(\frac{\delta}{Y(x_t)} - 1\right)^2, \qquad \delta = \frac{m_{B_s}^2 (\xi_d \xi_\ell)}{8 M_W^2}\frac{\ln r}{r - 1},$$
   with `r = M_{H⁺}² / m_t²`, exact Inami–Lim `Y(x_t)`, and Yukawa product `ξ_d ξ_ℓ`:
   `+tan² β` (Type II), `+cot² β` (Type I), `-1` (Type X and Type Y).
   Captures BOTH the destructive interference in Type II (`tan β = 30, M_{H⁺} = 200 GeV`:
   `R ≈ 0.51`, excluded below PDG 2024 beyond `3σ`) AND the quadratic overshoot
   (`tan β = 50, M_{H⁺} = 200 GeV`: `R ≈ 1.46`, excluded above PDG 2024 beyond `3σ`), while
   Type I, X, and Y pass at `(tan β = 30, M_{H⁺} = 200 GeV)`.
2. **Exact 1-Loop `ΔM_{B_s}` Charged-Higgs Box Ratio (Urban, Krauss, Jentschura & Soff,
   *Nucl. Phys. B* **523** (1998) 40, `hep-ph/9710245`; Geng & Ng, *Phys. Rev. D* **38** (1988)
   2857):**
   $$R_{\Delta M_s} = 1 + \frac{S_{WH}(x_t, x_H)}{S_0(x_t)} \cot^2\beta + \frac{S_{HH}(x_t, x_H)}{S_0(x_t)} \cot^4\beta,$$
   universal across Types I, II, X, and Y (`ξ_u = cot β` for all four), excluding low
   `tan β = 1 / 2` at `M_{H⁺} = 200 GeV` across all four types while decoupling to `R → 1`
   at `M_{H⁺} = 2000 GeV, tan β = 5` (passing 95% CL and LEP `m_{H⁺} ≥ 80 GeV`).
-/

open Set
open EverythingIsALie.Data EverythingIsALie.Likelihood

namespace EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
noncomputable section

/-! ## 1. Elementary Two-Sided Rational Bounds on `Real.log u` for `u ≥ 1` -/

/-- Exact lower bound `2 (u - 1)/(u + 1) + (2/3) ((u - 1)/(u + 1))³ ≤ log u` for all `u ≥ 1`,
proved via `monotoneOn_of_deriv_nonneg` from `g'(u) = (u - 1)⁴ / (u (u + 1)⁴) ≥ 0`. -/
theorem log_ge_pade {u : ℝ} (hu : 1 ≤ u) :
    2 * ((u - 1) / (u + 1)) + (2 / 3) * ((u - 1) / (u + 1)) ^ 3 ≤ Real.log u := by
  let g : ℝ → ℝ := fun x =>
    Real.log x - (2 * ((x - 1) / (x + 1)) + (2 / 3) * ((x - 1) / (x + 1)) ^ 3)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g ((x - 1) ^ 4 / (x * (x + 1) ^ 4)) x := fun x hx => by
    have hxpos : 0 < x := mem_Ioi.mp hx
    have hx0 : x ≠ 0 := hxpos.ne'
    have hx1 : x + 1 ≠ 0 := by linarith
    have hq : HasDerivAt (fun z : ℝ => (z - 1) / (z + 1)) (2 / (x + 1) ^ 2) x := by
      have h := ((hasDerivAt_id' x).sub_const 1).fun_div ((hasDerivAt_id' x).add_const 1) hx1
      refine h.congr_deriv ?_; field_simp [hx1]; ring
    have hpoly : HasDerivAt (fun z : ℝ => 2 * ((z - 1) / (z + 1)) +
        (2 / 3) * ((z - 1) / (z + 1)) ^ 3)
        ((2 + 2 * ((x - 1) / (x + 1)) ^ 2) * (2 / (x + 1) ^ 2)) x := by
      have h1 := hq.const_mul 2
      have h3 := (hq.pow 3).const_mul (2 / 3)
      refine (h1.fun_add h3).congr_deriv ?_; ring
    have hsub := (Real.hasDerivAt_log hx0).fun_sub hpoly
    refine hsub.congr_deriv ?_; field_simp [hx0, hx1]; ring
  have hmono : MonotoneOn g (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x (show (0 : ℝ) < x by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (show (0 : ℝ) < x by
        have hx' : 1 < x := by simpa [interior_Ici] using hx
        linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 < x := by simpa [interior_Ici] using hx
      rw [(hderiv x (show (0 : ℝ) < x by linarith)).deriv]; positivity
  have h0 : g 1 ≤ g u := hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) hu hu
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h0; dsimp only [g] at h0
  linarith

/-- Exact upper bound `log u ≤ 2 (u - 1)/(u + 1) + (u - 1)³ / (6 u (u + 1))` for all `u ≥ 1`,
proved via `monotoneOn_of_deriv_nonneg` from `g'(u) = (u - 1)⁴ / (6 u² (u + 1)²) ≥ 0`. -/
theorem log_le_pade {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 2 * ((u - 1) / (u + 1)) + (u - 1) ^ 3 / (6 * u * (u + 1)) := by
  let g : ℝ → ℝ := fun x =>
    2 * ((x - 1) / (x + 1)) + (x - 1) ^ 3 / (6 * x * (x + 1)) - Real.log x
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g ((x - 1) ^ 4 / (6 * x ^ 2 * (x + 1) ^ 2)) x :=
    fun x hx => by
      have hxpos : 0 < x := mem_Ioi.mp hx
      have hx0 : x ≠ 0 := hxpos.ne'
      have hx1 : x + 1 ≠ 0 := by linarith
      have hden : 6 * x * (x + 1) ≠ 0 := by positivity
      have hq : HasDerivAt (fun z : ℝ => (z - 1) / (z + 1)) (2 / (x + 1) ^ 2) x := by
        have h := ((hasDerivAt_id' x).sub_const 1).fun_div ((hasDerivAt_id' x).add_const 1) hx1
        refine h.congr_deriv ?_; field_simp [hx1]; ring
      have hnum : HasDerivAt (fun z : ℝ => (z - 1) ^ 3) (3 * (x - 1) ^ 2) x := by
        have h := ((hasDerivAt_id' x).sub_const 1).pow 3
        refine h.congr_deriv ?_; ring
      have hdenD : HasDerivAt (fun z : ℝ => 6 * z * (z + 1)) (12 * x + 6) x := by
        have h := ((hasDerivAt_id' x).const_mul 6).fun_mul ((hasDerivAt_id' x).add_const 1)
        refine h.congr_deriv ?_; ring
      have hfrac := hnum.fun_div hdenD hden
      have hall := ((hq.const_mul 2).fun_add hfrac).fun_sub (Real.hasDerivAt_log hx0)
      refine hall.congr_deriv ?_; field_simp [hx0, hx1]; ring
  have hmono : MonotoneOn g (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x (show (0 : ℝ) < x by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (show (0 : ℝ) < x by
        have hx' : 1 < x := by simpa [interior_Ici] using hx
        linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 < x := by simpa [interior_Ici] using hx
      rw [(hderiv x (show (0 : ℝ) < x by linarith)).deriv]; positivity
  have h0 : g 1 ≤ g u := hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) hu hu
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h0; dsimp only [g] at h0
  linarith

/-! ## 2. Published Physical Constants and Exact 1-Loop Functions -/

/-- PDG 2024 `B_s⁰` mass (`5.3669 GeV`), muon mass (`0.10566 GeV`), `W` mass (`80.369 GeV`),
and `MS̄` top mass `m_t(m_t) = 163 GeV`. -/
def mBsGeV : ℝ := 53669 / 10000
def mMuGeV : ℝ := 10566 / 100000
def mWGeV : ℝ := 80369 / 1000
def mtMSbarGeV : ℝ := 163
def xtTop : ℝ := (mtMSbarGeV / mWGeV) ^ 2

/-- The four natural-flavor-conserving `Z₂`-symmetric 2HDM Yukawa types. -/
inductive TwoHDMFlavorType where
  | typeI
  | typeII
  | typeX
  | typeY
  deriving DecidableEq, Repr

/-- Yukawa coupling product `ξ_d ξ_ℓ` governing the neutral-Higgs scalar/pseudoscalar penguin
in `B_s⁰ → μ⁺μ⁻`: `+tan² β` (Type II), `+cot² β` (Type I), `-1` (Type X & Type Y). -/
def twoHDMXiDXiL (ty : TwoHDMFlavorType) (tanBeta : ℝ) : ℝ :=
  match ty with
  | .typeI  => 1 / tanBeta ^ 2
  | .typeII => tanBeta ^ 2
  | .typeX  => -1
  | .typeY  => -1

/-- Exact Inami–Lim `Z`-penguin function
`Y(x) = (x / 8) · ((x - 4)/(x - 1) + 3 x ln(x) / (x - 1)²)`
(Inami & Lim 1981; Logan & Nierste, *Nucl. Phys. B* **586** (2000) 39, `hep-ph/0004139`). -/
def inamiLimY (x : ℝ) : ℝ :=
  (x / 8) * ((x - 4) / (x - 1) + 3 * x / (x - 1) ^ 2 * Real.log x)

/-- Exact Logan–Nierste (`hep-ph/0004139`, eqs. 20–24) scalar/pseudoscalar shift
`δ = (m_{B_s}² (ξ_d ξ_ℓ) / (8 M_W²)) · (ln r / (r - 1))` with `r = M_{H⁺}² / m_t²`. -/
def loganNiersteDelta (ty : TwoHDMFlavorType) (tanBeta mHpGeV : ℝ) : ℝ :=
  let r := (mHpGeV / mtMSbarGeV) ^ 2
  (mBsGeV ^ 2 * twoHDMXiDXiL ty tanBeta) / (8 * mWGeV ^ 2) * (Real.log r / (r - 1))

/-- Exact Logan–Nierste (`hep-ph/0004139`, eqs. 20–24) branching-ratio modifier
`R_{B_s → μ⁺μ⁻} = (1 - 4 m_μ² / m_{B_s}²)(δ / Y(x_t))² + (δ / Y(x_t) - 1)²`,
capturing both destructive interference (`δ / Y(x_t) ∈ (0, 1)`) and quadratic overshoot
(`δ / Y(x_t) > 1`). -/
def ratioBsToMuMu2HDM (ty : TwoHDMFlavorType) (tanBeta mHpGeV : ℝ) : ℝ :=
  let q := loganNiersteDelta ty tanBeta mHpGeV / inamiLimY xtTop
  (1 - 4 * mMuGeV ^ 2 / mBsGeV ^ 2) * q ^ 2 + (q - 1) ^ 2

/-- Exact Inami–Lim SM `ΔF = 2` box function
`S₀(x) = (4 x - 11 x² + x³) / (4 (1 - x)²) - 3 x³ ln(x) / (2 (1 - x)³)`. -/
def inamiLimS0 (x : ℝ) : ℝ :=
  (4 * x - 11 * x ^ 2 + x ^ 3) / (4 * (1 - x) ^ 2) -
    3 * x ^ 3 * Real.log x / (2 * (1 - x) ^ 3)

/-- Elementary 1-loop box helper `g(a, b) = 1 / (a - b) + b ln(b / a) / (a - b)²`. -/
private def boxG (a b : ℝ) : ℝ :=
  1 / (a - b) + b / (a - b) ^ 2 * Real.log (b / a)

/-- Exact 1-loop `W–H⁺` + `G–H⁺` box function
`S_{WH}(x_t, x_H) = 2 x_t² J₁(x_t, 1, x_H) + (x_t² / 2) J₂(x_t, 1, x_H)`
(Urban, Krauss, Jentschura & Soff, *Nucl. Phys. B* **523** (1998) 40, `hep-ph/9710245`;
Geng & Ng, *Phys. Rev. D* **38** (1988) 2857). -/
def boxSWH (xt xH : ℝ) : ℝ :=
  (xt ^ 2 / (xH - 1)) * ((3 / 2) * boxG xt 1 + (xH / 2 - 2) * boxG xt xH)

/-- Exact 1-loop `H⁺–H⁺` box function
`S_{HH}(x_t, x_H) = (x_t y_t / 4) ((1 + y_t) / (1 - y_t)² + 2 y_t ln(y_t) / (1 - y_t)³)`
with `y_t = x_t / x_H = m_t² / M_{H⁺}²` (Urban et al. `hep-ph/9710245`; Geng & Ng 1988). -/
def boxSHH (xt xH : ℝ) : ℝ :=
  let y := xt / xH
  (xt * y / 4) * ((1 + y) / (1 - y) ^ 2 + 2 * y * Real.log y / (1 - y) ^ 3)

/-- Exact 1-loop charged-Higgs `ΔM_{B_s}` modifier
`R_{ΔM_s} = 1 + (S_{WH}(x_t, x_H) / S₀(x_t)) cot² β + (S_{HH}(x_t, x_H) / S₀(x_t)) cot⁴ β`,
universal across **all four** NFC 2HDM types (I, II, X, Y) because `ξ_u = cot β` identically. -/
def ratioDeltaMs2HDM (tanBeta mHpGeV : ℝ) : ℝ :=
  let xH := (mHpGeV / mWGeV) ^ 2
  1 + (boxSWH xtTop xH / inamiLimS0 xtTop) / tanBeta ^ 2 +
    (boxSHH xtTop xH / inamiLimS0 xtTop) / tanBeta ^ 4

/-! ## 3. Certified Numerical Brackets on `Real.log` and Loop Functions -/

private lemma log_factor_pow2 {x u : ℝ} {k : ℕ} (hu : 0 < u) (hx : x = (2 : ℝ) ^ k * u) :
    Real.log x = (k : ℝ) * Real.log 2 + Real.log u := by
  rw [hx, Real.log_mul (by positivity) hu.ne', Real.log_pow]

private lemma log_xtTop_bounds : (141424 / 100000 : ℝ) < Real.log xtTop ∧
    Real.log xtTop < 141425 / 100000 := by
  have hfac : xtTop = (2 : ℝ) ^ (2 : ℕ) * (xtTop / 4) := by ring
  have hu1 : (1 : ℝ) ≤ xtTop / 4 := by unfold xtTop mtMSbarGeV mWGeV; norm_num
  rw [log_factor_pow2 (by linarith) hfac]
  have hlo := log_ge_pade hu1; have hhi := log_le_pade hu1
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  unfold xtTop mtMSbarGeV mWGeV at hlo hhi ⊢
  norm_num at hlo hhi ⊢
  constructor <;> linarith

private lemma log_r200_bounds : (4089 / 10000 : ℝ) < Real.log ((200 / mtMSbarGeV) ^ 2) ∧
    Real.log ((200 / mtMSbarGeV) ^ 2) < 4093 / 10000 := by
  have hu1 : (1 : ℝ) ≤ (200 / mtMSbarGeV) ^ 2 := by unfold mtMSbarGeV; norm_num
  have hlo := log_ge_pade hu1; have hhi := log_le_pade hu1
  unfold mtMSbarGeV at hlo hhi ⊢
  norm_num at hlo hhi ⊢
  constructor <;> linarith

private lemma log_xH200_bounds : (18231 / 10000 : ℝ) < Real.log ((200 / mWGeV) ^ 2) ∧
    Real.log ((200 / mWGeV) ^ 2) < 18236 / 10000 := by
  have hfac : (200 / mWGeV) ^ 2 = (2 : ℝ) ^ (2 : ℕ) * ((200 / mWGeV) ^ 2 / 4) := by ring
  have hu1 : (1 : ℝ) ≤ (200 / mWGeV) ^ 2 / 4 := by unfold mWGeV; norm_num
  rw [log_factor_pow2 (by linarith) hfac]
  have hlo := log_ge_pade hu1; have hhi := log_le_pade hu1
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  unfold mWGeV at hlo hhi ⊢
  norm_num at hlo hhi ⊢
  constructor <;> linarith

private lemma log_r2000_bounds : (50142 / 10000 : ℝ) < Real.log ((2000 / mtMSbarGeV) ^ 2) ∧
    Real.log ((2000 / mtMSbarGeV) ^ 2) < 50144 / 10000 := by
  have hfac : (2000 / mtMSbarGeV) ^ 2 = (2 : ℝ) ^ (7 : ℕ) * ((2000 / mtMSbarGeV) ^ 2 / 128) := by ring
  have hu1 : (1 : ℝ) ≤ (2000 / mtMSbarGeV) ^ 2 / 128 := by unfold mtMSbarGeV; norm_num
  rw [log_factor_pow2 (by linarith) hfac]
  have hlo := log_ge_pade hu1; have hhi := log_le_pade hu1
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  unfold mtMSbarGeV at hlo hhi ⊢
  norm_num at hlo hhi ⊢
  constructor <;> linarith

private lemma log_xH2000_bounds : (64285 / 10000 : ℝ) < Real.log ((2000 / mWGeV) ^ 2) ∧
    Real.log ((2000 / mWGeV) ^ 2) < 64286 / 10000 := by
  have hfac : (2000 / mWGeV) ^ 2 = (2 : ℝ) ^ (9 : ℕ) * ((2000 / mWGeV) ^ 2 / 512) := by ring
  have hu1 : (1 : ℝ) ≤ (2000 / mWGeV) ^ 2 / 512 := by unfold mWGeV; norm_num
  rw [log_factor_pow2 (by linarith) hfac]
  have hlo := log_ge_pade hu1; have hhi := log_le_pade hu1
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  unfold mWGeV at hlo hhi ⊢
  norm_num at hlo hhi ⊢
  constructor <;> linarith

private lemma inamiLimY_xtTop_bounds :
    (944 / 1000 : ℝ) < inamiLimY xtTop ∧ inamiLimY xtTop < 945 / 1000 := by
  have ⟨hlo, hhi⟩ := log_xtTop_bounds
  unfold inamiLimY xtTop mtMSbarGeV mWGeV at *
  norm_num at hlo hhi ⊢
  constructor <;> linarith

private lemma inamiLimS0_xtTop_bounds :
    (231 / 100 : ℝ) < inamiLimS0 xtTop ∧ inamiLimS0 xtTop < 232 / 100 := by
  have ⟨hlo, hhi⟩ := log_xtTop_bounds
  unfold inamiLimS0 xtTop mtMSbarGeV mWGeV at *
  norm_num at hlo hhi ⊢
  constructor <;> linarith

private lemma boxSWH_200_bounds :
    (120 / 100 : ℝ) < boxSWH xtTop ((200 / mWGeV) ^ 2) ∧
    boxSWH xtTop ((200 / mWGeV) ^ 2) < 126 / 100 := by
  have ⟨hxtLo, hxtHi⟩ := log_xtTop_bounds
  have ⟨hxHLo, hxHHi⟩ := log_xH200_bounds
  have hdiv1 : Real.log (1 / xtTop) = -Real.log xtTop := by rw [one_div, Real.log_inv]
  have hdiv2 : Real.log ((200 / mWGeV) ^ 2 / xtTop) =
      Real.log ((200 / mWGeV) ^ 2) - Real.log xtTop :=
    Real.log_div (by unfold mWGeV; positivity) (by unfold xtTop mtMSbarGeV mWGeV; positivity)
  unfold boxSWH boxG
  rw [hdiv1, hdiv2]
  unfold xtTop mtMSbarGeV mWGeV at *
  norm_num at hxtLo hxtHi hxHLo hxHHi ⊢
  constructor <;> linarith

private lemma boxSHH_200_bounds :
    (25 / 100 : ℝ) < boxSHH xtTop ((200 / mWGeV) ^ 2) ∧
    boxSHH xtTop ((200 / mWGeV) ^ 2) < 30 / 100 := by
  have ⟨hrLo, hrHi⟩ := log_r200_bounds
  have hyEq : xtTop / (200 / mWGeV) ^ 2 = ((200 / mtMSbarGeV) ^ 2)⁻¹ := by
    unfold xtTop mtMSbarGeV mWGeV; norm_num
  unfold boxSHH; dsimp only; rw [hyEq, Real.log_inv]
  unfold xtTop mtMSbarGeV mWGeV at *
  norm_num at hrLo hrHi ⊢
  constructor <;> linarith

private lemma boxSWH_2000_bounds :
    (0 : ℝ) < boxSWH xtTop ((2000 / mWGeV) ^ 2) ∧
    boxSWH xtTop ((2000 / mWGeV) ^ 2) < 7 / 100 := by
  have ⟨hxtLo, hxtHi⟩ := log_xtTop_bounds
  have ⟨hxHLo, hxHHi⟩ := log_xH2000_bounds
  have hdiv1 : Real.log (1 / xtTop) = -Real.log xtTop := by rw [one_div, Real.log_inv]
  have hdiv2 : Real.log ((2000 / mWGeV) ^ 2 / xtTop) =
      Real.log ((2000 / mWGeV) ^ 2) - Real.log xtTop :=
    Real.log_div (by unfold mWGeV; positivity) (by unfold xtTop mtMSbarGeV mWGeV; positivity)
  unfold boxSWH boxG
  rw [hdiv1, hdiv2]
  unfold xtTop mtMSbarGeV mWGeV at *
  norm_num at hxtLo hxtHi hxHLo hxHHi ⊢
  constructor <;> linarith

private lemma boxSHH_2000_bounds :
    (0 : ℝ) < boxSHH xtTop ((2000 / mWGeV) ^ 2) ∧
    boxSHH xtTop ((2000 / mWGeV) ^ 2) < 1 / 100 := by
  have ⟨hrLo, hrHi⟩ := log_r2000_bounds
  have hyEq : xtTop / (2000 / mWGeV) ^ 2 = ((2000 / mtMSbarGeV) ^ 2)⁻¹ := by
    unfold xtTop mtMSbarGeV mWGeV; norm_num
  unfold boxSHH; dsimp only; rw [hyEq, Real.log_inv]
  unfold xtTop mtMSbarGeV mWGeV at *
  norm_num at hrLo hrHi ⊢
  constructor <;> linarith

private lemma loganNiersteRatio_200_bounds (ty : TwoHDMFlavorType) (tanBeta : ℝ)
    (hxi : 0 ≤ twoHDMXiDXiL ty tanBeta) :
    let q := loganNiersteDelta ty tanBeta 200 / inamiLimY xtTop;
    (47 / 100000 : ℝ) * twoHDMXiDXiL ty tanBeta ≤ q ∧
    q ≤ (49 / 100000 : ℝ) * twoHDMXiDXiL ty tanBeta := by
  have ⟨hrLo, hrHi⟩ := log_r200_bounds
  have ⟨hYLo, hYHi⟩ := inamiLimY_xtTop_bounds
  intro q; dsimp only [q, loganNiersteDelta]
  have hYpos : 0 < inamiLimY xtTop := by linarith
  have hcLo : (47 / 100000 : ℝ) * inamiLimY xtTop ≤
      (mBsGeV ^ 2 / (8 * mWGeV ^ 2)) * (Real.log ((200 / mtMSbarGeV) ^ 2) /
        ((200 / mtMSbarGeV) ^ 2 - 1)) := by
    unfold mBsGeV mWGeV mtMSbarGeV at *; norm_num at hrLo hrHi ⊢; linarith
  have hcHi : (mBsGeV ^ 2 / (8 * mWGeV ^ 2)) * (Real.log ((200 / mtMSbarGeV) ^ 2) /
        ((200 / mtMSbarGeV) ^ 2 - 1)) ≤ (49 / 100000 : ℝ) * inamiLimY xtTop := by
    unfold mBsGeV mWGeV mtMSbarGeV at *; norm_num at hrLo hrHi ⊢; linarith
  have hmulEq : (mBsGeV ^ 2 * twoHDMXiDXiL ty tanBeta) / (8 * mWGeV ^ 2) *
      (Real.log ((200 / mtMSbarGeV) ^ 2) / ((200 / mtMSbarGeV) ^ 2 - 1)) =
      twoHDMXiDXiL ty tanBeta * ((mBsGeV ^ 2 / (8 * mWGeV ^ 2)) *
        (Real.log ((200 / mtMSbarGeV) ^ 2) / ((200 / mtMSbarGeV) ^ 2 - 1))) := by ring
  rw [hmulEq]
  constructor
  · rw [le_div_iff₀ hYpos]; nlinarith
  · rw [div_le_iff₀ hYpos]; nlinarith

private lemma loganNiersteRatio_200_neg_bounds (ty : TwoHDMFlavorType) (tanBeta : ℝ)
    (hxi : twoHDMXiDXiL ty tanBeta = -1) :
    let q := loganNiersteDelta ty tanBeta 200 / inamiLimY xtTop;
    -(49 / 100000 : ℝ) ≤ q ∧ q ≤ -(47 / 100000 : ℝ) := by
  have ⟨hrLo, hrHi⟩ := log_r200_bounds
  have ⟨hYLo, hYHi⟩ := inamiLimY_xtTop_bounds
  intro q; dsimp only [q, loganNiersteDelta]; rw [hxi]
  have hYpos : 0 < inamiLimY xtTop := by linarith
  constructor
  · rw [le_div_iff₀ hYpos]; unfold mBsGeV mWGeV mtMSbarGeV at *; norm_num at hrLo hrHi ⊢; linarith
  · rw [div_le_iff₀ hYpos]; unfold mBsGeV mWGeV mtMSbarGeV at *; norm_num at hrLo hrHi ⊢; linarith

private lemma loganNiersteRatio_2000_abs_le (ty : TwoHDMFlavorType) (tanBeta : ℝ)
    (hxi : |twoHDMXiDXiL ty tanBeta| ≤ 25) :
    |loganNiersteDelta ty tanBeta 2000 / inamiLimY xtTop| ≤ 1 / 100 := by
  have ⟨hrLo, hrHi⟩ := log_r2000_bounds
  have ⟨hYLo, hYHi⟩ := inamiLimY_xtTop_bounds
  have hYpos : 0 < inamiLimY xtTop := by linarith
  dsimp only [loganNiersteDelta]
  have hcPos : 0 ≤ (mBsGeV ^ 2 / (8 * mWGeV ^ 2)) *
      (Real.log ((2000 / mtMSbarGeV) ^ 2) / ((2000 / mtMSbarGeV) ^ 2 - 1)) := by
    unfold mBsGeV mWGeV mtMSbarGeV at *; positivity
  have hcHi : (mBsGeV ^ 2 / (8 * mWGeV ^ 2)) *
      (Real.log ((2000 / mtMSbarGeV) ^ 2) / ((2000 / mtMSbarGeV) ^ 2 - 1)) ≤
      (1 / 2500 : ℝ) * inamiLimY xtTop := by
    unfold mBsGeV mWGeV mtMSbarGeV at *; norm_num at hrLo hrHi ⊢; linarith
  have hmulEq : (mBsGeV ^ 2 * twoHDMXiDXiL ty tanBeta) / (8 * mWGeV ^ 2) *
      (Real.log ((2000 / mtMSbarGeV) ^ 2) / ((2000 / mtMSbarGeV) ^ 2 - 1)) =
      twoHDMXiDXiL ty tanBeta * ((mBsGeV ^ 2 / (8 * mWGeV ^ 2)) *
        (Real.log ((2000 / mtMSbarGeV) ^ 2) / ((2000 / mtMSbarGeV) ^ 2 - 1))) := by ring
  rw [hmulEq, abs_div, abs_mul, abs_of_pos hYpos, abs_of_nonneg hcPos, div_le_iff₀ hYpos]
  nlinarith

/-! ## 4. Certified 2HDM `B_s → μ⁺μ⁻` & `ΔM_s` Discrimination and Decoupling Theorem -/

private lemma rareDatasetChi2Real_nonneg (R : RareRadiativeDataset) (p : ℝ) :
    0 ≤ rareDatasetChi2Real R p := by
  unfold rareDatasetChi2Real
  have h1 : (0 : ℝ) < (R.expSigma : ℝ) := by exact_mod_cast R.expSigma_pos
  have h2 : (0 : ℝ) < (R.smTheorySigma : ℝ) := by exact_mod_cast R.smTheorySigma_pos
  positivity

private lemma bsFlavorIndepChi2_pass_box {rm rd : ℝ}
    (hrmLo : (95 / 100 : ℝ) ≤ rm) (hrmHi : rm ≤ 105 / 100)
    (hrdLo : (95 / 100 : ℝ) ≤ rd) (hrdHi : rd ≤ 105 / 100) :
    bsFlavorIndepChi2Real rm rd ≤ (chi2CritOfDof 2 .alpha005 : ℝ) := by
  unfold bsFlavorIndepChi2Real rareDatasetChi2Real pdg2024BsToMuMu pdg2024DeltaMBs chi2CritOfDof
  norm_num; nlinarith [hrmLo, hrmHi, hrdLo, hrdHi]

private lemma ratioBsToMuMu_near_one {q : ℝ} (hqLo : -(1 / 100 : ℝ) ≤ q) (hqHi : q ≤ 1 / 100) :
    (95 / 100 : ℝ) ≤ (1 - 4 * mMuGeV ^ 2 / mBsGeV ^ 2) * q ^ 2 + (q - 1) ^ 2 ∧
    (1 - 4 * mMuGeV ^ 2 / mBsGeV ^ 2) * q ^ 2 + (q - 1) ^ 2 ≤ 105 / 100 := by
  unfold mMuGeV mBsGeV; norm_num; constructor <;> nlinarith [hqLo, hqHi]

private lemma twoHDM_bs_typeII_30_excluded :
    ratioBsToMuMu2HDM .typeII 30 200 < 55 / 100 ∧
    (chi2CritOfDof 2 .alpha3sigma : ℝ) <
      bsFlavorIndepChi2Real (ratioBsToMuMu2HDM .typeII 30 200) (ratioDeltaMs2HDM 30 200) := by
  have hII30 : ratioBsToMuMu2HDM .typeII 30 200 < 55 / 100 := by
    have ⟨hqLo, hqHi⟩ := loganNiersteRatio_200_bounds .typeII 30 (by simp [twoHDMXiDXiL])
    simp only [twoHDMXiDXiL] at hqLo hqHi
    unfold ratioBsToMuMu2HDM mMuGeV mBsGeV
    nlinarith [hqLo, hqHi]
  have hnn := rareDatasetChi2Real_nonneg pdg2024DeltaMBs
    (ratioDeltaMs2HDM 30 200 * (pdg2024DeltaMBs.smTheoryMean : ℝ))
  have hbm : (chi2CritOfDof 2 .alpha3sigma : ℝ) <
      rareDatasetChi2Real pdg2024BsToMuMu
        (ratioBsToMuMu2HDM .typeII 30 200 * (pdg2024BsToMuMu.smTheoryMean : ℝ)) := by
    unfold rareDatasetChi2Real pdg2024BsToMuMu chi2CritOfDof
    norm_num; nlinarith [hII30]
  exact ⟨hII30, by unfold bsFlavorIndepChi2Real; linarith⟩

private lemma twoHDM_bs_typeII_50_excluded :
    (135 / 100 : ℝ) < ratioBsToMuMu2HDM .typeII 50 200 ∧
    (chi2CritOfDof 2 .alpha3sigma : ℝ) <
      bsFlavorIndepChi2Real (ratioBsToMuMu2HDM .typeII 50 200) (ratioDeltaMs2HDM 50 200) := by
  have hII50 : (135 / 100 : ℝ) < ratioBsToMuMu2HDM .typeII 50 200 := by
    have ⟨hqLo, hqHi⟩ := loganNiersteRatio_200_bounds .typeII 50 (by simp [twoHDMXiDXiL])
    simp only [twoHDMXiDXiL] at hqLo hqHi
    unfold ratioBsToMuMu2HDM mMuGeV mBsGeV
    nlinarith [hqLo, hqHi]
  have hnn := rareDatasetChi2Real_nonneg pdg2024DeltaMBs
    (ratioDeltaMs2HDM 50 200 * (pdg2024DeltaMBs.smTheoryMean : ℝ))
  have hbm : (chi2CritOfDof 2 .alpha3sigma : ℝ) <
      rareDatasetChi2Real pdg2024BsToMuMu
        (ratioBsToMuMu2HDM .typeII 50 200 * (pdg2024BsToMuMu.smTheoryMean : ℝ)) := by
    unfold rareDatasetChi2Real pdg2024BsToMuMu chi2CritOfDof
    norm_num; nlinarith [hII50]
  exact ⟨hII50, by unfold bsFlavorIndepChi2Real; linarith⟩

private lemma twoHDM_bs_typeIXY_30_pass (ty : TwoHDMFlavorType) (hne : ty ≠ .typeII) :
    bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty 30 200) (ratioDeltaMs2HDM 30 200) ≤
      (chi2CritOfDof 2 .alpha005 : ℝ) := by
  have ⟨hS0Lo, _⟩ := inamiLimS0_xtTop_bounds
  have ⟨hWH200Lo, hWH200Hi⟩ := boxSWH_200_bounds
  have ⟨hHH200Lo, hHH200Hi⟩ := boxSHH_200_bounds
  have hS0pos : 0 < inamiLimS0 xtTop := by linarith
  have hdMs30 : (1 : ℝ) ≤ ratioDeltaMs2HDM 30 200 ∧ ratioDeltaMs2HDM 30 200 ≤ 101 / 100 := by
    unfold ratioDeltaMs2HDM; dsimp only
    have h1 : (0 : ℝ) ≤ boxSWH xtTop ((200 / mWGeV) ^ 2) / inamiLimS0 xtTop := by positivity
    have h2 : boxSWH xtTop ((200 / mWGeV) ^ 2) / inamiLimS0 xtTop ≤ 1 := by
      rw [div_le_iff₀ hS0pos]; linarith
    have h3 : (0 : ℝ) ≤ boxSHH xtTop ((200 / mWGeV) ^ 2) / inamiLimS0 xtTop := by positivity
    have h4 : boxSHH xtTop ((200 / mWGeV) ^ 2) / inamiLimS0 xtTop ≤ 1 := by
      rw [div_le_iff₀ hS0pos]; linarith
    constructor <;> norm_num at h1 h2 h3 h4 ⊢ <;> linarith
  have hqB : -(1 / 100 : ℝ) ≤ loganNiersteDelta ty 30 200 / inamiLimY xtTop ∧
      loganNiersteDelta ty 30 200 / inamiLimY xtTop ≤ 1 / 100 := by
    cases ty with
    | typeII => exact absurd rfl hne
    | typeI =>
      have ⟨hqLo, hqHi⟩ := loganNiersteRatio_200_bounds .typeI 30 (by simp [twoHDMXiDXiL])
      simp only [twoHDMXiDXiL] at hqLo hqHi; constructor <;> linarith
    | typeX =>
      have ⟨hqLo, hqHi⟩ := loganNiersteRatio_200_neg_bounds .typeX 30 rfl
      constructor <;> linarith
    | typeY =>
      have ⟨hqLo, hqHi⟩ := loganNiersteRatio_200_neg_bounds .typeY 30 rfl
      constructor <;> linarith
  have hrm := ratioBsToMuMu_near_one hqB.1 hqB.2
  exact bsFlavorIndepChi2_pass_box hrm.1 hrm.2 (by linarith [hdMs30.1]) (by linarith [hdMs30.2])

private lemma twoHDM_bs_low_tanb_excluded :
    4 < ratioDeltaMs2HDM (1 / 2) 200 ∧
    ∀ ty : TwoHDMFlavorType,
      (chi2CritOfDof 2 .alpha3sigma : ℝ) <
        bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty (1 / 2) 200) (ratioDeltaMs2HDM (1 / 2) 200) := by
  have ⟨hS0Lo, hS0Hi⟩ := inamiLimS0_xtTop_bounds
  have ⟨hWH200Lo, _⟩ := boxSWH_200_bounds
  have ⟨hHH200Lo, _⟩ := boxSHH_200_bounds
  have hS0pos : 0 < inamiLimS0 xtTop := by linarith
  have hdMsHalf : (4 : ℝ) < ratioDeltaMs2HDM (1 / 2) 200 := by
    unfold ratioDeltaMs2HDM; dsimp only
    have h1 : (5 / 10 : ℝ) < boxSWH xtTop ((200 / mWGeV) ^ 2) / inamiLimS0 xtTop := by
      rw [lt_div_iff₀ hS0pos]; linarith
    have h2 : (1 / 10 : ℝ) < boxSHH xtTop ((200 / mWGeV) ^ 2) / inamiLimS0 xtTop := by
      rw [lt_div_iff₀ hS0pos]; linarith
    norm_num at h1 h2 ⊢; linarith
  refine ⟨hdMsHalf, fun ty => ?_⟩
  have hnn := rareDatasetChi2Real_nonneg pdg2024BsToMuMu
    (ratioBsToMuMu2HDM ty (1 / 2) 200 * (pdg2024BsToMuMu.smTheoryMean : ℝ))
  have hdm : (chi2CritOfDof 2 .alpha3sigma : ℝ) <
      rareDatasetChi2Real pdg2024DeltaMBs
        (ratioDeltaMs2HDM (1 / 2) 200 * (pdg2024DeltaMBs.smTheoryMean : ℝ)) := by
    unfold rareDatasetChi2Real pdg2024DeltaMBs chi2CritOfDof
    norm_num; nlinarith [hdMsHalf]
  unfold bsFlavorIndepChi2Real; linarith

private lemma twoHDM_bs_decoupling_pass (ty : TwoHDMFlavorType) :
    bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty 5 2000) (ratioDeltaMs2HDM 5 2000) ≤
      (chi2CritOfDof 2 .alpha005 : ℝ) := by
  have ⟨hS0Lo, _⟩ := inamiLimS0_xtTop_bounds
  have ⟨hWH2000Lo, hWH2000Hi⟩ := boxSWH_2000_bounds
  have ⟨hHH2000Lo, hHH2000Hi⟩ := boxSHH_2000_bounds
  have hS0pos : 0 < inamiLimS0 xtTop := by linarith
  have hdMsDec : (1 : ℝ) ≤ ratioDeltaMs2HDM 5 2000 ∧ ratioDeltaMs2HDM 5 2000 ≤ 101 / 100 := by
    unfold ratioDeltaMs2HDM; dsimp only
    have h1 : (0 : ℝ) ≤ boxSWH xtTop ((2000 / mWGeV) ^ 2) / inamiLimS0 xtTop := by positivity
    have h2 : boxSWH xtTop ((2000 / mWGeV) ^ 2) / inamiLimS0 xtTop ≤ 5 / 100 := by
      rw [div_le_iff₀ hS0pos]; linarith
    have h3 : (0 : ℝ) ≤ boxSHH xtTop ((2000 / mWGeV) ^ 2) / inamiLimS0 xtTop := by positivity
    have h4 : boxSHH xtTop ((2000 / mWGeV) ^ 2) / inamiLimS0 xtTop ≤ 1 / 100 := by
      rw [div_le_iff₀ hS0pos]; linarith
    constructor <;> norm_num at h1 h2 h3 h4 ⊢ <;> linarith
  have hxi : |twoHDMXiDXiL ty 5| ≤ 25 := by
    cases ty <;> simp [twoHDMXiDXiL] <;> norm_num
  have ⟨hqLo, hqHi⟩ := abs_le.mp (loganNiersteRatio_2000_abs_le ty 5 hxi)
  have hrm := ratioBsToMuMu_near_one hqLo hqHi
  exact bsFlavorIndepChi2_pass_box hrm.1 hrm.2 (by linarith [hdMsDec.1]) (by linarith [hdMsDec.2])

/-- **Exact 1-Loop 2HDM `B_s⁰ → μ⁺μ⁻` (Logan–Nierste) & `ΔM_{B_s}` (Inami–Lim / Urban et al.)
Discrimination & Decoupling Theorem** against independent PDG 2024 / HFLAV data
(`pdg2024BsToMuMu` and `pdg2024DeltaMBs` from `HEPDataColliderDatasets.lean`):
1. **Type II Destructive Interference (`tan β = 30, M_{H⁺} = 200 GeV`):**
   `R_{B_s → μ⁺μ⁻} < 0.55` (`≈ 0.51`), excluded **below** PDG 2024 beyond `3σ`
   (`χ² > 11.83 = χ²_crit(2, 3σ)`).
2. **Type II Quadratic Overshoot (`tan β = 50, M_{H⁺} = 200 GeV`):**
   `R_{B_s → μ⁺μ⁻} > 1.35` (`≈ 1.46`), excluded **above** PDG 2024 beyond `3σ`
   (`χ² > 11.83`).
3. **Type I, Type X, and Type Y at `tan β = 30, M_{H⁺} = 200 GeV`:**
   lack the `tan² β` `ξ_d ξ_ℓ` enhancement and pass the 2-dof independent `B_s` flavor `χ²`
   at 95% CL (`χ² ≤ 5.99`).
4. **Universal Low-`tan β` Exclusion (`tan β = 1/2, M_{H⁺} = 200 GeV`, ALL four types):**
   charged-Higgs box (`ξ_u = cot β`) drives `R_{ΔM_s} > 4`, excluded beyond `3σ` (`χ² > 11.83`)
   for Type I, II, X, and Y alike.
5. **Universal Decoupling Pass (`tan β = 5, M_{H⁺} = 2000 GeV`, ALL four types):**
   passes the 2-dof `B_s` flavor `χ²` at 95% CL (`χ² ≤ 5.99`) and clears the `.rawDirect` LEP
   charged-Higgs mass bound `m_{H⁺} ≥ 80 GeV`. -/
theorem twoHDM_exact_1loop_bs_flavor_all_four_types :
    -- 1. Type II destructive interference (tan β = 30, M_H+ = 200 GeV) excluded BELOW
    (ratioBsToMuMu2HDM .typeII 30 200 < 55 / 100 ∧
      (chi2CritOfDof 2 .alpha3sigma : ℝ) <
        bsFlavorIndepChi2Real (ratioBsToMuMu2HDM .typeII 30 200) (ratioDeltaMs2HDM 30 200)) ∧
    -- 2. Type II quadratic overshoot (tan β = 50, M_H+ = 200 GeV) excluded ABOVE
    ((135 / 100 : ℝ) < ratioBsToMuMu2HDM .typeII 50 200 ∧
      (chi2CritOfDof 2 .alpha3sigma : ℝ) <
        bsFlavorIndepChi2Real (ratioBsToMuMu2HDM .typeII 50 200) (ratioDeltaMs2HDM 50 200)) ∧
    -- 3. Type I, Type X, Type Y pass at (tan β = 30, M_H+ = 200 GeV)
    (∀ ty : TwoHDMFlavorType, ty ≠ .typeII →
      bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty 30 200) (ratioDeltaMs2HDM 30 200) ≤
        (chi2CritOfDof 2 .alpha005 : ℝ)) ∧
    -- 4. ALL four types excluded at low tan β = 1/2, M_H+ = 200 GeV by ΔM_s
    (4 < ratioDeltaMs2HDM (1 / 2) 200 ∧
      ∀ ty : TwoHDMFlavorType,
        (chi2CritOfDof 2 .alpha3sigma : ℝ) <
          bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty (1 / 2) 200) (ratioDeltaMs2HDM (1 / 2) 200)) ∧
    -- 5. ALL four types pass at decoupling (tan β = 5, M_H+ = 2000 GeV) + LEP rawDirect bound
    ((∀ ty : TwoHDMFlavorType,
      bsFlavorIndepChi2Real (ratioBsToMuMu2HDM ty 5 2000) (ratioDeltaMs2HDM 5 2000) ≤
        (chi2CritOfDof 2 .alpha005 : ℝ)) ∧
      lepChargedHiggsLimit.satisfiedByRat 2000 = true) :=
  ⟨twoHDM_bs_typeII_30_excluded, twoHDM_bs_typeII_50_excluded, twoHDM_bs_typeIXY_30_pass,
    twoHDM_bs_low_tanb_excluded, ⟨twoHDM_bs_decoupling_pass, by decide +kernel⟩⟩

end
end EverythingIsALie.Occam.Runs.BSMFlavorHiggsCosmoOccam
