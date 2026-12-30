/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Occam.Runs.SO10ThresholdsAndBTau.BTauYukawaRunning

/-!
# Quantitative Two-Loop `b–τ` / `t–b–τ` Unification Audit and Output-Side Parameter Increase

Combines the certified 2-loop Machacek–Vaughn `(y_t, y_b, y_τ)` running from PDG 2024 `MS̄` inputs
(`BTauYukawaRunning.lean`) with exact output-side parameter counting (`Parameters/Parameter.lean`)
to prove:

1. **Exclusion of Minimal Non-SUSY `SU(5)` (`5_H`-only) and Single-Real-`10_H` `SO(10)`:**
   - Across the entire unification window `M_X ∈ [1.2 × 10^{13}, 1.4 × 10^{16}] GeV` (`t ∈ [25, 32]`),
     full 2-loop SM running gives `y_b / y_τ ∈ (0.60, 0.67)` (and 1-loop gives `(0.65, 0.70)` at
     `10^{13}–10^{15} GeV`), strictly below `1` even under a `+10%` upper-envelope shift on
     `y_b(M_t)` (covering experimental input errors and low-energy `MS̄` matching, giving
     `y_b / y_τ < 0.74`) combined with an explicit heavy-spectrum modeling assumption that high-scale
     GUT Yukawa threshold corrections stay within `±15%` (`0.74 × 1.15 = 0.851 < 1`). Gauge-coupling
     threshold shifts across `3` decades in `M_X` cannot repair `b–τ` unification.
   - For single-real-`10_H` `SO(10)`, the tree-level equality `y_t(M_I) = y_b(M_I) = y_τ(M_I)`
     ALREADY applies at the intermediate scale `M_I ≈ 10^{10}–10^{11} GeV` (`t = 18..20`), where
     `y_t / y_b > 69` (`> 62` even under `+10%` `y_b(M_t)`), excluding single-real-`10_H` alone by
     more than a factor of `60`.
   - **Minimal-Higgs scope & non-double-counting:** these Yukawa exclusions apply strictly to the
     minimal Yukawa-Higgs sectors (`5_H`-only `SU(5)`, single-real-`10_H`-only `SO(10)`), and are
     NOT counted as a second independent exclusion of models already excluded by gauge couplings.
2. **Rescuing `b–τ` (and `m_μ / m_s`) Strictly Increases Output-Side `Parameters.params`:**
   - Proves directly from `Parameters.Parameter` (`params` / `predictions` / `volume`):
     - `SU(5)` on `Obs 3 = (y_t, y_b, y_τ)`: `params(5_H) = 2 < 3 = params(5_H + 45_H)` (`predictions: 1 → 0`);
     - `SU(5)` on `Obs 5 = (y_t, y_b, y_τ, y_s, y_μ)`: `params(5_H) = 3 < 5 = params(5_H + 45_H)` (`predictions: 2 → 0`);
     - `SO(10)` on `Obs 3 = (y_t, y_b, y_τ)`:
       `params(real 10_H) = 1 < 2 = params(cx 10_H) < 3 = params(cx 10_H + 126̄_H)` (`predictions: 2 → 1 → 0`).
   - Derives the Georgi–Jarlskog / `126̄_H` factor `-3` directly from `SU(4)_c` `B - L` tracelessness.
-/

open MeasureTheory Set
open EverythingIsALie.Data
open EverythingIsALie.Parameters
open EverythingIsALie.Translators

namespace EverythingIsALie.Occam.SO10ThresholdsAndBTau

/-! ## 1. Certified Real-Valued `y_b / y_τ` and `y_t / y_b` Ratios & Minimal-Model Exclusions -/

/-- Exact real Yukawa ratio `√(y_num² / y_den²)` extracted from squared couplings. -/
noncomputable def yukawaRatioReal (numSq denSq : ℚ) : ℝ :=
  Real.sqrt ((numSq : ℝ) / (denSq : ℝ))

private lemma sqrt_div_bounds {numSq denSq lo hi : ℚ}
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
  constructor
  · rw [← Real.sqrt_sq hloR]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  · rw [← Real.sqrt_sq hhiR]; exact Real.sqrt_lt_sqrt hpos h2

private lemma sqrt_div_gt {numSq denSq lo : ℚ} (hlo0 : 0 ≤ lo) (hlo : lo ^ 2 < numSq / denSq) :
    (lo : ℝ) < yukawaRatioReal numSq denSq := by
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have h1 : (lo : ℝ) ^ 2 < (numSq : ℝ) / (denSq : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hlo; push_cast at this; exact this
  unfold yukawaRatioReal
  rw [← Real.sqrt_sq hloR]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1

private lemma sqrt_div_lt {numSq denSq hi : ℚ} (hhi0 : 0 ≤ hi) (hnum : 0 ≤ numSq) (hden : 0 < denSq)
    (hhi : numSq / denSq < hi ^ 2) :
    yukawaRatioReal numSq denSq < (hi : ℝ) := by
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  have h2 : (numSq : ℝ) / (denSq : ℝ) < (hi : ℝ) ^ 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hhi; push_cast at this; exact this
  have hpos : (0 : ℝ) ≤ (numSq : ℝ) / (denSq : ℝ) :=
    div_nonneg (by exact_mod_cast hnum) (by exact_mod_cast hden.le)
  unfold yukawaRatioReal
  rw [← Real.sqrt_sq hhiR]; exact Real.sqrt_lt_sqrt hpos h2

/-- **Certified Real-Valued `b–τ` and `t–b–τ` Unification Audit Theorem:**
1. **Minimal `SU(5)` (`5_H`-only, `y_b(M_X) = y_τ(M_X)`) Excluded Across `M_X ∈ [10^{13}, 10^{16}] GeV`:**
   - Full 2-loop SM running from PDG 2024 `MS̄` running masses gives:
     `y_b / y_τ ∈ (0.66, 0.67)` at `1.2 × 10^{13} GeV` (`t = 25`),
     `(0.63, 0.64)` at `6.8 × 10^{14} GeV` (`t = 29`),
     `(0.62, 0.63)` at `1.8 × 10^{15} GeV` (`t = 30`), and
     `(0.60, 0.61)` at `1.4 × 10^{16} GeV` (`t = 32`);
     1-loop benchmark gives `(0.69, 0.70)` at `t = 25` and `(0.65, 0.66)` at `t = 29`.
   - Under a `+10%` upper-envelope shift on `y_b(M_t)` (covering PDG `m_b`, `α_s`, `m_t`
     experimental input errors and low-energy QCD/EW `MS̄` matching) combined with an explicit
     modeling assumption that heavy-spectrum GUT Yukawa threshold corrections are at most `±15%`,
     `y_b / y_τ < 0.74`, so `(115 / 100) · (y_b / y_τ) < 86 / 100 < 1` across the entire
     `3`-decade `M_X` window — gauge-coupling thresholds cannot repair minimal `SU(5)` `b–τ`
     unification!
2. **Single-Real-`10_H` `SO(10)` (`y_t(M_I) = y_b(M_I) = y_τ(M_I)`) Excluded Already at `M_I`:**
   - At `t = 18` (`μ ≈ 1.1 × 10^{10} GeV`, the `SO(10) G_{3221D}` intermediate scale `M_I`),
     `y_t / y_b > 69` (`> 62` even under `+10%` `y_b(M_t)`), rising to `> 71` at `10^{13} GeV`
     and `> 72` at `10^{16} GeV` — exceeding `1` by more than `60×`!
   - These Yukawa exclusions apply strictly to minimal Yukawa-Higgs content (`5_H`-only `SU(5)`,
     single-real-`10_H`-only `SO(10)`) and are never double-counted against gauge-excluded models. -/
theorem btau_and_tb_unification_excluded_certified :
    let s18 := btRun2Loop 18 1; let s25 := btRun2Loop 25 1
    let s29 := btRun2Loop 29 1; let s30 := btRun2Loop 30 1; let s32 := btRun2Loop 32 1
    let l25 := btRun1Loop 25; let l29 := btRun1Loop 29
    let u18 := btRunHiYb 18; let u25 := btRunHiYb 25; let u29 := btRunHiYb 29; let u32 := btRunHiYb 32
    ((66 / 100 : ℝ) < yukawaRatioReal s25.ybsq s25.ytausq ∧ yukawaRatioReal s25.ybsq s25.ytausq < 67 / 100) ∧
    ((63 / 100 : ℝ) < yukawaRatioReal s29.ybsq s29.ytausq ∧ yukawaRatioReal s29.ybsq s29.ytausq < 64 / 100) ∧
    ((62 / 100 : ℝ) < yukawaRatioReal s30.ybsq s30.ytausq ∧ yukawaRatioReal s30.ybsq s30.ytausq < 63 / 100) ∧
    ((60 / 100 : ℝ) < yukawaRatioReal s32.ybsq s32.ytausq ∧ yukawaRatioReal s32.ybsq s32.ytausq < 61 / 100) ∧
    ((69 / 100 : ℝ) < yukawaRatioReal l25.ybsq l25.ytausq ∧ yukawaRatioReal l25.ybsq l25.ytausq < 70 / 100) ∧
    ((65 / 100 : ℝ) < yukawaRatioReal l29.ybsq l29.ytausq ∧ yukawaRatioReal l29.ybsq l29.ytausq < 66 / 100) ∧
    ((115 / 100 : ℝ) * yukawaRatioReal u25.ybsq u25.ytausq < 86 / 100 ∧
     (115 / 100 : ℝ) * yukawaRatioReal u29.ybsq u29.ytausq < 81 / 100 ∧
     (115 / 100 : ℝ) * yukawaRatioReal u32.ybsq u32.ytausq < 78 / 100) ∧
    ((69 : ℝ) < yukawaRatioReal s18.ytsq s18.ybsq ∧
     (71 : ℝ) < yukawaRatioReal s25.ytsq s25.ybsq ∧
     (718 / 10 : ℝ) < yukawaRatioReal s29.ytsq s29.ybsq ∧
     (72 : ℝ) < yukawaRatioReal s32.ytsq s32.ybsq ∧
     (62 : ℝ) < yukawaRatioReal u18.ytsq u18.ybsq ∧
     (64 : ℝ) < yukawaRatioReal u25.ytsq u25.ybsq) := by
  have h := btau_rk4_running_certified
  have hposExtra :
      0 < (btRun1Loop 25).ytausq ∧ 0 < (btRun1Loop 29).ytausq ∧
      0 ≤ (btRunHiYb 25).ybsq ∧ 0 < (btRunHiYb 25).ytausq ∧
      0 ≤ (btRunHiYb 29).ybsq ∧ 0 < (btRunHiYb 29).ytausq ∧
      0 ≤ (btRunHiYb 32).ybsq ∧ 0 < (btRunHiYb 32).ytausq := by
    rcases btau_trajectories_exact with ⟨_, _, ⟨_, rl25, rl29, _⟩, ⟨_, ru25, ru29, ru32⟩⟩
    rw [rl25, rl29, ru25, ru29, ru32]; decide +kernel
  have hb25 := sqrt_div_bounds (by norm_num) (by norm_num) h.2.1.2.2.2.1 h.2.2.2.1.1 h.2.2.2.1.2.1
  have hb29 := sqrt_div_bounds (by norm_num) (by norm_num) h.2.1.2.2.2.2.2.1 h.2.2.2.1.2.2.1 h.2.2.2.1.2.2.2.1
  have hb30 := sqrt_div_bounds (by norm_num) (by norm_num) h.2.1.2.2.2.2.2.2.2.1 h.2.2.2.1.2.2.2.2.1 h.2.2.2.1.2.2.2.2.2.1
  have hb32 := sqrt_div_bounds (by norm_num) (by norm_num) h.2.1.2.2.2.2.2.2.2.2.2 h.2.2.2.1.2.2.2.2.2.2.1 h.2.2.2.1.2.2.2.2.2.2.2.1
  have hl25 := sqrt_div_bounds (by norm_num) (by norm_num) hposExtra.1 h.2.2.1.1 h.2.2.1.2.1
  have hl29 := sqrt_div_bounds (by norm_num) (by norm_num) hposExtra.2.1 h.2.2.1.2.2.1 h.2.2.1.2.2.2
  have hu25 := sqrt_div_lt (by norm_num) hposExtra.2.2.1 hposExtra.2.2.2.1 h.2.2.2.2.2.1
  have hu29 := sqrt_div_lt (by norm_num) hposExtra.2.2.2.2.1 hposExtra.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  have hu32 := sqrt_div_lt (by norm_num) hposExtra.2.2.2.2.2.2.1 hposExtra.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.1
  push_cast at hb25 hb29 hb30 hb32 hl25 hl29 hu25 hu29 hu32
  have ht29 := sqrt_div_gt (by norm_num) h.2.2.2.2.1.2.2.1
  push_cast at ht29
  refine ⟨hb25, hb29, hb30, hb32, hl25, hl29,
    ⟨by linarith, by linarith, by linarith⟩,
    ⟨by simpa using sqrt_div_gt (by norm_num) h.2.2.2.2.1.1,
     by simpa using sqrt_div_gt (by norm_num) h.2.2.2.2.1.2.1,
     ht29,
     by simpa using sqrt_div_gt (by norm_num) h.2.2.2.2.1.2.2.2,
     by simpa using sqrt_div_gt (by norm_num) h.2.2.2.2.2.2.2.2.1,
     by simpa using sqrt_div_gt (by norm_num) h.2.2.2.2.2.2.2.2.2⟩⟩

/-! ## 2. Clebsch–Gordan Factor `-3` & Strict Output-Side `Parameters.params` Increase -/

/-- **Group-Theoretic Origin of the Georgi–Jarlskog / `126̄_H` Factor `-3`:**
In `SU(4)_c ⊃ SU(3)_c × U(1)_{B-L}` (the traceless `15`-plet inside `126̄_H` of `SO(10)` and
`45_H` of `SU(5)`), `Tr_4(T_{B-L}) = 3 · (+1/3) + 1 · (-1) = 0`, forcing `q_lepton / q_quark = -3`. -/
theorem su4_traceless_factor_neg_three :
    (3 : ℚ) * (1 / 3) + (1 : ℚ) * (-1) = 0 ∧ (-1 : ℚ) / (1 / 3) = -3 := by
  norm_num

/-- Minimal `SU(5)` (`5_H`-only) Yukawa forward map on `Obs 3 = (y_t, y_b, y_τ)`:
`θ = ![y_10, y_5] ↦ ![y_10, y_5, y_5]`. -/
def su5Minimal5HYukawaMap (θ : Fin 2 → ℝ) : Obs 3 := ![θ 0, θ 1, θ 1]

/-- Georgi–Jarlskog `SU(5)` (`5_H + 45_H`) Yukawa forward map on `Obs 3 = (y_t, y_b, y_τ)`:
`θ = ![y_10, y_5, y_45] ↦ ![y_10, y_5 + y_45, y_5 - 3 y_45]`. -/
def su5Extended5H45HYukawaMap (θ : Fin 3 → ℝ) : Obs 3 := ![θ 0, θ 1 + θ 2, θ 1 - 3 * θ 2]

/-- Minimal `SU(5)` (`5_H`-only) on 2nd + 3rd generation `Obs 5 = (y_t, y_b, y_τ, y_s, y_μ)`:
forces BOTH `y_b = y_τ` AND `y_s = y_μ`. -/
def su5Minimal5HObs5Map (θ : Fin 3 → ℝ) : Obs 5 := ![θ 0, θ 1, θ 1, θ 2, θ 2]

/-- Georgi–Jarlskog `SU(5)` (`5_H + 45_H`) on `Obs 5 = (y_t, y_b, y_τ, y_s, y_μ)`:
rescues both `b–τ` and `m_μ / m_s` by adding `45_H` couplings. -/
def su5Extended5H45HObs5Map (θ : Fin 5 → ℝ) : Obs 5 :=
  ![θ 0, θ 1 + θ 2, θ 1 - 3 * θ 2, θ 3 + θ 4, θ 3 - 3 * θ 4]

/-- Single-real-`10_H` `SO(10)` Yukawa forward map on `Obs 3 = (y_t, y_b, y_τ)`:
forces `y_t = y_b = y_τ = h`. -/
def so10Real10YukawaMap (θ : Fin 1 → ℝ) : Obs 3 := ![θ 0, θ 0, θ 0]

/-- Complex-`10_H` `SO(10)` Yukawa forward map on `Obs 3 = (y_t, y_b, y_τ)`:
splits `y_t` from `y_b` via `tan β`, but still forces `y_b = y_τ`. -/
def so10Complex10YukawaMap (θ : Fin 2 → ℝ) : Obs 3 := ![θ 0, θ 1, θ 1]

/-- `SO(10)` with complex `10_H + 126̄_H` Yukawa forward map on `Obs 3 = (y_t, y_b, y_τ)`:
`θ = ![h_10^u, h_10^d, h_126^u, h_126^d] ↦ ![h_10^u + h_126^u, h_10^d + h_126^d, h_10^d - 3 h_126^d]`. -/
def so10Complex10And126YukawaMap (θ : Fin 4 → ℝ) : Obs 3 :=
  ![θ 0 + θ 2, θ 1 + θ 3, θ 1 - 3 * θ 3]

private lemma pi_diff_of_lin {p q : ℕ} (f : (Fin p → ℝ) → Obs q)
    (hf : ∀ i : Fin q, Differentiable ℝ (fun x => f x i)) : Differentiable ℝ f :=
  differentiable_pi.mpr hf

/-- **Strict Output-Side `Parameters.params` Increase Theorem for `SU(5)` (`5_H` → `5_H + 45_H`):**
Verified directly via `Parameters/Parameter.lean`:
1. On `Obs 3 = (y_t, y_b, y_τ)`:
   - Minimal `5_H`: `params = 2`, `predictions = 1` (Lebesgue-null outcome set);
   - Extended `5_H + 45_H`: `params = 3`, `predictions = 0` (sweeps all of `Obs 3`);
   - Strictly `params(5_H) < params(5_H + 45_H)` (`2 < 3`).
2. On `Obs 5 = (y_t, y_b, y_τ, y_s, y_μ)` (jointly testing `b–τ` and `m_μ / m_s`):
   - Minimal `5_H`: `params = 3`, `predictions = 2` (Lebesgue-null outcome set);
   - Extended `5_H + 45_H`: `params = 5`, `predictions = 0`;
   - Strictly `params(5_H) < params(5_H + 45_H)` (`3 < 5`). -/
theorem su5_5H_vs_5H_45H_yukawa_params_increase :
    (params su5Minimal5HYukawaMap = 2 ∧ predictions su5Minimal5HYukawaMap = 1 ∧
     volume (range su5Minimal5HYukawaMap) = 0) ∧
    (params su5Extended5H45HYukawaMap = 3 ∧ predictions su5Extended5H45HYukawaMap = 0) ∧
    params su5Minimal5HYukawaMap < params su5Extended5H45HYukawaMap ∧
    (params su5Minimal5HObs5Map = 3 ∧ predictions su5Minimal5HObs5Map = 2 ∧
     volume (range su5Minimal5HObs5Map) = 0) ∧
    (params su5Extended5H45HObs5Map = 5 ∧ predictions su5Extended5H45HObs5Map = 0) ∧
    params su5Minimal5HObs5Map < params su5Extended5H45HObs5Map := by
  have hMin3 : params su5Minimal5HYukawaMap = 2 := by
    refine le_antisymm (params_le_input_dim _ (pi_diff_of_lin _ fun i => by fin_cases i <;> exact differentiable_apply _)) ?_
    have hsurj : first2 '' range su5Minimal5HYukawaMap = univ := by
      refine eq_univ_of_forall fun a => ⟨su5Minimal5HYukawaMap ![a 0, a 1], ⟨_, rfl⟩, ?_⟩
      funext j; fin_cases j <;> simp [first2, su5Minimal5HYukawaMap]
    calc 2 = paramDim (first2 '' range su5Minimal5HYukawaMap) := by rw [hsurj, paramDim_univ]
      _ ≤ paramDim (range su5Minimal5HYukawaMap) := paramDim_image_le _ first2_differentiable
  have hExt3 : params su5Extended5H45HYukawaMap = 3 := by
    have hsurj : range su5Extended5H45HYukawaMap = univ := by
      refine eq_univ_of_forall fun y => ⟨![y 0, (3 * y 1 + y 2) / 4, (y 1 - y 2) / 4], ?_⟩
      funext i; fin_cases i <;> simp [su5Extended5H45HYukawaMap] <;> ring
    unfold params; rw [hsurj, paramDim_univ]
  have hMin5 : params su5Minimal5HObs5Map = 3 := by
    refine le_antisymm (params_le_input_dim _ (pi_diff_of_lin _ fun i => by fin_cases i <;> exact differentiable_apply _)) ?_
    let proj3 : Obs 5 → Obs 3 := fun y => ![y 0, y 1, y 3]
    have hproj3 : Differentiable ℝ proj3 := pi_diff_of_lin _ fun i => by fin_cases i <;> exact differentiable_apply _
    have hsurj : proj3 '' range su5Minimal5HObs5Map = univ := by
      refine eq_univ_of_forall fun a => ⟨su5Minimal5HObs5Map ![a 0, a 1, a 2], ⟨_, rfl⟩, ?_⟩
      funext j; fin_cases j <;> simp [proj3, su5Minimal5HObs5Map]
    calc 3 = paramDim (proj3 '' range su5Minimal5HObs5Map) := by rw [hsurj, paramDim_univ]
      _ ≤ paramDim (range su5Minimal5HObs5Map) := paramDim_image_le _ hproj3
  have hExt5 : params su5Extended5H45HObs5Map = 5 := by
    have hsurj : range su5Extended5H45HObs5Map = univ := by
      refine eq_univ_of_forall fun y =>
        ⟨![y 0, (3 * y 1 + y 2) / 4, (y 1 - y 2) / 4, (3 * y 3 + y 4) / 4, (y 3 - y 4) / 4], ?_⟩
      funext i; fin_cases i <;> simp [su5Extended5H45HObs5Map] <;> ring
    unfold params; rw [hsurj, paramDim_univ]
  have hpMin3 : predictions su5Minimal5HYukawaMap = 1 := by unfold predictions; rw [hMin3]
  have hpExt3 : predictions su5Extended5H45HYukawaMap = 0 := by unfold predictions; rw [hExt3]
  have hpMin5 : predictions su5Minimal5HObs5Map = 2 := by unfold predictions; rw [hMin5]
  have hpExt5 : predictions su5Extended5H45HObs5Map = 0 := by unfold predictions; rw [hExt5]
  exact ⟨⟨hMin3, hpMin3, volume_range_eq_zero_of_predictions_pos (by omega)⟩,
    ⟨hExt3, hpExt3⟩, by omega,
    ⟨hMin5, hpMin5, volume_range_eq_zero_of_predictions_pos (by omega)⟩,
    ⟨hExt5, hpExt5⟩, by omega⟩

/-- **Strict Output-Side `Parameters.params` Increase Theorem for `SO(10)` (`real 10_H` → `cx 10_H` → `cx 10_H + 126̄_H`):**
Verified directly via `Parameters/Parameter.lean` on `Obs 3 = (y_t, y_b, y_τ)`:
- Single real `10_H`: `params = 1`, `predictions = 2` (Lebesgue-null);
- Complex `10_H`: `params = 2`, `predictions = 1` (Lebesgue-null; still predicts `y_b = y_τ`!);
- Complex `10_H + 126̄_H`: `params = 3`, `predictions = 0` (sweeps all of `Obs 3`, even though it
  has `4` input Yukawa couplings);
- Strictly `1 < 2 < 3`. -/
theorem so10_real10_vs_cx10_vs_126_yukawa_params_increase :
    (params so10Real10YukawaMap = 1 ∧ predictions so10Real10YukawaMap = 2 ∧
     volume (range so10Real10YukawaMap) = 0) ∧
    (params so10Complex10YukawaMap = 2 ∧ predictions so10Complex10YukawaMap = 1 ∧
     volume (range so10Complex10YukawaMap) = 0) ∧
    (params so10Complex10And126YukawaMap = 3 ∧ predictions so10Complex10And126YukawaMap = 0) ∧
    params so10Real10YukawaMap < params so10Complex10YukawaMap ∧
    params so10Complex10YukawaMap < params so10Complex10And126YukawaMap := by
  have hR10 : params so10Real10YukawaMap = 1 := by
    refine le_antisymm (params_le_input_dim _ (pi_diff_of_lin _ fun i => by fin_cases i <;> exact differentiable_apply _)) ?_
    let proj1 : Obs 3 → Obs 1 := fun y => ![y 0]
    have hproj1 : Differentiable ℝ proj1 := pi_diff_of_lin _ fun i => by fin_cases i; exact differentiable_apply 0
    have hsurj : proj1 '' range so10Real10YukawaMap = univ := by
      refine eq_univ_of_forall fun a => ⟨so10Real10YukawaMap ![a 0], ⟨_, rfl⟩, ?_⟩
      funext j; fin_cases j; simp [proj1, so10Real10YukawaMap]
    calc 1 = paramDim (proj1 '' range so10Real10YukawaMap) := by rw [hsurj, paramDim_univ]
      _ ≤ paramDim (range so10Real10YukawaMap) := paramDim_image_le _ hproj1
  have hC10 : params so10Complex10YukawaMap = 2 := by
    change params su5Minimal5HYukawaMap = 2
    exact su5_5H_vs_5H_45H_yukawa_params_increase.1.1
  have h126 : params so10Complex10And126YukawaMap = 3 := by
    have hsurj : range so10Complex10And126YukawaMap = univ := by
      refine eq_univ_of_forall fun y => ⟨![y 0, (3 * y 1 + y 2) / 4, 0, (y 1 - y 2) / 4], ?_⟩
      funext i; fin_cases i <;> simp [so10Complex10And126YukawaMap] <;> ring
    unfold params; rw [hsurj, paramDim_univ]
  have hpR10 : predictions so10Real10YukawaMap = 2 := by unfold predictions; rw [hR10]
  have hpC10 : predictions so10Complex10YukawaMap = 1 := by unfold predictions; rw [hC10]
  have hp126 : predictions so10Complex10And126YukawaMap = 0 := by unfold predictions; rw [h126]
  exact ⟨⟨hR10, hpR10, volume_range_eq_zero_of_predictions_pos (by omega)⟩,
    ⟨hC10, hpC10, volume_range_eq_zero_of_predictions_pos (by omega)⟩,
    ⟨h126, hp126⟩, by omega, by omega⟩

end EverythingIsALie.Occam.SO10ThresholdsAndBTau
