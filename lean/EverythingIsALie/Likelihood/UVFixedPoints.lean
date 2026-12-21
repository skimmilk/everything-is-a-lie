/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact
import SymmetryPhysics.Gauge.RG.ExtensionsAndRG

/-!
# Zero-Parameter UV Boundary Obstructions (One-Loop Truncation)

## Scope
All running, fixed-point, and spectral-boundary obstructions proved here operate under **explicit
one-loop truncations** (linear 1-loop gauge ODEs, 1-loop Yukawa/Riccati equations, canonical `a₄`
Cauchy–Schwarz algebra, and an assumed 1-loop non-Abelian `β`-function). They are **not** general
non-perturbative no-go theorems against asymptotic safety or noncommutative geometry beyond
one-loop truncation:

1. **NCG Spectral Quartic Cauchy–Schwarz Floor (`spectral_quartic_cauchy_schwarz_floor`):**
   From canonical `a₄(D²)` heat-kernel normalization `λ_UV = 4 (b / a²) g₂²` with
   `a = ∑_{i=1}^k y_i² > 0` and `b = ∑_{i=1}^k y_i⁴`, proves `a² ≤ k · b` and hence
   `λ_UV ≥ (4 / k) g₂²` (`≥ (4/3) g₂²` for `k = 3`, `≥ g₂²` for `k = 4`).
2. **Exact Quantified `C¹` 1-Loop SM Gauge RG Non-Unification (`sm_1loop_ode_no_common_unification`):**
   Integrates arbitrary `C¹` solutions of `y_a' = -b_a / (2π)` on `[t₀, t₁]`
   (`linear_ode_exact_solution`) and proves across the PDG 2024 `M_Z` box
   (`y₃(0) ∈ [8.28, 8.67]`, `y₂(0) ∈ [29.4, 29.8]`, `y₁(0) ∈ [58.8, 59.3]`) that no common
   scale `t*` satisfies `y₃(t*) = y₂(t*) = y₁(t*)`, with QCD gap `y₂(t₁₂) - y₃(t₁₂) > 4.5`
   and crossing separation `t₂₃ - t₁₂ > 8`.
3. **Universal 1-Loop Top–Bottom Yukawa Cancellation & Eichhorn–Held Fixed-Point Tension:**
   Proves that `g₃², g₂², y_τ², f_y` cancel identically in `γ_t - γ_b = 3(y_t² - y_b²) - g₁²`
   (`universal_top_bottom_yukawa_cancellation`), establishes strict IR-attractivity of the
   `2×2` 1-loop Jacobian (`Tr > 0 ∧ Det > 0`), and proves `> 1.5×` quantitative tension against
   the Planck-scale SM box `g₁² ≤ 0.25, y_t² ≥ 0.13, y_b² ≤ 0.001`
   (`eichhorn_held_fixed_point_law_and_tension`).
4. **1-Loop Higgs Quartic Riccati Strict UV-to-IR Ordering & Minimal-SM EWBG Cubic-Barrier Bound:**
   Proves strict backward-in-scale preservation `λ_A(T) > λ_B(T) → ∀ t ∈ [0, T], λ_A(t) > λ_B(t)`
   for arbitrary `C¹` 1-loop Riccati solutions (`higgs_quartic_riccati_uv_to_ir_ordering`), proves
   `2 E / (m_H² / (2 v²)) < 16 / 100` on the PDG 2024 electroweak box
   (`sm_ewbg_cubic_barrier_obstruction`), and proves
   `nonabelian_as_no_fixed_point_and_decay` (under its assumed 1-loop `β`-function truncation).
-/

namespace EverythingIsALie.Likelihood
open SymmetryPhysics.Gauge.RG
open scoped BigOperators
open Set

noncomputable section

/-! ### 1. NCG Spectral Action `a₄(D²)` Normalization & Cauchy–Schwarz Quartic Floor -/

/-- Rescaled canonical Higgs quartic from `a₄(D²)` heat-kernel coefficients
`C_gauge = 8 c₀ g₂² = 1/4`, `C_Hkin = 8 c₀ a`, `C_Hquart = 8 c₀ b`. -/
def spectralBareQuartic (c0 a b : ℝ) : ℝ :=
  (8 * c0 * b) / (8 * c0 * a) ^ 2

/-- Rescaled physical Yukawa trace `a_phys = a / (8 c₀ a) = 1 / (8 c₀)`. -/
def spectralPhysYukawaSum (c0 a : ℝ) : ℝ :=
  a / (8 * c0 * a)

/-- **Exact `a₄(D²)` Heat-Kernel Normalization Theorem:**
Canonical gauge normalization `8 c₀ g₂² = 1/4` (`c₀ > 0, g₂ > 0, a > 0`) uniquely fixes
`a_phys = 4 g₂²` and `λ_UV = 4 (b / a²) g₂²`. -/
theorem spectral_a4_yukawa_sum_rule_and_quartic (c0 g2 a b : ℝ)
    (hc0 : 0 < c0) (hg2 : 0 < g2) (ha : 0 < a)
    (hcanon : 8 * c0 * g2 ^ 2 = 1 / 4) :
    spectralPhysYukawaSum c0 a = 4 * g2 ^ 2 ∧
    spectralBareQuartic c0 a b = 4 * (b / a ^ 2) * g2 ^ 2 := by
  have hc8 : 8 * c0 = 1 / (4 * g2 ^ 2) := by
    have hg2_ne : g2 ^ 2 ≠ 0 := by positivity
    field_simp [hg2_ne]
    linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hg2_ne : g2 ^ 2 ≠ 0 := by positivity
  have _ : c0 ≠ 0 := ne_of_gt hc0
  constructor
  · unfold spectralPhysYukawaSum
    rw [show 8 * c0 * a = (8 * c0) * a from rfl, hc8]
    field_simp [ha_ne, hg2_ne]
  · unfold spectralBareQuartic
    rw [show 8 * c0 * b = (8 * c0) * b from rfl,
        show 8 * c0 * a = (8 * c0) * a from rfl, hc8]
    field_simp [ha_ne, hg2_ne]

/-- **NCG Spectral Quartic Cauchy–Schwarz Floor:**
For any `k ≥ 1` real Yukawa couplings `y : Fin k → ℝ` with `a = ∑ (y i)² > 0` and
`b = ∑ (y i)⁴`, Cauchy–Schwarz forces `a² ≤ k · b`, hence `1 / k ≤ b / a²`, and
therefore the spectral-action bare Higgs quartic obeys
`λ_UV = 4 (b / a²) g₂² ≥ (4 / k) g₂²`. -/
theorem spectral_quartic_cauchy_schwarz_floor (k : ℕ) (hk : 0 < k) (y : Fin k → ℝ)
    (g2 : ℝ) (ha : 0 < ∑ i : Fin k, (y i) ^ 2) :
    let a := ∑ i : Fin k, (y i) ^ 2
    let b := ∑ i : Fin k, (y i) ^ 4
    a ^ 2 ≤ (k : ℝ) * b ∧
    (1 / (k : ℝ)) ≤ b / a ^ 2 ∧
    (4 / (k : ℝ)) * g2 ^ 2 ≤ 4 * (b / a ^ 2) * g2 ^ 2 := by
  intro a b
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let x : Fin k → ℝ := fun i => (y i) ^ 2
  have hb_eq : b = ∑ i : Fin k, (x i) ^ 2 := by
    simp only [b, x]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcs : a ^ 2 ≤ (k : ℝ) * b := by
    have hnonneg : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 =
        2 * ((k : ℝ) * b - a ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      have h2sum : (∑ i : Fin k, 2 * x i) = 2 * a := by
        rw [← Finset.mul_sum]
      rw [h2sum, hb_eq]
      simp only [a, x]
      ring
    linarith
  have hba : (1 / (k : ℝ)) ≤ b / a ^ 2 := by
    rw [div_le_div_iff₀ hk_pos (sq_pos_of_pos ha)]
    linarith
  refine ⟨hcs, hba, ?_⟩
  have hmul : (1 / (k : ℝ)) * (4 * g2 ^ 2) ≤ (b / a ^ 2) * (4 * g2 ^ 2) :=
    mul_le_mul_of_nonneg_right hba (by positivity)
  calc
    (4 / (k : ℝ)) * g2 ^ 2 = (1 / (k : ℝ)) * (4 * g2 ^ 2) := by ring
    _ ≤ (b / a ^ 2) * (4 * g2 ^ 2) := hmul
    _ = 4 * (b / a ^ 2) * g2 ^ 2 := by ring

/-- Concrete spectral quartic floor for `k = 3` (3 colors of top quark):
`λ_UV ≥ (4 / 3) g₂²`. -/
theorem spectral_quartic_floor_k3 (y : Fin 3 → ℝ) (g2 : ℝ)
    (ha : 0 < ∑ i : Fin 3, (y i) ^ 2) :
    (4 / 3 : ℝ) * g2 ^ 2 ≤
      4 * ((∑ i : Fin 3, (y i) ^ 4) / (∑ i : Fin 3, (y i) ^ 2) ^ 2) * g2 ^ 2 := by
  have h := (spectral_quartic_cauchy_schwarz_floor 3 (by omega) y g2 ha).2.2
  norm_num at h ⊢
  exact h

/-- Concrete spectral quartic floor for `k = 4` (3 colors of top quark + Dirac `ν_R`):
`λ_UV ≥ g₂²`. -/
theorem spectral_quartic_floor_k4 (y : Fin 4 → ℝ) (g2 : ℝ)
    (ha : 0 < ∑ i : Fin 4, (y i) ^ 2) :
    g2 ^ 2 ≤
      4 * ((∑ i : Fin 4, (y i) ^ 4) / (∑ i : Fin 4, (y i) ^ 2) ^ 2) * g2 ^ 2 := by
  have h := (spectral_quartic_cauchy_schwarz_floor 4 (by omega) y g2 ha).2.2
  norm_num at h ⊢
  exact h

/-! ### 2. Exact Quantified `C¹` 1-Loop SM Gauge RG Non-Unification Obstruction -/

/-- **Exact Linear ODE Integration on `[t₀, t₁]`:**
If `y : ℝ → ℝ` obeys `HasDerivAt y c t` at every `t ∈ [t₀, t₁]` (`t₀ ≤ t₁`), then
`y t₁ = y t₀ + c * (t₁ - t₀)`. -/
theorem linear_ode_exact_solution (y : ℝ → ℝ) (c t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hode : ∀ t ∈ Icc t0 t1, HasDerivAt y c t) :
    y t1 = y t0 + c * (t1 - t0) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · ring
  · let g : ℝ → ℝ := fun s => y s - c * s
    have hg_deriv : ∀ s ∈ Icc t0 t1, HasDerivAt g 0 s := by
      intro s hs
      have hlin : HasDerivAt (fun u : ℝ => c * u) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      have hsub : HasDerivAt g (c - c) s := (hode s hs).sub hlin
      simpa [sub_self] using hsub
    have hg_cont : ContinuousOn g (Icc t0 t1) := fun s hs =>
      (hg_deriv s hs).continuousAt.continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (Ioo t0 t1) := fun s hs =>
      (hg_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hg_cont hg_diff
    have hzero : deriv g ξ = 0 := (hg_deriv ξ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩).deriv
    rw [hzero] at hslope
    have hden_ne : t1 - t0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hgt : g t1 - g t0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hden_ne
    simp only [g] at hgt
    linarith

/-- Global corollary of `linear_ode_exact_solution`: if `HasDerivAt y c t` holds for all
`t : ℝ`, then `y t = y 0 + c * t` for all `t : ℝ`. -/
theorem linear_ode_exact_solution_global (y : ℝ → ℝ) (c : ℝ)
    (hode : ∀ t : ℝ, HasDerivAt y c t) (t : ℝ) :
    y t = y 0 + c * t := by
  rcases le_total 0 t with ht | ht
  · have h := linear_ode_exact_solution y c 0 t ht (fun s _ => hode s)
    linarith
  · have h := linear_ode_exact_solution y c t 0 ht (fun s _ => hode s)
    linarith

/-- **Exact Quantified `C¹` 1-Loop SM Gauge Non-Unification Theorem (PDG 2024 `M_Z` Box):**
For ANY `C¹` solutions `(y₃, y₂, y₁)` of the minimal SM 1-loop gauge RG ODEs
`y_a'(t) = -b_a / (2π)` (`b₃ = -7`, `b₂ = -19/6`, `b₁^{GUT} = 41/10`) starting anywhere
in the PDG 2024 `M_Z` uncertainty box
`y₃(0) ∈ [8.28, 8.67]`, `y₂(0) ∈ [29.4, 29.8]`, `y₁(0) ∈ [58.8, 59.3]`:
1. Every trajectory evolves linearly as `y_a(t) = y_a(0) + (-b_a / (2π)) * t`;
2. There exists NO common unification scale `t* : ℝ` with `y₃ t* = y₂ t* ∧ y₂ t* = y₁ t*`;
3. At the unique `(1, 2)` crossing `t₁₂` (`y₁ t₁₂ = y₂ t₁₂`), the QCD coupling gap strictly
   exceeds `4.5`: `y₂ t₁₂ - y₃ t₁₂ > 9 / 2`;
4. The `(2, 3)` crossing `t₂₃` (`y₂ t₂₃ = y₃ t₂₃`) satisfies `t₂₃ - t₁₂ > 8`. -/
theorem sm_1loop_ode_no_common_unification
    (y3 y2 y1 : ℝ → ℝ)
    (h3 : ∀ t, HasDerivAt y3 (-(smB3 : ℝ) / (2 * Real.pi)) t)
    (h2 : ∀ t, HasDerivAt y2 (-(smB2 : ℝ) / (2 * Real.pi)) t)
    (h1 : ∀ t, HasDerivAt y1 (-(smB1GUT : ℝ) / (2 * Real.pi)) t)
    (_hy3_lo : (828 / 100 : ℝ) ≤ y3 0) (hy3_hi : y3 0 ≤ (867 / 100 : ℝ))
    (hy2_lo : (294 / 10 : ℝ) ≤ y2 0) (_hy2_hi : y2 0 ≤ (298 / 10 : ℝ))
    (_hy1_lo : (588 / 10 : ℝ) ≤ y1 0) (hy1_hi : y1 0 ≤ (593 / 10 : ℝ)) :
    (∀ t, y3 t = y3 0 + (-(smB3 : ℝ) / (2 * Real.pi)) * t ∧
          y2 t = y2 0 + (-(smB2 : ℝ) / (2 * Real.pi)) * t ∧
          y1 t = y1 0 + (-(smB1GUT : ℝ) / (2 * Real.pi)) * t) ∧
    (¬ ∃ tStar : ℝ, y3 tStar = y2 tStar ∧ y2 tStar = y1 tStar) ∧
    (∃ t12 t23 : ℝ,
      y1 t12 = y2 t12 ∧
      y2 t23 = y3 t23 ∧
      (9 / 2 : ℝ) < y2 t12 - y3 t12 ∧
      8 < t23 - t12) := by
  have hsol3 : ∀ t, y3 t = y3 0 + (-(smB3 : ℝ) / (2 * Real.pi)) * t :=
    linear_ode_exact_solution_global y3 _ h3
  have hsol2 : ∀ t, y2 t = y2 0 + (-(smB2 : ℝ) / (2 * Real.pi)) * t :=
    linear_ode_exact_solution_global y2 _ h2
  have hsol1 : ∀ t, y1 t = y1 0 + (-(smB1GUT : ℝ) / (2 * Real.pi)) * t :=
    linear_ode_exact_solution_global y1 _ h1
  have hb3_val : (smB3 : ℝ) = -7 := by unfold smB3; norm_num
  have hb2_val : (smB2 : ℝ) = -(19 / 6 : ℝ) := by unfold smB2; norm_num
  have hb1_val : (smB1GUT : ℝ) = 41 / 10 := by unfold smB1GUT; norm_num
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h2pi_ne : 2 * Real.pi ≠ 0 := by linarith
  let t12 : ℝ := (2 * Real.pi) * (y1 0 - y2 0) / (109 / 15 : ℝ)
  let t23 : ℝ := (2 * Real.pi) * (y2 0 - y3 0) / (23 / 6 : ℝ)
  have ht12_eq : y1 t12 = y2 t12 := by
    rw [hsol1 t12, hsol2 t12, hb1_val, hb2_val]
    simp only [t12]
    field_simp [h2pi_ne]
    ring
  have ht23_eq : y2 t23 = y3 t23 := by
    rw [hsol2 t23, hsol3 t23, hb2_val, hb3_val]
    simp only [t23]
    field_simp [h2pi_ne]
    ring
  have hgap_id : y2 t12 - y3 t12 = (y2 0 - y3 0) - (115 / 218 : ℝ) * (y1 0 - y2 0) := by
    rw [hsol2 t12, hsol3 t12, hb2_val, hb3_val]
    simp only [t12]
    field_simp [h2pi_ne]
    ring
  have hgap : (9 / 2 : ℝ) < y2 t12 - y3 t12 := by
    rw [hgap_id]
    linarith
  have hgap_strong : (495 / 100 : ℝ) < y2 t12 - y3 t12 := by
    rw [hgap_id]
    linarith
  have hsep : 8 < t23 - t12 := by
    have hcalc : t23 - t12 = (2 * Real.pi) * ((6 / 23 : ℝ) * (y2 t12 - y3 t12)) := by
      rw [hgap_id]
      simp only [t12, t23]
      ring
    rw [hcalc]
    nlinarith
  refine ⟨fun t => ⟨hsol3 t, hsol2 t, hsol1 t⟩, ?_, ⟨t12, t23, ht12_eq, ht23_eq, hgap, hsep⟩⟩
  rintro ⟨tStar, h32, h21⟩
  have ht_eq : tStar = t12 := by
    rw [hsol2 tStar, hsol1 tStar, hb2_val, hb1_val] at h21
    simp only [t12]
    have h21' : (109 / 15 : ℝ) * tStar = (2 * Real.pi) * (y1 0 - y2 0) := by
      field_simp [h2pi_ne] at h21
      linarith
    linarith
  rw [ht_eq] at h32
  linarith

/-! ### 3. Universal 1-Loop Top–Bottom Yukawa Cancellation & Eichhorn–Held Fixed Point -/

/-- Full 1-loop SM + asymptotically safe gravitational anomalous dimension
`16π² β_{y_t} / y_t` (with SM hypercharge coefficient `c_t = 17/12`). -/
def sm1LoopTopAnomDim (yt2 yb2 ytau2 g1sq g2sq g3sq fy : ℝ) : ℝ :=
  (9 / 2 : ℝ) * yt2 + (3 / 2 : ℝ) * yb2 + ytau2 -
    (17 / 12 : ℝ) * g1sq - (9 / 4 : ℝ) * g2sq - 8 * g3sq - fy

/-- Full 1-loop SM + asymptotically safe gravitational anomalous dimension
`16π² β_{y_b} / y_b` (with SM hypercharge coefficient `c_b = 5/12`). -/
def sm1LoopBotAnomDim (yt2 yb2 ytau2 g1sq g2sq g3sq fy : ℝ) : ℝ :=
  (9 / 2 : ℝ) * yb2 + (3 / 2 : ℝ) * yt2 + ytau2 -
    (5 / 12 : ℝ) * g1sq - (9 / 4 : ℝ) * g2sq - 8 * g3sq - fy

/-- **Universal 1-Loop Top–Bottom Yukawa Cancellation Theorem:**
Because `(t_L, b_L)` form a single `SU(2)_L` doublet and `t_R, b_R` are both `SU(3)_c`
triplets with hypercharge splitting `c_t - c_b = 17/12 - 5/12 = 1`, all of `g₃², g₂²,
y_τ², f_y` cancel identically in `γ_t - γ_b`:
`γ_t - γ_b = 3 (y_t² - y_b²) - g₁²`. -/
theorem universal_top_bottom_yukawa_cancellation
    (yt2 yb2 ytau2 g1sq g2sq g3sq fy : ℝ) :
    sm1LoopTopAnomDim yt2 yb2 ytau2 g1sq g2sq g3sq fy -
      sm1LoopBotAnomDim yt2 yb2 ytau2 g1sq g2sq g3sq fy =
      3 * (yt2 - yb2) - g1sq ∧
    (sm1LoopTopAnomDim yt2 yb2 ytau2 g1sq g2sq g3sq fy = 0 →
      sm1LoopBotAnomDim yt2 yb2 ytau2 g1sq g2sq g3sq fy = 0 →
      yt2 - yb2 = (1 / 3 : ℝ) * g1sq) := by
  have hdiff :
      sm1LoopTopAnomDim yt2 yb2 ytau2 g1sq g2sq g3sq fy -
        sm1LoopBotAnomDim yt2 yb2 ytau2 g1sq g2sq g3sq fy =
        3 * (yt2 - yb2) - g1sq := by
    unfold sm1LoopTopAnomDim sm1LoopBotAnomDim
    ring
  refine ⟨hdiff, ?_⟩
  intro ht hb
  linarith

/-- **Eichhorn–Held Simultaneous Top–Bottom Fixed-Point Law, IR-Attractivity & Tension:**
1. Exact fixed-point equivalence `3 (y_t*² - y_b*²) = g₁*² ↔ y_t*² - y_b*² = (1/3) g₁*²`;
2. Strict simultaneous IR-attractivity of the `2×2` Jacobian `[[9 y_t*², 3 y_t*²], [3 y_b*², 9 y_b*²]]`:
   both `Tr > 0` and `Det > 0` for every positive simultaneous solution `(y_t*², y_b*²) > 0`;
3. **Quantitative `> 1.5×` Planck-scale tension:** for every point in the Planck-scale SM
   box `g₁² ≤ 0.25, y_t² ≥ 0.13, y_b² ≤ 0.001` (covering one- and two-loop SM running), the
   observed splitting satisfies `y_t² - y_b² > 1.5 * ((1/3) g₁²)` (in fact `> 1.54×`), ruling out
   zero-parameter simultaneous matching at the 1-loop Eichhorn–Held fixed point. -/
theorem eichhorn_held_fixed_point_law_and_tension :
    (∀ yt2 yb2 g1sq : ℝ,
      3 * (yt2 - yb2) = g1sq ↔ yt2 - yb2 = (1 / 3 : ℝ) * g1sq) ∧
    (∀ yt2 yb2 : ℝ, 0 < yt2 → 0 < yb2 →
      0 < 9 * yt2 + 9 * yb2 ∧
      0 < (9 * yt2) * (9 * yb2) - (3 * yt2) * (3 * yb2)) ∧
    (∀ g1sq yt2 yb2 : ℝ,
      g1sq ≤ (25 / 100 : ℝ) →
      (13 / 100 : ℝ) ≤ yt2 →
      yb2 ≤ (1 / 1000 : ℝ) →
      (15 / 10 : ℝ) * ((1 / 3 : ℝ) * g1sq) < yt2 - yb2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro yt2 yb2 g1sq
    constructor <;> intro h <;> linarith
  · intro yt2 yb2 ht hb
    constructor <;> nlinarith
  · intro g1sq yt2 yb2 hg ht hb
    linarith

/-! ### 4. Higgs Quartic Riccati Strict UV-to-IR Ordering & Minimal-SM EWBG No-Go -/

/-- **Quantitative Strict Backward-in-Scale Ordering for `C¹` Riccati Solutions:**
Let `λ_A, λ_B : ℝ → ℝ` be arbitrary `C¹` solutions of the same Riccati ODE
`λ'(t) = A(t) λ(t)² + B(t) λ(t) + C(t)` on `[0, T]` (`0 ≤ T`) with upper bound
`A(t) (λ_A(t) + λ_B(t)) + B(t) ≤ M` on `[0, T]`. If `λ_B(T) < λ_A(T)` at the UV scale `T`,
then `exp(-M (T - t)) (λ_A(T) - λ_B(T)) ≤ λ_A(t) - λ_B(t)` and strictly `λ_B(t) < λ_A(t)`
for every `t ∈ [0, T]`. -/
theorem higgs_quartic_riccati_uv_to_ir_ordering_quantitative
    (lamA lamB A B C : ℝ → ℝ) (T M : ℝ) (hT : 0 ≤ T)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt lamA (A t * lamA t ^ 2 + B t * lamA t + C t) t)
    (hB : ∀ t ∈ Icc 0 T, HasDerivAt lamB (A t * lamB t ^ 2 + B t * lamB t + C t) t)
    (hM : ∀ t ∈ Icc 0 T, A t * (lamA t + lamB t) + B t ≤ M)
    (hUV : lamB T < lamA T) :
    ∀ t ∈ Icc 0 T,
      Real.exp (-M * (T - t)) * (lamA T - lamB T) ≤ lamA t - lamB t ∧
      lamB t < lamA t := by
  let d : ℝ → ℝ := fun s => lamA s - lamB s
  let K : ℝ → ℝ := fun s => A s * (lamA s + lamB s) + B s
  let h : ℝ → ℝ := fun s => Real.exp (-M * s) * d s
  have hd_deriv : ∀ s ∈ Icc 0 T, HasDerivAt d (K s * d s) s := by
    intro s hs
    have hsub : HasDerivAt d
        ((A s * lamA s ^ 2 + B s * lamA s + C s) -
          (A s * lamB s ^ 2 + B s * lamB s + C s)) s := (hA s hs).sub (hB s hs)
    have hval : (A s * lamA s ^ 2 + B s * lamA s + C s) -
        (A s * lamB s ^ 2 + B s * lamB s + C s) = K s * d s := by
      simp only [K, d]; ring
    rwa [hval] at hsub
  have hh_deriv : ∀ s ∈ Icc 0 T, HasDerivAt h ((K s - M) * h s) s := by
    intro s hs
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-M * u))
        (Real.exp (-M * s) * (-M)) s := by
      have hlin : HasDerivAt (fun u : ℝ => -M * u) (-M * 1) s :=
        (hasDerivAt_id s).const_mul (-M)
      simpa using hlin.exp
    have hprod : HasDerivAt h
        (Real.exp (-M * s) * (-M) * d s + Real.exp (-M * s) * (K s * d s)) s :=
      hexp.mul (hd_deriv s hs)
    have hval : Real.exp (-M * s) * (-M) * d s + Real.exp (-M * s) * (K s * d s) =
        (K s - M) * h s := by
      simp only [h]; ring
    rwa [hval] at hprod
  have hd_cont : ContinuousOn d (Icc 0 T) := fun s hs =>
    (hd_deriv s hs).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Icc 0 T) := fun s hs =>
    (hh_deriv s hs).continuousAt.continuousWithinAt
  have hd_pos : ∀ t ∈ Icc 0 T, 0 < d t := by
    intro t ht
    by_contra hnot
    have hle : d t ≤ 0 := not_lt.mp hnot
    let S : Set ℝ := Icc t T ∩ d ⁻¹' Iic (0 : ℝ)
    have hS_ne : S.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hle⟩
    have hS_bdd : BddAbove S := ⟨T, fun u hu => hu.1.2⟩
    let t1 := sSup S
    have ht1_ge : t ≤ t1 := le_csSup hS_bdd ⟨⟨le_rfl, ht.2⟩, hle⟩
    have ht1_le : t1 ≤ T := csSup_le hS_ne (fun u hu => hu.1.2)
    have ht1_mem : t1 ∈ Icc 0 T := ⟨le_trans ht.1 ht1_ge, ht1_le⟩
    have hS_closed : IsClosed S := by
      have hcont_tT : ContinuousOn d (Icc t T) :=
        hd_cont.mono (Icc_subset_Icc_left ht.1)
      exact hcont_tT.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht1_in_S : t1 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hdt1_le : d t1 ≤ 0 := ht1_in_S.2
    have hT_pos : 0 < d T := sub_pos.mpr hUV
    have ht1_lt_T : t1 < T :=
      lt_of_le_of_ne ht1_le (fun heq => by rw [heq] at hdt1_le; linarith)
    have hd_pos_gt : ∀ u ∈ Ioc t1 T, 0 < d u := by
      intro u hu
      by_contra hu_not
      have hu_le : d u ≤ 0 := not_lt.mp hu_not
      have hu_in : u ∈ S := ⟨⟨le_trans ht1_ge (le_of_lt hu.1), hu.2⟩, hu_le⟩
      have := le_csSup hS_bdd hu_in
      linarith [hu.1]
    have hh_anti : AntitoneOn h (Icc t1 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t1 T)
      · exact hh_cont.mono (Icc_subset_Icc_left ht1_mem.1)
      · intro u hu
        rw [interior_Icc] at hu
        exact (hh_deriv u ⟨le_trans ht1_mem.1 (le_of_lt hu.1), le_of_lt hu.2⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem : u ∈ Icc 0 T := ⟨le_trans ht1_mem.1 (le_of_lt hu.1), le_of_lt hu.2⟩
        rw [(hh_deriv u hu_mem).deriv]
        have hK : K u - M ≤ 0 := sub_nonpos.mpr (hM u hu_mem)
        have hhu : 0 < h u := mul_pos (Real.exp_pos _) (hd_pos_gt u ⟨hu.1, le_of_lt hu.2⟩)
        exact mul_nonpos_of_nonpos_of_nonneg hK (le_of_lt hhu)
    have hh_le : h T ≤ h t1 :=
      hh_anti ⟨le_rfl, le_of_lt ht1_lt_T⟩ ⟨le_of_lt ht1_lt_T, le_rfl⟩ (le_of_lt ht1_lt_T)
    have hhT_pos : 0 < h T := mul_pos (Real.exp_pos _) hT_pos
    have hht1_le : h t1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hdt1_le
    linarith
  have hh_anti_all : AntitoneOn h (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hh_cont
    · intro u hu
      rw [interior_Icc] at hu
      exact (hh_deriv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu_mem : u ∈ Icc 0 T := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      rw [(hh_deriv u hu_mem).deriv]
      have hK : K u - M ≤ 0 := sub_nonpos.mpr (hM u hu_mem)
      have hhu : 0 < h u := mul_pos (Real.exp_pos _) (hd_pos u hu_mem)
      exact mul_nonpos_of_nonpos_of_nonneg hK (le_of_lt hhu)
  intro t ht
  have hle : h T ≤ h t := hh_anti_all ht ⟨hT, le_rfl⟩ ht.2
  have hbound : Real.exp (-M * (T - t)) * (lamA T - lamB T) ≤ lamA t - lamB t := by
    have hexp_pos : 0 < Real.exp (M * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hexp_pos)
    have hL : Real.exp (M * t) * h T = Real.exp (-M * (T - t)) * (lamA T - lamB T) := by
      simp only [h, d, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hR : Real.exp (M * t) * h t = lamA t - lamB t := by
      simp only [h, d, ← mul_assoc, ← Real.exp_add]
      have hz : M * t + -M * t = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    linarith
  exact ⟨hbound, sub_pos.mp (hd_pos t ht)⟩

/-- **Higgs Quartic Riccati Strict UV-to-IR Ordering Theorem:**
If two `C¹` solutions `λ_A, λ_B` of `λ' = A λ² + B λ + C` with `A > 0` (constant or
continuous coefficients on `[0, T]`) satisfy `λ_A(T) > λ_B(T)`, then strictly
`λ_A(t) > λ_B(t)` for every `t ∈ [0, T]`. -/
theorem higgs_quartic_riccati_uv_to_ir_ordering
    (lamA lamB : ℝ → ℝ) (A B C T : ℝ) (hT : 0 ≤ T) (_hApos : 0 < A)
    (hA : ∀ t ∈ Icc 0 T, HasDerivAt lamA (A * lamA t ^ 2 + B * lamA t + C) t)
    (hB : ∀ t ∈ Icc 0 T, HasDerivAt lamB (A * lamB t ^ 2 + B * lamB t + C) t)
    (hUV : lamB T < lamA T) :
    ∀ t ∈ Icc 0 T, lamB t < lamA t := by
  have hcontA : ContinuousOn lamA (Icc 0 T) := fun s hs =>
    (hA s hs).continuousAt.continuousWithinAt
  have hcontB : ContinuousOn lamB (Icc 0 T) := fun s hs =>
    (hB s hs).continuousAt.continuousWithinAt
  have hcontK : ContinuousOn (fun s => A * (lamA s + lamB s) + B) (Icc 0 T) :=
    (continuousOn_const.mul (hcontA.add hcontB)).add continuousOn_const
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn hne hcontK
  have hM : ∀ t ∈ Icc 0 T, A * (lamA t + lamB t) + B ≤ A * (lamA tMax + lamB tMax) + B :=
    fun t ht => htMax ht
  intro t ht
  exact (higgs_quartic_riccati_uv_to_ir_ordering_quantitative
    lamA lamB (fun _ => A) (fun _ => B) (fun _ => C) T
    (A * (lamA tMax + lamB tMax) + B) hT hA hB hM hUV t ht).2

/-- **Minimal-SM Electroweak Baryogenesis Cubic-Barrier Obstruction (PDG 2024 EW Box):**
For every `(m_H, v, E)` on the PDG 2024 electroweak box `m_H ∈ [125.0, 125.5]`,
`v ∈ [246.0, 246.5]`, `E ≤ 0.01`, the tree-level Higgs quartic satisfies
`m_H² / (2 v²) > 0.128` and the sphaleron-preservation ratio satisfies
`φ_c / T_c = 2 E / (m_H² / (2 v²)) < 16 / 100 ≪ 1`, obstructing minimal-SM EWBG. -/
theorem sm_ewbg_cubic_barrier_obstruction (mH v E : ℝ)
    (hmH_lo : (125 : ℝ) ≤ mH) (_hmH_hi : mH ≤ (1255 / 10 : ℝ))
    (hv_lo : (246 : ℝ) ≤ v) (hv_hi : v ≤ (2465 / 10 : ℝ))
    (hE : E ≤ (1 / 100 : ℝ)) :
    (128 / 1000 : ℝ) < mH ^ 2 / (2 * v ^ 2) ∧
    2 * E / (mH ^ 2 / (2 * v ^ 2)) < (16 / 100 : ℝ) := by
  have hv_pos : 0 < v := by linarith
  have hlam : (128 / 1000 : ℝ) < mH ^ 2 / (2 * v ^ 2) := by
    have hden_pos : 0 < 2 * v ^ 2 := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hlam_pos : 0 < mH ^ 2 / (2 * v ^ 2) := by linarith
  have hrat : 2 * E / (mH ^ 2 / (2 * v ^ 2)) < (16 / 100 : ℝ) := by
    rw [div_lt_iff₀ hlam_pos]
    nlinarith
  exact ⟨hlam, hrat⟩

/-- If `f` has non-positive derivative on `[a, b]` (`a ≤ b`), then `f b ≤ f a`. -/
private theorem le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Icc a b, f' t ≤ 0) :
    f b ≤ f a := by
  have hanti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hnonpos t (interior_subset ht)
  exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Grönwall / Lyapunov upper bound: if `f'(t) ≤ -k * f(t)` on `[t₀, t₁]`, then
`f(t₁) ≤ f(t₀) * exp(-k * (t₁ - t₀))`. -/
private theorem ode_exp_decay_upper {f f' : ℝ → ℝ} {k t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hderiv : ∀ t ∈ Icc t₀ t₁, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Icc t₀ t₁, f' t ≤ -k * f t) :
    f t₁ ≤ f t₀ * Real.exp (-k * (t₁ - t₀)) := by
  let g : ℝ → ℝ := fun t => f t * Real.exp (k * t)
  have hg_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivAt g ((f' t + k * f t) * Real.exp (k * t)) t := by
    intro t hmem
    have hexp : HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * t) * k) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul k).exp
    have hmul : HasDerivAt (fun x => f x * Real.exp (k * x))
        (f' t * Real.exp (k * t) + f t * (Real.exp (k * t) * k)) t :=
      (hderiv t hmem).mul hexp
    have hrew : f' t * Real.exp (k * t) + f t * (Real.exp (k * t) * k) =
        (f' t + k * f t) * Real.exp (k * t) := by ring
    rwa [hrew] at hmul
  have hg_le : g t₁ ≤ g t₀ :=
    le_of_hasDerivAt_nonpos ht hg_deriv fun t hmem =>
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq t hmem]) (le_of_lt (Real.exp_pos _))
  have hexp_pos : 0 < Real.exp (k * t₁) := Real.exp_pos _
  have hrew : f t₀ * Real.exp (-k * (t₁ - t₀)) * Real.exp (k * t₁) = f t₀ * Real.exp (k * t₀) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  nlinarith [hg_le, hexp_pos, hrew]

/-- Non-Abelian asymptotic-safety decay bound: for any positive `C¹` non-Abelian coupling obeying
`g' = -f_g g - b₀ g³` (`f_g > 0, b₀ ≥ 0`), strictly `g' < 0` (no non-Gaussian UV fixed point)
and `g(t₁) ≤ g(t₀) exp(-f_g (t₁ - t₀))`. -/
theorem nonabelian_as_no_fixed_point_and_decay {g g' : ℝ → ℝ} {f_g b₀ t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hfg : 0 < f_g) (hb₀ : 0 ≤ b₀)
    (hpos : ∀ t ∈ Icc t₀ t₁, 0 < g t)
    (hderiv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (g' t) t)
    (hbeta : ∀ t ∈ Icc t₀ t₁, g' t = -f_g * g t - b₀ * (g t) ^ 3) :
    (∀ t ∈ Icc t₀ t₁, g' t < 0) ∧ g t₁ ≤ g t₀ * Real.exp (-f_g * (t₁ - t₀)) := by
  constructor
  · intro t hmem
    rw [hbeta t hmem]
    have hg : 0 < g t := hpos t hmem
    have hg3 : 0 ≤ b₀ * (g t) ^ 3 := mul_nonneg hb₀ (pow_nonneg (le_of_lt hg) 3)
    nlinarith
  · apply ode_exp_decay_upper ht hderiv
    intro t hmem
    rw [hbeta t hmem]
    have hg : 0 < g t := hpos t hmem
    have hg3 : 0 ≤ b₀ * (g t) ^ 3 := mul_nonneg hb₀ (pow_nonneg (le_of_lt hg) 3)
    linarith

end
end EverythingIsALie.Likelihood