/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.TwoZeroA2Parameters

/-!
# Sharp Mass-Sum Window for the Two-Zero `A₂` Neutrino Texture

For the second surviving two-zero Majorana texture `A₂` (`M_{ee} = M_{eτ} = 0`), the exact `μ ↔ τ`
diffeomorphism `muTauSwap` transports `a1_eq1_normSq` and `a1_exact_m1_sq_identity` to `A₂`,
swapping `cos θ₂₃ ↔ sin θ₂₃` and flipping the sign of `cos δ`.

Across the NuFIT 6.0 IC24 3σ normal-ordering oscillation box (`ClearsNuFIT60IC24OscPhys`):
1. `a2_nufit60_ic24_sharp_m1_and_sum_bound` proves `0.00331 < m₁ < 0.00808 eV` and
   `0.0625 < Σm_ν < 0.0716 eV` for every point on `A2PhysicalLocus` clearing the oscillation box.
2. `a2_desi_dr2_sliver_fraction` combines `(0.0625, 0.0716) eV` with the 2025 DESI DR2 + CMB ΛCDM
   95% CL bound `Σm_ν < 0.0642 eV` (`arXiv:2503.14744`): DESI DR2 removes strictly more than `81%`
   (`74/91`), leaving `(0.0625, 0.0642) eV`, which contains `a2DR2PhysWitness`.
3. `both_surviving_twoZero_sharp_windows_and_desi_dr2` packages both surviving two-zero Majorana
   textures (`A₁` and `A₂`), proving that every point on `A1PhysicalLocus ∪ A2PhysicalLocus`
   clearing NuFIT 6.0 IC24 and DESI DR2 lies in `(0.0625, 0.0642) eV` with `m_{ββ} = 0`.
-/

namespace EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Data
noncomputable section

/-! ## 1. `A₂` Squared-Modulus Relation and Phase-Free Ratio Bounds -/

/-- Eliminating `m₂ e^{iα₂₁}` from `M_{ee} = M_{eτ} = 0` and taking squared moduli gives the exact
`m₁²` versus `m₃²` relation for `A₂`, obtained from `a1_eq1_normSq` via `muTauSwap`. -/
theorem a2_eq1_normSq {y : Obs 9} (hEE : a2MEE y = 0) (hETau : a2METau y = 0) :
    y 0 ^ 2 * (Real.cos (y 3) ^ 2 * Real.cos (y 5) ^ 4 * Real.sin (y 4) ^ 2) =
      y 2 ^ 2 * Real.sin (y 5) ^ 2 *
        (Real.sin (y 3) ^ 2 * Real.cos (y 4) ^ 2 +
         Real.cos (y 3) ^ 2 * Real.sin (y 4) ^ 2 * Real.sin (y 5) ^ 2 +
         2 * Real.sin (y 3) * Real.cos (y 3) * Real.cos (y 4) * Real.sin (y 4) *
           Real.sin (y 5) * Real.cos (y 6)) := by
  have h1 : a1MEE (muTauSwap y) = 0 := by rw [a1MEE_muTauSwap, hEE]
  have h2 : a1MEMu (muTauSwap y) = 0 := by rw [a1MEMu_muTauSwap, hETau, neg_zero]
  have heq := a1_eq1_normSq h1 h2
  simp only [muTauSwap, Matrix.cons_val_zero, Matrix.cons_val,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_add_pi] at heq
  linear_combination heq

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith only [hb, h]

private lemma lt_of_sq_lt_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith only [hb, h]

private lemma trig_pos_Ioo {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    0 < Real.sin θ ∧ 0 < Real.cos θ :=
  ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith only [h1, Real.pi_pos]),
   Real.cos_pos_of_mem_Ioo ⟨by linarith only [h0, Real.pi_pos], h1⟩⟩

private lemma le_div_of_sq {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h1 : d ≤ a ^ 2) (h2 : b ^ 2 ≤ e) (h3 : c ^ 2 * e ≤ d) : c ≤ a / b :=
  le_of_sq_le_sq_of_nonneg (div_nonneg ha hb.le) (by
    rw [show (a / b) ^ 2 = a ^ 2 / b ^ 2 by ring, le_div_iff₀ (sq_pos_of_pos hb)]
    linarith only [h1, h3, mul_le_mul_of_nonneg_left h2 (sq_nonneg c)])

private lemma div_le_of_sq {a b c d e : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (h1 : a ^ 2 ≤ d) (h2 : e ≤ b ^ 2) (h3 : d ≤ c ^ 2 * e) : a / b ≤ c :=
  le_of_sq_le_sq_of_nonneg hc (by
    rw [show (a / b) ^ 2 = a ^ 2 / b ^ 2 by ring, div_le_iff₀ (sq_pos_of_pos hb)]
    linarith only [h1, h3, mul_le_mul_of_nonneg_left h2 (sq_nonneg c)])

/-- Secant-line lower bound on `√x`: `(x + p q) / (p + q) ≤ m` for `x ∈ [p², q²]` and `x ≤ m²`. -/
private lemma linear_lower_of_sq_ge {m x p q : ℝ} (hm : 0 ≤ m) (hp : 0 < p) (hq : 0 < q)
    (hxlo : p ^ 2 ≤ x) (hxhi : x ≤ q ^ 2) (hmx : x ≤ m ^ 2) : (x + p * q) / (p + q) ≤ m := by
  have h1 : (x + p * q) ^ 2 ≤ x * (p + q) ^ 2 := by nlinarith only [hxlo, hxhi]
  have h2 : (x + p * q) ^ 2 ≤ (m * (p + q)) ^ 2 := by
    linarith only [h1, mul_le_mul_of_nonneg_right hmx (sq_nonneg (p + q)),
      show m ^ 2 * (p + q) ^ 2 = (m * (p + q)) ^ 2 by ring]
  exact (div_le_iff₀ (add_pos hp hq)).mpr
    (le_of_sq_le_sq_of_nonneg (mul_nonneg hm (add_pos hp hq).le) h2)

/-- Tangent-line upper bound on `√x`: `m ≤ (x + r²) / (2 r)` for `r > 0` and `m² ≤ x`. -/
private lemma linear_upper_of_sq_le {m x r : ℝ} (hr : 0 < r) (hmx : m ^ 2 ≤ x) :
    m ≤ (x + r ^ 2) / (2 * r) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith only [hmx, sq_nonneg (m - r)]

/-- Two-sided linear `m₁ / m₃` bounds from `a2_eq1_normSq` via `cos δ ∈ [-1, 1]`. -/
private lemma a2_eq1_ratio_bounds {y : Obs 9} (hy : y ∈ A2PhysicalLocus) :
    let s12 := Real.sin (y 3); let c12 := Real.cos (y 3); let s23 := Real.sin (y 4)
    let c23 := Real.cos (y 4); let s13 := Real.sin (y 5); let c13 := Real.cos (y 5)
    y 2 * (s13 * ((s12 / c12) * (c23 / s23) - s13) / c13 ^ 2) ≤ y 0 ∧
    y 0 ≤ y 2 * ((s13 / c13 ^ 2) * ((s12 / c12) * (c23 / s23) + s13)) := by
  rcases a2_predicts_zero_mbb hy with ⟨hEE, _, hETau⟩
  rcases hy.1 with ⟨hm1pos, _, hm3pos, h3l, h3u, h4l, h4u, h5l, h5u, _⟩
  have ⟨hs12pos, hc12pos⟩ := trig_pos_Ioo h3l h3u; have ⟨hs23pos, hc23pos⟩ := trig_pos_Ioo h4l h4u
  have ⟨hs13pos, hc13pos⟩ := trig_pos_Ioo h5l h5u
  dsimp only
  set s12 := Real.sin (y 3); set c12 := Real.cos (y 3); set s23 := Real.sin (y 4)
  set c23 := Real.cos (y 4); set s13 := Real.sin (y 5); set c13 := Real.cos (y 5)
  have heq : y 0 ^ 2 * (c12 ^ 2 * c13 ^ 4 * s23 ^ 2) =
      y 2 ^ 2 * s13 ^ 2 * (s12 ^ 2 * c23 ^ 2 + c12 ^ 2 * s23 ^ 2 * s13 ^ 2 +
        2 * s12 * c12 * c23 * s23 * s13 * Real.cos (y 6)) := by
    simpa only [s12, c12, s23, c23, s13, c13] using a2_eq1_normSq hEE hETau
  have hK : 0 ≤ 2 * s12 * c12 * c23 * s23 * s13 := by positivity
  have hP : 0 ≤ y 2 ^ 2 * s13 ^ 2 := by positivity
  have hLHS : (y 0 * (c12 * c13 ^ 2 * s23)) ^ 2 = y 0 ^ 2 * (c12 ^ 2 * c13 ^ 4 * s23 ^ 2) := by ring
  constructor
  · have hLin : y 2 * (s13 * (s12 * c23 - c12 * s23 * s13)) ≤ y 0 * (c12 * c13 ^ 2 * s23) :=
      le_of_sq_le_sq_of_nonneg (by positivity) (by
        have h2 : (s12 * c23 - c12 * s23 * s13) ^ 2 ≤ s12 ^ 2 * c23 ^ 2 + c12 ^ 2 * s23 ^ 2 * s13 ^ 2 +
            2 * s12 * c12 * c23 * s23 * s13 * Real.cos (y 6) := by
          linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (y 6)) hK,
            show (s12 * c23 - c12 * s23 * s13) ^ 2 =
              s12 ^ 2 * c23 ^ 2 + c12 ^ 2 * s23 ^ 2 * s13 ^ 2 - 2 * s12 * c12 * c23 * s23 * s13 by ring]
        linarith only [mul_le_mul_of_nonneg_left h2 hP, heq, hLHS,
          show (y 2 * (s13 * (s12 * c23 - c12 * s23 * s13))) ^ 2 =
            y 2 ^ 2 * s13 ^ 2 * (s12 * c23 - c12 * s23 * s13) ^ 2 by ring])
    rw [← show y 2 * (s13 * (s12 * c23 - c12 * s23 * s13)) / (c12 * c13 ^ 2 * s23) =
        y 2 * (s13 * ((s12 / c12) * (c23 / s23) - s13) / c13 ^ 2) by field_simp [hc12pos.ne', hs23pos.ne', hc13pos.ne']]
    exact (div_le_iff₀ (by positivity)).mpr hLin
  · have hLin : y 0 * (c12 * c13 ^ 2 * s23) ≤ y 2 * (s13 * (s12 * c23 + c12 * s23 * s13)) :=
      le_of_sq_le_sq_of_nonneg (by positivity) (by
        have h2 : s12 ^ 2 * c23 ^ 2 + c12 ^ 2 * s23 ^ 2 * s13 ^ 2 +
            2 * s12 * c12 * c23 * s23 * s13 * Real.cos (y 6) ≤ (s12 * c23 + c12 * s23 * s13) ^ 2 := by
          linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (y 6)) hK,
            show (s12 * c23 + c12 * s23 * s13) ^ 2 =
              s12 ^ 2 * c23 ^ 2 + c12 ^ 2 * s23 ^ 2 * s13 ^ 2 + 2 * s12 * c12 * c23 * s23 * s13 by ring]
        linarith only [mul_le_mul_of_nonneg_left h2 hP, heq, hLHS,
          show (y 2 * (s13 * (s12 * c23 + c12 * s23 * s13))) ^ 2 =
            y 2 ^ 2 * s13 ^ 2 * (s12 * c23 + c12 * s23 * s13) ^ 2 by ring])
    rw [← show y 2 * (s13 * (s12 * c23 + c12 * s23 * s13)) / (c12 * c13 ^ 2 * s23) =
        y 2 * ((s13 / c13 ^ 2) * ((s12 / c12) * (c23 / s23) + s13)) by field_simp [hc12pos.ne', hs23pos.ne', hc13pos.ne']]
    exact (le_div_iff₀ (by positivity)).mpr hLin

/-- Two-sided bounds on `B / (A - B)` for `A₂` on the NuFIT 6.0 IC24 box, and solved `y 0 ^ 2`. -/
private lemma a2_phaseFree_ratio_bounds
    {y : Obs 9} (hEE : a2MEE y = 0) (hETau : a2METau y = 0) (hOsc : ClearsNuFIT60IC24OscPhys y) :
    let A : ℝ := Real.cos (y 5) ^ 4 * Real.sin (y 4) ^ 2
    let B : ℝ := Real.sin (y 5) ^ 2 * (Real.cos (y 4) ^ 2 + Real.sin (y 4) ^ 2 * Real.sin (y 5) ^ 2)
    (15675 / 1000000 : ℝ) ≤ B / (A - B) ∧ B / (A - B) ≤ 34637 / 1000000 ∧
    y 0 ^ 2 = ((y 2 ^ 2 - y 0 ^ 2) - (y 1 ^ 2 - y 0 ^ 2) * Real.sin (y 3) ^ 2) * (B / (A - B)) -
      (y 1 ^ 2 - y 0 ^ 2) * Real.sin (y 3) ^ 2 := by
  rcases hOsc with ⟨_, _, _, _, ⟨hs23Lo, hs23Hi⟩, ⟨hs13Lo, hs13Hi⟩⟩
  have hc23Lo : (415 / 1000 : ℝ) ≤ Real.cos (y 4) ^ 2 := by linarith only [hs23Hi, Real.cos_sq_add_sin_sq (y 4)]
  have hc23Hi : Real.cos (y 4) ^ 2 ≤ 565 / 1000 := by linarith only [hs23Lo, Real.cos_sq_add_sin_sq (y 4)]
  have hc13Lo : (9759 / 10000 : ℝ) ≤ Real.cos (y 5) ^ 2 := by linarith only [hs13Hi, Real.cos_sq_add_sin_sq (y 5)]
  have hc13Hi : Real.cos (y 5) ^ 2 ≤ 9797 / 10000 := by linarith only [hs13Lo, Real.cos_sq_add_sin_sq (y 5)]
  have hc4 : Real.cos (y 5) ^ 2 * Real.cos (y 5) ^ 2 = Real.cos (y 5) ^ 4 := by ring
  have hc134Lo : (9759 / 10000 : ℝ) ^ 2 ≤ Real.cos (y 5) ^ 4 := by
    linarith only [mul_le_mul hc13Lo hc13Lo (by norm_num) (by linarith only [hc13Lo]), hc4]
  have hc134Hi : Real.cos (y 5) ^ 4 ≤ (9797 / 10000 : ℝ) ^ 2 := by
    linarith only [mul_le_mul hc13Hi hc13Hi (sq_nonneg _) (by norm_num), hc4]
  dsimp only
  set A : ℝ := Real.cos (y 5) ^ 4 * Real.sin (y 4) ^ 2
  set B : ℝ := Real.sin (y 5) ^ 2 * (Real.cos (y 4) ^ 2 + Real.sin (y 4) ^ 2 * Real.sin (y 5) ^ 2)
  have hABpos : 0 < A - B := by
    have hA : (9759 / 10000 : ℝ) ^ 2 * (435 / 1000) ≤ A := mul_le_mul hc134Lo hs23Lo (by norm_num) (by positivity)
    have hB : B ≤ (241 / 10000 : ℝ) * (565 / 1000 + (585 / 1000) * (241 / 10000)) :=
      mul_le_mul hs13Hi (by linarith only [hc23Hi, mul_le_mul hs23Hi hs13Hi (sq_nonneg _) (by norm_num)])
        (by positivity) (by norm_num)
    linarith only [hA, hB]
  have hRatioLo : (15675 / 1000000 : ℝ) ≤ B / (A - B) := by
    rw [le_div_iff₀ hABpos]
    have h1 : (203 / 10000 : ℝ) * Real.cos (y 5) ^ 4 ≤ Real.sin (y 5) ^ 2 * (9797 / 10000 : ℝ) ^ 2 := by
      linarith only [mul_le_mul hs13Lo hc134Hi (by positivity) (sq_nonneg _)]
    have h2 : (415 / 1000 + (585 / 1000) * (203 / 10000) : ℝ) * Real.sin (y 4) ^ 2 ≤
        (585 / 1000) * (Real.cos (y 4) ^ 2 + Real.sin (y 4) ^ 2 * Real.sin (y 5) ^ 2) := by
      linarith only [mul_le_mul hc23Lo hs23Hi (sq_nonneg _) (sq_nonneg _), mul_le_mul_of_nonneg_left hs13Lo (sq_nonneg (Real.sin (y 4)))]
    have hBA : ((203 / 10000 : ℝ) * (415 / 1000 + (585 / 1000) * (203 / 10000))) * A ≤ ((9797 / 10000 : ℝ) ^ 2 * (585 / 1000)) * B := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity); dsimp only [A, B]; linear_combination hm
    linarith only [hBA, show (0 : ℝ) ≤ A by positivity]
  have hRatioHi : B / (A - B) ≤ 34637 / 1000000 := by
    rw [div_le_iff₀ hABpos]
    have h1 : Real.sin (y 5) ^ 2 * (9759 / 10000 : ℝ) ^ 2 ≤ (241 / 10000 : ℝ) * Real.cos (y 5) ^ 4 := by
      linarith only [mul_le_mul hs13Hi hc134Lo (by positivity) (by norm_num)]
    have h2 : (435 / 1000 : ℝ) * (Real.cos (y 4) ^ 2 + Real.sin (y 4) ^ 2 * Real.sin (y 5) ^ 2) ≤
        (565 / 1000 + (435 / 1000) * (241 / 10000)) * Real.sin (y 4) ^ 2 := by
      linarith only [mul_le_mul hs23Lo hc23Hi (sq_nonneg _) (by linarith only [hs23Lo]), mul_le_mul_of_nonneg_left hs13Hi (sq_nonneg (Real.sin (y 4)))]
    have hAB : ((9759 / 10000 : ℝ) ^ 2 * (435 / 1000)) * B ≤ ((241 / 10000 : ℝ) * (565 / 1000 + (435 / 1000) * (241 / 10000))) * A := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity); dsimp only [A, B]; linear_combination hm
    linarith only [hAB, show (0 : ℝ) ≤ A by positivity]
  have hid : y 0 ^ 2 * (A - B) = (y 2 ^ 2 - y 0 ^ 2) * B - (y 1 ^ 2 - y 0 ^ 2) * Real.sin (y 3) ^ 2 * A := by
    simp only [A, B]; linear_combination a2_exact_m1_sq_identity hEE hETau
  exact ⟨hRatioLo, hRatioHi, by have hne : A - B ≠ 0 := hABpos.ne'; field_simp [hne]; linarith only [hid]⟩

/-! ## 2. Sharp Lower and Upper Mass Bounds on the NuFIT 6.0 IC24 3σ Box -/

private lemma a2_nufit60_ic24_lower_bounds
    {y : Obs 9} (hy : y ∈ A2PhysicalLocus) (hOsc : ClearsNuFIT60IC24OscPhys y) :
    (331 / 100000 : ℝ) < y 0 ∧ (625 / 10000 : ℝ) < y 0 + y 1 + y 2 := by
  rcases a2_predicts_zero_mbb hy with ⟨hEE, _, hETau⟩
  rcases a2_phaseFree_ratio_bounds hEE hETau hOsc with ⟨hRatioLo, _, hm1sq⟩
  rcases hy.1 with ⟨hm1pos, hm2pos, hm3pos, h3l, h3u, h4l, h4u, h5l, h5u, _⟩
  rcases hOsc with ⟨_, ⟨hdm21Lo, hdm21Hi⟩, ⟨hdm31Lo, _⟩, ⟨_, hs12Hi⟩, ⟨_, hs23Hi⟩, ⟨hs13Lo, hs13Hi⟩⟩
  set dm21 : ℝ := y 1 ^ 2 - y 0 ^ 2; set dm31 : ℝ := y 2 ^ 2 - y 0 ^ 2
  have hSecPF : ∀ sCap dmMax : ℝ, Real.sin (y 3) ^ 2 ≤ sCap → dm21 ≤ dmMax →
      (sCap = 337 / 1000 ∧ dmMax = 805 / 10000000 ∨ sCap = 345 / 1000 ∧ dmMax = 788 / 10000000) →
      (331 / 100000 : ℝ) < y 0 ∧ (625 / 10000 : ℝ) < y 0 + y 1 + y 2 := by
    intro sCap dmMax hsCap hdmMax hCase
    have hprod := mul_le_mul_of_nonneg_left hsCap (show 0 ≤ dm21 by linarith only [hdm21Lo])
    let L1 : ℝ := (2463 / 1000000) * (15675 / 1000000) - dm21 * sCap * (1 + 15675 / 1000000)
    let L2 : ℝ := L1 + dm21; let L3 : ℝ := L1 + 2463 / 1000000
    have hL1_le : L1 ≤ y 0 ^ 2 := by
      have hnn : 0 ≤ dm31 - dm21 * Real.sin (y 3) ^ 2 := by
        linarith only [hdm31Lo, hdm21Hi, mul_le_mul_of_nonneg_left hs12Hi (show 0 ≤ dm21 by linarith only [hdm21Lo])]
      have h1 := mul_le_mul_of_nonneg_right (show (2463 / 1000000 : ℝ) - dm21 * sCap ≤
        dm31 - dm21 * Real.sin (y 3) ^ 2 by linarith only [hdm31Lo, hprod]) (show (0 : ℝ) ≤ 15675 / 1000000 by norm_num)
      dsimp only [L1]; linarith only [hm1sq, h1, mul_le_mul_of_nonneg_left hRatioLo hnn, hprod]
    have hL2_le : L2 ≤ y 1 ^ 2 := by dsimp only [L2, dm21]; linarith only [hL1_le]
    have hL3_le : L3 ≤ y 2 ^ 2 := by dsimp only [L3, dm31]; linarith only [hL1_le, hdm31Lo]
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      refine ⟨lt_of_sq_lt_sq_of_nonneg hm1pos.le (by dsimp only [L1] at hL1_le; linarith only [hL1_le, hdmMax]), ?_⟩
      have hS1 := linear_lower_of_sq_ge hm1pos.le (p := 331 / 100000) (q := 390 / 100000)
        (by norm_num) (by norm_num) (by dsimp only [L1]; linarith only [hdmMax]) (by dsimp only [L1]; linarith only [hdm21Lo]) hL1_le
      have hS2 := linear_lower_of_sq_ge hm2pos.le (p := 914 / 100000) (q := 960 / 100000)
        (by norm_num) (by norm_num) (by dsimp only [L2, L1]; linarith only [hdm21Lo]) (by dsimp only [L2, L1]; linarith only [hdmMax]) hL2_le
      have hS3 := linear_lower_of_sq_ge hm3pos.le (p := 4973 / 100000) (q := 4980 / 100000)
        (by norm_num) (by norm_num) (by dsimp only [L3, L1]; linarith only [hdmMax]) (by dsimp only [L3, L1]; linarith only [hdm21Lo]) hL3_le
      dsimp only [L1, L2, L3] at hS1 hS2 hS3; ring_nf at hS1 hS2 hS3; linarith only [hS1, hS2, hS3, hdm21Lo, hdmMax])
  rcases le_or_gt (Real.sin (y 3) ^ 2) (337 / 1000) with hs12Case | hs12Case
  · exact hSecPF (337 / 1000) (805 / 10000000) hs12Case hdm21Hi (Or.inl ⟨rfl, rfl⟩)
  rcases le_or_gt dm21 (788 / 10000000) with hdmCase | hdmCase
  · exact hSecPF (345 / 1000) (788 / 10000000) hs12Hi hdmCase (Or.inr ⟨rfl, rfl⟩)
  have ⟨hs12pos, hc12pos⟩ := trig_pos_Ioo h3l h3u; have ⟨hs23pos, hc23pos⟩ := trig_pos_Ioo h4l h4u
  have ⟨hs13pos, hc13pos⟩ := trig_pos_Ioo h5l h5u
  set s12 := Real.sin (y 3); set c12 := Real.cos (y 3); set s23 := Real.sin (y 4)
  set c23 := Real.cos (y 4); set s13 := Real.sin (y 5); set c13 := Real.cos (y 5)
  have ht12Lo : (7129 / 10000 : ℝ) ≤ s12 / c12 := le_div_of_sq (e := 663 / 1000) hs12pos.le hc12pos
    hs12Case.le (by linarith only [hs12Case, Real.cos_sq_add_sin_sq (y 3)]) (by norm_num)
  have hcot23Lo : (8422 / 10000 : ℝ) ≤ c23 / s23 := le_div_of_sq (d := 415 / 1000) hc23pos.le hs23pos
    (by linarith only [hs23Hi, Real.cos_sq_add_sin_sq (y 4)]) hs23Hi (by norm_num)
  have hs13Lo_r : (1424 / 10000 : ℝ) ≤ s13 := le_of_sq_le_sq_of_nonneg hs13pos.le (by linarith only [hs13Lo])
  have hs13Hi_r : s13 ≤ 1553 / 10000 := le_of_sq_le_sq_of_nonneg (by norm_num) (by linarith only [hs13Hi])
  have hQuad : (1424 / 10000 : ℝ) * ((7129 / 10000) * (8422 / 10000) - 1424 / 10000) ≤
      s13 * ((s12 / c12) * (c23 / s23) - s13) := by
    have hKLo := mul_le_mul ht12Lo hcot23Lo (by norm_num) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (show (7129 / 10000 : ℝ) * (8422 / 10000) - s13 ≤
      (s12 / c12) * (c23 / s23) - s13 by linarith only [hKLo]) hs13pos.le
    nlinarith only [h1, hs13Lo_r, hs13Hi_r]
  have hFac : (6657 / 100000 : ℝ) * c13 ^ 2 ≤ s13 * ((s12 / c12) * (c23 / s23) - s13) := by
    have hc13Hi : c13 ^ 2 ≤ 9797 / 10000 := by linarith only [hs13Lo, Real.cos_sq_add_sin_sq (y 5)]
    linarith only [hQuad, mul_le_mul_of_nonneg_left hc13Hi (show (0 : ℝ) ≤ 6657 / 100000 by norm_num)]
  have hm1_ge : (6657 / 100000 : ℝ) * y 2 ≤ y 0 := by
    linarith only [(a2_eq1_ratio_bounds hy).1, mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hc13pos)).mpr hFac) hm3pos.le]
  have hm1sqLo : (331 / 100000 : ℝ) ^ 2 < y 0 ^ 2 := by
    have hsq : (6657 / 100000 : ℝ) ^ 2 * y 2 ^ 2 ≤ y 0 ^ 2 := by
      linarith only [mul_le_mul hm1_ge hm1_ge (by positivity) hm1pos.le,
        show (6657 / 100000 : ℝ) * y 2 * ((6657 / 100000) * y 2) = (6657 / 100000) ^ 2 * y 2 ^ 2 by ring]
    linarith only [hsq, mul_le_mul_of_nonneg_left
      (show y 0 ^ 2 + 2463 / 1000000 ≤ y 2 ^ 2 by dsimp only [dm31] at hdm31Lo; linarith only [hdm31Lo])
      (show (0 : ℝ) ≤ (6657 / 100000) ^ 2 by norm_num)]
  have h1 := lt_of_sq_lt_sq_of_nonneg hm1pos.le hm1sqLo
  have h2 := lt_of_sq_lt_sq_of_nonneg hm2pos.le (a := 947 / 100000) (by dsimp only [dm21] at hdmCase; linarith only [hm1sqLo, hdmCase])
  have h3 := lt_of_sq_lt_sq_of_nonneg hm3pos.le (a := 4973 / 100000) (by dsimp only [dm31] at hdm31Lo; linarith only [hm1sqLo, hdm31Lo])
  exact ⟨h1, by linarith only [h1, h2, h3]⟩

private lemma a2_nufit60_ic24_upper_bounds
    {y : Obs 9} (hy : y ∈ A2PhysicalLocus) (hOsc : ClearsNuFIT60IC24OscPhys y) :
    y 0 < 808 / 100000 ∧ y 0 + y 1 + y 2 < 716 / 10000 := by
  rcases a2_predicts_zero_mbb hy with ⟨hEE, _, hETau⟩
  rcases a2_phaseFree_ratio_bounds hEE hETau hOsc with ⟨_, hRatioHi, hm1sq⟩
  rcases hy.1 with ⟨hm1pos, _, hm3pos, h3l, h3u, h4l, h4u, h5l, h5u, _⟩
  rcases hOsc with ⟨_, ⟨hdm21Lo, hdm21Hi⟩, ⟨hdm31Lo, hdm31Hi⟩, ⟨_, hs12Hi⟩, ⟨hs23Lo, _⟩, ⟨_, hs13Hi⟩⟩
  have ⟨hs12pos, hc12pos⟩ := trig_pos_Ioo h3l h3u; have ⟨hs23pos, hc23pos⟩ := trig_pos_Ioo h4l h4u
  have ⟨hs13pos, hc13pos⟩ := trig_pos_Ioo h5l h5u
  set s12 := Real.sin (y 3); set c12 := Real.cos (y 3); set s23 := Real.sin (y 4)
  set c23 := Real.cos (y 4); set s13 := Real.sin (y 5); set c13 := Real.cos (y 5)
  have hcot23 : c23 / s23 ≤ 11397 / 10000 := div_le_of_sq (d := 565 / 1000) hs23pos (by norm_num)
    (by linarith only [hs23Lo, Real.cos_sq_add_sin_sq (y 4)]) hs23Lo (by norm_num)
  have hs13u : s13 ≤ 15525 / 100000 := le_of_sq_le_sq_of_nonneg (by norm_num) (by linarith only [hs13Hi])
  have hs13c13 : s13 / c13 ^ 2 ≤ 15525 / 97590 := by
    have hc13Lo : (9759 / 10000 : ℝ) ≤ c13 ^ 2 := by linarith only [hs13Hi, Real.cos_sq_add_sin_sq (y 5)]
    rw [div_le_iff₀ (sq_pos_of_pos hc13pos)]
    linarith only [hs13u, mul_le_mul_of_nonneg_left hc13Lo (show (0 : ℝ) ≤ 15525 / 97590 by norm_num)]
  have hEq1M1 : ∀ tCap fac mCap : ℝ, s12 / c12 ≤ tCap →
      (15525 / 97590 : ℝ) * (tCap * (11397 / 10000) + 15525 / 100000) ≤ fac →
      0 ≤ tCap → 0 ≤ fac → fac ^ 2 < 1 →
      fac ^ 2 * (2606 / 1000000) < (1 - fac ^ 2) * mCap ^ 2 → y 0 ^ 2 < mCap ^ 2 := by
    intro tCap fac mCap htCap hfac ht0 hfac0 hfacLt hcrit
    have hprod := mul_le_mul htCap hcot23 (by positivity) ht0
    have hfac' : (s13 / c13 ^ 2) * ((s12 / c12) * (c23 / s23) + s13) ≤ fac := by
      linarith only [hfac, mul_le_mul hs13c13 (show (s12 / c12) * (c23 / s23) + s13 ≤
        tCap * (11397 / 10000) + 15525 / 100000 by linarith only [hprod, hs13u]) (by positivity) (by norm_num)]
    have hm1_le : y 0 ≤ fac * y 2 := by linarith only [(a2_eq1_ratio_bounds hy).2, mul_le_mul_of_nonneg_left hfac' hm3pos.le]
    have hsq : y 0 ^ 2 ≤ fac ^ 2 * y 2 ^ 2 := by
      linarith only [mul_le_mul hm1_le hm1_le hm1pos.le (by positivity),
        show fac * y 2 * (fac * y 2) = fac ^ 2 * y 2 ^ 2 by ring]
    nlinarith only [hsq, hfacLt, hcrit, mul_le_mul_of_nonneg_left
      (show y 2 ^ 2 ≤ y 0 ^ 2 + 2606 / 1000000 by linarith only [hdm31Hi]) (sq_nonneg fac)]
  have ht12 : s12 / c12 ≤ 7258 / 10000 := div_le_of_sq (e := 655 / 1000) hc12pos (by norm_num) hs12Hi
    (by linarith only [hs12Hi, Real.cos_sq_add_sin_sq (y 3)]) (by norm_num)
  refine ⟨lt_of_sq_lt_sq_of_nonneg (by norm_num) (hEq1M1 (7258 / 10000) (15630 / 100000) (808 / 100000)
    ht12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)), ?_⟩
  rcases le_or_gt (s12 ^ 2) (334 / 1000) with hs12Case | hs12Case
  · have ht12_1 : s12 / c12 ≤ 7082 / 10000 := div_le_of_sq (e := 666 / 1000) hc12pos (by norm_num) hs12Case
      (by linarith only [hs12Case, Real.cos_sq_add_sin_sq (y 3)]) (by norm_num)
    have hm1sq1 := hEq1M1 (7082 / 10000) (15317 / 100000) (792 / 100000) ht12_1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := lt_of_sq_lt_sq_of_nonneg (by norm_num) hm1sq1
    have h2 := lt_of_sq_lt_sq_of_nonneg (a := y 1) (b := 1197 / 100000) (by norm_num) (by linarith only [hm1sq1, hdm21Hi])
    have h3 := lt_of_sq_lt_sq_of_nonneg (a := y 2) (b := 5166 / 100000) (by norm_num) (by linarith only [hm1sq1, hdm31Hi])
    linarith only [h1, h2, h3]
  set dm21 : ℝ := y 1 ^ 2 - y 0 ^ 2; set dm31 : ℝ := y 2 ^ 2 - y 0 ^ 2
  have hprod := mul_le_mul_of_nonneg_left hs12Case.le (show 0 ≤ dm21 by linarith only [hdm21Lo])
  let U1 : ℝ := (2606 / 1000000) * (34637 / 1000000) - dm21 * (334 / 1000) * (1 + 34637 / 1000000)
  let U2 : ℝ := U1 + dm21; let U3 : ℝ := U1 + 2606 / 1000000
  have hU1_ge : y 0 ^ 2 ≤ U1 := by
    have hnn : 0 ≤ dm31 - dm21 * s12 ^ 2 := by
      linarith only [hdm31Lo, hdm21Hi, mul_le_mul_of_nonneg_left hs12Hi (show 0 ≤ dm21 by linarith only [hdm21Lo])]
    have h2 := mul_le_mul_of_nonneg_right (show dm31 - dm21 * s12 ^ 2 ≤
      (2606 / 1000000 : ℝ) - dm21 * (334 / 1000) by linarith only [hdm31Hi, hprod]) (show (0 : ℝ) ≤ 34637 / 1000000 by norm_num)
    dsimp only [U1]; linarith only [hm1sq, mul_le_mul_of_nonneg_left hRatioHi hnn, h2, hprod]
  have hT1 := linear_upper_of_sq_le (r := 800 / 100000) (by norm_num) hU1_ge
  have hT2 := linear_upper_of_sq_le (r := 1190 / 100000) (by norm_num) (show y 1 ^ 2 ≤ U2 by dsimp only [U2, dm21]; linarith only [hU1_ge])
  have hT3 := linear_upper_of_sq_le (r := 5166 / 100000) (by norm_num) (show y 2 ^ 2 ≤ U3 by dsimp only [U3, dm31]; linarith only [hU1_ge, hdm31Hi])
  dsimp only [U1, U2, U3] at hT1 hT2 hT3; ring_nf at hT1 hT2 hT3; linarith only [hT1, hT2, hT3, hdm21Lo, hdm21Hi]

/-! ## 3. Main Theorems: `A₂` Sharp Window, DESI DR2 Sliver, and Combined Master Theorem -/

/-- **Sharp `A₂` Mass Window on the NuFIT 6.0 IC24 3σ Box:**
Every `y ∈ A2PhysicalLocus` clearing `ClearsNuFIT60IC24OscPhys` satisfies
`0.00331 < m₁ < 0.00808 eV` and `0.0625 < Σm_ν < 0.0716 eV`. -/
theorem a2_nufit60_ic24_sharp_m1_and_sum_bound
    {y : Obs 9} (hy : y ∈ A2PhysicalLocus) (hOsc : ClearsNuFIT60IC24OscPhys y) :
    ((331 / 100000 : ℝ) < y 0 ∧ y 0 < 808 / 100000) ∧
    ((625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < 716 / 10000) :=
  ⟨⟨(a2_nufit60_ic24_lower_bounds hy hOsc).1, (a2_nufit60_ic24_upper_bounds hy hOsc).1⟩,
   ⟨(a2_nufit60_ic24_lower_bounds hy hOsc).2, (a2_nufit60_ic24_upper_bounds hy hOsc).2⟩⟩

/-- **DESI DR2 ΛCDM Sliver Theorem for `A₂`:**
Every `A₂` solution clearing NuFIT 6.0 IC24 and DESI DR2 (`< 0.0642 eV`, `arXiv:2503.14744`) lies
in `(0.0625, 0.0642) eV`, removing strictly more than `81%` (`74/91`) of `A₂`'s `(0.0625, 0.0716) eV`
oscillation-allowed window while leaving the surviving witness `a2DR2PhysWitness` inside the sliver. -/
theorem a2_desi_dr2_sliver_fraction :
    (∀ y ∈ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
      (625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv) ∧
    ((625 / 10000 : ℝ) < desiDR2MassSumBoundEv ∧ desiDR2MassSumBoundEv < 716 / 10000 ∧
      (81 / 100 : ℝ) < (716 / 10000 - desiDR2MassSumBoundEv) / (716 / 10000 - 625 / 10000)) ∧
    (a2DR2PhysWitness ∈ A2PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a2DR2PhysWitness ∧
      (625 / 10000 : ℝ) < a2DR2PhysWitness 0 + a2DR2PhysWitness 1 + a2DR2PhysWitness 2 ∧
      a2DR2PhysWitness 0 + a2DR2PhysWitness 1 + a2DR2PhysWitness 2 < desiDR2MassSumBoundEv) := by
  have hSliver : ∀ y ∈ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
      (625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv := fun y hy hDR2 =>
    ⟨(a2_nufit60_ic24_sharp_m1_and_sum_bound hy (clearsOsc_of_clearsDESIDR2 hDR2)).2.1, hDR2.2.2.2.2.2.2⟩
  have hWit := a2DR2PhysWitness_clears_desi_dr2_and_dr1
  refine ⟨hSliver, ?_, hWit.1, hWit.2.1, hSliver a2DR2PhysWitness hWit.1 hWit.2.1⟩
  unfold desiDR2MassSumBoundEv; norm_num

private lemma a1_predicts_zero_mbb {y : Obs 9} (hy : y ∈ A1PhysicalLocus) : ‖a1MEE y‖ = 0 := by
  have h0 := congrFun hy.2 0; have h1 := congrFun hy.2 1
  simp only [a1ConstraintMap, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hEE : a1MEE y = 0 := Complex.ext (by simpa using h0) (by simpa using h1)
  simp [hEE]

/-- **Master Theorem for Both Surviving Two-Zero Majorana Textures (`A₁` and `A₂`):**
Packages both NuFIT 6.0 IC24 mass-sum windows (`(0.0631, 0.0724) eV` for `A₁`, `(0.0625, 0.0716) eV`
for `A₂`), DESI DR2 ΛCDM cuts (`> 88%` and `> 81%`), surviving witnesses, and the unified bound
`0.0625 < Σm_ν < 0.0642 eV` with `m_{ββ} = ‖M_{ee}‖ = 0` on `A1PhysicalLocus ∪ A2PhysicalLocus`. -/
theorem both_surviving_twoZero_sharp_windows_and_desi_dr2 :
    (∀ y ∈ A1PhysicalLocus, ClearsNuFIT60IC24OscPhys y →
      (631 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < 724 / 10000) ∧
    ((88 / 100 : ℝ) < (724 / 10000 - desiDR2MassSumBoundEv) / (724 / 10000 - 631 / 10000)) ∧
    (a1DR2PhysWitness ∈ A1PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a1DR2PhysWitness ∧
      (631 / 10000 : ℝ) < a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 ∧
      a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 < desiDR2MassSumBoundEv) ∧
    (∀ y ∈ A2PhysicalLocus, ClearsNuFIT60IC24OscPhys y →
      (625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < 716 / 10000) ∧
    ((81 / 100 : ℝ) < (716 / 10000 - desiDR2MassSumBoundEv) / (716 / 10000 - 625 / 10000)) ∧
    (a2DR2PhysWitness ∈ A2PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a2DR2PhysWitness ∧
      (625 / 10000 : ℝ) < a2DR2PhysWitness 0 + a2DR2PhysWitness 1 + a2DR2PhysWitness 2 ∧
      a2DR2PhysWitness 0 + a2DR2PhysWitness 1 + a2DR2PhysWitness 2 < desiDR2MassSumBoundEv) ∧
    (∀ y ∈ A1PhysicalLocus ∪ A2PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
      (625 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv ∧
      ‖a1MEE y‖ = 0) := by
  have hA1 := a1_desi_dr2_sliver_fraction; have hA2 := a2_desi_dr2_sliver_fraction
  refine ⟨fun y hy hOsc => (a1_nufit60_ic24_sharp_m1_and_sum_lower_bound hy hOsc).2,
    hA1.2.1.2.2, hA1.2.2,
    fun y hy hOsc => (a2_nufit60_ic24_sharp_m1_and_sum_bound hy hOsc).2,
    hA2.2.1.2.2, hA2.2.2, ?_⟩
  rintro y (hy1 | hy2) hDR2
  · have hS := hA1.1 y hy1 hDR2; exact ⟨by linarith only [hS.1], hS.2, a1_predicts_zero_mbb hy1⟩
  · have hS := hA2.1 y hy2 hDR2; exact ⟨hS.1, hS.2, (a2_predicts_zero_mbb hy2).2.1⟩

end
end EverythingIsALie.Foundations.Parameters