/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.CorePhysicsParameters

/-!
# Sharp Mass-Sum Window for the Two-Zero `A₁` Neutrino Texture

For the two-zero Majorana texture `A₁` (`M_{ee} = M_{eμ} = 0`), eliminating the second and first
complex mass entries against `m₃ e^{iα₃₁}` produces two exact modulus equations whose `cos δ`
interference terms have equal magnitude and opposite sign. Summing them cancels `δ`, `α₂₁`, and
`α₃₁` identically, yielding the exact closed-form identity (`a1_exact_m1_sq_identity`):

`m₁² (c₁₃⁴ c₂₃² - s₁₃² (s₂₃² + c₂₃² s₁₃²)) = Δm²₃₁ s₁₃² (s₂₃² + c₂₃² s₁₃²) - Δm²₂₁ s₁₂² c₁₃⁴ c₂₃²`.

Across the NuFIT 6.0 IC24 3σ normal-ordering oscillation box (`ClearsNuFIT60IC24OscPhys`):
1. `a1_nufit60_ic24_sharp_m1_and_sum_lower_bound` proves `0.00369 < m₁ < 0.00838 eV` and
   `0.0631 < Σm_ν < 0.0724 eV` for every point on `A1PhysicalLocus` clearing the oscillation box.
2. `a1_desi_dr2_sliver_fraction` combines this exact `(0.0631, 0.0724) eV` window with the 2025
   DESI DR2 + CMB ΛCDM 95% CL bound `Σm_ν < 0.0642 eV` (`arXiv:2503.14744`): DESI DR2 removes more
   than `88%` (`82/93`) of `A₁`'s oscillation-allowed window under ΛCDM, leaving only the sliver
   `(0.0631, 0.0642) eV`, which still contains the explicit witness `a1DR2PhysWitness`.
-/

namespace EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Data
noncomputable section

private lemma cis_normSq_eq_one (φ : ℝ) : Complex.normSq (cis φ) = 1 := by
  simp only [cis, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  linarith [Real.cos_sq_add_sin_sq φ]

private lemma pmns_cofactor_12 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) :
    pmnsU1 θ₁₂ θ₁₃ * pmnsV2 θ₁₂ θ₂₃ θ₁₃ δ - pmnsU2 θ₁₂ θ₁₃ * pmnsV1 θ₁₂ θ₂₃ θ₁₃ δ =
      ((Real.cos θ₁₃ * Real.cos θ₂₃ : ℝ) : ℂ) := by
  apply Complex.ext <;> simp only [pmnsU1, pmnsU2, pmnsV1, pmnsV2, cis, Complex.sub_re,
    Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.neg_im]
  · linear_combination Real.cos θ₁₃ * Real.cos θ₂₃ * Real.cos_sq_add_sin_sq θ₁₂
  · ring

private lemma pmns_cofactor_23 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) :
    pmnsU2 θ₁₂ θ₁₃ * pmnsV3 θ₂₃ θ₁₃ - pmnsU3 θ₁₃ δ * pmnsV2 θ₁₂ θ₂₃ θ₁₃ δ =
      ((Real.sin θ₁₂ * Real.sin θ₂₃ : ℝ) : ℂ) -
      ((Real.cos θ₁₂ * Real.cos θ₂₃ * Real.sin θ₁₃ : ℝ) : ℂ) * cis (-δ) := by
  apply Complex.ext <;> simp only [pmnsU2, pmnsU3, pmnsV2, pmnsV3, cis, Complex.sub_re,
    Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im, Real.cos_neg, Real.sin_neg]
  · linear_combination Real.sin θ₁₂ * Real.sin θ₂₃ * Real.cos_sq_add_sin_sq θ₁₃ +
      Real.sin θ₁₂ * Real.sin θ₂₃ * Real.sin θ₁₃ ^ 2 * Real.cos_sq_add_sin_sq δ
  · ring

private lemma pmns_cofactor_31 (θ₁₂ θ₂₃ θ₁₃ δ : ℝ) :
    pmnsU3 θ₁₃ δ * pmnsV1 θ₁₂ θ₂₃ θ₁₃ δ - pmnsU1 θ₁₂ θ₁₃ * pmnsV3 θ₂₃ θ₁₃ =
      -((Real.cos θ₁₂ * Real.sin θ₂₃ : ℝ) : ℂ) -
      ((Real.sin θ₁₂ * Real.cos θ₂₃ * Real.sin θ₁₃ : ℝ) : ℂ) * cis (-δ) := by
  apply Complex.ext <;> simp only [pmnsU1, pmnsU3, pmnsV1, pmnsV3, cis, Complex.sub_re,
    Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.neg_im,
    Real.cos_neg, Real.sin_neg]
  · linear_combination -Real.cos θ₁₂ * Real.sin θ₂₃ * Real.cos_sq_add_sin_sq θ₁₃ -
      Real.cos θ₁₂ * Real.sin θ₂₃ * Real.sin θ₁₃ ^ 2 * Real.cos_sq_add_sin_sq δ
  · ring

private lemma normSq_real_sub_cis (a b δ : ℝ) :
    Complex.normSq ((a : ℂ) - (b : ℂ) * cis (-δ)) = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos δ := by
  simp only [Complex.normSq_apply, cis, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.add_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im,
    Complex.add_im, Real.cos_neg, Real.sin_neg]
  linear_combination b ^ 2 * Real.cos_sq_add_sin_sq δ

private lemma normSq_neg_real_sub_cis (a b δ : ℝ) :
    Complex.normSq (-(a : ℂ) - (b : ℂ) * cis (-δ)) = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos δ := by
  simp only [Complex.normSq_apply, cis, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.add_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im,
    Complex.neg_im, Complex.mul_im, Complex.add_im, Real.cos_neg, Real.sin_neg]
  linear_combination b ^ 2 * Real.cos_sq_add_sin_sq δ

private lemma a1MEE_and_a1MEMu_eq_zero {y : Obs 9} (hy : a1ConstraintMap y = 0) :
    a1MEE y = 0 ∧ a1MEMu y = 0 := by
  have h0 := congrFun hy 0; have h1 := congrFun hy 1
  have h2 := congrFun hy 2; have h3 := congrFun hy 3
  simp only [a1ConstraintMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at h0 h1 h2 h3
  exact ⟨Complex.ext (by simpa using h0) (by simpa using h1),
    Complex.ext (by simpa using h2) (by simpa using h3)⟩

/-- Eliminating `m₂ e^{iα₂₁}` from `M_{ee} = M_{eμ} = 0` and taking squared moduli gives the exact
`m₁²` versus `m₃²` relation, with negative `cos δ` interference. -/
theorem a1_eq1_normSq {y : Obs 9} (hEE : a1MEE y = 0) (hEMu : a1MEMu y = 0) :
    y 0 ^ 2 * (Real.cos (y 3) ^ 2 * Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2) =
      y 2 ^ 2 * Real.sin (y 5) ^ 2 *
        (Real.sin (y 3) ^ 2 * Real.sin (y 4) ^ 2 +
         Real.cos (y 3) ^ 2 * Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2 -
         2 * Real.sin (y 3) * Real.cos (y 3) * Real.sin (y 4) * Real.cos (y 4) *
           Real.sin (y 5) * Real.cos (y 6)) := by
  have hElim :
      pmnsU1 (y 3) (y 5) *
          (pmnsU1 (y 3) (y 5) * pmnsV2 (y 3) (y 4) (y 5) (y 6) -
           pmnsU2 (y 3) (y 5) * pmnsV1 (y 3) (y 4) (y 5) (y 6)) * (y 0 : ℂ) =
      pmnsU3 (y 5) (y 6) *
          (pmnsU2 (y 3) (y 5) * pmnsV3 (y 4) (y 5) -
           pmnsU3 (y 5) (y 6) * pmnsV2 (y 3) (y 4) (y 5) (y 6)) * ((y 2 : ℂ) * cis (y 8)) := by
    unfold a1MEE at hEE; unfold a1MEMu at hEMu
    linear_combination pmnsV2 (y 3) (y 4) (y 5) (y 6) * hEE - pmnsU2 (y 3) (y 5) * hEMu
  have hns := congrArg Complex.normSq hElim
  rw [pmns_cofactor_12, pmns_cofactor_23] at hns
  simp only [map_mul, pmnsU1, pmnsU3, Complex.normSq_ofReal, cis_normSq_eq_one, mul_one,
    normSq_real_sub_cis] at hns
  linear_combination hns

/-- Eliminating `m₁` from `M_{ee} = M_{eμ} = 0` and taking squared moduli gives the exact `m₂²`
versus `m₃²` relation, with positive `cos δ` interference equal in magnitude to `a1_eq1_normSq`. -/
theorem a1_eq2_normSq {y : Obs 9} (hEE : a1MEE y = 0) (hEMu : a1MEMu y = 0) :
    y 1 ^ 2 * (Real.sin (y 3) ^ 2 * Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2) =
      y 2 ^ 2 * Real.sin (y 5) ^ 2 *
        (Real.cos (y 3) ^ 2 * Real.sin (y 4) ^ 2 +
         Real.sin (y 3) ^ 2 * Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2 +
         2 * Real.sin (y 3) * Real.cos (y 3) * Real.sin (y 4) * Real.cos (y 4) *
           Real.sin (y 5) * Real.cos (y 6)) := by
  have hElim :
      pmnsU2 (y 3) (y 5) *
          (pmnsU1 (y 3) (y 5) * pmnsV2 (y 3) (y 4) (y 5) (y 6) -
           pmnsU2 (y 3) (y 5) * pmnsV1 (y 3) (y 4) (y 5) (y 6)) * ((y 1 : ℂ) * cis (y 7)) =
      pmnsU3 (y 5) (y 6) *
          (pmnsU3 (y 5) (y 6) * pmnsV1 (y 3) (y 4) (y 5) (y 6) -
           pmnsU1 (y 3) (y 5) * pmnsV3 (y 4) (y 5)) * ((y 2 : ℂ) * cis (y 8)) := by
    unfold a1MEE at hEE; unfold a1MEMu at hEMu
    linear_combination pmnsU1 (y 3) (y 5) * hEMu - pmnsV1 (y 3) (y 4) (y 5) (y 6) * hEE
  have hns := congrArg Complex.normSq hElim
  rw [pmns_cofactor_12, pmns_cofactor_31] at hns
  simp only [map_mul, pmnsU2, pmnsU3, Complex.normSq_ofReal, cis_normSq_eq_one, mul_one,
    normSq_neg_real_sub_cis] at hns
  linear_combination hns

/-- **Exact Phase-Free `A₁` Mass-Squared Identity (`a1_exact_m1_sq_identity`):**
Summing the two modulus equations cancels `δ`, `α₂₁`, and `α₃₁` identically, determining `m₁²`
linearly from the oscillation parameters `(θ₁₂, θ₂₃, θ₁₃, Δm²₂₁, Δm²₃₁)` alone. -/
theorem a1_exact_m1_sq_identity {y : Obs 9} (hEE : a1MEE y = 0) (hEMu : a1MEMu y = 0) :
    y 0 ^ 2 * (Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2 -
        Real.sin (y 5) ^ 2 * (Real.sin (y 4) ^ 2 + Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2)) =
      (y 2 ^ 2 - y 0 ^ 2) *
        (Real.sin (y 5) ^ 2 * (Real.sin (y 4) ^ 2 + Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2)) -
      (y 1 ^ 2 - y 0 ^ 2) * (Real.sin (y 3) ^ 2 * Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2) := by
  have h1 := a1_eq1_normSq hEE hEMu; have h2 := a1_eq2_normSq hEE hEMu
  have h12 : Real.cos (y 3) ^ 2 + Real.sin (y 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq (y 3)
  linear_combination h1 + h2 -
    y 0 ^ 2 * Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2 * h12 +
    y 2 ^ 2 * Real.sin (y 5) ^ 2 * Real.sin (y 4) ^ 2 * h12 +
    y 2 ^ 2 * Real.sin (y 5) ^ 4 * Real.cos (y 4) ^ 2 * h12

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by nlinarith

private lemma lt_of_sq_lt_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) :
    a < b := by nlinarith

/-- Secant-line lower bound on `√x` without invoking `Real.sqrt`: for `m ≥ 0` and `x ∈ [p², q²]`
with `x ≤ m²`, we have `(x + p q) / (p + q) ≤ m`. -/
private lemma linear_lower_of_sq_ge {m x p q : ℝ}
    (hm : 0 ≤ m) (hp : 0 < p) (hq : 0 < q)
    (hxlo : p ^ 2 ≤ x) (hxhi : x ≤ q ^ 2) (hmx : x ≤ m ^ 2) :
    (x + p * q) / (p + q) ≤ m := by
  have h1 : (x + p * q) ^ 2 ≤ x * (p + q) ^ 2 := by nlinarith
  have h2 : (x + p * q) ^ 2 ≤ (m * (p + q)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmx (sq_nonneg (p + q))
    linarith [show m ^ 2 * (p + q) ^ 2 = (m * (p + q)) ^ 2 by ring]
  exact (div_le_iff₀ (add_pos hp hq)).mpr
    (le_of_sq_le_sq_of_nonneg (mul_nonneg hm (add_pos hp hq).le) h2)

private lemma a1_nufit60_ic24_lower_bounds
    {y : Obs 9} (hEE : a1MEE y = 0) (hEMu : a1MEMu y = 0) (hOsc : ClearsNuFIT60IC24OscPhys y) :
    (369 / 100000 : ℝ) < y 0 ∧ (631 / 10000 : ℝ) < y 0 + y 1 + y 2 := by
  rcases hOsc with ⟨⟨hm1pos, hm12, hm23⟩, ⟨hdm21Lo, hdm21Hi⟩, ⟨hdm31Lo, _⟩, ⟨_, hs12Hi⟩,
    ⟨hs23Lo, hs23Hi⟩, ⟨hs13Lo, hs13Hi⟩⟩
  have hm2pos : 0 < y 1 := lt_trans hm1pos hm12; have hm3pos : 0 < y 2 := lt_trans hm2pos hm23
  have hc23sqLo : (415 / 1000 : ℝ) ≤ Real.cos (y 4) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (y 4)]
  have hc23sqHi : Real.cos (y 4) ^ 2 ≤ 565 / 1000 := by linarith [Real.cos_sq_add_sin_sq (y 4)]
  have hc13sqLo : (9759 / 10000 : ℝ) ≤ Real.cos (y 5) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (y 5)]
  have hc13sqHi : Real.cos (y 5) ^ 2 ≤ 9797 / 10000 := by linarith [Real.cos_sq_add_sin_sq (y 5)]
  let A : ℝ := Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2
  let B : ℝ := Real.sin (y 5) ^ 2 * (Real.sin (y 4) ^ 2 + Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2)
  have hA_lo : (9759 / 10000 : ℝ) ^ 2 * (415 / 1000) ≤ A := by
    have hc4 : (9759 / 10000 : ℝ) ^ 2 ≤ Real.cos (y 5) ^ 4 := by
      have := mul_le_mul hc13sqLo hc13sqLo (by norm_num) (by linarith)
      linarith [show Real.cos (y 5) ^ 2 * Real.cos (y 5) ^ 2 = Real.cos (y 5) ^ 4 by ring]
    exact mul_le_mul hc4 hc23sqLo (by norm_num) (by positivity)
  have hB_hi : B ≤ (241 / 10000 : ℝ) * (585 / 1000 + (565 / 1000) * (241 / 10000)) :=
    mul_le_mul hs13Hi
      (by linarith [mul_le_mul hc23sqHi hs13Hi (sq_nonneg _) (by norm_num)])
      (by positivity) (by norm_num)
  have hABpos : 0 < A - B := by
    linarith [show (241 / 10000 : ℝ) * (585 / 1000 + (565 / 1000) * (241 / 10000)) <
      (9759 / 10000 : ℝ) ^ 2 * (415 / 1000) by norm_num]
  have hRatio : (16997 / 1000000 : ℝ) ≤ B / (A - B) := by
    rw [le_div_iff₀ hABpos]
    have h1 : (203 / 10000 : ℝ) * Real.cos (y 5) ^ 4 ≤
        Real.sin (y 5) ^ 2 * (9797 / 10000 : ℝ) ^ 2 := by
      have hc4 : Real.cos (y 5) ^ 4 ≤ (9797 / 10000 : ℝ) ^ 2 := by
        have := mul_le_mul hc13sqHi hc13sqHi (sq_nonneg _) (by norm_num)
        linarith [show Real.cos (y 5) ^ 2 * Real.cos (y 5) ^ 2 = Real.cos (y 5) ^ 4 by ring]
      linarith [mul_le_mul hs13Lo hc4 (by positivity) (sq_nonneg _)]
    have h2 : (435 / 1000 + (565 / 1000) * (203 / 10000) : ℝ) * Real.cos (y 4) ^ 2 ≤
        (565 / 1000) * (Real.sin (y 4) ^ 2 + Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2) := by
      linarith [mul_le_mul hs23Lo hc23sqHi (sq_nonneg _) (sq_nonneg _),
        mul_le_mul_of_nonneg_left hs13Lo (sq_nonneg (Real.cos (y 4)))]
    have hBA : ((203 / 10000 : ℝ) * (435 / 1000 + (565 / 1000) * (203 / 10000))) * A ≤
        ((9797 / 10000 : ℝ) ^ 2 * (565 / 1000)) * B := by
      calc ((203 / 10000 : ℝ) * (435 / 1000 + (565 / 1000) * (203 / 10000))) * A
          = ((203 / 10000 : ℝ) * Real.cos (y 5) ^ 4) *
            ((435 / 1000 + (565 / 1000) * (203 / 10000)) * Real.cos (y 4) ^ 2) := by
              dsimp only [A]; ring
        _ ≤ (Real.sin (y 5) ^ 2 * (9797 / 10000 : ℝ) ^ 2) *
            ((565 / 1000) * (Real.sin (y 4) ^ 2 + Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((9797 / 10000 : ℝ) ^ 2 * (565 / 1000)) * B := by dsimp only [B]; ring
    have hBnn : 0 ≤ B := by positivity
    have hAnn : 0 ≤ A := by positivity
    linarith [show (16997 / 1000000 : ℝ) * ((9797 / 10000 : ℝ) ^ 2 * (565 / 1000)) <
      (1 + 16997 / 1000000) * ((203 / 10000 : ℝ) * (435 / 1000 + (565 / 1000) * (203 / 10000))) by
        norm_num,
      mul_le_mul_of_nonneg_left hBA (show (0 : ℝ) ≤ 1 / ((9797 / 10000 : ℝ) ^ 2 * (565 / 1000)) by
        norm_num)]
  let dm21 : ℝ := y 1 ^ 2 - y 0 ^ 2; let dm31 : ℝ := y 2 ^ 2 - y 0 ^ 2
  have hid : y 0 ^ 2 * (A - B) = dm31 * B - dm21 * Real.sin (y 3) ^ 2 * A := by
    dsimp only [A, B, dm21, dm31]; linear_combination a1_exact_m1_sq_identity hEE hEMu
  have hm1sq_eq : y 0 ^ 2 = (dm31 - dm21 * Real.sin (y 3) ^ 2) * (B / (A - B)) -
      dm21 * Real.sin (y 3) ^ 2 := by
    have hne : A - B ≠ 0 := hABpos.ne'; field_simp [hne]; linarith
  let L1 : ℝ := (2463 / 1000000) * (16997 / 1000000) - dm21 * (345 / 1000) * (1 + 16997 / 1000000)
  let L2 : ℝ := L1 + dm21; let L3 : ℝ := L1 + 2463 / 1000000
  have hL1_le : L1 ≤ y 0 ^ 2 := by
    have hprod := mul_le_mul_of_nonneg_left hs12Hi (show 0 ≤ dm21 by linarith)
    have hdiff_lo : (2463 / 1000000 : ℝ) - dm21 * (345 / 1000) ≤
        dm31 - dm21 * Real.sin (y 3) ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hdiff_lo (show (0 : ℝ) ≤ 16997 / 1000000 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hRatio (show 0 ≤ dm31 - dm21 * Real.sin (y 3) ^ 2 by linarith)
    dsimp only [L1]; linarith
  have hL2_le : L2 ≤ y 1 ^ 2 := by dsimp only [L2, dm21]; linarith
  have hL3_le : L3 ≤ y 2 ^ 2 := by dsimp only [L3, dm31]; linarith
  have hm1Lo : (369 / 100000 : ℝ) < y 0 :=
    lt_of_sq_lt_sq_of_nonneg hm1pos.le (by dsimp only [L1] at hL1_le; linarith)
  have hSec1 := linear_lower_of_sq_ge hm1pos.le (p := 369 / 100000) (q := 420 / 100000) (by norm_num) (by norm_num) (by dsimp only [L1]; linarith) (by dsimp only [L1]; linarith) hL1_le
  have hSec2 := linear_lower_of_sq_ge hm2pos.le (p := 931 / 100000) (q := 971 / 100000) (by norm_num) (by norm_num) (by dsimp only [L2, L1]; linarith) (by dsimp only [L2, L1]; linarith) hL2_le
  have hSec3 := linear_lower_of_sq_ge hm3pos.le (p := 4976 / 100000) (q := 4981 / 100000) (by norm_num) (by norm_num) (by dsimp only [L3, L1]; linarith) (by dsimp only [L3, L1]; linarith) hL3_le
  have hSumLo : (631 / 10000 : ℝ) < y 0 + y 1 + y 2 := by
    have hdm : dm21 ≤ 805 / 10000000 := hdm21Hi
    dsimp only [L1, L2, L3] at hSec1 hSec2 hSec3; ring_nf at hSec1 hSec2 hSec3; linarith
  exact ⟨hm1Lo, hSumLo⟩

private lemma a1_nufit60_ic24_upper_bounds
    {y : Obs 9} (hy : y ∈ A1PhysicalLocus) (hOsc : ClearsNuFIT60IC24OscPhys y) :
    y 0 < 838 / 100000 ∧ y 0 + y 1 + y 2 < 724 / 10000 := by
  rcases a1MEE_and_a1MEMu_eq_zero hy.2 with ⟨hEE, hEMu⟩
  rcases hy.1 with ⟨hm1pos, hm2pos, hm3pos, h3l, h3u, h4l, h4u, h5l, h5u, _⟩
  rcases hOsc with ⟨_, ⟨_, hdm21Hi⟩, ⟨_, hdm31Hi⟩, ⟨_, hs12Hi⟩, ⟨_, hs23Hi⟩, ⟨_, hs13Hi⟩⟩
  set s12 := Real.sin (y 3); set c12 := Real.cos (y 3)
  set s23 := Real.sin (y 4); set c23 := Real.cos (y 4)
  set s13 := Real.sin (y 5); set c13 := Real.cos (y 5)
  have hs12pos : 0 < s12 := Real.sin_pos_of_pos_of_lt_pi h3l (by linarith [Real.pi_pos])
  have hc12pos : 0 < c12 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3u⟩
  have hs23pos : 0 < s23 := Real.sin_pos_of_pos_of_lt_pi h4l (by linarith [Real.pi_pos])
  have hc23pos : 0 < c23 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h4u⟩
  have hs13pos : 0 < s13 := Real.sin_pos_of_pos_of_lt_pi h5l (by linarith [Real.pi_pos])
  have hc13pos : 0 < c13 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h5u⟩
  have hc12sqLo : (655 / 1000 : ℝ) ≤ c12 ^ 2 := by linarith [Real.cos_sq_add_sin_sq (y 3)]
  have hc23sqLo : (415 / 1000 : ℝ) ≤ c23 ^ 2 := by linarith [Real.cos_sq_add_sin_sq (y 4)]
  have hc13sqLo : (9759 / 10000 : ℝ) ≤ c13 ^ 2 := by linarith [Real.cos_sq_add_sin_sq (y 5)]
  have hLinLe : y 0 * (c12 * c13 ^ 2 * c23) ≤ y 2 * (s13 * (s12 * s23 + c12 * c23 * s13)) := by
    have h1 : s12 ^ 2 * s23 ^ 2 + c12 ^ 2 * c23 ^ 2 * s13 ^ 2 -
        2 * s12 * c12 * s23 * c23 * s13 * Real.cos (y 6) ≤ (s12 * s23 + c12 * c23 * s13) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (y 6))
        (show 0 ≤ 2 * s12 * c12 * s23 * c23 * s13 by positivity)
      linarith [show (s12 * s23 + c12 * c23 * s13) ^ 2 =
        s12 ^ 2 * s23 ^ 2 + c12 ^ 2 * c23 ^ 2 * s13 ^ 2 + 2 * s12 * c12 * s23 * c23 * s13 by ring]
    have hsq : (y 0 * (c12 * c13 ^ 2 * c23)) ^ 2 ≤
        (y 2 * (s13 * (s12 * s23 + c12 * c23 * s13))) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ y 2 ^ 2 * s13 ^ 2 by positivity)
      have heq1' : y 0 ^ 2 * (c12 ^ 2 * c13 ^ 4 * c23 ^ 2) =
          y 2 ^ 2 * s13 ^ 2 * (s12 ^ 2 * s23 ^ 2 + c12 ^ 2 * c23 ^ 2 * s13 ^ 2 -
            2 * s12 * c12 * s23 * c23 * s13 * Real.cos (y 6)) := by
        simpa only [s12, c12, s23, c23, s13, c13] using a1_eq1_normSq hEE hEMu
      linarith [show (y 0 * (c12 * c13 ^ 2 * c23)) ^ 2 = y 0 ^ 2 * (c12 ^ 2 * c13 ^ 4 * c23 ^ 2) by ring,
        show (y 2 * (s13 * (s12 * s23 + c12 * c23 * s13))) ^ 2 =
          y 2 ^ 2 * s13 ^ 2 * (s12 * s23 + c12 * c23 * s13) ^ 2 by ring]
    exact le_of_sq_le_sq_of_nonneg (by positivity) hsq
  have ht12 : s12 / c12 ≤ 726 / 1000 := le_of_sq_le_sq_of_nonneg (by norm_num) (by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hc12pos)]
    linarith [mul_le_mul_of_nonneg_left hc12sqLo (show (0 : ℝ) ≤ (726 / 1000) ^ 2 by norm_num),
      show (345 / 1000 : ℝ) ≤ (726 / 1000) ^ 2 * (655 / 1000) by norm_num])
  have ht23 : s23 / c23 ≤ 1188 / 1000 := le_of_sq_le_sq_of_nonneg (by norm_num) (by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hc23pos)]
    linarith [mul_le_mul_of_nonneg_left hc23sqLo (show (0 : ℝ) ≤ (1188 / 1000) ^ 2 by norm_num),
      show (585 / 1000 : ℝ) ≤ (1188 / 1000) ^ 2 * (415 / 1000) by norm_num])
  have hs13u : s13 ≤ 1553 / 10000 := le_of_sq_le_sq_of_nonneg (by norm_num)
    (by linarith [show (241 / 10000 : ℝ) ≤ (1553 / 10000) ^ 2 by norm_num])
  have hs13c13 : s13 / c13 ^ 2 ≤ 1553 / 9759 := by
    rw [div_le_iff₀ (sq_pos_of_pos hc13pos)]
    linarith [mul_le_mul_of_nonneg_left hc13sqLo (show (0 : ℝ) ≤ 1553 / 9759 by norm_num)]
  have hm1_le : y 0 ≤ (16197 / 100000 : ℝ) * y 2 := by
    have hdiv : y 0 ≤ y 2 * ((s13 / c13 ^ 2) * ((s12 / c12) * (s23 / c23) + s13)) := by
      have hrew : y 2 * (s13 * (s12 * s23 + c12 * c23 * s13)) / (c12 * c13 ^ 2 * c23) =
          y 2 * ((s13 / c13 ^ 2) * ((s12 / c12) * (s23 / c23) + s13)) := by
        field_simp [hc12pos.ne', hc23pos.ne', hc13pos.ne']
      rw [← hrew]; exact (le_div_iff₀ (by positivity)).mpr hLinLe
    have hprod := mul_le_mul ht12 ht23 (by positivity) (by norm_num)
    have hfac : (s13 / c13 ^ 2) * ((s12 / c12) * (s23 / c23) + s13) ≤ 16197 / 100000 := by
      have := mul_le_mul hs13c13 (show (s12 / c12) * (s23 / c23) + s13 ≤
        (726 / 1000) * (1188 / 1000) + 1553 / 10000 by linarith) (by positivity) (by norm_num)
      linarith [show (1553 / 9759 : ℝ) * ((726 / 1000) * (1188 / 1000) + 1553 / 10000) ≤
        16197 / 100000 by norm_num]
    linarith [mul_le_mul_of_nonneg_left hfac hm3pos.le]
  have hm1sqHi : y 0 ^ 2 < (838 / 100000 : ℝ) ^ 2 := by
    have hsq : y 0 ^ 2 ≤ (16197 / 100000 : ℝ) ^ 2 * y 2 ^ 2 := by
      have := mul_le_mul hm1_le hm1_le hm1pos.le (by positivity)
      linarith [show (16197 / 100000 : ℝ) * y 2 * ((16197 / 100000) * y 2) =
        (16197 / 100000) ^ 2 * y 2 ^ 2 by ring]
    linarith [mul_le_mul_of_nonneg_left (show y 2 ^ 2 ≤ y 0 ^ 2 + 2606 / 1000000 by linarith)
      (show (0 : ℝ) ≤ (16197 / 100000) ^ 2 by norm_num)]
  exact ⟨lt_of_sq_lt_sq_of_nonneg (by norm_num) hm1sqHi, by
    have := lt_of_sq_lt_sq_of_nonneg (by norm_num) hm1sqHi
    have := lt_of_sq_lt_sq_of_nonneg (a := y 1) (b := 1228 / 100000) (by norm_num) (by linarith)
    have := lt_of_sq_lt_sq_of_nonneg (a := y 2) (b := 5174 / 100000) (by norm_num) (by linarith)
    linarith⟩

/-- **Sharp `A₁` Mass Window on the NuFIT 6.0 IC24 3σ Box:**
Every `y ∈ A1PhysicalLocus` clearing the NuFIT 6.0 IC24 normal-ordering oscillation box satisfies
`0.00369 < m₁ < 0.00838 eV` and `0.0631 < Σm_ν < 0.0724 eV`. -/
theorem a1_nufit60_ic24_sharp_m1_and_sum_lower_bound
    {y : Obs 9} (hy : y ∈ A1PhysicalLocus) (hOsc : ClearsNuFIT60IC24OscPhys y) :
    ((369 / 100000 : ℝ) < y 0 ∧ y 0 < 838 / 100000) ∧
    ((631 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < 724 / 10000) := by
  rcases a1MEE_and_a1MEMu_eq_zero hy.2 with ⟨hEE, hEMu⟩
  exact ⟨⟨(a1_nufit60_ic24_lower_bounds hEE hEMu hOsc).1, (a1_nufit60_ic24_upper_bounds hy hOsc).1⟩,
    ⟨(a1_nufit60_ic24_lower_bounds hEE hEMu hOsc).2, (a1_nufit60_ic24_upper_bounds hy hOsc).2⟩⟩

/-- **DESI DR2 ΛCDM Sliver Theorem for `A₁` (`a1_desi_dr2_sliver_fraction`):**
1. Every `A₁` solution clearing NuFIT 6.0 IC24 and DESI DR2 (`< 0.0642 eV`, `arXiv:2503.14744`)
   lies in the narrow sliver `(0.0631, 0.0642) eV`.
2. Relative to `A₁`'s exact oscillation-allowed window `(0.0631, 0.0724) eV`, DESI DR2 removes
   strictly more than `88%` (`82/93`) under ΛCDM.
3. The surviving sliver is non-empty: `a1DR2PhysWitness` (`Σm_ν ≈ 0.06399 eV`) lies on
   `A1PhysicalLocus`, clears `ClearsNuFIT60IC24DESIDR2Phys`, and satisfies `0.0631 < Σm_ν < 0.0642`. -/
theorem a1_desi_dr2_sliver_fraction :
    (∀ y ∈ A1PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
      (631 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv) ∧
    ((631 / 10000 : ℝ) < desiDR2MassSumBoundEv ∧
      desiDR2MassSumBoundEv < 724 / 10000 ∧
      (88 / 100 : ℝ) < (724 / 10000 - desiDR2MassSumBoundEv) / (724 / 10000 - 631 / 10000)) ∧
    (a1DR2PhysWitness ∈ A1PhysicalLocus ∧ ClearsNuFIT60IC24DESIDR2Phys a1DR2PhysWitness ∧
      (631 / 10000 : ℝ) < a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 ∧
      a1DR2PhysWitness 0 + a1DR2PhysWitness 1 + a1DR2PhysWitness 2 < desiDR2MassSumBoundEv) := by
  have hSliver : ∀ y ∈ A1PhysicalLocus, ClearsNuFIT60IC24DESIDR2Phys y →
      (631 / 10000 : ℝ) < y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 < desiDR2MassSumBoundEv := by
    intro y hy hDR2
    exact ⟨(a1_nufit60_ic24_sharp_m1_and_sum_lower_bound hy (clearsOsc_of_clearsDESIDR2 hDR2)).2.1,
      hDR2.2.2.2.2.2.2⟩
  have hWit := a1_desi_dr2_surviving_witness_and_window_cut
  refine ⟨hSliver, ?_, hWit.1, hWit.2.1, hSliver a1DR2PhysWitness hWit.1 hWit.2.1⟩
  unfold desiDR2MassSumBoundEv
  norm_num

end
end EverythingIsALie.Foundations.Parameters