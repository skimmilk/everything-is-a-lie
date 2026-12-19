/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DHurwitzNumbers
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LHopital

/-!
# Gross–Taylor Chiral `1 / N` String Expansion of 2D `U(N)` / `SU(N)` Yang–Mills Theory

Builds on `YangMills2DFrobeniusDim`, `YangMills2DYoungContentAndOmega`, and
`YangMills2DHurwitzNumbers` to establish the Gross–Taylor (1993) chiral string worldsheet
expansion on closed orientable surfaces `Σ_g`:

1. **Chiral `n`-box `U(N)` and `SU(N)` partition functions (`chiralSectorZ`, `chiralSectorSUNZ`):**
   exact `U(1)`-tube relation `chiralSectorSUNZ N n g lam = exp(+λ n² / (2 N²)) * chiralSectorZ N n g lam`
   and exact factored worldsheet form separating the Euler weight `N^{n(2 - 2g)}`, Nambu–Goto
   area `exp(-λ n / 2)`, symmetric-group weight `(d_R / n!)^{2 - 2g}`, `Ω_R(1 / N)^{2 - 2g}`,
   and branch-point exponential `exp(-λ κ_R / N)`.
2. **Exact convergent torus (`g = 1`) Hurwitz generating series (`chiralSectorZ_torus_eq_tsum_hurwitzSpectral`):**
   for EVERY `n`, EVERY `N ≥ max n 1`, and EVERY `'t Hooft` coupling `λ : ℝ`,
   `chiralSectorZ N n 1 λ = exp(-λ n / 2) * ∑' b, ((-λ)^b N^{χ_ws(n, 1, b)} / b!) * H^{spec}_{1, b}(n)`,
   specializing directly to the exact monodromy Hurwitz counts `hurwitzWeighted` for `n = 1, 2, 3`.
3. **General-genus `Σ_g` `1 / N` worldsheet asymptotics:**
   leading `N → ∞` limit (`hurwitzSpectral n g 0`), subleading `1 / N` limit
   (`((2 - 2g) - λ) * hurwitzSpectral n g 1`), and the exact `1 / N²` Gross–Taylor expansion
   for `n = 2` on all genera `g` separating the two-simple-branch-point and `Ω`-point terms,
   packaged in `yang_mills_2d_gross_taylor_string_master`.
-/

namespace EverythingIsALie.Bridge.YangMills2DGrossTaylor

open scoped BigOperators
open Filter Topology EverythingIsALie.Bridge.YangMills2DSUN

noncomputable section

/-! ### 1. Chiral Sector Partition Functions, Tube Factor, and Factored Worldsheet Form -/

/-- Chiral `n`-box `U(N)` 2D Yang–Mills partition function on `Σ_g` at `'t Hooft` coupling `lam`. -/
def chiralSectorZ (N n g : ℕ) (lam : ℝ) : ℝ :=
  ∑ R : YoungPart n,
    (suNWeylDimReal N (R.toFinN N)) ^ (2 - 2 * (g : ℤ)) *
      Real.exp (-(lam / (N : ℝ)) * uNCasimir N (R.toFinN N))

/-- Chiral `n`-box `SU(N)` 2D Yang–Mills partition function on `Σ_g` at `'t Hooft` coupling `lam`. -/
def chiralSectorSUNZ (N n g : ℕ) (lam : ℝ) : ℝ :=
  ∑ R : YoungPart n,
    (suNWeylDimReal N (R.toFinN N)) ^ (2 - 2 * (g : ℤ)) *
      Real.exp (-(lam / (N : ℝ)) * suNCasimir N (R.toFinN N))

/-- Area- and Euler-normalized chiral `n`-box `U(N)` partition function. -/
def normalizedChiralZ (N n g : ℕ) (lam : ℝ) : ℝ :=
  (N : ℝ) ^ (-worldsheetEulerChar n g 0) * Real.exp (lam * (n : ℝ) / 2) * chiralSectorZ N n g lam

/-- **Exact `SU(N)` vs `U(N)` `U(1)`-tube identity:**
`chiralSectorSUNZ N n g lam = exp(+λ n² / (2 N²)) * chiralSectorZ N n g lam`. -/
theorem chiralSectorSUNZ_eq_tube_mul_chiralSectorZ {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N)
    (g : ℕ) (lam : ℝ) :
    chiralSectorSUNZ N n g lam =
      Real.exp (lam * (n : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) * chiralSectorZ N n g lam := by
  unfold chiralSectorSUNZ chiralSectorZ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := R.sum_toFinN hn
  rw [suNCasimir_eq_uNCasimir_sub, hsum]
  have hexp : -(lam / (N : ℝ)) * (uNCasimir N (R.toFinN N) - (n : ℝ) ^ 2 / (2 * (N : ℝ))) =
      lam * (n : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) + -(lam / (N : ℝ)) * uNCasimir N (R.toFinN N) := by
    field_simp [hN0]; ring
  rw [hexp, Real.exp_add]; ring

/-- **Exact Gross–Taylor factored form of `chiralSectorZ`:**
separates the worldsheet Euler power `N^{n(2 - 2g)}`, Nambu–Goto area factor `exp(-λ n / 2)`,
symmetric-group weight `(d_R / n!)^{2 - 2g}`, `Ω_R(1 / N)^{2 - 2g}`, and branch-point exponential
`exp(-λ κ_R / N)` for every `n`, `g`, `N ≥ max n 1`, and `lam : ℝ`. -/
theorem chiralSectorZ_eq_factored {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) (g : ℕ) (lam : ℝ) :
    chiralSectorZ N n g lam =
      (N : ℝ) ^ (worldsheetEulerChar n g 0) * Real.exp (-lam * (n : ℝ) / 2) *
        ∑ R : YoungPart n,
          ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) *
            (omegaPoly R.val (1 / (N : ℝ))) ^ (2 - 2 * (g : ℤ)) *
            Real.exp (-(lam / (N : ℝ)) * (kappaYoung R.val : ℝ)) := by
  unfold chiralSectorZ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [suNWeylDimReal_eq_gross_taylor_omega hN (R.toFinN_antitone N),
    R.sum_toFinN hn, YoungPart.toFinN, symRepDim_padPart hn R.antitone,
    omegaFactor_padPart_eq_omegaPoly hn R.val, mul_zpow, mul_zpow,
    show ((N : ℝ) ^ n) ^ (2 - 2 * (g : ℤ)) = (N : ℝ) ^ (worldsheetEulerChar n g 0) by
      rw [← zpow_natCast (N : ℝ) n, ← zpow_mul, worldsheetEulerChar_unbranched],
    show -(lam / (N : ℝ)) * uNCasimir N (padPart N R.val) =
        -lam * (n : ℝ) / 2 + -(lam / (N : ℝ)) * (kappaYoung R.val : ℝ) by
      have h1 := thooft_uNCasimir_eq hN lam (padPart N R.val)
      rw [sum_padPart hn, R.sum_eq, kappaYoung_padPart hn] at h1
      linarith,
    Real.exp_add]
  ring

/-! ### 2. Exact Convergent Torus (`g = 1`) Gross–Taylor Hurwitz Series -/

/-- **EXACT TORUS (`g = 1`) CONVERGENT GROSS–TAYLOR HURWITZ SERIES:**
on `T²`, `chiralSectorZ N n 1 lam` equals the exact convergent generating series of spectral
Hurwitz numbers weighted by `(-λ)^b N^{χ_ws(n, 1, b)} / b!` for every `n`, `N ≥ max n 1`, and `lam`. -/
theorem chiralSectorZ_torus_eq_tsum_hurwitzSpectral {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    chiralSectorZ N n 1 lam =
      Real.exp (-lam * (n : ℝ) / 2) *
        ∑' b : ℕ, ((-lam) ^ b * (N : ℝ) ^ (worldsheetEulerChar n 1 b) / (b.factorial : ℝ)) *
          (hurwitzSpectral n 1 b : ℝ) := by
  rw [chiralSectorZ_eq_factored hN hn 1 lam]
  simp only [worldsheetEulerChar_unbranched, Nat.cast_one, mul_one, sub_self, mul_zero, zpow_zero,
    one_mul]
  congr 1
  have hhas : ∀ R : YoungPart n,
      HasSum (fun b : ℕ => (-(lam / (N : ℝ)) * (kappaYoung R.val : ℝ)) ^ b / (b.factorial : ℝ))
        (Real.exp (-(lam / (N : ℝ)) * (kappaYoung R.val : ℝ))) := fun R => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (YoungPart n))) fun R _ => hhas R
  rw [← hsum_all.tsum_eq]
  refine tsum_congr fun b => ?_
  unfold hurwitzSpectral
  simp only [Nat.cast_one, mul_one, sub_self, zpow_zero, one_mul, Rat.cast_sum, Rat.cast_pow,
    Rat.cast_intCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [worldsheetEulerChar_torus, zpow_neg, zpow_natCast, mul_pow,
    show -(lam / (N : ℝ)) = (-lam) * (N : ℝ)⁻¹ by ring, mul_pow]
  ring

theorem chiralSectorZ_torus_eq_tsum_hurwitzWeighted_n1 {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    chiralSectorZ N 1 1 lam =
      Real.exp (-lam / 2) *
        ∑' b : ℕ, ((-lam) ^ b * (N : ℝ) ^ (worldsheetEulerChar 1 1 b) / (b.factorial : ℝ)) *
          (hurwitzWeighted 1 1 b : ℝ) := by
  simpa [hurwitzWeighted_eq_spectral_n1] using chiralSectorZ_torus_eq_tsum_hurwitzSpectral hN hN lam

theorem chiralSectorZ_torus_eq_tsum_hurwitzWeighted_n2 {N : ℕ} (hN : 2 ≤ N) (lam : ℝ) :
    chiralSectorZ N 2 1 lam =
      Real.exp (-lam) *
        ∑' b : ℕ, ((-lam) ^ b * (N : ℝ) ^ (worldsheetEulerChar 2 1 b) / (b.factorial : ℝ)) *
          (hurwitzWeighted 2 1 b : ℝ) := by
  rw [chiralSectorZ_torus_eq_tsum_hurwitzSpectral (by omega : 1 ≤ N) hN lam]
  simp_rw [hurwitzWeighted_eq_spectral_n2]
  congr 2; push_cast; ring

theorem chiralSectorZ_torus_eq_tsum_hurwitzWeighted_n3 {N : ℕ} (hN : 3 ≤ N) (lam : ℝ) :
    chiralSectorZ N 3 1 lam =
      Real.exp (-lam * 3 / 2) *
        ∑' b : ℕ, ((-lam) ^ b * (N : ℝ) ^ (worldsheetEulerChar 3 1 b) / (b.factorial : ℝ)) *
          (hurwitzWeighted 3 1 b : ℝ) := by
  rw [chiralSectorZ_torus_eq_tsum_hurwitzSpectral (by omega : 1 ≤ N) hN lam]
  simp_rw [hurwitzWeighted_eq_spectral_n3]
  norm_num

/-! ### 3. General-Genus `Σ_g` `1 / N` Worldsheet Asymptotics and Exact `n = 2` `1 / N²` Expansion -/

private def termPoly {n : ℕ} (R : YoungPart n) (g : ℕ) (lam x : ℝ) : ℝ :=
  (omegaPoly R.val x) ^ (2 - 2 * (g : ℤ)) * Real.exp (-lam * (kappaYoung R.val : ℝ) * x)

private lemma termPoly_zero {n : ℕ} (R : YoungPart n) (g : ℕ) (lam : ℝ) :
    termPoly R g lam 0 = 1 := by
  simp [termPoly, omegaPoly_zero]

private lemma hasDerivAt_termPoly_zero {n : ℕ} (R : YoungPart n) (g : ℕ) (lam : ℝ) :
    HasDerivAt (termPoly R g lam) (((2 - 2 * (g : ℤ) : ℝ) - lam) * (kappaYoung R.val : ℝ)) 0 := by
  have hω : HasDerivAt (omegaPoly R.val) (kappaYoung R.val : ℝ) 0 := hasDerivAt_omegaPoly_zero R.val
  have hz : HasDerivAt (fun x : ℝ => (omegaPoly R.val x) ^ (2 - 2 * (g : ℤ)))
      (((2 - 2 * (g : ℤ) : ℤ) : ℝ) * (omegaPoly R.val 0) ^ ((2 - 2 * (g : ℤ)) - 1) * (kappaYoung R.val : ℝ)) 0 :=
    (hasDerivAt_zpow (2 - 2 * (g : ℤ)) (omegaPoly R.val 0)
      (Or.inl (by simp [omegaPoly_zero]))).comp 0 hω
  have hpow : HasDerivAt (fun x : ℝ => (omegaPoly R.val x) ^ (2 - 2 * (g : ℤ)))
      ((2 - 2 * (g : ℤ) : ℝ) * (kappaYoung R.val : ℝ)) 0 :=
    hz.congr_deriv (by simp [omegaPoly_zero])
  have hlin : HasDerivAt (fun x : ℝ => -lam * (kappaYoung R.val : ℝ) * x)
      (-lam * (kappaYoung R.val : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam * (kappaYoung R.val : ℝ))
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-lam * (kappaYoung R.val : ℝ) * x))
      (-lam * (kappaYoung R.val : ℝ)) 0 :=
    hlin.exp.congr_deriv (by simp)
  have hmul : HasDerivAt (termPoly R g lam)
      ((2 - 2 * (g : ℤ) : ℝ) * (kappaYoung R.val : ℝ) * Real.exp (-lam * (kappaYoung R.val : ℝ) * 0) +
        (omegaPoly R.val 0) ^ (2 - 2 * (g : ℤ)) * (-lam * (kappaYoung R.val : ℝ))) 0 :=
    hpow.mul hexp
  exact hmul.congr_deriv (by simp [omegaPoly_zero]; ring)

private lemma normalizedChiralZ_eq_sum_termPoly {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N)
    (g : ℕ) (lam : ℝ) :
    normalizedChiralZ N n g lam =
      ∑ R : YoungPart n,
        ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) *
          termPoly R g lam (1 / (N : ℝ)) := by
  unfold normalizedChiralZ
  rw [chiralSectorZ_eq_factored hN hn g lam]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcancel : (N : ℝ) ^ (-worldsheetEulerChar n g 0) * Real.exp (lam * (n : ℝ) / 2) *
      ((N : ℝ) ^ (worldsheetEulerChar n g 0) * Real.exp (-lam * (n : ℝ) / 2)) = 1 := by
    rw [show (N : ℝ) ^ (-worldsheetEulerChar n g 0) * Real.exp (lam * (n : ℝ) / 2) *
        ((N : ℝ) ^ (worldsheetEulerChar n g 0) * Real.exp (-lam * (n : ℝ) / 2)) =
        ((N : ℝ) ^ (-worldsheetEulerChar n g 0) * (N : ℝ) ^ (worldsheetEulerChar n g 0)) *
        (Real.exp (lam * (n : ℝ) / 2) * Real.exp (-lam * (n : ℝ) / 2)) by ring,
      ← zpow_add₀ hN0, neg_add_cancel, zpow_zero, ← Real.exp_add,
      show lam * (n : ℝ) / 2 + -lam * (n : ℝ) / 2 = 0 by ring, Real.exp_zero, one_mul]
  rw [← mul_assoc, hcancel, one_mul]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold termPoly
  rw [show -(lam / (N : ℝ)) * (kappaYoung R.val : ℝ) = -lam * (kappaYoung R.val : ℝ) * (1 / (N : ℝ)) by ring,
    mul_assoc]

/-- **Leading Gross–Taylor `N → ∞` limit on any genus-`g` surface `Σ_g`:**
`normalizedChiralZ N n g lam → hurwitzSpectral n g 0` for all `n, g : ℕ` and `lam : ℝ`. -/
theorem tendsto_normalizedChiralZ_hurwitzSpectral (n g : ℕ) (lam : ℝ) :
    Tendsto (fun N : ℕ => normalizedChiralZ N n g lam) atTop (nhds (hurwitzSpectral n g 0 : ℝ)) := by
  have hspec : (hurwitzSpectral n g 0 : ℝ) =
      ∑ R : YoungPart n, ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) * 1 := by
    unfold hurwitzSpectral; push_cast; simp
  rw [hspec]
  have hlim : Tendsto (fun N : ℕ => ∑ R : YoungPart n,
      ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) *
        termPoly R g lam (1 / (N : ℝ))) atTop
      (nhds (∑ R : YoungPart n, ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) * 1)) := by
    refine tendsto_finsetSum _ fun R _ => Tendsto.const_mul _ ?_
    have h := (hasDerivAt_termPoly_zero R g lam).continuousAt.tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [termPoly_zero] at h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max n 1)] with N hN
  exact (normalizedChiralZ_eq_sum_termPoly (le_trans (le_max_right _ _) hN)
    (le_trans (le_max_left _ _) hN) g lam).symm

/-- **Subleading `1 / N` Gross–Taylor expansion on any genus-`g` surface `Σ_g`:**
`N * (normalizedChiralZ N n g lam - hurwitzSpectral n g 0) → ((2 - 2g) - lam) * hurwitzSpectral n g 1`. -/
theorem tendsto_normalizedChiralZ_subleading_one_over_N (n g : ℕ) (lam : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * (normalizedChiralZ N n g lam - (hurwitzSpectral n g 0 : ℝ)))
      atTop (nhds (((2 - 2 * (g : ℤ) : ℝ) - lam) * (hurwitzSpectral n g 1 : ℝ))) := by
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_atTop_nhds_zero_nat ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact Set.mem_compl_singleton_iff.mpr (by positivity)
  have htarget : (((2 - 2 * (g : ℤ) : ℝ) - lam) * (hurwitzSpectral n g 1 : ℝ)) =
      ∑ R : YoungPart n, ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) *
        (((2 - 2 * (g : ℤ) : ℝ) - lam) * (kappaYoung R.val : ℝ)) := by
    unfold hurwitzSpectral; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun R _ => by ring
  rw [htarget]
  have hlim : Tendsto (fun N : ℕ => ∑ R : YoungPart n,
      ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) *
        ((N : ℝ) * (termPoly R g lam (1 / (N : ℝ)) - 1))) atTop
      (nhds (∑ R : YoungPart n, ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) *
        (((2 - 2 * (g : ℤ) : ℝ) - lam) * (kappaYoung R.val : ℝ)))) := by
    refine tendsto_finsetSum _ fun R _ => Tendsto.const_mul _ ?_
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_termPoly_zero R g lam)).comp hinv
    refine hslope.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    simp only [Function.comp_apply, zero_add, termPoly_zero, smul_eq_mul, one_div, inv_inv]
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max n 1)] with N hN
  rw [normalizedChiralZ_eq_sum_termPoly (le_trans (le_max_right _ _) hN)
    (le_trans (le_max_left _ _) hN) g lam]
  have hspec0 : (hurwitzSpectral n g 0 : ℝ) =
      ∑ R : YoungPart n, ((symRepDim R.val : ℝ) / (n.factorial : ℝ)) ^ (2 - 2 * (g : ℤ)) := by
    unfold hurwitzSpectral; push_cast; simp
  rw [hspec0, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun R _ => by ring

/-- **Exact `1 / N²` Gross–Taylor string expansion for degree `n = 2` on ALL genera `g`:**
separates the two-simple-branch-point term `(λ² / 2) H_{g,2}(2)` from the `Ω`-point terms
`((2 - 2g)(1 - 2g) / 2 - (2 - 2g) λ) H_{g,0}(2)`. -/
theorem tendsto_normalizedChiralZ_n2_subleading_sq (g : ℕ) (lam : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (normalizedChiralZ N 2 g lam - (hurwitzWeighted 2 g 0 : ℝ)))
      atTop (nhds ((lam ^ 2 / 2) * (hurwitzWeighted 2 g 2 : ℝ) +
        (((2 - 2 * (g : ℤ) : ℝ) * (1 - 2 * (g : ℤ) : ℝ) / 2) -
          (2 - 2 * (g : ℤ) : ℝ) * lam) * (hurwitzWeighted 2 g 0 : ℝ))) := by
  let k : ℤ := 2 - 2 * (g : ℤ)
  let c : ℝ := (k : ℝ) * ((k : ℝ) - 1) - 2 * (k : ℝ) * lam + lam ^ 2
  let f : ℝ → ℝ := fun x => (1 + x) ^ k * Real.exp (-lam * x)
  let f' : ℝ → ℝ := fun x =>
    ((k : ℝ) * (1 + x) ^ (k - 1) - lam * (1 + x) ^ k) * Real.exp (-lam * x)
  have hf_deriv : ∀ x : ℝ, 1 + x ≠ 0 → HasDerivAt f (f' x) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hpow : HasDerivAt (fun y : ℝ => (1 + y) ^ k) ((k : ℝ) * (1 + x) ^ (k - 1) * 1) x :=
      (hasDerivAt_zpow k (1 + x) (Or.inl hx)).comp x h1
    have hlin : HasDerivAt (fun y : ℝ => -lam * y) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-lam * y)) (Real.exp (-lam * x) * (-lam)) x :=
      hlin.exp
    have hmul : HasDerivAt f
        ((k : ℝ) * (1 + x) ^ (k - 1) * 1 * Real.exp (-lam * x) +
          (1 + x) ^ k * (Real.exp (-lam * x) * (-lam))) x :=
      hpow.mul hexp
    have hder : (k : ℝ) * (1 + x) ^ (k - 1) * 1 * Real.exp (-lam * x) +
        (1 + x) ^ k * (Real.exp (-lam * x) * (-lam)) = f' x := by dsimp [f']; ring
    exact hder ▸ hmul
  have hf'_deriv0 : HasDerivAt f' c 0 := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hp1 : HasDerivAt (fun y : ℝ => (1 + y) ^ (k - 1))
        (((k - 1 : ℤ) : ℝ) * (1 + (0 : ℝ)) ^ ((k - 1) - 1) * 1) 0 :=
      (hasDerivAt_zpow (k - 1) (1 + (0 : ℝ)) (Or.inl (by norm_num))).comp 0 h1
    have hp2 : HasDerivAt (fun y : ℝ => (1 + y) ^ k)
        ((k : ℝ) * (1 + (0 : ℝ)) ^ (k - 1) * 1) 0 :=
      (hasDerivAt_zpow k (1 + (0 : ℝ)) (Or.inl (by norm_num))).comp 0 h1
    have hA : HasDerivAt (fun y : ℝ => (k : ℝ) * (1 + y) ^ (k - 1) - lam * (1 + y) ^ k)
        ((k : ℝ) * (((k - 1 : ℤ) : ℝ) * (1 + (0 : ℝ)) ^ ((k - 1) - 1) * 1) -
          lam * ((k : ℝ) * (1 + (0 : ℝ)) ^ (k - 1) * 1)) 0 :=
      (hp1.const_mul (k : ℝ)).sub (hp2.const_mul lam)
    have hlin : HasDerivAt (fun y : ℝ => -lam * y) (-lam) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-lam * y)) (Real.exp (-lam * 0) * (-lam)) 0 :=
      hlin.exp
    have hmul : HasDerivAt f'
        (((k : ℝ) * (((k - 1 : ℤ) : ℝ) * (1 + (0 : ℝ)) ^ ((k - 1) - 1) * 1) -
            lam * ((k : ℝ) * (1 + (0 : ℝ)) ^ (k - 1) * 1)) * Real.exp (-lam * 0) +
          ((k : ℝ) * (1 + (0 : ℝ)) ^ (k - 1) - lam * (1 + (0 : ℝ)) ^ k) *
            (Real.exp (-lam * 0) * (-lam))) 0 :=
      hA.mul hexp
    have hder : ((k : ℝ) * (((k - 1 : ℤ) : ℝ) * (1 + (0 : ℝ)) ^ ((k - 1) - 1) * 1) -
          lam * ((k : ℝ) * (1 + (0 : ℝ)) ^ (k - 1) * 1)) * Real.exp (-lam * 0) +
        ((k : ℝ) * (1 + (0 : ℝ)) ^ (k - 1) - lam * (1 + (0 : ℝ)) ^ k) *
          (Real.exp (-lam * 0) * (-lam)) = c := by
      dsimp [c]; simp; ring
    exact hder ▸ hmul
  let F : ℝ → ℝ := fun x => f x + f (-x) - 2
  let F' : ℝ → ℝ := fun x => f' x - f' (-x)
  have hF_deriv : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt F (F' x) x := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with x hx
    have hpos : 1 + x ≠ 0 := by linarith [hx.1]
    have hneg : 1 + (-x) ≠ 0 := by linarith [hx.2]
    have hfn : HasDerivAt (fun y : ℝ => f (-y)) (f' (-x) * (-1)) x :=
      (hf_deriv (-x) hneg).comp x (hasDerivAt_neg x)
    have hsum : HasDerivAt F (f' x + f' (-x) * (-1)) x :=
      ((hf_deriv x hpos).add hfn).sub_const 2
    have hder : f' x + f' (-x) * (-1) = F' x := by dsimp [F']; ring
    exact hder ▸ hsum
  have hF'_deriv0 : HasDerivAt F' (2 * c) 0 := by
    have h0 : HasDerivAt f' c (-0 : ℝ) := by simpa using hf'_deriv0
    have hneg : HasDerivAt (fun y : ℝ => f' (-y)) (c * (-1)) 0 := h0.comp 0 (hasDerivAt_neg 0)
    have hsub : HasDerivAt F' (c - c * (-1)) 0 := hf'_deriv0.sub hneg
    have hder : c - c * (-1) = 2 * c := by ring
    exact hder ▸ hsub
  have hF_zero : Tendsto F (𝓝[>] 0) (nhds 0) := by
    have hfn : HasDerivAt (fun y : ℝ => f (-y)) (f' (-0) * (-1)) 0 :=
      (hf_deriv (-0) (by norm_num)).comp 0 (hasDerivAt_neg 0)
    have hcont : ContinuousAt F 0 := (((hf_deriv 0 (by norm_num)).add hfn).sub_const 2).continuousAt
    have h0 : F 0 = 0 := by simp [F, f]; ring
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hG_deriv : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
    Filter.Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x
  have hG_ne : ∀ᶠ x in 𝓝[>] (0 : ℝ), (2 * x : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero (ne_of_gt hx)
  have hG_zero : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (nhds 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun x : ℝ => F' x / (2 * x)) (𝓝[>] 0) (nhds c) := by
    have hscaled := hF'_deriv0.tendsto_slope_zero_right.const_mul (1 / 2 : ℝ)
    have hlim : (1 / 2 : ℝ) * (2 * c) = c := by ring
    rw [hlim] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hF'0 : F' 0 = 0 := by simp [F']
    have hx0 : x ≠ 0 := ne_of_gt hx
    simp only [zero_add, hF'0, sub_zero, smul_eq_mul]
    field_simp [hx0]
  have hlhop : Tendsto (fun x : ℝ => F x / x ^ 2) (𝓝[>] 0) (nhds c) :=
    HasDerivAt.lhopital_zero_nhdsGT hF_deriv hG_deriv hG_ne hF_zero hG_zero hratio
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_atTop_nhds_zero_nat ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact Set.mem_Ioi.mpr (by positivity)
  have hcomp := (hlhop.comp hinv).const_mul ((1 / 2 : ℝ) ^ k)
  have htarget : (1 / 2 : ℝ) ^ k * c =
      (lam ^ 2 / 2) * (hurwitzWeighted 2 g 2 : ℝ) +
        (((2 - 2 * (g : ℤ) : ℝ) * (1 - 2 * (g : ℤ) : ℝ) / 2) -
          (2 - 2 * (g : ℤ) : ℝ) * lam) * (hurwitzWeighted 2 g 0 : ℝ) := by
    rw [hurwitzWeighted_eq_spectral_n2, hurwitzWeighted_eq_spectral_n2,
      hurwitzSpectral_n2, hurwitzSpectral_n2]
    push_cast; simp only [c, k]; push_cast; ring
  rw [← htarget]
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normalizedChiralZ_eq_sum_termPoly (by omega) hN g lam, univ_youngPart_2,
    Finset.sum_pair part2_ne, symRepDim_part2_2, symRepDim_part2_11,
    hurwitzWeighted_eq_spectral_n2, hurwitzSpectral_n2]
  have hω2 : omegaPoly part2_2.val (1 / (N : ℝ)) = 1 + 1 / (N : ℝ) := by
    unfold omegaPoly; rw [Fin.prod_univ_two]; simp [part2_2, Finset.prod_range_succ]
  have hω11 : omegaPoly part2_11.val (1 / (N : ℝ)) = 1 + -(1 / (N : ℝ)) := by
    unfold omegaPoly; rw [Fin.prod_univ_two]; simp [part2_11]
  simp only [Function.comp_apply, termPoly, hω2, hω11, kappaYoung_part2_2, kappaYoung_part2_11,
    F, f, k]
  have he1 : -lam * ((1 : ℤ) : ℝ) * (1 / (N : ℝ)) = -lam * (1 / (N : ℝ)) := by push_cast; ring
  have he2 : -lam * ((-1 : ℤ) : ℝ) * (1 / (N : ℝ)) = -lam * -(1 / (N : ℝ)) := by push_cast; ring
  rw [he1, he2]; norm_num; field_simp [hN0]

/-! ### 4. Master Theorem -/

/-- **Master Theorem for the Gross–Taylor Chiral `1 / N` String Expansion of 2D `U(N)` / `SU(N)` Yang–Mills Theory:**
unifies the exact Casimir `1 / N` decomposition, the exact Weyl–hook–content and `Ω`-factorization,
the exact Frobenius–Burnside simple Hurwitz theorems for `n = 1, 2, 3`, the exact convergent torus
(`g = 1`) Hurwitz generating series, and the general-genus `Σ_g` leading `N → ∞`, subleading `1 / N`,
and degree-2 `1 / N²` worldsheet expansions. -/
theorem yang_mills_2d_gross_taylor_string_master :
    (∀ (N : ℕ) (lam : Fin N → ℕ),
      uNCasimir N lam = ((∑ i : Fin N, lam i : ℕ) : ℝ) * (N : ℝ) / 2 + (kappaYoung lam : ℝ) ∧
      suNCasimir N lam = ((∑ i : Fin N, lam i : ℕ) : ℝ) * (N : ℝ) / 2 + (kappaYoung lam : ℝ) -
        ((∑ i : Fin N, lam i : ℕ) : ℝ) ^ 2 / (2 * (N : ℝ))) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ (lam : Fin N → ℕ), Antitone lam →
      suNWeylDimReal N lam =
        (symRepDim lam : ℝ) / ((∑ i : Fin N, lam i).factorial : ℝ) *
          (N : ℝ) ^ (∑ i : Fin N, lam i) * omegaFactor N lam) ∧
    (∀ (g b : ℕ),
      hurwitzWeighted 1 g b = hurwitzSpectral 1 g b ∧
      hurwitzWeighted 2 g b = hurwitzSpectral 2 g b ∧
      hurwitzWeighted 3 g b = hurwitzSpectral 3 g b) ∧
    (∀ (N n : ℕ), 1 ≤ N → n ≤ N → ∀ (lam : ℝ),
      chiralSectorZ N n 1 lam =
        Real.exp (-lam * (n : ℝ) / 2) *
          ∑' b : ℕ, ((-lam) ^ b * (N : ℝ) ^ (worldsheetEulerChar n 1 b) / (b.factorial : ℝ)) *
            (hurwitzSpectral n 1 b : ℝ)) ∧
    (∀ (n g : ℕ) (lam : ℝ),
      Tendsto (fun N : ℕ => normalizedChiralZ N n g lam) atTop (nhds (hurwitzSpectral n g 0 : ℝ)) ∧
      Tendsto (fun N : ℕ => (N : ℝ) * (normalizedChiralZ N n g lam - (hurwitzSpectral n g 0 : ℝ)))
        atTop (nhds (((2 - 2 * (g : ℤ) : ℝ) - lam) * (hurwitzSpectral n g 1 : ℝ)))) ∧
    (∀ (g : ℕ) (lam : ℝ),
      Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (normalizedChiralZ N 2 g lam - (hurwitzWeighted 2 g 0 : ℝ)))
        atTop (nhds ((lam ^ 2 / 2) * (hurwitzWeighted 2 g 2 : ℝ) +
          (((2 - 2 * (g : ℤ) : ℝ) * (1 - 2 * (g : ℤ) : ℝ) / 2) -
            (2 - 2 * (g : ℤ) : ℝ) * lam) * (hurwitzWeighted 2 g 0 : ℝ)))) :=
  ⟨fun N lam => ⟨uNCasimir_eq_gross_taylor N lam, suNCasimir_eq_gross_taylor N lam⟩,
   fun _ hN _ hanti => suNWeylDimReal_eq_gross_taylor_omega hN hanti,
   fun g b => ⟨hurwitzWeighted_eq_spectral_n1 g b, hurwitzWeighted_eq_spectral_n2 g b,
     hurwitzWeighted_eq_spectral_n3 g b⟩,
   fun _ _ hN hn lam => chiralSectorZ_torus_eq_tsum_hurwitzSpectral hN hn lam,
   fun n g lam => ⟨tendsto_normalizedChiralZ_hurwitzSpectral n g lam,
     tendsto_normalizedChiralZ_subleading_one_over_N n g lam⟩,
   fun g lam => tendsto_normalizedChiralZ_n2_subleading_sq g lam⟩

end
end EverythingIsALie.Bridge.YangMills2DGrossTaylor
