/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNTileDissem

/-!
# Explicit Anisotropic Deconfinement Threshold `sunBetaDeconf(N_τ, N, β_s)`

Defines the explicit large-`β_t` anisotropic deconfinement coupling threshold
`sunBetaDeconf Nτ N βs` for 4D finite-temperature `SU(N)` Wilson LGT (`N ≥ 2`, `N_τ ≥ 1`,
`β_s ≥ 0`) with all spatial plaquettes retained. Because keeping all spatial plaquettes contributes
an `exp(48 * N_τ * β_s)` factor against the algebraic `β_t^{-(N - 1)}` off-central suppression,
`sunBetaDeconf Nτ N βs` grows as `C(N_τ, N) * exp(48 * N_τ * β_s)` in `β_s`, so the deconfined
region verified here is the anisotropic high-temperature regime `β_t ≥ sunBetaDeconf Nτ N βs`
(the isotropic diagonal `β_t = β_s → ∞` is not covered by this bound).

Proves that for all `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`, and `M ≥ 2 * N + 2`:
1. `p_bad_le_of_ge_sunBetaDeconf`: the even-sublattice off-central root `p_bad` satisfies
   `p_bad ≤ (sunPeierlsTarget Nτ N) ^ 96` and `p_bad ≤ 1 / (16 * N)`.
2. `p_plaq_le_of_ge_sunBetaDeconf`: the transverse-even temporal-plaquette root `p_plaq` at
   threshold `sunPlaqJumpThreshold Nτ N = centerDist N / (2 * N_τ)` satisfies
   `p_plaq ≤ (sunPeierlsTarget Nτ N) ^ (6 * N_τ)`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-- Temporal-plaquette excitation threshold along a sector-separating contour edge. -/
def sunPlaqJumpThreshold (Nτ N : ℕ) : ℝ := centerDist N / (2 * (Nτ : ℝ))

lemma sunPlaqJumpThreshold_pos {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) :
    0 < sunPlaqJumpThreshold Nτ N := by
  have hNτ : (0 : ℝ) < (Nτ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nτ))
  exact div_pos (centerDist_pos hN) (by positivity)

/-- Exponential decay rate `δ² / (8 N)` per bad transverse-even temporal plaquette. -/
def sunPlaqDecayRate (Nτ N : ℕ) : ℝ := (sunPlaqJumpThreshold Nτ N) ^ 2 / (8 * (N : ℝ))

lemma sunPlaqDecayRate_pos {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) :
    0 < sunPlaqDecayRate Nτ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hδ := sunPlaqJumpThreshold_pos (Nτ := Nτ) hN
  unfold sunPlaqDecayRate; positivity

/-- Peierls contraction target `(42467328 * (2 + N_τ) * N)⁻¹`, where `42467328 = 110592 * 384`. -/
def sunPeierlsTarget (Nτ N : ℕ) : ℝ := (42467328 * ((2 + Nτ : ℕ) : ℝ) * (N : ℝ))⁻¹

lemma sunPeierlsTarget_pos {Nτ N : ℕ} (hN : 2 ≤ N) : 0 < sunPeierlsTarget Nτ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold sunPeierlsTarget; positivity

lemma sunPeierlsTarget_le_one {Nτ N : ℕ} (hN : 2 ≤ N) : sunPeierlsTarget Nτ N ≤ 1 := by
  unfold sunPeierlsTarget
  have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2ge : (2 : ℝ) ≤ ((2 + Nτ : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 + Nτ)
  exact inv_le_one_of_one_le₀ (by nlinarith)

/-- Anisotropic `β_t` threshold component suppressing off-central Polyakov holonomies
(scales as `exp(48 * N_τ * β_s)` from keeping all spatial plaquettes). -/
def sunBetaDeconfBad (Nτ N : ℕ) (βs : ℝ) : ℝ :=
  Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N *
    (42467328 * ((2 + Nτ : ℕ) : ℝ) * (N : ℝ)) ^ 96

/-- Anisotropic `β_t` threshold component suppressing temporal-plaquette excitations across
center sectors. -/
def sunBetaDeconfPlaq (Nτ N : ℕ) (βs : ℝ) : ℝ :=
  let c := sunPlaqDecayRate Nτ N
  let K := (3 * Nτ - 2) * (N * N - 1)
  (2 / c) * (6 * (Nτ : ℝ) * βs +
    Real.log ((sunDenomLowerConst Nτ N)⁻¹ * ((K.factorial : ℝ) / (c / 2) ^ K) *
      (42467328 * ((2 + Nτ : ℕ) : ℝ) * (N : ℝ)) ^ (6 * Nτ) + 1))

/-- Explicit anisotropic deconfinement coupling threshold `β_t ≥ sunBetaDeconf Nτ N βs`
for 4D finite-temperature `SU(N)` Wilson LGT at fixed `N_τ ≥ 1`, `N ≥ 2`, `β_s ≥ 0`
(all spatial plaquettes retained; grows as `C(N_τ, N) * exp(48 * N_τ * β_s)` in `β_s`). -/
def sunBetaDeconf (Nτ N : ℕ) (βs : ℝ) : ℝ :=
  max 1 (max (sunBetaDeconfBad Nτ N βs) (sunBetaDeconfPlaq Nτ N βs))

lemma sunBetaDeconf_ge_one (Nτ N : ℕ) (βs : ℝ) : 1 ≤ sunBetaDeconf Nτ N βs := le_max_left _ _
lemma sunBetaDeconfBad_le_sunBetaDeconf (Nτ N : ℕ) (βs : ℝ) :
    sunBetaDeconfBad Nτ N βs ≤ sunBetaDeconf Nτ N βs :=
  le_trans (le_max_left _ _) (le_max_right _ _)
lemma sunBetaDeconfPlaq_le_sunBetaDeconf (Nτ N : ℕ) (βs : ℝ) :
    sunBetaDeconfPlaq Nτ N βs ≤ sunBetaDeconf Nτ N βs :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma sunBetaDeconf_mono_betaS {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) {βs₁ βs₂ : ℝ} (h : βs₁ ≤ βs₂) :
    sunBetaDeconf Nτ N βs₁ ≤ sunBetaDeconf Nτ N βs₂ := by
  unfold sunBetaDeconf
  refine max_le_max_left 1 (max_le_max ?_ ?_)
  · unfold sunBetaDeconfBad
    have h1 := sunBadSiteBaseConst_pos (Nτ := Nτ) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) Nτ])) h1.le) (by positivity)
  · unfold sunBetaDeconfPlaq
    have hc := sunPlaqDecayRate_pos (Nτ := Nτ) hN
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * (Nτ : ℝ))]

/-- Off-central chessboard root bound for `β_t ≥ sunBetaDeconf Nτ N βs` and `M ≥ 2 * N + 2`. -/
theorem p_bad_le_of_ge_sunBetaDeconf {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt) :
    (sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ)) ≤
      (sunPeierlsTarget Nτ N) ^ 96 := by
  have h1 : 1 ≤ βt := (sunBetaDeconf_ge_one Nτ N βs).trans hβt
  have hBad : sunBetaDeconfBad Nτ N βs ≤ βt := (sunBetaDeconfBad_le_sunBetaDeconf Nτ N βs).trans hβt
  have hβpos : 0 < βt := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPowLe : βt ^ (-((N - 1 : ℕ) : ℝ)) ≤ βt⁻¹ := by
    rw [← Real.rpow_neg_one βt]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    have : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    linarith
  have hCpos := sunBadSiteBaseConst_pos (Nτ := Nτ) hN
  refine (p_bad_even_le hN hM h1 hβs).trans ?_
  calc Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N * βt ^ (-((N - 1 : ℕ) : ℝ))
      ≤ Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N * βt⁻¹ :=
        mul_le_mul_of_nonneg_left hPowLe (by positivity)
    _ ≤ Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N * (sunBetaDeconfBad Nτ N βs)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by unfold sunBetaDeconfBad; positivity) hBad) (by positivity)
    _ = (sunPeierlsTarget Nτ N) ^ 96 := by
        unfold sunBetaDeconfBad sunPeierlsTarget
        rw [inv_pow]
        have hEne : Real.exp (48 * (Nτ : ℝ) * βs) ≠ 0 := (Real.exp_pos _).ne'
        have hAne : (42467328 * ((2 + Nτ : ℕ) : ℝ) * (N : ℝ)) ^ 96 ≠ 0 := by positivity
        field_simp [hEne, hCpos.ne', hAne]

lemma p_bad_rpow_96_le_of_ge_sunBetaDeconf {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt) :
    ((sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ))) ^
        ((1 : ℝ) / 96) ≤ sunPeierlsTarget Nτ N := by
  have hE0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  refine (Real.rpow_le_rpow (Real.rpow_nonneg hE0 _) (p_bad_le_of_ge_sunBetaDeconf hN hM hβs hβt)
    (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sunPeierlsTarget_pos hN).le]
  norm_num

lemma p_bad_le_inv_16N_of_ge_sunBetaDeconf {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt) :
    (sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ)) ≤
      1 / (16 * (N : ℝ)) := by
  refine (p_bad_le_of_ge_sunBetaDeconf hN hM hβs hβt).trans ?_
  have h1 : (sunPeierlsTarget Nτ N) ^ 96 ≤ sunPeierlsTarget Nτ N := by
    simpa only [pow_one] using pow_le_pow_of_le_one (sunPeierlsTarget_pos hN).le
      (sunPeierlsTarget_le_one hN) (by norm_num : 1 ≤ 96)
  refine h1.trans ?_
  unfold sunPeierlsTarget
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2ge : (2 : ℝ) ≤ ((2 + Nτ : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 + Nτ)
  rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)

/-- Transverse-even temporal-plaquette chessboard root bound for `β_t ≥ sunBetaDeconf Nτ N βs`. -/
theorem p_plaq_le_of_ge_sunBetaDeconf {Nτ M N : ℕ} [NeZero Nτ] [NeZero M]
    (hN : 2 ≤ N) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (t₀ : ZMod Nτ) (i₀ : Fin 3) :
    (sunPerExpectR Nτ (2 * M) N βt βs
        ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ (sunPlaqJumpThreshold Nτ N)).indicator 1)) ^
        (1 / (((2 * M) ^ 3 : ℕ) : ℝ)) ≤
      (sunPeierlsTarget Nτ N) ^ (6 * Nτ) := by
  have h1 : 1 ≤ βt := (sunBetaDeconf_ge_one Nτ N βs).trans hβt
  have hPlaq : sunBetaDeconfPlaq Nτ N βs ≤ βt := (sunBetaDeconfPlaq_le_sunBetaDeconf Nτ N βs).trans hβt
  have hβpos : 0 < βt := by linarith
  have hδpos : 0 < sunPlaqJumpThreshold Nτ N := sunPlaqJumpThreshold_pos hN
  have hcpos : 0 < sunPlaqDecayRate Nτ N := sunPlaqDecayRate_pos hN
  have hDpos : 0 < sunDenomLowerConst Nτ N := sunDenomLowerConst_pos hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set c := sunPlaqDecayRate Nτ N
  set K := (3 * Nτ - 2) * (N * N - 1)
  have hKfact : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hExpEq : -(βt * (sunPlaqJumpThreshold Nτ N) ^ 2 / (8 * (N : ℝ))) = -(c / 2 * βt) + -(c / 2 * βt) := by
    dsimp only [c, sunPlaqDecayRate]; ring
  have hPolyExp : βt ^ ((K : ℝ) / 2) * Real.exp (-(c / 2 * βt)) ≤ (K.factorial : ℝ) / (c / 2) ^ K := by
    have hHalfLe : βt ^ ((K : ℝ) / 2) ≤ βt ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [Nat.cast_nonneg (α := ℝ) K])
    have hFact := Real.pow_div_factorial_le_exp (c / 2 * βt) (by positivity) K
    rw [mul_pow] at hFact
    have hβK : βt ^ K * Real.exp (-(c / 2 * βt)) ≤ (K.factorial : ℝ) / (c / 2) ^ K := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
        div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (c / 2) ^ K)]
      have hFact' := (div_le_iff₀ hKfact).mp hFact
      linarith
    exact (mul_le_mul_of_nonneg_right hHalfLe (Real.exp_pos _).le).trans hβK
  set A : ℝ := (sunDenomLowerConst Nτ N)⁻¹ * ((K.factorial : ℝ) / (c / 2) ^ K) *
    (42467328 * ((2 + Nτ : ℕ) : ℝ) * (N : ℝ)) ^ (6 * Nτ)
  have hApos : 0 < A := by positivity
  have hExpLower : Real.exp (6 * (Nτ : ℝ) * βs) * A ≤ Real.exp (c / 2 * βt) := by
    have hMul : 6 * (Nτ : ℝ) * βs + Real.log (A + 1) ≤ c / 2 * βt := by
      unfold sunBetaDeconfPlaq at hPlaq
      have hEq : c / 2 * ((2 / c) * (6 * (Nτ : ℝ) * βs + Real.log (A + 1))) =
          6 * (Nτ : ℝ) * βs + Real.log (A + 1) := by field_simp [hcpos.ne']
      have hle := mul_le_mul_of_nonneg_left hPlaq (by positivity : (0 : ℝ) ≤ c / 2)
      linarith
    calc Real.exp (6 * (Nτ : ℝ) * βs) * A
        ≤ Real.exp (6 * (Nτ : ℝ) * βs) * (A + 1) := by nlinarith [Real.exp_pos (6 * (Nτ : ℝ) * βs)]
      _ = Real.exp (6 * (Nτ : ℝ) * βs + Real.log (A + 1)) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp (c / 2 * βt) := Real.exp_le_exp.mpr hMul
  have hExpNeg : Real.exp (-(c / 2 * βt)) ≤ (Real.exp (6 * (Nτ : ℝ) * βs) * A)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hExpLower
  refine (p_plaq_transEven_le hN h1 hβs hδpos.le t₀ i₀).trans ?_
  rw [hExpEq, Real.exp_add]
  have hRearr : Real.exp (6 * (Nτ : ℝ) * βs) * (sunDenomLowerConst Nτ N)⁻¹ * βt ^ ((K : ℝ) / 2) *
        (Real.exp (-(c / 2 * βt)) * Real.exp (-(c / 2 * βt))) =
      Real.exp (6 * (Nτ : ℝ) * βs) * (sunDenomLowerConst Nτ N)⁻¹ *
        (βt ^ ((K : ℝ) / 2) * Real.exp (-(c / 2 * βt))) * Real.exp (-(c / 2 * βt)) := by ring
  rw [hRearr]
  calc Real.exp (6 * (Nτ : ℝ) * βs) * (sunDenomLowerConst Nτ N)⁻¹ *
          (βt ^ ((K : ℝ) / 2) * Real.exp (-(c / 2 * βt))) * Real.exp (-(c / 2 * βt))
      ≤ Real.exp (6 * (Nτ : ℝ) * βs) * (sunDenomLowerConst Nτ N)⁻¹ *
          ((K.factorial : ℝ) / (c / 2) ^ K) * (Real.exp (6 * (Nτ : ℝ) * βs) * A)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPolyExp (by positivity)) hExpNeg (Real.exp_pos _).le (by positivity)
    _ = (sunPeierlsTarget Nτ N) ^ (6 * Nτ) := by
        dsimp only [A]; unfold sunPeierlsTarget; rw [inv_pow]
        have hEne : Real.exp (6 * (Nτ : ℝ) * βs) ≠ 0 := (Real.exp_pos _).ne'
        have hCne : (c / 2) ^ K ≠ 0 := by positivity
        have hAne : (42467328 * ((2 + Nτ : ℕ) : ℝ) * (N : ℝ)) ^ (6 * Nτ) ≠ 0 := by positivity
        field_simp [hEne, hDpos.ne', hKfact.ne', hCne, hAne]

lemma p_plaq_rpow_6Ntau_le_of_ge_sunBetaDeconf {Nτ M N : ℕ} [NeZero Nτ] [NeZero M]
    (hN : 2 ≤ N) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (t₀ : ZMod Nτ) (i₀ : Fin 3) :
    ((sunPerExpectR Nτ (2 * M) N βt βs
        ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ (sunPlaqJumpThreshold Nτ N)).indicator 1)) ^
        (1 / (((2 * M) ^ 3 : ℕ) : ℝ))) ^ (1 / ((6 * Nτ : ℕ) : ℝ)) ≤
      sunPeierlsTarget Nτ N := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hE0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs
      ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ (sunPlaqJumpThreshold Nτ N)).indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  refine (Real.rpow_le_rpow (Real.rpow_nonneg hE0 _) (p_plaq_le_of_ge_sunBetaDeconf hN hβs hβt t₀ i₀)
    (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sunPeierlsTarget_pos hN).le]
  have h6pos : (0 : ℝ) < ((6 * Nτ : ℕ) : ℝ) := by positivity
  rw [mul_one_div_cancel h6pos.ne', Real.rpow_one]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
