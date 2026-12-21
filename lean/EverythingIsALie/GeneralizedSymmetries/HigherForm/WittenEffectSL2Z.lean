/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Dirac–Schwinger–Zwanziger Lattice, Witten Effect, and `SL(2, ℤ)` Dyon Covariance

This module formalizes the dyon charge lattice and `SL(2, ℤ)` electric–magnetic duality structure
of four-dimensional Abelian gauge theory:

1. **DSZ Symplectic Lattice:** Skew-symmetric, nondegenerate integer pairing
   `dszPairing (n_e, n_m) (n_e', n_m') = n_e * n_m' - n_m * n_e'` and its exact invariance under
   the left `SL(2, ℤ)` action `dyonAct` on `ℤ × ℤ`.
2. **Upper Half-Plane and `SL(2, ℤ)` Generators:** Exact Möbius action `sl2Act γ τ = (a τ + b) / (c τ + d)`
   preserving `ℍ = {τ : ℂ // 0 < τ.im}` with `Im(γ · τ) = Im(τ) / ‖c τ + d‖²`, group-action laws,
   and generator relations `S² = -1`, `S⁴ = 1`, `(S T)³ = -1`.
3. **Witten Effect:** Exact `θ ↦ θ + 2π` spectral shift `n_e + (θ / 2π) n_m`, demonstrating that a
   pure magnetic monopole `(0, 1)` shifts to dyon `(1, 1)` under `θ ↦ θ + 2π` and acquires
   half-integer electric charge `1 / 2` at `θ = π`.
4. **Exact `SL(2, ℤ)` BPS Mass Invariance:** For every `γ ∈ SL(2, ℤ)`, every dyon `(n_e, n_m) ∈ ℤ²`,
   and every `τ ∈ ℍ`, the normalized central charge `dyonCentralCharge` transforms by a pure `U(1)`
   phase and its norm `‖dyonCentralCharge (dyonAct γ q) (sl2Act γ τ)‖` is strictly invariant.
-/

namespace EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality

open Matrix Complex Real
open scoped Matrix Real

noncomputable section

/-- The modular group `SL(2, ℤ)`. -/
abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The complex upper half-plane `ℍ = {τ : ℂ // 0 < τ.im}` parametrizing the complexified
Abelian gauge coupling `τ = θ / (2π) + i · 2π / e²`. -/
abbrev UHP := {τ : ℂ // 0 < τ.im}

/-- The Dirac–Schwinger–Zwanziger (DSZ) symplectic pairing on the electric–magnetic charge
lattice `ℤ × ℤ`. -/
def dszPairing (q₁ q₂ : ℤ × ℤ) : ℤ :=
  q₁.1 * q₂.2 - q₁.2 * q₂.1

lemma dszPairing_antisymm (q₁ q₂ : ℤ × ℤ) : dszPairing q₁ q₂ = -dszPairing q₂ q₁ := by
  simp only [dszPairing]; ring

lemma dszPairing_self (q : ℤ × ℤ) : dszPairing q q = 0 := by
  simp only [dszPairing]; ring

lemma dszPairing_fundamental : dszPairing (1, 0) (0, 1) = 1 := by
  decide

lemma dszPairing_nondegenerate {q₁ : ℤ × ℤ} (h : ∀ q₂ : ℤ × ℤ, dszPairing q₁ q₂ = 0) :
    q₁ = (0, 0) := by
  have h1 := h (0, 1)
  have h2 := h (1, 0)
  simp only [dszPairing] at h1 h2
  ext <;> linarith

/-- Left `SL(2, ℤ)` action on electric–magnetic dyon charges `(n_e, n_m) ∈ ℤ × ℤ`, given by
conjugating the defining action by `diag(1, -1)` so that `n_e' + (γ · τ) n_m' = (n_e + τ n_m) / (c τ + d)`. -/
def dyonAct (γ : SL2Z) (q : ℤ × ℤ) : ℤ × ℤ :=
  (γ.1 0 0 * q.1 - γ.1 0 1 * q.2, -γ.1 1 0 * q.1 + γ.1 1 1 * q.2)

lemma sl2z_det_eq_one (γ : SL2Z) : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
  have h : γ.1.det = 1 := γ.2
  rwa [Matrix.det_fin_two] at h

lemma dyonAct_one (q : ℤ × ℤ) : dyonAct 1 q = q := by
  ext <;> simp [dyonAct]

lemma dyonAct_mul (γ₁ γ₂ : SL2Z) (q : ℤ × ℤ) :
    dyonAct (γ₁ * γ₂) q = dyonAct γ₁ (dyonAct γ₂ q) := by
  ext <;> simp [dyonAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma dyonAct_inv_cancel (γ : SL2Z) (q : ℤ × ℤ) : dyonAct γ⁻¹ (dyonAct γ q) = q := by
  rw [← dyonAct_mul, inv_mul_cancel, dyonAct_one]

/-- Exact `SL(2, ℤ)` invariance of the DSZ symplectic pairing under `dyonAct`. -/
theorem dszPairing_dyonAct (γ : SL2Z) (q₁ q₂ : ℤ × ℤ) :
    dszPairing (dyonAct γ q₁) (dyonAct γ q₂) = dszPairing q₁ q₂ := by
  have hdet := sl2z_det_eq_one γ
  have hident : dszPairing (dyonAct γ q₁) (dyonAct γ q₂) =
      (γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0) * dszPairing q₁ q₂ := by
    simp only [dszPairing, dyonAct]; ring
  rw [hident, hdet, one_mul]

/-- The electric–magnetic duality generator `S = [[0, -1], [1, 0]] ∈ SL(2, ℤ)`. -/
def sl2S : SL2Z := ⟨![![0, -1], ![1, 0]], by decide⟩

/-- The `θ`-shift generator `T = [[1, 1], [0, 1]] ∈ SL(2, ℤ)`. -/
def sl2T : SL2Z := ⟨![![1, 1], ![0, 1]], by decide⟩

/-- The central element `-I ∈ SL(2, ℤ)`. -/
def sl2NegOne : SL2Z := ⟨![![-1, 0], ![0, -1]], by decide⟩

theorem sl2S_sq : sl2S ^ 2 = sl2NegOne := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem sl2S_pow_four : sl2S ^ 4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem sl2ST_cube : (sl2S * sl2T) ^ 3 = sl2NegOne := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem sl2ST_pow_six : (sl2S * sl2T) ^ 6 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma dyonAct_S (n_e n_m : ℤ) : dyonAct sl2S (n_e, n_m) = (n_m, -n_e) := by
  ext <;> simp [dyonAct, sl2S]

lemma dyonAct_T (n_e n_m : ℤ) : dyonAct sl2T (n_e, n_m) = (n_e - n_m, n_m) := by
  ext <;> simp [dyonAct, sl2T]

lemma dyonAct_T_inv (n_e n_m : ℤ) : dyonAct sl2T⁻¹ (n_e, n_m) = (n_e + n_m, n_m) := by
  have hTinv : sl2T⁻¹ = ⟨![![1, -1], ![0, 1]], by decide⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hTinv]; ext <;> simp [dyonAct]

/-- Automorphy factor `c τ + d` for `γ = [[a, b], [c, d]] ∈ SL(2, ℤ)` and `τ ∈ ℍ`. -/
def sl2Denom (γ : SL2Z) (τ : UHP) : ℂ :=
  (γ.1 1 0 : ℂ) * τ.1 + (γ.1 1 1 : ℂ)

lemma sl2Denom_ne_zero (γ : SL2Z) (τ : UHP) : sl2Denom γ τ ≠ 0 := by
  intro h0
  by_cases hc : γ.1 1 0 = 0
  · have hd : γ.1 1 1 ≠ 0 := by
      have hdet := sl2z_det_eq_one γ
      rw [hc, mul_zero, sub_zero] at hdet
      intro hd0; rw [hd0, mul_zero] at hdet; omega
    have h1 : (γ.1 1 1 : ℂ) = 0 := by simpa [sl2Denom, hc] using h0
    exact hd (Int.cast_eq_zero.mp h1)
  · have him : (sl2Denom γ τ).im = (γ.1 1 0 : ℝ) * τ.1.im := by
      simp [sl2Denom, Complex.mul_im]
    rw [h0, Complex.zero_im] at him
    have hcr : (γ.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    exact mul_ne_zero hcr τ.2.ne' him.symm

lemma sl2Act_im_eq (γ : SL2Z) (τ : UHP) :
    (((γ.1 0 0 : ℂ) * τ.1 + (γ.1 0 1 : ℂ)) / sl2Denom γ τ).im =
      τ.1.im / ‖sl2Denom γ τ‖ ^ 2 := by
  have hdet_r : (γ.1 0 0 : ℝ) * (γ.1 1 1 : ℝ) - (γ.1 0 1 : ℝ) * (γ.1 1 0 : ℝ) = 1 := by
    exact_mod_cast sl2z_det_eq_one γ
  have hnsq : Complex.normSq (sl2Denom γ τ) = ‖sl2Denom γ τ‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [Complex.div_im, hnsq]
  have hnum : ((γ.1 0 0 : ℂ) * τ.1 + (γ.1 0 1 : ℂ)).im * (sl2Denom γ τ).re -
      ((γ.1 0 0 : ℂ) * τ.1 + (γ.1 0 1 : ℂ)).re * (sl2Denom γ τ).im = τ.1.im := by
    simp only [sl2Denom, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
    calc (γ.1 0 0 : ℝ) * τ.1.im * ((γ.1 1 0 : ℝ) * τ.1.re + (γ.1 1 1 : ℝ)) -
          ((γ.1 0 0 : ℝ) * τ.1.re + (γ.1 0 1 : ℝ)) * ((γ.1 1 0 : ℝ) * τ.1.im)
        = ((γ.1 0 0 : ℝ) * (γ.1 1 1 : ℝ) - (γ.1 0 1 : ℝ) * (γ.1 1 0 : ℝ)) * τ.1.im := by ring
      _ = τ.1.im := by rw [hdet_r, one_mul]
  rw [← sub_div, hnum]

/-- Exact Möbius action of `SL(2, ℤ)` on the upper half-plane `ℍ`. -/
def sl2Act (γ : SL2Z) (τ : UHP) : UHP :=
  ⟨((γ.1 0 0 : ℂ) * τ.1 + (γ.1 0 1 : ℂ)) / sl2Denom γ τ, by
    rw [sl2Act_im_eq]
    exact div_pos τ.2 (sq_pos_of_pos (norm_pos_iff.mpr (sl2Denom_ne_zero γ τ)))⟩

lemma sl2Act_val (γ : SL2Z) (τ : UHP) :
    (sl2Act γ τ).1 = ((γ.1 0 0 : ℂ) * τ.1 + (γ.1 0 1 : ℂ)) / sl2Denom γ τ := rfl

lemma sl2Act_im (γ : SL2Z) (τ : UHP) :
    (sl2Act γ τ).1.im = τ.1.im / ‖sl2Denom γ τ‖ ^ 2 :=
  sl2Act_im_eq γ τ

theorem sl2Act_one (τ : UHP) : sl2Act 1 τ = τ := by
  apply Subtype.ext
  simp [sl2Act, sl2Denom]

theorem sl2Act_mul (γ₁ γ₂ : SL2Z) (τ : UHP) :
    sl2Act (γ₁ * γ₂) τ = sl2Act γ₁ (sl2Act γ₂ τ) := by
  apply Subtype.ext
  have hd₂ : sl2Denom γ₂ τ ≠ 0 := sl2Denom_ne_zero γ₂ τ
  have hd₁₂ : sl2Denom (γ₁ * γ₂) τ ≠ 0 := sl2Denom_ne_zero (γ₁ * γ₂) τ
  have hd_comp : sl2Denom γ₁ (sl2Act γ₂ τ) ≠ 0 := sl2Denom_ne_zero γ₁ (sl2Act γ₂ τ)
  simp only [sl2Act_val, sl2Denom] at hd₂ hd₁₂ hd_comp ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hd₁₂ ⊢
  field_simp [hd₂, hd₁₂, hd_comp]
  ring

lemma sl2Act_S (τ : UHP) : (sl2Act sl2S τ).1 = -1 / τ.1 := by
  simp [sl2Act, sl2Denom, sl2S]

lemma sl2Act_T (τ : UHP) : (sl2Act sl2T τ).1 = τ.1 + 1 := by
  simp [sl2Act, sl2Denom, sl2T]

lemma sl2Act_T_inv (τ : UHP) : (sl2Act sl2T⁻¹ τ).1 = τ.1 - 1 := by
  have hTinv : sl2T⁻¹ = ⟨![![1, -1], ![0, 1]], by decide⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hTinv]; simp [sl2Act, sl2Denom, sub_eq_add_neg]

lemma sl2Act_negOne (τ : UHP) : sl2Act sl2NegOne τ = τ := by
  apply Subtype.ext
  simp [sl2Act, sl2Denom, sl2NegOne]

/-- Complexified Abelian gauge coupling `τ(θ, e) = θ / (2π) + i · (2π / e²) ∈ ℍ`. -/
def uhpOfCoupling (θ e : ℝ) (he : e ≠ 0) : UHP :=
  ⟨((θ / (2 * π) : ℝ) : ℂ) + I * ((2 * π / e ^ 2 : ℝ) : ℂ), by
    have hpos : 0 < 2 * π / e ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero he)
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith⟩

/-- The self-dual pure-imaginary point `τ = i ∈ ℍ`. -/
def uhpI : UHP := ⟨I, by simp⟩

lemma uhpOfCoupling_shift_two_pi (θ e : ℝ) (he : e ≠ 0) :
    uhpOfCoupling (θ + 2 * π) e he = sl2Act sl2T (uhpOfCoupling θ e he) := by
  apply Subtype.ext
  rw [sl2Act_T]
  simp only [uhpOfCoupling]
  have hdiv : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by
    rw [add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
  rw [hdiv]; push_cast; ring

/-- The Witten-effect physical electric charge `Q_e(θ; n_e, n_m) = n_e + (θ / 2π) n_m` of a
dyon with electric and magnetic quantum numbers `(n_e, n_m)`. -/
def wittenElectricCharge (θ : ℝ) (n_e n_m : ℤ) : ℝ :=
  (n_e : ℝ) + θ / (2 * π) * (n_m : ℝ)

theorem wittenElectricCharge_shift_two_pi (θ : ℝ) (n_e n_m : ℤ) :
    wittenElectricCharge (θ + 2 * π) n_e n_m = wittenElectricCharge θ (n_e + n_m) n_m := by
  unfold wittenElectricCharge
  have hdiv : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by
    rw [add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
  rw [hdiv]; push_cast; ring

theorem wittenElectricCharge_T_invariant (θ : ℝ) (q : ℤ × ℤ) :
    wittenElectricCharge (θ + 2 * π) (dyonAct sl2T q).1 (dyonAct sl2T q).2 =
      wittenElectricCharge θ q.1 q.2 := by
  rcases q with ⟨n_e, n_m⟩
  rw [dyonAct_T, wittenElectricCharge_shift_two_pi]
  simp only [sub_add_cancel]

theorem wittenEffect_monopole_shift (θ : ℝ) :
    wittenElectricCharge (θ + 2 * π) 0 1 = wittenElectricCharge θ 1 1 := by
  simpa using wittenElectricCharge_shift_two_pi θ 0 1

theorem wittenEffect_monopole_at_pi : wittenElectricCharge π 0 1 = 1 / 2 := by
  unfold wittenElectricCharge
  have hpi : π ≠ 0 := pi_ne_zero
  push_cast
  field_simp [hpi]
  norm_num

lemma wittenElectricCharge_eq_re (θ e : ℝ) (he : e ≠ 0) (n_e n_m : ℤ) :
    ((n_e : ℂ) + (uhpOfCoupling θ e he).1 * (n_m : ℂ)).re = wittenElectricCharge θ n_e n_m := by
  unfold uhpOfCoupling wittenElectricCharge
  rw [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    mul_zero, sub_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Normalized dyon central charge `Z(n_e, n_m; τ) = (n_e + τ n_m) / √(Im τ)`, whose modulus
gives the `SL(2, ℤ)`-invariant BPS dyon mass. -/
def dyonCentralCharge (q : ℤ × ℤ) (τ : UHP) : ℂ :=
  ((q.1 : ℂ) + τ.1 * (q.2 : ℂ)) / (Real.sqrt τ.1.im : ℂ)

/-- Exact `SL(2, ℤ)` covariance of the normalized dyon central charge: it transforms by the
pure `U(1)` phase `‖c τ + d‖ / (c τ + d)`. -/
theorem dyonCentralCharge_sl2Act (γ : SL2Z) (q : ℤ × ℤ) (τ : UHP) :
    dyonCentralCharge (dyonAct γ q) (sl2Act γ τ) =
      ((‖sl2Denom γ τ‖ : ℂ) / sl2Denom γ τ) * dyonCentralCharge q τ := by
  have hd : sl2Denom γ τ ≠ 0 := sl2Denom_ne_zero γ τ
  have hnorm_pos : 0 < ‖sl2Denom γ τ‖ := norm_pos_iff.mpr hd
  have hsqrt_pos : 0 < Real.sqrt τ.1.im := Real.sqrt_pos.mpr τ.2
  have hdet_c : (γ.1 0 0 : ℂ) * (γ.1 1 1 : ℂ) - (γ.1 0 1 : ℂ) * (γ.1 1 0 : ℂ) = 1 := by
    exact_mod_cast sl2z_det_eq_one γ
  have hnum : ((dyonAct γ q).1 : ℂ) + (sl2Act γ τ).1 * ((dyonAct γ q).2 : ℂ) =
      ((q.1 : ℂ) + τ.1 * (q.2 : ℂ)) / sl2Denom γ τ := by
    rw [sl2Act_val]
    have hcalc : ((dyonAct γ q).1 : ℂ) * sl2Denom γ τ +
        ((γ.1 0 0 : ℂ) * τ.1 + (γ.1 0 1 : ℂ)) * ((dyonAct γ q).2 : ℂ) =
        ((q.1 : ℂ) + τ.1 * (q.2 : ℂ)) := by
      simp only [dyonAct, sl2Denom, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg]
      calc ((γ.1 0 0 : ℂ) * (q.1 : ℂ) - (γ.1 0 1 : ℂ) * (q.2 : ℂ)) *
              ((γ.1 1 0 : ℂ) * τ.1 + (γ.1 1 1 : ℂ)) +
            ((γ.1 0 0 : ℂ) * τ.1 + (γ.1 0 1 : ℂ)) *
              (-(γ.1 1 0 : ℂ) * (q.1 : ℂ) + (γ.1 1 1 : ℂ) * (q.2 : ℂ))
          = ((γ.1 0 0 : ℂ) * (γ.1 1 1 : ℂ) - (γ.1 0 1 : ℂ) * (γ.1 1 0 : ℂ)) *
              ((q.1 : ℂ) + τ.1 * (q.2 : ℂ)) := by ring
        _ = (q.1 : ℂ) + τ.1 * (q.2 : ℂ) := by rw [hdet_c, one_mul]
    field_simp [hd]
    exact hcalc
  have hden : Real.sqrt (sl2Act γ τ).1.im = Real.sqrt τ.1.im / ‖sl2Denom γ τ‖ := by
    rw [sl2Act_im, Real.sqrt_div τ.2.le, Real.sqrt_sq hnorm_pos.le]
  unfold dyonCentralCharge
  rw [hnum, hden, Complex.ofReal_div]
  have hsqrt_c : (Real.sqrt τ.1.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hnorm_c : (‖sl2Denom γ τ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  field_simp [hd, hsqrt_c, hnorm_c]

/-- **Exact `SL(2, ℤ)` Invariance of the Dyon BPS Mass:**
`‖dyonCentralCharge (dyonAct γ q) (sl2Act γ τ)‖ = ‖dyonCentralCharge q τ‖` for all
`γ ∈ SL(2, ℤ)`, `q ∈ ℤ × ℤ`, and `τ ∈ ℍ`. -/
theorem norm_dyonCentralCharge_sl2Act (γ : SL2Z) (q : ℤ × ℤ) (τ : UHP) :
    ‖dyonCentralCharge (dyonAct γ q) (sl2Act γ τ)‖ = ‖dyonCentralCharge q τ‖ := by
  rw [dyonCentralCharge_sl2Act, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (sl2Denom_ne_zero γ τ)), one_mul]

/-- **Master Summary Theorem for DSZ Quantization, the Witten Effect, and `SL(2, ℤ)` Dyon
Covariance.** -/
theorem witten_effect_sl2z_master :
    (∀ γ q₁ q₂, dszPairing (dyonAct γ q₁) (dyonAct γ q₂) = dszPairing q₁ q₂) ∧
    (sl2S ^ 2 = sl2NegOne ∧ sl2S ^ 4 = 1 ∧ (sl2S * sl2T) ^ 3 = sl2NegOne) ∧
    (∀ τ, sl2Act 1 τ = τ) ∧
    (∀ γ₁ γ₂ τ, sl2Act (γ₁ * γ₂) τ = sl2Act γ₁ (sl2Act γ₂ τ)) ∧
    (∀ θ n_e n_m, wittenElectricCharge (θ + 2 * π) n_e n_m = wittenElectricCharge θ (n_e + n_m) n_m) ∧
    (wittenElectricCharge π 0 1 = 1 / 2) ∧
    (∀ γ q τ, ‖dyonCentralCharge (dyonAct γ q) (sl2Act γ τ)‖ = ‖dyonCentralCharge q τ‖) :=
  ⟨dszPairing_dyonAct, ⟨sl2S_sq, sl2S_pow_four, sl2ST_cube⟩, sl2Act_one, sl2Act_mul,
   wittenElectricCharge_shift_two_pi, wittenEffect_monopole_at_pi, norm_dyonCentralCharge_sl2Act⟩

end

end EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality
