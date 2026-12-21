/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.HigherForm.MaxwellSDuality4Manifold
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# 2D `c = 1` Compact Boson CFT: Narain Lattice, T-Duality, and `SL(2, ℤ)` Modular Invariance

This module constructs the Narain `(1, 1)` lattice theta function `Θ_R(τ)` and full torus partition
function `Z_CB(R, τ) = Θ_R(τ) / |η(τ)|²` of the two-dimensional `c = 1` compact boson CFT at
compactification radius `R > 0`, directly on top of the 4D Abelian Maxwell S-duality engine on
`S² × S²` (`Q = !![0, 1; 1, 0]`):

1. **Narain Hodge Period Metric (`isHodgeMetric_narainMetric`):**
   `narainMetric R = diag(R⁻², R²)` is a compatible positive-definite Hodge period metric for
   `s2xs2Form = !![0, 1; 1, 0]` (`Q G⁻¹ Q = G`).
2. **Conformal-Weight Expansion (`narainTheta_eq_conformal_tsum`, `narainTheta_eq_hL_hR`):**
   Identifies `Θ_R(τ) = ∑_{(n, w) ∈ ℤ²} q^{h_L} q̄^{h_R}` with left/right conformal weights
   `h_L(n, w; R) = (n / R + w R)² / 4`, `h_R(n, w; R) = (n / R - w R)² / 4`, integer spin
   `h_L - h_R = n w`, and scaling dimension `Δ = h_L + h_R = (n² / R² + w² R²) / 2`.
3. **Exact T-Duality (`narainTheta_t_duality`, `compactBosonZ_t_duality`):**
   For every `R > 0` and `τ ∈ ℍ`, `Θ_{1/R}(τ) = Θ_R(τ)` and `Z_CB(1 / R, τ) = Z_CB(R, τ)`.
4. **Full `SL(2, ℤ)` Modular Invariance (`compactBosonZ_sl2_invariant`):**
   Combines `Θ_R(-1 / τ) = ‖τ‖ Θ_R(τ)`, `Θ_R(τ + 1) = Θ_R(τ)`, and the Dedekind eta norm laws
   `‖η(-1 / τ)‖² = ‖τ‖ ‖η(τ)‖²`, `‖η(τ + 1)‖² = ‖η(τ)‖²` with `SL(2, ℤ) = ⟨S, T⟩` to prove
   `Z_CB(R, γ · τ) = Z_CB(R, τ)` for every `γ ∈ SL(2, ℤ)` and `τ ∈ ℍ`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.CompactBoson

open Matrix Complex Real EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality EverythingIsALie.Topology.VanDerBlij
open scoped Matrix BigOperators Real

noncomputable section

/-! ### Conformal Weights and Narain `(1, 1)` Hodge Period Metric -/

/-- Left-moving (holomorphic) conformal weight `h_L(n, w; R) = (n / R + w R)² / 4` of a compact
boson primary with momentum `n ∈ ℤ` and winding `w ∈ ℤ` at radius `R`. -/
def hL (R : ℝ) (n w : ℤ) : ℝ :=
  ((n : ℝ) / R + (w : ℝ) * R) ^ 2 / 4

/-- Right-moving (antiholomorphic) conformal weight `h_R(n, w; R) = (n / R - w R)² / 4` of a
compact boson primary with momentum `n ∈ ℤ` and winding `w ∈ ℤ` at radius `R`. -/
def hR (R : ℝ) (n w : ℤ) : ℝ :=
  ((n : ℝ) / R - (w : ℝ) * R) ^ 2 / 4

lemma hL_nonneg (R : ℝ) (n w : ℤ) : 0 ≤ hL R n w := by
  unfold hL; positivity

lemma hR_nonneg (R : ℝ) (n w : ℤ) : 0 ≤ hR R n w := by
  unfold hR; positivity

/-- Exact conformal spin `s = h_L - h_R = n w ∈ ℤ` for every radius `R ≠ 0`. -/
lemma hL_sub_hR {R : ℝ} (hRne : R ≠ 0) (n w : ℤ) :
    hL R n w - hR R n w = (n : ℝ) * (w : ℝ) := by
  unfold hL hR
  field_simp [hRne]
  ring

/-- Exact scaling dimension `Δ = h_L + h_R = ((n / R)² + (w R)²) / 2`. -/
lemma hL_add_hR (R : ℝ) (n w : ℤ) :
    hL R n w + hR R n w = (((n : ℝ) / R) ^ 2 + ((w : ℝ) * R) ^ 2) / 2 := by
  unfold hL hR
  ring

/-- T-duality exchanges momentum and winding in `h_L`. -/
lemma hL_inv (R : ℝ) (n w : ℤ) : hL (1 / R) n w = hL R w n := by
  unfold hL
  rw [one_div, div_inv_eq_mul, ← div_eq_mul_inv, add_comm]

/-- T-duality exchanges momentum and winding in `h_R` (with a sign flip inside the square). -/
lemma hR_inv (R : ℝ) (n w : ℤ) : hR (1 / R) n w = hR R w n := by
  unfold hR
  rw [one_div, div_inv_eq_mul, ← div_eq_mul_inv]
  ring

lemma latticeReal_s2xs2Form : latticeReal s2xs2Form = !![(0 : ℝ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (change ((s2xs2Form _ _ : ℤ) : ℝ) = _; norm_num [s2xs2Form])

/-- Diagonal Narain `(1, 1)` period metric `G_R = diag(R⁻², R²)` on `Γ_{1, 1} = ℤ²`. -/
def narainMetric (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![R⁻¹ ^ 2, R ^ 2]

/-- For every compactification radius `R > 0`, `narainMetric R = diag(R⁻², R²)` is a compatible
positive-definite Hodge period metric for `s2xs2Form = !![0, 1; 1, 0]`. -/
theorem isHodgeMetric_narainMetric {R : ℝ} (hRpos : 0 < R) :
    IsHodgeMetric s2xs2Form (narainMetric R) := by
  have hRne : R ≠ 0 := hRpos.ne'
  have hPos : (narainMetric R).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      simp [narainMetric]
    · simp only [star_trivial, narainMetric, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : 0 ≤ x 0 * (R⁻¹ ^ 2 * x 0) := by nlinarith [sq_nonneg (R⁻¹ * x 0)]
      have h1 : 0 ≤ x 1 * (R ^ 2 * x 1) := by nlinarith [sq_nonneg (R * x 1)]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i <;> simp [h.1, h.2]
      rcases hne with hx0 | hx1
      · have hpos0 : 0 < x 0 * (R⁻¹ ^ 2 * x 0) := by
          have : 0 < R⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hRpos)
          nlinarith [sq_pos_of_ne_zero hx0]
        linarith
      · have hpos1 : 0 < x 1 * (R ^ 2 * x 1) := by
          have : 0 < R ^ 2 := sq_pos_of_pos hRpos
          nlinarith [sq_pos_of_ne_zero hx1]
        linarith
  refine ⟨hPos, ?_⟩
  have hInv : (narainMetric R)⁻¹ = Matrix.diagonal ![R ^ 2, R⁻¹ ^ 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [narainMetric, Matrix.mul_apply, Fin.sum_univ_two,
        inv_mul_cancel₀ (pow_ne_zero 2 hRne), mul_inv_cancel₀ (pow_ne_zero 2 hRne)]
  rw [hInv, latticeReal_s2xs2Form]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [narainMetric, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]

/-! ### Narain Lattice Theta Function `Θ_R(τ)` and Conformal-Weight Expansion -/

/-- Narain `(1, 1)` lattice theta function `Θ_R(τ)` of the 2D compact boson at radius `R`, defined
as the untwisted Maxwell partition function on `S² × S²` with Hodge metric `diag(R⁻², R²)`. -/
def narainTheta (R : ℝ) (τ : UHP) : ℂ :=
  maxwellZ s2xs2Form (narainMetric R) τ

/-- Equivalence `ℤ × ℤ ≃ (Fin 2 → ℤ)` mapping `(n, w)` to `![n, w]`. -/
def pairEquivFin2 : ℤ × ℤ ≃ (Fin 2 → ℤ) where
  toFun nw := ![nw.1, nw.2]
  invFun k := (k 0, k 1)
  left_inv nw := by cases nw; rfl
  right_inv k := by ext i; fin_cases i <;> rfl

/-- Evaluates `-π * quadC (maxwellMat s2xs2Form (narainMetric R) τ) ![x, y]` explicitly. -/
lemma neg_pi_quadC_narain (R : ℝ) (τ : UHP) (x y : ℝ) :
    -π * quadC (maxwellMat s2xs2Form (narainMetric R) τ) ![x, y] =
      -((π : ℂ) * (τ.1.im : ℂ) * (((x ^ 2 * R⁻¹ ^ 2 + y ^ 2 * R ^ 2) : ℝ) : ℂ)) +
        2 * π * I * (τ.1.re : ℂ) * ((x * y : ℝ) : ℂ) := by
  rw [quadC_maxwellMat_eq]
  have hG : ![x, y] ⬝ᵥ (narainMetric R *ᵥ ![x, y]) = x ^ 2 * R⁻¹ ^ 2 + y ^ 2 * R ^ 2 := by
    simp [narainMetric, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hQ : ![x, y] ⬝ᵥ (latticeReal s2xs2Form *ᵥ ![x, y]) = 2 * (x * y) := by
    rw [latticeReal_s2xs2Form]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hG, hQ]
  push_cast
  ring

/-- Conformal-weight form of the Narain exponent for any real momentum/winding `(x, y)` and `R ≠ 0`:
`-π * quadC A(τ) ![x, y] = i π τ (x / R + y R)² / 2 - i π τ̄ (x / R - y R)² / 2`. -/
lemma neg_pi_quadC_narain_conformal {R : ℝ} (hRne : R ≠ 0) (τ : UHP) (x y : ℝ) :
    -π * quadC (maxwellMat s2xs2Form (narainMetric R) τ) ![x, y] =
      I * π * τ.1 * ((((x / R + y * R) ^ 2 / 2 : ℝ) : ℂ)) -
        I * π * starRingEnd ℂ τ.1 * ((((x / R - y * R) ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [neg_pi_quadC_narain]
  set a : ℝ := τ.1.re
  set b : ℝ := τ.1.im
  have hτ : τ.1 = (a : ℂ) + I * (b : ℂ) := by apply Complex.ext <;> simp [a, b]
  have hτc : starRingEnd ℂ τ.1 = (a : ℂ) - I * (b : ℂ) := by apply Complex.ext <;> simp [a, b]
  rw [hτc, hτ]
  push_cast
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRne
  field_simp [hRc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Explicit conformal-weight sum for the Narain `(1, 1)` lattice theta function `Θ_R(τ)`:
`Θ_R(τ) = ∑_{(n, w) ∈ ℤ²} exp(i π τ (n / R + w R)² / 2 - i π τ̄ (n / R - w R)² / 2)`. -/
theorem narainTheta_eq_conformal_tsum {R : ℝ} (hRne : R ≠ 0) (τ : UHP) :
    narainTheta R τ =
      ∑' nw : ℤ × ℤ,
        Complex.exp (I * π * τ.1 * ((((nw.1 : ℝ) / R + (nw.2 : ℝ) * R) ^ 2 / 2 : ℝ) : ℂ) -
          I * π * starRingEnd ℂ τ.1 * ((((nw.1 : ℝ) / R - (nw.2 : ℝ) * R) ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [narainTheta, maxwellZ_eq_tsum, ← pairEquivFin2.tsum_eq]
  refine tsum_congr fun nw => ?_
  have hfun : (fun i : Fin 2 => ((pairEquivFin2 nw i : ℤ) : ℝ)) = ![(nw.1 : ℝ), (nw.2 : ℝ)] := by
    ext i; fin_cases i <;> simp [pairEquivFin2]
  rw [hfun, neg_pi_quadC_narain_conformal hRne]

/-- Equivalent `q^{h_L} q̄^{h_R}` expansion of `Θ_R(τ)` in terms of `hL` and `hR`. -/
theorem narainTheta_eq_hL_hR {R : ℝ} (hRne : R ≠ 0) (τ : UHP) :
    narainTheta R τ =
      ∑' nw : ℤ × ℤ,
        Complex.exp (2 * π * I * τ.1 * (hL R nw.1 nw.2 : ℂ) -
          2 * π * I * starRingEnd ℂ τ.1 * (hR R nw.1 nw.2 : ℂ)) := by
  rw [narainTheta_eq_conformal_tsum hRne]
  refine tsum_congr fun nw => ?_
  congr 1
  unfold hL hR
  push_cast
  ring

/-! ### Shifted Gaussian Summability -/

/-- Summability of the shifted 1D Gaussian `k ↦ exp(-c (k + s)²)` over `ℤ` for any `c > 0`. -/
lemma summable_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ) + s) ^ 2)) := by
  have hdom : Summable (fun k : ℤ => Real.exp (c * s ^ 2) * Real.exp (-(c / 2) * (k : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_int_sq (half_pos hc)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hdom
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ ((k : ℝ) + 2 * s) ^ 2 := sq_nonneg _
  nlinarith

/-- Summability of the 2D shifted Narain Gaussian with arbitrary real twists and phases. -/
lemma summable_narain_shifted {R : ℝ} (hRpos : 0 < R) (τ : UHP) (b₀ b₁ : ℝ)
    (phase : ℤ × ℤ → ℝ) :
    Summable (fun nw : ℤ × ℤ =>
      Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) τ)
          ![(nw.1 : ℝ) + b₀, (nw.2 : ℝ) + b₁] +
        2 * π * I * (phase nw : ℂ))) := by
  have him : 0 < τ.1.im := τ.2
  have hc0 : 0 < π * τ.1.im * R⁻¹ ^ 2 := by positivity
  have hc1 : 0 < π * τ.1.im * R ^ 2 := by positivity
  have hs0 : Summable (fun n : ℤ => Real.exp (-(π * τ.1.im * R⁻¹ ^ 2) * ((n : ℝ) + b₀) ^ 2)) :=
    summable_exp_neg_mul_add_sq hc0 b₀
  have hs1 : Summable (fun w : ℤ => Real.exp (-(π * τ.1.im * R ^ 2) * ((w : ℝ) + b₁) ^ 2)) :=
    summable_exp_neg_mul_add_sq hc1 b₁
  have hprod : Summable (fun nw : ℤ × ℤ =>
      Real.exp (-(π * τ.1.im * R⁻¹ ^ 2) * ((nw.1 : ℝ) + b₀) ^ 2) *
        Real.exp (-(π * τ.1.im * R ^ 2) * ((nw.2 : ℝ) + b₁) ^ 2)) :=
    hs0.mul_of_nonneg hs1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_norm_bounded hprod fun nw => ?_
  rw [Complex.norm_exp, neg_pi_quadC_narain]
  have hre : (-((π : ℂ) * (τ.1.im : ℂ) *
        (((((nw.1 : ℝ) + b₀) ^ 2 * R⁻¹ ^ 2 + ((nw.2 : ℝ) + b₁) ^ 2 * R ^ 2) : ℝ) : ℂ)) +
        2 * π * I * (τ.1.re : ℂ) * ((((nw.1 : ℝ) + b₀) * ((nw.2 : ℝ) + b₁) : ℝ) : ℂ) +
        2 * π * I * (phase nw : ℂ)).re =
      -(π * τ.1.im * R⁻¹ ^ 2) * ((nw.1 : ℝ) + b₀) ^ 2 +
        -(π * τ.1.im * R ^ 2) * ((nw.2 : ℝ) + b₁) ^ 2 := by
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre, Real.exp_add]

/-! ### Exact T-Duality and `S`, `T` Modular Covariance of `Θ_R(τ)` -/

/-- **Exact T-Duality of the Narain Theta Function:**
For every compactification radius `R > 0` and modular parameter `τ ∈ ℍ`,
`Θ_{1 / R}(τ) = Θ_R(τ)`, realized by exchanging momentum and winding `(n, w) ↦ (w, n)`. -/
theorem narainTheta_t_duality {R : ℝ} (hRpos : 0 < R) (τ : UHP) :
    narainTheta (1 / R) τ = narainTheta R τ := by
  have hRne : R ≠ 0 := hRpos.ne'
  have hInvNe : (1 / R : ℝ) ≠ 0 := one_div_ne_zero hRne
  rw [narainTheta_eq_hL_hR hInvNe, narainTheta_eq_hL_hR hRne, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun nw => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hL_inv, hR_inv]

/-- The modular `S`-prefactor `(-i τ)^(b₊/2) (i τ̄)^(b₋/2)` on `S² × S²` (`b₊ = b₋ = 1`)
simplifies to `‖τ‖`. -/
lemma s2xs2_S_prefactor (τ : UHP) :
    (-I * τ.1) ^ ((posCount s2xs2Form : ℂ) / 2) *
      (I * starRingEnd ℂ τ.1) ^ ((negCount s2xs2Form : ℂ) / 2) = (‖τ.1‖ : ℂ) := by
  rw [s2xs2Form_counts.1, s2xs2Form_counts.2, Nat.cast_one]
  have hz_ne : -I * τ.1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [τ.2]
  have harg : (I * starRingEnd ℂ τ.1).arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.mp h).1; simp at this; linarith [τ.2]
  have hcp : (I * starRingEnd ℂ τ.1) ^ ((1 : ℂ) / 2) =
      starRingEnd ℂ ((-I * τ.1) ^ ((1 : ℂ) / 2)) := by
    have h1 := Complex.cpow_conj (I * starRingEnd ℂ τ.1) ((1 : ℂ) / 2) harg
    rw [show starRingEnd ℂ ((1 : ℂ) / 2) = (1 : ℂ) / 2 by rw [map_div₀, map_one, map_ofNat],
      show starRingEnd ℂ (I * starRingEnd ℂ τ.1) = -I * τ.1 by simp] at h1
    exact h1
  rw [hcp, Complex.mul_conj', Complex.norm_cpow_of_ne_zero hz_ne,
    show ((1 : ℂ) / 2).re = 1 / 2 by norm_num, show ((1 : ℂ) / 2).im = 0 by norm_num,
    mul_zero, Real.exp_zero, div_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
    ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- **Exact `S`-Covariance of the Narain Theta Function:**
For every `R > 0` and `τ ∈ ℍ`, `Θ_R(-1 / τ) = ‖τ‖ Θ_R(τ)`. -/
theorem narainTheta_S {R : ℝ} (hRpos : 0 < R) (τ : UHP) :
    narainTheta R (sl2Act sl2S τ) = (‖τ.1‖ : ℂ) * narainTheta R τ :=
  (maxwellZ_s2xs2 (isHodgeMetric_narainMetric hRpos) τ).1

/-- **Exact `T`-Invariance of the Narain Theta Function:**
For every `R` and `τ ∈ ℍ`, `Θ_R(τ + 1) = Θ_R(τ)`. -/
theorem narainTheta_T (R : ℝ) (τ : UHP) :
    narainTheta R (sl2Act sl2T τ) = narainTheta R τ :=
  maxwellZ_T_even s2xs2Form_even (narainMetric R) τ

/-! ### Dedekind Eta Norm Laws and Full `SL(2, ℤ)` Modular Invariance of `Z_CB(R, τ)` -/

private lemma norm_csqrt_sq (z : ℂ) : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [Complex.sqrt]
  · rw [Complex.sqrt, Complex.norm_cpow_of_ne_zero hz]
    simp only [Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat, zero_div, mul_zero, neg_zero, Real.exp_zero, div_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
    norm_num

/-- Non-vanishing of `‖η(τ)‖²` on the upper half-plane `ℍ`. -/
lemma norm_eta_sq_ne_zero (τ : UHP) : ((‖ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  have hne : ModularForm.eta τ.1 ≠ 0 := ModularForm.eta_ne_zero τ.2
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

/-- Exact `S`-transformation of the Dedekind eta squared modulus:
`‖η(-1 / τ)‖² = ‖τ‖ ‖η(τ)‖²` for every `τ ∈ ℍ`. -/
theorem norm_eta_sq_S (τ : UHP) :
    ‖ModularForm.eta (sl2Act sl2S τ).1‖ ^ 2 = ‖τ.1‖ * ‖ModularForm.eta τ.1‖ ^ 2 := by
  have hS : ModularForm.eta (sl2Act sl2S τ).1 =
      (Complex.sqrt I)⁻¹ * (Complex.sqrt τ.1 * ModularForm.eta τ.1) := by
    rw [sl2Act_S]
    simpa [Function.comp_apply, smul_eq_mul] using ModularForm.eta_comp_eq_csqrt_I_inv τ.2
  rw [hS, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow,
    norm_csqrt_sq I, norm_csqrt_sq τ.1, Complex.norm_I, inv_one, one_mul]

/-- Exact `T`-invariance of the Dedekind eta squared modulus:
`‖η(τ + 1)‖² = ‖η(τ)‖²` for every `τ ∈ ℍ`. -/
theorem norm_eta_sq_T (τ : UHP) :
    ‖ModularForm.eta (sl2Act sl2T τ).1‖ ^ 2 = ‖ModularForm.eta τ.1‖ ^ 2 := by
  have hT : ModularForm.eta (sl2Act sl2T τ).1 =
      Complex.exp (2 * π * I / 24) * ModularForm.eta τ.1 := by
    rw [sl2Act_T]
    unfold ModularForm.eta
    have hq : Function.Periodic.qParam 24 (τ.1 + 1) =
        Complex.exp (2 * π * I / 24) * Function.Periodic.qParam 24 τ.1 := by
      simp only [Function.Periodic.qParam, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hprod : (∏' n : ℕ, (1 - ModularForm.eta_q n (τ.1 + 1))) =
        ∏' n : ℕ, (1 - ModularForm.eta_q n τ.1) := by
      refine tprod_congr fun n => ?_
      rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(n + 1 : ℕ), ?_⟩
      push_cast; ring
    rw [hq, hprod, mul_assoc]
  have hphase : ‖Complex.exp (2 * π * I / 24)‖ = 1 := by
    rw [show (2 * π * I / 24 : ℂ) = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hT, norm_mul, hphase, one_mul]

/-- Full torus partition function `Z_CB(R, τ) = Θ_R(τ) / |η(τ)|²` of the 2D `c = 1` compact
boson CFT at radius `R > 0`. -/
def compactBosonZ (R : ℝ) (τ : UHP) : ℂ :=
  narainTheta R τ / ((‖ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ)

/-- **Exact T-Duality of the Compact Boson Partition Function:**
`Z_CB(1 / R, τ) = Z_CB(R, τ)` for all `R > 0` and `τ ∈ ℍ`. -/
theorem compactBosonZ_t_duality {R : ℝ} (hRpos : 0 < R) (τ : UHP) :
    compactBosonZ (1 / R) τ = compactBosonZ R τ := by
  unfold compactBosonZ
  rw [narainTheta_t_duality hRpos]

/-- **Exact `S`-Invariance of `Z_CB(R, τ)`:** `Z_CB(R, -1 / τ) = Z_CB(R, τ)`. -/
theorem compactBosonZ_S {R : ℝ} (hRpos : 0 < R) (τ : UHP) :
    compactBosonZ R (sl2Act sl2S τ) = compactBosonZ R τ := by
  unfold compactBosonZ
  rw [narainTheta_S hRpos, norm_eta_sq_S, Complex.ofReal_mul]
  have hτ : (‖τ.1‖ : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h0 => ?_)
    have := τ.2; simp [h0] at this
  exact mul_div_mul_left _ _ hτ

/-- **Exact `T`-Invariance of `Z_CB(R, τ)`:** `Z_CB(R, τ + 1) = Z_CB(R, τ)`. -/
theorem compactBosonZ_T (R : ℝ) (τ : UHP) :
    compactBosonZ R (sl2Act sl2T τ) = compactBosonZ R τ := by
  unfold compactBosonZ
  rw [narainTheta_T, norm_eta_sq_T]

private lemma sl2S_eq_modularGroup_S : sl2S = ModularGroup.S := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma sl2T_eq_modularGroup_T : sl2T = ModularGroup.T := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Full `SL(2, ℤ)` Modular Invariance of the 2D Compact Boson CFT:**
For every compactification radius `R > 0`, every modular transformation `γ ∈ SL(2, ℤ)`, and every
torus modulus `τ ∈ ℍ`, `Z_CB(R, γ · τ) = Z_CB(R, τ)`. -/
theorem compactBosonZ_sl2_invariant {R : ℝ} (hRpos : 0 < R) (γ : SL2Z) (τ : UHP) :
    compactBosonZ R (sl2Act γ τ) = compactBosonZ R τ := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL2Z) := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]; trivial
  revert τ
  refine Subgroup.closure_induction (p := fun g _ => ∀ τ : UHP, compactBosonZ R (sl2Act g τ) = compactBosonZ R τ)
    (fun g hg τ => ?_) (fun τ => by rw [sl2Act_one])
    (fun g₁ g₂ _ _ ih₁ ih₂ τ => by rw [sl2Act_mul, ih₁, ih₂])
    (fun g _ ih τ => by
      have h1 := ih (sl2Act g⁻¹ τ)
      rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] at h1
      exact h1.symm)
    hmem
  rcases hg with rfl | rfl
  · rw [← sl2S_eq_modularGroup_S]; exact compactBosonZ_S hRpos τ
  · rw [← sl2T_eq_modularGroup_T]; exact compactBosonZ_T R τ

/-! ### Non-Vacuity Sanity Checks at `τ = i` -/

/-- At `τ = i`, `Θ_R(i)` is strictly positive (and in particular non-zero) for every `R > 0`,
confirming that modular invariance and T-duality are non-trivial identities. -/
theorem narainTheta_uhpI_re_pos {R : ℝ} (hRpos : 0 < R) :
    0 < (narainTheta R uhpI).re := by
  have hterm : ∀ nw : ℤ × ℤ,
      Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) uhpI)
        ![(nw.1 : ℝ), (nw.2 : ℝ)]) =
        ((Real.exp (-(π * ((nw.1 : ℝ) ^ 2 * R⁻¹ ^ 2 + (nw.2 : ℝ) ^ 2 * R ^ 2))) : ℝ) : ℂ) := by
    intro nw
    rw [neg_pi_quadC_narain, Complex.ofReal_exp]
    congr 1
    simp [uhpI]
  have hsum_eq : narainTheta R uhpI =
      ∑' nw : ℤ × ℤ,
        ((Real.exp (-(π * ((nw.1 : ℝ) ^ 2 * R⁻¹ ^ 2 + (nw.2 : ℝ) ^ 2 * R ^ 2))) : ℝ) : ℂ) := by
    rw [narainTheta, maxwellZ_eq_tsum, ← pairEquivFin2.tsum_eq]
    refine tsum_congr fun nw => ?_
    have hfun : (fun i : Fin 2 => ((pairEquivFin2 nw i : ℤ) : ℝ)) = ![(nw.1 : ℝ), (nw.2 : ℝ)] := by
      ext i; fin_cases i <;> simp [pairEquivFin2]
    rw [hfun, hterm]
  have hs : Summable (fun nw : ℤ × ℤ =>
      Real.exp (-(π * ((nw.1 : ℝ) ^ 2 * R⁻¹ ^ 2 + (nw.2 : ℝ) ^ 2 * R ^ 2)))) := by
    have hsC := summable_narain_shifted hRpos uhpI 0 0 (fun _ => 0)
    have hcongr : (fun nw : ℤ × ℤ =>
        ((Real.exp (-(π * ((nw.1 : ℝ) ^ 2 * R⁻¹ ^ 2 + (nw.2 : ℝ) ^ 2 * R ^ 2))) : ℝ) : ℂ)) =
        fun nw : ℤ × ℤ => Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) uhpI)
          ![(nw.1 : ℝ) + 0, (nw.2 : ℝ) + 0] + 2 * π * I * ((0 : ℝ) : ℂ)) := by
      ext nw
      simp only [add_zero, Complex.ofReal_zero, mul_zero]
      exact (hterm nw).symm
    exact Complex.summable_ofReal.mp (hcongr ▸ hsC)
  rw [hsum_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have h0 : (0 : ℝ) < Real.exp (-(π * (((0 : ℤ) : ℝ) ^ 2 * R⁻¹ ^ 2 + ((0 : ℤ) : ℝ) ^ 2 * R ^ 2))) :=
    Real.exp_pos _
  exact lt_of_lt_of_le h0 (hs.le_tsum (0, 0) fun _ _ => (Real.exp_pos _).le)

/-- Non-vanishing of the full compact boson partition function at `τ = i` for every `R > 0`. -/
theorem compactBosonZ_uhpI_ne_zero {R : ℝ} (hRpos : 0 < R) :
    compactBosonZ R uhpI ≠ 0 := by
  unfold compactBosonZ
  refine div_ne_zero (fun h0 => ?_) (norm_eta_sq_ne_zero uhpI)
  have hpos := narainTheta_uhpI_re_pos hRpos
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end

end EverythingIsALie.GeneralizedSymmetries.CompactBoson
