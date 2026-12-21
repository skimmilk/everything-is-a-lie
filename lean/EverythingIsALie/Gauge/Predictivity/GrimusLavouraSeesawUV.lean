/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import EverythingIsALie.Gauge.Predictivity.UVFlavonPredictivity

/-!
# Grimus–Joshipura–Lavoura Indirect Type-I Seesaw UV Analysis for Two-Zero `A₁`

`UVFlavonPredictivity.lean` showed that linear Abelian charge selection on `L_i L_j` forces
`k ≥ 3` scalars for Two-Zero `A₁`, inverting its `+4` EFT prediction margin to `≤ -3` / `≤ -8`. This
module analyzes **indirect Type-I seesaw zeros**
`M_ν = -M_D M_R⁻¹ M_Dᵀ` with diagonal `M_D` (Grimus–Joshipura–Lavoura, Eur. Phys. J. C 36 (2004)
227, `hep-ph/0405016`), deriving parameter counts and scalar-sector bounds directly from
matrix inversion, orbit–stabilizer weights, and Abelian charge constraints:

1. **Exact Algebraic Seesaw Inversion (`gjl_seesaw_A1_iff_MR_zeros`):**
   Over ANY field `K`, for invertible diagonal `M_D = diag(d₀, d₁, d₂)` and invertible symmetric
   `M_R`: `M_ν 0 0 = 0 ∧ M_ν 0 1 = 0` (`A₁`) ↔ `M_R.adjugate 0 0 = 0 ∧ M_R.adjugate 0 1 = 0` ↔
   `M_R 1 2 = 0 ∧ M_R 2 2 = 0` (exact `D₂`, with `det M_R = -(M_R 0 2)² M_R 1 1 ≠ 0` and
   non-decoupling `M_ν 0 2 = -d₀ d₂ / M_R 0 2 ≠ 0`), plus exact converse & forward inverse.
2. **Exact Santamaria Orbit–Stabilizer Count (`gjl_seesaw_yukawa_majorana_param_count`):**
   `3` complex entries in `M_D` (`6` real) + `4` in `M_R` (`8` real) = `14` raw real parameters;
   `U(1)_L³ × U(1)_{νR}³` has discrete `ℤ₂` stabilizer (`ε = ±1`) and `6 × 6` phase-weight matrix
   `det = -2 ≠ 0`, absorbing all `6` continuous phases to leave **`14 - 6 = 8`** derived
   Yukawa+Majorana parameters (already cutting the `+4` EFT prediction margin to `+1`).
3. **Exact Abelian Singlet-Flavon Bounds & Sharpness (`gjl_MR_abelian_singlet_lower_bound`):**
   Under `q(ν_{Ri}) = q(L_i) = q i` (diagonal `M_D` with SM Higgs `q(H) = 0`), bare mass (`k = 0`)
   is IMPOSSIBLE over EVERY Abelian `G`, and single-sign/real singlets (`{0, s_a}`) require
   `k ≥ 2` (sharp over `ℤ` and `ZMod 5`). A single **complex** singlet (`{0, +s, -s}`, using both
   `Φ` and `Φ*`) IS sharp at `k = 1` over `ℤ` (`q = ![1, -1, -3], s = 2`) and `ZMod 5`, and
   strictly forces `s ≠ -s` (`(2 : ℤ) • s ≠ 0`, genuinely complex scalar).
4. **UV Predictivity Verdict (`gjl_seesaw_uv_margin_strictly_negative`):**
   Even at the sharp `k = 1` complex-singlet floor, universal Abelian-invariant scalar-potential
   monomials (`|Φ|², |Φ|⁴, |H|²|Φ|²`) add `≥ 3` couplings (`≥ 2` pure VEV-orthogonal quartics),
   pushing UV parameters to `≥ 11 > 9` (**UV prediction margin `≤ -2`**, VEV-subtracted **`≤ -1`**), and
   `≤ -6` (`≤ -4` VEV-subtracted) for `2 ≤ k` (including all real/holomorphic singlets).

**Scope:** Covers diagonal-`M_D` Abelian GJL Type-I seesaw completions for `A₁`.
Non-diagonal `M_D` seesaw completions (multi-Higgs doublets) and non-Abelian flavor symmetries
(`A₄, S₄, Δ(27)`) are analyzed separately.
-/

namespace EverythingIsALie.Gauge.Predictivity
open EverythingIsALie.Gauge.RG
open Matrix

/-! ### 1. Exact Algebraic Type-I Seesaw Inversion Theorem for Two-Zero `A₁` -/

/-- Diagonal-`M_D` Type-I seesaw light Majorana mass matrix `M_ν = -(M_D * M_R⁻¹ * M_Dᵀ)`. -/
noncomputable def gjlSeesawMass {K : Type*} [Field K]
    (d : Fin 3 → K) (MR : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  -(Matrix.diagonal d * MR⁻¹ * (Matrix.diagonal d).transpose)

/-- Seesaw inverse `M_R = -(M_Dᵀ * M_ν⁻¹ * M_D)` recovering heavy `M_R` from light `M_ν`. -/
noncomputable def gjlInverseMR {K : Type*} [Field K]
    (d : Fin 3 → K) (Mν : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  -((Matrix.diagonal d).transpose * Mν⁻¹ * Matrix.diagonal d)

private lemma gjlInverseMR_eq_seesaw {K : Type*} [Field K]
    (d : Fin 3 → K) (M : Matrix (Fin 3) (Fin 3) K) :
    gjlInverseMR d M = gjlSeesawMass d M := by
  simp [gjlInverseMR, gjlSeesawMass, Matrix.diagonal_transpose]

private lemma symm_entry {K : Type*} {A : Matrix (Fin 3) (Fin 3) K}
    (hSym : A.transpose = A) (i j : Fin 3) : A j i = A i j := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun hSym i) j

private lemma gjlSeesawMass_apply {K : Type*} [Field K]
    (d : Fin 3 → K) (MR : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    gjlSeesawMass d MR i j = -(d i * MR⁻¹ i j * d j) := by
  simp [gjlSeesawMass, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]

private lemma inv_apply_eq_det_inv_mul_adjugate {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    A⁻¹ i j = A.det⁻¹ * A.adjugate i j := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

private lemma gjlSeesawMass_symm_and_det_ne_zero {K : Type*} [Field K]
    (d : Fin 3 → K) (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) K) (hSym : A.transpose = A) (hDet : A.det ≠ 0) :
    (gjlSeesawMass d A).transpose = gjlSeesawMass d A ∧
    (Matrix.diagonal d).det ≠ 0 ∧ (gjlSeesawMass d A).det ≠ 0 := by
  have hSymM : (gjlSeesawMass d A).transpose = gjlSeesawMass d A := by
    simp only [gjlSeesawMass, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_nonsing_inv, hSym, Matrix.mul_assoc]
  have hDetD : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero (hd 0) (hd 1)) (hd 2)
  have hDetM : (gjlSeesawMass d A).det ≠ 0 := by
    rw [gjlSeesawMass, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hNeg : (-1 : K) ^ Fintype.card (Fin 3) ≠ 0 := by simp
    exact mul_ne_zero hNeg (mul_ne_zero (mul_ne_zero hDetD (inv_ne_zero hDet)) hDetD)
  exact ⟨hSymM, hDetD, hDetM⟩

private lemma adjugate_fin3_entries {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) (hSym : A.transpose = A) :
    A.adjugate 0 0 = A 1 1 * A 2 2 - A 1 2 * A 1 2 ∧
    A.adjugate 0 1 = A 0 2 * A 1 2 - A 0 1 * A 2 2 ∧
    A.adjugate 0 2 = A 0 1 * A 1 2 - A 0 2 * A 1 1 ∧
    A.adjugate 1 1 = A 0 0 * A 2 2 - A 0 2 * A 0 2 ∧
    A.adjugate 1 2 = A 0 1 * A 0 2 - A 0 0 * A 1 2 ∧
    A.adjugate 2 2 = A 0 0 * A 1 1 - A 0 1 * A 0 1 := by
  have h10 := symm_entry hSym 0 1; have h20 := symm_entry hSym 0 2; have h21 := symm_entry hSym 1 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]
    simp [Matrix.updateRow_apply]
    repeat first | rw [h10] | rw [h20] | rw [h21]
    try ring

private lemma det_fin3_symm {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) (hSym : A.transpose = A) :
    A.det = A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 1 2) +
            A 0 1 * (A 0 2 * A 1 2 - A 0 1 * A 2 2) +
            A 0 2 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) := by
  have h10 := symm_entry hSym 0 1; have h20 := symm_entry hSym 0 2; have h21 := symm_entry hSym 1 2
  rw [Matrix.det_fin_three]; simp only [h10, h20, h21]; ring

/-- **Exact Algebraic Seesaw Inversion Theorem for Two-Zero `A₁` (`gjl_seesaw_A1_iff_MR_zeros`):**
For invertible diagonal `M_D = diag(d)` and invertible symmetric `M_R` over ANY field `K`:
`M_ν 0 0 = 0 ∧ M_ν 0 1 = 0` ↔ `M_R.adjugate 0 0 = 0 ∧ M_R.adjugate 0 1 = 0` ↔
`M_R 1 2 = 0 ∧ M_R 2 2 = 0`, forcing `M_R.det = -(M_R 0 2)² * M_R 1 1` and `M_R 0 2 ≠ 0, M_R 1 1 ≠ 0`. -/
theorem gjl_seesaw_A1_iff_MR_zeros {K : Type*} [Field K]
    (d : Fin 3 → K) (hd : ∀ i, d i ≠ 0)
    (MR : Matrix (Fin 3) (Fin 3) K) (hSym : MR.transpose = MR) (hDet : MR.det ≠ 0) :
    ((gjlSeesawMass d MR 0 0 = 0 ∧ gjlSeesawMass d MR 0 1 = 0) ↔
      (MR.adjugate 0 0 = 0 ∧ MR.adjugate 0 1 = 0)) ∧
    ((MR.adjugate 0 0 = 0 ∧ MR.adjugate 0 1 = 0) ↔ (MR 1 2 = 0 ∧ MR 2 2 = 0)) ∧
    ((MR 1 2 = 0 ∧ MR 2 2 = 0) →
      MR.det = -(MR 0 2) ^ 2 * MR 1 1 ∧ MR 0 2 ≠ 0 ∧ MR 1 1 ≠ 0) := by
  have hEntry : ∀ i j : Fin 3, gjlSeesawMass d MR i j = 0 ↔ MR.adjugate i j = 0 := fun i j => by
    rw [gjlSeesawMass_apply, inv_apply_eq_det_inv_mul_adjugate]; simp [hd i, hd j, hDet]
  have hAdj := adjugate_fin3_entries MR hSym
  have hD := det_fin3_symm MR hSym
  have hEquiv2 : (MR.adjugate 0 0 = 0 ∧ MR.adjugate 0 1 = 0) ↔ (MR 1 2 = 0 ∧ MR 2 2 = 0) := by
    rw [hAdj.1, hAdj.2.1]
    constructor
    · rintro ⟨h00, h01⟩
      have hDet02 : MR.det = MR 0 2 * (MR 0 1 * MR 1 2 - MR 0 2 * MR 1 1) := by
        rw [hD, h00, h01]; ring
      have hA02ne : MR 0 1 * MR 1 2 - MR 0 2 * MR 1 1 ≠ 0 := fun h => by
        rw [h, mul_zero] at hDet02; exact hDet hDet02
      have hProd : MR 2 2 * (MR 0 1 * MR 1 2 - MR 0 2 * MR 1 1) = 0 := by
        calc MR 2 2 * (MR 0 1 * MR 1 2 - MR 0 2 * MR 1 1)
            = -(MR 1 2 * (MR 0 2 * MR 1 2 - MR 0 1 * MR 2 2)) -
              MR 0 2 * (MR 1 1 * MR 2 2 - MR 1 2 * MR 1 2) := by ring
          _ = 0 := by rw [h01, h00]; ring
      have h22 : MR 2 2 = 0 := (mul_eq_zero.mp hProd).resolve_right hA02ne
      rw [h22, mul_zero, zero_sub, neg_eq_zero, mul_self_eq_zero] at h00
      exact ⟨h00, h22⟩
    · rintro ⟨h12, h22⟩; rw [h12, h22]; constructor <;> ring
  refine ⟨by rw [hEntry 0 0, hEntry 0 1], hEquiv2, ?_⟩
  rintro ⟨h12, h22⟩
  have hDetF : MR.det = -(MR 0 2) ^ 2 * MR 1 1 := by rw [hD, h12, h22]; ring
  exact ⟨hDetF, fun h => hDet (by rw [hDetF, h]; ring), fun h => hDet (by rw [hDetF, h]; ring)⟩

/-- **Converse GJL Construction (`gjl_seesaw_converse_A1`):**
Any symmetric `M_R` with `M_R 1 2 = M_R 2 2 = 0` and `M_R 0 2 ≠ 0, M_R 1 1 ≠ 0` has
`det M_R = -(M_R 0 2)² M_R 1 1 ≠ 0` and yields invertible symmetric `A₁` `M_ν` with `M_ν 0 2 ≠ 0`. -/
theorem gjl_seesaw_converse_A1 {K : Type*} [Field K]
    (d : Fin 3 → K) (hd : ∀ i, d i ≠ 0)
    (MR : Matrix (Fin 3) (Fin 3) K) (hSym : MR.transpose = MR)
    (h12 : MR 1 2 = 0) (h22 : MR 2 2 = 0) (h02 : MR 0 2 ≠ 0) (h11 : MR 1 1 ≠ 0) :
    let Mν := gjlSeesawMass d MR
    MR.det = -(MR 0 2) ^ 2 * MR 1 1 ∧ MR.det ≠ 0 ∧
    Mν.transpose = Mν ∧ Mν.det ≠ 0 ∧ Mν 0 0 = 0 ∧ Mν 0 1 = 0 ∧
    Mν 0 2 = -(d 0 * d 2 / MR 0 2) ∧ Mν 0 2 ≠ 0 ∧
    Mν 1 2 = d 1 * d 2 * MR 0 1 / (MR 0 2 * MR 1 1) := by
  have hDetF : MR.det = -(MR 0 2) ^ 2 * MR 1 1 := by rw [det_fin3_symm MR hSym, h12, h22]; ring
  have hDet : MR.det ≠ 0 := by rw [hDetF]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h02)) h11
  have hIff := gjl_seesaw_A1_iff_MR_zeros d hd MR hSym hDet
  have hA1 := hIff.1.mpr (hIff.2.1.mpr ⟨h12, h22⟩)
  have ⟨hSymNu, _, hDetNu⟩ := gjlSeesawMass_symm_and_det_ne_zero d hd MR hSym hDet
  have hAdj := adjugate_fin3_entries MR hSym
  have hNu02 : gjlSeesawMass d MR 0 2 = -(d 0 * d 2 / MR 0 2) := by
    rw [gjlSeesawMass_apply, inv_apply_eq_det_inv_mul_adjugate, hAdj.2.2.1, hDetF, h12]
    field_simp [h02, h11]; ring
  have hNu02ne : gjlSeesawMass d MR 0 2 ≠ 0 := by
    rw [hNu02]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (hd 0) (hd 2)) h02)
  have hNu12 : gjlSeesawMass d MR 1 2 = d 1 * d 2 * MR 0 1 / (MR 0 2 * MR 1 1) := by
    rw [gjlSeesawMass_apply, inv_apply_eq_det_inv_mul_adjugate, hAdj.2.2.2.2.1, hDetF, h12]
    field_simp [h02, h11]; ring
  exact ⟨hDetF, hDet, hSymNu, hDetNu, hA1.1, hA1.2, hNu02, hNu02ne, hNu12⟩

/-- **Forward Exact Seesaw Inverse (`gjl_seesaw_forward_inverse_A1`):**
For ANY invertible symmetric `A₁` matrix `M_ν`, its seesaw inverse `M_R = -(M_Dᵀ M_ν⁻¹ M_D)`
satisfies `M_R 1 2 = M_R 2 2 = 0`, `M_R 0 2 ≠ 0, M_R 1 1 ≠ 0`, and recovers `gjlSeesawMass d M_R = M_ν`. -/
theorem gjl_seesaw_forward_inverse_A1 {K : Type*} [Field K]
    (d : Fin 3 → K) (hd : ∀ i, d i ≠ 0)
    (Mν : Matrix (Fin 3) (Fin 3) K) (hSym : Mν.transpose = Mν) (hDet : Mν.det ≠ 0)
    (h00 : Mν 0 0 = 0) (h01 : Mν 0 1 = 0) :
    let MR := gjlInverseMR d Mν
    MR.transpose = MR ∧ MR.det ≠ 0 ∧
    MR 1 2 = 0 ∧ MR 2 2 = 0 ∧ MR 0 2 ≠ 0 ∧ MR 1 1 ≠ 0 ∧
    gjlSeesawMass d MR = Mν := by
  have hDetNuF : Mν.det = -(Mν 0 2) ^ 2 * Mν 1 1 := by rw [det_fin3_symm Mν hSym, h00, h01]; ring
  have hNu02 : Mν 0 2 ≠ 0 := fun h => hDet (by rw [hDetNuF, h]; ring)
  have hNu11 : Mν 1 1 ≠ 0 := fun h => hDet (by rw [hDetNuF, h]; ring)
  have hAdj := adjugate_fin3_entries Mν hSym
  have ⟨hSymR, hDetD, hDetR⟩ := gjlSeesawMass_symm_and_det_ne_zero d hd Mν hSym hDet
  rw [gjlInverseMR_eq_seesaw]
  have hR12 : gjlSeesawMass d Mν 1 2 = 0 := by
    rw [gjlSeesawMass_apply, inv_apply_eq_det_inv_mul_adjugate, hAdj.2.2.2.2.1, h00, h01]; ring
  have hR22 : gjlSeesawMass d Mν 2 2 = 0 := by
    rw [gjlSeesawMass_apply, inv_apply_eq_det_inv_mul_adjugate, hAdj.2.2.2.2.2, h00, h01]; ring
  have hR02 : gjlSeesawMass d Mν 0 2 ≠ 0 := by
    rw [gjlSeesawMass_apply, inv_apply_eq_det_inv_mul_adjugate, hAdj.2.2.1, h01]
    have hE : 0 * Mν 1 2 - Mν 0 2 * Mν 1 1 = -(Mν 0 2 * Mν 1 1) := by ring
    rw [hE]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hd 0)
      (mul_ne_zero (inv_ne_zero hDet) (neg_ne_zero.mpr (mul_ne_zero hNu02 hNu11)))) (hd 2))
  have hR11 : gjlSeesawMass d Mν 1 1 ≠ 0 := by
    rw [gjlSeesawMass_apply, inv_apply_eq_det_inv_mul_adjugate, hAdj.2.2.2.1, h00]
    have hE : 0 * Mν 2 2 - Mν 0 2 * Mν 0 2 = -(Mν 0 2 * Mν 0 2) := by ring
    rw [hE]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hd 1)
      (mul_ne_zero (inv_ne_zero hDet) (neg_ne_zero.mpr (mul_ne_zero hNu02 hNu02)))) (hd 1))
  have hRec : gjlSeesawMass d (gjlSeesawMass d Mν) = Mν := by
    set D : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal d
    have hDU : IsUnit D.det := isUnit_iff_ne_zero.mpr hDetD
    have hMU : IsUnit Mν.det := isUnit_iff_ne_zero.mpr hDet
    have hRU : IsUnit (-(D * Mν⁻¹ * D)).det := by
      simpa [gjlSeesawMass, D, Matrix.diagonal_transpose] using isUnit_iff_ne_zero.mpr hDetR
    have hProd : (-(D * Mν⁻¹ * D)) * (-(D⁻¹ * Mν * D⁻¹)) = 1 := by
      calc (-(D * Mν⁻¹ * D)) * (-(D⁻¹ * Mν * D⁻¹))
          = D * Mν⁻¹ * (D * D⁻¹) * Mν * D⁻¹ := by simp [Matrix.mul_assoc]
        _ = D * (Mν⁻¹ * Mν) * D⁻¹ := by rw [Matrix.mul_nonsing_inv D hDU]; simp [Matrix.mul_assoc]
        _ = D * D⁻¹ := by rw [Matrix.nonsing_inv_mul Mν hMU]; simp
        _ = 1 := Matrix.mul_nonsing_inv D hDU
    have hInvEq : (-(D * Mν⁻¹ * D))⁻¹ = -(D⁻¹ * Mν * D⁻¹) := by
      calc (-(D * Mν⁻¹ * D))⁻¹ = (-(D * Mν⁻¹ * D))⁻¹ * ((-(D * Mν⁻¹ * D)) * (-(D⁻¹ * Mν * D⁻¹))) := by
            rw [hProd, Matrix.mul_one]
        _ = ((-(D * Mν⁻¹ * D))⁻¹ * (-(D * Mν⁻¹ * D))) * (-(D⁻¹ * Mν * D⁻¹)) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = -(D⁻¹ * Mν * D⁻¹) := by rw [Matrix.nonsing_inv_mul _ hRU, Matrix.one_mul]
    calc gjlSeesawMass d (gjlSeesawMass d Mν)
        = -(D * (-(D * Mν⁻¹ * D))⁻¹ * D) := by simp [gjlSeesawMass, D, Matrix.diagonal_transpose]
      _ = -(D * (-(D⁻¹ * Mν * D⁻¹)) * D) := by rw [hInvEq]
      _ = (D * D⁻¹) * Mν * (D⁻¹ * D) := by simp [Matrix.mul_assoc]
      _ = Mν := by rw [Matrix.mul_nonsing_inv D hDU, Matrix.nonsing_inv_mul D hDU]; simp
  exact ⟨hSymR, hDetR, hR12, hR22, hR02, hR11, hRec⟩

/-! ### 2. Exact Santamaria Orbit–Stabilizer Parameter Count (`14 - 6 = 8`) -/

/-- Diagonal-`M_D` GJL Type-I seesaw data: `3` complex Dirac + `4` complex heavy Majorana entries. -/
structure GJLSeesawData where
  d : Fin 3 → ℂ
  m00 : ℂ
  m01 : ℂ
  m02 : ℂ
  m11 : ℂ

/-- Heavy Majorana matrix `M_R` of `GJLSeesawData` with exact zeros `M_R 1 2 = M_R 2 2 = 0`. -/
def GJLSeesawData.majoranaMR (s : GJLSeesawData) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![s.m00, s.m01, s.m02; s.m01, s.m11, 0; s.m02, 0, 0]

/-- `U(1)_L³ × U(1)_{νR}³` rephasing action: `d_i ↦ u_{Li}⁻¹ u_{Ri} d_i`, `M_{R,ij} ↦ u_{Ri} u_{Rj} M_{R,ij}`. -/
noncomputable def gjlPhaseAct (uL uR : Fin 3 → ℂˣ) (s : GJLSeesawData) : GJLSeesawData where
  d i := (uL i : ℂ)⁻¹ * (uR i : ℂ) * s.d i
  m00 := (uR 0 : ℂ) * (uR 0 : ℂ) * s.m00
  m01 := (uR 0 : ℂ) * (uR 1 : ℂ) * s.m01
  m02 := (uR 0 : ℂ) * (uR 2 : ℂ) * s.m02
  m11 := (uR 1 : ℂ) * (uR 1 : ℂ) * s.m11

/-- `6 × 6` Lie-algebra phase-weight matrix of `(φ_L, φ_R)` on `(d₀, d₁, d₂, m00, m01, m02)`: `det = -2`. -/
def gjlPhaseWeightMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℚ :=
  Matrix.fromBlocks (-1) 1 0 !![2, 0, 0; 1, 1, 0; 1, 0, 1]

def gjlRawRealParams : ℕ := dimComplexMat 1 3 + dimComplexMat 1 4
def gjlRephasingOrbitDim : ℕ := 6
def gjlDerivedYukawaMajoranaParams : ℕ := gjlRawRealParams - gjlRephasingOrbitDim

/-- **Exact Santamaria Orbit–Stabilizer Theorem (`gjl_seesaw_yukawa_majorana_param_count`):**
Generic `GJLSeesawData` has discrete `ℤ₂` stabilizer (`ε = ±1`) under `gjlPhaseAct`,
`gjlPhaseWeightMatrix.det = -2 ≠ 0` (kernel `{0}`), absorbing all `6` continuous phases to give
**`14 - 6 = 8`** derived Yukawa+Majorana parameters (`+1` prediction margin before scalar potential). -/
theorem gjl_seesaw_yukawa_majorana_param_count :
    (∀ (s : GJLSeesawData) (uL uR : Fin 3 → ℂˣ),
      (∀ i, s.d i ≠ 0) → s.m00 ≠ 0 → s.m01 ≠ 0 → s.m02 ≠ 0 →
      gjlPhaseAct uL uR s = s →
      ∃ ε : ℂˣ, (ε = 1 ∨ ε = -1) ∧ (∀ i, uL i = ε) ∧ (∀ i, uR i = ε)) ∧
    gjlPhaseWeightMatrix.det = -2 ∧ gjlPhaseWeightMatrix.det ≠ 0 ∧
    (∀ φ : Fin 3 ⊕ Fin 3 → ℚ, gjlPhaseWeightMatrix *ᵥ φ = 0 → φ = 0) ∧
    gjlRawRealParams = 14 ∧ gjlDerivedYukawaMajoranaParams = 8 ∧
    (derivedMajoranaObsDim 3 3 : ℤ) - (gjlDerivedYukawaMajoranaParams : ℤ) = 1 := by
  have hStab : ∀ (s : GJLSeesawData) (uL uR : Fin 3 → ℂˣ),
      (∀ i, s.d i ≠ 0) → s.m00 ≠ 0 → s.m01 ≠ 0 → s.m02 ≠ 0 →
      gjlPhaseAct uL uR s = s →
      ∃ ε : ℂˣ, (ε = 1 ∨ ε = -1) ∧ (∀ i, uL i = ε) ∧ (∀ i, uR i = ε) := by
    intro s uL uR hd h00 h01 h02 hEq
    have hm00 : (uR 0 : ℂ) * (uR 0 : ℂ) = 1 :=
      mul_right_cancel₀ h00 (by simpa [gjlPhaseAct] using congrArg GJLSeesawData.m00 hEq)
    have hm01 : (uR 0 : ℂ) * (uR 1 : ℂ) = 1 :=
      mul_right_cancel₀ h01 (by simpa [gjlPhaseAct] using congrArg GJLSeesawData.m01 hEq)
    have hm02 : (uR 0 : ℂ) * (uR 2 : ℂ) = 1 :=
      mul_right_cancel₀ h02 (by simpa [gjlPhaseAct] using congrArg GJLSeesawData.m02 hEq)
    have hEps : uR 0 = 1 ∨ uR 0 = -1 := by
      have hSq : ((uR 0 : ℂ) - 1) * ((uR 0 : ℂ) + 1) = 0 := by linear_combination hm00
      rcases mul_eq_zero.mp hSq with h1 | h2
      · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
      · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2))
    have hR1 : uR 1 = uR 0 := Units.ext (by
      calc (uR 1 : ℂ) = (uR 0 : ℂ) * (uR 0 : ℂ) * (uR 1 : ℂ) := by rw [hm00, one_mul]
        _ = (uR 0 : ℂ) * ((uR 0 : ℂ) * (uR 1 : ℂ)) := by ring
        _ = (uR 0 : ℂ) := by rw [hm01, mul_one])
    have hR2 : uR 2 = uR 0 := Units.ext (by
      calc (uR 2 : ℂ) = (uR 0 : ℂ) * (uR 0 : ℂ) * (uR 2 : ℂ) := by rw [hm00, one_mul]
        _ = (uR 0 : ℂ) * ((uR 0 : ℂ) * (uR 2 : ℂ)) := by ring
        _ = (uR 0 : ℂ) := by rw [hm02, mul_one])
    have hRAll : ∀ i, uR i = uR 0 := fun i => by fin_cases i <;> first | rfl | exact hR1 | exact hR2
    have hLAll : ∀ i, uL i = uR 0 := fun i => by
      have hdi : (uL i : ℂ)⁻¹ * (uR i : ℂ) = 1 :=
        mul_right_cancel₀ (hd i) (by simpa [gjlPhaseAct] using congrFun (congrArg GJLSeesawData.d hEq) i)
      have hEqC : (uL i : ℂ) = (uR i : ℂ) := by
        calc (uL i : ℂ) = (uL i : ℂ) * ((uL i : ℂ)⁻¹ * (uR i : ℂ)) := by rw [hdi, mul_one]
          _ = ((uL i : ℂ) * (uL i : ℂ)⁻¹) * (uR i : ℂ) := by ring
          _ = (uR i : ℂ) := by rw [mul_inv_cancel₀ (uL i).ne_zero, one_mul]
      exact (Units.ext hEqC).trans (hRAll i)
    exact ⟨uR 0, hEps, hLAll, hRAll⟩
  have hDet : gjlPhaseWeightMatrix.det = -2 := by
    rw [gjlPhaseWeightMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Matrix.det_one,
      Matrix.det_fin_three]; simp; norm_num
  have hDetNe : gjlPhaseWeightMatrix.det ≠ 0 := by rw [hDet]; norm_num
  have hKer : ∀ φ : Fin 3 ⊕ Fin 3 → ℚ, gjlPhaseWeightMatrix *ᵥ φ = 0 → φ = 0 := fun φ hMul => by
    have hInv := Matrix.nonsing_inv_mul gjlPhaseWeightMatrix (isUnit_iff_ne_zero.mpr hDetNe)
    calc φ = 1 *ᵥ φ := (Matrix.one_mulVec φ).symm
      _ = (gjlPhaseWeightMatrix⁻¹ * gjlPhaseWeightMatrix) *ᵥ φ := by rw [hInv]
      _ = gjlPhaseWeightMatrix⁻¹ *ᵥ (gjlPhaseWeightMatrix *ᵥ φ) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMul, Matrix.mulVec_zero]
  refine ⟨hStab, hDet, hDetNe, hKer, by decide, by decide, ?_⟩
  have hObs : derivedMajoranaObsDim 3 3 = 9 := derivedMajoranaObsDim_three_exact.2.2.2.2.1
  have hPar : gjlDerivedYukawaMajoranaParams = 8 := by decide
  rw [hObs, hPar]; norm_num

/-! ### 3. Exact Abelian Singlet-Flavon Lower Bound & Sharpness for GJL `M_R` (`D₂`) -/

/-- `k` **complex** gauge-singlet scalars `Φ_a` (charges `±s_a`) + bare mass (`0`) realizing the
GJL `M_R` pattern (`M_R 1 2 = M_R 2 2 = 0`, entries `0, 1, 2, 3` allowed) under `q(ν_{Ri}) = q(L_i)`. -/
def GJLComplexSingletRealizes {G : Type*} [AddCommGroup G] {k : ℕ}
    (q : Fin 3 → G) (s : Fin k → G) : Prop :=
  (∀ e : SymEntry, e ≠ 4 → e ≠ 5 →
    entryCharge q e = 0 ∨ ∃ a : Fin k, entryCharge q e = s a ∨ entryCharge q e = -s a) ∧
  (entryCharge q 4 ≠ 0 ∧ ∀ a : Fin k, entryCharge q 4 ≠ s a ∧ entryCharge q 4 ≠ -s a) ∧
  (entryCharge q 5 ≠ 0 ∧ ∀ a : Fin k, entryCharge q 5 ≠ s a ∧ entryCharge q 5 ≠ -s a)

/-- `k` **real or holomorphic** (single-sign `+s_a` only) singlets + bare mass (`0`) for GJL `M_R`. -/
def GJLRealOrHolomorphicRealizes {G : Type*} [AddCommGroup G] {k : ℕ}
    (q : Fin 3 → G) (s : Fin k → G) : Prop :=
  (∀ e : SymEntry, e ≠ 4 → e ≠ 5 → entryCharge q e = 0 ∨ ∃ a : Fin k, entryCharge q e = s a) ∧
  (entryCharge q 4 ≠ 0 ∧ ∀ a : Fin k, entryCharge q 4 ≠ s a) ∧
  (entryCharge q 5 ≠ 0 ∧ ∀ a : Fin k, entryCharge q 5 ≠ s a)

private lemma gjl_two_slot_impossible {G : Type*} [AddCommGroup G]
    (q : Fin 3 → G) (c₁ c₂ : G)
    (h00 : q 0 + q 0 = c₁ ∨ q 0 + q 0 = c₂) (h01 : q 0 + q 1 = c₁ ∨ q 0 + q 1 = c₂)
    (h02 : q 0 + q 2 = c₁ ∨ q 0 + q 2 = c₂) (h11 : q 1 + q 1 = c₁ ∨ q 1 + q 1 = c₂)
    (h12 : q 1 + q 2 ≠ c₁ ∧ q 1 + q 2 ≠ c₂) (h22 : q 2 + q 2 ≠ c₁ ∧ q 2 + q 2 ≠ c₂) : False := by
  have hne : q 0 + q 1 ≠ q 0 + q 0 := fun h => by
    rw [add_left_cancel h] at h12; exact h02.elim h12.1 h12.2
  rcases h01 with h01 | h01 <;> rcases h00 with h00 | h00
  · exact hne (h01.trans h00.symm)
  · exact h02.elim
      (fun h => by rw [add_left_cancel (h.trans h01.symm)] at h22; exact h11.elim h22.1 h22.2)
      (fun h => h22.2 (by rw [add_left_cancel (h.trans h00.symm), h00]))
  · exact h02.elim
      (fun h => h22.1 (by rw [add_left_cancel (h.trans h00.symm), h00]))
      (fun h => by rw [add_left_cancel (h.trans h01.symm)] at h22; exact h11.elim h22.1 h22.2)
  · exact hne (h01.trans h00.symm)

/-- **Bare-Mass-Only (`k = 0`) No-Go Over EVERY Abelian Group `G`.** -/
theorem gjl_MR_bare_mass_only_impossible {G : Type*} [AddCommGroup G]
    (q : Fin 3 → G) (s : Fin 0 → G) : ¬ GJLComplexSingletRealizes q s := by
  rintro ⟨hA, h4, _⟩
  have h00 : q 0 + q 0 = 0 := (hA 0 (by decide) (by decide)).elim id (fun ⟨a, _⟩ => Fin.elim0 a)
  have h01 : q 0 + q 1 = 0 := (hA 1 (by decide) (by decide)).elim id (fun ⟨a, _⟩ => Fin.elim0 a)
  have h02 : q 0 + q 2 = 0 := (hA 2 (by decide) (by decide)).elim id (fun ⟨a, _⟩ => Fin.elim0 a)
  exact h4.1 (by
    calc q 1 + q 2 = (q 0 + q 1) + (q 0 + q 2) - (q 0 + q 0) := by abel
      _ = 0 := by rw [h01, h02, h00]; abel)

/-- **Exact Abelian Singlet-Flavon Lower Bounds (`gjl_MR_abelian_singlet_lower_bound`):**
Over ANY Abelian `G`: (1) `GJLComplexSingletRealizes` forces `1 ≤ k`; (2) at `k = 1`, `s 0 ≠ -s 0`
and `(2 : ℤ) • s 0 ≠ 0` (genuinely complex scalar `Φ ≠ Φ*`); (3) `GJLRealOrHolomorphicRealizes`
forces `2 ≤ k`. -/
theorem gjl_MR_abelian_singlet_lower_bound {G : Type*} [AddCommGroup G] :
    (∀ {k : ℕ} (q : Fin 3 → G) (s : Fin k → G), GJLComplexSingletRealizes q s → 1 ≤ k) ∧
    (∀ (q : Fin 3 → G) (s : Fin 1 → G), GJLComplexSingletRealizes q s →
      s 0 ≠ -s 0 ∧ (2 : ℤ) • s 0 ≠ 0) ∧
    (∀ {k : ℕ} (q : Fin 3 → G) (s : Fin k → G), GJLRealOrHolomorphicRealizes q s → 2 ≤ k) := by
  refine ⟨fun {k} q s hR => ?_, fun q s ⟨hA, h4, h5⟩ => ?_, fun {k} q s ⟨hA, h4, h5⟩ => ?_⟩
  · by_contra hlt; have hk0 : k = 0 := by omega
    subst hk0; exact gjl_MR_bare_mass_only_impossible q s hR
  · have hNe : s 0 ≠ -s 0 := fun hEq => by
      have hSlot : ∀ e : SymEntry, e ≠ 4 → e ≠ 5 → entryCharge q e = 0 ∨ entryCharge q e = s 0 :=
        fun e h4' h5' => (hA e h4' h5').elim Or.inl fun ⟨a, ha⟩ => by
          fin_cases a; exact Or.inr (ha.elim id fun h => h.trans hEq.symm)
      exact gjl_two_slot_impossible q 0 (s 0)
        (hSlot 0 (by decide) (by decide)) (hSlot 1 (by decide) (by decide))
        (hSlot 2 (by decide) (by decide)) (hSlot 3 (by decide) (by decide))
        ⟨h4.1, (h4.2 0).1⟩ ⟨h5.1, (h5.2 0).1⟩
    exact ⟨hNe, fun h2 => hNe (eq_neg_of_add_eq_zero_left (by simpa [two_zsmul] using h2))⟩
  · by_contra hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · have h0 : ∀ e : SymEntry, e ≠ 4 → e ≠ 5 → entryCharge q e = 0 ∨ entryCharge q e = 0 :=
        fun e h4' h5' => (hA e h4' h5').elim Or.inl (fun ⟨a, _⟩ => Fin.elim0 a)
      exact gjl_two_slot_impossible q 0 0
        (h0 0 (by decide) (by decide)) (h0 1 (by decide) (by decide))
        (h0 2 (by decide) (by decide)) (h0 3 (by decide) (by decide))
        ⟨h4.1, h4.1⟩ ⟨h5.1, h5.1⟩
    · have h1 : ∀ e : SymEntry, e ≠ 4 → e ≠ 5 → entryCharge q e = 0 ∨ entryCharge q e = s 0 :=
        fun e h4' h5' => (hA e h4' h5').elim Or.inl fun ⟨a, ha⟩ => by fin_cases a; exact Or.inr ha
      exact gjl_two_slot_impossible q 0 (s 0)
        (h1 0 (by decide) (by decide)) (h1 1 (by decide) (by decide))
        (h1 2 (by decide) (by decide)) (h1 3 (by decide) (by decide))
        ⟨h4.1, h4.2 0⟩ ⟨h5.1, h5.2 0⟩

/-- **Sharpness at `k = 1` Complex Singlet (`ℤ` / `U(1)` and `ZMod 5`):**
`q = ![1, -1, -3], s = ![2]` over `ℤ` (and `![1, 4, 2], ![2]` over `ZMod 5`). -/
theorem gjl_MR_one_complex_singlet_witness :
    GJLComplexSingletRealizes (G := ℤ) ![1, -1, -3] ![2] ∧
    GJLComplexSingletRealizes (G := ZMod 5) ![1, 4, 2] ![2] := by
  constructor <;> refine ⟨fun e h4 h5 => ?_,
    ⟨by decide, fun a => by fin_cases a; exact ⟨by decide, by decide⟩⟩,
    ⟨by decide, fun a => by fin_cases a; exact ⟨by decide, by decide⟩⟩⟩
  all_goals
    fin_cases e
    · exact Or.inr ⟨0, Or.inl (by decide)⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, Or.inr (by decide)⟩
    · exact Or.inr ⟨0, Or.inr (by decide)⟩
    · exact absurd rfl h4
    · exact absurd rfl h5

/-- **Sharpness at `k = 2` Real/Holomorphic Singlets (`ℤ` and `ZMod 5`):**
`q = ![0, 1, 2], s = ![1, 2]`. -/
theorem gjl_MR_two_holomorphic_singlet_witness :
    GJLRealOrHolomorphicRealizes (G := ℤ) ![0, 1, 2] ![1, 2] ∧
    GJLRealOrHolomorphicRealizes (G := ZMod 5) ![0, 1, 2] ![1, 2] := by
  constructor <;> refine ⟨fun e h4 h5 => ?_,
    ⟨by decide, fun a => by fin_cases a <;> decide⟩,
    ⟨by decide, fun a => by fin_cases a <;> decide⟩⟩
  all_goals
    fin_cases e
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide⟩
    · exact Or.inr ⟨1, by decide⟩
    · exact Or.inr ⟨1, by decide⟩
    · exact absurd rfl h4
    · exact absurd rfl h5

/-! ### 4. UV Predictivity Verdict for Diagonal-`M_D` Abelian GJL Type-I Seesaw -/

def gjlUVTotalParams (k : ℕ) : ℕ :=
  gjlDerivedYukawaMajoranaParams + extraPotentialParamsBeyondSM k
def gjlUVQuarticParams (k : ℕ) : ℕ :=
  gjlDerivedYukawaMajoranaParams + extraQuarticParamsBeyondSM k
def gjlUVNeutrinoMargin (k : ℕ) : ℤ :=
  (derivedMajoranaObsDim 3 3 : ℤ) - (gjlUVTotalParams k : ℤ)
def gjlUVQuarticMargin (k : ℕ) : ℤ :=
  (derivedMajoranaObsDim 3 3 : ℤ) - (gjlUVQuarticParams k : ℤ)

private lemma gjl_choose_two_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.choose n 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn; induction m with | zero => decide | succ r ih => rw [Nat.choose_succ_succ]; exact Nat.le_add_left_of_le ih

/-- Exact scalar-potential cost at `k = 1` (`|Φ|², |Φ|⁴, |H|²|Φ|²`) and monotonicity for `1 ≤ k`. -/
theorem gjl_extraPotentialBeyondSM_ge_one :
    extraPotentialParamsBeyondSM 1 = 3 ∧ extraQuarticParamsBeyondSM 1 = 2 ∧
    (∀ k, 1 ≤ k → 3 ≤ extraPotentialParamsBeyondSM k ∧ 2 ≤ extraQuarticParamsBeyondSM k) := by
  have h1S := extraScalarPotential_exact_and_bounds.1.1
  have h1Q := extraScalarPotential_exact_and_bounds.1.2
  refine ⟨by unfold extraPotentialParamsBeyondSM; rw [card_universalScalarMonomial, h1S]; decide,
    by unfold extraQuarticParamsBeyondSM; rw [card_universalQuarticMonomial, h1Q]; decide,
    fun k hk => ?_⟩
  have hc : 1 ≤ Nat.choose (k + 1) 2 := gjl_choose_two_ge_one (by omega)
  unfold extraPotentialParamsBeyondSM extraQuarticParamsBeyondSM
  rw [card_universalScalarMonomial, card_universalQuarticMonomial, h1S, h1Q]; omega

/-- **Main UV Verdict (`gjl_seesaw_uv_margin_strictly_negative`):**
For EVERY diagonal-`M_D` Abelian GJL Type-I seesaw completion of Two-Zero `A₁` over ANY Abelian
`G`, even at the sharp `k = 1` complex-singlet floor: `1 ≤ k`, `11 ≤ gjlUVTotalParams k`,
**`gjlUVNeutrinoMargin k ≤ -2 < 0`** (`gjlUVQuarticMargin k ≤ -1 < 0` VEV-subtracted), and
`≤ -6` (`≤ -4` VEV-subtracted) whenever `2 ≤ k`. -/
theorem gjl_seesaw_uv_margin_strictly_negative
    {G : Type*} [AddCommGroup G] {k : ℕ} (q : Fin 3 → G) (s : Fin k → G)
    (hReal : GJLComplexSingletRealizes q s) :
    1 ≤ k ∧ 11 ≤ gjlUVTotalParams k ∧
    gjlUVNeutrinoMargin k ≤ -2 ∧ gjlUVQuarticMargin k ≤ -1 ∧
    (2 ≤ k → 15 ≤ gjlUVTotalParams k ∧ gjlUVNeutrinoMargin k ≤ -6 ∧
      gjlUVQuarticMargin k ≤ -4) := by
  have hk1 : 1 ≤ k := gjl_MR_abelian_singlet_lower_bound.1 q s hReal
  have hPot1 := gjl_extraPotentialBeyondSM_ge_one.2.2 k hk1
  have hObs : derivedMajoranaObsDim 3 3 = 9 := derivedMajoranaObsDim_three_exact.2.2.2.2.1
  have hYM : gjlDerivedYukawaMajoranaParams = 8 := gjl_seesaw_yukawa_majorana_param_count.2.2.2.2.2.1
  refine ⟨hk1, by unfold gjlUVTotalParams; omega,
    by unfold gjlUVNeutrinoMargin gjlUVTotalParams; rw [hObs, hYM]; omega,
    by unfold gjlUVQuarticMargin gjlUVQuarticParams; rw [hObs, hYM]; omega, fun hk2 => ?_⟩
  have hPot2 := extraScalarPotential_exact_and_bounds.2.2.2.2.2.1 k hk2
  exact ⟨by unfold gjlUVTotalParams; omega,
    by unfold gjlUVNeutrinoMargin gjlUVTotalParams; rw [hObs, hYM]; omega,
    by unfold gjlUVQuarticMargin gjlUVQuarticParams; rw [hObs, hYM]; omega⟩

/-- **Corollary for Real/Holomorphic Singlet GJL Completions:** strictly `2 ≤ k`, `≤ -6` (`≤ -4`). -/
theorem gjl_holomorphic_uv_margin_le_neg_six
    {G : Type*} [AddCommGroup G] {k : ℕ} (q : Fin 3 → G) (s : Fin k → G)
    (hReal : GJLRealOrHolomorphicRealizes q s) :
    2 ≤ k ∧ gjlUVNeutrinoMargin k ≤ -6 ∧ gjlUVQuarticMargin k ≤ -4 := by
  have hk2 : 2 ≤ k := gjl_MR_abelian_singlet_lower_bound.2.2 q s hReal
  have hPot2 := extraScalarPotential_exact_and_bounds.2.2.2.2.2.1 k hk2
  have hObs : derivedMajoranaObsDim 3 3 = 9 := derivedMajoranaObsDim_three_exact.2.2.2.2.1
  have hYM : gjlDerivedYukawaMajoranaParams = 8 := gjl_seesaw_yukawa_majorana_param_count.2.2.2.2.2.1
  exact ⟨hk2, by unfold gjlUVNeutrinoMargin gjlUVTotalParams; rw [hObs, hYM]; omega,
    by unfold gjlUVQuarticMargin gjlUVQuarticParams; rw [hObs, hYM]; omega⟩

/-- **Direct Bridge to PDG/NuFIT/DESI-Compatible `massA1`:**
`massA1` admits exact GJL inverse `M_R = gjlInverseMR (fun _ => 1) massA1` (`M_R 1 2 = M_R 2 2 = 0`,
`gjlSeesawMass (fun _ => 1) M_R = massA1`), yet ANY Abelian completion enforcing those zeros turns
its `+4` EFT prediction margin strictly negative (`≤ -2` full potential, `≤ -1` VEV-subtracted). -/
theorem gjl_data_compatible_massA1_seesaw_bridge :
    let MR := gjlInverseMR (fun _ => (1 : ℂ)) massA1
    MR.transpose = MR ∧ MR.det ≠ 0 ∧ MR 1 2 = 0 ∧ MR 2 2 = 0 ∧
    gjlSeesawMass (fun _ => (1 : ℂ)) MR = massA1 ∧
    (gjlSeesawMass (fun _ => (1 : ℂ)) MR).rank = 3 ∧
    (∀ {G : Type} [AddCommGroup G] {k : ℕ} (q : Fin 3 → G) (s : Fin k → G),
      GJLComplexSingletRealizes q s →
      gjlUVNeutrinoMargin k ≤ -2 ∧ gjlUVQuarticMargin k ≤ -1) := by
  have hDet : massA1.det ≠ 0 := by
    have hE := congrArg Matrix.det massA1_hermitian_eigendecomp.1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Fin.prod_univ_three] at hE
    intro h0; rw [h0, zero_mul, mul_zero, zero_mul] at hE
    have hD := massA1_clears_pdg2024_nufit53_and_desi.1
    have hZ : (m1sqA1 = 0 ∨ m2sqA1 = 0) ∨ m3sqA1 = 0 := by simpa using hE.symm
    rcases hZ with (h | h) | h <;> linarith
  have hFwd := gjl_seesaw_forward_inverse_A1 (fun _ => (1 : ℂ)) (fun _ => one_ne_zero)
    massA1 massA1_symm_and_twoZeroA1.1 hDet massA1_symm_and_twoZeroA1.2.1
    massA1_symm_and_twoZeroA1.2.2.1
  refine ⟨hFwd.1, hFwd.2.1, hFwd.2.2.1, hFwd.2.2.2.1, hFwd.2.2.2.2.2.2,
    by rw [hFwd.2.2.2.2.2.2]; exact massA1_rank_eq_three_and_nondecoupling.1,
    fun q s hR => ⟨(gjl_seesaw_uv_margin_strictly_negative q s hR).2.2.1,
      (gjl_seesaw_uv_margin_strictly_negative q s hR).2.2.2.1⟩⟩

end EverythingIsALie.Gauge.Predictivity