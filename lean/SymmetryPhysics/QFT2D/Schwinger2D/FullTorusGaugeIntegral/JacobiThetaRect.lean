/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.JacobiTripleProduct
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Rectangular-Torus Jacobi Theta Function `ϑ₁(z | iρ)` & Dedekind `η(iρ)`

Constructs the rectangular-torus (`τ = iρ`, `ρ = L₂ / L₁ > 0`) Dedekind eta function `η(iρ)` and
Jacobi theta function `ϑ₁(z | iρ)` and derives their analytic and modular properties from
`jacobi_triple_product` and Mathlib's `jacobiTheta₂` and `ModularForm.eta`:

1. **Dedekind `η(iρ)` (`dedekindEtaRect`, `dedekindEtaRect_eq_eta`, `dedekindEtaRect_pos`):**
   identifies `η(iρ) = e^{-πρ/12} ∏'_{m : ℕ} (1 - e^{-2πρ(m+1)}) > 0` with `ModularForm.eta (iρ)`.
2. **Jacobi `ϑ₁(z | iρ)` (`jacobiTheta1Rect`, `jacobiTheta1Rect_eq_tsum`,
   `jacobiTheta1Rect_shift_half_eq_jacobiTheta₂`):** derives the exact Fourier expansion
   `-i ∑'_{k : ℤ} (-1)^k e^{-πρ(k+1/2)²} e^{2π i (k+1/2) z}` from `jacobi_triple_product`, proves
   exact quasi-periodicity under `z ↦ z + 1` and `z ↦ z + iρ`, exact iff zero characterization
   `ϑ₁(z | iρ) = 0 ↔ z ∈ ℤ + iρ ℤ`, and continuity on `ℂ`.
3. **Exact Modular `S`-Invariance (`detFlat_modular_S_core`):** proves
   `e^{-2πρ β₁²} |ϑ₁(β₂ + iρ β₁ | iρ) / η(iρ)|² = e^{-2πρ⁻¹ β₂²} |ϑ₁(β₁ + iρ⁻¹ β₂ | iρ⁻¹) / η(iρ⁻¹)|²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real BigOperators ComplexConjugate
open Filter _root_.Topology

noncomputable section

/-- Dedekind eta function at purely imaginary modular parameter `τ = iρ` (`ρ > 0`):
`η(iρ) = e^{-πρ/12} ∏_{m=1}^∞ (1 - e^{-2πρ m}) > 0`. -/
def dedekindEtaRect (ρ : ℝ) : ℝ :=
  Real.exp (-Real.pi * ρ / 12) * ∏' m : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)))

/-- Exact identification of `dedekindEtaRect ρ` with Mathlib's `ModularForm.eta (Complex.I * ρ)`. -/
theorem dedekindEtaRect_eq_eta {ρ : ℝ} (hρ : 0 < ρ) :
    (dedekindEtaRect ρ : ℂ) = ModularForm.eta (Complex.I * (ρ : ℂ)) := by
  unfold dedekindEtaRect ModularForm.eta
  have hq : Function.Periodic.qParam 24 (Complex.I * (ρ : ℂ)) = ((Real.exp (-Real.pi * ρ / 12) : ℝ) : ℂ) := by
    unfold Function.Periodic.qParam
    rw [Complex.ofReal_exp]; congr 1
    push_cast
    have hI : Complex.I * (Complex.I * (ρ : ℂ)) = -(ρ : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (ρ : ℂ)) / 24
        = 2 * (Real.pi : ℂ) * (Complex.I * (Complex.I * (ρ : ℂ))) / 24 := by ring
      _ = 2 * (Real.pi : ℂ) * (-(ρ : ℂ)) / 24 := by rw [hI]
      _ = -(Real.pi : ℂ) * (ρ : ℂ) / 12 := by ring
  have hprod : ∀ m : ℕ,
      ((1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
        1 - ModularForm.eta_q m (Complex.I * (ρ : ℂ)) := fun m => by
    rw [ModularForm.eta_q_eq_cexp]; push_cast
    congr 2
    calc -2 * (Real.pi : ℂ) * (ρ : ℂ) * ((m : ℂ) + 1)
        = (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * ((m : ℂ) + 1) * (ρ : ℂ)) := by
          rw [Complex.I_mul_I]; ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) + 1) * (Complex.I * (ρ : ℂ)) := by ring
  have hmp : Multipliable (fun m : ℕ => 1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) := by
    refine multipliable_one_add_of_summable (f := fun m : ℕ => -Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) ?_
    have hlt : Real.exp (-2 * Real.pi * ρ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
      (Real.exp (-2 * Real.pi * ρ))).congr fun m => ?_
    rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hq, Complex.ofReal_mul]
  have htprod : ((∏' m : ℕ, (1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) =
      ∏' m : ℕ, ((1 - Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) :=
    (hmp.hasProd.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal).tprod_eq.symm
  rw [htprod]; congr 1; exact tprod_congr hprod

theorem dedekindEtaRect_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < dedekindEtaRect ρ := by
  have hne : (dedekindEtaRect ρ : ℂ) ≠ 0 := by
    rw [dedekindEtaRect_eq_eta hρ]
    exact ModularForm.eta_ne_zero (by simp [UpperHalfPlane.upperHalfPlaneSet, hρ])
  have hneR : dedekindEtaRect ρ ≠ 0 := fun h => hne (by simp [h])
  have hnn : 0 ≤ dedekindEtaRect ρ := by
    unfold dedekindEtaRect
    refine mul_nonneg (Real.exp_pos _).le (tprod_nonneg fun m => ?_)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hneg : -2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) < 0 := by
      have : 0 < 2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    linarith [Real.exp_lt_one_iff.mpr hneg]
  exact lt_of_le_of_ne hnn hneR.symm

/-- Rectangular-torus Jacobi theta function `ϑ₁(z | iρ)` (`ρ > 0`) defined by its exact infinite product. -/
def jacobiTheta1Rect (ρ : ℝ) (z : ℂ) : ℂ :=
  ((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) *
    ∏' m : ℕ, ((1 - Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))) *
      (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))) *
      (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))))

private lemma q_exp_nat_pow {ρ : ℝ} (n : ℕ) :
    ((Real.exp (-Real.pi * ρ) : ℝ) : ℂ) ^ n = Complex.exp (-(Real.pi : ℂ) * (ρ : ℂ) * (n : ℂ)) := by
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring

private lemma jacobiTheta1Rect_lhs_jtp {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    let q : ℝ := Real.exp (-Real.pi * ρ)
    let w : ℂ := -((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z))
    (∏' m : ℕ, ((1 : ℂ) - ((q : ℂ) ^ (2 * (m + 1))))) *
        (∏' m : ℕ, ((1 + ((q : ℂ) ^ (2 * m + 1)) * w) * (1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹))) =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) *
        ∏' m : ℕ, ((1 - Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))) *
          (1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)))) := by
  intro q w
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set g1 : ℕ → ℂ := fun m => 1 - Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  set g2 : ℕ → ℂ := fun m => 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  set g3 : ℕ → ℂ := fun m => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * (m : ℂ))
  set g3s : ℕ → ℂ := fun m => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  have hfac1 : ∀ m : ℕ, (1 : ℂ) - (q : ℂ) ^ (2 * (m + 1)) = g1 m := fun m => by
    dsimp [g1, q]; rw [q_exp_nat_pow]; congr 2; push_cast; ring
  have hfac2 : ∀ m : ℕ, 1 + (q : ℂ) ^ (2 * m + 1) * w = g2 m := fun m => by
    dsimp [g2, w, q]
    rw [mul_neg, ← mul_assoc, ← pow_succ, q_exp_nat_pow, ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hfac3 : ∀ m : ℕ, 1 + (q : ℂ) ^ (2 * m + 1) * w⁻¹ = g3 m := fun m => by
    dsimp [g3, w, q]
    rw [inv_neg, mul_neg, mul_inv, ← mul_assoc, pow_succ, mul_assoc _ ((Real.exp (-Real.pi * ρ) : ℝ) : ℂ),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq0.ne'), mul_one, q_exp_nat_pow, ← Complex.exp_neg,
      ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmp1 : Multipliable g1 := (multipliable_one_sub_qsq hq0 hq1).congr hfac1
  have hmp2 : Multipliable g2 := (multipliable_one_add_geom hq0 hq1 w).congr fun m => by rw [mul_comm, hfac2 m]
  have hmp3 : Multipliable g3 := (multipliable_one_add_geom hq0 hq1 w⁻¹).congr fun m => by rw [mul_comm, hfac3 m]
  have hmp3s : Multipliable g3s := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * z))))).congr fun m => by
    dsimp [g3s, q]
    rw [neg_mul, mul_assoc ((Real.exp (-Real.pi * ρ) : ℝ) : ℂ), mul_comm (Complex.exp _),
      ← mul_assoc, ← pow_succ', q_exp_nat_pow, ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h3_split : (∏' m : ℕ, g3 m) = (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) * (∏' m : ℕ, g3s m) := by
    have hlim1 := hmp3.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    have hlim2 := (hmp3s.hasProd.tendsto_prod_nat).const_mul (1 - Complex.exp (-(2 * Real.pi * Complex.I * z)))
    refine tendsto_nhds_unique hlim1 (hlim2.congr fun N => ?_)
    change (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) * (∏ m ∈ Finset.range N, g3 (m + 1)) =
      ∏ m ∈ Finset.range (N + 1), g3 m
    have hg0 : g3 0 = 1 - Complex.exp (-(2 * Real.pi * Complex.I * z)) := by
      dsimp [g3]; simp
    rw [Finset.prod_range_succ', hg0, mul_comm]
  have hp1 : (∏' m : ℕ, ((1 : ℂ) - ((q : ℂ) ^ (2 * (m + 1))))) = ∏' m : ℕ, g1 m := tprod_congr hfac1
  have hp23 : (∏' m : ℕ, ((1 + ((q : ℂ) ^ (2 * m + 1)) * w) * (1 + ((q : ℂ) ^ (2 * m + 1)) * w⁻¹))) =
      (∏' m : ℕ, g2 m) * (∏' m : ℕ, g3 m) := by
    rw [tprod_congr fun m => by rw [hfac2 m, hfac3 m], hmp2.tprod_mul hmp3]
  have hp12 : (∏' m : ℕ, g1 m) * (∏' m : ℕ, g2 m) = ∏' m : ℕ, (g1 m * g2 m) := (hmp1.tprod_mul hmp2).symm
  have hp123 : (∏' m : ℕ, (g1 m * g2 m)) * (∏' m : ℕ, g3s m) = ∏' m : ℕ, (g1 m * g2 m * g3s m) :=
    ((hmp1.mul hmp2).tprod_mul hmp3s).symm
  rw [hp1, hp23, h3_split]
  calc (∏' m : ℕ, g1 m) * ((∏' m : ℕ, g2 m) * ((1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) * ∏' m : ℕ, g3s m))
      = (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) * (((∏' m : ℕ, g1 m) * (∏' m : ℕ, g2 m)) * ∏' m : ℕ, g3s m) := by ring
    _ = (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) * ∏' m : ℕ, (g1 m * g2 m * g3s m) := by rw [hp12, hp123]

/-- **Exact Fourier-Series Identity for `ϑ₁(z | iρ)` (derived from Jacobi's Triple Product):**
`ϑ₁(z | iρ) = -i ∑'_{k : ℤ} (-1)^k exp(-π ρ (k + 1/2)²) exp(2π i (k + 1/2) z)`. -/
theorem jacobiTheta1Rect_eq_tsum {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    jacobiTheta1Rect ρ z =
      (-Complex.I) * ∑' k : ℤ,
        ((-1 : ℂ) ^ k) * ((Real.exp (-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * z) := by
  set q : ℝ := Real.exp (-Real.pi * ρ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set w : ℂ := -((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z))
  have hw : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne') (Complex.exp_ne_zero _))
  have hjtp := jacobi_triple_product hq0 hq1 hw
  have hlhs_jtp := jacobiTheta1Rect_lhs_jtp hρ z
  have hpre : (-Complex.I) * ((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * z) *
      (1 - Complex.exp (-(2 * Real.pi * Complex.I * z))) =
      ((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z) := by
    have hsin : Complex.sin ((Real.pi : ℂ) * z) =
        (-Complex.I / 2) * (Complex.exp ((Real.pi : ℂ) * Complex.I * z) -
          Complex.exp (-((Real.pi : ℂ) * Complex.I * z))) := by
      rw [Complex.sin]
      have h1 : ((Real.pi : ℂ) * z * Complex.I) = (Real.pi : ℂ) * Complex.I * z := by ring
      have h2 : -((Real.pi : ℂ) * z) * Complex.I = -((Real.pi : ℂ) * Complex.I * z) := by ring
      rw [h1, h2]
      ring
    have hexp_mul : Complex.exp ((Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (-(2 * Real.pi * Complex.I * z)) =
        Complex.exp (-((Real.pi : ℂ) * Complex.I * z)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsin, mul_sub, mul_one, mul_assoc _ (Complex.exp _), hexp_mul]; push_cast; ring
  have htsum_mul : (-Complex.I) * ((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * z) *
      (∑' k : ℤ, ((q : ℂ) ^ (k.natAbs ^ 2)) * w ^ k) =
      (-Complex.I) * ∑' k : ℤ,
        ((-1 : ℂ) ^ k) * ((Real.exp (-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * z) := by
    rw [mul_assoc (-Complex.I), mul_assoc (-Complex.I), ← tsum_mul_left]
    congr 1; refine tsum_congr fun k => ?_
    have hw_zpow : w ^ k = (-1 : ℂ) ^ k * ((q : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) := by
      dsimp [w]
      rw [show -((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) =
          (-1 : ℂ) * ((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)) by ring,
        mul_zpow, mul_zpow, ← Complex.exp_int_mul]
      congr 1; congr 1; congr 1; ring
    have hq_all : ((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * ((q : ℂ) ^ (k.natAbs ^ 2)) * (q : ℂ) ^ k =
        ((Real.exp (-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
      dsimp [q]
      rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp,
        ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast
      have hsq : (k.natAbs : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
        cases k with
        | ofNat n => simp
        | negSucc n => simp [Int.natAbs_negSucc]; ring
      rw [hsq]; ring
    have hexp_z : Complex.exp ((Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) =
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hw_zpow]
    calc ((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * z) *
          ((q : ℂ) ^ (k.natAbs ^ 2) * ((-1 : ℂ) ^ k * ((q : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z))))
        = (-1 : ℂ) ^ k * (((Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ) * (q : ℂ) ^ (k.natAbs ^ 2) * (q : ℂ) ^ k) *
          (Complex.exp ((Real.pi : ℂ) * Complex.I * z) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) := by ring
      _ = _ := by rw [hq_all, hexp_z]
  unfold jacobiTheta1Rect
  rw [← hpre, mul_assoc, ← hlhs_jtp, hjtp, htsum_mul]

/-- Exact shift relation linking `jacobiTheta1Rect ρ` to Mathlib's `jacobiTheta₂` (`ϑ₃`):
`ϑ₁(z + 1/2 + iρ/2 | iρ) = e^{πρ/4} e^{-iπ z} jacobiTheta₂ z (iρ)`. -/
theorem jacobiTheta1Rect_shift_half_eq_jacobiTheta₂ {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    jacobiTheta1Rect ρ (z + 1 / 2 + Complex.I * (ρ : ℂ) / 2) =
      ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * z) *
        jacobiTheta₂ z (Complex.I * (ρ : ℂ)) := by
  rw [jacobiTheta1Rect_eq_tsum hρ, jacobiTheta₂, ← tsum_mul_left, ← tsum_mul_left]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ =>
    ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * z) *
      jacobiTheta₂_term n z (Complex.I * (ρ : ℂ)))]
  refine tsum_congr fun k => ?_
  change (-Complex.I) * ((-1 : ℂ) ^ k * ((Real.exp (-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + 1 / 2 + Complex.I * (ρ : ℂ) / 2))) =
    ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * z) *
      jacobiTheta₂_term (k + 1) z (Complex.I * (ρ : ℂ))
  dsimp only [jacobiTheta₂_term]
  have hphase : Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + 1 / 2 + Complex.I * (ρ : ℂ) / 2)) =
      Complex.I * (-1 : ℂ) ^ k * Complex.exp (-((Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1 / 2))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * z) := by
    have ha : 2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + 1 / 2 + Complex.I * (ρ : ℂ) / 2) =
        ((k : ℂ) * (Real.pi * Complex.I) + (Real.pi / 2) * Complex.I) +
        (-((Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1 / 2))) +
        2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * z := by
      push_cast; linear_combination (Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1 / 2) * Complex.I_mul_I
    rw [ha, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul,
      Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have hmi : (-Complex.I) * (-1 : ℂ) ^ k * (Complex.I * (-1 : ℂ) ^ k) = 1 := by
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_zpow]; norm_num
    linear_combination hsq - (-1 : ℂ) ^ k * (-1 : ℂ) ^ k * Complex.I_mul_I
  rw [hphase, Complex.ofReal_exp, Complex.ofReal_exp]
  calc (-Complex.I) * ((-1 : ℂ) ^ k * Complex.exp ((-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
        (Complex.I * (-1 : ℂ) ^ k * Complex.exp (-((Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1 / 2))) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * z)))
      = ((-Complex.I) * (-1 : ℂ) ^ k * (Complex.I * (-1 : ℂ) ^ k)) *
        (Complex.exp ((-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1 / 2))) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + 1 / 2) * z)) := by ring
    _ = Complex.exp ((Real.pi * ρ / 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * z) *
          Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℤ) : ℂ) * z +
            Real.pi * Complex.I * ((k + 1 : ℤ) : ℂ) ^ 2 * (Complex.I * (ρ : ℂ))) := by
        rw [hmi, one_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast
        linear_combination -(Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1) ^ 2 * Complex.I_mul_I

/-- Exact quasi-periodicity of `ϑ₁(z | iρ)` under `z ↦ z + 1`: `ϑ₁(z + 1 | iρ) = -ϑ₁(z | iρ)`. -/
theorem jacobiTheta1Rect_add_one {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    jacobiTheta1Rect ρ (z + 1) = -jacobiTheta1Rect ρ z := by
  rw [jacobiTheta1Rect_eq_tsum hρ, jacobiTheta1Rect_eq_tsum hρ, ← mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun k => ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + 1)) =
      -Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * z) := by
    have ha : 2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + 1) =
        2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * z +
        (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by push_cast; ring
    rw [ha, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
      one_zpow, mul_one, Complex.exp_pi_mul_I]; ring
  rw [hexp]; ring

/-- Exact quasi-periodicity of `ϑ₁(z | iρ)` under `z ↦ z + iρ`:
`ϑ₁(z + iρ | iρ) = -exp(πρ - 2π i z) ϑ₁(z | iρ)`. -/
theorem jacobiTheta1Rect_add_I_mul {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    jacobiTheta1Rect ρ (z + Complex.I * (ρ : ℂ)) =
      -Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * z) * jacobiTheta1Rect ρ z := by
  rw [jacobiTheta1Rect_eq_tsum hρ, jacobiTheta1Rect_eq_tsum hρ, mul_left_comm (-Complex.exp _)]
  congr 1
  rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ =>
    (-Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * z)) *
      ((-1 : ℂ) ^ n * ((Real.exp (-Real.pi * ρ * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * z)))]
  refine tsum_congr fun k => ?_
  change (-1 : ℂ) ^ k * ((Real.exp (-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + Complex.I * (ρ : ℂ))) =
    (-Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * z)) *
      ((-1 : ℂ) ^ (k + 1) * ((Real.exp (-Real.pi * ρ * (((k + 1 : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((((k + 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * z))
  have hneg : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
  rw [hneg, Complex.ofReal_exp, Complex.ofReal_exp]
  calc (-1 : ℂ) ^ k * Complex.exp ((-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + Complex.I * (ρ : ℂ)))
      = (-1 : ℂ) ^ k * Complex.exp (((-Real.pi * ρ * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (z + Complex.I * (ρ : ℂ))) := by
        rw [mul_assoc, Complex.exp_add]
    _ = (-1 : ℂ) ^ k * Complex.exp (((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * z) +
          ((-Real.pi * ρ * (((k + 1 : ℤ) : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((((k + 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * z) := by
        congr 2; push_cast
        linear_combination (2 * (Real.pi : ℂ) * (ρ : ℂ) * ((k : ℂ) + 1 / 2)) * Complex.I_mul_I
    _ = (-Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * z)) *
          (-(-1 : ℂ) ^ k * Complex.exp ((-Real.pi * ρ * (((k + 1 : ℤ) : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((((k + 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * z)) := by
        rw [Complex.exp_add, Complex.exp_add]; ring

private lemma tprod_one_add_eq_zero_iff {g : ℕ → ℂ} (hmp : Multipliable (fun m => 1 + g m))
    (hsum : Summable (fun m => ‖g m‖)) :
    (∏' m : ℕ, (1 + g m)) = 0 ↔ ∃ m : ℕ, 1 + g m = 0 := by
  constructor
  · intro h0; by_contra hall; push Not at hall
    exact tprod_one_add_ne_zero_of_summable hall hsum h0
  · rintro ⟨m₀, hm₀⟩
    have hlim := hmp.hasProd.tendsto_prod_nat
    have hev : ∀ N > m₀, (∏ m ∈ Finset.range N, (1 + g m)) = 0 := fun N hN =>
      Finset.prod_eq_zero (Finset.mem_range.mpr hN) hm₀
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀ + 1, fun N hN => (hev N (by omega)).symm⟩))

/-- **Exact Zero Characterization of `jacobiTheta1Rect ρ`:**
for every `ρ > 0` and `z ∈ ℂ`, `ϑ₁(z | iρ) = 0 ↔ ∃ n m : ℤ, z = n + iρ m`. -/
theorem jacobiTheta1Rect_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    jacobiTheta1Rect ρ z = 0 ↔ ∃ n m : ℤ, z = (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ) := by
  unfold jacobiTheta1Rect
  have hcne : (((2 * Real.exp (-Real.pi * ρ / 4) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hcne]
  set q : ℝ := Real.exp (-Real.pi * ρ)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq2 : q ^ 2 < 1 := by nlinarith
  set f1 : ℕ → ℂ := fun m => 1 - Complex.exp (-2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  set f2 : ℕ → ℂ := fun m => 1 - Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  set f3 : ℕ → ℂ := fun m => 1 - Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))
  have hmp1 : Multipliable f1 := (multipliable_one_sub_qsq hq0 hq1).congr fun m => by
    dsimp [f1, q]; rw [q_exp_nat_pow]; congr 2; push_cast; ring
  have hmp2 : Multipliable f2 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z)))).congr fun m => by
    dsimp [f2, q]
    rw [neg_mul, mul_assoc (q : ℂ), mul_comm (Complex.exp _), ← mul_assoc, ← pow_succ',
      q_exp_nat_pow, ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hmp3 : Multipliable f3 := (multipliable_one_add_geom hq0 hq1
      (-((q : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * z))))).congr fun m => by
    dsimp [f3, q]
    rw [neg_mul, mul_assoc (q : ℂ), mul_comm (Complex.exp _), ← mul_assoc, ← pow_succ',
      q_exp_nat_pow, ← sub_eq_add_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hprod_split : (∏' m : ℕ, f1 m * f2 m * f3 m) = (∏' m : ℕ, f1 m) * (∏' m : ℕ, f2 m) * (∏' m : ℕ, f3 m) := by
    rw [(hmp1.mul hmp2).tprod_mul hmp3, hmp1.tprod_mul hmp2]
  have hf1_ne : (∏' m : ℕ, f1 m) ≠ 0 := by
    have heq : (∏' m : ℕ, f1 m) = ∏' m : ℕ, ((1 : ℂ) - ((q : ℂ) ^ (2 * (m + 1)))) :=
      tprod_congr fun m => by dsimp [f1, q]; rw [q_exp_nat_pow]; congr 2; push_cast; ring
    rw [heq]; exact tprod_one_sub_qsq_ne_zero hq0 hq1
  have hsum2 : Summable (fun m : ℕ => ‖-Complex.exp (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖) := by
    refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left
      (Real.exp (-2 * Real.pi * z.im - 2 * Real.pi * ρ))).congr fun m => ?_
    rw [norm_neg, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * z - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)).re =
        -2 * Real.pi * z.im - 2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hre]; dsimp [q]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hsum3 : Summable (fun m : ℕ => ‖-Complex.exp (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ))‖) := by
    refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left
      (Real.exp (2 * Real.pi * z.im - 2 * Real.pi * ρ))).congr fun m => ?_
    rw [norm_neg, Complex.norm_exp]
    have hre : (-(2 * Real.pi * Complex.I * z) - 2 * Real.pi * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)).re =
        2 * Real.pi * z.im - 2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ) := by
      simp [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hre]; dsimp [q]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hprod_split, mul_eq_zero, mul_eq_zero, or_iff_right hf1_ne]
  have hf2_zero : (∏' m : ℕ, f2 m) = 0 ↔ ∃ m : ℕ, f2 m = 0 := by
    simpa [f2, sub_eq_add_neg] using tprod_one_add_eq_zero_iff (hmp2.congr fun m => by simp [f2, sub_eq_add_neg]) hsum2
  have hf3_zero : (∏' m : ℕ, f3 m) = 0 ↔ ∃ m : ℕ, f3 m = 0 := by
    simpa [f3, sub_eq_add_neg] using tprod_one_add_eq_zero_iff (hmp3.congr fun m => by simp [f3, sub_eq_add_neg]) hsum3
  rw [hf2_zero, hf3_zero]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsin_z : Complex.sin ((Real.pi : ℂ) * z) = 0 ↔ ∃ n : ℤ, z = (n : ℂ) := by
    rw [Complex.sin_eq_zero_iff]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact ⟨fun ⟨n, hn⟩ => ⟨n, mul_left_cancel₀ hpi (by linear_combination hn)⟩,
      fun ⟨n, hn⟩ => ⟨n, by rw [hn]; ring⟩⟩
  have hf2_z : ∀ m : ℕ, f2 m = 0 ↔ ∃ n : ℤ, z = (n : ℂ) - Complex.I * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ) := fun m => by
    dsimp [f2]; rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, mul_left_cancel₀ h2piI ?_⟩
      linear_combination hn + (2 * (Real.pi : ℂ) * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) * Complex.I_mul_I
    · rintro ⟨n, rfl⟩
      exact ⟨n, by linear_combination -(2 * (Real.pi : ℂ) * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) * Complex.I_mul_I⟩
  have hf3_z : ∀ m : ℕ, f3 m = 0 ↔ ∃ n : ℤ, z = (n : ℂ) + Complex.I * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ) := fun m => by
    dsimp [f3]; rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, mul_left_cancel₀ h2piI ?_⟩
      rw [Int.cast_neg]
      linear_combination -hn - (2 * (Real.pi : ℂ) * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) * Complex.I_mul_I
    · rintro ⟨n, rfl⟩
      refine ⟨-n, ?_⟩
      rw [Int.cast_neg]
      linear_combination -(2 * (Real.pi : ℂ) * (ρ : ℂ) * ((m + 1 : ℕ) : ℂ)) * Complex.I_mul_I
  rw [hsin_z]
  constructor
  · rintro (⟨n, rfl⟩ | ⟨m, hm⟩ | ⟨m, hm⟩)
    · exact ⟨n, 0, by simp⟩
    · obtain ⟨n, rfl⟩ := (hf2_z m).mp hm
      exact ⟨n, -((m + 1 : ℕ) : ℤ), by push_cast; ring⟩
    · obtain ⟨n, rfl⟩ := (hf3_z m).mp hm
      exact ⟨n, ((m + 1 : ℕ) : ℤ), by push_cast; ring⟩
  · rintro ⟨n, k, rfl⟩
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · right; left; refine ⟨(-k - 1).toNat, (hf2_z _).mpr ⟨n, ?_⟩⟩
      have hnat : (((-k - 1).toNat + 1 : ℕ) : ℤ) = -k := by omega
      have hc : ((((-k - 1).toNat + 1 : ℕ) : ℂ)) = -(k : ℂ) := by exact_mod_cast hnat
      rw [hc]; ring
    · left; exact ⟨n, by simp⟩
    · right; right; refine ⟨(k - 1).toNat, (hf3_z _).mpr ⟨n, ?_⟩⟩
      have hnat : (((k - 1).toNat + 1 : ℕ) : ℤ) = k := by omega
      have hc : ((((k - 1).toNat + 1 : ℕ) : ℂ)) = (k : ℂ) := by exact_mod_cast hnat
      rw [hc]

theorem continuous_jacobiTheta1Rect {ρ : ℝ} (hρ : 0 < ρ) : Continuous (jacobiTheta1Rect ρ) := by
  have hrew : jacobiTheta1Rect ρ = fun z : ℂ =>
      ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2)) *
        jacobiTheta₂ (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2) (Complex.I * (ρ : ℂ)) := funext fun z => by
    have h := jacobiTheta1Rect_shift_half_eq_jacobiTheta₂ hρ (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2)
    have harg : z - 1 / 2 - Complex.I * (ρ : ℂ) / 2 + 1 / 2 + Complex.I * (ρ : ℂ) / 2 = z := by ring
    rwa [harg] at h
  rw [hrew]
  have hcont_t2 : Continuous (fun z : ℂ => jacobiTheta₂ (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2) (Complex.I * (ρ : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hca : ContinuousAt (fun u : ℂ => jacobiTheta₂ u (Complex.I * (ρ : ℂ)))
        (z - 1 / 2 - Complex.I * (ρ : ℂ) / 2) :=
      (differentiableAt_jacobiTheta₂_fst _ (by simp [hρ])).continuousAt
    have hshift : Continuous (fun w : ℂ => w - 1 / 2 - Complex.I * (ρ : ℂ) / 2) :=
      (continuous_id.sub continuous_const).sub continuous_const
    exact ContinuousAt.comp (f := fun w : ℂ => w - 1 / 2 - Complex.I * (ρ : ℂ) / 2)
      (g := fun u : ℂ => jacobiTheta₂ u (Complex.I * (ρ : ℂ))) hca (hshift.continuousAt)
  exact (continuous_const.mul (by fun_prop : Continuous fun z : ℂ => Complex.exp _)).mul hcont_t2

private lemma norm_cpow_half_sq {u : ℂ} (hu : u ≠ 0) : ‖u ^ (1 / 2 : ℂ)‖ ^ 2 = ‖u‖ := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.norm_exp, ← Real.exp_nat_mul]
  have hre : (Complex.log u * (1 / 2 : ℂ)).re = (1 / 2 : ℝ) * Real.log ‖u‖ := by
    have : Complex.log u * (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * Complex.log u := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.log_re]
  rw [hre, show ((2 : ℕ) : ℝ) * (1 / 2 * Real.log ‖u‖) = Real.log ‖u‖ by norm_num; ring,
    Real.exp_log (norm_pos_iff.mpr hu)]

/-- **Exact Modular `S`-Invariance of the Gauge-Invariant Theta-to-Eta Ratio:**
for every `ρ > 0` and `(β₁, β₂) ∈ ℝ²`,
`exp(-2π ρ β₁²) |ϑ₁(β₂ + iρ β₁ | iρ) / η(iρ)|² = exp(-2π ρ⁻¹ β₂²) |ϑ₁(β₁ + iρ⁻¹ β₂ | iρ⁻¹) / η(iρ⁻¹)|²`. -/
theorem detFlat_modular_S_core {ρ : ℝ} (hρ : 0 < ρ) (β₁ β₂ : ℝ) :
    Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
        ‖jacobiTheta1Rect ρ ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)) / (dedekindEtaRect ρ : ℂ)‖ ^ 2 =
      Real.exp (-2 * Real.pi * ρ⁻¹ * β₂ ^ 2) *
        ‖jacobiTheta1Rect ρ⁻¹ ((β₁ : ℂ) + Complex.I * (ρ⁻¹ : ℂ) * (β₂ : ℂ)) / (dedekindEtaRect ρ⁻¹ : ℂ)‖ ^ 2 := by
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  set w : ℂ := ((β₂ - 1 / 2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ) * ((β₁ - 1 / 2 : ℝ) : ℂ)
  have h1 : jacobiTheta1Rect ρ ((β₂ : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ)) =
      ((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * w) *
        jacobiTheta₂ w (Complex.I * (ρ : ℂ)) := by
    have h := jacobiTheta1Rect_shift_half_eq_jacobiTheta₂ hρ w
    have hw_eq : w + 1 / 2 + Complex.I * (ρ : ℂ) / 2 = (β₂ : ℂ) + Complex.I * (ρ : ℂ) * (β₁ : ℂ) := by
      dsimp [w]; push_cast; ring
    rwa [hw_eq] at h
  have htau : -(1 : ℂ) / (Complex.I * (ρ : ℂ)) = Complex.I * ((ρ⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero, hρC]
    linear_combination -Complex.I_mul_I
  have hw_div : w / (Complex.I * (ρ : ℂ)) =
      ((β₁ - 1 / 2 : ℝ) : ℂ) - Complex.I * ((ρ⁻¹ : ℝ) : ℂ) * ((β₂ - 1 / 2 : ℝ) : ℂ) := by
    dsimp [w]; push_cast; field_simp [Complex.I_ne_zero, hρC]
    ring_nf; rw [Complex.I_sq]; ring
  have hfe := jacobiTheta₂_functional_equation w (Complex.I * (ρ : ℂ))
  rw [htau] at hfe
  have hne_eta : (dedekindEtaRect ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dedekindEtaRect_pos hρ).ne'
  have heta_S : (dedekindEtaRect ρ⁻¹ : ℂ) =
      (Complex.I ^ (1 / 2 : ℂ))⁻¹ * ((Complex.I * (ρ : ℂ)) ^ (1 / 2 : ℂ) * (dedekindEtaRect ρ : ℂ)) := by
    rw [dedekindEtaRect_eq_eta hρinv, dedekindEtaRect_eq_eta hρ, ← htau]
    have h := ModularForm.eta_comp_eq_csqrt_I_inv (show Complex.I * (ρ : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet by simp [UpperHalfPlane.upperHalfPlaneSet, hρ])
    simpa [Function.comp_apply, Complex.sqrt, one_div] using h
  have hnorm_eta_S : ‖(dedekindEtaRect ρ⁻¹ : ℂ)‖ ^ 2 = ρ * ‖(dedekindEtaRect ρ : ℂ)‖ ^ 2 := by
    rw [heta_S, norm_mul, norm_inv, norm_mul, mul_pow, inv_pow, mul_pow,
      norm_cpow_half_sq Complex.I_ne_zero,
      norm_cpow_half_sq (mul_ne_zero Complex.I_ne_zero hρC),
      Complex.norm_I, inv_one, one_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hnorm_t2_S : ‖jacobiTheta₂ w (Complex.I * (ρ : ℂ))‖ ^ 2 =
      ρ⁻¹ * Real.exp (2 * Real.pi * (ρ * (β₁ - 1 / 2) ^ 2 - ρ⁻¹ * (β₂ - 1 / 2) ^ 2)) *
        ‖jacobiTheta₂ (w / (Complex.I * (ρ : ℂ))) (Complex.I * ((ρ⁻¹ : ℝ) : ℂ))‖ ^ 2 := by
    rw [hfe, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    have hfactor : ‖(1 : ℂ) / (-Complex.I * (Complex.I * (ρ : ℂ))) ^ (1 / 2 : ℂ)‖ ^ 2 = ρ⁻¹ := by
      have hprod : -Complex.I * (Complex.I * (ρ : ℂ)) = (ρ : ℂ) := by
        linear_combination -(ρ : ℂ) * Complex.I_mul_I
      rw [hprod, one_div, norm_inv, inv_pow, norm_cpow_half_sq hρC,
        Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hre_exp : (-(Real.pi : ℂ) * Complex.I * w ^ 2 / (Complex.I * (ρ : ℂ))).re =
        Real.pi * (ρ * (β₁ - 1 / 2) ^ 2 - ρ⁻¹ * (β₂ - 1 / 2) ^ 2) := by
      have hsimp : -(Real.pi : ℂ) * Complex.I * w ^ 2 / (Complex.I * (ρ : ℂ)) =
          -((Real.pi : ℂ) * ((ρ⁻¹ : ℝ) : ℂ) * w ^ 2) := by
        push_cast; field_simp [Complex.I_ne_zero, hρC]
      rw [hsimp]; dsimp [w]
      simp [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hρ.ne']; ring
    rw [hfactor, hre_exp]; congr 1; congr 1; congr 1; push_cast; ring
  set w' : ℂ := ((β₁ - 1 / 2 : ℝ) : ℂ) + Complex.I * ((ρ⁻¹ : ℝ) : ℂ) * ((β₂ - 1 / 2 : ℝ) : ℂ)
  have hconj_t2 : ‖jacobiTheta₂ (w / (Complex.I * (ρ : ℂ))) (Complex.I * ((ρ⁻¹ : ℝ) : ℂ))‖ =
      ‖jacobiTheta₂ w' (Complex.I * ((ρ⁻¹ : ℝ) : ℂ))‖ := by
    have h1' : starRingEnd ℂ w' = w / (Complex.I * (ρ : ℂ)) := by
      rw [hw_div]; dsimp [w']
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, sub_eq_add_neg]
    have h2' : -starRingEnd ℂ (Complex.I * ((ρ⁻¹ : ℝ) : ℂ)) = Complex.I * ((ρ⁻¹ : ℝ) : ℂ) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hc := jacobiTheta₂_conj w' (Complex.I * ((ρ⁻¹ : ℝ) : ℂ))
    rw [h1', h2'] at hc
    rw [← hc, Complex.norm_conj]
  have h2 : jacobiTheta1Rect ρ⁻¹ ((β₁ : ℂ) + Complex.I * ((ρ⁻¹ : ℝ) : ℂ) * (β₂ : ℂ)) =
      ((Real.exp (Real.pi * ρ⁻¹ / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * w') *
        jacobiTheta₂ w' (Complex.I * ((ρ⁻¹ : ℝ) : ℂ)) := by
    have h := jacobiTheta1Rect_shift_half_eq_jacobiTheta₂ hρinv w'
    have hw'_eq : w' + 1 / 2 + Complex.I * ((ρ⁻¹ : ℝ) : ℂ) / 2 =
        (β₁ : ℂ) + Complex.I * ((ρ⁻¹ : ℝ) : ℂ) * (β₂ : ℂ) := by
      dsimp [w']; push_cast; ring
    rwa [hw'_eq] at h
  have hre_w : (-(Real.pi : ℂ) * Complex.I * w).re = Real.pi * ρ * (β₁ - 1 / 2) := by
    dsimp [w]
    simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re]; ring
  have hre_w' : (-(Real.pi : ℂ) * Complex.I * w').re = Real.pi * ρ⁻¹ * (β₂ - 1 / 2) := by
    dsimp [w']
    simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re]; ring
  have h2' : jacobiTheta1Rect ρ⁻¹ ((β₁ : ℂ) + Complex.I * (ρ⁻¹ : ℂ) * (β₂ : ℂ)) =
      ((Real.exp (Real.pi * ρ⁻¹ / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * w') *
        jacobiTheta₂ w' (Complex.I * ((ρ⁻¹ : ℝ) : ℂ)) := by simpa using h2
  rw [norm_div, norm_div, div_pow, div_pow, h1, h2', norm_mul, norm_mul, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_pow, mul_pow, Complex.norm_exp, Complex.norm_exp, hre_w, hre_w',
    hnorm_t2_S, hconj_t2, hnorm_eta_S]
  have hn1 : ‖((Real.exp (Real.pi * ρ / 4) : ℝ) : ℂ)‖ = Real.exp (Real.pi * ρ / 4) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn2 : ‖((Real.exp (Real.pi * ρ⁻¹ / 4) : ℝ) : ℂ)‖ = Real.exp (Real.pi * ρ⁻¹ / 4) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hn1, hn2]
  have hexp_lhs : Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
      (Real.exp (Real.pi * ρ / 4) ^ 2 * Real.exp (Real.pi * ρ * (β₁ - 1 / 2)) ^ 2 *
        Real.exp (2 * Real.pi * (ρ * (β₁ - 1 / 2) ^ 2 - ρ⁻¹ * (β₂ - 1 / 2) ^ 2))) =
      Real.exp (-2 * Real.pi * ρ⁻¹ * β₂ ^ 2) *
        (Real.exp (Real.pi * ρ⁻¹ / 4) ^ 2 * Real.exp (Real.pi * ρ⁻¹ * (β₂ - 1 / 2)) ^ 2) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hη_pos : 0 < ‖(dedekindEtaRect ρ : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_eta)
  set A : ℝ := Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
      (Real.exp (Real.pi * ρ / 4) ^ 2 * Real.exp (Real.pi * ρ * (β₁ - 1 / 2)) ^ 2 *
        Real.exp (2 * Real.pi * (ρ * (β₁ - 1 / 2) ^ 2 - ρ⁻¹ * (β₂ - 1 / 2) ^ 2)))
  set B : ℝ := Real.exp (-2 * Real.pi * ρ⁻¹ * β₂ ^ 2) *
      (Real.exp (Real.pi * ρ⁻¹ / 4) ^ 2 * Real.exp (Real.pi * ρ⁻¹ * (β₂ - 1 / 2)) ^ 2)
  set T : ℝ := ‖jacobiTheta₂ w' (Complex.I * ((ρ⁻¹ : ℝ) : ℂ))‖ ^ 2
  set E : ℝ := ‖(dedekindEtaRect ρ : ℂ)‖ ^ 2
  have hLHS : Real.exp (-2 * Real.pi * ρ * β₁ ^ 2) *
      (Real.exp (Real.pi * ρ / 4) ^ 2 * Real.exp (Real.pi * ρ * (β₁ - 1 / 2)) ^ 2 *
        (ρ⁻¹ * Real.exp (2 * Real.pi * (ρ * (β₁ - 1 / 2) ^ 2 - ρ⁻¹ * (β₂ - 1 / 2) ^ 2)) * T) / E) =
      A * T / (ρ * E) := by
    dsimp only [A]; field_simp [hρ.ne', hη_pos.ne']
  have hRHS : Real.exp (-2 * Real.pi * ρ⁻¹ * β₂ ^ 2) *
      (Real.exp (Real.pi * ρ⁻¹ / 4) ^ 2 * Real.exp (Real.pi * ρ⁻¹ * (β₂ - 1 / 2)) ^ 2 * T / (ρ * E)) =
      B * T / (ρ * E) := by
    dsimp only [B]; ring
  rw [hLHS, hRHS, show A = B from hexp_lhs]

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
