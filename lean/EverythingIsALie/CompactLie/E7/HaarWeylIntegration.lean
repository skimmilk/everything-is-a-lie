/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.HaarSchur

/-!
# Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `E₇`

Builds on `CompactE7HaarSchur` to deliver the **unconditional Mathlib Haar–Weyl integration
theorem for compact exceptional `E₇`** (rank 7, dimension 133, `|W(E₇)| = 2,903,040`,
`Z(E₇) ≃ ℤ₂`): for EVERY continuous conjugation-invariant function `f : CompactE7 → ℂ`
(and `f : CompactE7 → ℝ`),
```
∫ g : CompactE7, f g ∂e7HaarMeasure =
  (1 / (2903040 * (2π)⁷)) * torusIntegral 7 (fun θ => f (e7TorusAngle θ) * ‖e7WeylDenom θ‖²).
```
Also deduces exact all-fundamental Weyl dimensions (`1, 56, 133, 912, 1539, 8645, 27664, 365750`,
plus `1463`), `ℤ₂`-center odd-moment vanishing (`compactE7_haar_odd_center_vanishes`), and exact
concrete Haar-integral moment benchmarks on `CompactE7`:
- `∫ 1 = 1`, `∫ χ₅₆ = 0`, `∫ χ₁₃₃ = 0`,
- `∫ χ₅₆² = 1`, `∫ χ₁₃₃² = 1`, `∫ χ₅₆ χ₁₃₃ = 0`,
- `∫ χ₅₆³ = 0` (forced by `ℤ₂` center sign `-1` on `56`), and
- `∫ χ₅₆⁴ = 4` (`1² + 1² + 1² + 1² = 4` from `56² = 1 ⊕ 133 ⊕ 1463 ⊕ 1539`, capturing the
  quartic Freudenthal invariant `freudQuartic` together with `Λ²(56)` / `Sym²(56)` invariants),

and packages everything in `compact_e7_haar_weyl_integration_master`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory Module EverythingIsALie.Lie
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Chars
noncomputable section

/-! ### 1. Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `E₇` -/

/-- **UNCONDITIONAL MATHLIB HAAR–WEYL INTEGRATION FORMULA FOR COMPACT EXCEPTIONAL `E₇`:**
for EVERY continuous conjugation-invariant `f : CompactE7 → ℂ`,
`∫ g : CompactE7, f g ∂e7HaarMeasure = (1 / (2903040 * (2π)⁷)) * torusIntegral 7 (fun θ => f (e7TorusAngle θ) * ‖e7WeylDenom θ‖²)`. -/
theorem compactE7_haar_weyl_integration (f : CompactE7 → ℂ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactE7, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactE7, f g ∂e7HaarMeasure = e7WeylIntegral f :=
  compactE7_haar_weyl_engine_bundle.choose_spec.2.2 f hcont (fun g h => hconj h g)

/-- **Unconditional Mathlib Haar–Weyl Integration Formula for Real Class Functions on `CompactE7`:**
for EVERY continuous conjugation-invariant `f : CompactE7 → ℝ`,
`∫ g : CompactE7, f g ∂e7HaarMeasure = (e7WeylIntegral (fun g => (f g : ℂ))).re`. -/
theorem compactE7_haar_weyl_integration_real (f : CompactE7 → ℝ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactE7, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactE7, f g ∂e7HaarMeasure = (e7WeylIntegral (fun g => (f g : ℂ))).re := by
  have hf_int : Integrable f e7HaarMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hof : ∫ g : CompactE7, (f g : ℂ) ∂e7HaarMeasure = ((∫ g : CompactE7, f g ∂e7HaarMeasure : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int
  have h := congrArg Complex.re
    (hof.symm.trans (compactE7_haar_weyl_integration (fun g => (f g : ℂ))
      (Complex.continuous_ofReal.comp hcont) (fun h g => congrArg Complex.ofReal (hconj h g))))
  simpa using h

/-! ### 2. Reality, `ℤ₂`-Center Parity, Exact Weyl Dimensions, Benchmarks, and Master Theorem -/

/-- Every irreducible `CompactE7` character is strictly real-valued (`star (χ_lam g) = χ_lam g`). -/
theorem e7GroupIrrepChar_star (lam : Fin 7 → ℕ) (g : CompactE7) :
    star (e7GroupIrrepChar lam g) = e7GroupIrrepChar lam g := by
  obtain ⟨h, ψ, hc⟩ := compactE7_maximal_torus_conjugacy g
  rw [← e7GroupIrrepChar_conj lam h g, hc, e7GroupIrrepChar_torus]
  exact (e7WeylChar_props lam).2.2.2.1 ψ

/-- Exact `ℤ₂`-center parity on `CompactE7`:
`χ_lam (e7NegOne * g) = (-1)^{parity(lam)} * χ_lam g` for ALL `lam : Fin 7 → ℕ` and `g : CompactE7`. -/
theorem e7GroupIrrepChar_center_mul (lam : Fin 7 → ℕ) (g : CompactE7) :
    e7GroupIrrepChar lam (CompactE7Group.e7NegOne * g) =
      (-1 : ℂ) ^ (e7CenterCharge (CompactE7Chars.e7DomWeight lam)).val * e7GroupIrrepChar lam g := by
  obtain ⟨h, ψ, hconj⟩ := compactE7_maximal_torus_conjugacy g
  have hcent : h * (CompactE7Group.e7NegOne * g) * h⁻¹ = CompactE7Group.e7NegOne * (h * g * h⁻¹) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp e7NegOne_mem_center h]; group
  rw [← e7GroupIrrepChar_conj lam h (CompactE7Group.e7NegOne * g), hcent, hconj,
    ← e7TorusAngle_centerAngle, ← e7TorusAngle_add, add_comm,
    e7GroupIrrepChar_torus, (e7WeylChar_props lam).2.2.2.2.1 ψ,
    ← e7GroupIrrepChar_torus, ← hconj, e7GroupIrrepChar_conj]

/-- Exact Weyl dimension of the concrete unitary irreducible representation `e7IrrepSpace lam`. -/
theorem e7IrrepSpace_finrank_eq_weylChar_zero (lam : Fin 7 → ℕ) :
    (Module.finrank ℂ (e7IrrepSpace lam) : ℂ) = e7WeylChar lam 0 := by
  have h0 := e7GroupIrrepChar_torus lam 0
  rw [e7TorusAngle_zero, e7GroupIrrepChar, map_one] at h0
  simpa only [Module.End.one_eq_id, LinearMap.trace_id] using h0

/-- Exact dimensions of the trivial, all 7 fundamental, and `1463` unitary irreducible
representations of `CompactE7` (`1, 56, 133, 912, 1539, 8645, 27664, 365750, 1463`). -/
theorem e7IrrepSpace_fundamental_dims :
    Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 0, 0]) = 1 ∧
    Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 0, 1]) = 56 ∧
    Module.finrank ℂ (e7IrrepSpace ![1, 0, 0, 0, 0, 0, 0]) = 133 ∧
    Module.finrank ℂ (e7IrrepSpace ![0, 1, 0, 0, 0, 0, 0]) = 912 ∧
    Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 1, 0]) = 1539 ∧
    Module.finrank ℂ (e7IrrepSpace ![0, 0, 1, 0, 0, 0, 0]) = 8645 ∧
    Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 1, 0, 0]) = 27664 ∧
    Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 1, 0, 0, 0]) = 365750 ∧
    Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 0, 2]) = 1463 := by
  have hof (lam : Fin 7 → ℕ) (d : ℕ) (hd : e7WeylChar lam 0 = (d : ℂ)) :
      Module.finrank ℂ (e7IrrepSpace lam) = d :=
    Nat.cast_injective (R := ℂ) ((e7IrrepSpace_finrank_eq_weylChar_zero lam).trans hd)
  have hd := (e7_fundamental_chars_and_tensor_ring 0).2.1
  exact ⟨hof _ 1 (by simpa using hd.1), hof _ 56 (by simpa using hd.2.1),
    hof _ 133 (by simpa using hd.2.2.1), hof _ 912 (by simpa using hd.2.2.2.1),
    hof _ 1539 (by simpa using hd.2.2.2.2.1), hof _ 8645 (by simpa using hd.2.2.2.2.2.1),
    hof _ 27664 (by simpa using hd.2.2.2.2.2.2.1), hof _ 365750 (by simpa using hd.2.2.2.2.2.2.2.1),
    hof _ 1463 (by simpa using hd.2.2.2.2.2.2.2.2)⟩

/-- **`ℤ₂`-Center Parity Vanishing:** for any odd-center representation (`e7CenterCharge lam = 1`,
such as `56`) and any odd exponent `n`, `∫ g, χ_lam(g)^n ∂e7HaarMeasure = 0` directly from left
translation invariance under `e7NegOne = -I₅₆ ∈ Z(CompactE7)`. -/
theorem compactE7_haar_odd_center_vanishes (lam : Fin 7 → ℕ)
    (hodd : e7CenterCharge (CompactE7Chars.e7DomWeight lam) = 1) {n : ℕ} (hn : Odd n) :
    ∫ g : CompactE7, e7GroupIrrepChar lam g ^ n ∂e7HaarMeasure = 0 := by
  have hneg (g : CompactE7) : e7GroupIrrepChar lam (CompactE7Group.e7NegOne * g) ^ n =
      -(e7GroupIrrepChar lam g ^ n) := by
    rw [e7GroupIrrepChar_center_mul, hodd, show (1 : ZMod 2).val = 1 by decide, pow_one, neg_one_mul,
      Odd.neg_pow hn]
  have htr : ∫ g : CompactE7, e7GroupIrrepChar lam (CompactE7Group.e7NegOne * g) ^ n ∂e7HaarMeasure =
      ∫ g : CompactE7, e7GroupIrrepChar lam g ^ n ∂e7HaarMeasure :=
    integral_mul_left_eq_self (fun g => e7GroupIrrepChar lam g ^ n) CompactE7Group.e7NegOne
  simp_rw [hneg, integral_neg] at htr
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination -htr)

/-- Full-group agreement between the concrete 56D Freudenthal trace `e7GroupChar56` and
`e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1]`. -/
theorem e7GroupChar56_eq_irrepChar (g : CompactE7) :
    e7GroupChar56 g = e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g :=
  (compactE7_conj_invariant_eq_iff_torus e7GroupChar56 (e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1])
    (fun h x => ((e7GroupChars_continuous_and_conj 1).2.1 h x).1)
    (fun h x => e7GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0, 1] h x)).mpr
    (fun ψ => ((e7GroupChars_on_torus 1 ψ).2.1).trans (e7GroupIrrepChar_torus ![0, 0, 0, 0, 0, 0, 1] ψ).symm) g

/-- Full-group agreement between `e7GroupChar1539` and `e7GroupIrrepChar ![0, 0, 0, 0, 0, 1, 0]`. -/
theorem e7GroupChar1539_eq_irrepChar (g : CompactE7) :
    e7GroupChar1539 g = e7GroupIrrepChar ![0, 0, 0, 0, 0, 1, 0] g :=
  (compactE7_conj_invariant_eq_iff_torus e7GroupChar1539 (e7GroupIrrepChar ![0, 0, 0, 0, 0, 1, 0])
    (fun h x => ((e7GroupChars_continuous_and_conj 1).2.1 h x).2.2.2.2)
    (fun h x => e7GroupIrrepChar_conj ![0, 0, 0, 0, 0, 1, 0] h x)).mpr
    (fun ψ => ((e7GroupChars_on_torus 1 ψ).2.2.2.2).trans (e7GroupIrrepChar_torus ![0, 0, 0, 0, 0, 1, 0] ψ).symm) g

/-- Full-group tensor-square character identity `χ₅₆² = 1 + χ₁₃₃ + χ₁₄₆₃ + χ₁₅₃₉` on `CompactE7`. -/
theorem e7GroupIrrepChar56_sq (g : CompactE7) :
    e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 2 =
      e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 0] g + e7GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0] g +
      e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 2] g + e7GroupIrrepChar ![0, 0, 0, 0, 0, 1, 0] g := by
  obtain ⟨h, ψ, hc⟩ := compactE7_maximal_torus_conjugacy g
  rw [← e7GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0, 1] h g, ← e7GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0, 0] h g,
    ← e7GroupIrrepChar_conj ![1, 0, 0, 0, 0, 0, 0] h g, ← e7GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0, 2] h g,
    ← e7GroupIrrepChar_conj ![0, 0, 0, 0, 0, 1, 0] h g, hc]
  simp_rw [e7GroupIrrepChar_torus]
  have hring := e7_fundamental_chars_and_tensor_ring ψ
  rw [hring.1.1, hring.1.2.1, hring.1.2.2]; exact hring.2.2.1

/-- Concrete Haar-integral benchmarks on `CompactE7`:
- `∫ 1 = 1`, `∫ χ₅₆ = 0`, `∫ χ₁₃₃ = 0`,
- `∫ χ₅₆² = 1`, `∫ χ₁₃₃² = 1`, `∫ χ₅₆ χ₁₃₃ = 0`,
- `∫ χ₅₆³ = 0` (forced by `ℤ₂` center sign `-1` on `56`), and
- `∫ χ₅₆⁴ = 4` (`1² + 1² + 1² + 1² = 4` from `56² = 1 ⊕ 133 ⊕ 1463 ⊕ 1539`, capturing the
  quartic Freudenthal invariant `freudQuartic` together with `Λ²(56)` / `Sym²(56)` invariants). -/
theorem compactE7_haar_concrete_benchmarks :
    (∫ _ : CompactE7, (1 : ℂ) ∂e7HaarMeasure = 1) ∧
    (∫ g : CompactE7, e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ∂e7HaarMeasure = 0) ∧
    (∫ g : CompactE7, e7GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0] g ∂e7HaarMeasure = 0) ∧
    (∫ g : CompactE7, e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 2 ∂e7HaarMeasure = 1) ∧
    (∫ g : CompactE7, e7GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0] g ^ 2 ∂e7HaarMeasure = 1) ∧
    (∫ g : CompactE7, e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g * e7GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0] g ∂e7HaarMeasure = 0) ∧
    (∫ g : CompactE7, e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 3 ∂e7HaarMeasure = 0) ∧
    (∫ g : CompactE7, e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 4 ∂e7HaarMeasure = 4) := by
  have hprod (lam mu : Fin 7 → ℕ) :
      ∫ g : CompactE7, e7GroupIrrepChar lam g * e7GroupIrrepChar mu g ∂e7HaarMeasure =
        if lam = mu then (1 : ℂ) else 0 := by
    have h := compactE7_haar_schur_orthogonality lam mu
    simp_rw [e7GroupIrrepChar_star] at h; exact h
  have hsq_int (lam : Fin 7 → ℕ) :
      ∫ g : CompactE7, e7GroupIrrepChar lam g ^ 2 ∂e7HaarMeasure = 1 := by
    simp_rw [sq]; rw [hprod lam lam, if_pos rfl]
  let S4 : Finset (Fin 7 → ℕ) :=
    {![0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 1, 0]}
  have hsq_sum (g : CompactE7) :
      e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 2 = ∑ lam ∈ S4, e7GroupIrrepChar lam g := by
    rw [e7GroupIrrepChar56_sq g]
    rw [show S4 = insert ![0, 0, 0, 0, 0, 0, 0] (insert ![1, 0, 0, 0, 0, 0, 0]
          (insert ![0, 0, 0, 0, 0, 0, 2] {![0, 0, 0, 0, 0, 1, 0]})) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hcube : ∫ g : CompactE7, e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 3 ∂e7HaarMeasure = 0 :=
    compactE7_haar_odd_center_vanishes ![0, 0, 0, 0, 0, 0, 1] (by decide) (by decide)
  have hfourth : ∫ g : CompactE7, e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 4 ∂e7HaarMeasure = 4 := by
    have hfn : (fun g : CompactE7 => e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 4) =
        fun g => ∑ lam ∈ S4, ∑ mu ∈ S4, e7GroupIrrepChar lam g * e7GroupIrrepChar mu g := funext fun g => by
      rw [show e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 4 =
          e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 2 * e7GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1] g ^ 2 by ring,
        hsq_sum g, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hfn, integral_finsetSum S4 (f := fun lam g => ∑ mu ∈ S4, e7GroupIrrepChar lam g * e7GroupIrrepChar mu g)
      fun lam _ => (continuous_finsetSum S4 fun mu _ => (continuous_e7GroupIrrepChar lam).mul (continuous_e7GroupIrrepChar mu)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hinner (lam : Fin 7 → ℕ) :
        ∫ g : CompactE7, (∑ mu ∈ S4, e7GroupIrrepChar lam g * e7GroupIrrepChar mu g) ∂e7HaarMeasure =
          ∑ mu ∈ S4, if lam = mu then (1 : ℂ) else 0 := by
      rw [integral_finsetSum S4 (f := fun mu g => e7GroupIrrepChar lam g * e7GroupIrrepChar mu g)
        fun mu _ => ((continuous_e7GroupIrrepChar lam).mul (continuous_e7GroupIrrepChar mu)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun mu _ => hprod lam mu
    simp_rw [hinner]
    have h4 : (∑ lam ∈ S4, ∑ mu ∈ S4, if lam = mu then (1 : ℂ) else 0) = (S4.card : ℂ) := by
      have hi (lam : Fin 7 → ℕ) (hlam : lam ∈ S4) : (∑ mu ∈ S4, if lam = mu then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_ite_eq S4 lam, if_pos hlam]
      rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h4, show S4.card = 4 by decide]; norm_num
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by rw [compactE7_haar_integral_irrepChar, if_neg (by decide)],
    by rw [compactE7_haar_integral_irrepChar, if_neg (by decide)],
    hsq_int ![0, 0, 0, 0, 0, 0, 1], hsq_int ![1, 0, 0, 0, 0, 0, 0],
    by rw [hprod, if_neg (by decide)], hcube, hfourth⟩

/-- Concrete Haar moments and Weyl-integral evaluations of the defining 56D Freudenthal trace
`e7GroupChar56 g = g.1.1.trace`: `∫ 1 = 1`, `∫ χ₅₆ = 0`, `∫ χ₅₆² = 1`, `∫ χ₅₆³ = 0`, `∫ χ₅₆⁴ = 4`. -/
theorem compactE7_haar_groupChar56_moments :
    (∫ _ : CompactE7, (1 : ℂ) ∂e7HaarMeasure = 1) ∧
    (∫ g : CompactE7, e7GroupChar56 g ∂e7HaarMeasure = 0) ∧
    (∫ g : CompactE7, e7GroupChar56 g ^ 2 ∂e7HaarMeasure = 1) ∧
    (∫ g : CompactE7, e7GroupChar56 g ^ 3 ∂e7HaarMeasure = 0) ∧
    (∫ g : CompactE7, e7GroupChar56 g ^ 4 ∂e7HaarMeasure = 4) ∧
    (e7WeylIntegral (fun g => e7GroupChar56 g ^ 3) = 0) ∧
    (e7WeylIntegral (fun g => e7GroupChar56 g ^ 4) = 4) := by
  have hb := compactE7_haar_concrete_benchmarks
  have h1 : ∫ g : CompactE7, e7GroupChar56 g ∂e7HaarMeasure = 0 := by
    simp_rw [e7GroupChar56_eq_irrepChar]; exact hb.2.1
  have h2 : ∫ g : CompactE7, e7GroupChar56 g ^ 2 ∂e7HaarMeasure = 1 := by
    simp_rw [e7GroupChar56_eq_irrepChar]; exact hb.2.2.2.1
  have h3 : ∫ g : CompactE7, e7GroupChar56 g ^ 3 ∂e7HaarMeasure = 0 := by
    simp_rw [e7GroupChar56_eq_irrepChar]; exact hb.2.2.2.2.2.2.1
  have h4 : ∫ g : CompactE7, e7GroupChar56 g ^ 4 ∂e7HaarMeasure = 4 := by
    simp_rw [e7GroupChar56_eq_irrepChar]; exact hb.2.2.2.2.2.2.2
  have hw (k : ℕ) (z : ℂ) (h : ∫ g : CompactE7, e7GroupChar56 g ^ k ∂e7HaarMeasure = z) :
      e7WeylIntegral (fun g => e7GroupChar56 g ^ k) = z := by
    rw [← compactE7_haar_weyl_integration (fun g => e7GroupChar56 g ^ k)
      ((e7GroupChars_continuous_and_conj 1).1.1.pow k)
      (fun h' g => by rw [((e7GroupChars_continuous_and_conj 1).2.1 h' g).1])]
    exact h
  exact ⟨hb.1, h1, h2, h3, h4, hw 3 0 h3, hw 4 4 h4⟩

/-- **Master Theorem for Compact Exceptional `E₇`:**
bundles full-group maximal-torus conjugacy, concrete `2,903,040`-element Weyl group realization
inside `N_{E₇}(T⁷)`, all-weight continuous unitary irreducible representations `e7GroupIrrep lam`
matching `e7WeylChar lam`, strict reality and exact `ℤ₂`-center parity, exact dimensions
(`1, 56, 133, 912, 1539, 8645, 27664, 365750, 1463`), uniqueness of Mathlib's Haar probability
measure `e7HaarMeasure`, the **unconditional Mathlib Haar–Weyl integration theorem** (real and
complex, normalization `1 / (2903040 * (2π)⁷)`), **all-weight Mathlib Haar–Schur character
orthonormality**, and concrete Haar moment benchmarks (`1, 0, 1, 0, 4`). -/
theorem compact_e7_haar_weyl_integration_master :
    (∀ g : CompactE7, ∃ (h : CompactE7) (ψ : Fin 7 → ℝ), h * g * h⁻¹ = e7TorusAngle ψ) ∧
    (∀ w : E7Weyl, ∃ n : CompactE7, ∀ ψ : Fin 7 → ℝ, n * e7TorusAngle ψ * n⁻¹ = e7TorusAngle (e7WeylAngleAct w ψ)) ∧
    (∀ (lam : Fin 7 → ℕ) (ψ : Fin 7 → ℝ), e7GroupIrrepChar lam (e7TorusAngle ψ) = e7WeylChar lam ψ) ∧
    (∀ (lam : Fin 7 → ℕ) (g : CompactE7),
      star (e7GroupIrrepChar lam g) = e7GroupIrrepChar lam g ∧
      e7GroupIrrepChar lam (CompactE7Group.e7NegOne * g) =
        (-1 : ℂ) ^ (e7CenterCharge (CompactE7Chars.e7DomWeight lam)).val * e7GroupIrrepChar lam g) ∧
    (Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 0, 0]) = 1 ∧
      Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 0, 1]) = 56 ∧
      Module.finrank ℂ (e7IrrepSpace ![1, 0, 0, 0, 0, 0, 0]) = 133 ∧
      Module.finrank ℂ (e7IrrepSpace ![0, 1, 0, 0, 0, 0, 0]) = 912 ∧
      Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 1, 0]) = 1539 ∧
      Module.finrank ℂ (e7IrrepSpace ![0, 0, 1, 0, 0, 0, 0]) = 8645 ∧
      Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 1, 0, 0]) = 27664 ∧
      Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 1, 0, 0, 0]) = 365750 ∧
      Module.finrank ℂ (e7IrrepSpace ![0, 0, 0, 0, 0, 0, 2]) = 1463) ∧
    (∀ μ : Measure CompactE7, [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = e7HaarMeasure) ∧
    (∀ (f : CompactE7 → ℝ), Continuous f → (∀ h g : CompactE7, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactE7, f g ∂e7HaarMeasure = (e7WeylIntegral (fun g => (f g : ℂ))).re) ∧
    (∀ (f : CompactE7 → ℂ), Continuous f → (∀ h g : CompactE7, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactE7, f g ∂e7HaarMeasure = e7WeylIntegral f) ∧
    (∀ lam mu : Fin 7 → ℕ,
      ∫ g : CompactE7, star (e7GroupIrrepChar lam g) * e7GroupIrrepChar mu g ∂e7HaarMeasure =
        if lam = mu then (1 : ℂ) else 0) ∧
    ((∫ _ : CompactE7, (1 : ℂ) ∂e7HaarMeasure = 1) ∧
      (∫ g : CompactE7, e7GroupChar56 g ∂e7HaarMeasure = 0) ∧
      (∫ g : CompactE7, e7GroupChar56 g ^ 2 ∂e7HaarMeasure = 1) ∧
      (∫ g : CompactE7, e7GroupChar56 g ^ 3 ∂e7HaarMeasure = 0) ∧
      (∫ g : CompactE7, e7GroupChar56 g ^ 4 ∂e7HaarMeasure = 4)) :=
  ⟨compactE7_maximal_torus_conjugacy, compactE7_realizes_all_weyl, e7GroupIrrepChar_torus,
   fun lam g => ⟨e7GroupIrrepChar_star lam g, e7GroupIrrepChar_center_mul lam g⟩,
   e7IrrepSpace_fundamental_dims, fun μ _ _ => e7HaarMeasure_unique μ,
   compactE7_haar_weyl_integration_real, compactE7_haar_weyl_integration,
   compactE7_haar_schur_orthogonality,
   ⟨compactE7_haar_groupChar56_moments.1, compactE7_haar_groupChar56_moments.2.1,
    compactE7_haar_groupChar56_moments.2.2.1, compactE7_haar_groupChar56_moments.2.2.2.1,
    compactE7_haar_groupChar56_moments.2.2.2.2.1⟩⟩

end
end EverythingIsALie.CompactLie.E7Haar
