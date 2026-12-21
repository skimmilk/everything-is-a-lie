/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.HaarSchur

/-!
# Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `E₈`

Builds on `CompactE8HaarSchur` to deliver the **unconditional Mathlib Haar–Weyl integration
theorem for compact exceptional `E₈`** (rank 8, dimension 248, `|W(E₈)| = 696,729,600`):
for EVERY continuous conjugation-invariant function `f : CompactE8 → ℂ` (and `f : CompactE8 → ℝ`),
```
∫ g : CompactE8, f g ∂e8HaarMeasure =
  (1 / (696729600 * (2π)⁸)) * torusIntegral 8 (fun θ => f (e8Torus θ) * ‖e8WeylDenom θ‖²).
```
Also deduces exact concrete Haar-integral moment benchmarks on `CompactE8`:
- `∫ 1 = 1`, `∫ χ₂₄₈ = 0`, `∫ χ₃₈₇₅ = 0`,
- `∫ χ₂₄₈² = 1`, `∫ χ₃₈₇₅² = 1`, `∫ χ₂₄₈ χ₃₈₇₅ = 0`,
- `∫ χ₂₄₈³ = 1` (the unique `E₈` Lie-bracket cubic invariant `f_{abc}` on `248`), and
- `∫ χ₂₄₈⁴ = 5` (`1² + 1² + 1² + 1² + 1² = 5` from `248² = 1 ⊕ 248 ⊕ 3875 ⊕ 27000 ⊕ 30380`),

and packages everything in `compact_e8_haar_weyl_integration_master`.
-/

namespace EverythingIsALie.CompactLie.E8Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory Module EverythingIsALie.Lie
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.CompactLie.E8Group hiding E8C
noncomputable section

/-! ### 1. Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `E₈` -/

/-- **UNCONDITIONAL MATHLIB HAAR–WEYL INTEGRATION FORMULA FOR COMPACT EXCEPTIONAL `E₈`:**
for EVERY continuous conjugation-invariant `f : CompactE8 → ℂ`,
`∫ g : CompactE8, f g ∂e8HaarMeasure = (1 / (696729600 * (2π)⁸)) * torusIntegral 8 (fun θ => f (e8Torus θ) * ‖e8WeylDenom θ‖²)`. -/
theorem compactE8_haar_weyl_integration (f : CompactE8 → ℂ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactE8, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactE8, f g ∂e8HaarMeasure = e8WeylIntegral f :=
  compactE8_haar_weyl_engine_bundle.choose_spec.2.2 f hcont (fun g h => hconj h g)

/-- **Unconditional Mathlib Haar–Weyl Integration Formula for Real Class Functions on `CompactE8`:**
for EVERY continuous conjugation-invariant `f : CompactE8 → ℝ`,
`∫ g : CompactE8, f g ∂e8HaarMeasure = (e8WeylIntegral (fun g => (f g : ℂ))).re`. -/
theorem compactE8_haar_weyl_integration_real (f : CompactE8 → ℝ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactE8, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactE8, f g ∂e8HaarMeasure = (e8WeylIntegral (fun g => (f g : ℂ))).re := by
  have hf_int : Integrable f e8HaarMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hof : ∫ g : CompactE8, (f g : ℂ) ∂e8HaarMeasure = ((∫ g : CompactE8, f g ∂e8HaarMeasure : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int
  have h := congrArg Complex.re
    (hof.symm.trans (compactE8_haar_weyl_integration (fun g => (f g : ℂ))
      (Complex.continuous_ofReal.comp hcont) (fun h g => congrArg Complex.ofReal (hconj h g))))
  simpa using h

/-! ### 2. Exact Weyl Dimensions, Concrete Haar Moment Benchmarks (`1, 0, 1, 1, 5`), and Master Theorem -/

/-- Exact Weyl dimension of the concrete unitary irreducible representation `e8IrrepSpace lam`. -/
theorem e8IrrepSpace_finrank_eq_weylChar_zero (lam : Fin 8 → ℕ) :
    (Module.finrank ℂ (e8IrrepSpace lam) : ℂ) = e8WeylChar lam 0 := by
  have h0 := e8GroupIrrepChar_torus lam 0
  rw [e8Torus_zero, e8GroupIrrepChar, map_one] at h0
  simpa only [Module.End.one_eq_id, LinearMap.trace_id] using h0

/-- Exact dimensions of concrete unitary irreducible representations (`1, 248, 3875, 27000, 30380, 147250`). -/
theorem e8IrrepSpace_concrete_dims :
    Module.finrank ℂ (e8IrrepSpace ![0, 0, 0, 0, 0, 0, 0, 0]) = 1 ∧
    Module.finrank ℂ (e8IrrepSpace e8AdjFundWt) = 248 ∧
    Module.finrank ℂ (e8IrrepSpace ![1, 0, 0, 0, 0, 0, 0, 0]) = 3875 ∧
    Module.finrank ℂ (e8IrrepSpace ![0, 0, 0, 0, 0, 0, 0, 2]) = 27000 ∧
    Module.finrank ℂ (e8IrrepSpace ![0, 0, 0, 0, 0, 0, 1, 0]) = 30380 ∧
    Module.finrank ℂ (e8IrrepSpace ![0, 1, 0, 0, 0, 0, 0, 0]) = 147250 := by
  have hof (lam : Fin 8 → ℕ) (d : ℕ) (hd : e8WeylChar lam 0 = (d : ℂ)) :
      Module.finrank ℂ (e8IrrepSpace lam) = d :=
    Nat.cast_injective (R := ℂ) ((e8IrrepSpace_finrank_eq_weylChar_zero lam).trans hd)
  have hd := (e8_char248_sq_and_dims 0).1
  exact ⟨hof _ 1 (by simpa using hd.1), hof _ 248 (by simpa using hd.2.1),
    hof _ 3875 (by simpa using hd.2.2.1), hof _ 27000 (by simpa using hd.2.2.2.1),
    hof _ 30380 (by simpa using hd.2.2.2.2.1), hof _ 147250 (by simpa using hd.2.2.2.2.2)⟩

/-- Full-group agreement between the concrete 248D adjoint trace `e8GroupChar248` and `e8GroupIrrepChar e8AdjFundWt`. -/
theorem e8GroupChar248_eq_irrepChar (g : CompactE8) :
    (e8GroupChar248 g : ℂ) = e8GroupIrrepChar e8AdjFundWt g :=
  (compactE8_conj_invariant_eq_iff_torus (fun x => (e8GroupChar248 x : ℂ)) (e8GroupIrrepChar e8AdjFundWt)
    (fun h x => congrArg Complex.ofReal ((e8GroupChars_continuous_and_conj 1).2.1 h x).1)
    (fun h x => e8GroupIrrepChar_conj e8AdjFundWt h x)).mpr
    (fun θ => ((e8GroupChars_on_torus 1 θ).2.1).trans (e8GroupIrrepChar_torus e8AdjFundWt θ).symm) g

/-- Full-group tensor-square character identity `χ₂₄₈² = 1 + χ₂₄₈ + χ₃₈₇₅ + χ₂₇₀₀₀ + χ₃₀₃₈₀` on `CompactE8`. -/
theorem e8GroupIrrepChar248_sq (g : CompactE8) :
    e8GroupIrrepChar e8AdjFundWt g ^ 2 =
      e8GroupIrrepChar ![0, 0, 0, 0, 0, 0, 0, 0] g + e8GroupIrrepChar e8AdjFundWt g +
      e8GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0, 0] g + e8GroupIrrepChar ![0, 0, 0, 0, 0, 0, 0, 2] g +
      e8GroupIrrepChar ![0, 0, 0, 0, 0, 0, 1, 0] g := by
  obtain ⟨h, θ, hc⟩ := compactE8_maximal_torus_conjugacy g
  rw [← e8GroupIrrepChar_conj e8AdjFundWt h g, ← e8GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0, 0, 0] h g,
    ← e8GroupIrrepChar_conj ![1, 0, 0, 0, 0, 0, 0, 0] h g, ← e8GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0, 0, 2] h g,
    ← e8GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0, 1, 0] h g, hc]
  simp_rw [e8GroupIrrepChar_torus, e8WeylChar_triv, e8WeylChar_adj_eq_e8Char248]
  exact (e8_char248_sq_and_dims θ).2

/-- Concrete Haar-integral benchmarks on `CompactE8`:
- `∫ 1 = 1`, `∫ χ₂₄₈ = 0`, `∫ χ₃₈₇₅ = 0`,
- `∫ χ₂₄₈² = 1`, `∫ χ₃₈₇₅² = 1`, `∫ χ₂₄₈ χ₃₈₇₅ = 0`,
- `∫ χ₂₄₈³ = 1` (the unique `E₈` Lie-bracket cubic invariant `f_{abc}` on `248`), and
- `∫ χ₂₄₈⁴ = 5` (`1² + 1² + 1² + 1² + 1² = 5` from `248² = 1 ⊕ 248 ⊕ 3875 ⊕ 27000 ⊕ 30380`). -/
theorem compactE8_haar_concrete_benchmarks :
    (∫ _ : CompactE8, (1 : ℂ) ∂e8HaarMeasure = 1) ∧
    (∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ∂e8HaarMeasure = 0) ∧
    (∫ g : CompactE8, e8GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0, 0] g ∂e8HaarMeasure = 0) ∧
    (∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ^ 2 ∂e8HaarMeasure = 1) ∧
    (∫ g : CompactE8, e8GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0, 0] g ^ 2 ∂e8HaarMeasure = 1) ∧
    (∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g * e8GroupIrrepChar ![1, 0, 0, 0, 0, 0, 0, 0] g ∂e8HaarMeasure = 0) ∧
    (∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ^ 3 ∂e8HaarMeasure = 1) ∧
    (∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ^ 4 ∂e8HaarMeasure = 5) := by
  have hprod (lam mu : Fin 8 → ℕ) :
      ∫ g : CompactE8, e8GroupIrrepChar lam g * e8GroupIrrepChar mu g ∂e8HaarMeasure =
        if lam = mu then (1 : ℂ) else 0 := by
    have h := compactE8_haar_schur_orthogonality lam mu
    simp_rw [e8GroupIrrepChar_star] at h; exact h
  have hsq_int (lam : Fin 8 → ℕ) :
      ∫ g : CompactE8, e8GroupIrrepChar lam g ^ 2 ∂e8HaarMeasure = 1 := by
    simp_rw [sq]; rw [hprod lam lam, if_pos rfl]
  let S5 : Finset (Fin 8 → ℕ) :=
    {![0, 0, 0, 0, 0, 0, 0, 0], e8AdjFundWt, ![1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 1, 0]}
  have hsq_sum (g : CompactE8) :
      e8GroupIrrepChar e8AdjFundWt g ^ 2 = ∑ lam ∈ S5, e8GroupIrrepChar lam g := by
    rw [e8GroupIrrepChar248_sq g]
    rw [show S5 = insert ![0, 0, 0, 0, 0, 0, 0, 0] (insert e8AdjFundWt
          (insert ![1, 0, 0, 0, 0, 0, 0, 0] (insert ![0, 0, 0, 0, 0, 0, 0, 2] {![0, 0, 0, 0, 0, 0, 1, 0]}))) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hcube : ∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ^ 3 ∂e8HaarMeasure = 1 := by
    have hfn : (fun g : CompactE8 => e8GroupIrrepChar e8AdjFundWt g ^ 3) =
        fun g => ∑ lam ∈ S5, e8GroupIrrepChar lam g * e8GroupIrrepChar e8AdjFundWt g := funext fun g => by
      rw [show e8GroupIrrepChar e8AdjFundWt g ^ 3 = e8GroupIrrepChar e8AdjFundWt g ^ 2 * e8GroupIrrepChar e8AdjFundWt g by ring,
        hsq_sum g, Finset.sum_mul]
    rw [hfn, integral_finsetSum S5 (f := fun lam g => e8GroupIrrepChar lam g * e8GroupIrrepChar e8AdjFundWt g)
      fun lam _ => ((continuous_e8GroupIrrepChar lam).mul (continuous_e8GroupIrrepChar e8AdjFundWt)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    simp_rw [hprod]
    rw [Finset.sum_ite_eq' S5 e8AdjFundWt, if_pos (by decide)]
  have hfourth : ∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ^ 4 ∂e8HaarMeasure = 5 := by
    have hfn : (fun g : CompactE8 => e8GroupIrrepChar e8AdjFundWt g ^ 4) =
        fun g => ∑ lam ∈ S5, ∑ mu ∈ S5, e8GroupIrrepChar lam g * e8GroupIrrepChar mu g := funext fun g => by
      rw [show e8GroupIrrepChar e8AdjFundWt g ^ 4 =
          e8GroupIrrepChar e8AdjFundWt g ^ 2 * e8GroupIrrepChar e8AdjFundWt g ^ 2 by ring,
        hsq_sum g, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hfn, integral_finsetSum S5 (f := fun lam g => ∑ mu ∈ S5, e8GroupIrrepChar lam g * e8GroupIrrepChar mu g)
      fun lam _ => (continuous_finsetSum S5 fun mu _ => (continuous_e8GroupIrrepChar lam).mul (continuous_e8GroupIrrepChar mu)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hinner (lam : Fin 8 → ℕ) :
        ∫ g : CompactE8, (∑ mu ∈ S5, e8GroupIrrepChar lam g * e8GroupIrrepChar mu g) ∂e8HaarMeasure =
          ∑ mu ∈ S5, if lam = mu then (1 : ℂ) else 0 := by
      rw [integral_finsetSum S5 (f := fun mu g => e8GroupIrrepChar lam g * e8GroupIrrepChar mu g)
        fun mu _ => ((continuous_e8GroupIrrepChar lam).mul (continuous_e8GroupIrrepChar mu)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun mu _ => hprod lam mu
    simp_rw [hinner]
    have h5 : (∑ lam ∈ S5, ∑ mu ∈ S5, if lam = mu then (1 : ℂ) else 0) = (S5.card : ℂ) := by
      have hi (lam : Fin 8 → ℕ) (hlam : lam ∈ S5) : (∑ mu ∈ S5, if lam = mu then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_ite_eq S5 lam, if_pos hlam]
      rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h5, show S5.card = 5 by decide]; norm_num
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by rw [compactE8_haar_integral_irrepChar, if_neg (by decide)],
    by rw [compactE8_haar_integral_irrepChar, if_neg (by decide)],
    hsq_int e8AdjFundWt, hsq_int ![1, 0, 0, 0, 0, 0, 0, 0],
    by rw [hprod, if_neg (by decide)], hcube, hfourth⟩

/-- Concrete real Haar moments and Weyl-integral evaluations of the defining 248D adjoint trace
`e8GroupChar248 g = g.1.1.trace`: `∫ 1 = 1`, `∫ χ₂₄₈ = 0`, `∫ χ₂₄₈² = 1`, `∫ χ₂₄₈³ = 1`, `∫ χ₂₄₈⁴ = 5`. -/
theorem compactE8_haar_groupChar248_moments :
    (∫ _ : CompactE8, (1 : ℝ) ∂e8HaarMeasure = 1) ∧
    (∫ g : CompactE8, e8GroupChar248 g ∂e8HaarMeasure = 0) ∧
    (∫ g : CompactE8, e8GroupChar248 g ^ 2 ∂e8HaarMeasure = 1) ∧
    (∫ g : CompactE8, e8GroupChar248 g ^ 3 ∂e8HaarMeasure = 1) ∧
    (∫ g : CompactE8, e8GroupChar248 g ^ 4 ∂e8HaarMeasure = 5) ∧
    (e8WeylIntegral (fun g => (e8GroupChar248 g : ℂ) ^ 3) = 1) ∧
    (e8WeylIntegral (fun g => (e8GroupChar248 g : ℂ) ^ 4) = 5) := by
  have hb := compactE8_haar_concrete_benchmarks
  have hof (k : ℕ) (z : ℝ) (h : ∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ^ k ∂e8HaarMeasure = (z : ℂ)) :
      ∫ g : CompactE8, e8GroupChar248 g ^ k ∂e8HaarMeasure = z := by
    apply Complex.ofReal_injective
    have hint : Integrable (fun g : CompactE8 => e8GroupChar248 g ^ k) e8HaarMeasure :=
      ((e8GroupChars_continuous_and_conj 1).1.1.pow k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change Complex.ofRealCLM (∫ g : CompactE8, e8GroupChar248 g ^ k ∂e8HaarMeasure) = (z : ℂ)
    rw [← Complex.ofRealCLM.integral_comp_comm hint]
    change ∫ g : CompactE8, ((e8GroupChar248 g ^ k : ℝ) : ℂ) ∂e8HaarMeasure = (z : ℂ)
    simp_rw [Complex.ofReal_pow, e8GroupChar248_eq_irrepChar]
    exact h
  have hw (k : ℕ) (z : ℂ) (h : ∫ g : CompactE8, e8GroupIrrepChar e8AdjFundWt g ^ k ∂e8HaarMeasure = z) :
      e8WeylIntegral (fun g => (e8GroupChar248 g : ℂ) ^ k) = z := by
    rw [← compactE8_haar_weyl_integration (fun g => (e8GroupChar248 g : ℂ) ^ k)
      ((Complex.continuous_ofReal.comp (e8GroupChars_continuous_and_conj 1).1.1).pow k)
      (fun h' g => by rw [((e8GroupChars_continuous_and_conj 1).2.1 h' g).1])]
    simp_rw [e8GroupChar248_eq_irrepChar]; exact h
  exact ⟨by rw [integral_const, probReal_univ, one_smul],
    by simpa using hof 1 0 (by simpa using hb.2.1),
    hof 2 1 (by simpa using hb.2.2.2.1),
    hof 3 1 (by simpa using hb.2.2.2.2.2.2.1),
    hof 4 5 (by simpa using hb.2.2.2.2.2.2.2),
    hw 3 1 hb.2.2.2.2.2.2.1,
    hw 4 5 hb.2.2.2.2.2.2.2⟩

/-- **Master Theorem for Compact Exceptional `E₈`:**
bundles full-group maximal-torus conjugacy, concrete `696,729,600`-element Weyl group realization
inside `N_{E₈}(T⁸)`, all-weight continuous unitary irreducible representations `e8GroupIrrep lam`
matching `e8WeylChar lam` and exact Weyl dimensions (`1, 248, 3875, 27000, 30380, 147250`),
uniqueness of Mathlib's Haar probability measure `e8HaarMeasure`, the **unconditional Mathlib
Haar–Weyl integration theorem** (real and complex, normalization `1 / (696729600 * (2π)⁸)`),
**all-weight Mathlib Haar–Schur character orthonormality**, and concrete Haar moment benchmarks
(`1, 0, 1, 1, 5`). -/
theorem compact_e8_haar_weyl_integration_master :
    (∀ g : CompactE8, ∃ (h : CompactE8) (θ : Fin 8 → ℝ), h * g * h⁻¹ = e8Torus θ) ∧
    (∀ w : E8Weyl, ∃ n : CompactE8, ∀ θ : Fin 8 → ℝ, n * e8Torus θ * n⁻¹ = e8Torus (e8WeylAngleAct w θ)) ∧
    (∀ (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ), e8GroupIrrepChar lam (e8Torus θ) = e8WeylChar lam θ) ∧
    (Module.finrank ℂ (e8IrrepSpace ![0, 0, 0, 0, 0, 0, 0, 0]) = 1 ∧
      Module.finrank ℂ (e8IrrepSpace e8AdjFundWt) = 248 ∧
      Module.finrank ℂ (e8IrrepSpace ![1, 0, 0, 0, 0, 0, 0, 0]) = 3875 ∧
      Module.finrank ℂ (e8IrrepSpace ![0, 0, 0, 0, 0, 0, 0, 2]) = 27000 ∧
      Module.finrank ℂ (e8IrrepSpace ![0, 0, 0, 0, 0, 0, 1, 0]) = 30380 ∧
      Module.finrank ℂ (e8IrrepSpace ![0, 1, 0, 0, 0, 0, 0, 0]) = 147250) ∧
    (∀ μ : Measure CompactE8, [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = e8HaarMeasure) ∧
    (∀ (f : CompactE8 → ℝ), Continuous f → (∀ h g : CompactE8, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactE8, f g ∂e8HaarMeasure = (e8WeylIntegral (fun g => (f g : ℂ))).re) ∧
    (∀ (f : CompactE8 → ℂ), Continuous f → (∀ h g : CompactE8, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactE8, f g ∂e8HaarMeasure = e8WeylIntegral f) ∧
    (∀ lam mu : Fin 8 → ℕ,
      ∫ g : CompactE8, star (e8GroupIrrepChar lam g) * e8GroupIrrepChar mu g ∂e8HaarMeasure =
        if lam = mu then (1 : ℂ) else 0) ∧
    ((∫ _ : CompactE8, (1 : ℝ) ∂e8HaarMeasure = 1) ∧
      (∫ g : CompactE8, e8GroupChar248 g ∂e8HaarMeasure = 0) ∧
      (∫ g : CompactE8, e8GroupChar248 g ^ 2 ∂e8HaarMeasure = 1) ∧
      (∫ g : CompactE8, e8GroupChar248 g ^ 3 ∂e8HaarMeasure = 1) ∧
      (∫ g : CompactE8, e8GroupChar248 g ^ 4 ∂e8HaarMeasure = 5)) :=
  ⟨compactE8_maximal_torus_conjugacy, compactE8_realizes_all_weyl, e8GroupIrrepChar_torus,
   e8IrrepSpace_concrete_dims, fun μ _ _ => e8HaarMeasure_unique μ,
   compactE8_haar_weyl_integration_real, compactE8_haar_weyl_integration,
   compactE8_haar_schur_orthogonality,
   ⟨compactE8_haar_groupChar248_moments.1, compactE8_haar_groupChar248_moments.2.1,
    compactE8_haar_groupChar248_moments.2.2.1, compactE8_haar_groupChar248_moments.2.2.2.1,
    compactE8_haar_groupChar248_moments.2.2.2.2.1⟩⟩

end
end EverythingIsALie.CompactLie.E8Haar
