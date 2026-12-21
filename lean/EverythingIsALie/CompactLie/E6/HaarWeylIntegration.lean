/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.HaarSchur

/-!
# Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `E₆`

Combines:
- full-group maximal-torus conjugacy (`compactE6_maximal_torus_conjugacy`),
- concrete `51,840`-element Weyl group realization (`compactE6_realizes_all_weyl`),
- complex Stone–Weierstrass uniform density on `T⁶ / W(E₆)` (`e6_torus_class_function_uniform_approx_by_chars`),
- all-weight unitary group representations, charge conjugation, `ℤ₃`-center triality, and
  Haar–Schur orthogonality (`CompactE6HaarSchur`), and
- all-dominant-weight 6D torus orthogonality (`e6_all_dominant_torus_orthogonality`),

to prove the **unconditional Mathlib Haar–Weyl integration theorem for compact exceptional `E₆`**:
for every continuous conjugation-invariant function `f : CompactE6 → ℂ` (and `f : CompactE6 → ℝ`),
```
∫ g : CompactE6, f g ∂e6HaarMeasure =
  (1 / (51840 * (2π)⁶)) * torusIntegral 6 (fun θ => f (e6TorusAngle θ) * ‖e6WeylDenom θ‖²).
```
Also deduces concrete Haar-integral benchmarks (`∫ 1 = 1`, `∫ χ₂₇ = 0`, `∫ χ₂₇̄ = 0`, `∫ χ₇₈ = 0`,
`∫ |χ₂₇|² = 1`, `∫ χ₂₇² = 0` [complex irrep!], `∫ χ₇₈² = 1`, the unique `E₆` cubic Freudenthal
invariant `∫ χ₂₇³ = 1`, and `∫ |χ₂₇|⁴ = 3` from `27 ⊗ 27̄ = 1 ⊕ 78 ⊕ 650`) and packages everything
in `compact_e6_haar_weyl_integration_master`.
-/

namespace EverythingIsALie.CompactLie.E6Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory Module EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E6TorusConj
noncomputable section

/-! ### 1. Periodicity and Weyl Action on `e6TorusAngle` -/

theorem e6TorusAngle_periodic (θ : Fin 6 → ℝ) (k : Fin 6 → ℤ) :
    e6TorusAngle (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e6TorusAngle θ := by
  rw [CompactE6Chars.e6TorusAngle_eq_iff_e6Exp_eq]; funext i
  simp only [CompactE6Chars.e6Exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, add_mul, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem e6TorusAngle_weyl_conj (w : E6Weyl) :
    ∃ n : CompactE6, ∀ θ : Fin 6 → ℝ, n * e6TorusAngle θ * n⁻¹ = e6TorusAngle (e6WeylAngleAct w θ) :=
  compactE6_realizes_all_weyl w

/-! ### 2. The 6D `E₆` Weyl Torus Integral Functional and Sup-Norm Bound -/

/-- Normalized 6D Weyl torus integral on `T⁶ = [0, 2π]⁶` for compact exceptional `E₆`:
`(1 / (51840 (2π)⁶)) ∫_{[0,2π]⁶} h(θ) |Δ_{E₆}(θ)|² dθ`. -/
def e6TorusWeylIntegral (h : (Fin 6 → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6)) *
    torusIntegral 6 (fun θ => h θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ))

/-- Weyl torus integral functional directly on functions `f : CompactE6 → ℂ`. -/
def e6WeylIntegral (f : CompactE6 → ℂ) : ℂ :=
  e6TorusWeylIntegral (fun θ => f (e6TorusAngle θ))

private lemma continuous_e6WeylWeightReal : Continuous (fun θ : Fin 6 → ℝ => ‖e6WeylDenom θ‖ ^ 2) :=
  (continuous_norm.comp (continuous_weylAlt e6CompactWeylData e6Rho)).pow 2

private lemma continuous_e6WeylWeight : Continuous (fun θ : Fin 6 → ℝ => ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_e6WeylWeightReal

private def torusIntegralR : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegralR k (fun v => f (Fin.cons t v))

private lemma continuous_finCons' (k : ℕ) :
    Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i

private lemma continuous_torusIntegralR {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℝ}, Continuous (Function.uncurry F) → Continuous (fun x => torusIntegralR k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_torusIntegralR k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_finCons' k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      0 (2 * Real.pi)

private lemma torusIntegral_ofReal :
    ∀ (k : ℕ) (g : (Fin k → ℝ) → ℝ), torusIntegral k (fun θ => (g θ : ℂ)) = (torusIntegralR k g : ℂ)
  | 0, _ => rfl
  | k + 1, g => by
    simp only [torusIntegral, torusIntegralR, torusIntegral_ofReal k]
    exact intervalIntegral.integral_ofReal

private lemma torusIntegralR_const_mul :
    ∀ (k : ℕ) (c : ℝ) (g : (Fin k → ℝ) → ℝ), torusIntegralR k (fun θ => c * g θ) = c * torusIntegralR k g
  | 0, _, _ => rfl
  | k + 1, c, g => by
    simp only [torusIntegralR, torusIntegralR_const_mul k c]
    exact intervalIntegral.integral_const_mul c _

private lemma norm_torusIntegral_le :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ} {g : (Fin k → ℝ) → ℝ},
      Continuous f → Continuous g → (∀ θ, ‖f θ‖ ≤ g θ) → ‖torusIntegral k f‖ ≤ torusIntegralR k g
  | 0, _, _, _, _, hle => hle Fin.elim0
  | k + 1, f, g, hf, hg, hle => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcons (t : ℝ) : Continuous (fun v : Fin k → ℝ => (Fin.cons t v : Fin (k + 1) → ℝ)) :=
      (continuous_finCons' k).comp (continuous_const.prodMk continuous_id)
    have hcf : Continuous (fun t : ℝ => torusIntegral k (fun v => f (Fin.cons t v))) :=
      continuous_torusIntegral k (hf.comp (continuous_finCons' k))
    have hcg : Continuous (fun t : ℝ => torusIntegralR k (fun v => g (Fin.cons t v))) :=
      continuous_torusIntegralR k (hg.comp (continuous_finCons' k))
    simp only [torusIntegral, torusIntegralR]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi).trans ?_
    refine intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp hcf).intervalIntegrable _ _)
      (hcg.intervalIntegrable _ _) fun t _ => ?_
    exact norm_torusIntegral_le k (hf.comp (hcons t)) (hg.comp (hcons t)) fun v => hle (Fin.cons t v)

theorem e6TorusWeylIntegral_char (lam : Fin 6 → ℕ) :
    e6TorusWeylIntegral (CompactE6Chars.e6WeylChar lam) = if lam = 0 then (1 : ℂ) else 0 := by
  have h := CompactE6Chars.e6_all_dominant_torus_orthogonality 0 lam
  have h0 (θ : Fin 6 → ℝ) : CompactE6Chars.e6WeylChar 0 θ = 1 := by
    have h0' : (0 : Fin 6 → ℕ) = ![0, 0, 0, 0, 0, 0] := funext fun i => by fin_cases i <;> rfl
    rw [h0']; exact CompactE6Chars.e6WeylChar_triv θ
  simp_rw [h0, star_one, one_mul] at h
  change ((1 : ℂ) / ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6)) *
    torusIntegral 6 (fun θ => CompactE6Chars.e6WeylChar lam θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) = _
  rw [h]; by_cases hlam : lam = 0
  · subst hlam; simp
  · simp [hlam, Ne.symm hlam]

theorem e6TorusWeylIntegral_one : e6TorusWeylIntegral (fun _ => 1) = 1 := by
  have h0 (θ : Fin 6 → ℝ) : CompactE6Chars.e6WeylChar 0 θ = 1 := by
    have h0' : (0 : Fin 6 → ℕ) = ![0, 0, 0, 0, 0, 0] := funext fun i => by fin_cases i <;> rfl
    rw [h0']; exact CompactE6Chars.e6WeylChar_triv θ
  rw [show (fun _ : Fin 6 → ℝ => (1 : ℂ)) = CompactE6Chars.e6WeylChar 0 from funext fun θ => (h0 θ).symm,
    e6TorusWeylIntegral_char 0, if_pos rfl]

theorem e6WeylIntegral_one : e6WeylIntegral (fun _ => 1) = 1 := e6TorusWeylIntegral_one

private lemma torusIntegralR_e6WeylWeight :
    torusIntegralR 6 (fun θ => ‖e6WeylDenom θ‖ ^ 2) = 51840 * (2 * Real.pi) ^ 6 := by
  have h1 := e6TorusWeylIntegral_one
  unfold e6TorusWeylIntegral at h1
  simp only [one_mul, torusIntegral_ofReal] at h1
  have hne : ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 6 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul, mul_one] at hmul
  exact Complex.ofReal_injective (by exact_mod_cast hmul)

theorem e6TorusWeylIntegral_zero : e6TorusWeylIntegral (fun _ => 0) = 0 := by
  simp [e6TorusWeylIntegral, torusIntegral_zero_fun]

theorem e6TorusWeylIntegral_const_mul (c : ℂ) (h : (Fin 6 → ℝ) → ℂ) :
    e6TorusWeylIntegral (fun θ => c * h θ) = c * e6TorusWeylIntegral h := by
  unfold e6TorusWeylIntegral; simp_rw [mul_assoc, torusIntegral_const_mul]; ring

theorem e6TorusWeylIntegral_add {h₁ h₂ : (Fin 6 → ℝ) → ℂ} (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) :
    e6TorusWeylIntegral (fun θ => h₁ θ + h₂ θ) = e6TorusWeylIntegral h₁ + e6TorusWeylIntegral h₂ := by
  unfold e6TorusWeylIntegral
  simp_rw [add_mul]
  rw [torusIntegral_add 6 (f := fun θ => h₁ θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ))
    (g := fun θ => h₂ θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ))
    (hc₁.mul continuous_e6WeylWeight) (hc₂.mul continuous_e6WeylWeight), mul_add]

theorem e6TorusWeylIntegral_sub {h₁ h₂ : (Fin 6 → ℝ) → ℂ} (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) :
    e6TorusWeylIntegral (fun θ => h₁ θ - h₂ θ) = e6TorusWeylIntegral h₁ - e6TorusWeylIntegral h₂ := by
  rw [show (fun θ => h₁ θ - h₂ θ) = fun θ => h₁ θ + (-1 : ℂ) * h₂ θ from funext fun _ => by ring,
    e6TorusWeylIntegral_add (h₂ := fun θ => (-1 : ℂ) * h₂ θ) hc₁ (continuous_const.mul hc₂),
    e6TorusWeylIntegral_const_mul]; ring

theorem e6TorusWeylIntegral_finset_sum {ι : Type*} (S : Finset ι) (h : ι → (Fin 6 → ℝ) → ℂ)
    (hc : ∀ i ∈ S, Continuous (h i)) :
    e6TorusWeylIntegral (fun θ => ∑ i ∈ S, h i θ) = ∑ i ∈ S, e6TorusWeylIntegral (h i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [e6TorusWeylIntegral_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [e6TorusWeylIntegral_add (hc a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi => hc i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hc i (Finset.mem_insert_of_mem hi)]

/-- Sup-norm contraction bound for `e6TorusWeylIntegral`: `‖h‖_∞ ≤ C → ‖e6TorusWeylIntegral h‖ ≤ C`. -/
theorem norm_e6TorusWeylIntegral_le {h : (Fin 6 → ℝ) → ℂ} (hc : Continuous h) {C : ℝ}
    (hbound : ∀ θ : Fin 6 → ℝ, ‖h θ‖ ≤ C) :
    ‖e6TorusWeylIntegral h‖ ≤ C := by
  have hden_pos : (0 : ℝ) < 51840 * (2 * Real.pi) ^ 6 := by positivity
  have hle := norm_torusIntegral_le 6 (f := fun θ => h θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ))
    (g := fun θ => C * ‖e6WeylDenom θ‖ ^ 2)
    (hc.mul continuous_e6WeylWeight) (continuous_const.mul continuous_e6WeylWeightReal) fun θ => by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hbound θ) (sq_nonneg _)
  rw [torusIntegralR_const_mul, torusIntegralR_e6WeylWeight] at hle
  have hnorm_coeff : ‖(1 : ℂ) / ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6)‖ = (51840 * (2 * Real.pi) ^ 6)⁻¹ := by
    rw [show ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6) = ((51840 * (2 * Real.pi) ^ 6 : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  calc ‖e6TorusWeylIntegral h‖
      = (51840 * (2 * Real.pi) ^ 6)⁻¹ * ‖torusIntegral 6 (fun θ => h θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ))‖ := by
        rw [e6TorusWeylIntegral, norm_mul, hnorm_coeff]
    _ ≤ (51840 * (2 * Real.pi) ^ 6)⁻¹ * (C * (51840 * (2 * Real.pi) ^ 6)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-! ### 3. Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `E₆` -/

/-- Exact agreement between the Mathlib Haar integral and 6D Weyl torus integral on EVERY
all-weight irreducible character `e6GroupIrrepChar lam`. -/
theorem compactE6_haar_eq_weyl_on_irrepChar (lam : Fin 6 → ℕ) :
    ∫ g : CompactE6, e6GroupIrrepChar lam g ∂e6HaarMeasure = e6WeylIntegral (e6GroupIrrepChar lam) := by
  rw [compactE6_haar_integral_irrepChar lam, e6WeylIntegral]
  simp_rw [e6GroupIrrepChar_torus]
  rw [e6TorusWeylIntegral_char]

/-- **Full-Group Complex Stone–Weierstrass Uniform Approximation on `CompactE6`:** every continuous
conjugation-invariant complex function `f : CompactE6 → ℂ` is uniformly approximated on all of
`CompactE6` by a finite `ℂ`-linear combination of `e6GroupIrrepChar lam`. -/
theorem compactE6_class_function_uniform_approx (f : CompactE6 → ℂ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactE6, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 6 → ℕ)) (c : (Fin 6 → ℕ) → ℂ),
      ∀ g : CompactE6, ‖f g - ∑ lam ∈ S, c lam * e6GroupIrrepChar lam g‖ < ε := by
  have hper (θ : Fin 6 → ℝ) (k : Fin 6 → ℤ) :
      f (e6TorusAngle (fun i => θ i + 2 * Real.pi * (k i : ℝ))) = f (e6TorusAngle θ) := by
    rw [e6TorusAngle_periodic]
  have hinv (w : E6Weyl) (θ : Fin 6 → ℝ) : f (e6TorusAngle (e6WeylAngleAct w θ)) = f (e6TorusAngle θ) := by
    obtain ⟨n, hn⟩ := e6TorusAngle_weyl_conj w
    rw [← hn θ, hconj n (e6TorusAngle θ)]
  obtain ⟨S, c, happrox⟩ :=
    CompactE6Chars.e6_torus_class_function_uniform_approx_by_chars (fun θ => f (e6TorusAngle θ))
      (hcont.comp continuous_e6TorusAngle) hper hinv hε
  refine ⟨S, c, fun g => ?_⟩
  obtain ⟨h, θ, hc⟩ := compactE6_maximal_torus_conjugacy g
  have hfg : f g = f (e6TorusAngle θ) := by rw [← hconj h g, hc]
  have hcg (lam : Fin 6 → ℕ) : e6GroupIrrepChar lam g = CompactE6Chars.e6WeylChar lam θ := by
    rw [← e6GroupIrrepChar_conj lam h g, hc, e6GroupIrrepChar_torus]
  rw [hfg]; simp_rw [hcg]; exact happrox θ

/-- **Unconditional Mathlib Haar–Weyl Integration Theorem for Compact Exceptional `E₆`:**
for every continuous conjugation-invariant `f : CompactE6 → ℂ`,
`∫ g : CompactE6, f g ∂e6HaarMeasure = e6WeylIntegral f`. -/
theorem compactE6_haar_weyl_integration (f : CompactE6 → ℂ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactE6, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactE6, f g ∂e6HaarMeasure = e6WeylIntegral f := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happrox⟩ := compactE6_class_function_uniform_approx f hcont hconj (half_pos hε)
  let h : CompactE6 → ℂ := fun g => ∑ lam ∈ S, c lam * e6GroupIrrepChar lam g
  have hterm_cont : ∀ lam ∈ S, Continuous (fun g : CompactE6 => c lam * e6GroupIrrepChar lam g) :=
    fun lam _ => continuous_const.mul (continuous_e6GroupIrrepChar lam)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_int : Integrable f e6HaarMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable h e6HaarMeasure :=
    hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_eq : ∫ g : CompactE6, h g ∂e6HaarMeasure = e6WeylIntegral h := by
    rw [integral_finsetSum S fun lam hlam =>
        (hterm_cont lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      e6WeylIntegral, e6TorusWeylIntegral_finset_sum S
        (fun lam θ => c lam * e6GroupIrrepChar lam (e6TorusAngle θ))
        (fun lam hlam => (hterm_cont lam hlam).comp continuous_e6TorusAngle)]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [integral_const_mul, e6TorusWeylIntegral_const_mul, compactE6_haar_eq_weyl_on_irrepChar, e6WeylIntegral]
  have hdiff : (∫ g : CompactE6, f g ∂e6HaarMeasure) - e6WeylIntegral f =
      (∫ g : CompactE6, (f g - h g) ∂e6HaarMeasure) -
        e6TorusWeylIntegral (fun θ => f (e6TorusAngle θ) - h (e6TorusAngle θ)) := by
    rw [integral_sub hf_int hh_int, e6WeylIntegral,
      e6TorusWeylIntegral_sub (h₁ := fun θ => f (e6TorusAngle θ)) (h₂ := fun θ => h (e6TorusAngle θ))
        (hcont.comp continuous_e6TorusAngle) (hh_cont.comp continuous_e6TorusAngle),
      ← e6WeylIntegral, ← e6WeylIntegral, h_eq]; ring
  change ‖(∫ g : CompactE6, f g ∂e6HaarMeasure) - e6WeylIntegral f‖ ≤ ε
  rw [hdiff]
  have hH_le : ‖∫ g : CompactE6, (f g - h g) ∂e6HaarMeasure‖ ≤ ε / 2 := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := e6HaarMeasure)
      (Filter.Eventually.of_forall fun g => (happrox g).le)
  calc ‖(∫ g : CompactE6, (f g - h g) ∂e6HaarMeasure) -
          e6TorusWeylIntegral (fun θ => f (e6TorusAngle θ) - h (e6TorusAngle θ))‖
      ≤ ‖∫ g : CompactE6, (f g - h g) ∂e6HaarMeasure‖ +
          ‖e6TorusWeylIntegral (fun θ => f (e6TorusAngle θ) - h (e6TorusAngle θ))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le
        (norm_e6TorusWeylIntegral_le ((hcont.sub hh_cont).comp continuous_e6TorusAngle) fun θ =>
          (happrox (e6TorusAngle θ)).le)
    _ = ε := add_halves ε

/-- **Unconditional Mathlib Haar–Weyl Integration Theorem for Real Class Functions on `CompactE6`:**
for every continuous conjugation-invariant `f : CompactE6 → ℝ`,
`∫ g : CompactE6, f g ∂e6HaarMeasure = (e6WeylIntegral (fun g => (f g : ℂ))).re`. -/
theorem compactE6_haar_weyl_integration_real (f : CompactE6 → ℝ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactE6, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactE6, f g ∂e6HaarMeasure = (e6WeylIntegral (fun g => (f g : ℂ))).re := by
  have hf_int : Integrable f e6HaarMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hof : ∫ g : CompactE6, (f g : ℂ) ∂e6HaarMeasure = ((∫ g : CompactE6, f g ∂e6HaarMeasure : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int
  have h := congrArg Complex.re
    (hof.symm.trans (compactE6_haar_weyl_integration (fun g => (f g : ℂ))
      (Complex.continuous_ofReal.comp hcont) (fun h g => congrArg Complex.ofReal (hconj h g))))
  simpa using h

/-! ### 4. Concrete Haar-Integral Benchmarks and Master Summary Theorem -/

/-- Full-group agreement between the concrete Albert trace character `e6GroupChar27` (`27`) and
`e6GroupIrrepChar ![1, 0, 0, 0, 0, 0]`. -/
theorem e6GroupChar27_eq_irrepChar (g : CompactE6) :
    CompactE6Chars.e6GroupChar27 g = e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g := by
  obtain ⟨h, θ, hc⟩ := compactE6_maximal_torus_conjugacy g
  rw [← (CompactE6Chars.e6GroupChars_continuous_and_conj 1).2.1 h g |>.1,
    ← e6GroupIrrepChar_conj ![1, 0, 0, 0, 0, 0] h g, hc, e6GroupIrrepChar_torus,
    (CompactE6Chars.e6GroupChars_on_torus 1 θ).2.1]

/-- Full-group agreement between `e6GroupChar27Bar` (`27̄`) and `e6GroupIrrepChar ![0, 0, 0, 0, 0, 1]`. -/
theorem e6GroupChar27Bar_eq_irrepChar (g : CompactE6) :
    CompactE6Chars.e6GroupChar27Bar g = e6GroupIrrepChar ![0, 0, 0, 0, 0, 1] g := by
  rw [CompactE6Chars.e6GroupChar27Bar, show g.1.1.trace = CompactE6Chars.e6GroupChar27 g from rfl,
    e6GroupChar27_eq_irrepChar, ← e6GroupIrrepChar_conjWt]; rfl

/-- Full-group tensor product identity `χ₂₇ * χ₂₇̄ = 1 + χ₇₈ + χ₆₅₀` on `CompactE6`. -/
theorem e6GroupIrrepChar27_mul_27Bar (g : CompactE6) :
    e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g * e6GroupIrrepChar ![0, 0, 0, 0, 0, 1] g =
      e6GroupIrrepChar ![0, 0, 0, 0, 0, 0] g + e6GroupIrrepChar ![0, 1, 0, 0, 0, 0] g +
      e6GroupIrrepChar ![1, 0, 0, 0, 0, 1] g := by
  obtain ⟨h, θ, hc⟩ := compactE6_maximal_torus_conjugacy g
  rw [← e6GroupIrrepChar_conj ![1, 0, 0, 0, 0, 0] h g, ← e6GroupIrrepChar_conj ![0, 0, 0, 0, 0, 1] h g,
    ← e6GroupIrrepChar_conj ![0, 0, 0, 0, 0, 0] h g, ← e6GroupIrrepChar_conj ![0, 1, 0, 0, 0, 0] h g,
    ← e6GroupIrrepChar_conj ![1, 0, 0, 0, 0, 1] h g, hc]
  simp_rw [e6GroupIrrepChar_torus]
  have hring := CompactE6Chars.e6_fundamental_chars_and_tensor_ring θ
  rw [hring.1.1, hring.1.2.1, hring.1.2.2.1, hring.1.2.2.2]; exact hring.2.2.1

/-- Full-group tensor square identity `χ₂₇² = χ₂₇̄ + χ₃₅₁ + χ₃₅₁'` on `CompactE6`. -/
theorem e6GroupIrrepChar27_sq (g : CompactE6) :
    e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 2 =
      e6GroupIrrepChar ![0, 0, 0, 0, 0, 1] g + e6GroupIrrepChar ![0, 0, 1, 0, 0, 0] g +
      e6GroupIrrepChar ![2, 0, 0, 0, 0, 0] g := by
  obtain ⟨h, θ, hc⟩ := compactE6_maximal_torus_conjugacy g
  rw [← e6GroupIrrepChar_conj ![1, 0, 0, 0, 0, 0] h g, ← e6GroupIrrepChar_conj ![0, 0, 0, 0, 0, 1] h g,
    ← e6GroupIrrepChar_conj ![0, 0, 1, 0, 0, 0] h g, ← e6GroupIrrepChar_conj ![2, 0, 0, 0, 0, 0] h g, hc]
  simp_rw [e6GroupIrrepChar_torus]
  have hring := CompactE6Chars.e6_fundamental_chars_and_tensor_ring θ
  rw [hring.1.2.1, hring.1.2.2.1]; exact hring.2.2.2.1

/-- Concrete Haar-integral evaluations on `CompactE6`:
- `∫ 1 = 1`, `∫ χ₂₇ = 0`, `∫ χ₂₇̄ = 0`, `∫ χ₇₈ = 0`,
- `∫ |χ₂₇|² = 1`, `∫ χ₂₇² = 0` (genuinely complex representation: `27 ⊗ 27` has no singlet),
- `∫ χ₇₈² = 1` (self-conjugate adjoint),
- `∫ χ₂₇³ = 1` (unique `E₆` cubic Freudenthal invariant `det` on `27`), and
- `∫ |χ₂₇|⁴ = 3` (`1² + 1² + 1² = 3` from `27 ⊗ 27̄ = 1 ⊕ 78 ⊕ 650`). -/
theorem compactE6_haar_concrete_benchmarks :
    (∫ _ : CompactE6, (1 : ℂ) ∂e6HaarMeasure = 1) ∧
    (∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ∂e6HaarMeasure = 0) ∧
    (∫ g : CompactE6, e6GroupIrrepChar ![0, 0, 0, 0, 0, 1] g ∂e6HaarMeasure = 0) ∧
    (∫ g : CompactE6, e6GroupIrrepChar ![0, 1, 0, 0, 0, 0] g ∂e6HaarMeasure = 0) ∧
    (∫ g : CompactE6, ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 2 ∂e6HaarMeasure = 1) ∧
    (∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 2 ∂e6HaarMeasure = 0) ∧
    (∫ g : CompactE6, e6GroupIrrepChar ![0, 1, 0, 0, 0, 0] g ^ 2 ∂e6HaarMeasure = 1) ∧
    (∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 3 ∂e6HaarMeasure = 1) ∧
    (∫ g : CompactE6, ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 4 ∂e6HaarMeasure = 3) := by
  have hprod (lam mu : Fin 6 → ℕ) :
      ∫ g : CompactE6, e6GroupIrrepChar lam g * e6GroupIrrepChar mu g ∂e6HaarMeasure =
        if CompactE6Chars.e6ConjWt lam = mu then (1 : ℂ) else 0 := by
    have h := compactE6_haar_schur_orthogonality (CompactE6Chars.e6ConjWt lam) mu
    simp_rw [e6GroupIrrepChar_conjWt, star_star] at h; exact h
  have hnorm_sq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hofReal_eq (f : CompactE6 → ℝ) (hf : Continuous f) (z : ℝ)
      (h : ∫ g : CompactE6, (f g : ℂ) ∂e6HaarMeasure = (z : ℂ)) :
      ∫ g : CompactE6, f g ∂e6HaarMeasure = z := by
    apply Complex.ofReal_injective
    have hint : Integrable f e6HaarMeasure :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (Complex.ofRealCLM.integral_comp_comm hint).symm.trans h
  have hnorm2 : ∫ g : CompactE6, ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 2 ∂e6HaarMeasure = 1 :=
    hofReal_eq (fun g => ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 2)
      ((continuous_norm.comp (continuous_e6GroupIrrepChar _)).pow 2) 1 (by
      simp_rw [hnorm_sq_eq]; rw [compactE6_haar_schur_orthogonality, if_pos rfl, Complex.ofReal_one])
  have h27_sq0 : ∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 2 ∂e6HaarMeasure = 0 := by
    simp_rw [sq]; rw [hprod, if_neg (by decide)]
  have h78_sq1 : ∫ g : CompactE6, e6GroupIrrepChar ![0, 1, 0, 0, 0, 0] g ^ 2 ∂e6HaarMeasure = 1 := by
    simp_rw [sq]; rw [hprod, if_pos (by decide)]
  have hcube : ∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 3 ∂e6HaarMeasure = 1 := by
    let S3 : Finset (Fin 6 → ℕ) := {![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![2, 0, 0, 0, 0, 0]}
    have hfn : (fun g : CompactE6 => e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 3) =
        fun g => ∑ lam ∈ S3, e6GroupIrrepChar lam g * e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g := funext fun g => by
      rw [show e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 3 =
          e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 2 * e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g by ring,
        e6GroupIrrepChar27_sq g,
        show S3 = insert ![0, 0, 0, 0, 0, 1] (insert ![0, 0, 1, 0, 0, 0] {![2, 0, 0, 0, 0, 0]}) from rfl,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    rw [hfn, integral_finsetSum S3
      (f := fun lam g => e6GroupIrrepChar lam g * e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g)
      fun lam _ => ((continuous_e6GroupIrrepChar lam).mul (continuous_e6GroupIrrepChar _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    simp_rw [hprod]
    rw [show S3 = insert ![0, 0, 0, 0, 0, 1] (insert ![0, 0, 1, 0, 0, 0] {![2, 0, 0, 0, 0, 0]}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      if_pos (by decide), if_neg (by decide), if_neg (by decide)]; ring
  have hfourth : ∫ g : CompactE6, ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 4 ∂e6HaarMeasure = 3 :=
    hofReal_eq (fun g => ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 4)
      ((continuous_norm.comp (continuous_e6GroupIrrepChar _)).pow 4) 3 <| by
      let S3 : Finset (Fin 6 → ℕ) := {![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1]}
      have hself (lam : Fin 6 → ℕ) (hlam : lam ∈ S3) : CompactE6Chars.e6ConjWt lam = lam := by
        simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hlam
        rcases hlam with rfl | rfl | rfl <;> decide
      have hsum_eq (g : CompactE6) :
          star (e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g) * e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g =
            ∑ lam ∈ S3, e6GroupIrrepChar lam g := by
        rw [mul_comm, ← e6GroupIrrepChar_conjWt, show CompactE6Chars.e6ConjWt ![1, 0, 0, 0, 0, 0] = ![0, 0, 0, 0, 0, 1] by decide,
          e6GroupIrrepChar27_mul_27Bar g,
          show S3 = insert ![0, 0, 0, 0, 0, 0] (insert ![0, 1, 0, 0, 0, 0] {![1, 0, 0, 0, 0, 1]}) from rfl,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
      have hfn : (fun g : CompactE6 => ((‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 4 : ℝ) : ℂ)) =
          fun g => ∑ lam ∈ S3, ∑ mu ∈ S3, e6GroupIrrepChar lam g * e6GroupIrrepChar mu g := funext fun g => by
        rw [show ((‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 4 : ℝ) : ℂ) =
            ((‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 2 : ℝ) : ℂ) *
              ((‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          hnorm_sq_eq, hsum_eq g, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      rw [hfn, integral_finsetSum S3
        (f := fun lam g => ∑ mu ∈ S3, e6GroupIrrepChar lam g * e6GroupIrrepChar mu g)
        fun lam _ => (continuous_finsetSum S3 fun mu _ =>
          (continuous_e6GroupIrrepChar lam).mul (continuous_e6GroupIrrepChar mu)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have hinner (lam : Fin 6 → ℕ) (hlam : lam ∈ S3) :
          ∫ g : CompactE6, (∑ mu ∈ S3, e6GroupIrrepChar lam g * e6GroupIrrepChar mu g) ∂e6HaarMeasure = 1 := by
        rw [integral_finsetSum S3 (f := fun mu g => e6GroupIrrepChar lam g * e6GroupIrrepChar mu g)
          fun mu _ => ((continuous_e6GroupIrrepChar lam).mul (continuous_e6GroupIrrepChar mu)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)]
        simp_rw [hprod, hself lam hlam, Finset.sum_ite_eq S3 lam, if_pos hlam]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        show S3.card = 3 by decide]; norm_num
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by rw [compactE6_haar_integral_irrepChar, if_neg (by decide)],
    by rw [compactE6_haar_integral_irrepChar, if_neg (by decide)],
    by rw [compactE6_haar_integral_irrepChar, if_neg (by decide)],
    hnorm2, h27_sq0, h78_sq1, hcube, hfourth⟩

/-- Concrete Haar moments and Weyl-integral evaluation for the defining `27` trace `e6GroupChar27 g = g.1.1.trace`. -/
theorem compactE6_haar_groupChar27_moments :
    (∫ g : CompactE6, CompactE6Chars.e6GroupChar27 g ∂e6HaarMeasure = 0) ∧
    (∫ g : CompactE6, ‖CompactE6Chars.e6GroupChar27 g‖ ^ 2 ∂e6HaarMeasure = 1) ∧
    (∫ g : CompactE6, CompactE6Chars.e6GroupChar27 g ^ 2 ∂e6HaarMeasure = 0) ∧
    (∫ g : CompactE6, CompactE6Chars.e6GroupChar27 g ^ 3 ∂e6HaarMeasure = 1) ∧
    (∫ g : CompactE6, ‖CompactE6Chars.e6GroupChar27 g‖ ^ 4 ∂e6HaarMeasure = 3) ∧
    (e6WeylIntegral (fun g => CompactE6Chars.e6GroupChar27 g ^ 3) = 1) := by
  have hb := compactE6_haar_concrete_benchmarks
  have h1 : ∫ g : CompactE6, CompactE6Chars.e6GroupChar27 g ∂e6HaarMeasure = 0 := by
    simp_rw [e6GroupChar27_eq_irrepChar]; exact hb.2.1
  have h2 : ∫ g : CompactE6, ‖CompactE6Chars.e6GroupChar27 g‖ ^ 2 ∂e6HaarMeasure = 1 := by
    simp_rw [e6GroupChar27_eq_irrepChar]; exact hb.2.2.2.2.1
  have h3 : ∫ g : CompactE6, CompactE6Chars.e6GroupChar27 g ^ 2 ∂e6HaarMeasure = 0 := by
    simp_rw [e6GroupChar27_eq_irrepChar]; exact hb.2.2.2.2.2.1
  have h4 : ∫ g : CompactE6, CompactE6Chars.e6GroupChar27 g ^ 3 ∂e6HaarMeasure = 1 := by
    simp_rw [e6GroupChar27_eq_irrepChar]; exact hb.2.2.2.2.2.2.2.1
  have h5 : ∫ g : CompactE6, ‖CompactE6Chars.e6GroupChar27 g‖ ^ 4 ∂e6HaarMeasure = 3 := by
    simp_rw [e6GroupChar27_eq_irrepChar]; exact hb.2.2.2.2.2.2.2.2
  have hw3 : e6WeylIntegral (fun g => CompactE6Chars.e6GroupChar27 g ^ 3) = 1 := by
    rw [← compactE6_haar_weyl_integration (fun g => CompactE6Chars.e6GroupChar27 g ^ 3)
      ((CompactE6Chars.e6GroupChars_continuous_and_conj 1).1.1.pow 3)
      (fun h g => by rw [(CompactE6Chars.e6GroupChars_continuous_and_conj 1).2.1 h g |>.1])]
    exact h4
  exact ⟨h1, h2, h3, h4, h5, hw3⟩

/-- **Master Theorem for Compact Exceptional `E₆`:** bundles full-group maximal-torus conjugacy,
concrete `51,840`-element Weyl group realization inside `N_{E₆}(T⁶)`, all-weight continuous unitary
representations `e6GroupIrrep lam` matching `e6WeylChar lam`, exact charge conjugation and `ℤ₃`-center
triality, exact fundamental dimensions (`1, 27, 78, 351, 2925, 351, 27`), uniqueness of Mathlib's
Haar probability measure, the **unconditional Mathlib Haar–Weyl integration theorem** (real and complex),
**all-weight Mathlib Haar–Schur character orthogonality**, and concrete Haar moment benchmarks
(`1, 0, 0, 0, 1, 0, 1, 1, 3`). -/
theorem compact_e6_haar_weyl_integration_master :
    (∀ g : CompactE6, ∃ (h : CompactE6) (θ : Fin 6 → ℝ), h * g * h⁻¹ = e6TorusAngle θ) ∧
    (∀ w : E6Weyl, ∃ n : CompactE6, ∀ θ : Fin 6 → ℝ, n * e6TorusAngle θ * n⁻¹ = e6TorusAngle (e6WeylAngleAct w θ)) ∧
    (∀ (lam : Fin 6 → ℕ) (θ : Fin 6 → ℝ), e6GroupIrrepChar lam (e6TorusAngle θ) = CompactE6Chars.e6WeylChar lam θ) ∧
    (∀ (lam : Fin 6 → ℕ) (g : CompactE6),
      e6GroupIrrepChar (CompactE6Chars.e6ConjWt lam) g = star (e6GroupIrrepChar lam g) ∧
      e6GroupIrrepChar lam (e6CenterGen * g) = omega3 ^ (e6CenterCharge (e6DomWeight lam)).val * e6GroupIrrepChar lam g) ∧
    (Module.finrank ℂ (e6IrrepSpace ![0, 0, 0, 0, 0, 0]) = 1 ∧ Module.finrank ℂ (e6IrrepSpace ![1, 0, 0, 0, 0, 0]) = 27 ∧
      Module.finrank ℂ (e6IrrepSpace ![0, 1, 0, 0, 0, 0]) = 78 ∧ Module.finrank ℂ (e6IrrepSpace ![0, 0, 1, 0, 0, 0]) = 351 ∧
      Module.finrank ℂ (e6IrrepSpace ![0, 0, 0, 1, 0, 0]) = 2925 ∧ Module.finrank ℂ (e6IrrepSpace ![0, 0, 0, 0, 1, 0]) = 351 ∧
      Module.finrank ℂ (e6IrrepSpace ![0, 0, 0, 0, 0, 1]) = 27) ∧
    (∀ μ : Measure CompactE6, [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = e6HaarMeasure) ∧
    (∀ (f : CompactE6 → ℝ), Continuous f → (∀ h g : CompactE6, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactE6, f g ∂e6HaarMeasure = (e6WeylIntegral (fun g => (f g : ℂ))).re) ∧
    (∀ (f : CompactE6 → ℂ), Continuous f → (∀ h g : CompactE6, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactE6, f g ∂e6HaarMeasure = e6WeylIntegral f) ∧
    (∀ lam mu : Fin 6 → ℕ,
      ∫ g : CompactE6, star (e6GroupIrrepChar lam g) * e6GroupIrrepChar mu g ∂e6HaarMeasure =
        if lam = mu then (1 : ℂ) else 0) ∧
    ((∫ _ : CompactE6, (1 : ℂ) ∂e6HaarMeasure = 1) ∧
      (∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ∂e6HaarMeasure = 0) ∧
      (∫ g : CompactE6, e6GroupIrrepChar ![0, 0, 0, 0, 0, 1] g ∂e6HaarMeasure = 0) ∧
      (∫ g : CompactE6, e6GroupIrrepChar ![0, 1, 0, 0, 0, 0] g ∂e6HaarMeasure = 0) ∧
      (∫ g : CompactE6, ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 2 ∂e6HaarMeasure = 1) ∧
      (∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 2 ∂e6HaarMeasure = 0) ∧
      (∫ g : CompactE6, e6GroupIrrepChar ![0, 1, 0, 0, 0, 0] g ^ 2 ∂e6HaarMeasure = 1) ∧
      (∫ g : CompactE6, e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g ^ 3 ∂e6HaarMeasure = 1) ∧
      (∫ g : CompactE6, ‖e6GroupIrrepChar ![1, 0, 0, 0, 0, 0] g‖ ^ 4 ∂e6HaarMeasure = 3)) :=
  ⟨compactE6_maximal_torus_conjugacy, e6TorusAngle_weyl_conj, e6GroupIrrepChar_torus,
   fun lam g => ⟨e6GroupIrrepChar_conjWt lam g, e6GroupIrrepChar_center_mul lam g⟩,
   e6IrrepSpace_fundamental_dims, fun μ _ _ => e6HaarMeasure_unique μ,
   compactE6_haar_weyl_integration_real, compactE6_haar_weyl_integration,
   compactE6_haar_schur_orthogonality, compactE6_haar_concrete_benchmarks⟩

end
end EverythingIsALie.CompactLie.E6Haar
