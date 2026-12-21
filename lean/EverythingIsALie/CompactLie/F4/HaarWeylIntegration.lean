/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.HaarSchur
import EverythingIsALie.CompactLie.F4.CharacterDensity

/-!
# Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `F₄`

Combines:
- full-group maximal-torus conjugacy (`compactF4_maximal_torus_conjugacy`),
- concrete `1152`-element Weyl group realization (`compactF4_realizes_all_weyl`),
- Stone–Weierstrass uniform density on `T⁴ / W(F₄)` (`f4_torus_class_function_uniform_approx_by_chars`),
- all-weight unitary group representations and Haar–Schur orthogonality (`CompactF4HaarSchur`), and
- all-dominant-weight 4D torus orthogonality (`f4_all_dominant_torus_orthogonality`),

to prove the **unconditional Mathlib Haar–Weyl integration theorem for compact exceptional `F₄`**:
for every continuous conjugation-invariant function `f : CompactF4 → ℂ` (and `f : CompactF4 → ℝ`),
```
∫ g : CompactF4, f g ∂f4HaarMeasure =
  (1 / (1152 * (2π)⁴)) * torusIntegral 4 (fun θ => f (f4Torus θ) * ‖f4WeylDenom θ‖²).
```
Note on torus coordinates: `f4Torus : (Fin 4 → ℝ) → CompactF4` is `2π`-periodic in all 4 Hurwitz
angles `θ` and maps `[0, 2π)⁴` bijectively onto `T⁴ ⊂ F₄`, matching `f4WeylChar lam θ`,
`f4WeylDenom θ`, and `f4_all_dominant_torus_orthogonality` with exact normalization `1 / (1152 (2π)⁴)`
(whereas `f4SO8ToTorus` has Jacobian determinant `1 / 2` and `f4TorusSO8` has period `4π` in `ψ₀`).

Also deduces concrete Haar-integral benchmarks (`∫ 1 = 1`, `∫ χ₂₆ = 0`, `∫ χ₅₂ = 0`, `∫ χ₂₆² = 1`,
`∫ χ₅₂² = 1`, `∫ χ₂₆ χ₅₂ = 0`, the Freudenthal cubic invariant `∫ χ₂₆³ = 1`, and `∫ χ₂₆⁴ = 5`)
and packages everything in `compact_f4_haar_weyl_integration_master`.
-/

namespace EverythingIsALie.CompactLie.F4Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory Module EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.CompactLie.F4Weyl EverythingIsALie.CompactLie.F4Chars
noncomputable section

/-! ### 1. Continuity, Periodicity, and Weyl Action on `f4Torus` -/

private lemma continuous_rot8Mat_entry (i j : Fin 8) :
    Continuous (fun a : Fin 4 → ℝ => rot8Mat a i j) := by
  have hc (k : Fin 4) : Continuous (fun a : Fin 4 → ℝ =>
      Complex.exp ((a k : ℂ) * Complex.I) * toC4 (Pi.single j 1) k) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const)).mul
      continuous_const
  fin_cases i <;>
    (change Continuous fun a : Fin 4 → ℝ => _;
     simp only [rot8Mat, ofC4, Matrix.of_apply];
     first | exact Complex.continuous_re.comp (hc _) | exact Complex.continuous_im.comp (hc _))

theorem continuous_f4Torus : Continuous f4Torus := by
  have hang1 : Continuous f4Ang1 := continuous_pi fun k => by
    fin_cases k
    · exact (((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1)).sub (continuous_apply 2)).sub (continuous_apply 3)
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact continuous_apply 3
  have hang2 : Continuous f4Ang2 := continuous_pi fun k => by
    fin_cases k
    · exact ((((continuous_apply 0).neg).add (continuous_apply 1)).add (continuous_apply 2)).add (continuous_apply 3)
    · exact (continuous_apply 1).sub (continuous_apply 0)
    · exact (continuous_apply 2).sub (continuous_apply 0)
    · exact (continuous_apply 3).sub (continuous_apply 0)
  have hang3 : Continuous f4Ang3 := continuous_pi fun k => by
    fin_cases k
    · exact (continuous_apply 0).neg
    · exact ((continuous_apply 0).sub (continuous_apply 2)).sub (continuous_apply 3)
    · exact ((continuous_apply 0).sub (continuous_apply 1)).sub (continuous_apply 3)
    · exact ((continuous_apply 0).sub (continuous_apply 1)).sub (continuous_apply 2)
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_))
  change Continuous fun θ : Fin 4 → ℝ =>
    blockAlbertMat 1 (rot8Mat (f4Ang1 θ)) (rot8Mat (f4Ang2 θ)) (rot8Mat (f4Ang3 θ)) i j
  simp only [blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases albertEquiv.symm i with
  | inl a => cases albertEquiv.symm j <;> simp [continuous_const]
  | inr r => cases r with
    | inl a => cases albertEquiv.symm j with
      | inl _ => simp [continuous_const]
      | inr s => cases s with
        | inl b => exact (continuous_rot8Mat_entry a b).comp hang1
        | inr _ => simp [continuous_const]
    | inr r2 => cases r2 with
      | inl a => cases albertEquiv.symm j with
        | inl _ => simp [continuous_const]
        | inr s => cases s with
          | inl _ => simp [continuous_const]
          | inr s2 => cases s2 with
            | inl b => exact (continuous_rot8Mat_entry a b).comp hang2
            | inr _ => simp [continuous_const]
      | inr a => cases albertEquiv.symm j with
        | inl _ => simp [continuous_const]
        | inr s => cases s with
          | inl _ => simp [continuous_const]
          | inr s2 => cases s2 with
            | inl _ => simp [continuous_const]
            | inr b => exact (continuous_rot8Mat_entry a b).comp hang3

theorem f4Torus_periodic (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    f4Torus (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f4Torus θ := by
  rw [f4Torus_eq_iff_f4Exp_eq]; funext i
  simp only [CompactF4Chars.f4Exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, add_mul, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem f4Torus_weyl_conj (w : F4Weyl) :
    ∃ n : CompactF4, ∀ θ : Fin 4 → ℝ, n * f4Torus θ * n⁻¹ = f4Torus (f4TorusAngleAct w θ) := by
  obtain ⟨n, hn⟩ := compactF4_realizes_all_weyl w
  refine ⟨n, fun θ => ?_⟩
  rw [f4Torus_eq_f4TorusSO8 θ, hn (f4TorusToSO8 θ), f4TorusSO8, f4SO8ToTorus_f4WeylMat,
    f4SO8ToTorus_f4TorusToSO8]

/-! ### 2. The 4D `F₄` Weyl Torus Integral Functional and Sup-Norm Bound -/

/-- Normalized 4D Weyl torus integral on `T⁴ = [0, 2π]⁴` for compact exceptional `F₄`:
`(1 / (1152 (2π)⁴)) ∫_{[0,2π]⁴} h(θ) |Δ_{F₄}(θ)|² dθ`. -/
def f4TorusWeylIntegral (h : (Fin 4 → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((1152 : ℂ) * (2 * Real.pi : ℂ) ^ 4)) *
    torusIntegral 4 (fun θ => h θ * ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ))

/-- Weyl torus integral functional directly on functions `f : CompactF4 → ℂ`. -/
def f4WeylIntegral (f : CompactF4 → ℂ) : ℂ :=
  f4TorusWeylIntegral (fun θ => f (f4Torus θ))

private lemma continuous_f4WeylWeightReal : Continuous (fun θ : Fin 4 → ℝ => ‖f4WeylDenom θ‖ ^ 2) :=
  (continuous_norm.comp (continuous_weylAlt f4CompactWeylData f4Rho)).pow 2

private lemma continuous_f4WeylWeight : Continuous (fun θ : Fin 4 → ℝ => ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_f4WeylWeightReal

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

theorem f4TorusWeylIntegral_char (lam : Fin 4 → ℕ) :
    f4TorusWeylIntegral (f4WeylChar lam) = if lam = 0 then (1 : ℂ) else 0 := by
  have h := f4_all_dominant_torus_orthogonality lam 0
  have h0 (θ : Fin 4 → ℝ) : f4WeylChar 0 θ = 1 := by
    have h0' : (0 : Fin 4 → ℕ) = ![0, 0, 0, 0] := funext fun i => by fin_cases i <;> rfl
    rw [h0']; exact (f4_fundamental_chars_and_tensor_ring θ).1.1
  simpa [f4TorusWeylIntegral, h0] using h

theorem f4TorusWeylIntegral_one : f4TorusWeylIntegral (fun _ => 1) = 1 := by
  have h0 (θ : Fin 4 → ℝ) : f4WeylChar 0 θ = 1 := by
    have h0' : (0 : Fin 4 → ℕ) = ![0, 0, 0, 0] := funext fun i => by fin_cases i <;> rfl
    rw [h0']; exact (f4_fundamental_chars_and_tensor_ring θ).1.1
  rw [show (fun _ : Fin 4 → ℝ => (1 : ℂ)) = f4WeylChar 0 from funext fun θ => (h0 θ).symm,
    f4TorusWeylIntegral_char 0, if_pos rfl]

theorem f4WeylIntegral_one : f4WeylIntegral (fun _ => 1) = 1 := f4TorusWeylIntegral_one

private lemma torusIntegralR_f4WeylWeight :
    torusIntegralR 4 (fun θ => ‖f4WeylDenom θ‖ ^ 2) = 1152 * (2 * Real.pi) ^ 4 := by
  have h1 := f4TorusWeylIntegral_one
  unfold f4TorusWeylIntegral at h1
  simp only [one_mul, torusIntegral_ofReal] at h1
  have hne : ((1152 : ℂ) * (2 * Real.pi : ℂ) ^ 4) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 4 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => ((1152 : ℂ) * (2 * Real.pi : ℂ) ^ 4) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul, mul_one] at hmul
  exact Complex.ofReal_injective (by exact_mod_cast hmul)

theorem f4TorusWeylIntegral_zero : f4TorusWeylIntegral (fun _ => 0) = 0 := by
  simp [f4TorusWeylIntegral, torusIntegral_zero_fun]

theorem f4TorusWeylIntegral_const_mul (c : ℂ) (h : (Fin 4 → ℝ) → ℂ) :
    f4TorusWeylIntegral (fun θ => c * h θ) = c * f4TorusWeylIntegral h := by
  unfold f4TorusWeylIntegral; simp_rw [mul_assoc, torusIntegral_const_mul]; ring

theorem f4TorusWeylIntegral_add {h₁ h₂ : (Fin 4 → ℝ) → ℂ} (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) :
    f4TorusWeylIntegral (fun θ => h₁ θ + h₂ θ) = f4TorusWeylIntegral h₁ + f4TorusWeylIntegral h₂ := by
  unfold f4TorusWeylIntegral
  simp_rw [add_mul]
  rw [torusIntegral_add 4 (f := fun θ => h₁ θ * ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ))
    (g := fun θ => h₂ θ * ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ))
    (hc₁.mul continuous_f4WeylWeight) (hc₂.mul continuous_f4WeylWeight), mul_add]

theorem f4TorusWeylIntegral_sub {h₁ h₂ : (Fin 4 → ℝ) → ℂ} (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) :
    f4TorusWeylIntegral (fun θ => h₁ θ - h₂ θ) = f4TorusWeylIntegral h₁ - f4TorusWeylIntegral h₂ := by
  rw [show (fun θ => h₁ θ - h₂ θ) = fun θ => h₁ θ + (-1 : ℂ) * h₂ θ from funext fun _ => by ring,
    f4TorusWeylIntegral_add (h₂ := fun θ => (-1 : ℂ) * h₂ θ) hc₁ (continuous_const.mul hc₂),
    f4TorusWeylIntegral_const_mul]; ring

theorem f4TorusWeylIntegral_finset_sum {ι : Type*} (S : Finset ι) (h : ι → (Fin 4 → ℝ) → ℂ)
    (hc : ∀ i ∈ S, Continuous (h i)) :
    f4TorusWeylIntegral (fun θ => ∑ i ∈ S, h i θ) = ∑ i ∈ S, f4TorusWeylIntegral (h i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [f4TorusWeylIntegral_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [f4TorusWeylIntegral_add (hc a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi => hc i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hc i (Finset.mem_insert_of_mem hi)]

/-- Sup-norm contraction bound for `f4TorusWeylIntegral`: `‖h‖_∞ ≤ C → ‖f4TorusWeylIntegral h‖ ≤ C`. -/
theorem norm_f4TorusWeylIntegral_le {h : (Fin 4 → ℝ) → ℂ} (hc : Continuous h) {C : ℝ}
    (hbound : ∀ θ : Fin 4 → ℝ, ‖h θ‖ ≤ C) :
    ‖f4TorusWeylIntegral h‖ ≤ C := by
  have hden_pos : (0 : ℝ) < 1152 * (2 * Real.pi) ^ 4 := by positivity
  have hle := norm_torusIntegral_le 4 (f := fun θ => h θ * ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ))
    (g := fun θ => C * ‖f4WeylDenom θ‖ ^ 2)
    (hc.mul continuous_f4WeylWeight) (continuous_const.mul continuous_f4WeylWeightReal) fun θ => by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hbound θ) (sq_nonneg _)
  rw [torusIntegralR_const_mul, torusIntegralR_f4WeylWeight] at hle
  have hnorm_coeff : ‖(1 : ℂ) / ((1152 : ℂ) * (2 * Real.pi : ℂ) ^ 4)‖ = (1152 * (2 * Real.pi) ^ 4)⁻¹ := by
    rw [show ((1152 : ℂ) * (2 * Real.pi : ℂ) ^ 4) = ((1152 * (2 * Real.pi) ^ 4 : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  calc ‖f4TorusWeylIntegral h‖
      = (1152 * (2 * Real.pi) ^ 4)⁻¹ * ‖torusIntegral 4 (fun θ => h θ * ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ))‖ := by
        rw [f4TorusWeylIntegral, norm_mul, hnorm_coeff]
    _ ≤ (1152 * (2 * Real.pi) ^ 4)⁻¹ * (C * (1152 * (2 * Real.pi) ^ 4)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-! ### 3. Unconditional Mathlib Haar–Weyl Integration Formula for Compact Exceptional `F₄` -/

/-- Exact agreement between the Mathlib Haar integral and 4D Weyl torus integral on EVERY
all-weight irreducible character `f4GroupIrrepChar lam`. -/
theorem compactF4_haar_eq_weyl_on_irrepChar (lam : Fin 4 → ℕ) :
    ∫ g : CompactF4, f4GroupIrrepChar lam g ∂f4HaarMeasure = f4WeylIntegral (f4GroupIrrepChar lam) := by
  rw [compactF4_haar_integral_irrepChar lam, f4WeylIntegral]
  simp_rw [f4GroupIrrepChar_f4Torus]
  rw [f4TorusWeylIntegral_char]

/-- **Full-Group Stone–Weierstrass Uniform Approximation on `CompactF4`:** every continuous
conjugation-invariant real function `f : CompactF4 → ℝ` is uniformly approximated on all of
`CompactF4` by a finite `ℝ`-linear combination of `f4GroupIrrepChar lam`. -/
theorem compactF4_class_function_uniform_approx_real (f : CompactF4 → ℝ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactF4, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 4 → ℕ)) (c : (Fin 4 → ℕ) → ℝ),
      ∀ g : CompactF4, ‖(f g : ℂ) - ∑ lam ∈ S, (c lam : ℂ) * f4GroupIrrepChar lam g‖ < ε := by
  have hper (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
      f (f4Torus (fun i => θ i + 2 * Real.pi * (k i : ℝ))) = f (f4Torus θ) := by
    rw [f4Torus_periodic]
  have hinv (w : F4Weyl) (θ : Fin 4 → ℝ) : f (f4Torus (f4TorusAngleAct w θ)) = f (f4Torus θ) := by
    obtain ⟨n, hn⟩ := f4Torus_weyl_conj w
    rw [← hn θ, hconj n (f4Torus θ)]
  obtain ⟨S, c, _, happrox⟩ :=
    f4_torus_class_function_uniform_approx_by_chars (fun θ => f (f4Torus θ))
      (hcont.comp continuous_f4Torus) hper hinv hε
  refine ⟨S, c, fun g => ?_⟩
  obtain ⟨h, ψ, hc⟩ := compactF4_maximal_torus_conjugacy g
  have hfg : f g = f (f4Torus (f4SO8ToTorus ψ)) := by
    rw [← hconj h g, hc, f4TorusSO8]
  have hcg (lam : Fin 4 → ℕ) : f4GroupIrrepChar lam g = f4WeylChar lam (f4SO8ToTorus ψ) := by
    rw [← f4GroupIrrepChar_conj lam h g, hc, f4GroupIrrepChar_torus]
  rw [hfg]; simp_rw [hcg]; exact happrox (f4SO8ToTorus ψ)

/-- **Unconditional Mathlib Haar–Weyl Integration Formula for Real Class Functions (Complex Form).** -/
theorem compactF4_haar_weyl_integration_ofReal (f : CompactF4 → ℝ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactF4, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactF4, (f g : ℂ) ∂f4HaarMeasure = f4WeylIntegral (fun g => (f g : ℂ)) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happrox⟩ := compactF4_class_function_uniform_approx_real f hcont hconj (half_pos hε)
  let F : CompactF4 → ℂ := fun g => (f g : ℂ)
  let h : CompactF4 → ℂ := fun g => ∑ lam ∈ S, (c lam : ℂ) * f4GroupIrrepChar lam g
  have hF_cont : Continuous F := Complex.continuous_ofReal.comp hcont
  have hterm_cont : ∀ lam ∈ S, Continuous (fun g : CompactF4 => (c lam : ℂ) * f4GroupIrrepChar lam g) :=
    fun lam _ => continuous_const.mul (continuous_f4GroupIrrepChar lam)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hF_int : Integrable F f4HaarMeasure :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable h f4HaarMeasure :=
    hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_eq : ∫ g : CompactF4, h g ∂f4HaarMeasure = f4WeylIntegral h := by
    rw [integral_finsetSum S fun lam hlam =>
        (hterm_cont lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      f4WeylIntegral, f4TorusWeylIntegral_finset_sum S
        (fun lam θ => (c lam : ℂ) * f4GroupIrrepChar lam (f4Torus θ))
        (fun lam hlam => (hterm_cont lam hlam).comp continuous_f4Torus)]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [integral_const_mul, f4TorusWeylIntegral_const_mul, compactF4_haar_eq_weyl_on_irrepChar, f4WeylIntegral]
  have hdiff : (∫ g : CompactF4, F g ∂f4HaarMeasure) - f4WeylIntegral F =
      (∫ g : CompactF4, (F g - h g) ∂f4HaarMeasure) - f4TorusWeylIntegral (fun θ => F (f4Torus θ) - h (f4Torus θ)) := by
    rw [integral_sub hF_int hh_int, f4WeylIntegral,
      f4TorusWeylIntegral_sub (h₁ := fun θ => F (f4Torus θ)) (h₂ := fun θ => h (f4Torus θ))
        (hF_cont.comp continuous_f4Torus) (hh_cont.comp continuous_f4Torus),
      ← f4WeylIntegral, ← f4WeylIntegral, h_eq]; ring
  change ‖(∫ g : CompactF4, F g ∂f4HaarMeasure) - f4WeylIntegral F‖ ≤ ε
  rw [hdiff]
  have hH_le : ‖∫ g : CompactF4, (F g - h g) ∂f4HaarMeasure‖ ≤ ε / 2 := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := f4HaarMeasure)
      (Filter.Eventually.of_forall fun g => (happrox g).le)
  calc ‖(∫ g : CompactF4, (F g - h g) ∂f4HaarMeasure) - f4TorusWeylIntegral (fun θ => F (f4Torus θ) - h (f4Torus θ))‖
      ≤ ‖∫ g : CompactF4, (F g - h g) ∂f4HaarMeasure‖ +
          ‖f4TorusWeylIntegral (fun θ => F (f4Torus θ) - h (f4Torus θ))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le
        (norm_f4TorusWeylIntegral_le ((hF_cont.sub hh_cont).comp continuous_f4Torus) fun θ => (happrox (f4Torus θ)).le)
    _ = ε := add_halves ε

/-- **Unconditional Mathlib Haar–Weyl Integration Theorem for Real Class Functions on `CompactF4`:**
for every continuous conjugation-invariant `f : CompactF4 → ℝ`,
`∫ g : CompactF4, f g ∂f4HaarMeasure = (f4WeylIntegral (fun g => (f g : ℂ))).re`. -/
theorem compactF4_haar_weyl_integration_real (f : CompactF4 → ℝ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactF4, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactF4, f g ∂f4HaarMeasure = (f4WeylIntegral (fun g => (f g : ℂ))).re := by
  have hf_int : Integrable f f4HaarMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hof : ∫ g : CompactF4, (f g : ℂ) ∂f4HaarMeasure = ((∫ g : CompactF4, f g ∂f4HaarMeasure : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int
  have h := congrArg Complex.re (hof.symm.trans (compactF4_haar_weyl_integration_ofReal f hcont hconj))
  simpa using h

/-- **Unconditional Mathlib Haar–Weyl Integration Theorem for Compact Exceptional `F₄`:**
for every continuous conjugation-invariant `f : CompactF4 → ℂ`,
`∫ g : CompactF4, f g ∂f4HaarMeasure = f4WeylIntegral f`. -/
theorem compactF4_haar_weyl_integration (f : CompactF4 → ℂ) (hcont : Continuous f)
    (hconj : ∀ h g : CompactF4, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactF4, f g ∂f4HaarMeasure = f4WeylIntegral f := by
  let fre : CompactF4 → ℝ := fun g => (f g).re
  let fim : CompactF4 → ℝ := fun g => (f g).im
  have hcre : Continuous fre := Complex.continuous_re.comp hcont
  have hcim : Continuous fim := Complex.continuous_im.comp hcont
  have hsplit : f = fun g => (fre g : ℂ) + Complex.I * (fim g : ℂ) :=
    funext fun g => by dsimp only [fre, fim]; rw [mul_comm Complex.I, Complex.re_add_im]
  have hre := compactF4_haar_weyl_integration_ofReal fre hcre fun h g => congrArg Complex.re (hconj h g)
  have him := compactF4_haar_weyl_integration_ofReal fim hcim fun h g => congrArg Complex.im (hconj h g)
  have hire : Integrable (fun g : CompactF4 => (fre g : ℂ)) f4HaarMeasure :=
    (Complex.continuous_ofReal.comp hcre).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiim : Integrable (fun g : CompactF4 => Complex.I * (fim g : ℂ)) f4HaarMeasure :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hcim)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  rw [integral_add hire hiim, integral_const_mul, hre, him, f4WeylIntegral, f4WeylIntegral, f4WeylIntegral,
    f4TorusWeylIntegral_add (h₁ := fun θ => (fre (f4Torus θ) : ℂ))
      (h₂ := fun θ => Complex.I * (fim (f4Torus θ) : ℂ))
      ((Complex.continuous_ofReal.comp hcre).comp continuous_f4Torus)
      ((continuous_const.mul (Complex.continuous_ofReal.comp hcim)).comp continuous_f4Torus),
    f4TorusWeylIntegral_const_mul]

/-! ### 4. Concrete Haar-Integral Benchmarks and Master Summary Theorem -/

/-- Full-group agreement between the concrete Albert trace character `f4GroupChar26` and
`f4GroupIrrepChar ![0, 0, 0, 1]`. -/
theorem f4GroupChar26_eq_irrepChar (g : CompactF4) :
    (f4GroupChar26 g : ℂ) = f4GroupIrrepChar ![0, 0, 0, 1] g := by
  obtain ⟨h, ψ, hc⟩ := compactF4_maximal_torus_conjugacy g
  rw [← (f4GroupChars_continuous_and_conj 1).2.1 h g |>.1, ← f4GroupIrrepChar_conj ![0, 0, 0, 1] h g,
    hc, f4GroupIrrepChar_torus, f4TorusSO8, (f4GroupChars_on_torus 1 _).2.1]

/-- Full-group tensor-square character identity `χ₂₆² = 1 + χ₂₆ + χ₅₂ + χ₂₇₃ + χ₃₂₄` on `CompactF4`. -/
theorem f4GroupIrrepChar26_sq (g : CompactF4) :
    f4GroupIrrepChar ![0, 0, 0, 1] g ^ 2 =
      f4GroupIrrepChar ![0, 0, 0, 0] g + f4GroupIrrepChar ![0, 0, 0, 1] g +
      f4GroupIrrepChar ![1, 0, 0, 0] g + f4GroupIrrepChar ![0, 0, 1, 0] g +
      f4GroupIrrepChar ![0, 0, 0, 2] g := by
  obtain ⟨h, ψ, hc⟩ := compactF4_maximal_torus_conjugacy g
  rw [← f4GroupIrrepChar_conj ![0, 0, 0, 1] h g, ← f4GroupIrrepChar_conj ![0, 0, 0, 0] h g,
    ← f4GroupIrrepChar_conj ![1, 0, 0, 0] h g, ← f4GroupIrrepChar_conj ![0, 0, 1, 0] h g,
    ← f4GroupIrrepChar_conj ![0, 0, 0, 2] h g, hc]
  simp_rw [f4GroupIrrepChar_torus]
  have hring := f4_fundamental_chars_and_tensor_ring (f4SO8ToTorus ψ)
  rw [hring.1.1, hring.1.2.1, hring.1.2.2]; exact hring.2.2.1

/-- Concrete Haar-integral evaluations on `CompactF4`:
`∫ 1 = 1`, `∫ χ₂₆ = 0`, `∫ χ₅₂ = 0`, `∫ χ₂₆² = 1`, `∫ χ₅₂² = 1`, `∫ χ₂₆ χ₅₂ = 0`,
`∫ χ₂₆³ = 1` (Freudenthal cubic invariant `26 ⊗ 26 ⊃ 26`), and
`∫ χ₂₆⁴ = 5` (`1² + 1² + 1² + 1² + 1² = 5` from `26² = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`). -/
theorem compactF4_haar_concrete_benchmarks :
    (∫ _ : CompactF4, (1 : ℂ) ∂f4HaarMeasure = 1) ∧
    (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ∂f4HaarMeasure = 0) ∧
    (∫ g : CompactF4, f4GroupIrrepChar ![1, 0, 0, 0] g ∂f4HaarMeasure = 0) ∧
    (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 2 ∂f4HaarMeasure = 1) ∧
    (∫ g : CompactF4, f4GroupIrrepChar ![1, 0, 0, 0] g ^ 2 ∂f4HaarMeasure = 1) ∧
    (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g * f4GroupIrrepChar ![1, 0, 0, 0] g ∂f4HaarMeasure = 0) ∧
    (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 3 ∂f4HaarMeasure = 1) ∧
    (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 4 ∂f4HaarMeasure = 5) := by
  have hprod (lam mu : Fin 4 → ℕ) :
      ∫ g : CompactF4, f4GroupIrrepChar lam g * f4GroupIrrepChar mu g ∂f4HaarMeasure =
        if lam = mu then (1 : ℂ) else 0 := by
    have h := compactF4_haar_schur_orthogonality lam mu
    simp_rw [f4GroupIrrepChar_star] at h; exact h
  have hsq_int (lam : Fin 4 → ℕ) :
      ∫ g : CompactF4, f4GroupIrrepChar lam g ^ 2 ∂f4HaarMeasure = 1 := by
    simp_rw [sq]; rw [hprod lam lam, if_pos rfl]
  let S5 : Finset (Fin 4 → ℕ) :=
    {![0, 0, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 2]}
  have hsq_sum (g : CompactF4) :
      f4GroupIrrepChar ![0, 0, 0, 1] g ^ 2 = ∑ lam ∈ S5, f4GroupIrrepChar lam g := by
    rw [f4GroupIrrepChar26_sq g]
    rw [show S5 = insert ![0, 0, 0, 0] (insert ![0, 0, 0, 1] (insert ![1, 0, 0, 0] (insert ![0, 0, 1, 0] {![0, 0, 0, 2]}))) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hcube : ∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 3 ∂f4HaarMeasure = 1 := by
    have hfn : (fun g : CompactF4 => f4GroupIrrepChar ![0, 0, 0, 1] g ^ 3) =
        fun g => ∑ lam ∈ S5, f4GroupIrrepChar lam g * f4GroupIrrepChar ![0, 0, 0, 1] g := funext fun g => by
      rw [show f4GroupIrrepChar ![0, 0, 0, 1] g ^ 3 = f4GroupIrrepChar ![0, 0, 0, 1] g ^ 2 * f4GroupIrrepChar ![0, 0, 0, 1] g by ring,
        hsq_sum g, Finset.sum_mul]
    rw [hfn, integral_finsetSum S5 (f := fun lam g => f4GroupIrrepChar lam g * f4GroupIrrepChar ![0, 0, 0, 1] g)
      fun lam _ => ((continuous_f4GroupIrrepChar lam).mul (continuous_f4GroupIrrepChar ![0, 0, 0, 1])).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    simp_rw [hprod]
    rw [Finset.sum_ite_eq' S5 ![0, 0, 0, 1], if_pos (by decide)]
  have hfourth : ∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 4 ∂f4HaarMeasure = 5 := by
    have hfn : (fun g : CompactF4 => f4GroupIrrepChar ![0, 0, 0, 1] g ^ 4) =
        fun g => ∑ lam ∈ S5, ∑ mu ∈ S5, f4GroupIrrepChar lam g * f4GroupIrrepChar mu g := funext fun g => by
      rw [show f4GroupIrrepChar ![0, 0, 0, 1] g ^ 4 =
          f4GroupIrrepChar ![0, 0, 0, 1] g ^ 2 * f4GroupIrrepChar ![0, 0, 0, 1] g ^ 2 by ring,
        hsq_sum g, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hfn, integral_finsetSum S5 (f := fun lam g => ∑ mu ∈ S5, f4GroupIrrepChar lam g * f4GroupIrrepChar mu g)
      fun lam _ => (continuous_finsetSum S5 fun mu _ => (continuous_f4GroupIrrepChar lam).mul (continuous_f4GroupIrrepChar mu)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hinner (lam : Fin 4 → ℕ) :
        ∫ g : CompactF4, (∑ mu ∈ S5, f4GroupIrrepChar lam g * f4GroupIrrepChar mu g) ∂f4HaarMeasure =
          ∑ mu ∈ S5, if lam = mu then (1 : ℂ) else 0 := by
      rw [integral_finsetSum S5 (f := fun mu g => f4GroupIrrepChar lam g * f4GroupIrrepChar mu g)
        fun mu _ => ((continuous_f4GroupIrrepChar lam).mul (continuous_f4GroupIrrepChar mu)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun mu _ => hprod lam mu
    simp_rw [hinner]
    have h5 : (∑ lam ∈ S5, ∑ mu ∈ S5, if lam = mu then (1 : ℂ) else 0) = (S5.card : ℂ) := by
      have hi (lam : Fin 4 → ℕ) (hlam : lam ∈ S5) : (∑ mu ∈ S5, if lam = mu then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_ite_eq S5 lam, if_pos hlam]
      rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h5, show S5.card = 5 by decide]; norm_num
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by rw [compactF4_haar_integral_irrepChar, if_neg (by decide)],
    by rw [compactF4_haar_integral_irrepChar, if_neg (by decide)],
    hsq_int ![0, 0, 0, 1], hsq_int ![1, 0, 0, 0],
    by rw [hprod, if_neg (by decide)], hcube, hfourth⟩

/-- Concrete real Haar moments of the defining Jordan trace character `f4GroupChar26`:
`∫ χ₂₆ = 0`, `∫ χ₂₆² = 1`, `∫ χ₂₆³ = 1`, and `∫ χ₂₆⁴ = 5`. -/
theorem compactF4_haar_groupChar26_moments :
    (∫ g : CompactF4, f4GroupChar26 g ∂f4HaarMeasure = 0) ∧
    (∫ g : CompactF4, f4GroupChar26 g ^ 2 ∂f4HaarMeasure = 1) ∧
    (∫ g : CompactF4, f4GroupChar26 g ^ 3 ∂f4HaarMeasure = 1) ∧
    (∫ g : CompactF4, f4GroupChar26 g ^ 4 ∂f4HaarMeasure = 5) := by
  have hb := compactF4_haar_concrete_benchmarks
  have hof (k : ℕ) (z : ℝ) (h : ∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ k ∂f4HaarMeasure = (z : ℂ)) :
      ∫ g : CompactF4, f4GroupChar26 g ^ k ∂f4HaarMeasure = z := by
    apply Complex.ofReal_injective
    have hint : Integrable (fun g : CompactF4 => f4GroupChar26 g ^ k) f4HaarMeasure :=
      ((f4GroupChars_continuous_and_conj 1).1.1.pow k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change Complex.ofRealCLM (∫ g : CompactF4, f4GroupChar26 g ^ k ∂f4HaarMeasure) = (z : ℂ)
    rw [← Complex.ofRealCLM.integral_comp_comm hint]
    change ∫ g : CompactF4, ((f4GroupChar26 g ^ k : ℝ) : ℂ) ∂f4HaarMeasure = (z : ℂ)
    simp_rw [Complex.ofReal_pow, f4GroupChar26_eq_irrepChar]
    exact h
  exact ⟨by simpa using hof 1 0 (by simpa using hb.2.1), hof 2 1 (by simpa using hb.2.2.2.1),
    hof 3 1 (by simpa using hb.2.2.2.2.2.2.1), hof 4 5 (by simpa using hb.2.2.2.2.2.2.2)⟩

/-- **Master Theorem for Compact Exceptional `F₄`:** bundles full-group maximal-torus conjugacy,
concrete `1152`-element Weyl group realization inside `N_{F₄}(T⁴)`, all-weight continuous unitary
representations `f4GroupIrrep lam` matching `f4WeylChar lam` and exact Weyl dimensions, uniqueness of
Mathlib's Haar probability measure, the **unconditional Mathlib Haar–Weyl integration theorem**
(real and complex), **all-weight Mathlib Haar–Schur character orthogonality**, and concrete Haar
moment benchmarks (`1, 0, 0, 1, 1, 0, 1, 5`). -/
theorem compact_f4_haar_weyl_integration_master :
    (∀ g : CompactF4, ∃ (h : CompactF4) (ψ : Fin 4 → ℝ), h * g * h⁻¹ = f4TorusSO8 ψ) ∧
    (∀ w : F4Weyl, ∃ n : CompactF4, ∀ θ : Fin 4 → ℝ, n * f4Torus θ * n⁻¹ = f4Torus (f4TorusAngleAct w θ)) ∧
    (∀ (lam : Fin 4 → ℕ) (θ : Fin 4 → ℝ), f4GroupIrrepChar lam (f4Torus θ) = f4WeylChar lam θ) ∧
    (Module.finrank ℂ (f4IrrepSpace ![0, 0, 0, 0]) = 1 ∧ Module.finrank ℂ (f4IrrepSpace ![0, 0, 0, 1]) = 26 ∧
      Module.finrank ℂ (f4IrrepSpace ![1, 0, 0, 0]) = 52 ∧ Module.finrank ℂ (f4IrrepSpace ![0, 0, 1, 0]) = 273 ∧
      Module.finrank ℂ (f4IrrepSpace ![0, 0, 0, 2]) = 324 ∧ Module.finrank ℂ (f4IrrepSpace ![0, 1, 0, 0]) = 1274) ∧
    (∀ μ : Measure CompactF4, [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = f4HaarMeasure) ∧
    (∀ (f : CompactF4 → ℝ), Continuous f → (∀ h g : CompactF4, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactF4, f g ∂f4HaarMeasure = (f4WeylIntegral (fun g => (f g : ℂ))).re) ∧
    (∀ (f : CompactF4 → ℂ), Continuous f → (∀ h g : CompactF4, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactF4, f g ∂f4HaarMeasure = f4WeylIntegral f) ∧
    (∀ lam mu : Fin 4 → ℕ,
      ∫ g : CompactF4, star (f4GroupIrrepChar lam g) * f4GroupIrrepChar mu g ∂f4HaarMeasure =
        if lam = mu then (1 : ℂ) else 0) ∧
    ((∫ _ : CompactF4, (1 : ℂ) ∂f4HaarMeasure = 1) ∧
      (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ∂f4HaarMeasure = 0) ∧
      (∫ g : CompactF4, f4GroupIrrepChar ![1, 0, 0, 0] g ∂f4HaarMeasure = 0) ∧
      (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 2 ∂f4HaarMeasure = 1) ∧
      (∫ g : CompactF4, f4GroupIrrepChar ![1, 0, 0, 0] g ^ 2 ∂f4HaarMeasure = 1) ∧
      (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g * f4GroupIrrepChar ![1, 0, 0, 0] g ∂f4HaarMeasure = 0) ∧
      (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 3 ∂f4HaarMeasure = 1) ∧
      (∫ g : CompactF4, f4GroupIrrepChar ![0, 0, 0, 1] g ^ 4 ∂f4HaarMeasure = 5)) :=
  ⟨compactF4_maximal_torus_conjugacy, f4Torus_weyl_conj, f4GroupIrrepChar_f4Torus,
   f4IrrepSpace_fundamental_dims, fun μ _ _ => f4HaarMeasure_unique μ,
   compactF4_haar_weyl_integration_real, compactF4_haar_weyl_integration,
   compactF4_haar_schur_orthogonality, compactF4_haar_concrete_benchmarks⟩

end
end EverythingIsALie.CompactLie.F4Haar
