/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.Sp2ConjugacyAndDensity
import EverythingIsALie.CompactLie.Classical.Sp2HaarSchur

/-!
# Haar-Measure Weyl Integration and Schur Character Orthogonality for Compact `Sp(2) = Spin(5)`

Combines maximal-torus conjugacy, Stone–Weierstrass character density, and Haar-measure Schur
vanishing on `CompactSp 2` to prove:
1. Exact agreement `sp2ClassChar_eq_irrep_char` between the polynomial class character
   `sp2ClassChar a b` and the irreducible group representation character
   `U ↦ Tr(sp2GroupIrrep a b U)` across all of `CompactSp 2`.
2. Linearity, normalization, character evaluation, and exact sup-norm bounds for the 2D `Sp(2)`
   Weyl torus integral `sp2WeylIntegral`.
3. **Haar-Measure Weyl Integration Formula for `CompactSp 2 = Spin(5)`:**
   `∫ U, f U ∂sp2HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂))`.
4. **Haar-Measure Schur Character Orthogonality for `CompactSp 2 = Spin(5)`** (both for
   `sp2ClassChar` and for `sp2GroupIrrep`), plus concrete Haar integral checks on `1`,
   `Tr(U)` (`4`), and `sp2VecChar` (`5`).
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators
open MeasureTheory
noncomputable section

/-! ### 1. The 2D `Sp(2)` Weyl Torus Integral Functional -/

/-- Normalized 2D Weyl torus integral on `T² = [0, 2π]²` for `Sp(2) ≅ Spin(5)`:
`(1 / (8 (2π)²)) ∫₀^{2π} ∫₀^{2π} g(θ₁, θ₂) |Δ_{C₂}(θ₁, θ₂)|² dθ₂ dθ₁`. -/
def sp2WeylIntegral (g : ℝ → ℝ → ℂ) : ℂ :=
  ((1 : ℂ) / (8 * (2 * Real.pi : ℂ) ^ 2)) *
    ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
      g θ₁ θ₂ * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)

private lemma continuous_sp2WeylDenom : Continuous (fun p : ℝ × ℝ => sp2WeylDenom p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => sp2WeylDenom p.1 p.2) = fun p =>
      ((-8 * Real.sin p.1 * Real.sin p.2 * (Real.cos p.1 - Real.cos p.2) : ℝ) : ℂ) :=
    funext fun p => (sp2WeylDenom_eq_trig p.1 p.2).1
  rw [heq]; fun_prop

private lemma continuous_sp2WeylWeightReal :
    Continuous (fun p : ℝ × ℝ => ‖sp2WeylDenom p.1 p.2‖ ^ 2) :=
  (continuous_norm.comp continuous_sp2WeylDenom).pow 2

private lemma continuous_sp2WeylWeight :
    Continuous (fun p : ℝ × ℝ => ((‖sp2WeylDenom p.1 p.2‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_sp2WeylWeightReal

private lemma sp2WeylIntegral_eq_inner_zero (g : ℝ → ℝ → ℂ) :
    sp2WeylIntegral g = sp2WeylInner g 0 0 := by
  have h00 (θ₁ θ₂ : ℝ) : sp2Char 0 0 θ₁ θ₂ = 1 := by
    rw [← sp2ClassChar_torus]; simp only [sp2ClassChar]; rw [sp2CharPoly]
  unfold sp2WeylIntegral sp2WeylInner
  simp_rw [h00, star_one, mul_one]

/-- The 2D Weyl torus integral of `sp2Char a b` equals `1` if `(a, b) = (0, 0)` and `0` otherwise. -/
theorem sp2WeylIntegral_char (a b : ℕ) :
    sp2WeylIntegral (sp2Char a b) = if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
  rw [sp2WeylIntegral_eq_inner_zero, sp2_weyl_character_orthogonality]

/-- Normalization of the 2D `Sp(2)` Weyl torus integral: `sp2WeylIntegral 1 = 1`. -/
theorem sp2WeylIntegral_one : sp2WeylIntegral (fun _ _ => 1) = 1 := by
  have h1 : (fun θ₁ θ₂ : ℝ => (1 : ℂ)) = sp2Char 0 0 := funext fun θ₁ => funext fun θ₂ => by
    rw [← sp2ClassChar_torus]; simp only [sp2ClassChar]; rw [sp2CharPoly]
  rw [h1, sp2WeylIntegral_char]; simp

private lemma integral_sp2WeylWeightReal :
    ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
      ‖sp2WeylDenom θ₁ θ₂‖ ^ 2 = 8 * (2 * Real.pi) ^ 2 := by
  have h1 := sp2WeylIntegral_one
  unfold sp2WeylIntegral at h1
  simp only [one_mul, intervalIntegral.integral_ofReal] at h1
  have hne : (8 * (2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => (8 * (2 * Real.pi : ℂ) ^ 2) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul, mul_one] at hmul
  exact Complex.ofReal_injective (by exact_mod_cast hmul)

theorem sp2WeylIntegral_zero : sp2WeylIntegral (fun _ _ => 0) = 0 := by simp [sp2WeylIntegral]

theorem sp2WeylIntegral_const_mul (c : ℂ) (g : ℝ → ℝ → ℂ) :
    sp2WeylIntegral (fun θ₁ θ₂ => c * g θ₁ θ₂) = c * sp2WeylIntegral g := by
  unfold sp2WeylIntegral; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

theorem sp2WeylIntegral_add {g₁ g₂ : ℝ → ℝ → ℂ}
    (h₁ : Continuous fun p : ℝ × ℝ => g₁ p.1 p.2) (h₂ : Continuous fun p : ℝ × ℝ => g₂ p.1 p.2) :
    sp2WeylIntegral (fun θ₁ θ₂ => g₁ θ₁ θ₂ + g₂ θ₁ θ₂) = sp2WeylIntegral g₁ + sp2WeylIntegral g₂ := by
  unfold sp2WeylIntegral
  let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g₁ θ₁ θ₂ * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  let G : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g₂ θ₁ θ₂ * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  have hF : Continuous (Function.uncurry F) := h₁.mul continuous_sp2WeylWeight
  have hG : Continuous (Function.uncurry G) := h₂.mul continuous_sp2WeylWeight
  have hinner (θ₁ : ℝ) :
      ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), (g₁ θ₁ θ₂ + g₂ θ₁ θ₂) * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
        (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂) + (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂) := by
    rw [show (fun θ₂ : ℝ => (g₁ θ₁ θ₂ + g₂ θ₁ θ₂) * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)) =
      fun θ₂ => F θ₁ θ₂ + G θ₁ θ₂ from funext fun _ => add_mul _ _ _]
    exact intervalIntegral.integral_add ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _),
    mul_add]

theorem sp2WeylIntegral_sub {g₁ g₂ : ℝ → ℝ → ℂ}
    (h₁ : Continuous fun p : ℝ × ℝ => g₁ p.1 p.2) (h₂ : Continuous fun p : ℝ × ℝ => g₂ p.1 p.2) :
    sp2WeylIntegral (fun θ₁ θ₂ => g₁ θ₁ θ₂ - g₂ θ₁ θ₂) = sp2WeylIntegral g₁ - sp2WeylIntegral g₂ := by
  rw [show (fun θ₁ θ₂ => g₁ θ₁ θ₂ - g₂ θ₁ θ₂) = fun θ₁ θ₂ => g₁ θ₁ θ₂ + (-1 : ℂ) * g₂ θ₁ θ₂ from
      funext fun _ => funext fun _ => by ring,
    sp2WeylIntegral_add (g₂ := fun θ₁ θ₂ => (-1 : ℂ) * g₂ θ₁ θ₂) h₁ (continuous_const.mul h₂),
    sp2WeylIntegral_const_mul]; ring

theorem sp2WeylIntegral_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ → ℂ)
    (hg : ∀ i ∈ S, Continuous fun p : ℝ × ℝ => g i p.1 p.2) :
    sp2WeylIntegral (fun θ₁ θ₂ => ∑ i ∈ S, g i θ₁ θ₂) = ∑ i ∈ S, sp2WeylIntegral (g i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [sp2WeylIntegral_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [sp2WeylIntegral_add (hg a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem norm_sp2WeylIntegral_le {g : ℝ → ℝ → ℂ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) {C : ℝ}
    (hbound : ∀ θ₁ θ₂ : ℝ, ‖g θ₁ θ₂‖ ≤ C) : ‖sp2WeylIntegral g‖ ≤ C := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hden_pos : (0 : ℝ) < 8 * (2 * Real.pi) ^ 2 := by positivity
  let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g θ₁ θ₂ * ((‖sp2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  have hF : Continuous (Function.uncurry F) := hg.mul continuous_sp2WeylWeight
  have hW : Continuous (Function.uncurry fun θ₁ θ₂ : ℝ => C * ‖sp2WeylDenom θ₁ θ₂‖ ^ 2) :=
    continuous_const.mul continuous_sp2WeylWeightReal
  have hinner (θ₁ : ℝ) : ‖∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ ≤
      ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), C * ‖sp2WeylDenom θ₁ θ₂‖ ^ 2 :=
    (intervalIntegral.norm_integral_le_integral_norm h2pi).trans <|
      intervalIntegral.integral_mono_on h2pi
        ((continuous_norm.comp (hF.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        ((hW.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun θ₂ _ => by
          simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hbound θ₁ θ₂) (sq_nonneg _)
  have houter : ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ ≤
      C * (8 * (2 * Real.pi) ^ 2) := by
    calc ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖
        ≤ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ‖∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ :=
          intervalIntegral.norm_integral_le_integral_norm h2pi
      _ ≤ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), C * ‖sp2WeylDenom θ₁ θ₂‖ ^ 2 :=
          intervalIntegral.integral_mono_on h2pi
            ((continuous_norm.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hF (0 : ℝ) (2 * Real.pi))).intervalIntegrable _ _)
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hW (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _) fun θ₁ _ => hinner θ₁
      _ = C * (8 * (2 * Real.pi) ^ 2) := by simp_rw [intervalIntegral.integral_const_mul, integral_sp2WeylWeightReal]
  have hnorm_coeff : ‖(1 : ℂ) / (8 * (2 * Real.pi : ℂ) ^ 2)‖ = (8 * (2 * Real.pi) ^ 2)⁻¹ := by
    rw [show (8 * (2 * Real.pi : ℂ) ^ 2) = ((8 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  calc ‖sp2WeylIntegral g‖
      = (8 * (2 * Real.pi) ^ 2)⁻¹ * ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ := by
        rw [sp2WeylIntegral, norm_mul, hnorm_coeff]
    _ ≤ (8 * (2 * Real.pi) ^ 2)⁻¹ * (C * (8 * (2 * Real.pi) ^ 2)) :=
        mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-! ### 2. `CompactSp 2 = Spin(5)` Haar-Measure Weyl Integration and Schur Orthogonality -/

/-- Full-group agreement between the polynomial class character `sp2ClassChar a b` and the
irreducible representation character `U ↦ Tr(sp2GroupIrrep a b U)` across all of `CompactSp 2`. -/
theorem sp2ClassChar_eq_irrep_char (a b : ℕ) (U : CompactSp 2) :
    sp2ClassChar a b U = LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b U) := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := sp2_exists_conj_torus U
  have htr_conj : LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b (V * U * V⁻¹)) =
      LinearMap.trace ℂ (sp2GroupIrrepSpace a b) (sp2GroupIrrep a b U) := by
    rw [map_mul (sp2GroupIrrep a b), map_mul (sp2GroupIrrep a b), LinearMap.trace_mul_cycle,
      ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [← sp2ClassChar_conj a b V U, ← htr_conj, hV, sp2ClassChar_torus, sp2GroupIrrep_torus_char]

/-- Exact Haar-measure average of every irreducible class character `sp2ClassChar a b`. -/
theorem sp2_haar_integral_classChar (a b : ℕ) :
    ∫ U : CompactSp 2, sp2ClassChar a b U ∂sp2HaarMeasure =
      if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
  simp_rw [sp2ClassChar_eq_irrep_char]
  exact sp2_haar_integral_irrep_char a b sp2HaarMeasure

/-- Exact equality of the Haar integral and 2D torus Weyl integral on every `sp2ClassChar a b`. -/
theorem sp2_haar_eq_weyl_on_classChar (a b : ℕ) :
    ∫ U : CompactSp 2, sp2ClassChar a b U ∂sp2HaarMeasure =
      sp2WeylIntegral (fun θ₁ θ₂ => sp2ClassChar a b (sp2Torus θ₁ θ₂)) := by
  simp_rw [sp2ClassChar_torus, sp2_haar_integral_classChar, sp2WeylIntegral_char]

/-- **Haar-Measure Weyl Integration Formula for Compact `Sp(2) = Spin(5)`:**
for every continuous class function `f : CompactSp 2 → ℂ`,
`∫ U, f U ∂sp2HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂))`. -/
theorem compactSp2_haar_weyl_integration (f : CompactSp 2 → ℂ) (hcont : Continuous f)
    (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ U : CompactSp 2, f U ∂sp2HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂)) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  rw [zero_add]
  obtain ⟨S, c, happrox⟩ := sp2_class_function_uniform_approx_by_chars f hcont hclass (half_pos hε)
  let h : CompactSp 2 → ℂ := fun U => ∑ p ∈ S, c p * sp2ClassChar p.1 p.2 U
  have hterm_cont : ∀ p ∈ S, Continuous (fun U : CompactSp 2 => c p * sp2ClassChar p.1 p.2 U) :=
    fun p _ => continuous_const.mul (continuous_sp2ClassChar p.1 p.2)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_int : Integrable f sp2HaarMeasure := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable h sp2HaarMeasure := hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_eq : ∫ U : CompactSp 2, h U ∂sp2HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => h (sp2Torus θ₁ θ₂)) := by
    rw [integral_finsetSum S fun p hp => (hterm_cont p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      sp2WeylIntegral_finset_sum S (fun p θ₁ θ₂ => c p * sp2ClassChar p.1 p.2 (sp2Torus θ₁ θ₂))
        (fun p hp => (hterm_cont p hp).comp continuous_sp2Torus)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [integral_const_mul, sp2WeylIntegral_const_mul, sp2_haar_eq_weyl_on_classChar]
  have hdiff : (∫ U : CompactSp 2, f U ∂sp2HaarMeasure) - sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂)) =
      (∫ U : CompactSp 2, (f U - h U) ∂sp2HaarMeasure) -
        sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂) - h (sp2Torus θ₁ θ₂)) := by
    rw [integral_sub hf_int hh_int,
      sp2WeylIntegral_sub (hcont.comp continuous_sp2Torus) (hh_cont.comp continuous_sp2Torus), h_eq]; ring
  rw [hdiff]
  have hH_le : ‖∫ U : CompactSp 2, (f U - h U) ∂sp2HaarMeasure‖ ≤ ε / 2 := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := sp2HaarMeasure)
      (Filter.Eventually.of_forall fun U => (happrox U).le)
  calc ‖(∫ U : CompactSp 2, (f U - h U) ∂sp2HaarMeasure) -
          sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂) - h (sp2Torus θ₁ θ₂))‖
      ≤ ‖∫ U : CompactSp 2, (f U - h U) ∂sp2HaarMeasure‖ +
          ‖sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂) - h (sp2Torus θ₁ θ₂))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le
        (norm_sp2WeylIntegral_le ((hcont.sub hh_cont).comp continuous_sp2Torus)
          fun θ₁ θ₂ => (happrox (sp2Torus θ₁ θ₂)).le)
    _ = ε := add_halves ε

/-- **Haar-Measure Schur Character Orthogonality for Compact `Sp(2)` (class characters).** -/
theorem compactSp2_haar_schur_orthogonality (a₁ b₁ a₂ b₂ : ℕ) :
    ∫ U : CompactSp 2, star (sp2ClassChar a₁ b₁ U) * sp2ClassChar a₂ b₂ U ∂sp2HaarMeasure =
      if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0 := by
  rw [compactSp2_haar_weyl_integration
    (fun U => star (sp2ClassChar a₁ b₁ U) * sp2ClassChar a₂ b₂ U)
    ((continuous_star.comp (continuous_sp2ClassChar a₁ b₁)).mul (continuous_sp2ClassChar a₂ b₂))
    (fun g h => by rw [sp2ClassChar_conj, sp2ClassChar_conj])]
  have hcomm : sp2WeylIntegral (fun θ₁ θ₂ => star (sp2ClassChar a₁ b₁ (sp2Torus θ₁ θ₂)) * sp2ClassChar a₂ b₂ (sp2Torus θ₁ θ₂)) =
      sp2WeylInner (sp2Char a₂ b₂) a₁ b₁ := by
    unfold sp2WeylIntegral sp2WeylInner
    simp_rw [sp2ClassChar_torus, mul_comm (star (sp2Char a₁ b₁ _ _))]
  rw [hcomm, sp2_weyl_character_orthogonality]; by_cases h : a₁ = a₂ ∧ b₁ = b₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(a₂ = a₁ ∧ b₂ = b₁) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
    simp [h, h']

/-- **Haar-Measure Schur Character Orthogonality for Compact `Sp(2)` (irreducible group reps).** -/
theorem compactSp2_haar_irrep_char_orthogonality (a₁ b₁ a₂ b₂ : ℕ) :
    ∫ U : CompactSp 2,
      star (LinearMap.trace ℂ (sp2GroupIrrepSpace a₁ b₁) (sp2GroupIrrep a₁ b₁ U)) *
      LinearMap.trace ℂ (sp2GroupIrrepSpace a₂ b₂) (sp2GroupIrrep a₂ b₂ U) ∂sp2HaarMeasure =
      if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0 := by
  simp_rw [← sp2ClassChar_eq_irrep_char]
  exact compactSp2_haar_schur_orthogonality a₁ b₁ a₂ b₂

theorem sp2ClassChar_10_eq (U : CompactSp 2) : sp2ClassChar 1 0 U = Matrix.trace U.1.1 := by
  simp only [sp2ClassChar]; rw [sp2CharPoly]; rw [sp2CharPoly]; simp [sp2FundChar]

theorem sp2ClassChar_01_eq (U : CompactSp 2) : sp2ClassChar 0 1 U = sp2VecChar U := by
  simp only [sp2ClassChar]; rw [sp2CharPoly]; rw [sp2CharPoly]; simp

/-- Concrete `Sp(2)` Haar integral checks on `1`, `Tr(U)` (`4`), and `sp2VecChar` (`5`). -/
theorem compactSp2_haar_concrete_sanity :
    (∫ _ : CompactSp 2, (1 : ℂ) ∂sp2HaarMeasure = 1) ∧
    (∫ U : CompactSp 2, Matrix.trace U.1.1 ∂sp2HaarMeasure = 0) ∧
    (∫ U : CompactSp 2, ((‖Matrix.trace U.1.1‖ ^ 2 : ℝ) : ℂ) ∂sp2HaarMeasure = 1) ∧
    (∫ U : CompactSp 2, sp2VecChar U ∂sp2HaarMeasure = 0) ∧
    (∫ U : CompactSp 2, ((‖sp2VecChar U‖ ^ 2 : ℝ) : ℂ) ∂sp2HaarMeasure = 1) := by
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by simpa [sp2ClassChar_10_eq] using sp2_haar_integral_classChar 1 0,
    by simp_rw [hnorm_sq, ← sp2ClassChar_10_eq]; simpa using compactSp2_haar_schur_orthogonality 1 0 1 0,
    by simpa [sp2ClassChar_01_eq] using sp2_haar_integral_classChar 0 1,
    by simp_rw [hnorm_sq, ← sp2ClassChar_01_eq]; simpa using compactSp2_haar_schur_orthogonality 0 1 0 1⟩

/-- Master summary theorem for `CompactSp 2 = Spin(5)` Haar-measure Weyl integration,
Schur character orthogonality, and concrete matrix-trace sanity checks. -/
theorem compact_sp2_haar_weyl_integration_master :
    (∀ μ : Measure (CompactSp 2), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = sp2HaarMeasure) ∧
    (∀ (f : CompactSp 2 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ U : CompactSp 2, f U ∂sp2HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂))) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ,
      ∫ U : CompactSp 2, star (sp2ClassChar a₁ b₁ U) * sp2ClassChar a₂ b₂ U ∂sp2HaarMeasure =
        if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ,
      ∫ U : CompactSp 2,
        star (LinearMap.trace ℂ (sp2GroupIrrepSpace a₁ b₁) (sp2GroupIrrep a₁ b₁ U)) *
        LinearMap.trace ℂ (sp2GroupIrrepSpace a₂ b₂) (sp2GroupIrrep a₂ b₂ U) ∂sp2HaarMeasure =
        if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) ∧
    ((∫ _ : CompactSp 2, (1 : ℂ) ∂sp2HaarMeasure = 1) ∧
      (∫ U : CompactSp 2, Matrix.trace U.1.1 ∂sp2HaarMeasure = 0) ∧
      (∫ U : CompactSp 2, ((‖Matrix.trace U.1.1‖ ^ 2 : ℝ) : ℂ) ∂sp2HaarMeasure = 1) ∧
      (∫ U : CompactSp 2, sp2VecChar U ∂sp2HaarMeasure = 0) ∧
      (∫ U : CompactSp 2, ((‖sp2VecChar U‖ ^ 2 : ℝ) : ℂ) ∂sp2HaarMeasure = 1)) :=
  ⟨fun μ _ _ => sp2HaarMeasure_unique μ, compactSp2_haar_weyl_integration,
   compactSp2_haar_schur_orthogonality, compactSp2_haar_irrep_char_orthogonality,
   compactSp2_haar_concrete_sanity⟩

end
end EverythingIsALie.CompactLie