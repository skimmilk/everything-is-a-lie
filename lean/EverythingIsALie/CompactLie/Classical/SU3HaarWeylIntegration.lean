/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU3ConjugacyAndDensity
import EverythingIsALie.CompactLie.Classical.SU3HaarSchur

/-!
# Genuine Haar-Measure Weyl Integration Formula and Schur Character Orthogonality for Compact `SU(3)`

Combines maximal-torus conjugacy, Stone–Weierstrass uniform character density, and Haar-measure
character averaging on `CompactSU 3` to prove:
1. Linearity, normalization, character evaluation, and exact sup-norm bounds for `su3WeylIntegral`.
2. **Genuine Haar-Measure Weyl Integration Formula for Compact `SU(3)`:**
   `∫ U, f U ∂μ = (1 / (6 (2π)²)) ∫₀^{2π} ∫₀^{2π} f(su3Torus θ₁ θ₂) |Δ(θ₁, θ₂)|² dθ₂ dθ₁`.
3. **Genuine Haar-Measure Schur Character Orthogonality for Compact `SU(3)`:**
   `∫ U, χ_{p₁,q₁}(U) conj(χ_{p₂,q₂}(U)) ∂μ = δ_{(p₁,q₁),(p₂,q₂)}`.
4. Exact Haar-measure QCD tensor-product multiplicity identities on `CompactSU 3`
   (`3 ⊗ 3̄ = 8 ⊕ 1`, `3 ⊗ 3 = 6 ⊕ 3̄`, `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`,
   `8 ⊗ 8 = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1`, and `∫ |χ_{1,1}|² ∂μ = 1`).
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators
open MeasureTheory
noncomputable section

/-! ### 1. Continuity on `T²` and the 2D Weyl Torus Integral Functional -/

private lemma continuous_su3TorusDiag' (i : Fin 3) :
    Continuous (fun t : ℝ × ℝ => su3TorusDiag t.1 t.2 i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  · exact Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)).mul continuous_const).neg)

/-- The maximal torus parameterization `(θ₁, θ₂) ↦ su3Torus θ₁ θ₂` is jointly continuous. -/
theorem continuous_su3Torus : Continuous (fun t : ℝ × ℝ => su3Torus t.1 t.2) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
    by_cases hij : i = j
    · subst hij; simpa [su3Torus, Matrix.diagonal] using continuous_su3TorusDiag' i
    · simpa [su3Torus, Matrix.diagonal, hij] using (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℂ))) _

private lemma continuous_su3WeylWeightReal : Continuous (fun t : ℝ × ℝ => ‖su3WeylDenom t.1 t.2‖ ^ 2) :=
  (continuous_norm.comp ((((continuous_su3TorusDiag' 0).sub (continuous_su3TorusDiag' 1)).mul
    ((continuous_su3TorusDiag' 0).sub (continuous_su3TorusDiag' 2))).mul
    ((continuous_su3TorusDiag' 1).sub (continuous_su3TorusDiag' 2)))).pow 2

private lemma continuous_su3WeylWeight : Continuous (fun t : ℝ × ℝ => ((‖su3WeylDenom t.1 t.2‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_su3WeylWeightReal

/-- Normalized 2D Weyl torus integral functional on `CompactSU 3`:
`(1 / (|S₃| · (2π)²)) ∫₀^{2π} ∫₀^{2π} f(su3Torus θ₁ θ₂) |Δ(θ₁, θ₂)|² dθ₂ dθ₁`. -/
def su3WeylIntegral (f : CompactSU 3 → ℂ) : ℂ :=
  ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) *
    ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
      f (su3Torus θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)

/-- The Weyl torus integral of `χ_{p,q}` equals `1` if `(p, q) = (0, 0)` and `0` otherwise. -/
theorem su3WeylIntegral_char (p q : ℕ) :
    su3WeylIntegral (fun U => groupChar (su3GroupHarmonicRep p q) U) =
      if p = 0 ∧ q = 0 then 1 else 0 := by
  simpa [su3WeylIntegral, su3_char_triv] using su3_weyl_character_orthogonality p q 0 0

/-- Normalization of the Weyl torus integral: `su3WeylIntegral 1 = 1`. -/
theorem su3WeylIntegral_one : su3WeylIntegral (fun _ => 1) = 1 := by
  have h1 : (fun U : CompactSU 3 => (1 : ℂ)) = fun U => groupChar (su3GroupHarmonicRep 0 0) U :=
    funext fun U => (su3_char_triv_group U).symm
  rw [h1, su3WeylIntegral_char]; simp

private lemma integral_su3WeylWeightReal :
    ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
      ‖su3WeylDenom θ₁ θ₂‖ ^ 2 = 6 * (2 * Real.pi) ^ 2 := by
  have h1 := su3WeylIntegral_one
  unfold su3WeylIntegral at h1
  simp only [one_mul, intervalIntegral.integral_ofReal] at h1
  have hne : (6 * (2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => (6 * (2 * Real.pi : ℂ) ^ 2) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul, mul_one] at hmul
  exact Complex.ofReal_injective (by exact_mod_cast hmul)

/-- `su3WeylIntegral` vanishes on `0`. -/
theorem su3WeylIntegral_zero : su3WeylIntegral (fun _ => 0) = 0 := by simp [su3WeylIntegral]

/-- `su3WeylIntegral` commutes with scalar multiplication. -/
theorem su3WeylIntegral_const_mul (c : ℂ) (f : CompactSU 3 → ℂ) :
    su3WeylIntegral (fun U => c * f U) = c * su3WeylIntegral f := by
  unfold su3WeylIntegral; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

/-- `su3WeylIntegral` is additive on continuous functions. -/
theorem su3WeylIntegral_add {f g : CompactSU 3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    su3WeylIntegral (fun U => f U + g U) = su3WeylIntegral f + su3WeylIntegral g := by
  unfold su3WeylIntegral
  let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ => f (su3Torus θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  let G : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g (su3Torus θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  have hF : Continuous (Function.uncurry F) := (hf.comp continuous_su3Torus).mul continuous_su3WeylWeight
  have hG : Continuous (Function.uncurry G) := (hg.comp continuous_su3Torus).mul continuous_su3WeylWeight
  have hinner (θ₁ : ℝ) :
      ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), (f (su3Torus θ₁ θ₂) + g (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) =
        (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂) + (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂) := by
    rw [show (fun θ₂ : ℝ => (f (su3Torus θ₁ θ₂) + g (su3Torus θ₁ θ₂)) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)) =
      fun θ₂ => F θ₁ θ₂ + G θ₁ θ₂ from funext fun _ => add_mul _ _ _]
    exact intervalIntegral.integral_add ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _),
    mul_add]

/-- `su3WeylIntegral` preserves differences of continuous functions. -/
theorem su3WeylIntegral_sub {f g : CompactSU 3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    su3WeylIntegral (fun U => f U - g U) = su3WeylIntegral f - su3WeylIntegral g := by
  rw [show (fun U => f U - g U) = fun U => f U + (-1 : ℂ) * g U from funext fun _ => by ring,
    su3WeylIntegral_add (g := fun U => (-1 : ℂ) * g U) hf (continuous_const.mul hg),
    su3WeylIntegral_const_mul]; ring

/-- `su3WeylIntegral` commutes with finite sums of continuous functions. -/
theorem su3WeylIntegral_finset_sum {ι : Type*} (S : Finset ι) (f : ι → CompactSU 3 → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    su3WeylIntegral (fun U => ∑ i ∈ S, f i U) = ∑ i ∈ S, su3WeylIntegral (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [su3WeylIntegral_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [su3WeylIntegral_add (hf a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Exact sup-norm bound for `su3WeylIntegral`: if `g` is continuous and `∀ U, ‖g U‖ ≤ C`,
then `‖su3WeylIntegral g‖ ≤ C`. -/
theorem norm_su3WeylIntegral_le {g : CompactSU 3 → ℂ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ U : CompactSU 3, ‖g U‖ ≤ C) : ‖su3WeylIntegral g‖ ≤ C := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hden_pos : (0 : ℝ) < 6 * (2 * Real.pi) ^ 2 := by positivity
  let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g (su3Torus θ₁ θ₂) * ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  have hF : Continuous (Function.uncurry F) := (hg.comp continuous_su3Torus).mul continuous_su3WeylWeight
  have hW : Continuous (Function.uncurry fun θ₁ θ₂ : ℝ => C * ‖su3WeylDenom θ₁ θ₂‖ ^ 2) :=
    continuous_const.mul continuous_su3WeylWeightReal
  have hinner (θ₁ : ℝ) : ‖∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ ≤
      ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), C * ‖su3WeylDenom θ₁ θ₂‖ ^ 2 :=
    (intervalIntegral.norm_integral_le_integral_norm h2pi).trans <|
      intervalIntegral.integral_mono_on h2pi
        ((continuous_norm.comp (hF.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        ((hW.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun θ₂ _ => by
          simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hbound (su3Torus θ₁ θ₂)) (sq_nonneg _)
  have houter : ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ ≤
      C * (6 * (2 * Real.pi) ^ 2) := by
    calc ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖
        ≤ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ‖∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ :=
          intervalIntegral.norm_integral_le_integral_norm h2pi
      _ ≤ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), C * ‖su3WeylDenom θ₁ θ₂‖ ^ 2 :=
          intervalIntegral.integral_mono_on h2pi
            ((continuous_norm.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hF (0 : ℝ) (2 * Real.pi))).intervalIntegrable _ _)
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              hW (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _) fun θ₁ _ => hinner θ₁
      _ = C * (6 * (2 * Real.pi) ^ 2) := by simp_rw [intervalIntegral.integral_const_mul, integral_su3WeylWeightReal]
  have hnorm_coeff : ‖(1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)‖ = (6 * (2 * Real.pi) ^ 2)⁻¹ := by
    rw [show (6 * (2 * Real.pi : ℂ) ^ 2) = ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  calc ‖su3WeylIntegral g‖
      = (6 * (2 * Real.pi) ^ 2)⁻¹ * ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ := by
        rw [su3WeylIntegral, norm_mul, hnorm_coeff]
    _ ≤ (6 * (2 * Real.pi) ^ 2)⁻¹ * (C * (6 * (2 * Real.pi) ^ 2)) :=
        mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-- Exact sup-norm bound for a probability integral on `CompactSU 3`. -/
theorem norm_haar_integral_le (μ : Measure (CompactSU 3)) [IsProbabilityMeasure μ]
    {g : CompactSU 3 → ℂ} {C : ℝ} (hbound : ∀ U : CompactSU 3, ‖g U‖ ≤ C) :
    ‖∫ U : CompactSU 3, g U ∂μ‖ ≤ C := by
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hbound)

/-! ### 2. Genuine Rank-2 Simple `SU(3)` Haar-Measure Weyl Integration Formula -/

/-- **Genuine Haar-Measure Weyl Integration Formula for Compact `SU(3)`:**
for every normalized Haar probability measure `μ` on `CompactSU 3` and every continuous class
function `f : CompactSU 3 → ℂ`,
`∫ U, f U ∂μ = (1 / (6 (2π)²)) ∫₀^{2π} ∫₀^{2π} f(su3Torus θ₁ θ₂) |Δ(θ₁, θ₂)|² dθ₂ dθ₁`. -/
theorem su3_haar_weyl_integration_formula (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSU 3 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ U : CompactSU 3, f U ∂μ = su3WeylIntegral f := by
  rw [su3HaarMeasure_unique μ]
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  rw [zero_add]
  obtain ⟨S, c, happrox⟩ := su3_class_function_uniform_approx_by_characters f hcont hclass (half_pos hε)
  let h : CompactSU 3 → ℂ := fun U => ∑ pq ∈ S, c pq * groupChar (su3GroupHarmonicRep pq.1 pq.2) U
  have hterm_cont : ∀ pq ∈ S, Continuous (fun U : CompactSU 3 => c pq * groupChar (su3GroupHarmonicRep pq.1 pq.2) U) :=
    fun pq _ => continuous_const.mul (continuous_su3GroupChar pq.1 pq.2)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_int : Integrable f su3HaarMeasure := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable h su3HaarMeasure := hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_eq : ∫ U : CompactSU 3, h U ∂su3HaarMeasure = su3WeylIntegral h := by
    rw [integral_finsetSum S fun pq hpq => (hterm_cont pq hpq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      su3WeylIntegral_finset_sum S _ hterm_cont]
    exact Finset.sum_congr rfl fun pq _ => by
      rw [integral_const_mul, su3WeylIntegral_const_mul,
        su3_haar_integral_char pq.1 pq.2 su3HaarMeasure, su3WeylIntegral_char pq.1 pq.2]
  have hdiff : (∫ U : CompactSU 3, f U ∂su3HaarMeasure) - su3WeylIntegral f =
      (∫ U : CompactSU 3, (f U - h U) ∂su3HaarMeasure) - su3WeylIntegral (fun U => f U - h U) := by
    rw [integral_sub hf_int hh_int, su3WeylIntegral_sub hcont hh_cont, h_eq]; ring
  rw [hdiff]
  calc ‖(∫ U : CompactSU 3, (f U - h U) ∂su3HaarMeasure) - su3WeylIntegral (fun U => f U - h U)‖
      ≤ ‖∫ U : CompactSU 3, (f U - h U) ∂su3HaarMeasure‖ + ‖su3WeylIntegral (fun U => f U - h U)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (norm_haar_integral_le su3HaarMeasure fun U => (happrox U).le)
        (norm_su3WeylIntegral_le (hcont.sub hh_cont) fun U => (happrox U).le)
    _ = ε := add_halves ε

/-! ### 3. Genuine Haar-Measure Schur Character Orthogonality for Compact `SU(3)` -/

/-- **Genuine Haar-Measure Schur Character Orthogonality for Compact `SU(3)`:**
for every normalized Haar probability measure `μ` on `CompactSU 3` and all `(p₁, q₁), (p₂, q₂) ∈ ℕ²`,
`∫ U, χ_{p₁,q₁}(U) conj(χ_{p₂,q₂}(U)) ∂μ = δ_{(p₁,q₁),(p₂,q₂)}`. -/
theorem su3_haar_character_orthogonality (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (p₁ q₁ p₂ q₂ : ℕ) :
    ∫ U : CompactSU 3,
      groupChar (su3GroupHarmonicRep p₁ q₁) U *
      star (groupChar (su3GroupHarmonicRep p₂ q₂) U) ∂μ =
    if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0 := by
  rw [su3_haar_weyl_integration_formula μ
    (fun U => groupChar (su3GroupHarmonicRep p₁ q₁) U * star (groupChar (su3GroupHarmonicRep p₂ q₂) U))
    ((continuous_su3GroupChar p₁ q₁).mul (continuous_star.comp (continuous_su3GroupChar p₂ q₂)))
    (fun g h => by rw [groupChar_conj, groupChar_conj])]
  exact su3_weyl_character_orthogonality p₁ q₁ p₂ q₂

/-! ### 4. Haar-Measure QCD Tensor-Product Multiplicities and Master Theorem -/

/-- Haar-measure `L²` norm of the adjoint (`8 = V(1,1)`) character equals `1` (irreducibility). -/
theorem su3_haar_adj_norm_sq (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    ∫ U : CompactSU 3, ((‖groupChar (su3GroupHarmonicRep 1 1) U‖ ^ 2 : ℝ) : ℂ) ∂μ = 1 := by
  have hmul : (fun U : CompactSU 3 => ((‖groupChar (su3GroupHarmonicRep 1 1) U‖ ^ 2 : ℝ) : ℂ)) =
      fun U => groupChar (su3GroupHarmonicRep 1 1) U * star (groupChar (su3GroupHarmonicRep 1 1) U) :=
    funext fun U => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hmul, su3_haar_character_orthogonality]; simp

/-- Haar-measure multiplicity of the baryon decomposition `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`. -/
theorem su3_haar_baryon_multiplicity (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (r s : ℕ) :
    ∫ U : CompactSU 3, (groupChar (su3GroupHarmonicRep 1 0) U ^ 3) *
      star (groupChar (su3GroupHarmonicRep r s) U) ∂μ =
    if r = 3 ∧ s = 0 then 1 else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0 := by
  rw [su3_haar_weyl_integration_formula μ
    (fun U => (groupChar (su3GroupHarmonicRep 1 0) U ^ 3) * star (groupChar (su3GroupHarmonicRep r s) U))
    (((continuous_su3GroupChar 1 0).pow 3).mul (continuous_star.comp (continuous_su3GroupChar r s)))
    (fun g h => by rw [groupChar_conj, groupChar_conj])]
  exact su3_baryon_multiplicity r s

/-- Haar-measure multiplicity of the gluon decomposition `8 ⊗ 8 = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1`. -/
theorem su3_haar_gluon_multiplicity (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (r s : ℕ) :
    ∫ U : CompactSU 3, (groupChar (su3GroupHarmonicRep 1 1) U ^ 2) *
      star (groupChar (su3GroupHarmonicRep r s) U) ∂μ =
    if r = 2 ∧ s = 2 then 1 else if r = 3 ∧ s = 0 then 1 else if r = 0 ∧ s = 3 then 1
    else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0 := by
  rw [su3_haar_weyl_integration_formula μ
    (fun U => (groupChar (su3GroupHarmonicRep 1 1) U ^ 2) * star (groupChar (su3GroupHarmonicRep r s) U))
    (((continuous_su3GroupChar 1 1).pow 2).mul (continuous_star.comp (continuous_su3GroupChar r s)))
    (fun g h => by rw [groupChar_conj, groupChar_conj])]
  exact su3_gluon_multiplicity r s

/-- Concrete Haar-measure QCD multiplicity sanity checks on `CompactSU 3`:
`8 ∈ 3 ⊗ 3̄`, `1 ∈ 3 ⊗ 3̄`, `6 ∈ 3 ⊗ 3`, `3̄ ∈ 3 ⊗ 3`, `8 ∉ 3 ⊗ 3`, and `∫ |χ_{1,1}|² ∂μ = 1`. -/
theorem su3_haar_qcd_multiplicity_sanity (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 0 1) U *
      star (groupChar (su3GroupHarmonicRep 1 1) U) ∂μ = 1) ∧
    (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 0 1) U ∂μ = 1) ∧
    (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U *
      star (groupChar (su3GroupHarmonicRep 2 0) U) ∂μ = 1) ∧
    (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U *
      star (groupChar (su3GroupHarmonicRep 0 1) U) ∂μ = 1) ∧
    (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U *
      star (groupChar (su3GroupHarmonicRep 1 1) U) ∂μ = 0) ∧
    (∫ U : CompactSU 3, ((‖groupChar (su3GroupHarmonicRep 1 1) U‖ ^ 2 : ℝ) : ℂ) ∂μ = 1) := by
  have h33b (U : CompactSU 3) :
      groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 0 1) U =
        groupChar (su3GroupHarmonicRep 1 1) U + groupChar (su3GroupHarmonicRep 0 0) U := by
    have h := su3_pieri_antifund_group 1 0 U; norm_num at h; exact h
  have h33 (U : CompactSU 3) :
      groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U =
        groupChar (su3GroupHarmonicRep 2 0) U + groupChar (su3GroupHarmonicRep 0 1) U := by
    have h := su3_pieri_fund_group 1 0 U; norm_num at h; exact h
  have hint (p₁ q₁ p₂ q₂ : ℕ) : Integrable (fun U : CompactSU 3 =>
      groupChar (su3GroupHarmonicRep p₁ q₁) U * star (groupChar (su3GroupHarmonicRep p₂ q₂) U)) μ :=
    ((continuous_su3GroupChar p₁ q₁).mul (continuous_star.comp (continuous_su3GroupChar p₂ q₂))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h33_proj (r s : ℕ) :
      ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U *
        star (groupChar (su3GroupHarmonicRep r s) U) ∂μ =
      (if 2 = r ∧ 0 = s then 1 else 0) + (if 0 = r ∧ 1 = s then 1 else 0) := by
    simp_rw [h33, add_mul]
    rw [integral_add (hint 2 0 r s) (hint 0 1 r s), su3_haar_character_orthogonality, su3_haar_character_orthogonality]
  refine ⟨?_, ?_, by rw [h33_proj]; simp, by rw [h33_proj]; simp, by rw [h33_proj]; simp, su3_haar_adj_norm_sq μ⟩
  · simp_rw [h33b, add_mul]; rw [integral_add (hint 1 1 1 1) (hint 0 0 1 1),
      su3_haar_character_orthogonality, su3_haar_character_orthogonality]; simp
  · have htriv (U : CompactSU 3) :
        groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 0 1) U =
          groupChar (su3GroupHarmonicRep 1 1) U * star (groupChar (su3GroupHarmonicRep 0 0) U) +
          groupChar (su3GroupHarmonicRep 0 0) U * star (groupChar (su3GroupHarmonicRep 0 0) U) := by
      rw [h33b, su3_char_triv_group, star_one, mul_one, mul_one]
    simp_rw [htriv]; rw [integral_add (hint 1 1 0 0) (hint 0 0 0 0),
      su3_haar_character_orthogonality, su3_haar_character_orthogonality]; simp

/-- Master summary theorem for compact `SU(3)` Haar-measure Weyl integration, Schur character
orthogonality, and QCD tensor-product multiplicities. -/
theorem compact_su3_haar_weyl_master :
    (∀ (μ : Measure (CompactSU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
      (f : CompactSU 3 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ U : CompactSU 3, f U ∂μ = su3WeylIntegral f) ∧
    (∀ (μ : Measure (CompactSU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (p₁ q₁ p₂ q₂ : ℕ),
      ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep p₁ q₁) U *
        star (groupChar (su3GroupHarmonicRep p₂ q₂) U) ∂μ = if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0) ∧
    (∀ (μ : Measure (CompactSU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ],
      (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 0 1) U *
        star (groupChar (su3GroupHarmonicRep 1 1) U) ∂μ = 1) ∧
      (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 0 1) U ∂μ = 1) ∧
      (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U *
        star (groupChar (su3GroupHarmonicRep 2 0) U) ∂μ = 1) ∧
      (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U *
        star (groupChar (su3GroupHarmonicRep 0 1) U) ∂μ = 1) ∧
      (∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U * groupChar (su3GroupHarmonicRep 1 0) U *
        star (groupChar (su3GroupHarmonicRep 1 1) U) ∂μ = 0) ∧
      (∫ U : CompactSU 3, ((‖groupChar (su3GroupHarmonicRep 1 1) U‖ ^ 2 : ℝ) : ℂ) ∂μ = 1)) ∧
    (∀ (μ : Measure (CompactSU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (r s : ℕ),
      ∫ U : CompactSU 3, (groupChar (su3GroupHarmonicRep 1 0) U ^ 3) *
        star (groupChar (su3GroupHarmonicRep r s) U) ∂μ =
      if r = 3 ∧ s = 0 then 1 else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0) ∧
    (∀ (μ : Measure (CompactSU 3)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (r s : ℕ),
      ∫ U : CompactSU 3, (groupChar (su3GroupHarmonicRep 1 1) U ^ 2) *
        star (groupChar (su3GroupHarmonicRep r s) U) ∂μ =
      if r = 2 ∧ s = 2 then 1 else if r = 3 ∧ s = 0 then 1 else if r = 0 ∧ s = 3 then 1
      else if r = 1 ∧ s = 1 then 2 else if r = 0 ∧ s = 0 then 1 else 0) :=
  ⟨fun μ _ _ f hc hcl => su3_haar_weyl_integration_formula μ f hc hcl,
   fun μ _ _ p₁ q₁ p₂ q₂ => su3_haar_character_orthogonality μ p₁ q₁ p₂ q₂,
   fun μ _ _ => su3_haar_qcd_multiplicity_sanity μ,
   fun μ _ _ r s => su3_haar_baryon_multiplicity μ r s,
   fun μ _ _ r s => su3_haar_gluon_multiplicity μ r s⟩

end
end EverythingIsALie.CompactLie