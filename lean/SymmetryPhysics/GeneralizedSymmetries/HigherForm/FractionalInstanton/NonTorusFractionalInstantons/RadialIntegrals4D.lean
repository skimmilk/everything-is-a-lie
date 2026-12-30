/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.SmoothTorusChargeInvariance

/-!
# Exact 4D Radial Integrals and Full-`ℝ⁴` Chern–Weil Instanton Integrals

This module evaluates the exact 2D and 4D Lebesgue radial integrals needed for smooth
fractional-instanton curvature integrals on dense charts of `S² × S²` and `ℂℙ²`:

1. **Exact 2D and 4D Radial Integrals:**
   - `integral_radial_prod2`: `∫_{ℝ × ℝ} (a + x² + y²)^{-(k+1)} = π / (k a^k)` for `a > 0`, `k ≥ 1`.
   - `integral_prod_radial_euclid4`:
     `∫_{ℝ⁴} ((1 + x₀² + x₁²)² (1 + x₂² + x₃²)²)⁻¹ = π²` (for `S² × S²`).
   - `integral_fubiniStudy_euclid4`:
     `∫_{ℝ⁴} (1 + x₀² + x₁² + x₂² + x₃²)⁻³ = π² / 2`, and
     `integral_two_fubiniStudy_euclid4`: `∫_{ℝ⁴} 2 / (1 + ‖x‖²)³ = π²` (for `ℂℙ²`).
2. **Full-`ℝ⁴` Chern–Weil Instanton Integrals:**
   Defines `psunInstantonIntegralEuclid` (`1 / (32 π²)`), `so3InstantonIntegralEuclid`
   (`1 / (128 π²)`), and `soInstantonIntegralEuclid` (`1 / (64 π²)`) matching the exact
   normalizations of `SmoothTorusConnections` and `PSONTorus`.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real MeasureTheory Filter Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. Exact 2D and 4D Lebesgue Radial Integrals -/

private lemma integral_Ioi_radial {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => r / (a + r ^ 2) ^ (k + 1)) (Ioi 0) volume ∧
    ∫ r in Ioi (0 : ℝ), r / (a + r ^ 2) ^ (k + 1) = 1 / (2 * (k : ℝ) * a ^ k) := by
  let G : ℝ → ℝ := fun r => -(1 / (2 * (k : ℝ) * (a + r ^ 2) ^ k))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_pos : ∀ r : ℝ, 0 < a + r ^ 2 := fun r => by nlinarith [sq_nonneg r]
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt G (r / (a + r ^ 2) ^ (k + 1)) r := fun r _ => by
    have h1 : HasDerivAt (fun t : ℝ => a + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add a
    have h3 : HasDerivAt (fun t : ℝ => 2 * (k : ℝ) * (a + t ^ 2) ^ k)
        (2 * (k : ℝ) * (k * (a + r ^ 2) ^ (k - 1) * (2 * r))) r :=
      ((h1.pow k).congr_deriv (by ring)).const_mul (2 * (k : ℝ))
    have hne : 2 * (k : ℝ) * (a + r ^ 2) ^ k ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero k (hden_pos r).ne')
    have h4 : HasDerivAt G (-( -(2 * (k : ℝ) * (k * (a + r ^ 2) ^ (k - 1) * (2 * r))) /
        (2 * (k : ℝ) * (a + r ^ 2) ^ k) ^ 2)) r := by
      rw [show G = fun t => -((2 * (k : ℝ) * (a + t ^ 2) ^ k)⁻¹) from
        funext fun t => by simp [G]]
      exact (h3.inv hne).neg
    refine h4.congr_deriv ?_
    have hk1 : (a + r ^ 2) ^ k = (a + r ^ 2) ^ (k - 1) * (a + r ^ 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [pow_succ (a + r ^ 2) k, hk1]
    field_simp [hk_pos.ne', (hden_pos r).ne', pow_ne_zero (k - 1) (hden_pos r).ne']
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r / (a + r ^ 2) ^ (k + 1) := fun r hr =>
    div_nonneg (le_of_lt hr) (pow_nonneg (hden_pos r).le _)
  have htend : Tendsto G atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ => a + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop a (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [G] using (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop hk.ne' |>.comp hsq).const_mul_atTop
        (show (0 : ℝ) < 2 * (k : ℝ) by positivity))).neg
  have hint : IntegrableOn (fun r : ℝ => r / (a + r ^ 2) ^ (k + 1)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
      (fun r hr => hderiv r (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hr)))) hnonneg htend
  exact ⟨hint, by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp [G]⟩

/-- Exact 2D radial integral `∫_{ℝ × ℝ} (a + x² + y²)^{-(k+1)} = π / (k a^k)`. -/
theorem integral_radial_prod2 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    Integrable (fun z : ℝ × ℝ => 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) volume ∧
    ∫ z : ℝ × ℝ, 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1) = Real.pi / ((k : ℝ) * a ^ k) := by
  obtain ⟨hint_r, hval_r⟩ := integral_Ioi_radial ha hk
  have hden_pos : ∀ z : ℝ × ℝ, 0 < a + z.1 ^ 2 + z.2 ^ 2 := fun z => by
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have hpol_eq : ∀ p : ℝ × ℝ,
      p.1 * (1 / (a + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (k + 1)) =
      p.1 / (a + p.1 ^ 2) ^ (k + 1) := fun p => by
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have h := Real.cos_sq_add_sin_sq p.2; nlinarith
    simp only [polarCoord_symm_apply]; rw [add_assoc, hsq, mul_one_div]
  have hcont : Continuous (fun z : ℝ × ℝ => 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) :=
    continuous_const.div
      (((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)).pow _)
      fun z => pow_ne_zero _ (hden_pos z).ne'
  have hint : Integrable (fun z : ℝ × ℝ => 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlint := lintegral_comp_polarCoord_symm
      (fun z => ENNReal.ofReal (1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)))
    have hnorm : ∀ z : ℝ × ℝ, ‖1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)‖ₑ =
        ENNReal.ofReal (1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) := fun z =>
      Real.enorm_eq_ofReal (div_nonneg zero_le_one (pow_nonneg (hden_pos z).le _))
    simp_rw [hnorm, ← hlint]
    have hprod : ∫⁻ p : ℝ × ℝ in polarCoord.target,
        ENNReal.ofReal p.1 •
          ENNReal.ofReal (1 / (a + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (k + 1)) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (a + r ^ 2) ^ (k + 1))) *
          volume (Ioo (-Real.pi) Real.pi) := by
      rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_symm _ (by measurability)]
      have hinner : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r *
            ENNReal.ofReal (1 / (a + (polarCoord.symm (r, θ)).1 ^ 2 +
              (polarCoord.symm (r, θ)).2 ^ 2) ^ (k + 1)) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (a + r ^ 2) ^ (k + 1)) := fun θ =>
        setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
          rw [← ENNReal.ofReal_mul (le_of_lt hr), hpol_eq (r, θ)]
      simp_rw [smul_eq_mul, hinner, lintegral_const, Measure.restrict_apply_univ]
    rw [hprod]
    refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hfin := hint_r.2
    rw [HasFiniteIntegral] at hfin
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_) hfin
    rw [Real.enorm_eq_ofReal (div_nonneg (le_of_lt hr) (pow_nonneg (by nlinarith [sq_nonneg r]) _))]
  refine ⟨hint, ?_⟩
  rw [← integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have hcongr : ∫ p : ℝ × ℝ,
      p.1 • (1 / (a + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (k + 1))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) =
      ∫ p : ℝ × ℝ, (p.1 / (a + p.1 ^ 2) ^ (k + 1)) * (1 : ℝ)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => by
      dsimp only; rw [smul_eq_mul, hpol_eq p, mul_one])
  rw [hcongr, integral_prod_mul (f := fun r : ℝ => r / (a + r ^ 2) ^ (k + 1))
      (g := fun _ : ℝ => (1 : ℝ)), hval_r]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.restrict_apply_univ,
    Measure.real, Real.volume_Ioo]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_ofReal (by positivity)]
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have ha_ne : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
  field_simp [hk_ne, ha_ne]

/-- Measure-preserving splitting equivalence `(Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ)`. -/
def finFourSplitEquiv : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  let eL : {i : Fin 4 // i.val < 2} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.val, i.2⟩, invFun := fun j => ⟨⟨j.val, by omega⟩, j.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eR : {i : Fin 4 // ¬(i.val < 2)} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.val - 2, by omega⟩, invFun := fun j => ⟨⟨j.val + 2, by omega⟩, by simp⟩,
      left_inv := fun ⟨⟨k, hk⟩, h2⟩ => by ext; dsimp; exact Nat.sub_add_cancel (Nat.le_of_not_lt h2),
      right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) (fun i => i.val < 2)).trans <|
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).trans MeasurableEquiv.finTwoArrow).prodCongr
      ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR).trans MeasurableEquiv.finTwoArrow)

lemma measurePreserving_finFourSplitEquiv :
    MeasurePreserving finFourSplitEquiv volume volume := by
  let eL : {i : Fin 4 // i.val < 2} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.val, i.2⟩, invFun := fun j => ⟨⟨j.val, by omega⟩, j.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eR : {i : Fin 4 // ¬(i.val < 2)} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.val - 2, by omega⟩, invFun := fun j => ⟨⟨j.val + 2, by omega⟩, by simp⟩,
      left_inv := fun ⟨⟨k, hk⟩, h2⟩ => by ext; dsimp; exact Nat.sub_add_cancel (Nat.le_of_not_lt h2),
      right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
  exact ((((volume_preserving_finTwoArrow ℝ).comp
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) eL)).prod
    ((volume_preserving_finTwoArrow ℝ).comp
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) eR))).comp
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) (fun i => i.val < 2)))

/-- Exact product radial integral for `S² × S²` on `ℝ⁴ = Fin 4 → ℝ`:
`∫_{ℝ⁴} 1 / ((1 + x₀² + x₁²)² (1 + x₂² + x₃²)²) d⁴x = π²`. -/
theorem integral_prod_radial_euclid4 :
    Integrable (fun x : Fin 4 → ℝ =>
      1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)) volume ∧
    ∫ x : Fin 4 → ℝ,
      1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2) = Real.pi ^ 2 := by
  obtain ⟨hint2, hval2⟩ := integral_radial_prod2 (a := 1) zero_lt_one (k := 1) (by decide)
  simp only [Nat.cast_one, one_pow, mul_one, div_one] at hval2
  let f : ℝ × ℝ → ℝ := fun z => 1 / (1 + z.1 ^ 2 + z.2 ^ 2) ^ 2
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => f p.1 * f p.2
  have hcomp : (fun x : Fin 4 → ℝ =>
      1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)) =
      fun x => F (finFourSplitEquiv x) := by
    funext x
    change 1 / ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 * (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2) =
      (1 / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2) * (1 / (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)
    rw [one_div_mul_one_div]
  have hF_int : Integrable F volume := by
    rw [Measure.volume_eq_prod]
    exact hint2.mul_prod hint2
  refine ⟨hcomp ▸ (measurePreserving_finFourSplitEquiv.integrable_comp_emb
      finFourSplitEquiv.measurableEmbedding).mpr hF_int, ?_⟩
  rw [hcomp, measurePreserving_finFourSplitEquiv.integral_comp' F, Measure.volume_eq_prod,
    integral_prod_mul, hval2]; ring

/-- Exact Fubini–Study radial integral for `ℂℙ²` on `ℝ⁴ = Fin 4 → ℝ`:
`∫_{ℝ⁴} 1 / (1 + x₀² + x₁² + x₂² + x₃²)³ d⁴x = π² / 2`. -/
theorem integral_fubiniStudy_euclid4 :
    Integrable (fun x : Fin 4 → ℝ =>
      1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) volume ∧
    ∫ x : Fin 4 → ℝ,
      1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 = Real.pi ^ 2 / 2 := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p => 1 / ((1 + p.1.1 ^ 2 + p.1.2 ^ 2) + p.2.1 ^ 2 + p.2.2 ^ 2) ^ 3
  have hcomp : (fun x : Fin 4 → ℝ => 1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) =
      fun x => F (finFourSplitEquiv x) := by
    funext x
    change 1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 =
      1 / ((1 + x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 + x 3 ^ 2) ^ 3
    congr 2
  have hF_cont : Continuous F :=
    continuous_const.div
      (((((continuous_const.add ((continuous_fst.comp continuous_fst).pow 2)).add
        ((continuous_snd.comp continuous_fst).pow 2)).add
        ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2)).pow 3)
      fun p => pow_ne_zero 3
        (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2, sq_nonneg p.2.1, sq_nonneg p.2.2])
  have hF_int : Integrable F volume := by
    refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.volume_eq_prod, lintegral_prod _ (by measurability)]
    have hinner : ∀ z₁ : ℝ × ℝ,
        ∫⁻ z₂ : ℝ × ℝ, ‖F (z₁, z₂)‖ₑ =
          ENNReal.ofReal (Real.pi / 2 * (1 / (1 + z₁.1 ^ 2 + z₁.2 ^ 2) ^ 2)) := fun z₁ => by
      have ha : 0 < 1 + z₁.1 ^ 2 + z₁.2 ^ 2 := by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]
      obtain ⟨hint2, hval2⟩ := integral_radial_prod2 ha (k := 2) (by decide)
      have hnn : ∀ z₂ : ℝ × ℝ, 0 ≤ F (z₁, z₂) := fun z₂ =>
        div_nonneg zero_le_one (pow_nonneg (by nlinarith [sq_nonneg z₂.1, sq_nonneg z₂.2]) _)
      have heq : (∫⁻ z₂ : ℝ × ℝ, ‖F (z₁, z₂)‖ₑ) = ∫⁻ z₂ : ℝ × ℝ, ENNReal.ofReal (F (z₁, z₂)) :=
        lintegral_congr fun z₂ => Real.enorm_eq_ofReal (hnn z₂)
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall hnn)]
      simp only [Nat.cast_ofNat] at hval2 ⊢
      rw [hval2]; congr 1; field_simp [ha.ne']
    simp_rw [hinner]
    obtain ⟨hint1, _⟩ := integral_radial_prod2 (a := 1) zero_lt_one (k := 1) (by decide)
    have hnn1 : ∀ z₁ : ℝ × ℝ, 0 ≤ Real.pi / 2 * (1 / (1 + z₁.1 ^ 2 + z₁.2 ^ 2) ^ 2) := fun z₁ =>
      mul_nonneg (by positivity)
        (div_nonneg zero_le_one (pow_nonneg (by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]) _))
    rw [← ofReal_integral_eq_lintegral_ofReal (hint1.const_mul (Real.pi / 2))
      (Filter.Eventually.of_forall hnn1)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hcomp ▸ (measurePreserving_finFourSplitEquiv.integrable_comp_emb
      finFourSplitEquiv.measurableEmbedding).mpr hF_int, ?_⟩
  rw [hcomp, measurePreserving_finFourSplitEquiv.integral_comp' F, Measure.volume_eq_prod,
    integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ z₁ : ℝ × ℝ,
      ∫ z₂ : ℝ × ℝ, F (z₁, z₂) = Real.pi / 2 * (1 / (1 + z₁.1 ^ 2 + z₁.2 ^ 2) ^ 2) := fun z₁ => by
    have ha : 0 < 1 + z₁.1 ^ 2 + z₁.2 ^ 2 := by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]
    have hval := (integral_radial_prod2 ha (k := 2) (by decide)).2
    simp only [F, Nat.cast_ofNat] at hval ⊢; rw [hval]; field_simp [ha.ne']
  simp_rw [hinner, integral_const_mul]
  have hval1 := (integral_radial_prod2 (a := 1) zero_lt_one (k := 1) (by decide)).2
  simp only [Nat.cast_one, one_pow, mul_one, div_one] at hval1
  rw [hval1]; ring

/-- Normalized Fubini–Study volume integral `∫_{ℝ⁴} 2 / (1 + ‖x‖²)³ d⁴x = π²`. -/
theorem integral_two_fubiniStudy_euclid4 :
    ∫ x : Fin 4 → ℝ,
      2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 = Real.pi ^ 2 := by
  have h := integral_fubiniStudy_euclid4.2
  have heq : (fun x : Fin 4 → ℝ => 2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) =
      fun x => 2 * (1 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3) := by
    funext x; ring
  rw [heq, integral_const_mul, h]; ring

/-! ### 2. Full-`ℝ⁴` Chern–Weil Instanton Integrals -/

/-- Full-`ℝ⁴` Chern–Weil instanton integral for a skew-Hermitian `𝔰𝔲(N)` connection `A`
(normalization `1 / (32 π²)`, matching `SmoothTorusConnections.chernWeilIntegral4D`). -/
def psunInstantonIntegralEuclid {N : ℕ}
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / (32 * π ^ 2)) *
    ∫ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          (Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)).re

/-- Full-`ℝ⁴` Chern–Weil instanton integral for an `𝔰𝔬(3)` connection `A`
(normalization `1 / (128 π²)`, matching `so3InstantonIntegral` and `bpstSO3_instanton_integral`). -/
def so3InstantonIntegralEuclid
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / (128 * π ^ 2)) *
    ∫ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)

/-- Full-`ℝ⁴` Chern–Weil instanton integral for an `𝔰𝔬(M)` (`M ≥ 5`) connection `A`
(normalization `1 / (64 π²)`, matching `soInstantonIntegral`). -/
def soInstantonIntegralEuclid {M : ℕ}
    (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  (1 / (64 * π ^ 2)) *
    ∫ x : Fin 4 → ℝ,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : ℝ) *
          Matrix.trace (ymCurvature A μ ν x * ymCurvature A ρ σ x)

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
