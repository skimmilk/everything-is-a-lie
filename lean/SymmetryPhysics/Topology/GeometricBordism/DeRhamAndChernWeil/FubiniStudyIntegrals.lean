/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilComplexLine
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilPointwiseBridge

/-!
# Exact Fubini–Study Chern–Weil Integrals on `ℂℙ¹` and `ℂℙ²`

Evaluates the global Chern–Weil integrals of the smooth Fubini–Study `SO(2)` connection
`fubiniStudyConnection n` on the bundle atlas `fubiniStudyAtlas n` over `ComplexProjManifold n`
(whose topological identification with `TautLineBundle` is carried out downstream):

1. **Radial integrals on `ℝ²` and `ℝ⁴`:**
   - `integral_radial_R2`: `∫_{ℝ²} (a + x² + y²)^{-(k+1)} = π / (k a^k)` for `a > 0`, `k ≥ 1`.
   - `integral_radial_R4`: `∫_{ℝ⁴} (1 + ‖y‖²)⁻³ = π² / 2`.
2. **Exact Chern–Weil witnesses:**
   - `integralForm_cp1_fubiniStudy_c1`: `∫_{ℂℙ¹} c₁(fubiniStudyConnection 1) = -1`, hence
     `firstChernClass_cp1_fubiniStudy_ne_zero` in `H²_{dR}(ℂℙ¹)`.
   - `integralForm_cp2_fubiniStudy_p1`: `∫_{ℂℙ²} p₁(fubiniStudyConnection 2) = 1`, hence
     `firstPontryaginClass_cp2_fubiniStudy_ne_zero` in `H⁴_{dR}(ℂℙ²)`.
   - `integralForm_cp2_three_fubiniStudy_p1`: `∫_{ℂℙ²} p₁(∇_FS ⊕ ∇_FS ⊕ ∇_FS) = 3`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Gauge.BPSTInstanton4D
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Exact Radial Integrals on `ℝ²` and `ℝ⁴` -/

section RadialIntegrals

private lemma integral_Ioi_radial {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ ↦ r / (a + r ^ 2) ^ (k + 1)) (Ioi 0) volume ∧
    ∫ r in Ioi (0 : ℝ), r / (a + r ^ 2) ^ (k + 1) = 1 / (2 * (k : ℝ) * a ^ k) := by
  let G : ℝ → ℝ := fun r ↦ -(1 / (2 * (k : ℝ) * (a + r ^ 2) ^ k))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_pos : ∀ r : ℝ, 0 < a + r ^ 2 := fun r ↦ by nlinarith [sq_nonneg r]
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt G (r / (a + r ^ 2) ^ (k + 1)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a + t ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r).const_add a
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (k : ℝ) * (a + t ^ 2) ^ k)
        (2 * (k : ℝ) * (k * (a + r ^ 2) ^ (k - 1) * (2 * r))) r :=
      ((h1.pow k).congr_deriv (by ring)).const_mul (2 * (k : ℝ))
    have hne : 2 * (k : ℝ) * (a + r ^ 2) ^ k ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero k (hden_pos r).ne')
    have h4 : HasDerivAt G (-( -(2 * (k : ℝ) * (k * (a + r ^ 2) ^ (k - 1) * (2 * r))) /
        (2 * (k : ℝ) * (a + r ^ 2) ^ k) ^ 2)) r := by
      rw [show G = fun t ↦ -((2 * (k : ℝ) * (a + t ^ 2) ^ k)⁻¹) from funext fun t ↦ by simp [G]]; exact (h3.inv hne).neg
    refine h4.congr_deriv ?_
    have hk1 : (a + r ^ 2) ^ k = (a + r ^ 2) ^ (k - 1) * (a + r ^ 2) := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [pow_succ (a + r ^ 2) k, hk1]; field_simp [hk_pos.ne', (hden_pos r).ne', pow_ne_zero (k - 1) (hden_pos r).ne']
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r / (a + r ^ 2) ^ (k + 1) := fun r hr ↦
    div_nonneg (le_of_lt hr) (pow_nonneg (hden_pos r).le _)
  have htend : Tendsto G atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ a + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop a (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [G] using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk.ne' |>.comp hsq).const_mul_atTop (show (0 : ℝ) < 2 * (k : ℝ) by positivity))).neg
  have hint : IntegrableOn (fun r : ℝ ↦ r / (a + r ^ 2) ^ (k + 1)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
      (fun r hr ↦ hderiv r (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hr)))) hnonneg htend
  exact ⟨hint, by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp [G]⟩

private lemma integral_radial_R2 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    Integrable (fun z : ℝ × ℝ ↦ 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) volume ∧
    ∫ z : ℝ × ℝ, 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1) = Real.pi / ((k : ℝ) * a ^ k) := by
  obtain ⟨hint_r, hval_r⟩ := integral_Ioi_radial ha hk
  have hden_pos : ∀ z : ℝ × ℝ, 0 < a + z.1 ^ 2 + z.2 ^ 2 := fun z ↦ by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have hpol_eq : ∀ p : ℝ × ℝ,
      p.1 * (1 / (a + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (k + 1)) =
      p.1 / (a + p.1 ^ 2) ^ (k + 1) := fun p ↦ by
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have h := Real.cos_sq_add_sin_sq p.2; nlinarith
    simp only [polarCoord_symm_apply]; rw [add_assoc, hsq, mul_one_div]
  have hcont : Continuous (fun z : ℝ × ℝ ↦ 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) :=
    continuous_const.div (((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)).pow _)
      fun z ↦ pow_ne_zero _ (hden_pos z).ne'
  have hint : Integrable (fun z : ℝ × ℝ ↦ 1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlint := lintegral_comp_polarCoord_symm (fun z ↦ ENNReal.ofReal (1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)))
    have hnorm : ∀ z : ℝ × ℝ, ‖1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)‖ₑ =
        ENNReal.ofReal (1 / (a + z.1 ^ 2 + z.2 ^ 2) ^ (k + 1)) := fun z ↦
      Real.enorm_eq_ofReal (div_nonneg zero_le_one (pow_nonneg (hden_pos z).le _))
    simp_rw [hnorm, ← hlint]
    have hprod : ∫⁻ p : ℝ × ℝ in polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal (1 / (a + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (k + 1)) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (a + r ^ 2) ^ (k + 1))) * volume (Ioo (-Real.pi) Real.pi) := by
      rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_symm _ (by measurability)]
      have hinner : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r * ENNReal.ofReal (1 / (a + (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) ^ (k + 1)) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (a + r ^ 2) ^ (k + 1)) := fun θ ↦
        setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
          rw [← ENNReal.ofReal_mul (le_of_lt hr), hpol_eq (r, θ)]
      simp_rw [smul_eq_mul, hinner, lintegral_const, Measure.restrict_apply_univ]
    rw [hprod]
    refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hfin := hint_r.2
    rw [HasFiniteIntegral] at hfin
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_) hfin
    rw [Real.enorm_eq_ofReal (div_nonneg (le_of_lt hr) (pow_nonneg (by nlinarith [sq_nonneg r]) _))]
  refine ⟨hint, ?_⟩
  rw [← integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have hcongr : ∫ p : ℝ × ℝ,
      p.1 • (1 / (a + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ (k + 1))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) =
      ∫ p : ℝ × ℝ, (p.1 / (a + p.1 ^ 2) ^ (k + 1)) * (1 : ℝ)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [smul_eq_mul, hpol_eq p, mul_one])
  rw [hcongr, integral_prod_mul (f := fun r : ℝ ↦ r / (a + r ^ 2) ^ (k + 1)) (g := fun _ : ℝ ↦ (1 : ℝ)), hval_r]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.restrict_apply_univ,
    Measure.real, Real.volume_Ioo]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_ofReal (by positivity)]
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have ha_ne : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
  field_simp [hk_ne, ha_ne]

private lemma integral_radial_R4 :
    Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      1 / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3) volume ∧
    ∫ y : EuclideanSpace ℝ (Fin 4), 1 / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3 =
      Real.pi ^ 2 / 2 := by
  let eL : {i : Fin 4 // i.val < 2} ≃ Fin 2 :=
    { toFun := fun i ↦ ⟨i.1.val, i.2⟩, invFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eR : {i : Fin 4 // ¬(i.val < 2)} ≃ Fin 2 :=
    { toFun := fun i ↦ ⟨i.1.val - 2, by omega⟩, invFun := fun j ↦ ⟨⟨j.val + 2, by omega⟩, by simp⟩,
      left_inv := fun ⟨⟨k, hk⟩, h2⟩ ↦ by ext; dsimp; exact Nat.sub_add_cancel (Nat.le_of_not_lt h2),
      right_inv := fun ⟨j, hj⟩ ↦ by ext; dsimp; omega }
  let e4 : EuclideanSpace ℝ (Fin 4) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans <|
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 ↦ ℝ) (fun i ↦ i.val < 2)).trans <|
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eL).trans MeasurableEquiv.finTwoArrow).prodCongr
          ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eR).trans MeasurableEquiv.finTwoArrow)
  have hmp : MeasurePreserving e4 volume volume :=
    ((((volume_preserving_finTwoArrow ℝ).comp (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eL)).prod
      ((volume_preserving_finTwoArrow ℝ).comp (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eR))).comp
      (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin 4 ↦ ℝ) (fun i ↦ i.val < 2))).comp
      (PiLp.volume_preserving_ofLp (Fin 4))
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ 1 / ((1 + p.1.1 ^ 2 + p.1.2 ^ 2) + p.2.1 ^ 2 + p.2.2 ^ 2) ^ 3
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3) =
      fun y ↦ F (e4 y) := by
    funext y
    change 1 / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3 =
      1 / ((1 + y 0 ^ 2 + y 1 ^ 2) + y 2 ^ 2 + y 3 ^ 2) ^ 3
    congr 2
  have hF_cont : Continuous F :=
    continuous_const.div ((((continuous_const.add ((continuous_fst.comp continuous_fst).pow 2)).add
      ((continuous_snd.comp continuous_fst).pow 2)).add ((continuous_fst.comp continuous_snd).pow 2)).add
      ((continuous_snd.comp continuous_snd).pow 2) |>.pow 3)
      fun p ↦ pow_ne_zero 3 (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2, sq_nonneg p.2.1, sq_nonneg p.2.2])
  have hF_int : Integrable F volume := by
    refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.volume_eq_prod, lintegral_prod _ (by measurability)]
    have hinner : ∀ z₁ : ℝ × ℝ,
        ∫⁻ z₂ : ℝ × ℝ, ‖F (z₁, z₂)‖ₑ = ENNReal.ofReal (Real.pi / 2 * (1 / (1 + z₁.1 ^ 2 + z₁.2 ^ 2) ^ 2)) := fun z₁ ↦ by
      have ha : 0 < 1 + z₁.1 ^ 2 + z₁.2 ^ 2 := by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]
      obtain ⟨hint2, hval2⟩ := integral_radial_R2 ha (k := 2) (by decide)
      have hnn : ∀ z₂ : ℝ × ℝ, 0 ≤ F (z₁, z₂) := fun z₂ ↦
        div_nonneg zero_le_one (pow_nonneg (by nlinarith [sq_nonneg z₂.1, sq_nonneg z₂.2]) _)
      have heq : (∫⁻ z₂ : ℝ × ℝ, ‖F (z₁, z₂)‖ₑ) = ∫⁻ z₂ : ℝ × ℝ, ENNReal.ofReal (F (z₁, z₂)) :=
        lintegral_congr fun z₂ ↦ Real.enorm_eq_ofReal (hnn z₂)
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall hnn)]
      simp only [Nat.cast_ofNat] at hval2 ⊢
      rw [hval2]; congr 1; field_simp [ha.ne']
    simp_rw [hinner]
    obtain ⟨hint1, _⟩ := integral_radial_R2 (a := 1) zero_lt_one (k := 1) (by decide)
    have hnn1 : ∀ z₁ : ℝ × ℝ, 0 ≤ Real.pi / 2 * (1 / (1 + z₁.1 ^ 2 + z₁.2 ^ 2) ^ 2) := fun z₁ ↦
      mul_nonneg (by positivity) (div_nonneg zero_le_one (pow_nonneg (by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]) _))
    rw [← ofReal_integral_eq_lintegral_ofReal (hint1.const_mul (Real.pi / 2)) (Filter.Eventually.of_forall hnn1)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hcomp ▸ (hmp.integrable_comp_emb e4.measurableEmbedding).mpr hF_int, ?_⟩
  rw [hcomp, hmp.integral_comp' F, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ z₁ : ℝ × ℝ, ∫ z₂ : ℝ × ℝ, F (z₁, z₂) = Real.pi / 2 * (1 / (1 + z₁.1 ^ 2 + z₁.2 ^ 2) ^ 2) := fun z₁ ↦ by
    have ha : 0 < 1 + z₁.1 ^ 2 + z₁.2 ^ 2 := by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]
    have hval := (integral_radial_R2 ha (k := 2) (by decide)).2
    simp only [F, Nat.cast_ofNat] at hval ⊢; rw [hval]; field_simp [ha.ne']
  simp_rw [hinner, integral_const_mul]
  have hval1 := (integral_radial_R2 (a := 1) zero_lt_one (k := 1) (by decide)).2
  simp only [Nat.cast_one, one_pow, mul_one, div_one] at hval1
  rw [hval1]; ring

end RadialIntegrals

/-! ### 2. Exact Fubini–Study Chern–Weil Integrals on `ℂℙ¹` and `ℂℙ²` -/

section FubiniStudyWitnesses

private lemma contMDiff_cpChartInv (n : ℕ) :
    ContMDiff (𝓡 (2 * n)) (𝓡 (2 * n)) ∞ (cpChartInvFun n 0) := by
  have h0 : cpAffineChart n 0 ∈ atlas (EuclideanSpace ℝ (Fin (2 * n))) (ComplexProjManifold n) := ⟨0, rfl⟩
  intro y
  exact (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 (2 * n)) (subset_maximalAtlas h0) y
    (by simp [cpAffineChart])).contMDiffAt (by simp [cpAffineChart])

private lemma formInChart_cpChart0_eq_pullback {n k : ℕ}
    (η : DiffForm (𝓡 (2 * n)) (ComplexProjManifold n) k) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    formInChart (𝓡 (2 * n)) η (cpAffineChart n 0) y =
      pullbackForm (cpChartInvFun n 0) (contMDiff_cpChartInv n) η y := by
  have hmd : MDifferentiableAt (𝓡 (2 * n)) (𝓡 (2 * n)) (cpChartInvFun n 0) y :=
    (contMDiff_cpChartInv n).mdifferentiable (by simp) y
  have hderiv : chartTangentDeriv (𝓡 (2 * n)) (cpAffineChart n 0) y =
      mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) (cpChartInvFun n 0) y := by
    rw [mfderiv]; simp only [hmd, ↓reduceIte]
    ext v
    simp only [chartTangentDeriv, writtenInExtChartAt, extChartAt,
      chartAt_self_eq, ModelWithCorners.extendCoordChange, cpAffineChart]
    rfl
  ext v
  simp only [formInChart, pullbackForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [hderiv]; rfl

private lemma formInChart_euclid_eq {d k : ℕ}
    (η : DiffForm (𝓡 d) (EuclideanSpace ℝ (Fin d)) k) (y u : EuclideanSpace ℝ (Fin d)) :
    formInChart (𝓡 d) η (chartAt (EuclideanSpace ℝ (Fin d)) y) u = η u := by
  have hfd : fderivWithin ℝ ((𝓡 d).extendCoordChange (chartAt _ y) (chartAt _ u)) (Set.range (𝓡 d)) u =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    have hid : ⇑((𝓡 d).extendCoordChange (chartAt (EuclideanSpace ℝ (Fin d)) y)
        (chartAt (EuclideanSpace ℝ (Fin d)) u)) = id := funext fun _ ↦ rfl
    rw [hid, fderiv_id]
  ext v
  simp only [formInChart, chartTangentDeriv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change η u (fun i ↦ fderivWithin ℝ ((𝓡 d).extendCoordChange (chartAt _ y) (chartAt _ u))
    (Set.range (𝓡 d)) u (v i)) = η u v
  rw [hfd]; rfl

private lemma pullback_cpChartInv_c1 (n : ℕ) :
    pullbackForm (cpChartInvFun n 0) (contMDiff_cpChartInv n)
      (firstChernFormSO2 (fubiniStudyConnection n) (fubiniStudyAtlas_isSO2 n)) =
    (-(1 / (2 * Real.pi))) • extDeriv (fsOneForm n) := by
  let U0 : Opens (ComplexProjManifold n) := (fubiniStudyAtlas n).U (0 : Fin (n + 1))
  let subMap : EuclideanSpace ℝ (Fin (2 * n)) → ↥U0 :=
    fun u ↦ ⟨cpChartInvFun n 0 u, (cpAffineChart n 0).map_target (mem_univ u)⟩
  have hsub_md : ContMDiff (𝓡 (2 * n)) (𝓡 (2 * n)) ∞ subMap :=
    (ContMDiff.subtypeVal_comp_iff U0 _).mp (contMDiff_cpChartInv n)
  have hopen : pullbackForm (Subtype.val : ↥U0 → ComplexProjManifold n) (contMDiff_opensVal U0)
      (firstChernFormSO2 (fubiniStudyConnection n) (fubiniStudyAtlas_isSO2 n)) =
      (-(1 / (2 * Real.pi))) • extDeriv (fsLocalScalar n 0) :=
    (pullbackForm_firstChernFormSO2_open (fubiniStudyConnection n) (fubiniStudyAtlas_isSO2 n)
      (0 : Fin (n + 1))).trans (congrArg ((-(1 / (2 * Real.pi))) • ·)
        (localCurvature_so2_10 (fubiniStudyConnection n) (0 : Fin (n + 1))))
  calc pullbackForm (cpChartInvFun n 0) (contMDiff_cpChartInv n)
        (firstChernFormSO2 (fubiniStudyConnection n) (fubiniStudyAtlas_isSO2 n))
      = pullbackForm subMap hsub_md (pullbackForm (Subtype.val : ↥U0 → ComplexProjManifold n)
          (contMDiff_opensVal U0) (firstChernFormSO2 (fubiniStudyConnection n) (fubiniStudyAtlas_isSO2 n))) := by
        rw [← pullbackForm_comp]; rfl
    _ = pullbackForm subMap hsub_md ((-(1 / (2 * Real.pi))) • extDeriv (fsLocalScalar n 0)) := by rw [hopen]
    _ = (-(1 / (2 * Real.pi))) • extDeriv (pullbackForm subMap hsub_md (fsLocalScalar n 0)) := by
        rw [pullbackForm_smul, pullbackForm_extDeriv]
    _ = (-(1 / (2 * Real.pi))) • extDeriv (fsOneForm n) := by
        congr 2; rw [fsLocalScalar, ← pullbackForm_comp]
        have hid : (fun u : EuclideanSpace ℝ (Fin (2 * n)) ↦ cpAffineChart n 0 (cpChartInvFun n 0 u)) = id :=
          funext fun u ↦ (cpAffineChart n 0).right_inv (mem_univ u)
        simpa only [Function.comp_def, subMap, hid] using pullbackForm_id (fsOneForm n)

/-- In the standard affine chart `U_0 ≅ ℝ²`, the Fubini–Study first Chern 2-form on `ℂℙ¹` evaluates
on `(e_0, e_1)` to `-(1 / π) / (1 + y₀² + y₁²)²`. -/
lemma formInChart_cp1_c1 (y : EuclideanSpace ℝ (Fin 2)) :
    (formInChart (𝓡 2) (firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1))
      (cpAffineChart 1 0) y) (stdBasis 2) =
    -(1 / Real.pi) / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
  have hchart_eq : (formInChart (𝓡 2) (firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1))
      (cpAffineChart 1 0) y) (stdBasis 2) =
      ((-(1 / (2 * Real.pi))) • extDeriv (fsOneForm 1)) y (stdBasis 2) := by
    rw [formInChart_cpChart0_eq_pullback (n := 1), pullback_cpChartInv_c1 1]; rfl
  rw [hchart_eq]
  change (-(1 / (2 * Real.pi))) * (extDeriv (fsOneForm 1) y (stdBasis 2)) = _
  have hd : extDeriv (fsOneForm 1) y (stdBasis 2) = 2 / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
    let ψ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) :=
      formInChart (𝓡 2) (fsOneForm 1) (chartAt _ y)
    have hψ_eq : ∀ (u v : EuclideanSpace ℝ (Fin 2)), ψ u (fun _ ↦ v) = fsOneForm 1 u (fun _ ↦ v) := fun u v ↦
      congrArg (fun φ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v))
        (formInChart_euclid_eq (d := 2) (fsOneForm 1) y u)
    have hev : ∀ u : EuclideanSpace ℝ (Fin 2),
        ψ u (fun _ ↦ stdBasis 2 1) = u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) ∧
        ψ u (fun _ ↦ stdBasis 2 0) = -u 1 / (1 + u 0 ^ 2 + u 1 ^ 2) := fun u ↦ by
      have hden : fsDenom 1 u = 1 + u 0 ^ 2 + u 1 ^ 2 := by simp [fsDenom, Fin.sum_univ_two]; ring
      constructor <;> (rw [hψ_eq, fsOneForm_apply, hden]; simp [finProdFinEquiv, stdBasis_apply]; ring)
    have hpos : 0 < 1 + y 0 ^ 2 + y 1 ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have hfd_val : ∀ (a b : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (df : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
        (∀ u, ψ u (fun _ ↦ stdBasis 2 b) = f u) → HasFDerivAt f df y →
        (fderiv ℝ ψ y (stdBasis 2 a)) (fun _ ↦ stdBasis 2 b) = df (stdBasis 2 a) := by
      intro a b f df hfeq hfd
      have hfs_diff : DifferentiableAt ℝ ψ y :=
        (((fsOneForm 1).smooth_in_chart (chartAt _ y) (chart_mem_atlas _ y)).differentiableOn
          (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y (by simp [chartAt_self_eq])).differentiableAt
          (by simp [chartAt_self_eq])
      have hcomp := ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (fun _ : Fin 1 ↦ stdBasis 2 b)).hasFDerivAt.comp y hfs_diff.hasFDerivAt)
      have heq : (fun u ↦ ψ u (fun _ ↦ stdBasis 2 b)) = f := funext hfeq
      exact congrArg (· (stdBasis 2 a)) (hcomp.unique (heq ▸ hfd))
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
    have hden := ((hasFDerivAt_const (1 : ℝ) y).add (hp0.pow 2)).add (hp1.pow 2)
    have hden_inv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 + u 0 ^ 2 + u 1 ^ 2)⁻¹)
        ((-(1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹ • ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) y := by
      refine ((hasFDerivAt_inv hpos.ne').comp y hden).congr_fderiv ?_
      ext v; simp [pow_one]; ring
    have hd0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 / (1 + u 0 ^ 2 + u 1 ^ 2))
        ((1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          y 0 • ((-(1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹ • ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
            (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) 1))) y := by
      simp_rw [div_eq_mul_inv]
      refine (hp0.mul hden_inv).congr_fderiv ?_
      ext v; simp; ring
    have hd1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -u 1 / (1 + u 0 ^ 2 + u 1 ^ 2))
        ((1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ • (-(EuclideanSpace.proj (𝕜 := ℝ) 1)) +
          (-y 1) • ((-(1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹ • ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
            (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) 1))) y := by
      simp_rw [div_eq_mul_inv]
      refine (hp1.neg.mul hden_inv).congr_fderiv ?_
      ext v; simp; ring
    have hstep : extDeriv (fsOneForm 1) y (stdBasis 2) =
        (fderiv ℝ ψ y (stdBasis 2 0)) (fun _ ↦ stdBasis 2 1) -
        (fderiv ℝ ψ y (stdBasis 2 1)) (fun _ ↦ stdBasis 2 0) := by
      dsimp only [extDeriv, extDerivPointwise, euclidExtDeriv, extDerivWithin]
      rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
      change (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ψ y)) (stdBasis 2) = _
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
      have hr0 : Fin.removeNth (0 : Fin 2) (stdBasis 2) = fun _ : Fin 1 ↦ stdBasis 2 1 := by ext i; fin_cases i; rfl
      have hr1 : Fin.removeNth (1 : Fin 2) (stdBasis 2) = fun _ : Fin 1 ↦ stdBasis 2 0 := by ext i; fin_cases i; rfl
      change (fderiv ℝ ψ y (stdBasis 2 0)) (Fin.removeNth 0 (stdBasis 2)) +
        -((fderiv ℝ ψ y (stdBasis 2 1)) (Fin.removeNth 1 (stdBasis 2))) = _
      rw [hr0, hr1]; ring
    have h01 := hfd_val 0 1 _ _ (fun u ↦ (hev u).1) hd0
    have h10 := hfd_val 1 0 _ _ (fun u ↦ (hev u).2) hd1
    rw [hstep, h01, h10]
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, stdBasis_apply, smul_eq_mul]
    change ((1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ * 1 + y 0 * ((-(1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹ * (2 * y 0 * 1 + 2 * y 1 * 0))) -
      ((1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ * -1 + -y 1 * ((-(1 + y 0 ^ 2 + y 1 ^ 2) ^ 2)⁻¹ * (2 * y 0 * 0 + 2 * y 1 * 1))) = _
    field_simp [hpos.ne']; ring
  rw [hd]; ring

/-- **Nonzero Chern–Weil witness on `ℂℙ¹`:** `∫_{ℂℙ¹} c₁(fubiniStudyConnection 1) = -1`. -/
theorem integralForm_cp1_fubiniStudy_c1 :
    integralForm (𝓡 2) (stdBasis 2) cpOrientedAtlas1
      (firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1)) = -1 := by
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp2 : MeasurePreserving e2 volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  obtain ⟨hint_r2, hval_r2⟩ := integral_radial_R2 (a := 1) zero_lt_one (k := 1) (by decide)
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 / Real.pi) / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2) =
      fun y ↦ -(1 / Real.pi) * (1 / (1 + (e2 y).1 ^ 2 + (e2 y).2 ^ 2) ^ 2) :=
    funext fun y ↦ by change -(1 / Real.pi) / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2 = -(1 / Real.pi) * (1 / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2); ring
  have hint_c1 : IntegrableOn
      (fun y ↦ (formInChart (𝓡 2) (firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1))
        (cpAffineChart 1 0) y) (stdBasis 2)) (cpAffineChart 1 0).target volume := by
    simp_rw [formInChart_cp1_c1]; rw [show (cpAffineChart 1 0).target = Set.univ from rfl, integrableOn_univ, hcomp]
    exact (hmp2.integrable_comp_emb e2.measurableEmbedding).mpr (hint_r2.const_mul _)
  rw [integralForm_eq_chartIntegral_of_ae_cover cpOrientedAtlas1 (i₀ := (0 : Fin 2)) _
    (fun j ↦ volume_cpChartSource_diff_zero (n := 1) zero_lt_one j) hint_c1]
  simp only [chartIntegral, cpOrientedAtlas1, OrientedAtlas.ofPositive, Units.val_one, Int.cast_one, one_mul,
    show ((cpAffineChart 1 0).extend (𝓡 2)).target = Set.univ by ext y; simp [cpAffineChart],
    setIntegral_univ, formInChart_cp1_c1, hcomp, integral_const_mul]
  rw [hmp2.integral_comp' (fun z : ℝ × ℝ ↦ 1 / (1 + z.1 ^ 2 + z.2 ^ 2) ^ 2)]
  simp only [Nat.cast_one, one_pow, mul_one, div_one] at hval_r2; rw [hval_r2]; field_simp [Real.pi_ne_zero]

/-- The Fubini–Study first Chern class `[c₁(fubiniStudyConnection 1)]` is nonzero in `H²_{dR}(ℂℙ¹)`. -/
theorem firstChernClass_cp1_fubiniStudy_ne_zero :
    deRhamMk (𝓡 2) (ComplexProjManifold 1)
      (firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1))
      (extDeriv_firstChernFormSO2 (fubiniStudyConnection 1) (fubiniStudyAtlas_isSO2 1)) ≠ 0 := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) (ComplexProjManifold 1) := instChartedSpaceCP1
  let _ : IsManifold (𝓡 (1 + 1)) ∞ (ComplexProjManifold 1) := instIsManifoldCP1
  exact deRhamMk_ne_zero_of_integral_ne_zero (d := 1) cpOrientedAtlas1 _ _ (by rw [integralForm_cp1_fubiniStudy_c1]; norm_num)

private lemma sum_eps4_pair (f : Fin 4 → Fin 4 → ℝ) (a b c₀ d₀ : Fin 4)
    (h1 : eps4Int a b c₀ d₀ = 1) (h2 : eps4Int a b d₀ c₀ = -1)
    (h0 : ∀ c d : Fin 4, (c, d) ≠ (c₀, d₀) → (c, d) ≠ (d₀, c₀) → eps4Int a b c d = 0) (hne : c₀ ≠ d₀) :
    ∑ c : Fin 4, ∑ d : Fin 4, eps4 a b c d * f c d = f c₀ d₀ - f d₀ c₀ := by
  rw [← Fintype.sum_prod_type', Finset.sum_eq_add (c₀, d₀) (d₀, c₀) (fun h ↦ hne (congrArg Prod.fst h))
    (fun p _ hp ↦ by simp [eps4, h0 p.1 p.2 hp.1 hp.2])
    (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [eps4, h1, h2]; ring

private lemma altWedge_two_two_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → E) :
    altWedge α α v = 2 * (α ![v 0, v 1] * α ![v 2, v 3] - α ![v 0, v 2] * α ![v 1, v 3] + α ![v 0, v 3] * α ![v 1, v 2]) := by
  rw [altWedge_two_two_eq_eps4]
  let f : Fin 4 → Fin 4 → ℝ := fun a b ↦ α ![v a, v b]
  have hskew : ∀ a b : Fin 4, f b a = -f a b := fun a b ↦ by
    have h := α.map_swap ![v a, v b] (i := (0 : Fin 2)) (j := (1 : Fin 2)) Fin.zero_ne_one
    change α.toAlternatingMap ![v b, v a] = -α.toAlternatingMap ![v a, v b]; rw [← h]; congr 1; ext i; fin_cases i <;> rfl
  let g : Fin 4 → Fin 4 → ℝ := fun a b ↦ ∑ c : Fin 4, ∑ d : Fin 4, eps4 a b c d * f c d
  have hdiag : ∀ a : Fin 4, g a a = 0 := fun a ↦ by
    have h0 : ∀ a c d : Fin 4, eps4Int a a c d = 0 := by decide
    simp [g, eps4, h0]
  have hinner : ∀ a b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, eps4 a b c d * f a b * f c d = f a b * g a b := fun a b ↦ by
    dsimp only [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h01 := sum_eps4_pair f 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h10 := sum_eps4_pair f 1 0 3 2 (by decide) (by decide) (by decide) (by decide)
  have h02 := sum_eps4_pair f 0 2 3 1 (by decide) (by decide) (by decide) (by decide)
  have h20 := sum_eps4_pair f 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
  have h03 := sum_eps4_pair f 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
  have h30 := sum_eps4_pair f 3 0 2 1 (by decide) (by decide) (by decide) (by decide)
  have h12 := sum_eps4_pair f 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
  have h21 := sum_eps4_pair f 2 1 3 0 (by decide) (by decide) (by decide) (by decide)
  have h13 := sum_eps4_pair f 1 3 2 0 (by decide) (by decide) (by decide) (by decide)
  have h31 := sum_eps4_pair f 3 1 0 2 (by decide) (by decide) (by decide) (by decide)
  have h23 := sum_eps4_pair f 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
  have h32 := sum_eps4_pair f 3 2 1 0 (by decide) (by decide) (by decide) (by decide)
  change (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, eps4 a b c d * f a b * f c d = _
  simp_rw [hinner]; rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3]; change (1 / 4 : ℝ) * _ = 2 * (f 0 1 * f 2 3 - f 0 2 * f 1 3 + f 0 3 * f 1 2)
  rw [show g 0 1 = _ from h01, show g 1 0 = _ from h10, show g 0 2 = _ from h02, show g 2 0 = _ from h20,
    show g 0 3 = _ from h03, show g 3 0 = _ from h30, show g 1 2 = _ from h12, show g 2 1 = _ from h21,
    show g 1 3 = _ from h13, show g 3 1 = _ from h31, show g 2 3 = _ from h23, show g 3 2 = _ from h32,
    hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]; ring

/-- In the standard affine chart `U_0 ≅ ℝ⁴`, the Fubini–Study first Pontryagin 4-form on `ℂℙ²`
evaluates on `(e_0, e_1, e_2, e_3)` to `-(2 / π²) / (1 + ‖y‖²)³`. -/
lemma formInChart_cp2_p1 (y : EuclideanSpace ℝ (Fin 4)) :
    (formInChart (𝓡 4) (firstPontryaginForm (fubiniStudyConnection 2)) (cpAffineChart 2 0) y) (stdBasis 4) =
    -(2 / Real.pi ^ 2) / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3 := by
  have hpb_p1 : pullbackForm (cpChartInvFun 2 0) (contMDiff_cpChartInv 2) (firstPontryaginForm (fubiniStudyConnection 2)) =
      (1 / (4 * Real.pi ^ 2)) • DiffForm.wedge (extDeriv (fsOneForm 2)) (extDeriv (fsOneForm 2)) := by
    rw [firstPontryaginForm_eq_wedge_firstChernFormSO2 _ (fubiniStudyAtlas_isSO2 2), pullbackForm_wedge,
      pullback_cpChartInv_c1 2, DiffForm.wedge_smul_left, DiffForm.wedge_smul_right, smul_smul]; congr 1; ring
  have hchart_eq : (formInChart (𝓡 4) (firstPontryaginForm (fubiniStudyConnection 2)) (cpAffineChart 2 0) y) (stdBasis 4) =
      (1 / (4 * Real.pi ^ 2)) * (DiffForm.wedge (extDeriv (fsOneForm 2)) (extDeriv (fsOneForm 2)) y (stdBasis 4)) := by
    rw [formInChart_cpChart0_eq_pullback (n := 2), hpb_p1]; rfl
  rw [hchart_eq]
  let ψ : EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) := formInChart (𝓡 4) (fsOneForm 2) (chartAt _ y)
  have hψ_eq : ∀ (u v : EuclideanSpace ℝ (Fin 4)), ψ u (fun _ ↦ v) = fsOneForm 2 u (fun _ ↦ v) := fun u v ↦
    congrArg (fun φ : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v)) (formInChart_euclid_eq (d := 4) (fsOneForm 2) y u)
  let D : ℝ := 1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have hcomp_a : ∀ (u : EuclideanSpace ℝ (Fin 4)) (b : Fin 4), ψ u (fun _ ↦ stdBasis 4 b) =
        (match b with | 0 => -u 2 | 1 => -u 3 | 2 => u 0 | 3 => u 1) / (1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := fun u b ↦ by
    rw [hψ_eq, fsOneForm_apply, show fsDenom 2 u = 1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 by simp [fsDenom, Fin.sum_univ_four]; ring]
    fin_cases b <;> simp [Fin.sum_univ_two, finProdFinEquiv, stdBasis_apply] <;> ring
  have hfd_comp : ∀ (a b : Fin 4), (fderiv ℝ ψ y (stdBasis 4 a)) (fun _ ↦ stdBasis 4 b) =
        ((match b with | 0 => -(if a = 2 then (1 : ℝ) else 0) | 1 => -(if a = 3 then (1 : ℝ) else 0) | 2 => if a = 0 then (1 : ℝ) else 0 | 3 => if a = 1 then (1 : ℝ) else 0) * D -
         (match b with | 0 => -y 2 | 1 => -y 3 | 2 => y 0 | 3 => y 1) * (2 * y a)) / D ^ 2 := fun a b ↦ by
    let num : EuclideanSpace ℝ (Fin 4) → ℝ := fun u ↦ match b with | 0 => -u 2 | 1 => -u 3 | 2 => u 0 | 3 => u 1
    let dnum : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      match b with | 0 => -(EuclideanSpace.proj (𝕜 := ℝ) 2) | 1 => -(EuclideanSpace.proj (𝕜 := ℝ) 3) | 2 => EuclideanSpace.proj (𝕜 := ℝ) 0 | 3 => EuclideanSpace.proj (𝕜 := ℝ) 1
    have hnum_fd : HasFDerivAt num dnum y := by
      fin_cases b
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 3).hasFDerivAt.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
    have hp := fun i : Fin 4 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)
    let dD : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      (2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 + (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
      (2 * y 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 + (2 * y 3) • EuclideanSpace.proj (𝕜 := ℝ) 3
    have hden_fd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ 1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) dD y :=
      (((((hasFDerivAt_const (1 : ℝ) y).add ((hp 0).pow 2)).add ((hp 1).pow 2)).add ((hp 2).pow 2)).add ((hp 3).pow 2)).congr_fderiv (by ext v; simp [dD, pow_one])
    have hdnum_a : dnum (stdBasis 4 a) =
        (match b with | 0 => -(if a = 2 then (1 : ℝ) else 0) | 1 => -(if a = 3 then (1 : ℝ) else 0) | 2 => if a = 0 then (1 : ℝ) else 0 | 3 => if a = 1 then (1 : ℝ) else 0) := by
      fin_cases b <;> fin_cases a <;> simp [dnum, stdBasis_apply]
    have hden_inv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ (1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)⁻¹) ((-(D ^ 2)⁻¹) • dD) y :=
      ((hasFDerivAt_inv hD_pos.ne').comp y hden_fd).congr_fderiv (by ext v; simp [D]; ring)
    have hdiv_fd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ num u / (1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2))
        (D⁻¹ • dnum + (num y) • ((-(D ^ 2)⁻¹) • dD)) y := by
      simp_rw [div_eq_mul_inv]; exact (hnum_fd.mul hden_inv).congr_fderiv (by ext v; simp [D]; ring)
    have hfs_diff : DifferentiableAt ℝ ψ y :=
      (((fsOneForm 2).smooth_in_chart (chartAt _ y) (chart_mem_atlas _ y)).differentiableOn
        (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y (by simp [chartAt_self_eq])).differentiableAt (by simp [chartAt_self_eq])
    have hcomp := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (fun _ : Fin 1 ↦ stdBasis 4 b)).hasFDerivAt.comp y hfs_diff.hasFDerivAt
    have heq : (⇑(ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) ℝ (fun _ : Fin 1 ↦ stdBasis 4 b)) ∘ ψ) =
        fun u ↦ num u / (1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := funext fun u ↦ hcomp_a u b
    have hu : (fderiv ℝ ψ y (stdBasis 4 a)) (fun _ ↦ stdBasis 4 b) = (D⁻¹ • dnum + (num y) • ((-(D ^ 2)⁻¹) • dD)) (stdBasis 4 a) :=
      congrArg (· (stdBasis 4 a)) (hcomp.unique (heq ▸ hdiv_fd))
    rw [hu]
    change D⁻¹ * dnum (stdBasis 4 a) + num y * (-(D ^ 2)⁻¹ * dD (stdBasis 4 a)) = _
    rw [hdnum_a, show dD (stdBasis 4 a) = 2 * y a by fin_cases a <;> simp [dD, stdBasis_apply]]; dsimp only [num]; field_simp [hD_pos.ne']; ring
  have hd2_apply : ∀ (a b : Fin 4), extDeriv (fsOneForm 2) y ![stdBasis 4 a, stdBasis 4 b] =
        (fderiv ℝ ψ y (stdBasis 4 a)) (fun _ ↦ stdBasis 4 b) - (fderiv ℝ ψ y (stdBasis 4 b)) (fun _ ↦ stdBasis 4 a) := fun a b ↦ by
    dsimp only [extDeriv, extDerivPointwise, euclidExtDeriv, extDerivWithin, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    change (fderiv ℝ ψ y (stdBasis 4 a)) (Fin.removeNth 0 ![stdBasis 4 a, stdBasis 4 b]) +
      -((fderiv ℝ ψ y (stdBasis 4 b)) (Fin.removeNth 1 ![stdBasis 4 a, stdBasis 4 b])) = _
    rw [show Fin.removeNth (0 : Fin 2) ![stdBasis 4 a, stdBasis 4 b] = fun _ : Fin 1 ↦ stdBasis 4 b by ext i; fin_cases i; rfl,
      show Fin.removeNth (1 : Fin 2) ![stdBasis 4 a, stdBasis 4 b] = fun _ : Fin 1 ↦ stdBasis 4 a by ext i; fin_cases i; rfl]; ring
  have hw_eq : DiffForm.wedge (extDeriv (fsOneForm 2)) (extDeriv (fsOneForm 2)) y (stdBasis 4) =
      2 * (extDeriv (fsOneForm 2) y ![stdBasis 4 0, stdBasis 4 1] * extDeriv (fsOneForm 2) y ![stdBasis 4 2, stdBasis 4 3] -
           extDeriv (fsOneForm 2) y ![stdBasis 4 0, stdBasis 4 2] * extDeriv (fsOneForm 2) y ![stdBasis 4 1, stdBasis 4 3] +
           extDeriv (fsOneForm 2) y ![stdBasis 4 0, stdBasis 4 3] * extDeriv (fsOneForm 2) y ![stdBasis 4 1, stdBasis 4 2]) :=
    altWedge_two_two_self ((extDeriv (fsOneForm 2) y).compContinuousLinearMap (modelToTangent (𝓡 4) y).toContinuousLinearMap) (stdBasis 4)
  rw [hw_eq, hd2_apply 0 1, hd2_apply 2 3, hd2_apply 0 2, hd2_apply 1 3, hd2_apply 0 3, hd2_apply 1 2,
    hfd_comp 0 1, hfd_comp 1 0, hfd_comp 2 3, hfd_comp 3 2, hfd_comp 0 2, hfd_comp 2 0,
    hfd_comp 1 3, hfd_comp 3 1, hfd_comp 0 3, hfd_comp 3 0, hfd_comp 1 2, hfd_comp 2 1]
  simp only [Fin.reduceEq, ↓reduceIte]; field_simp [hD_pos.ne', Real.pi_ne_zero]; dsimp only [D]; ring

/-- **Nonzero Chern–Weil witness on `ℂℙ²`:** `∫_{ℂℙ²} p₁(fubiniStudyConnection 2) = 1`. -/
theorem integralForm_cp2_fubiniStudy_p1 :
    integralForm (𝓡 4) (stdBasis 4) cpOrientedAtlas2 (firstPontryaginForm (fubiniStudyConnection 2)) = 1 := by
  obtain ⟨hint4, hval4⟩ := integral_radial_R4
  have hint_p1 : IntegrableOn
      (fun y ↦ (formInChart (𝓡 4) (firstPontryaginForm (fubiniStudyConnection 2)) (cpAffineChart 2 0) y) (stdBasis 4))
      (cpAffineChart 2 0).target volume := by
    simp_rw [formInChart_cp2_p1, show ∀ y : EuclideanSpace ℝ (Fin 4),
      -(2 / Real.pi ^ 2) / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3 =
      -(2 / Real.pi ^ 2) * (1 / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3) by intro y; ring]
    rw [show (cpAffineChart 2 0).target = Set.univ from rfl, integrableOn_univ]; exact hint4.const_mul _
  rw [integralForm_eq_chartIntegral_of_ae_cover cpOrientedAtlas2 (i₀ := (0 : Fin 3)) _
    (fun j ↦ volume_cpChartSource_diff_zero (n := 2) (by decide) j) hint_p1]
  simp only [chartIntegral, cpOrientedAtlas2, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    show ((cpAffineChart 2 0).extend (𝓡 4)).target = Set.univ by ext y; simp [cpAffineChart], setIntegral_univ, formInChart_cp2_p1]
  rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦ -(2 / Real.pi ^ 2) / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3) =
      fun y ↦ -(2 / Real.pi ^ 2) * (1 / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ^ 3) from funext fun y ↦ by ring,
    integral_const_mul, hval4]; field_simp [Real.pi_ne_zero]

/-- The Fubini–Study first Pontryagin class `[p₁(fubiniStudyConnection 2)]` is nonzero in `H⁴_{dR}(ℂℙ²)`. -/
theorem firstPontryaginClass_cp2_fubiniStudy_ne_zero :
    firstPontryaginClass (fubiniStudyConnection 2) ≠ 0 := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (3 + 1))) (ComplexProjManifold 2) := instChartedSpaceCP2
  let _ : IsManifold (𝓡 (3 + 1)) ∞ (ComplexProjManifold 2) := instIsManifoldCP2
  exact deRhamMk_ne_zero_of_integral_ne_zero (d := 3) cpOrientedAtlas2 _ _ (by rw [integralForm_cp2_fubiniStudy_p1]; norm_num)

/-- **Whitney sum witness on `ℂℙ²`:** `∫_{ℂℙ²} p₁(∇_FS ⊕ ∇_FS ⊕ ∇_FS) = 3`. -/
theorem integralForm_cp2_three_fubiniStudy_p1 :
    integralForm (𝓡 4) (stdBasis 4) cpOrientedAtlas2
      (firstPontryaginForm (directSumConnection (fubiniStudyConnection 2)
        (directSumConnection (fubiniStudyConnection 2) (fubiniStudyConnection 2)))) = 3 := by
  rw [firstPontryaginForm_directSum, firstPontryaginForm_directSum,
    integralForm_add (𝓡 4) (stdBasis 4) (isClosed_range_euclidean 4),
    integralForm_add (𝓡 4) (stdBasis 4) (isClosed_range_euclidean 4), integralForm_cp2_fubiniStudy_p1]; norm_num

end FubiniStudyWitnesses

end SymmetryPhysics.Topology.GeometricBordism
