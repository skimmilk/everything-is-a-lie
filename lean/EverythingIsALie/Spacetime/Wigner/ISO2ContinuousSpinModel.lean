/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.ISO2BochnerSNAG

/-!
# Positive-Radius Continuous-Spin Cyclic Model for Irreducible `ISO(2)` Representations

1. **Circle Chart & Haar Uniqueness (`circleChart`, `circleChartInv`,
   `isAddRightInvariant_prob_eq_circleHaar`):** Measurable circle parametrization
   `θ ↦ ρ · toCircle θ` and Tonelli uniqueness of translation-invariant probability measures on
   `AddCircle (2π)`.
2. **Cyclic Spectral Isometry (`circleSpectralIso`):** Extends the simple-function spectral
   calculus `f ↦ ∑ a • Q.E (circleChartInv ρ ⁻¹' (f ⁻¹' {a})) v₀` to a linear isometry
   `Lp ℂ 2 μ₀ →ₗᵢ[ℂ] K` (parameterized by a general finite measure `μ₀`).
3. **Positive-Radius Continuous-Spin Model (`iso2_irred_pos_radius`):** For any irreducible
   strongly continuous unitary `ISO(2)` representation whose translation PVM concentrates on
   `{z : ℂ | ‖z‖ = ρ}` (`ρ > 0`), proves `Q.spectralMeasure v₀ = CircleHaar.map (circleChart ρ)`,
   twists `circleSpectralIso` by `fourier (-n₀)` to align the `U(1)` weight with `ε : Fin 2`, and
   extracts an explicit unitary equivalence `K ≃ₗᵢ[ℂ] ContinuousSpinFiber` intertwining `σ₀` with
   `iso2ContinuousSpinRep ρ ε`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex MeasureTheory Filter Topology Function MackeyMassless
open scoped InnerProductSpace ENNReal Topology MackeyMassless

noncomputable section

private local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private local instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

/-! ### Section 1: Circle Chart, Inverse & Haar Uniqueness -/

/-- Parametrization `θ ↦ ρ · e^{iθ}` of the circle `{z : ℂ | ‖z‖ = ρ}`. -/
def circleChart (ρ : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  (ρ : ℂ) * (AddCircle.toCircle θ : ℂ)

private def mkCircle (z : ℂ) (hz : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩

/-- Measurable left-inverse of `circleChart ρ` on `{z : ℂ | ‖z‖ = ρ}` (`0` elsewhere). -/
def circleChartInv (ρ : ℝ) (z : ℂ) : AddCircle (2 * Real.pi) := open Classical in
  if hz : ‖z‖ = ρ ∧ 0 < ρ then
    AddCircle.homeomorphCircle'.symm (mkCircle (((ρ⁻¹ : ℝ) : ℂ) * z) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz.2.le), hz.1, inv_mul_cancel₀ hz.2.ne']))
  else 0

lemma continuous_circleChart (ρ : ℝ) : Continuous (circleChart ρ) :=
  continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)

lemma circleChart_norm {ρ : ℝ} (hρ : 0 < ρ) (θ : AddCircle (2 * Real.pi)) :
    ‖circleChart ρ θ‖ = ρ := by
  dsimp [circleChart]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Circle.norm_coe, mul_one]

private lemma toCircle_eq_hc (θ : AddCircle (2 * Real.pi)) :
    AddCircle.toCircle θ = AddCircle.homeomorphCircle' θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x => rw [AddCircle.toCircle_apply_mk, AddCircle.homeomorphCircle'_apply_mk, div_self Real.two_pi_pos.ne', one_mul]

lemma circleChartInv_circleChart {ρ : ℝ} (hρ : 0 < ρ) (θ : AddCircle (2 * Real.pi)) :
    circleChartInv ρ (circleChart ρ θ) = θ := by
  have hz : ‖circleChart ρ θ‖ = ρ ∧ 0 < ρ := ⟨circleChart_norm hρ θ, hρ⟩
  unfold circleChartInv; rw [dif_pos hz]
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  rw [toCircle_eq_hc, AddCircle.homeomorphCircle'.apply_symm_apply]
  apply Subtype.ext; change ((ρ⁻¹ : ℝ) : ℂ) * ((ρ : ℂ) * (AddCircle.toCircle θ : ℂ)) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]

lemma circleChart_circleChartInv {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ = ρ) :
    circleChart ρ (circleChartInv ρ z) = z := by
  have hcond : ‖z‖ = ρ ∧ 0 < ρ := ⟨hz, hρ⟩
  unfold circleChart circleChartInv; rw [dif_pos hcond, toCircle_eq_hc, AddCircle.homeomorphCircle'.apply_symm_apply]
  change (ρ : ℂ) * (((ρ⁻¹ : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]

private lemma measurable_of_isInducing_circle {X : Type*} [MeasurableSpace X] {f : X → Circle}
    (hf : Measurable fun x => (f x : ℂ)) : Measurable f := by
  have hgen : ∀ [m : MeasurableSpace Circle], BorelSpace Circle → Measurable[_, m] f := by
    intro m hB; have hme : m = borel Circle := hB.measurable_eq; subst hme
    refine measurable_generateFrom fun s hs => ?_
    obtain ⟨t, ht, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hs; exact hf ht.measurableSet
  exact hgen instBorelSpaceCircle

lemma measurable_circleChartInv (ρ : ℝ) : Measurable (circleChartInv ρ) := by
  classical
  by_cases hρ : 0 < ρ
  · let proj : ℂ → Circle := fun z => if hz : ‖z‖ = ρ then
      mkCircle (((ρ⁻¹ : ℝ) : ℂ) * z) (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), hz, inv_mul_cancel₀ hρ.ne'])
      else 1
    have hproj_val : Measurable fun z : ℂ => (proj z : ℂ) := by
      have heq : (fun z : ℂ => (proj z : ℂ)) = fun z => if z ∈ {w : ℂ | ‖w‖ = ρ} then ((ρ⁻¹ : ℝ) : ℂ) * z else 1 :=
        funext fun z => by by_cases hz : ‖z‖ = ρ <;> simp [proj, mkCircle, hz]
      rw [heq]; exact Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
        (measurable_const.mul measurable_id) measurable_const
    have heq : circleChartInv ρ = fun z => if z ∈ {w : ℂ | ‖w‖ = ρ} then AddCircle.homeomorphCircle'.symm (proj z) else 0 :=
      funext fun z => by by_cases hz : ‖z‖ = ρ <;> simp [circleChartInv, proj, hz, hρ]
    rw [heq]; exact Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
      (AddCircle.homeomorphCircle'.symm.continuous.measurable.comp (measurable_of_isInducing_circle hproj_val)) measurable_const
  · have heq : circleChartInv ρ = fun _ => 0 := funext fun z => by simp [circleChartInv, hρ]
    rw [heq]; exact measurable_const

lemma iso2AngleShift_one_eq : iso2AngleShift 1 = 0 :=
  AddCircle.injective_toCircle Real.two_pi_pos.ne' (by
    rw [toCircle_eq_hc, show iso2AngleShift 1 = AddCircle.homeomorphCircle'.symm ((1 : Circle)⁻¹ ^ 2) from rfl,
      AddCircle.homeomorphCircle'.apply_symm_apply]; simp)

private lemma iso2AngleShift_surjective : Function.Surjective iso2AngleShift := fun α => by
  induction α using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨Circle.exp (-x / 2), AddCircle.injective_toCircle Real.two_pi_pos.ne' ?_⟩
    rw [toCircle_eq_hc, show iso2AngleShift (Circle.exp (-x / 2)) = AddCircle.homeomorphCircle'.symm ((Circle.exp (-x / 2))⁻¹ ^ 2) from rfl,
      AddCircle.homeomorphCircle'.apply_symm_apply]
    apply Subtype.ext; rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul,
      Circle.coe_pow, Circle.coe_inv_eq_conj, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma circleChart_add_angleShift (ρ : ℝ) (θ : AddCircle (2 * Real.pi)) (u : Circle) :
    circleChart ρ (θ + iso2AngleShift u) = ((u⁻¹ : Circle) : ℂ) ^ 2 * circleChart ρ θ := by
  have hshift : AddCircle.toCircle (iso2AngleShift u) = u⁻¹ ^ 2 := by
    rw [toCircle_eq_hc]; exact AddCircle.homeomorphCircle'.apply_symm_apply _
  dsimp [circleChart]; rw [AddCircle.toCircle_add, Circle.coe_mul, hshift, Circle.coe_pow, Circle.coe_inv]; ring

private lemma isAddRightInvariant_prob_eq_circleHaar {μ : Measure (AddCircle (2 * Real.pi))}
    [IsProbabilityMeasure μ]
    (hinv : ∀ (α : AddCircle (2 * Real.pi)) (t : Set (AddCircle (2 * Real.pi))),
      MeasurableSet t → μ ((· + α) ⁻¹' t) = μ t) : μ = CircleHaar := by
  refine Measure.ext fun t ht => ?_
  let f : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) → ℝ≥0∞ := fun α θ => t.indicator 1 (θ + α)
  have hf_m : Measurable (Function.uncurry f) :=
    (measurable_const.indicator ht).comp (continuous_snd.add continuous_fst).measurable
  have hswap := lintegral_lintegral_swap (μ := CircleHaar) (ν := μ) hf_m.aemeasurable
  have hL : ∫⁻ α, ∫⁻ θ, f α θ ∂μ ∂CircleHaar = μ t := by
    have h1 (α : AddCircle (2 * Real.pi)) : ∫⁻ θ, f α θ ∂μ = μ t := by
      have heq : (fun θ => f α θ) = ((· + α) ⁻¹' t).indicator 1 := funext fun θ => by
        by_cases h : θ + α ∈ t <;> simp [f, Set.indicator, h]
      rw [heq, lintegral_indicator_one ((continuous_add_const α).measurable ht), hinv α t ht]
    simp_rw [h1]; simp
  have hR : ∫⁻ θ, ∫⁻ α, f α θ ∂CircleHaar ∂μ = CircleHaar t := by
    have h1 (θ : AddCircle (2 * Real.pi)) : ∫⁻ α, f α θ ∂CircleHaar = CircleHaar t := by
      have heq : (fun α => f α θ) = ((θ + ·) ⁻¹' t).indicator 1 := funext fun α => by
        by_cases h : θ + α ∈ t <;> simp [f, Set.indicator, h]
      rw [heq, lintegral_indicator_one ((continuous_const_add θ).measurable ht),
        (measurePreserving_add_left CircleHaar θ).measure_preimage ht.nullMeasurableSet]
    simp_rw [h1]; simp
  rw [hL, hR] at hswap; exact hswap

/-! ### Section 2: Circle Cyclic Spectral Isometry -/

section CircleSpectral
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def circleSimpleSubmodule (μ₀ : Measure (AddCircle (2 * Real.pi))) : Submodule ℂ (Lp ℂ 2 μ₀) where
  carrier := (Lp.simpleFunc ℂ 2 μ₀ : Set (Lp ℂ 2 μ₀))
  add_mem' := AddSubgroup.add_mem _
  zero_mem' := AddSubgroup.zero_mem _
  smul_mem' c x hx := by
    let : Module ℂ (Lp.simpleFunc ℂ 2 μ₀) := Lp.simpleFunc.module
    exact (c • (⟨x, hx⟩ : Lp.simpleFunc ℂ 2 μ₀)).2

private lemma denseRange_circleSimpleSubmodule (μ₀ : Measure (AddCircle (2 * Real.pi))) :
    DenseRange (circleSimpleSubmodule μ₀).subtypeL := by
  have hset : Set.range (circleSimpleSubmodule μ₀).subtypeL = (Lp.simpleFunc ℂ 2 μ₀ : Set (Lp ℂ 2 μ₀)) :=
    Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [DenseRange, hset]; exact Lp.simpleFunc.dense (by norm_num)

private def circleSfEval (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K) (f : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) : K :=
  ∑ a ∈ f.range, a • Q.E (circleChartInv ρ ⁻¹' (f ⁻¹' {a})) v₀

private lemma circleSfEval_inner {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀)
    (f g : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) :
    ⟪circleSfEval Q ρ v₀ f, circleSfEval Q ρ v₀ g⟫_ℂ = ∫ θ, ⟪f θ, g θ⟫_ℂ ∂μ₀ := by
  have hE_inner (s t : Set (AddCircle (2 * Real.pi))) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ⟪Q.E (circleChartInv ρ ⁻¹' s) v₀, Q.E (circleChartInv ρ ⁻¹' t) v₀⟫_ℂ = ((μ₀.real (s ∩ t) : ℝ) : ℂ) := by
    have hsm := (measurable_circleChartInv ρ) hs; have htm := (measurable_circleChartInv ρ) ht
    have hstm := (measurable_circleChartInv ρ) (hs.inter ht)
    rw [← ContinuousLinearMap.adjoint_inner_right (Q.E _), Q.selfAdj hsm, ← ContinuousLinearMap.comp_apply,
      ← Q.inter hsm htm, ← Set.preimage_inter, Q.inner_apply_self hstm v₀, ← hμ,
      Measure.real, Measure.map_apply (measurable_circleChartInv ρ) (hs.inter ht),
      Q.spectralMeasure_apply v₀ hstm, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hlhs : ⟪circleSfEval Q ρ v₀ f, circleSfEval Q ρ v₀ g⟫_ℂ =
      ∑ a ∈ f.range, ∑ b ∈ g.range, ((μ₀.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) : ℝ) : ℂ) * (starRingEnd ℂ a * b) := by
    dsimp only [circleSfEval]; rw [sum_inner]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right, hE_inner _ _ (f.measurableSet_fiber a) (g.measurableSet_fiber b)]; ring
  have hpt (θ : AddCircle (2 * Real.pi)) : ⟪f θ, g θ⟫_ℂ =
      ∑ a ∈ f.range, ∑ b ∈ g.range, (f ⁻¹' {a} ∩ g ⁻¹' {b}).indicator (fun _ => starRingEnd ℂ a * b) θ := by
    rw [Finset.sum_eq_single (f θ) (fun a _ ha => Finset.sum_eq_zero fun b _ =>
        Set.indicator_of_notMem (fun h => ha h.1.symm) _) (fun h => absurd (f.mem_range_self θ) h),
      Finset.sum_eq_single (g θ) (fun b _ hb => Set.indicator_of_notMem (fun h => hb h.2.symm) _)
        (fun h => absurd (g.mem_range_self θ) h),
      Set.indicator_of_mem (show θ ∈ f ⁻¹' {f θ} ∩ g ⁻¹' {g θ} from ⟨rfl, rfl⟩)]
    simp [RCLike.inner_apply, mul_comm]
  have hint (a b : ℂ) : Integrable ((f ⁻¹' {a} ∩ g ⁻¹' {b}).indicator fun _ => starRingEnd ℂ a * b) μ₀ :=
    (integrable_const _).indicator ((f.measurableSet_fiber a).inter (g.measurableSet_fiber b))
  rw [hlhs]; simp_rw [hpt]; rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [integral_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_indicator_const _ ((f.measurableSet_fiber a).inter (g.measurableSet_fiber b)), Complex.real_smul]

private lemma circleSfEval_ae {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀)
    {f g : SimpleFunc (AddCircle (2 * Real.pi)) ℂ} (h : f =ᵐ[μ₀] g) :
    circleSfEval Q ρ v₀ f = circleSfEval Q ρ v₀ g := by
  apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, circleSfEval_inner Q ρ v₀ hμ,
    circleSfEval_inner Q ρ v₀ hμ, circleSfEval_inner Q ρ v₀ hμ, circleSfEval_inner Q ρ v₀ hμ,
    integral_congr_ae (h.mono fun θ hθ => by rw [hθ] : ∀ᵐ θ ∂_, ⟪f θ, g θ⟫_ℂ = ⟪g θ, g θ⟫_ℂ),
    integral_congr_ae (h.mono fun θ hθ => by rw [hθ] : ∀ᵐ θ ∂_, ⟪f θ, f θ⟫_ℂ = ⟪g θ, g θ⟫_ℂ),
    integral_congr_ae (h.mono fun θ hθ => by rw [hθ] : ∀ᵐ θ ∂_, ⟪g θ, f θ⟫_ℂ = ⟪g θ, g θ⟫_ℂ)]; ring

private lemma circleSfEval_int {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (u v : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) : Integrable (fun θ => ⟪u θ, v θ⟫_ℂ) μ₀ :=
  SimpleFunc.integrable_of_isFiniteMeasure ((u.pair v).map fun z : ℂ × ℂ => ⟪z.1, z.2⟫_ℂ)

private lemma circleSfEval_add {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀)
    (f g : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) :
    circleSfEval Q ρ v₀ (f + g) = circleSfEval Q ρ v₀ f + circleSfEval Q ρ v₀ g := by
  apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hL (u : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) : ∫ θ, ⟪(f + g) θ, u θ⟫_ℂ ∂μ₀ =
      (∫ θ, ⟪f θ, u θ⟫_ℂ ∂μ₀) + ∫ θ, ⟪g θ, u θ⟫_ℂ ∂μ₀ := by
    rw [← integral_add (circleSfEval_int f u) (circleSfEval_int g u)]
    exact integral_congr_ae (ae_of_all _ fun θ => by simp [SimpleFunc.coe_add]; ring)
  have hR (u : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) : ∫ θ, ⟪u θ, (f + g) θ⟫_ℂ ∂μ₀ =
      (∫ θ, ⟪u θ, f θ⟫_ℂ ∂μ₀) + ∫ θ, ⟪u θ, g θ⟫_ℂ ∂μ₀ := by
    rw [← integral_add (circleSfEval_int u f) (circleSfEval_int u g)]
    exact integral_congr_ae (ae_of_all _ fun θ => by simp [SimpleFunc.coe_add]; ring)
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    circleSfEval_inner Q ρ v₀ hμ, hL, hR]; ring

private lemma circleSfEval_smul {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀)
    (c : ℂ) (f : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) :
    circleSfEval Q ρ v₀ (c • f) = c • circleSfEval Q ρ v₀ f := by
  apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hL (u : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) : ∫ θ, ⟪(c • f) θ, u θ⟫_ℂ ∂μ₀ =
      starRingEnd ℂ c * ∫ θ, ⟪f θ, u θ⟫_ℂ ∂μ₀ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun θ => by simp; ring)
  have hR (u : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) : ∫ θ, ⟪u θ, (c • f) θ⟫_ℂ ∂μ₀ =
      c * ∫ θ, ⟪u θ, f θ⟫_ℂ ∂μ₀ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun θ => by simp; ring)
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    circleSfEval_inner Q ρ v₀ hμ, hL, hR]; ring

private lemma circleSfEval_norm {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀) (x : circleSimpleSubmodule μ₀) :
    ‖circleSfEval Q ρ v₀ (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩)‖ = ‖x‖ := by
  let sf := Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩
  have hsq : ‖circleSfEval Q ρ v₀ sf‖ ^ 2 = ‖(x : Lp ℂ 2 μ₀)‖ ^ 2 := by
    have h1 := congr_arg (RCLike.re (K := ℂ)) (circleSfEval_inner Q ρ v₀ hμ sf sf)
    rw [← integral_re (circleSfEval_int sf sf)] at h1; simp only [inner_self_eq_norm_sq] at h1
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (x : Lp ℂ 2 μ₀) (x : Lp ℂ 2 μ₀))
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi; simp only [inner_self_eq_norm_sq] at hi
    rw [h1, hi]
    exact integral_congr_ae ((Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩).mono fun θ hθ => by dsimp only; rw [hθ])
  have hx_norm : ‖x‖ = ‖(x : Lp ℂ 2 μ₀)‖ := rfl
  rw [hx_norm]; nlinarith [norm_nonneg (circleSfEval Q ρ v₀ sf), norm_nonneg (x : Lp ℂ 2 μ₀)]

private def circleSimpleIso {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀) :
    circleSimpleSubmodule μ₀ →ₗᵢ[ℂ] K where
  toFun := fun x => circleSfEval Q ρ v₀ (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩)
  map_add' := fun x y => by
    rw [← circleSfEval_add Q ρ v₀ hμ]; refine circleSfEval_ae Q ρ v₀ hμ ?_
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨(x + y).1, (x + y).2⟩, Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩,
      Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨y.1, y.2⟩, Lp.coeFn_add (x : Lp ℂ 2 μ₀) (y : Lp ℂ 2 μ₀)] with θ h1 h2 h3 h4
    change (Lp.simpleFunc.toSimpleFunc ⟨(x + y).1, (x + y).2⟩) θ = (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩) θ + (Lp.simpleFunc.toSimpleFunc ⟨y.1, y.2⟩) θ
    rw [h1, h2, h3]; exact h4
  map_smul' := fun c x => by
    rw [RingHom.id_apply, ← circleSfEval_smul Q ρ v₀ hμ]; refine circleSfEval_ae Q ρ v₀ hμ ?_
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨(c • x).1, (c • x).2⟩, Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩,
      Lp.coeFn_smul c (x : Lp ℂ 2 μ₀)] with θ h1 h2 h3
    change (Lp.simpleFunc.toSimpleFunc ⟨(c • x).1, (c • x).2⟩) θ = c • (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩) θ
    rw [h1, h2]; exact h3
  norm_map' := circleSfEval_norm Q ρ v₀ hμ

private def circleSpectralIso {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀) :
    Lp ℂ 2 μ₀ →ₗᵢ[ℂ] K :=
  let φCLM := (circleSimpleIso Q ρ v₀ hμ).toContinuousLinearMap
  let ΦCLM : Lp ℂ 2 μ₀ →L[ℂ] K := φCLM.extend (circleSimpleSubmodule μ₀).subtypeL
  { toLinearMap := ΦCLM.toLinearMap
    norm_map' := fun f => (isClosed_eq ΦCLM.continuous.norm continuous_norm).closure_subset_iff.mpr
      (by rintro _ ⟨x, rfl⟩
          change ‖(φCLM.extend (circleSimpleSubmodule μ₀).subtypeL) ((circleSimpleSubmodule μ₀).subtypeL x)‖ = ‖(x : Lp ℂ 2 μ₀)‖
          rw [φCLM.extend_eq (denseRange_circleSimpleSubmodule μ₀) (Isometry.isUniformInducing fun _ _ => rfl) x]
          exact circleSfEval_norm Q ρ v₀ hμ x) (denseRange_circleSimpleSubmodule μ₀ f) }

private lemma circleSpectralIso_apply_simple {μ₀ : Measure (AddCircle (2 * Real.pi))} [IsFiniteMeasure μ₀]
    (Q : ComplexPVM K) (ρ : ℝ) (v₀ : K)
    (hμ : (Q.spectralMeasure v₀).map (circleChartInv ρ) = μ₀) (x : circleSimpleSubmodule μ₀) :
    circleSpectralIso Q ρ v₀ hμ (x : Lp ℂ 2 μ₀) =
      circleSfEval Q ρ v₀ (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩) :=
  ContinuousLinearMap.extend_eq _ (denseRange_circleSimpleSubmodule μ₀) (Isometry.isUniformInducing fun _ _ => rfl) x

end CircleSpectral

/-! ### Section 3: Positive-Radius Case (`ρ > 0`) — Continuous-Spin Model -/

/-- When the translation PVM concentrates on a circle of radius `ρ > 0`, an irreducible unitary
`ISO(2)` representation is unitarily equivalent to `iso2ContinuousSpinRep ρ ε` for some `ε : Fin 2`. -/
theorem iso2_irred_pos_radius {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hcont : ∀ v : K, Continuous fun g : ISO2 => σ₀ g v)
    (hirr : IsUnitaryIrreducible σ₀) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : (iso2TransPVM σ₀ fun v => (hcont v).comp continuous_iso2Trans_map).E {z : ℂ | ‖z‖ = ρ} = 1) :
    ∃ ε : Fin 2, Nonempty { W : K ≃ₗᵢ[ℂ] ContinuousSpinFiber // ∀ g v, W (σ₀ g v) = iso2ContinuousSpinRep ρ ε g (W v) } := by
  classical
  have : Nontrivial K := hirr.1
  let htr : ∀ v : K, Continuous fun w : ℂ => σ₀ (iso2Trans w) v := fun v => (hcont v).comp continuous_iso2Trans_map
  let Q := iso2TransPVM σ₀ htr
  let Sρ : Set ℂ := {z : ℂ | ‖z‖ = ρ}
  have hSρ_m : MeasurableSet Sρ := (isClosed_eq continuous_norm continuous_const).measurableSet
  obtain ⟨m, v₀, hv₀_norm, hv₀_rot⟩ := exists_iso2Rot_eigenvector σ₀ fun v => (hcont v).comp continuous_iso2Rot
  let ε : Fin 2 := if Even m then 0 else 1
  let n₀ : ℤ := ((ε.1 : ℤ) - m) / 2
  have hm_eq : m = (ε.1 : ℤ) - 2 * n₀ := by
    dsimp only [ε, n₀]; split_ifs with he
    · obtain ⟨k, rfl⟩ := he; simp; omega
    · rw [Int.not_even_iff_odd] at he; obtain ⟨k, rfl⟩ := he; simp; omega
  have hE_rot (u : Circle) {t : Set (AddCircle (2 * Real.pi))} (ht : MeasurableSet t) :
      Q.E ((fun z : ℂ => (u : ℂ) ^ 2 * z) '' (circleChartInv ρ ⁻¹' t)) =
        Q.E (circleChartInv ρ ⁻¹' ((· + iso2AngleShift u) ⁻¹' t)) := by
    have hA_m : MeasurableSet ((fun z : ℂ => (u : ℂ) ^ 2 * z) '' (circleChartInv ρ ⁻¹' t)) := by
      rw [rotZ_image_eq_preimage]; exact (continuous_const_mul (((u⁻¹ : Circle) : ℂ) ^ 2)).measurable ((measurable_circleChartInv ρ) ht)
    have hB_m : MeasurableSet (circleChartInv ρ ⁻¹' ((· + iso2AngleShift u) ⁻¹' t)) :=
      (measurable_circleChartInv ρ) ((continuous_add_const _).measurable ht)
    have hinter : ((fun z : ℂ => (u : ℂ) ^ 2 * z) '' (circleChartInv ρ ⁻¹' t)) ∩ Sρ =
        (circleChartInv ρ ⁻¹' ((· + iso2AngleShift u) ⁻¹' t)) ∩ Sρ := Set.ext fun z => by
      simp only [Set.mem_inter_iff, rotZ_image_eq_preimage, Set.mem_preimage]
      constructor <;> rintro ⟨h1, hz⟩ <;> refine ⟨?_, hz⟩
      · have h2 : ((u⁻¹ : Circle) : ℂ) ^ 2 * z = circleChart ρ (circleChartInv ρ z + iso2AngleShift u) := by
          rw [circleChart_add_angleShift, circleChart_circleChartInv hρ hz]
        rwa [h2, circleChartInv_circleChart hρ] at h1
      · have h2 : ((u⁻¹ : Circle) : ℂ) ^ 2 * z = circleChart ρ (circleChartInv ρ z + iso2AngleShift u) := by
          rw [circleChart_add_angleShift, circleChart_circleChartInv hρ hz]
        rwa [h2, circleChartInv_circleChart hρ]
    calc Q.E ((fun z : ℂ => (u : ℂ) ^ 2 * z) '' (circleChartInv ρ ⁻¹' t))
        = Q.E ((fun z : ℂ => (u : ℂ) ^ 2 * z) '' (circleChartInv ρ ⁻¹' t)) ∘L Q.E Sρ := by rw [hρ1]; rfl
      _ = Q.E (((fun z : ℂ => (u : ℂ) ^ 2 * z) '' (circleChartInv ρ ⁻¹' t)) ∩ Sρ) := (Q.inter hA_m hSρ_m).symm
      _ = Q.E ((circleChartInv ρ ⁻¹' ((· + iso2AngleShift u) ⁻¹' t)) ∩ Sρ) := by rw [hinter]
      _ = Q.E (circleChartInv ρ ⁻¹' ((· + iso2AngleShift u) ⁻¹' t)) ∘L Q.E Sρ := Q.inter hB_m hSρ_m
      _ = Q.E (circleChartInv ρ ⁻¹' ((· + iso2AngleShift u) ⁻¹' t)) := by rw [hρ1]; rfl
  let μ₀ : Measure (AddCircle (2 * Real.pi)) := (Q.spectralMeasure v₀).map (circleChartInv ρ)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    rw [Measure.map_apply (measurable_circleChartInv ρ) MeasurableSet.univ, Set.preimage_univ,
      Q.spectralMeasure_univ v₀, hv₀_norm]; simp⟩
  have hμ₀_eq : μ₀ = CircleHaar := isAddRightInvariant_prob_eq_circleHaar fun α t ht => by
    obtain ⟨u, rfl⟩ := iso2AngleShift_surjective α
    have htm := (measurable_circleChartInv ρ) ht
    have htsm := (measurable_circleChartInv ρ) ((continuous_add_const (iso2AngleShift u)).measurable ht)
    rw [Measure.map_apply (measurable_circleChartInv ρ) ((continuous_add_const _).measurable ht),
      Measure.map_apply (measurable_circleChartInv ρ) ht,
      Q.spectralMeasure_apply v₀ htsm, Q.spectralMeasure_apply v₀ htm, ← hE_rot u ht, ← Q.covariant u htm]
    change ENNReal.ofReal (‖σ₀ (iso2Rot u) (Q.E (circleChartInv ρ ⁻¹' t) (σ₀ (iso2Rot u⁻¹) v₀))‖ ^ 2) = _
    rw [(σ₀ (iso2Rot u)).norm_map, hv₀_rot u⁻¹, map_smul, norm_smul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
  have hspec_v₀ : Q.spectralMeasure v₀ = CircleHaar.map (circleChart ρ) := by
    rw [← hμ₀_eq, Measure.map_map (continuous_circleChart ρ).measurable (measurable_circleChartInv ρ)]
    have hae_S : ∀ᵐ z ∂(Q.spectralMeasure v₀), z ∈ Sρ := by
      rw [ae_iff, show {z : ℂ | ¬ z ∈ Sρ} = Sρᶜ from rfl, Q.spectralMeasure_apply v₀ hSρ_m.compl,
        pvmC_compl Q.toComplexPVM hSρ_m, hρ1, sub_self]; simp
    have hae_comp : (circleChart ρ ∘ circleChartInv ρ) =ᵐ[Q.spectralMeasure v₀] id :=
      hae_S.mono fun z hz => circleChart_circleChartInv hρ hz
    rw [Measure.map_congr hae_comp, Measure.map_id]
  let Φ : ContinuousSpinFiber →ₗᵢ[ℂ] K := circleSpectralIso Q.toComplexPVM ρ v₀ hμ₀_eq
  have hΦ_rot (u : Circle) (f : ContinuousSpinFiber) :
      σ₀ (iso2Rot u) (Φ f) = ((u : ℂ) ^ m) • Φ (Lp.compMeasurePreservingₗᵢ ℂ (· + iso2AngleShift u) (measurePreserving_add_right CircleHaar _) f) := by
    let ShiftU : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber :=
      Lp.compMeasurePreservingₗᵢ ℂ (· + iso2AngleShift u) (measurePreserving_add_right CircleHaar _)
    refine (isClosed_eq ((σ₀ (iso2Rot u)).continuous.comp Φ.continuous)
      (continuous_const.smul (Φ.continuous.comp ShiftU.continuous))).closure_subset_iff.mpr ?_ (denseRange_circleSimpleSubmodule CircleHaar f)
    rintro _ ⟨x, rfl⟩
    let sf := Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩
    let sfU : SimpleFunc (AddCircle (2 * Real.pi)) ℂ := sf.comp (· + iso2AngleShift u) (continuous_add_const _).measurable
    have hmemU : MemLp (⇑sfU) 2 CircleHaar := MemLp.of_bound sfU.stronglyMeasurable.aestronglyMeasurable
      (sfU.range.sup' ⟨sfU 0, sfU.mem_range_self 0⟩ (fun a => ‖a‖))
      (ae_of_all _ fun θ => Finset.le_sup' (f := fun a => ‖a‖) (sfU.mem_range_self θ))
    let xU_lp : Lp.simpleFunc ℂ 2 CircleHaar := sfU.toLp hmemU
    let xU : circleSimpleSubmodule CircleHaar := ⟨xU_lp.1, xU_lp.2⟩
    have hxU_coe : (xU : ContinuousSpinFiber) =ᵐ[CircleHaar] sfU := by
      change (xU_lp : ContinuousSpinFiber) =ᵐ[CircleHaar] sfU
      rw [Lp.simpleFunc.toLp_eq_toLp]; exact hmemU.coeFn_toLp
    have hxU_eq : (xU : ContinuousSpinFiber) = ShiftU (x : ContinuousSpinFiber) := Lp.ext (by
      filter_upwards [hxU_coe, Lp.coeFn_compMeasurePreserving (x : ContinuousSpinFiber) (measurePreserving_add_right CircleHaar (iso2AngleShift u)),
        (measurePreserving_add_right CircleHaar (iso2AngleShift u)).quasiMeasurePreserving.ae_eq_comp (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩)] with θ ha hb hc
      change (xU : ContinuousSpinFiber) θ = (Lp.compMeasurePreserving (· + iso2AngleShift u) (measurePreserving_add_right CircleHaar (iso2AngleShift u)) (x : ContinuousSpinFiber)) θ
      rw [ha, hb]; exact hc)
    change σ₀ (iso2Rot u) (Φ (x : ContinuousSpinFiber)) = ((u : ℂ) ^ m) • Φ (ShiftU (x : ContinuousSpinFiber))
    rw [← hxU_eq, circleSpectralIso_apply_simple Q.toComplexPVM ρ v₀ hμ₀_eq x,
      circleSpectralIso_apply_simple Q.toComplexPVM ρ v₀ hμ₀_eq xU,
      circleSfEval_ae Q.toComplexPVM ρ v₀ hμ₀_eq ((Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨xU.1, xU.2⟩).trans hxU_coe)]
    have hrange : sfU.range = sf.range := by
      ext a; simp only [SimpleFunc.mem_range, sfU, SimpleFunc.coe_comp]
      exact ⟨fun ⟨θ, hθ⟩ => ⟨θ + iso2AngleShift u, hθ⟩, fun ⟨θ, hθ⟩ => ⟨θ - iso2AngleShift u, by simpa using hθ⟩⟩
    dsimp only [circleSfEval]; rw [map_sum, Finset.smul_sum, hrange]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_comm ((u : ℂ) ^ m) a]; congr 1
    have hcov := congr_arg (fun L : K →L[ℂ] K => L (σ₀ (iso2Rot u) v₀)) (Q.covariant u ((measurable_circleChartInv ρ) (sf.measurableSet_fiber a)))
    have hid : σ₀ (iso2Rot u⁻¹) (σ₀ (iso2Rot u) v₀) = v₀ := by
      rw [iso2_mul_apply, ← iso2Rot_mul, inv_mul_cancel]; exact congr_arg (fun L : K →ₗᵢ[ℂ] K => L v₀) (map_one σ₀)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hid] at hcov
    rw [hcov, hv₀_rot u, map_smul, hE_rot u (sf.measurableSet_fiber a)]; rfl
  have hΦ_trans (w : ℂ) (f : ContinuousSpinFiber) :
      σ₀ (iso2Trans w) (Φ f) = Φ (iso2ContinuousSpinRep ρ ε (iso2Trans w) f) := by
    let Mw := iso2ContinuousSpinRep ρ ε (iso2Trans w)
    have hinner_sf (g₁ g₂ : SimpleFunc (AddCircle (2 * Real.pi)) ℂ) :
        ⟪circleSfEval Q.toComplexPVM ρ v₀ g₁, σ₀ (iso2Trans w) (circleSfEval Q.toComplexPVM ρ v₀ g₂)⟫_ℂ =
          ∫ θ, ⟪g₁ θ, iso2Char ρ ε (iso2Trans w) θ * g₂ θ⟫_ℂ ∂CircleHaar := by
      have hE_tr (s t : Set (AddCircle (2 * Real.pi))) (hs : MeasurableSet s) (ht : MeasurableSet t) :
          ⟪Q.E (circleChartInv ρ ⁻¹' s) v₀, σ₀ (iso2Trans w) (Q.E (circleChartInv ρ ⁻¹' t) v₀)⟫_ℂ =
            ∫ θ in s ∩ t, iso2Char ρ ε (iso2Trans w) θ ∂CircleHaar := by
        have hsm := (measurable_circleChartInv ρ) hs; have htm := (measurable_circleChartInv ρ) ht
        have hstm := (measurable_circleChartInv ρ) (hs.inter ht)
        rw [← ContinuousLinearMap.adjoint_inner_right (Q.E _), Q.selfAdj hsm]
        have hcm := congr_arg (fun L : K →L[ℂ] K => L (Q.E (circleChartInv ρ ⁻¹' t) v₀)) (Q.comm_trans hsm w)
        change Q.E (circleChartInv ρ ⁻¹' s) (σ₀ (iso2Trans w) (Q.E (circleChartInv ρ ⁻¹' t) v₀)) =
            σ₀ (iso2Trans w) (Q.E (circleChartInv ρ ⁻¹' s) (Q.E (circleChartInv ρ ⁻¹' t) v₀)) at hcm
        rw [hcm, ← ContinuousLinearMap.comp_apply, ← Q.inter hsm htm, ← Set.preimage_inter,
          inner_trans_iso2TransPVM_self σ₀ htr w hstm v₀, hspec_v₀,
          setIntegral_map hstm (continuous_cexp_complex w).aestronglyMeasurable (continuous_circleChart ρ).measurable.aemeasurable]
        have hpre : circleChart ρ ⁻¹' (circleChartInv ρ ⁻¹' (s ∩ t)) = s ∩ t :=
          Set.ext fun θ => by simp [circleChartInv_circleChart hρ]
        rw [hpre]; refine setIntegral_congr_fun (hs.inter ht) fun θ _ => ?_
        simp only [iso2Char, iso2Trans, Circle.coe_one, one_pow, mul_one, circleChart]
        have hre : (starRingEnd ℂ w * ((ρ : ℂ) * (AddCircle.toCircle θ : ℂ))).re =
            ρ * (starRingEnd ℂ w * (AddCircle.toCircle θ : ℂ)).re := by
          rw [show starRingEnd ℂ w * ((ρ : ℂ) * (AddCircle.toCircle θ : ℂ)) =
            (ρ : ℂ) * (starRingEnd ℂ w * (AddCircle.toCircle θ : ℂ)) by ring, Complex.re_ofReal_mul]
        rw [hre]
      have hlhs : ⟪circleSfEval Q.toComplexPVM ρ v₀ g₁, σ₀ (iso2Trans w) (circleSfEval Q.toComplexPVM ρ v₀ g₂)⟫_ℂ =
          ∑ a ∈ g₁.range, ∑ b ∈ g₂.range,
            (starRingEnd ℂ a * b) * ∫ θ in g₁ ⁻¹' {a} ∩ g₂ ⁻¹' {b}, iso2Char ρ ε (iso2Trans w) θ ∂CircleHaar := by
        dsimp only [circleSfEval]; rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, inner_smul_left, inner_smul_right, hE_tr _ _ (g₁.measurableSet_fiber a) (g₂.measurableSet_fiber b)]; ring
      have hpt (θ : AddCircle (2 * Real.pi)) : ⟪g₁ θ, iso2Char ρ ε (iso2Trans w) θ * g₂ θ⟫_ℂ =
          ∑ a ∈ g₁.range, ∑ b ∈ g₂.range,
            (g₁ ⁻¹' {a} ∩ g₂ ⁻¹' {b}).indicator (fun φ => (starRingEnd ℂ a * b) * iso2Char ρ ε (iso2Trans w) φ) θ := by
        rw [Finset.sum_eq_single (g₁ θ) (fun a _ ha => Finset.sum_eq_zero fun b _ =>
            Set.indicator_of_notMem (fun h => ha h.1.symm) _) (fun h => absurd (g₁.mem_range_self θ) h),
          Finset.sum_eq_single (g₂ θ) (fun b _ hb => Set.indicator_of_notMem (fun h => hb h.2.symm) _)
            (fun h => absurd (g₂.mem_range_self θ) h),
          Set.indicator_of_mem (show θ ∈ g₁ ⁻¹' {g₁ θ} ∩ g₂ ⁻¹' {g₂ θ} from ⟨rfl, rfl⟩)]
        simp only [RCLike.inner_apply]; ring
      have hint (a b : ℂ) : Integrable ((g₁ ⁻¹' {a} ∩ g₂ ⁻¹' {b}).indicator
          fun φ => (starRingEnd ℂ a * b) * iso2Char ρ ε (iso2Trans w) φ) CircleHaar := by
        have hch : Integrable (fun φ => (starRingEnd ℂ a * b) * iso2Char ρ ε (iso2Trans w) φ) CircleHaar :=
          (integrable_const (‖starRingEnd ℂ a * b‖)).mono'
            ((continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
                (continuous_subtype_val.comp AddCircle.continuous_toCircle))))))).mul continuous_const))).aestronglyMeasurable
            (ae_of_all _ fun φ => by rw [norm_mul, iso2Char_norm, mul_one])
        exact hch.indicator ((g₁.measurableSet_fiber a).inter (g₂.measurableSet_fiber b))
      rw [hlhs]; simp_rw [hpt]; rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [integral_finsetSum _ fun b _ => hint a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_indicator ((g₁.measurableSet_fiber a).inter (g₂.measurableSet_fiber b)), integral_const_mul]
    have hinner_all (g f' : ContinuousSpinFiber) : ⟪Φ g, σ₀ (iso2Trans w) (Φ f')⟫_ℂ = ⟪g, Mw f'⟫_ℂ := by
      have h1 (x₁ : circleSimpleSubmodule CircleHaar) (f' : ContinuousSpinFiber) :
          ⟪Φ (x₁ : ContinuousSpinFiber), σ₀ (iso2Trans w) (Φ f')⟫_ℂ = ⟪(x₁ : ContinuousSpinFiber), Mw f'⟫_ℂ :=
        (isClosed_eq (continuous_const.inner ((σ₀ (iso2Trans w)).continuous.comp Φ.continuous))
          (continuous_const.inner Mw.continuous)).closure_subset_iff.mpr (by
            rintro _ ⟨x₂, rfl⟩
            change ⟪Φ (x₁ : ContinuousSpinFiber), σ₀ (iso2Trans w) (Φ (x₂ : ContinuousSpinFiber))⟫_ℂ = ⟪(x₁ : ContinuousSpinFiber), Mw (x₂ : ContinuousSpinFiber)⟫_ℂ
            rw [circleSpectralIso_apply_simple Q.toComplexPVM ρ v₀ hμ₀_eq x₁,
              circleSpectralIso_apply_simple Q.toComplexPVM ρ v₀ hμ₀_eq x₂, hinner_sf, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x₁.1, x₁.2⟩, Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x₂.1, x₂.2⟩,
              iso2ContinuousSpinOp_coeFn ρ ε (iso2Trans w) (x₂ : ContinuousSpinFiber)] with θ h1 h2 h3
            have h3' : (Mw (x₂ : ContinuousSpinFiber)) θ = iso2Char ρ ε (iso2Trans w) θ * (x₂ : ContinuousSpinFiber) θ := by
              have h3'' : (Mw (x₂ : ContinuousSpinFiber)) θ = iso2Char ρ ε (iso2Trans w) θ * (x₂ : ContinuousSpinFiber) (θ + iso2AngleShift (iso2Trans w).angle) := h3
              rw [h3'', show (iso2Trans w).angle = 1 from rfl, iso2AngleShift_one_eq, add_zero]
            rw [h1, h2, h3']) (denseRange_circleSimpleSubmodule CircleHaar f')
      exact (isClosed_eq (Φ.continuous.inner continuous_const) (continuous_id.inner continuous_const)).closure_subset_iff.mpr
        (by rintro _ ⟨x₁, rfl⟩; exact h1 x₁ f') (denseRange_circleSimpleSubmodule CircleHaar g)
    have hzero : ⟪σ₀ (iso2Trans w) (Φ f) - Φ (Mw f), σ₀ (iso2Trans w) (Φ f) - Φ (Mw f)⟫_ℂ = 0 := by
      have h1 : ⟪σ₀ (iso2Trans w) (Φ f), σ₀ (iso2Trans w) (Φ f)⟫_ℂ = ⟪f, f⟫_ℂ := by
        rw [(σ₀ (iso2Trans w)).inner_map_map, Φ.inner_map_map]
      have h2 : ⟪Φ (Mw f), Φ (Mw f)⟫_ℂ = ⟪f, f⟫_ℂ := by rw [Φ.inner_map_map, Mw.inner_map_map]
      have h3 : ⟪Φ (Mw f), σ₀ (iso2Trans w) (Φ f)⟫_ℂ = ⟪f, f⟫_ℂ := by rw [hinner_all, Mw.inner_map_map]
      have h4 : ⟪σ₀ (iso2Trans w) (Φ f), Φ (Mw f)⟫_ℂ = ⟪f, f⟫_ℂ := by
        rw [← inner_conj_symm, h3, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, map_pow, Complex.conj_ofReal]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  let fn0 : AddCircle (2 * Real.pi) → ℂ := fun θ => fourier (T := 2 * Real.pi) (-n₀) θ
  have hfn0_norm (θ : AddCircle (2 * Real.pi)) : ‖fn0 θ‖ = 1 := by simp [fn0, fourier_apply, Circle.norm_coe]
  have hfn0_mem (f : ContinuousSpinFiber) : MemLp (fun θ => fn0 θ * f θ) 2 CircleHaar :=
    ⟨(fourier (T := 2 * Real.pi) (-n₀)).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f),
      by rw [eLpNorm_congr_norm_ae (g := f) (ae_of_all _ fun θ => by rw [norm_mul, hfn0_norm, one_mul])]; exact Lp.eLpNorm_lt_top f⟩
  let T : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber :=
    { toLinearMap :=
        { toFun := fun f => (hfn0_mem f).toLp _
          map_add' := fun f₁ f₂ => Lp.ext (by
            filter_upwards [(hfn0_mem (f₁ + f₂)).coeFn_toLp, (hfn0_mem f₁).coeFn_toLp, (hfn0_mem f₂).coeFn_toLp,
              Lp.coeFn_add f₁ f₂, Lp.coeFn_add ((hfn0_mem f₁).toLp _) ((hfn0_mem f₂).toLp _)] with θ h12 h1 h2 ha1 ha2
            rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, mul_add])
          map_smul' := fun c f => Lp.ext (by
            filter_upwards [(hfn0_mem (c • f)).coeFn_toLp, (hfn0_mem f).coeFn_toLp, Lp.coeFn_smul c f,
              Lp.coeFn_smul c ((hfn0_mem f).toLp _)] with θ h1 h2 hs1 hs2
            rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring) }
      norm_map' := fun f => by
        change ‖(hfn0_mem f).toLp _‖ = ‖f‖; rw [Lp.norm_toLp, Lp.norm_def]
        exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun θ => by rw [norm_mul, hfn0_norm, one_mul])) }
  let Ψ : ContinuousSpinFiber →ₗᵢ[ℂ] K := Φ.comp T
  have hΨ_int (g : ISO2) (f : ContinuousSpinFiber) : σ₀ g (Ψ f) = Ψ (iso2ContinuousSpinRep ρ ε g f) := by
    have htr_T (w : ℂ) (χ : ContinuousSpinFiber) :
        iso2ContinuousSpinRep ρ ε (iso2Trans w) (T χ) = T (iso2ContinuousSpinRep ρ ε (iso2Trans w) χ) := Lp.ext (by
      filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε (iso2Trans w) (T χ), (hfn0_mem χ).coeFn_toLp,
        (hfn0_mem (iso2ContinuousSpinRep ρ ε (iso2Trans w) χ)).coeFn_toLp, iso2ContinuousSpinOp_coeFn ρ ε (iso2Trans w) χ] with θ h1 h2 h3 h4
      have h1' : (iso2ContinuousSpinRep ρ ε (iso2Trans w) (T χ)) θ = iso2Char ρ ε (iso2Trans w) θ * (T χ) (θ + iso2AngleShift (iso2Trans w).angle) := h1
      have h4' : (iso2ContinuousSpinRep ρ ε (iso2Trans w) χ) θ = iso2Char ρ ε (iso2Trans w) θ * χ (θ + iso2AngleShift (iso2Trans w).angle) := h4
      have h3' : (T (iso2ContinuousSpinRep ρ ε (iso2Trans w) χ)) θ = fn0 θ * (iso2ContinuousSpinRep ρ ε (iso2Trans w) χ) θ := h3
      have h2' : (T χ) θ = fn0 θ * χ θ := h2
      rw [h1', h3', h4', show (iso2Trans w).angle = 1 from rfl, iso2AngleShift_one_eq, add_zero, h2']; ring)
    have hrot_T (u : Circle) (χ : ContinuousSpinFiber) :
        ((u : ℂ) ^ m) • Lp.compMeasurePreservingₗᵢ ℂ (· + iso2AngleShift u) (measurePreserving_add_right CircleHaar _) (T χ) =
          T (iso2ContinuousSpinRep ρ ε (iso2Rot u) χ) := Lp.ext (by
      have hshift : AddCircle.toCircle (iso2AngleShift u) = u⁻¹ ^ 2 := by
        rw [toCircle_eq_hc]; exact AddCircle.homeomorphCircle'.apply_symm_apply _
      filter_upwards [Lp.coeFn_smul ((u : ℂ) ^ m) (Lp.compMeasurePreservingₗᵢ ℂ (· + iso2AngleShift u) (measurePreserving_add_right CircleHaar _) (T χ)),
        Lp.coeFn_compMeasurePreserving (T χ) (measurePreserving_add_right CircleHaar (iso2AngleShift u)),
        (measurePreserving_add_right CircleHaar (iso2AngleShift u)).quasiMeasurePreserving.ae_eq_comp (hfn0_mem χ).coeFn_toLp,
        (hfn0_mem (iso2ContinuousSpinRep ρ ε (iso2Rot u) χ)).coeFn_toLp,
        iso2ContinuousSpinOp_coeFn ρ ε (iso2Rot u) χ] with θ h1 h2 h3 h4 h5
      simp only [Function.comp_apply] at h3
      have h2' : (Lp.compMeasurePreservingₗᵢ ℂ (· + iso2AngleShift u) (measurePreserving_add_right CircleHaar _) (T χ)) θ = (T χ) (θ + iso2AngleShift u) := h2
      have h3' : (T χ) (θ + iso2AngleShift u) = fn0 (θ + iso2AngleShift u) * χ (θ + iso2AngleShift u) := h3
      have h4' : (T (iso2ContinuousSpinRep ρ ε (iso2Rot u) χ)) θ = fn0 θ * (iso2ContinuousSpinRep ρ ε (iso2Rot u) χ) θ := h4
      have h5' : (iso2ContinuousSpinRep ρ ε (iso2Rot u) χ) θ = iso2Char ρ ε (iso2Rot u) θ * χ (θ + iso2AngleShift u) := h5
      rw [h1, Pi.smul_apply, smul_eq_mul, h2', h3', h4', h5']
      have hfn_shift : fn0 (θ + iso2AngleShift u) = fn0 θ * (u : ℂ) ^ (2 * n₀) := by
        have hu_pow : (((u⁻¹ : Circle) : ℂ) ^ 2) ^ (-n₀) = (u : ℂ) ^ (2 * n₀) := by
          rw [Circle.coe_inv, inv_pow, inv_zpow, zpow_neg, inv_inv, ← zpow_natCast (u : ℂ) 2, ← _root_.zpow_mul]; simp
        dsimp only [fn0]; simp only [fourier_apply, AddCircle.toCircle_zsmul, AddCircle.toCircle_add, hshift]
        rw [mul_zpow, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow, Circle.coe_pow, hu_pow]
      rw [hfn_shift, show iso2Char ρ ε (iso2Rot u) θ = (u : ℂ) ^ ε.1 by simp [iso2Char, iso2Rot], hm_eq,
        zpow_sub₀ (Circle.coe_ne_zero u), zpow_natCast]
      have hne : (u : ℂ) ^ (2 * n₀) ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero u)
      field_simp [hne])
    conv_lhs => rw [iso2_decomp g, ← iso2_mul_apply]
    change σ₀ (iso2Trans g.trans) (σ₀ (iso2Rot g.angle) (Φ (T f))) = Φ (T (iso2ContinuousSpinRep ρ ε g f))
    rw [hΦ_rot g.angle (T f), map_smul, hΦ_trans g.trans, ← map_smul Φ,
      ← map_smul (iso2ContinuousSpinRep ρ ε (iso2Trans g.trans)), hrot_T g.angle f, htr_T g.trans]
    have hg_eq : iso2ContinuousSpinRep ρ ε (iso2Trans g.trans) * iso2ContinuousSpinRep ρ ε (iso2Rot g.angle) =
        iso2ContinuousSpinRep ρ ε g := by rw [← map_mul, ← iso2_decomp g]
    congr 2; exact congr_arg (fun L : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber => L f) hg_eq
  have hΨ_top : LinearMap.range Ψ.toLinearMap = ⊤ := by
    have hcl : IsClosed (LinearMap.range Ψ.toLinearMap : Set K) := Ψ.isometry.isClosedEmbedding.isClosed_range
    have hinv : ∀ g : ISO2, ∀ v ∈ LinearMap.range Ψ.toLinearMap, σ₀ g v ∈ LinearMap.range Ψ.toLinearMap := by
      rintro g _ ⟨f, rfl⟩; exact ⟨iso2ContinuousSpinRep ρ ε g f, (hΨ_int g f).symm⟩
    exact (hirr.2 _ hcl hinv).resolve_left fun hbot => by
      have h0 : Ψ (continuousSpinMode 0) = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨continuousSpinMode 0, rfl⟩)
      have hn := Ψ.norm_map (continuousSpinMode 0)
      rw [h0, norm_zero, continuousSpinMode_orthonormal.1 0] at hn; norm_num at hn
  let W_inv : ContinuousSpinFiber ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective Ψ (LinearMap.range_eq_top.mp hΨ_top)
  refine ⟨ε, ⟨⟨W_inv.symm, fun g v => ?_⟩⟩⟩
  apply W_inv.injective; rw [W_inv.apply_symm_apply]
  change σ₀ g v = Ψ (iso2ContinuousSpinRep ρ ε g (W_inv.symm v))
  rw [← hΨ_int g (W_inv.symm v)]; change σ₀ g v = σ₀ g (W_inv (W_inv.symm v)); rw [W_inv.apply_symm_apply]

end
end EverythingIsALie.Spacetime.Wigner