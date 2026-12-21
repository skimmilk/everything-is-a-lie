/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyCore

/-!
# Intertwiners and Commutant Classification for Massless (`p² = 0, p₀ > 0`) Induced Poincaré Systems

1. **General Induced Massless System of Imprimitivity:** For any finite-dimensional complex Hilbert
   space `K` and strongly continuous unitary `ISO(2)` representation `σ`, constructs
   `inducedMasslessRep σ`, its canonical covariant momentum PVM `inducedMasslessPVM σ`, and proves
   orbit concentration on `{p | p² = 0, p₀ > 0}`.
2. **Massless Mackey Intertwiner Classification:** Using the lower-triangular Iwasawa subgroup `B`
   (which coincides with `masslessBoost` on the full-measure open chart `{q | 0 < ‖q‖ + q₂}`) and
   continuity at the reference spatial momentum `(0, 0, 1)`, proves that every system-of-imprimitivity
   intertwiner is uniquely pointwise multiplication by a constant `ISO(2)`-intertwiner.
3. **Irreducibility & Unitary Equivalence:** Deduces `inducedMassless_irreducible_iff` and
   `inducedMassless_equiv_iff`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Open Full-Measure Chart, `ISO(2)` Triviality & General Induced Massless System -/

def nullOpen : Set (Fin 3 → ℝ) := {q | 0 < lightConeEnergy q + q 2}
lemma isOpen_nullOpen : IsOpen nullOpen :=
  isOpen_lt continuous_const (continuous_lightConeEnergy.add (continuous_apply 2))
lemma nullOpen_ne_zero {q : Fin 3 → ℝ} (hq : q ∈ nullOpen) : q ≠ 0 := by
  intro h0; subst h0; simp [nullOpen] at hq
private lemma volume_nullOpen_compl : (volume : Measure (Fin 3 → ℝ)) nullOpenᶜ = 0 := by
  let S : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3))
  have hne : S ≠ ⊤ := fun h => by
    have hm : (![1, 0, 0] : Fin 3 → ℝ) ∈ S := by rw [h]; trivial
    simp [S] at hm
  refine measure_mono_null (fun q hq => ?_) (Measure.addHaar_submodule volume S hne)
  have hle : lightConeEnergy q + q 2 ≤ 0 := not_lt.mp hq
  have hsq : lightConeEnergy q ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by rw [lightConeEnergy_sq, Fin.sum_univ_three]
  exact sq_eq_zero_iff.mp (by nlinarith [lightConeEnergy_nonneg q, sq_nonneg (q 1), sq_nonneg (q 0)] : q 0 ^ 2 = 0)
private lemma lorentzNullMeasure_nullOpen_compl : lorentzNullMeasure nullOpenᶜ = 0 := by
  rw [lorentzNullMeasure, withDensity_apply _ isOpen_nullOpen.isClosed_compl.measurableSet,
    Measure.restrict_eq_zero.mpr volume_nullOpen_compl, lintegral_zero_measure]
lemma ae_mem_nullOpen : ∀ᵐ q ∂lorentzNullMeasure, q ∈ nullOpen := ae_iff.mpr lorentzNullMeasure_nullOpen_compl
lemma ae_ne_zero_null : ∀ᵐ q ∂lorentzNullMeasure, q ≠ 0 := ae_mem_nullOpen.mono fun _ h => nullOpen_ne_zero h

private def nullBoostVal (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let α : ℝ := Real.sqrt ((lightConeEnergy q + q 2) / 2)
  !![(α : ℂ), 0; ((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * (α : ℂ)), (α : ℂ)⁻¹]
private def nullBoostInvVal (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let α : ℝ := Real.sqrt ((lightConeEnergy q + q 2) / 2)
  !![(α : ℂ)⁻¹, 0; -(((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * (α : ℂ))), (α : ℂ)]
private lemma nullBoostVal_eq {q : Fin 3 → ℝ} (hq : q ∈ nullOpen) :
    nullBoostVal q = (masslessBoost (lightConeChart q (nullOpen_ne_zero hq))).1 := by
  have hpos : 0 < lightConeEnergy q + q 2 := hq
  simp [nullBoostVal, masslessBoost, hpos, lightConeChart, lightConeVec]
private lemma nullBoostInvVal_eq {q : Fin 3 → ℝ} (hq : q ∈ nullOpen) :
    nullBoostInvVal q = ((masslessBoost (lightConeChart q (nullOpen_ne_zero hq)))⁻¹).1 := by
  have hpos : 0 < lightConeEnergy q + q 2 := hq
  have hα : (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hprod : nullBoostInvVal q * nullBoostVal q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [nullBoostInvVal, nullBoostVal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
      field_simp [hα] <;> ring
  have hB : (masslessBoost (lightConeChart q (nullOpen_ne_zero hq))).1 * ((masslessBoost (lightConeChart q (nullOpen_ne_zero hq)))⁻¹).1 = 1 :=
    congr_arg Subtype.val (mul_inv_cancel (masslessBoost (lightConeChart q (nullOpen_ne_zero hq))))
  calc nullBoostInvVal q = nullBoostInvVal q * ((masslessBoost (lightConeChart q (nullOpen_ne_zero hq))).1 *
        ((masslessBoost (lightConeChart q (nullOpen_ne_zero hq)))⁻¹).1) := by rw [hB, Matrix.mul_one]
    _ = (nullBoostInvVal q * nullBoostVal q) * ((masslessBoost (lightConeChart q (nullOpen_ne_zero hq)))⁻¹).1 := by rw [nullBoostVal_eq hq, Matrix.mul_assoc]
    _ = ((masslessBoost (lightConeChart q (nullOpen_ne_zero hq)))⁻¹).1 := by rw [hprod, Matrix.one_mul]
private lemma continuousOn_nullBoostVal : ContinuousOn nullBoostVal nullOpen := by
  have hα_pos : ∀ q ∈ nullOpen, 0 < Real.sqrt ((lightConeEnergy q + q 2) / 2) := fun q hq => Real.sqrt_pos.mpr (by have : 0 < lightConeEnergy q + q 2 := hq; linarith)
  have hα_c : Continuous fun q : Fin 3 → ℝ => (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_lightConeEnergy.add (continuous_apply 2)).div_const 2))
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hα_c.continuousOn
  · exact continuousOn_const
  · exact ((Complex.continuous_ofReal.comp (continuous_apply 0)).add ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)).continuousOn.div
      (continuousOn_const.mul hα_c.continuousOn) fun q hq => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hα_pos q hq).ne')
  · exact hα_c.continuousOn.inv₀ fun q hq => Complex.ofReal_ne_zero.mpr (hα_pos q hq).ne'
private lemma continuousOn_nullBoostInvVal : ContinuousOn nullBoostInvVal nullOpen := by
  have hα_pos : ∀ q ∈ nullOpen, 0 < Real.sqrt ((lightConeEnergy q + q 2) / 2) := fun q hq => Real.sqrt_pos.mpr (by have : 0 < lightConeEnergy q + q 2 := hq; linarith)
  have hα_c : Continuous fun q : Fin 3 → ℝ => (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_lightConeEnergy.add (continuous_apply 2)).div_const 2))
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hα_c.continuousOn.inv₀ fun q hq => Complex.ofReal_ne_zero.mpr (hα_pos q hq).ne'
  · exact continuousOn_const
  · exact (((Complex.continuous_ofReal.comp (continuous_apply 0)).add ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)).continuousOn.div
      (continuousOn_const.mul hα_c.continuousOn) fun q hq => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hα_pos q hq).ne')).neg
  · exact hα_c.continuousOn

private def nullPhaseOpen (A : SL2C) (q : Fin 3 → ℝ) : ℂ :=
  (nullBoostInvVal q * A.1 * nullBoostVal (boostSpatialNull A⁻¹ q)) 0 0
private lemma continuousOn_nullPhaseOpen (A : SL2C) :
    ContinuousOn (nullPhaseOpen A) (nullOpen ∩ boostSpatialNull A⁻¹ ⁻¹' nullOpen) :=
  (continuous_apply (0 : Fin 2)).comp_continuousOn ((continuous_apply (0 : Fin 2)).comp_continuousOn
    (((continuousOn_nullBoostInvVal.mono Set.inter_subset_left).mul continuousOn_const).mul
      (continuousOn_nullBoostVal.comp (continuous_boostSpatialNull A⁻¹).continuousOn Set.inter_subset_right)))
private lemma nullPhaseOpen_eq (A : SL2C) {q : Fin 3 → ℝ} (hq : q ∈ nullOpen ∩ boostSpatialNull A⁻¹ ⁻¹' nullOpen) :
    nullPhaseOpen A q = (wignerPhaseCircle A (lightConeChart (boostSpatialNull A⁻¹ q) (boostSpatialNull_ne_zero A⁻¹ (nullOpen_ne_zero hq.1))) : ℂ) := by
  have hq0 := nullOpen_ne_zero hq.1; have hq1 := boostSpatialNull_ne_zero A⁻¹ hq0
  have hact : sl2ActLightCone A (lightConeChart (boostSpatialNull A⁻¹ q) hq1) = lightConeChart q hq0 := by
    rw [lightConeChart_boostSpatialNull A⁻¹ hq0, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]
  change (nullBoostInvVal q * A.1 * nullBoostVal (boostSpatialNull A⁻¹ q)) 0 0 =
    (((masslessBoost (sl2ActLightCone A (lightConeChart (boostSpatialNull A⁻¹ q) hq1)))⁻¹ * A *
      masslessBoost (lightConeChart (boostSpatialNull A⁻¹ q) hq1)).1) 0 0
  rw [hact, nullBoostInvVal_eq hq.1, nullBoostVal_eq hq.2]; rfl

private lemma masslessWignerISO2_one (p : LightConePos) : masslessWignerISO2 1 p = 1 :=
  iso2ToSL2C_injective (by rw [iso2ToSL2C_masslessWignerISO2, masslessWigner_one, map_one])
private lemma masslessWignerISO2_mul (A B : SL2C) (p : LightConePos) :
    masslessWignerISO2 (A * B) p = masslessWignerISO2 A (sl2ActLightCone B p) * masslessWignerISO2 B p :=
  iso2ToSL2C_injective (by simp only [map_mul, iso2ToSL2C_masslessWignerISO2, masslessWigner_mul])

/-- Promote any unitary group homomorphism `σ : ISO2 →* (K →ₗᵢ[ℂ] K)` to isometry equivalences. -/
def iso2UnitaryEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (σ : ISO2 →* (K →ₗᵢ[ℂ] K)) : ISO2 →* (K ≃ₗᵢ[ℂ] K) where
  toFun g :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (σ g).toLinearMap (σ g⁻¹).toLinearMap
        (LinearMap.ext fun v => by simpa [map_mul] using congr_arg (fun L : K →ₗᵢ[ℂ] K => L v) (show σ g * σ g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]))
        (LinearMap.ext fun v => by simpa [map_mul] using congr_arg (fun L : K →ₗᵢ[ℂ] K => L v) (show σ g⁻¹ * σ g = 1 by rw [← map_mul, inv_mul_cancel, map_one]))
      norm_map' := (σ g).norm_map }
  map_one' := by ext v; exact congr_arg (fun L : K →ₗᵢ[ℂ] K => L v) σ.map_one
  map_mul' g₁ g₂ := by ext v; exact congr_arg (fun L : K →ₗᵢ[ℂ] K => L v) (σ.map_mul g₁ g₂)

/-- Every finite-dimensional strongly continuous unitary `ISO(2)` representation factors through `Circle`. -/
theorem iso2_unitary_factors_through_circle {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) (g : ISO2) :
    σ g = σ (iso2Rot g.angle) :=
  LinearIsometry.ext fun v => congr_arg (fun L : K ≃ₗᵢ[ℂ] K => L v)
    (iso2_finite_dim_unitary_factors_through_circle (iso2UnitaryEquiv σ) htrans g)

/-- Pointwise unitary fiber operator `e^{i a·p(q)} • σ(W(A, A⁻¹ p(q)))` on `K` (set to `1` at `q = 0`). -/
def inducedMasslessFiber {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (σ : ISO2 →* (K →ₗᵢ[ℂ] K)) (g : PoincareCover) (q : Fin 3 → ℝ) : K →ₗᵢ[ℂ] K :=
  if hq : q = 0 then LinearIsometry.id
  else
    { toLinearMap := Complex.exp (I * (minkDot g.trans (lightConeChart q hq).1 : ℂ)) •
        (σ (masslessWignerISO2 g.rot (lightConeChart (boostSpatialNull g.rot⁻¹ q) (boostSpatialNull_ne_zero g.rot⁻¹ hq)))).toLinearMap
      norm_map' := fun v => by
        change ‖Complex.exp (I * (minkDot g.trans (lightConeChart q hq).1 : ℂ)) •
          σ (masslessWignerISO2 g.rot (lightConeChart (boostSpatialNull g.rot⁻¹ q) (boostSpatialNull_ne_zero g.rot⁻¹ hq))) v‖ = ‖v‖
        rw [norm_smul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, LinearIsometry.norm_map] }

lemma continuousOn_inducedMasslessFiber_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) (g : PoincareCover) (v : K) :
    ContinuousOn (fun q => inducedMasslessFiber σ g q v)
      (nullOpen ∩ boostSpatialNull g.rot⁻¹ ⁻¹' nullOpen) := by
  let U := nullOpen ∩ boostSpatialNull g.rot⁻¹ ⁻¹' nullOpen
  rw [continuousOn_iff_continuous_domRestrict]
  have hexp : Continuous fun x : U => Complex.exp (I * (minkDot g.trans (lightConeVec x.1) : ℂ)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by
      unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))).comp continuous_lightConeVec).comp continuous_subtype_val
  let ψ : U → Circle := fun x => wignerPhaseCircle g.rot (lightConeChart (boostSpatialNull g.rot⁻¹ x.1) (boostSpatialNull_ne_zero g.rot⁻¹ (nullOpen_ne_zero x.2.1)))
  have hψ_cont : Continuous ψ :=
    Continuous.subtype_mk ((continuousOn_iff_continuous_domRestrict.mp (continuousOn_nullPhaseOpen g.rot)).congr fun x => nullPhaseOpen_eq g.rot x.2) _
  refine (hexp.smul ((hrot v).comp hψ_cont)).congr fun x => ?_
  have hq0 := nullOpen_ne_zero x.2.1
  change Complex.exp (I * (minkDot g.trans (lightConeVec x.1) : ℂ)) • σ (iso2Rot (ψ x)) v = inducedMasslessFiber σ g x.1 v
  simp only [inducedMasslessFiber, hq0, ↓reduceDIte]
  change _ = Complex.exp (I * (minkDot g.trans (lightConeChart x.1 hq0).1 : ℂ)) •
      σ (masslessWignerISO2 g.rot (lightConeChart (boostSpatialNull g.rot⁻¹ x.1) (boostSpatialNull_ne_zero g.rot⁻¹ hq0))) v
  rw [iso2_unitary_factors_through_circle σ htrans (masslessWignerISO2 _ _)]; rfl

private lemma lorentzNullMeasure_preimage_nullOpen_compl (A : SL2C) :
    lorentzNullMeasure (boostSpatialNull A ⁻¹' nullOpenᶜ) = 0 := by
  rw [← Measure.map_apply (continuous_boostSpatialNull A).measurable isOpen_nullOpen.isClosed_compl.measurableSet,
    lorentzNullMeasure_map_boostSpatialNull A, lorentzNullMeasure_nullOpen_compl]

private lemma aesm_inducedMasslessFiber_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) (g : PoincareCover) (v : K) :
    AEStronglyMeasurable (fun q => inducedMasslessFiber σ g q v) lorentzNullMeasure := by
  let U := nullOpen ∩ boostSpatialNull g.rot⁻¹ ⁻¹' nullOpen
  have hU_open : IsOpen U := isOpen_nullOpen.inter (isOpen_nullOpen.preimage (continuous_boostSpatialNull g.rot⁻¹))
  have hU_ae : ∀ᵐ q ∂lorentzNullMeasure, q ∈ U :=
    ae_mem_nullOpen.and (ae_iff.mpr (lorentzNullMeasure_preimage_nullOpen_compl g.rot⁻¹))
  rw [← Measure.restrict_eq_self_of_ae_mem hU_ae]
  exact (continuousOn_inducedMasslessFiber_apply σ hrot htrans g v).aestronglyMeasurable hU_open.measurableSet

private lemma memLp_inducedMassless_mul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) (g : PoincareCover)
    (φ : Lp K 2 lorentzNullMeasure) : MemLp (fun q => inducedMasslessFiber σ g q (φ q)) 2 lorentzNullMeasure := by
  refine ⟨?_, ?_⟩
  · let b := Module.finBasis ℂ K
    have hdec : (fun q => inducedMasslessFiber σ g q (φ q)) = fun q => ∑ i, (b.coord i).toContinuousLinearMap (φ q) • inducedMasslessFiber σ g q (b i) :=
      funext fun q => by
        conv_lhs => rw [← b.sum_repr (φ q)]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul (inducedMasslessFiber σ g q) _ _
    rw [hdec]; refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
    exact ((b.coord i).toContinuousLinearMap.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ)).smul
      (aesm_inducedMasslessFiber_apply σ hrot htrans g (b i))
  · rw [eLpNorm_congr_norm_ae (ae_of_all _ fun q => (inducedMasslessFiber σ g q).norm_map (φ q))]
    exact Lp.eLpNorm_lt_top φ

/-- Induced unitary massless `PoincareCover` representation on `Lp K 2 lorentzNullMeasure`. -/
def inducedMasslessOp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (σ : ISO2 →* (K →ₗᵢ[ℂ] K)) (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) (g : PoincareCover) :
    Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure :=
  ({ toLinearMap :=
      { toFun := fun φ => (memLp_inducedMassless_mul σ hrot htrans g φ).toLp _
        map_add' := fun φ₁ φ₂ => Lp.ext (by
          filter_upwards [(memLp_inducedMassless_mul σ hrot htrans g (φ₁ + φ₂)).coeFn_toLp,
            (memLp_inducedMassless_mul σ hrot htrans g φ₁).coeFn_toLp, (memLp_inducedMassless_mul σ hrot htrans g φ₂).coeFn_toLp,
            Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add ((memLp_inducedMassless_mul σ hrot htrans g φ₁).toLp _) ((memLp_inducedMassless_mul σ hrot htrans g φ₂).toLp _)] with q h12 h1 h2 ha1 ha2
          rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2])
        map_smul' := fun c φ => Lp.ext (by
          filter_upwards [(memLp_inducedMassless_mul σ hrot htrans g (c • φ)).coeFn_toLp,
            (memLp_inducedMassless_mul σ hrot htrans g φ).coeFn_toLp, Lp.coeFn_smul c φ,
            Lp.coeFn_smul c ((memLp_inducedMassless_mul σ hrot htrans g φ).toLp _)] with q h1 h2 hs1 hs2
          rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2]) }
     norm_map' := fun φ => by
       change ‖(memLp_inducedMassless_mul σ hrot htrans g φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
       exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => (inducedMasslessFiber σ g q).norm_map _)) } :
    Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialNull g.rot⁻¹) (measurePreserving_boostSpatialNull g.rot⁻¹))

theorem inducedMasslessOp_coeFn {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (σ : ISO2 →* (K →ₗᵢ[ℂ] K)) (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) (g : PoincareCover) (ψ : Lp K 2 lorentzNullMeasure) :
    inducedMasslessOp σ hrot htrans g ψ =ᵐ[lorentzNullMeasure] fun q => inducedMasslessFiber σ g q (ψ (boostSpatialNull g.rot⁻¹ q)) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialNull g.rot⁻¹) (measurePreserving_boostSpatialNull g.rot⁻¹) ψ
  filter_upwards [(memLp_inducedMassless_mul σ hrot htrans g φ).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving ψ (measurePreserving_boostSpatialNull g.rot⁻¹)] with q h1 h2
  exact h1.trans (congr_arg (inducedMasslessFiber σ g q) h2)

/-- General induced massless (`p² = 0, p₀ > 0`) unitary `PoincareCover` representation. -/
def inducedMasslessRep {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (σ : ISO2 →* (K →ₗᵢ[ℂ] K)) (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) :
    PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure) where
  toFun := inducedMasslessOp σ hrot htrans
  map_one' := LinearIsometry.ext fun ψ => Lp.ext (by
    filter_upwards [inducedMasslessOp_coeFn σ hrot htrans 1 ψ, ae_ne_zero_null] with q hq hq0
    change (inducedMasslessOp σ hrot htrans 1 ψ) q = ψ q; rw [hq]
    simp only [inducedMasslessFiber, hq0, ↓reduceDIte, show (1 : PoincareCover).trans = 0 from rfl,
      show (1 : PoincareCover).rot = 1 from rfl, minkDot_zero_left, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, inv_one, boostSpatialNull_one, id_eq, masslessWignerISO2_one, map_one]
    change (1 : ℂ) • (1 : K →ₗᵢ[ℂ] K) (ψ q) = ψ q; rw [one_smul]; rfl)
  map_mul' g₁ g₂ := LinearIsometry.ext fun ψ => Lp.ext (by
    filter_upwards [inducedMasslessOp_coeFn σ hrot htrans (g₁ * g₂) ψ,
      inducedMasslessOp_coeFn σ hrot htrans g₁ (inducedMasslessOp σ hrot htrans g₂ ψ),
      (measurePreserving_boostSpatialNull g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (inducedMasslessOp_coeFn σ hrot htrans g₂ ψ),
      ae_ne_zero_null] with q h12 h1 h2 hq0
    simp only [Function.comp_apply] at h2
    change (inducedMasslessOp σ hrot htrans (g₁ * g₂) ψ) q = (inducedMasslessOp σ hrot htrans g₁ (inducedMasslessOp σ hrot htrans g₂ ψ)) q
    rw [h12, h1, h2]
    have hq1_ne := boostSpatialNull_ne_zero g₁.rot⁻¹ hq0; have hq2_ne := boostSpatialNull_ne_zero g₂.rot⁻¹ hq1_ne
    set p := lightConeChart q hq0; set p₁ := sl2ActLightCone g₁.rot⁻¹ p; set p₂ := sl2ActLightCone g₂.rot⁻¹ p₁
    have hq1_c : lightConeChart (boostSpatialNull g₁.rot⁻¹ q) hq1_ne = p₁ := lightConeChart_boostSpatialNull g₁.rot⁻¹ hq0
    have hq12_pt : boostSpatialNull (g₁ * g₂).rot⁻¹ q = boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q) := by
      change boostSpatialNull (g₁.rot * g₂.rot)⁻¹ q = _; rw [_root_.mul_inv_rev, boostSpatialNull_mul]; rfl
    have hq2_c : lightConeChart (boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q)) hq2_ne = p₂ := by rw [lightConeChart_boostSpatialNull g₂.rot⁻¹ hq1_ne, hq1_c]
    have hq12_c : lightConeChart (boostSpatialNull (g₁ * g₂).rot⁻¹ q) (boostSpatialNull_ne_zero (g₁ * g₂).rot⁻¹ hq0) = p₂ := by simp_rw [hq12_pt]; exact hq2_c
    have hwig : masslessWignerISO2 (g₁ * g₂).rot p₂ = masslessWignerISO2 g₁.rot p₁ * masslessWignerISO2 g₂.rot p₂ := by
      change masslessWignerISO2 (g₁.rot * g₂.rot) p₂ = _; rw [masslessWignerISO2_mul, show sl2ActLightCone g₂.rot p₂ = p₁ by simp only [p₂, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]]
    have hexp : Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) = Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) * Complex.exp (I * (minkDot g₂.trans p₁.1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) p.1 : ℂ) = _
      rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; change I * ((minkDot g₁.trans p.1 : ℂ) + (minkDot g₂.trans p₁.1 : ℂ)) = _; ring
    simp only [inducedMasslessFiber, hq0, hq1_ne, ↓reduceDIte]
    change Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) • σ (masslessWignerISO2 (g₁ * g₂).rot (lightConeChart (boostSpatialNull (g₁ * g₂).rot⁻¹ q) _)) (ψ (boostSpatialNull (g₁ * g₂).rot⁻¹ q)) =
      Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) • σ (masslessWignerISO2 g₁.rot (lightConeChart (boostSpatialNull g₁.rot⁻¹ q) hq1_ne))
        (Complex.exp (I * (minkDot g₂.trans (lightConeChart (boostSpatialNull g₁.rot⁻¹ q) hq1_ne).1 : ℂ)) •
          σ (masslessWignerISO2 g₂.rot (lightConeChart (boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q)) hq2_ne)) (ψ (boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q))))
    rw [hq12_c, hq1_c, hq2_c, hq12_pt, hexp, hwig, map_mul, map_smul, smul_smul]; rfl)

/-- Canonical covariant momentum PVM for `inducedMasslessRep σ hrot htrans`. -/
def inducedMasslessPVM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) :
    CovariantMomentumPVM (inducedMasslessRep σ hrot htrans) :=
  chartPVM lightConeVec continuous_lightConeVec.measurable boostSpatialNull measurePreserving_boostSpatialNull
    (fun A => ae_ne_zero_null.mono fun q hq0 => by simpa [lightConeChart, sl2ActLightCone] using congr_arg Subtype.val (lightConeChart_boostSpatialNull A⁻¹ hq0))
    (fun g q => (inducedMasslessFiber σ g q).toLinearMap) (inducedMasslessOp_coeFn σ hrot htrans)
    (fun a ψ => by
      filter_upwards [inducedMasslessOp_coeFn σ hrot htrans (poincareTrans a) ψ, ae_ne_zero_null] with q hq hq0
      change (inducedMasslessOp σ hrot htrans (poincareTrans a) ψ) q = _; rw [hq]
      simp [inducedMasslessFiber, poincareTrans, hq0, masslessWignerISO2_one, lightConeChart])

theorem inducedMasslessPVM_orbit {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) :
    (inducedMasslessPVM σ hrot htrans).E (momentumOrbit masslessRep) = 1 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    have hts := continuous_lightConeVec.measurable (measurableSet_momentumOrbit masslessRep)
    filter_upwards [indMulOp_coeFn hts ψ, ae_ne_zero_null] with q h1 hq0
    change (indMulOp (E := K) lorentzNullMeasure (lightConeVec ⁻¹' momentumOrbit masslessRep) ψ) q = ψ q
    rw [h1]; simp [Set.indicator_of_mem (show q ∈ lightConeVec ⁻¹' momentumOrbit masslessRep by rw [Set.mem_preimage, momentumOrbit_masslessRep]; exact (lightConeChart q hq0).2)])

/-- Pointwise induced intertwiner on `Lp K₁ 2 lorentzNullMeasure →L[ℂ] Lp K₂ 2 lorentzNullMeasure`. -/
def induceMasslessIntertwiner {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] (T₀ : K₁ →L[ℂ] K₂) :
    Lp K₁ 2 lorentzNullMeasure →L[ℂ] Lp K₂ 2 lorentzNullMeasure := constMulCLM lorentzNullMeasure T₀

/-! ### Section 2: Massless Iwasawa Parametrization & Mackey Intertwiner Classification -/

def nullBChart (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * Real.exp (x 0) * x 1, 2 * Real.exp (x 0) * x 2, Real.exp (2 * x 0) - x 1 ^ 2 - x 2 ^ 2]
private def nullBInv (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := Real.sqrt ((lightConeEnergy q + q 2) / 2); ![Real.log s, q 0 / (2 * s), q 1 / (2 * s)]
private lemma lightConeEnergy_nullBChart (x : Fin 3 → ℝ) :
    lightConeEnergy (nullBChart x) = Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2 := by
  have hpos : 0 ≤ Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2 := by positivity
  rw [lightConeEnergy, Fin.sum_univ_three]
  have hsq : nullBChart x 0 ^ 2 + nullBChart x 1 ^ 2 + nullBChart x 2 ^ 2 = (Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    have he2 : Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) := by rw [sq, ← Real.exp_add]; congr 1; ring
    simp only [nullBChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linear_combination 4 * (x 1 ^ 2 + x 2 ^ 2) * he2
  rw [hsq, Real.sqrt_sq hpos]
private lemma nullBChart_mem_nullOpen (x : Fin 3 → ℝ) : nullBChart x ∈ nullOpen := by
  change 0 < lightConeEnergy (nullBChart x) + nullBChart x 2
  rw [lightConeEnergy_nullBChart]; simp only [nullBChart, Matrix.cons_val]; linarith [Real.exp_pos (2 * x 0)]
private lemma nullBChart_ne_zero (x : Fin 3 → ℝ) : nullBChart x ≠ 0 := nullOpen_ne_zero (nullBChart_mem_nullOpen x)
private lemma nullBChart_sqrt (x : Fin 3 → ℝ) : Real.sqrt ((lightConeEnergy (nullBChart x) + nullBChart x 2) / 2) = Real.exp (x 0) := by
  rw [lightConeEnergy_nullBChart]; simp only [nullBChart, Matrix.cons_val]
  have he2 : Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [show (Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2 + (Real.exp (2 * x 0) - x 1 ^ 2 - x 2 ^ 2)) / 2 = Real.exp (x 0) ^ 2 by linarith,
    Real.sqrt_sq (Real.exp_pos _).le]
private lemma nullBInv_nullBChart (x : Fin 3 → ℝ) : nullBInv (nullBChart x) = x := by
  have hs := nullBChart_sqrt x
  ext i; fin_cases i
  · change Real.log (Real.sqrt ((lightConeEnergy (nullBChart x) + nullBChart x 2) / 2)) = x 0; rw [hs, Real.log_exp]
  · change nullBChart x 0 / (2 * Real.sqrt ((lightConeEnergy (nullBChart x) + nullBChart x 2) / 2)) = x 1
    rw [hs]; simp only [nullBChart, Matrix.cons_val_zero]; field_simp [Real.exp_ne_zero]
  · change nullBChart x 1 / (2 * Real.sqrt ((lightConeEnergy (nullBChart x) + nullBChart x 2) / 2)) = x 2
    rw [hs]; simp only [nullBChart, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [Real.exp_ne_zero]
private lemma nullBChart_nullBInv {q : Fin 3 → ℝ} (hq : q ∈ nullOpen) : nullBChart (nullBInv q) = q := by
  set E := lightConeEnergy q; set s := Real.sqrt ((E + q 2) / 2)
  have hEq2 : 0 < E + q 2 := hq; have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = (E + q 2) / 2 := Real.sq_sqrt (by linarith)
  have hE2 : E ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by rw [lightConeEnergy_sq, Fin.sum_univ_three]
  have he1 : Real.exp (Real.log s) = s := Real.exp_log hs_pos
  have he2 : Real.exp (2 * Real.log s) = s ^ 2 := by rw [two_mul, Real.exp_add, he1, sq]
  ext i; fin_cases i
  · change 2 * Real.exp (Real.log s) * (q 0 / (2 * s)) = q 0; rw [he1]; field_simp [hs_pos.ne']
  · change 2 * Real.exp (Real.log s) * (q 1 / (2 * s)) = q 1; rw [he1]; field_simp [hs_pos.ne']
  · change Real.exp (2 * Real.log s) - (q 0 / (2 * s)) ^ 2 - (q 1 / (2 * s)) ^ 2 = q 2
    rw [he2, div_pow, div_pow, mul_pow, hs2]; field_simp [hEq2.ne']; linear_combination hE2
private lemma nullBChart_injective : Function.Injective nullBChart := Function.LeftInverse.injective nullBInv_nullBChart
lemma continuous_nullBChart : Continuous nullBChart := continuous_pi fun i => by fin_cases i <;> dsimp [nullBChart] <;> fun_prop

private lemma sl2Act_bMat_masslessRep (x : Fin 3 → ℝ) : sl2Act (bMat x) masslessRep = lightConeVec (nullBChart x) := by
  apply pauliMat_injective; rw [pauliMat_sl2Act]
  have hrep : pauliMat masslessRep = !![(2 : ℂ), 0; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, masslessRep]; norm_num
  have hE := lightConeEnergy_nullBChart x
  have he2 : (Real.exp (x 0) : ℂ) * (Real.exp (x 0) : ℂ) = (Real.exp (2 * x 0) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [hrep]; ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, pauliMat, lightConeVec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hE]; simp only [bMat, nullBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, Complex.star_def, Complex.conj_ofReal]
    rw [show (Real.exp (x 0) : ℂ) * 2 * (Real.exp (x 0) : ℂ) = 2 * ((Real.exp (x 0) : ℂ) * (Real.exp (x 0) : ℂ)) by ring, he2]; push_cast; ring
  · simp only [Fin.zero_eta, Fin.mk_one, pauliMat, lightConeVec, bMat, nullBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · simp only [Fin.zero_eta, Fin.mk_one, pauliMat, lightConeVec, bMat, nullBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  · simp only [Fin.mk_one, pauliMat, lightConeVec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hE]; simp only [bMat, nullBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; linear_combination -2 * (x 2 : ℂ) ^ 2 * Complex.I_sq
private lemma masslessBoost_nullBChart (x : Fin 3 → ℝ) :
    masslessBoost (lightConeChart (nullBChart x) (nullBChart_ne_zero x)) = bMat x := by
  apply Subtype.ext; rw [← nullBoostVal_eq (nullBChart_mem_nullOpen x)]
  have hα := nullBChart_sqrt x
  ext i j; fin_cases i <;> fin_cases j
  · change (Real.sqrt ((lightConeEnergy (nullBChart x) + nullBChart x 2) / 2) : ℂ) = (Real.exp (x 0) : ℂ); rw [hα]
  · rfl
  · change ((nullBChart x 0 : ℂ) + (nullBChart x 1 : ℂ) * I) / (2 * (Real.sqrt ((lightConeEnergy (nullBChart x) + nullBChart x 2) / 2) : ℂ)) = (x 1 : ℂ) + (x 2 : ℂ) * I
    rw [hα]; simp only [nullBChart, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (x 0))]
  · change ((Real.sqrt ((lightConeEnergy (nullBChart x) + nullBChart x 2) / 2) : ℂ))⁻¹ = (Real.exp (-x 0) : ℂ)
    rw [hα, Real.exp_neg, Complex.ofReal_inv]
lemma boostSpatialNull_bMat_nullBChart (x y : Fin 3 → ℝ) :
    boostSpatialNull (bMat x) (nullBChart y) = nullBChart (bMul x y) := by
  have hact : sl2ActLightCone (bMat x) (lightConeChart (nullBChart y) (nullBChart_ne_zero y)) =
      lightConeChart (nullBChart (bMul x y)) (nullBChart_ne_zero (bMul x y)) := Subtype.ext (by
    change sl2Act (bMat x) (lightConeVec (nullBChart y)) = lightConeVec (nullBChart (bMul x y))
    rw [← sl2Act_bMat_masslessRep y, ← sl2Act_mul, ← bMat_mul, sl2Act_bMat_masslessRep])
  simp only [boostSpatialNull, nullBChart_ne_zero y, ↓reduceDIte, hact, spatialOfLightCone_lightConeChart]
private lemma masslessWignerISO2_bMat_nullBChart (x y : Fin 3 → ℝ) :
    masslessWignerISO2 (bMat x) (lightConeChart (nullBChart y) (nullBChart_ne_zero y)) = 1 := by
  apply iso2ToSL2C_injective; rw [iso2ToSL2C_masslessWignerISO2, map_one]; unfold masslessWigner
  have hact : sl2ActLightCone (bMat x) (lightConeChart (nullBChart y) (nullBChart_ne_zero y)) =
      lightConeChart (nullBChart (bMul x y)) (nullBChart_ne_zero (bMul x y)) := by
    rw [← lightConeChart_boostSpatialNull (bMat x) (nullBChart_ne_zero y)]; congr 1; exact boostSpatialNull_bMat_nullBChart x y
  rw [hact, masslessBoost_nullBChart, masslessBoost_nullBChart, bMat_mul]; group
lemma bMat_inv (x : Fin 3 → ℝ) : (bMat x)⁻¹ = bMat (-x) := inv_eq_of_mul_eq_one_right (by
  rw [← bMat_mul]; convert bMat_zero; ext i; fin_cases i <;> simp [bMul] <;> ring)
lemma inducedMasslessFiber_bMat {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (σ : ISO2 →* (K →ₗᵢ[ℂ] K)) (x q : Fin 3 → ℝ) (hq : q ∈ nullOpen) :
    inducedMasslessFiber σ (poincareRot (bMat x)) q = LinearIsometry.id := by
  have hq0 := nullOpen_ne_zero hq; let y := bMul (-x) (nullBInv q)
  have hboost : boostSpatialNull (bMat x)⁻¹ q = nullBChart y := by rw [bMat_inv, ← nullBChart_nullBInv hq, boostSpatialNull_bMat_nullBChart]
  have hwig : masslessWignerISO2 (bMat x) (lightConeChart (boostSpatialNull (bMat x)⁻¹ q) (boostSpatialNull_ne_zero (bMat x)⁻¹ hq0)) = 1 := by
    have hc : lightConeChart (boostSpatialNull (bMat x)⁻¹ q) (boostSpatialNull_ne_zero (bMat x)⁻¹ hq0) =
        lightConeChart (nullBChart y) (nullBChart_ne_zero y) := Subtype.ext (by simp [lightConeChart, hboost])
    rw [hc]; exact masslessWignerISO2_bMat_nullBChart x y
  exact LinearIsometry.ext fun v => by
    simp only [inducedMasslessFiber, hq0, ↓reduceDIte, poincareRot, minkDot_zero_left, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hwig, map_one]
    change (1 : ℂ) • (1 : K →ₗᵢ[ℂ] K) v = v; rw [one_smul]; rfl

lemma nullBChart_null_iff {s : Set (Fin 3 → ℝ)} (hs : MeasurableSet s) :
    lorentzNullMeasure s = 0 ↔ volume (nullBChart ⁻¹' s) = 0 := by
  have hvol_iff : lorentzNullMeasure s = 0 ↔ volume s = 0 := by
    rw [lorentzNullMeasure, withDensity_apply _ hs, lintegral_eq_zero_iff (measurable_invNullEnergyDensity.ennreal_ofReal.mono le_rfl le_rfl)]
    constructor
    · intro h0
      have h0' : ∀ᵐ q ∂volume, q ∈ s → ENNReal.ofReal (invNullEnergyDensity q) = 0 := ((ae_restrict_iff' hs).mp h0).mono fun q hq hqs => by simpa using hq hqs
      have hs0 : volume (s \ {0}) = 0 := measure_mono_null (t := {q | ¬(q ∈ s → ENNReal.ofReal (invNullEnergyDensity q) = 0)})
        (fun q hq hf => (ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos hq.2)).ne' (hf hq.1)) (ae_iff.mp h0')
      exact le_antisymm (calc volume s ≤ volume (s \ {0} ∪ {0}) := measure_mono fun q hq => by by_cases h0' : q = 0 <;> simp [hq, h0']
        _ ≤ volume (s \ {0}) + volume ({0} : Set (Fin 3 → ℝ)) := measure_union_le _ _
        _ = 0 := by rw [hs0, volume_singleton_zero, add_zero]) bot_le
    · intro h0; rw [Measure.restrict_eq_zero.mpr h0]; exact ae_iff.mpr (by simp)
  let J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    !![2 * Real.exp (x 0) * x 1, 2 * Real.exp (x 0), 0;
       2 * Real.exp (x 0) * x 2, 0, 2 * Real.exp (x 0);
       2 * Real.exp (2 * x 0), -2 * x 1, -2 * x 2]
  have hderiv (x : Fin 3 → ℝ) : HasFDerivAt nullBChart (Matrix.toLin' (J x)).toContinuousLinearMap x := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)
    let L := (Matrix.toLin' (J x)).toContinuousLinearMap
    refine ((hasFDerivAt_pi (φ' := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L)).mpr fun i => ?_).congr_fderiv (by ext v i; rfl)
    have hexp := (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x))
    fin_cases i
    · have h0 : HasFDerivAt (fun t : Fin 3 → ℝ => 2 * Real.exp (t 0) * t 1) ((2 * Real.exp (x 0)) • p1 + x 1 • ((2 : ℝ) • (Real.exp (x 0) • p0))) x :=
        (hexp.const_mul 2).mul (p1.hasFDerivAt (x := x))
      have heq : (2 * Real.exp (x 0)) • p1 + x 1 • ((2 : ℝ) • (Real.exp (x 0) • p0)) = p0.comp L :=
        ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => 2 * Real.exp (t 0) * t 1) (p0.comp L) x; rwa [← heq]
    · have h1 : HasFDerivAt (fun t : Fin 3 → ℝ => 2 * Real.exp (t 0) * t 2) ((2 * Real.exp (x 0)) • p2 + x 2 • ((2 : ℝ) • (Real.exp (x 0) • p0))) x :=
        (hexp.const_mul 2).mul (p2.hasFDerivAt (x := x))
      have heq : (2 * Real.exp (x 0)) • p2 + x 2 • ((2 : ℝ) • (Real.exp (x 0) • p0)) = p1.comp L :=
        ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => 2 * Real.exp (t 0) * t 2) (p1.comp L) x; rwa [← heq]
    · have he2 := (Real.hasDerivAt_exp (2 * x 0)).comp_hasFDerivAt x ((p0.hasFDerivAt (x := x)).const_mul 2)
      have h2 : HasFDerivAt (fun t : Fin 3 → ℝ => Real.exp (2 * t 0) - t 1 ^ 2 - t 2 ^ 2)
          (Real.exp (2 * x 0) • ((2 : ℝ) • p0) - (2 • x 1 ^ (2 - 1)) • p1 - (2 • x 2 ^ (2 - 1)) • p2) x :=
        (he2.sub ((p1.hasFDerivAt (x := x)).pow 2)).sub ((p2.hasFDerivAt (x := x)).pow 2)
      have heq : Real.exp (2 * x 0) • ((2 : ℝ) • p0) - (2 • x 1 ^ (2 - 1)) • p1 - (2 • x 2 ^ (2 - 1)) • p2 = p2.comp L :=
        ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => Real.exp (2 * t 0) - t 1 ^ 2 - t 2 ^ 2) (p2.comp L) x; rwa [← heq]
  have hdet_eq (x : Fin 3 → ℝ) : (J x).det = 8 * Real.exp (2 * x 0) * (Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2) := by
    have he2 : Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [Matrix.det_fin_three]; simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (8 * Real.exp (2 * x 0) + 8 * x 1 ^ 2 + 8 * x 2 ^ 2) * he2
  have hdet_pos (x : Fin 3 → ℝ) : 0 < (J x).det := by rw [hdet_eq]; positivity
  have hdet_m : Measurable fun x => (J x).det := by simp_rw [hdet_eq]; fun_prop
  have himg : nullBChart '' (nullBChart ⁻¹' s) = s ∩ nullOpen := Set.ext fun q =>
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨hx, nullBChart_mem_nullOpen x⟩,
     fun ⟨hqs, hqo⟩ => ⟨nullBInv q, by simpa [nullBChart_nullBInv hqo] using hqs, nullBChart_nullBInv hqo⟩⟩
  rw [hvol_iff, ← volume_image_eq_zero_iff_of_det_pos nullBChart_injective hderiv hdet_m hdet_pos (continuous_nullBChart.measurable hs), himg]
  exact ⟨fun h0 => measure_mono_null Set.inter_subset_left h0, fun h0 => le_antisymm
    (calc volume s ≤ volume (s ∩ nullOpen ∪ nullOpenᶜ) := measure_mono fun q hq => by by_cases ho : q ∈ nullOpen <;> simp [hq, ho]
      _ ≤ volume (s ∩ nullOpen) + volume nullOpenᶜ := measure_union_le _ _
      _ = 0 := by rw [h0, volume_nullOpen_compl, add_zero]) bot_le⟩

def nullShell (n : ℕ) : Set (Fin 3 → ℝ) :=
  {q | 1 / ((n : ℝ) + 1) ≤ lightConeEnergy q ∧ lightConeEnergy q ≤ (n : ℝ) + 1}
lemma measurableSet_nullShell (n : ℕ) : MeasurableSet (nullShell n) :=
  (measurableSet_le measurable_const continuous_lightConeEnergy.measurable).inter (measurableSet_le continuous_lightConeEnergy.measurable measurable_const)
lemma lorentzNullMeasure_nullShell_lt_top (n : ℕ) : lorentzNullMeasure (nullShell n) < ∞ := by
  have hsub : nullShell n ⊆ Metric.closedBall (0 : Fin 3 → ℝ) ((n : ℝ) + 1) := fun q hq => Metric.mem_closedBall.mpr ((dist_pi_le_iff (by positivity)).mpr fun i => by
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)])).trans hq.2)
  rw [lorentzNullMeasure, withDensity_apply _ (measurableSet_nullShell n)]
  calc ∫⁻ q in nullShell n, ENNReal.ofReal (invNullEnergyDensity q) ∂volume
      ≤ ∫⁻ _ in nullShell n, ENNReal.ofReal ((n : ℝ) + 1) ∂volume := setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun q hq => ENNReal.ofReal_le_ofReal (by
        have hq0 : q ≠ 0 := (lightConeEnergy_pos_iff q).mp (lt_of_lt_of_le (by positivity) hq.1)
        simp only [invNullEnergyDensity, hq0, ↓reduceIte]; rw [div_le_iff₀ (mul_pos two_pos (lightConeEnergy_pos hq0))]
        have h1 : 1 ≤ lightConeEnergy q * ((n : ℝ) + 1) := (div_le_iff₀ (by positivity)).mp hq.1
        nlinarith [lightConeEnergy_pos hq0]))
    _ = ENNReal.ofReal ((n : ℝ) + 1) * volume (nullShell n) := by rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)
lemma lorentzNullMeasure_nullShell1_pos : 0 < lorentzNullMeasure (nullShell 1) := by
  have hsub : Metric.ball (![1, 0, 0] : Fin 3 → ℝ) (1 / 4) ⊆ nullShell 1 := fun q hq => by
    have hpi := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp (Metric.mem_ball.mp hq)
    have h0 : |q 0 - 1| < 1 / 4 := by simpa [Real.dist_eq] using hpi 0
    have h1 : |q 1| < 1 / 4 := by simpa [Real.dist_eq] using hpi 1
    have h2 : |q 2| < 1 / 4 := by simpa [Real.dist_eq] using hpi 2
    have hlo : (1 / 2 : ℝ) ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by nlinarith [(abs_lt.mp h0).1, sq_nonneg (q 1), sq_nonneg (q 2)]
    have hhi : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2, (abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
    exact ⟨by simp only [Nat.cast_one]; norm_num; rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by norm_num]; exact Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; exact hlo),
      by simp only [Nat.cast_one]; norm_num; rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by norm_num]; exact Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; exact hhi)⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub); rw [lorentzNullMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  refine (lintegral_pos_iff_support (measurable_invNullEnergyDensity.ennreal_ofReal.mono le_rfl le_rfl)).mpr ?_
  have hsup : Metric.ball (![1, 0, 0] : Fin 3 → ℝ) (1 / 4) ⊆ Function.support (fun q => ENNReal.ofReal (invNullEnergyDensity q)) := fun q hq => by
    have h0 : |q 0 - 1| < 1 / 4 := by simpa [Real.dist_eq] using (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp (Metric.mem_ball.mp hq) 0
    exact (ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos fun h => by subst h; norm_num at h0)).ne'
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, Set.inter_eq_right.mpr hsup]; exact Metric.measure_ball_pos volume _ (by norm_num)

end
end EverythingIsALie.Spacetime.Wigner