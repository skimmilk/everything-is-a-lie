/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicMultiplicity
import SymmetryPhysics.Spacetime.Wigner.MackeyFiberReindex

/-!
# Separable Tachyonic Direct-Integral Model & Unitary-Operator-Valued `SL(2, ℂ)` Cocycle

1. **`L²(TachyonChart)` Operator Primitives (`tachyonR3Equiv`, `tachyonIndMulOp`,
   `tachyonConstMulCLM`, `tachyonConstMulLIE`):** Indicator multiplication, constant fiber
   multipliers, and transport between `TachyonicInducedL2 μ E` and `Lp E 2 (tachyonR3Measure μ)`.
2. **Separable Tachyonic Direct-Integral Model (`direct_integral_model_tachyonic`):** Combines
   `exists_tachyon_const_mult_embedding`, `exists_constant_rank_fiber_equiv`, and
   `unitaryOfColumns` to realize any nontrivial separable strongly continuous covariant system on
   `T_μ` (`μ > 0`) as a constant-rank direct integral `TachyonicInducedL2 μ (FiberHilb d)` with a
   strongly measurable unitary-operator `SL(2, ℂ)` cocycle.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

/-! ### Section 1: `L²(TachyonChart)` Indicator & Constant Multiplier Primitives -/

/-- Unitary equivalence `Lp E 2 (lorentzTachyonicMeasure μ) ≃ₗᵢ[ℂ] Lp E 2 (tachyonR3Measure μ)`. -/
def tachyonR3Equiv (μ : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    TachyonicInducedL2 μ E ≃ₗᵢ[ℂ] Lp E 2 (tachyonR3Measure μ) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (Lp.compMeasurePreservingₗᵢ ℂ tachyonToR3.symm (measurePreserving_tachyonToR3_symm μ)).toLinearMap
    (Lp.compMeasurePreservingₗᵢ ℂ tachyonToR3 (measurePreserving_tachyonToR3 μ)).toLinearMap
    (LinearMap.ext fun φ => Lp.ext (by
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ tachyonToR3 (measurePreserving_tachyonToR3 μ) φ) (measurePreserving_tachyonToR3_symm μ),
        (measurePreserving_tachyonToR3_symm μ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ (measurePreserving_tachyonToR3 μ))] with r h1 h2
      simp only [Function.comp_apply] at h2
      exact h1.trans (h2.trans (by rw [tachyonToR3.apply_symm_apply]; rfl))))
    (LinearMap.ext fun ψ => Lp.ext (by
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ tachyonToR3.symm (measurePreserving_tachyonToR3_symm μ) ψ) (measurePreserving_tachyonToR3 μ),
        (measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving ψ (measurePreserving_tachyonToR3_symm μ))] with x h1 h2
      simp only [Function.comp_apply] at h2
      exact h1.trans (h2.trans (by rw [tachyonToR3.symm_apply_apply]; rfl))))
  norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ tachyonToR3.symm (measurePreserving_tachyonToR3_symm μ)).norm_map

lemma tachyonR3Equiv_coeFn (μ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ψ : TachyonicInducedL2 μ E) :
    tachyonR3Equiv μ E ψ =ᵐ[tachyonR3Measure μ] fun r => ψ (tachyonToR3.symm r) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_tachyonToR3_symm μ)

lemma tachyonR3Equiv_symm_coeFn (μ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : Lp E 2 (tachyonR3Measure μ)) :
    (tachyonR3Equiv μ E).symm φ =ᵐ[lorentzTachyonicMeasure μ] fun x => φ (tachyonToR3 x) :=
  Lp.coeFn_compMeasurePreserving φ (measurePreserving_tachyonToR3 μ)

/-- Indicator multiplication operator on `TachyonicInducedL2 μ E`. -/
def tachyonIndMulOp (μ : ℝ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (t : Set TachyonChart) :
    TachyonicInducedL2 μ E →L[ℂ] TachyonicInducedL2 μ E :=
  (tachyonR3Equiv μ E).symm.toLinearIsometry.toContinuousLinearMap ∘L
    indMulOp (E := E) (tachyonR3Measure μ) (tachyonToR3.symm ⁻¹' t) ∘L
      (tachyonR3Equiv μ E).toLinearIsometry.toContinuousLinearMap

lemma tachyonIndMulOp_coeFn {μ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {t : Set TachyonChart} (ht : MeasurableSet t) (ψ : TachyonicInducedL2 μ E) :
    tachyonIndMulOp μ t ψ =ᵐ[lorentzTachyonicMeasure μ] t.indicator ψ := by
  have ht' : MeasurableSet (tachyonToR3.symm ⁻¹' t) := tachyonToR3.symm.measurable ht
  filter_upwards [tachyonR3Equiv_symm_coeFn μ (indMulOp (E := E) (tachyonR3Measure μ) (tachyonToR3.symm ⁻¹' t) (tachyonR3Equiv μ E ψ)),
    (measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae_eq_comp (indMulOp_coeFn ht' (tachyonR3Equiv μ E ψ)),
    (measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae_eq_comp (tachyonR3Equiv_coeFn μ ψ)] with x h1 h2 h3
  simp only [Function.comp_apply] at h2 h3
  have h1' : (tachyonIndMulOp μ t ψ) x = (indMulOp (E := E) (tachyonR3Measure μ) (tachyonToR3.symm ⁻¹' t) (tachyonR3Equiv μ E ψ)) (tachyonToR3 x) := h1
  rw [h1', h2]
  have hmem : tachyonToR3 x ∈ tachyonToR3.symm ⁻¹' t ↔ x ∈ t := by simp
  by_cases hx : x ∈ t
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, h3, tachyonToR3.symm_apply_apply]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

/-- Constant fiber multiplier on `TachyonicInducedL2 μ`. -/
def tachyonConstMulCLM (μ : ℝ) {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] (T₀ : K₁ →L[ℂ] K₂) :
    TachyonicInducedL2 μ K₁ →L[ℂ] TachyonicInducedL2 μ K₂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (T₀.comp_memLp ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => Lp.ext (by
        filter_upwards [(T₀.comp_memLp (ψ₁ + ψ₂)).coeFn_toLp,
          (T₀.comp_memLp ψ₁).coeFn_toLp, (T₀.comp_memLp ψ₂).coeFn_toLp,
          Lp.coeFn_add ψ₁ ψ₂, Lp.coeFn_add ((T₀.comp_memLp ψ₁).toLp _) ((T₀.comp_memLp ψ₂).toLp _)] with x h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, h1, h2, Function.comp_apply, Function.comp_apply, Function.comp_apply, ha1, Pi.add_apply, map_add])
      map_smul' := fun c ψ => Lp.ext (by
        filter_upwards [(T₀.comp_memLp (c • ψ)).coeFn_toLp,
          (T₀.comp_memLp ψ).coeFn_toLp, Lp.coeFn_smul c ψ,
          Lp.coeFn_smul c ((T₀.comp_memLp ψ).toLp _)] with x h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, Function.comp_apply, Function.comp_apply, hs1, Pi.smul_apply, map_smul]) }
    ‖T₀‖ fun ψ => by
      change ‖(T₀.comp_memLp ψ).toLp _‖ ≤ ‖T₀‖ * ‖ψ‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm (T₀ ∘ ψ) 2 (lorentzTachyonicMeasure μ) ≤ ENNReal.ofReal ‖T₀‖ * eLpNorm ψ 2 (lorentzTachyonicMeasure μ) := by
        calc eLpNorm (T₀ ∘ ψ) 2 (lorentzTachyonicMeasure μ)
            ≤ eLpNorm (fun x => ‖T₀‖ * ‖ψ x‖) 2 (lorentzTachyonicMeasure μ) :=
              eLpNorm_mono_ae (ae_of_all _ fun x => by
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact T₀.le_opNorm (ψ x))
          _ = ENNReal.ofReal ‖T₀‖ * eLpNorm (fun x => ‖ψ x‖) 2 (lorentzTachyonicMeasure μ) := by
              rw [show (fun x => ‖T₀‖ * ‖ψ x‖) = ‖T₀‖ • (fun x => ‖ψ x‖) from rfl, eLpNorm_const_smul,
                ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
          _ = ENNReal.ofReal ‖T₀‖ * eLpNorm ψ 2 (lorentzTachyonicMeasure μ) := by
              rw [eLpNorm_norm]
      calc (eLpNorm (T₀ ∘ ψ) 2 (lorentzTachyonicMeasure μ)).toReal
          ≤ (ENNReal.ofReal ‖T₀‖ * eLpNorm ψ 2 (lorentzTachyonicMeasure μ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ψ)) hle
        _ = ‖T₀‖ * (eLpNorm ψ 2 (lorentzTachyonicMeasure μ)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

lemma tachyonConstMulCLM_coeFn (μ : ℝ) {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] (T₀ : K₁ →L[ℂ] K₂) (ψ : TachyonicInducedL2 μ K₁) :
    tachyonConstMulCLM μ T₀ ψ =ᵐ[lorentzTachyonicMeasure μ] fun x => T₀ (ψ x) :=
  (T₀.comp_memLp ψ).coeFn_toLp

lemma tachyonConstMulCLM_comp (μ : ℝ) {K₁ K₂ K₃ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃]
    (S₀ : K₂ →L[ℂ] K₃) (T₀ : K₁ →L[ℂ] K₂) :
    tachyonConstMulCLM μ (S₀ ∘L T₀) = tachyonConstMulCLM μ S₀ ∘L tachyonConstMulCLM μ T₀ :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [tachyonConstMulCLM_coeFn μ (S₀ ∘L T₀) ψ,
      tachyonConstMulCLM_coeFn μ S₀ (tachyonConstMulCLM μ T₀ ψ), tachyonConstMulCLM_coeFn μ T₀ ψ] with x h1 h2 h3
    change (tachyonConstMulCLM μ (S₀ ∘L T₀) ψ) x = (tachyonConstMulCLM μ S₀ (tachyonConstMulCLM μ T₀ ψ)) x
    rw [h1, h2, h3]; rfl)

lemma tachyonConstMulCLM_one (μ : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    tachyonConstMulCLM μ (1 : K →L[ℂ] K) = 1 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (tachyonConstMulCLM_coeFn μ (1 : K →L[ℂ] K) ψ)

lemma tachyonConstMulCLM_zero (μ : ℝ) {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] :
    tachyonConstMulCLM μ (0 : K₁ →L[ℂ] K₂) = 0 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [tachyonConstMulCLM_coeFn μ (0 : K₁ →L[ℂ] K₂) ψ, Lp.coeFn_zero K₂ 2 (lorentzTachyonicMeasure μ)] with x h1 h2
    exact h1.trans h2.symm)

lemma tachyonConstMulCLM_adjoint (μ : ℝ) {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] (T₀ : K₁ →L[ℂ] K₂) :
    ContinuousLinearMap.adjoint (tachyonConstMulCLM μ T₀) = tachyonConstMulCLM μ (ContinuousLinearMap.adjoint T₀) :=
  ((ContinuousLinearMap.eq_adjoint_iff (tachyonConstMulCLM μ (ContinuousLinearMap.adjoint T₀))
    (tachyonConstMulCLM μ T₀)).mpr fun ψ φ => by
    rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [tachyonConstMulCLM_coeFn μ (ContinuousLinearMap.adjoint T₀) ψ, tachyonConstMulCLM_coeFn μ T₀ φ] with x h1 h2
    rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]).symm

lemma tachyonConstMulCLM_injective {μ : ℝ} (hμ : 0 < μ) {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {T₀ S₀ : K₁ →L[ℂ] K₂} (h : tachyonConstMulCLM μ T₀ = tachyonConstMulCLM μ S₀) : T₀ = S₀ := by
  let B : Set TachyonChart := {true} ×ˢ tachyonBall μ
  have hBm : MeasurableSet B := (measurableSet_singleton true).prod measurableSet_ball
  obtain ⟨hBpos, hBfin⟩ := tachyonSheetBall_measure hμ true
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := congr_arg (fun L => L (indicatorConstLp 2 hBm hBfin.ne v)) h
  have hae : ∀ᵐ x ∂(lorentzTachyonicMeasure μ), x ∈ B → T₀ v = S₀ v := by
    filter_upwards [tachyonConstMulCLM_coeFn μ T₀ (indicatorConstLp 2 hBm hBfin.ne v),
      tachyonConstMulCLM_coeFn μ S₀ (indicatorConstLp 2 hBm hBfin.ne v),
      indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v)] with x hT hS hi hx
    have heq := congr_arg (fun φ : TachyonicInducedL2 μ K₂ => φ x) h1
    rw [hT, hS, hi, Set.indicator_of_mem hx] at heq; exact heq
  by_contra hne
  exact hBpos.ne' (measure_mono_null (fun x hx => show ¬ (x ∈ B → T₀ v = S₀ v) from fun himp => hne (himp hx)) (ae_iff.mp hae))

lemma nontrivial_tachyonLp_iff {μ : ℝ} (hμ : 0 < μ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Nontrivial (TachyonicInducedL2 μ K) ↔ Nontrivial K := by
  let B : Set TachyonChart := {true} ×ˢ tachyonBall μ
  have hBm : MeasurableSet B := (measurableSet_singleton true).prod measurableSet_ball
  obtain ⟨hBpos, hBfin⟩ := tachyonSheetBall_measure hμ true
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_ne (0 : TachyonicInducedL2 μ K)
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hφ (Lp.ext (ae_of_all _ fun _ => Subsingleton.elim _ _))
  · obtain ⟨v, hv⟩ := exists_ne (0 : K)
    refine ⟨⟨indicatorConstLp 2 hBm hBfin.ne v, 0, fun h0 => ?_⟩⟩
    have hae : ∀ᵐ x ∂(lorentzTachyonicMeasure μ), x ∈ B → v = 0 := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v),
        Lp.coeFn_zero K 2 (lorentzTachyonicMeasure μ)] with x h1 h2 hx
      rw [h0] at h1; have h3 := h1.symm.trans h2; rwa [Set.indicator_of_mem hx] at h3
    exact hBpos.ne' (measure_mono_null (fun x hx => show ¬ (x ∈ B → v = 0) from fun himp => hv (himp hx)) (ae_iff.mp hae))

/-- Constant fiber unitary equivalence `TachyonicInducedL2 μ K₁ ≃ₗᵢ[ℂ] TachyonicInducedL2 μ K₂`. -/
def tachyonConstMulLIE (μ : ℝ) {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] (W₀ : K₁ ≃ₗᵢ[ℂ] K₂) :
    TachyonicInducedL2 μ K₁ ≃ₗᵢ[ℂ] TachyonicInducedL2 μ K₂ where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (tachyonConstMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap).toLinearMap
    (tachyonConstMulCLM μ W₀.symm.toLinearIsometry.toContinuousLinearMap).toLinearMap
    (LinearMap.ext fun φ => by
      change (tachyonConstMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap ∘L
        tachyonConstMulCLM μ W₀.symm.toLinearIsometry.toContinuousLinearMap) φ = φ
      rw [← tachyonConstMulCLM_comp]
      have h1 : W₀.toLinearIsometry.toContinuousLinearMap ∘L W₀.symm.toLinearIsometry.toContinuousLinearMap = 1 :=
        ContinuousLinearMap.ext fun v => W₀.apply_symm_apply v
      rw [h1, tachyonConstMulCLM_one]; rfl)
    (LinearMap.ext fun ψ => by
      change (tachyonConstMulCLM μ W₀.symm.toLinearIsometry.toContinuousLinearMap ∘L
        tachyonConstMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap) ψ = ψ
      rw [← tachyonConstMulCLM_comp]
      have h1 : W₀.symm.toLinearIsometry.toContinuousLinearMap ∘L W₀.toLinearIsometry.toContinuousLinearMap = 1 :=
        ContinuousLinearMap.ext fun v => W₀.symm_apply_apply v
      rw [h1, tachyonConstMulCLM_one]; rfl)
  norm_map' ψ := by
    change ‖tachyonConstMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap ψ‖ = ‖ψ‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae ((tachyonConstMulCLM_coeFn μ _ ψ).mono fun x hx => by rw [hx]; exact W₀.norm_map _)

lemma tachyonConstMulLIE_coeFn (μ : ℝ) {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] (W₀ : K₁ ≃ₗᵢ[ℂ] K₂) (ψ : TachyonicInducedL2 μ K₁) :
    tachyonConstMulLIE μ W₀ ψ =ᵐ[lorentzTachyonicMeasure μ] fun x => W₀ (ψ x) :=
  tachyonConstMulCLM_coeFn μ W₀.toLinearIsometry.toContinuousLinearMap ψ

/-! ### Section 2: Separable Tachyonic Direct-Integral Model (`direct_integral_model_tachyonic`) -/

/-- **Separable Tachyonic Direct-Integral Model (`p² = -μ² < 0`):** Any nontrivial separable
strongly continuous unitary representation of `PoincareCover` with a covariant momentum PVM
concentrated on `momentumOrbit (tachyonicRep μ)` (`μ > 0`) is unitarily equivalent to a
constant-rank direct integral `TachyonicInducedL2 μ (FiberHilb d)` (`d : ℕ∞`, `d ≠ 0`),
intertwining the PVM with `tachyonIndMulOp`, translations with `exp(i a · tachyonVec μ x)`, and
Lorentz boosts with a strongly measurable unitary-operator-valued `SL(2, ℂ)` cocycle. -/
theorem direct_integral_model_tachyonic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {μ : ℝ} (hμ : 0 < μ) (horb : P.E (momentumOrbit (tachyonicRep μ)) = 1) :
    ∃ (d : ℕ∞) (_ : d ≠ 0) (W : H ≃ₗᵢ[ℂ] TachyonicInducedL2 μ (FiberHilb d))
      (U' : PoincareCover →* (TachyonicInducedL2 μ (FiberHilb d) →ₗᵢ[ℂ] TachyonicInducedL2 μ (FiberHilb d)))
      (α : SL2C → TachyonChart → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d)),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        tachyonIndMulOp (E := FiberHilb d) μ (tachyonVec μ ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzTachyonicMeasure μ]
        fun x => Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) • φ x) ∧
      (∀ A (v : FiberHilb d), StronglyMeasurable fun x => α A x v) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzTachyonicMeasure μ]
        fun x => α A x (φ (boostTachyon μ A⁻¹ x))) ∧
      (∀ A B, ∀ᵐ x ∂lorentzTachyonicMeasure μ, α (A * B) x = α A x * α B (boostTachyon μ A⁻¹ x)) := by
  classical
  let νR := tachyonR3Measure μ; let ch := tachyonChartR3 μ; have hch := measurable_tachyonChartR3 μ
  let boost := boostTachyonR3 μ; have hboost_mp := measurePreserving_boostTachyonR3 μ
  let D := tachyonShellPartR3 μ; have hDm := measurableSet_tachyonShellPartR3 μ
  have hDd := pairwise_disjoint_tachyonShellPartR3 μ; have hDfin := tachyonR3Measure_shellPart_lt_top μ
  have hDae := ae_exists_mem_tachyonShellPartR3 μ
  obtain ⟨S, hSm, d, hd, W₀, W₀_inv, hmult, hWW, hW_inv, hW₀_P⟩ :=
    exists_tachyon_const_mult_embedding P hU_cont hμ horb
  obtain ⟨WR, hWR_P⟩ := exists_constant_rank_fiber_equiv hch hSm d hmult W₀ W₀_inv hWW hW_inv hW₀_P
  let UR : PoincareCover →* (Lp (FiberHilb d) 2 νR →ₗᵢ[ℂ] Lp (FiberHilb d) 2 νR) :=
    { toFun := fun g => (WR.toLinearIsometry.comp (U g)).comp WR.symm.toLinearIsometry
      map_one' := LinearIsometry.ext fun φ => by simp
      map_mul' := fun g₁ g₂ => LinearIsometry.ext fun φ => by simp [map_mul] }
  have hUR_trans (a : Momentum) (φ : Lp (FiberHilb d) 2 νR) :
      UR (poincareTrans a) φ =ᵐ[νR] fun r => Complex.exp (I * (minkDot a (ch r) : ℂ)) • φ r := by
    let ea : (Fin 3 → ℝ) → ℂ := fun r => Complex.exp (I * (minkDot a (ch r) : ℂ))
    have hea_m : Measurable ea := Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (((((measurable_const.mul ((measurable_pi_apply 0).comp hch)).sub (measurable_const.mul ((measurable_pi_apply 1).comp hch))).sub
        (measurable_const.mul ((measurable_pi_apply 2).comp hch))).sub (measurable_const.mul ((measurable_pi_apply 3).comp hch))))))
    have hea_norm (r : Fin 3 → ℝ) : ‖ea r‖ = 1 := by simp only [ea, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hmem_e (χ : Lp (FiberHilb d) 2 νR) : MemLp (fun r => ea r • χ r) 2 νR :=
      ⟨hea_m.aestronglyMeasurable.smul (Lp.aestronglyMeasurable χ),
       by rw [eLpNorm_congr_norm_ae (g := χ) (ae_of_all _ fun r => by rw [norm_smul, hea_norm, one_mul])]; exact Lp.eLpNorm_lt_top χ⟩
    let Ta : Lp (FiberHilb d) 2 νR →L[ℂ] Lp (FiberHilb d) 2 νR := LinearMap.mkContinuous
      { toFun := fun χ => (hmem_e χ).toLp _
        map_add' := fun χ₁ χ₂ => Lp.ext (by
          filter_upwards [(hmem_e (χ₁ + χ₂)).coeFn_toLp, (hmem_e χ₁).coeFn_toLp, (hmem_e χ₂).coeFn_toLp,
            Lp.coeFn_add χ₁ χ₂, Lp.coeFn_add ((hmem_e χ₁).toLp _) ((hmem_e χ₂).toLp _)] with r h12 h1 h2 ha1 ha2
          rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, smul_add])
        map_smul' := fun c χ => Lp.ext (by
          filter_upwards [(hmem_e (c • χ)).coeFn_toLp, (hmem_e χ).coeFn_toLp, Lp.coeFn_smul c χ,
            Lp.coeFn_smul c ((hmem_e χ).toLp _)] with r h1 h2 hs1 hs2
          rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply, smul_comm]) }
      1 fun χ => by
        rw [one_mul]; change ‖(hmem_e χ).toLp _‖ ≤ ‖χ‖
        rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_norm_ae (g := χ) (ae_of_all _ fun r => by rw [norm_smul, hea_norm, one_mul])]
    have hEq_op : (UR (poincareTrans a)).toContinuousLinearMap = Ta := sub_eq_zero.mp (clm_eq_zero_of_inner_self_zero_fiber _ fun χ => by
      rw [_root_.sub_apply, inner_sub_right, sub_eq_zero]; let ψ := WR.symm χ
      have hLHS : ⟪χ, UR (poincareTrans a) χ⟫_ℂ = ⟪ψ, U (poincareTrans a) ψ⟫_ℂ := by
        change ⟪χ, WR (U (poincareTrans a) ψ)⟫_ℂ = _; rw [← WR.inner_map_map ψ (U (poincareTrans a) ψ), WR.apply_symm_apply]
      let χm := (Lp.aestronglyMeasurable χ).mk χ; have hχm_eq : χ =ᵐ[νR] χm := (Lp.aestronglyMeasurable χ).ae_eq_mk
      let σ : (Fin 3 → ℝ) → ℝ≥0∞ := fun r => ENNReal.ofReal (‖χm r‖ ^ 2)
      have hσ_m : Measurable σ := (((Lp.aestronglyMeasurable χ).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
      have hint_χ : Integrable (fun r => ‖χm r‖ ^ 2) νR :=
        (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) χ χ).re : Integrable (fun r => ‖χ r‖ ^ 2) νR).congr (hχm_eq.mono fun r hr => by dsimp only; rw [hr])
      have hspec : P.toMomentumPVM.spectralMeasure ψ = Measure.map ch (νR.withDensity σ) := Measure.ext fun s hs => by
        rw [P.toMomentumPVM.spectralMeasure_apply ψ hs, Measure.map_apply hch hs, withDensity_apply _ (hch hs),
          ← ofReal_integral_eq_lintegral_ofReal hint_χ.integrableOn (ae_of_all _ fun _ => sq_nonneg _), ← integral_indicator (hch hs)]
        congr 1; have hWnorm : ‖P.E s ψ‖ = ‖indMulOp (E := FiberHilb d) νR (ch ⁻¹' s) χ‖ := by
          have h : WR (P.E s ψ) = indMulOp (E := FiberHilb d) νR (ch ⁻¹' s) (WR ψ) := congr_arg (fun L : H →L[ℂ] Lp (FiberHilb d) 2 νR => L ψ) (hWR_P s hs)
          rw [WR.apply_symm_apply χ] at h; rw [← WR.norm_map (P.E s ψ), h]
        rw [hWnorm]; let φs := indMulOp (E := FiberHilb d) νR (ch ⁻¹' s) χ
        have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) φs φs); rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) φs φs)] at hi
        rw [show ‖φs‖ ^ 2 = ∫ r, ‖φs r‖ ^ 2 ∂νR by simpa only [inner_self_eq_norm_sq] using hi]
        refine integral_congr_ae ?_; filter_upwards [indMulOp_coeFn (hch hs) χ, hχm_eq] with r h1 h2
        rw [h1]; by_cases hr : r ∈ ch ⁻¹' s <;> simp [ch, Set.indicator, hr, h2]
      have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by
          unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub
            (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))
      change ⟪χ, UR (poincareTrans a) χ⟫_ℂ = ⟪χ, Ta χ⟫_ℂ
      rw [hLHS, P.trans_spectral a ψ, hspec, integral_map hch.aemeasurable hcont_exp.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hσ_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [(hmem_e χ).coeFn_toLp, hχm_eq] with r h1 h2
      change ((ENNReal.ofReal (‖χm r‖ ^ 2)).toReal : ℝ) • ea r = ⟪χ r, ((hmem_e χ).toLp _) r⟫_ℂ
      rw [h1, inner_smul_right, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← h2, inner_self_eq_norm_sq_to_K]; simp [mul_comm])
    exact (congr_arg (fun L : Lp (FiberHilb d) 2 νR →L[ℂ] Lp (FiberHilb d) 2 νR => L φ) hEq_op) ▸ (hmem_e φ).coeFn_toLp
  have hcoc_ex : ∀ A : SL2C, ∃ αA : (Fin 3 → ℝ) → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d),
      (∀ v : FiberHilb d, StronglyMeasurable fun r => αA r v) ∧
      (∀ φ : Lp (FiberHilb d) 2 νR, UR (poincareRot A) φ =ᵐ[νR] fun r => αA r (φ (boost A⁻¹ r))) := fun A => by
    let C_A : Lp (FiberHilb d) 2 νR ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 νR :=
      { toLinearEquiv := LinearEquiv.ofLinearMap (Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A)).toLinearMap
          (Lp.compMeasurePreservingₗᵢ ℂ (boost A⁻¹) (hboost_mp A⁻¹)).toLinearMap
          (LinearMap.ext fun φ => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ (boost A⁻¹) (hboost_mp A⁻¹) φ) (hboost_mp A),
              (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ (hboost_mp A⁻¹)),
              boostTachyonR3_good_ae μ A⁻¹] with r h1 h2 hgood
            simp only [Function.comp_apply, inv_inv] at h2 hgood
            exact h1.trans (h2.trans (congr_arg φ hgood.2))))
          (LinearMap.ext fun φ => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A) φ) (hboost_mp A⁻¹),
              (hboost_mp A⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ (hboost_mp A)),
              boostTachyonR3_good_ae μ A] with r h1 h2 hgood
            simp only [Function.comp_apply] at h2
            exact h1.trans (h2.trans (congr_arg φ hgood.2))))
        norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A)).norm_map }
    have hURinv : UR (poincareRot A) * UR (poincareRot A⁻¹) = 1 ∧ UR (poincareRot A⁻¹) * UR (poincareRot A) = 1 :=
      ⟨by rw [← map_mul, show poincareRot A * poincareRot A⁻¹ = 1 from PoincareCover.ext (mul_inv_cancel A) (by change 0 + sl2Act A 0 = 0; rw [sl2Act_zero, add_zero]), map_one],
       by rw [← map_mul, show poincareRot A⁻¹ * poincareRot A = 1 from PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero]), map_one]⟩
    let UR_A : Lp (FiberHilb d) 2 νR ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 νR :=
      { toLinearEquiv := LinearEquiv.ofLinearMap (UR (poincareRot A)).toLinearMap (UR (poincareRot A⁻¹)).toLinearMap
          (LinearMap.ext fun φ => congr_arg (fun L : Lp (FiberHilb d) 2 νR →ₗᵢ[ℂ] Lp (FiberHilb d) 2 νR => L φ) hURinv.1)
          (LinearMap.ext fun φ => congr_arg (fun L : Lp (FiberHilb d) 2 νR →ₗᵢ[ℂ] Lp (FiberHilb d) 2 νR => L φ) hURinv.2)
        norm_map' := (UR (poincareRot A)).norm_map }
    let M_A : Lp (FiberHilb d) 2 νR ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 νR := C_A.trans UR_A
    have hM_comm (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) (φ : Lp (FiberHilb d) 2 νR) :
        M_A (indMulOp (E := FiberHilb d) νR t φ) = indMulOp (E := FiberHilb d) νR t (M_A φ) := by
      let s := tachyonUnchartR3 ⁻¹' t; have hs : MeasurableSet s := measurable_tachyonUnchartR3 ht
      have hpre_eq : indMulOp (E := FiberHilb d) νR (ch ⁻¹' s) = indMulOp (E := FiberHilb d) νR t :=
        indMulOp_congr_ae_tm (hch hs) ht ((tachyonUnchartR3_chartR3_ae μ).mono fun r hr => by
          change tachyonUnchartR3 (tachyonChartR3 μ r) ∈ t ↔ r ∈ t; rw [hr])
      have hC_comm : C_A (indMulOp (E := FiberHilb d) νR t φ) = indMulOp (E := FiberHilb d) νR (ch ⁻¹' (sl2Act A⁻¹ '' s)) (C_A φ) := Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (indMulOp (E := FiberHilb d) νR t φ) (hboost_mp A),
          (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (indMulOp_coeFn ht φ),
          indMulOp_coeFn (hch (measurableSet_sl2Act_image A⁻¹ hs)) (C_A φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A),
          boostTachyonR3_good_ae μ A⁻¹, (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (tachyonUnchartR3_chartR3_ae μ)] with r h1 h2 h3 h4 hgood hinv
        simp only [Function.comp_apply, inv_inv] at h2 hgood hinv
        change (Lp.compMeasurePreserving (boost A) (hboost_mp A) _) r = _
        rw [h1, Function.comp_apply, h2, h3]; have h4' : (C_A φ) r = φ (boost A r) := h4
        have hmem : boost A r ∈ t ↔ r ∈ ch ⁻¹' (sl2Act A⁻¹ '' s) := by
          rw [Set.mem_preimage, sl2Act_image_eq_preimage, inv_inv, Set.mem_preimage]
          change boostTachyonR3 μ A r ∈ t ↔ tachyonUnchartR3 (sl2Act A (tachyonChartR3 μ r)) ∈ t
          rw [← hgood.1, hinv]
        by_cases hr : r ∈ ch ⁻¹' (sl2Act A⁻¹ '' s)
        · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hmem.mpr hr), h4']
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (mt hmem.mp hr)])
      have hss : sl2Act A '' (sl2Act A⁻¹ '' s) = s := by rw [← Set.image_comp]; ext p; simp [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      have hW_ind (u : Set Momentum) (hu : MeasurableSet u) (χ : Lp (FiberHilb d) 2 νR) :
          indMulOp (E := FiberHilb d) νR (ch ⁻¹' u) χ = WR (P.E u (WR.symm χ)) := by
        simpa [WR.apply_symm_apply] using (congr_arg (fun L : H →L[ℂ] Lp (FiberHilb d) 2 νR => L (WR.symm χ)) (hWR_P u hu)).symm
      change UR (poincareRot A) (C_A (indMulOp (E := FiberHilb d) νR t φ)) = indMulOp (E := FiberHilb d) νR t (UR (poincareRot A) (C_A φ))
      rw [hC_comm, hW_ind _ (measurableSet_sl2Act_image A⁻¹ hs), show UR (poincareRot A) (WR (P.E (sl2Act A⁻¹ '' s) (WR.symm (C_A φ)))) = WR (U (poincareRot A) (P.E (sl2Act A⁻¹ '' s) (WR.symm (C_A φ)))) by simp [UR]]
      have hPcov := congr_arg (fun L : H →L[ℂ] H => L (U (poincareRot A) (WR.symm (C_A φ)))) (P.covariant A (measurableSet_sl2Act_image A⁻¹ hs))
      have hU_inv : U (poincareRot A⁻¹) (U (poincareRot A) (WR.symm (C_A φ))) = WR.symm (C_A φ) := by
        have h1 : poincareRot A⁻¹ * poincareRot A = 1 := PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero])
        simpa using congr_arg (fun L : H →ₗᵢ[ℂ] H => L (WR.symm (C_A φ))) (by rw [← map_mul, h1, map_one] : U (poincareRot A⁻¹) * U (poincareRot A) = 1)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hU_inv, hss] at hPcov
      rw [hPcov, ← hpre_eq, hW_ind s hs]; simp [UR]
    have hMs_comm (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) (φ : Lp (FiberHilb d) 2 νR) :
        M_A.symm (indMulOp (E := FiberHilb d) νR t φ) = indMulOp (E := FiberHilb d) νR t (M_A.symm φ) :=
      M_A.injective (by rw [M_A.apply_symm_apply, hM_comm t ht, M_A.apply_symm_apply])
    let b := fiberBasis d
    let gk (j : FiberIdx d) (k : ℕ) := (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j)))).mk _
    let hk (i : FiberIdx d) (k : ℕ) := (Lp.aestronglyMeasurable (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)))).mk _
    let g (j : FiberIdx d) (r : Fin 3 → ℝ) : FiberHilb d := if h : ∃ k, r ∈ D k then gk j (Nat.find h) r else 0
    let h (i : FiberIdx d) (r : Fin 3 → ℝ) : FiberHilb d := if h : ∃ k, r ∈ D k then hk i (Nat.find h) r else 0
    have hsm_glue (f : ℕ → (Fin 3 → ℝ) → FiberHilb d) (hf : ∀ k, StronglyMeasurable (f k)) :
        StronglyMeasurable fun r => if h : ∃ k, r ∈ D k then f (Nat.find h) r else 0 :=
      stronglyMeasurable_of_tendsto atTop
        (fun N => Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ => (hf k).indicator (hDm k))
        (tendsto_pi_nhds.mpr fun r => by
          by_cases hex : ∃ k, r ∈ D k
          · have ⟨k, hrk⟩ := hex
            have hfind : Nat.find hex = k := by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hrk
            exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => by
              rw [Finset.sum_eq_single k (fun m _ hmk => Set.indicator_of_notMem (Set.disjoint_left.mp (hDd hmk.symm) hrk) _)
                (fun hk => absurd (Finset.mem_range.mpr (by omega)) hk), Set.indicator_of_mem hrk, dif_pos hex, hfind]
          · exact tendsto_const_nhds.congr fun N => by
              rw [dif_neg hex]; exact (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hrk => hex ⟨k, hrk⟩) _).symm)
    have hg_sm (j : FiberIdx d) : StronglyMeasurable (g j) := hsm_glue (gk j) fun k => (Lp.aestronglyMeasurable _).stronglyMeasurable_mk
    have hh_sm (i : FiberIdx d) : StronglyMeasurable (h i) := hsm_glue (hk i) fun k => (Lp.aestronglyMeasurable _).stronglyMeasurable_mk
    have hg_eq (j : FiberIdx d) (k : ℕ) {r : Fin 3 → ℝ} (hr : r ∈ D k) : g j r = gk j k r := by
      have hex : ∃ m, r ∈ D m := ⟨k, hr⟩; simp [g, hex, show Nat.find hex = k by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hr]
    have hh_eq (i : FiberIdx d) (k : ℕ) {r : Fin 3 → ℝ} (hr : r ∈ D k) : h i r = hk i k r := by
      have hex : ∃ m, r ∈ D m := ⟨k, hr⟩; simp [h, hex, show Nat.find hex = k by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hr]
    have hM_ind (j : FiberIdx d) (k : ℕ) {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hED : E ⊆ D k) :
        M_A (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (b j)) =ᵐ[νR] E.indicator (g j) := by
      rw [indMulOp_indicatorConstLp_of_subset (hDm k) (hDfin k) hEm hED (b j), hM_comm E hEm]
      filter_upwards [indMulOp_coeFn hEm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j))), (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j)))).ae_eq_mk] with r ha hb
      rw [ha]; by_cases hr : r ∈ E <;> [rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, hb, hg_eq j k (hED hr)]; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]]
    have hMs_ind (i : FiberIdx d) (k : ℕ) {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hED : E ⊆ D k) :
        M_A.symm (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (b i)) =ᵐ[νR] E.indicator (h i) := by
      rw [indMulOp_indicatorConstLp_of_subset (hDm k) (hDfin k) hEm hED (b i), hMs_comm E hEm]
      filter_upwards [indMulOp_coeFn hEm (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))), (Lp.aestronglyMeasurable (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)))).ae_eq_mk] with r ha hb
      rw [ha]; by_cases hr : r ∈ E <;> [rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, hb, hh_eq i k (hED hr)]; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]]
    have hinner_eq {f₁ f₂ : (Fin 3 → ℝ) → ℂ} (h1 : ∀ k, Integrable ((D k).indicator f₁) νR) (h2 : ∀ k, Integrable ((D k).indicator f₂) νR)
        (hint : ∀ k (E : Set (Fin 3 → ℝ)), MeasurableSet E → E ⊆ D k → ∫ r in E, f₁ r ∂νR = ∫ r in E, f₂ r ∂νR) : f₁ =ᵐ[νR] f₂ := by
      have hp (k : ℕ) : ∀ᵐ r ∂νR, r ∈ D k → f₁ r = f₂ r := by
        have hz := ae_eq_zero_of_forall_setIntegral_zero_complex ((h1 k).sub (h2 k)) fun t ht => by
          let E := t ∩ D k; have hEm := ht.inter (hDm k)
          have hte : t.indicator ((D k).indicator f₁ - (D k).indicator f₂) = E.indicator (fun r => f₁ r - f₂ r) :=
            funext fun r => by by_cases a : r ∈ t <;> by_cases c : r ∈ D k <;> simp [E, Set.indicator, a, c]
          rw [← integral_indicator ht, hte, integral_indicator hEm,
            integral_sub (((integrable_indicator_iff (hDm k)).mp (h1 k)).mono_set Set.inter_subset_right) (((integrable_indicator_iff (hDm k)).mp (h2 k)).mono_set Set.inter_subset_right),
            hint k E hEm Set.inter_subset_right, sub_self]
        exact hz.mono fun r hr hrk => by simpa [Set.indicator_of_mem hrk, sub_eq_zero] using hr
      filter_upwards [hDae, ae_all_iff.mpr hp] with r ⟨k, hrk⟩ hall; exact hall k hrk
    have hgg (j j' : FiberIdx d) : ∀ᵐ r ∂νR, ⟪g j r, g j' r⟫_ℂ = if j = j' then 1 else 0 :=
      hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j))) (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j')))).congr (by
        filter_upwards [hM_ind j k (hDm k) Set.Subset.rfl, hM_ind j' k (hDm k) Set.Subset.rfl] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ D k <;> simp [D, Set.indicator, hr]))
        (fun k => (integrableOn_const (hDfin k).ne).integrable_indicator (hDm k)) fun k E hEm hED => by
          have hEfin := (measure_mono hED).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b j); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (b j')
          have hL : ∫ r in E, ⟪g j r, g j' r⟫_ℂ ∂νR = ⟪M_A ψ1, M_A ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hM_ind j k hEm hED, hM_ind j' k hEm hED] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr]
          rw [hL, M_A.inner_map_map, L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b j), indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b j')] with r h1 h2
          rw [h1, h2]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr, b, fiberBasis_inner]
    have hhh (i i' : FiberIdx d) : ∀ᵐ r ∂νR, ⟪h i r, h i' r⟫_ℂ = if i = i' then 1 else 0 :=
      hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i')))).congr (by
        filter_upwards [hMs_ind i k (hDm k) Set.Subset.rfl, hMs_ind i' k (hDm k) Set.Subset.rfl] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ D k <;> simp [D, Set.indicator, hr]))
        (fun k => (integrableOn_const (hDfin k).ne).integrable_indicator (hDm k)) fun k E hEm hED => by
          have hEfin := (measure_mono hED).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b i); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (b i')
          have hL : ∫ r in E, ⟪h i r, h i' r⟫_ℂ ∂νR = ⟪M_A.symm ψ1, M_A.symm ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hMs_ind i k hEm hED, hMs_ind i' k hEm hED] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr]
          rw [hL, M_A.symm.inner_map_map, L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i), indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i')] with r h1 h2
          rw [h1, h2]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr, b, fiberBasis_inner]
    have hgh (i j : FiberIdx d) : ∀ᵐ r ∂νR, ⟪b i, g j r⟫_ℂ = ⟪h i r, b j⟫_ℂ :=
      hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)) (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j)))).congr (by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := b i), hM_ind j k (hDm k) Set.Subset.rfl] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ D k <;> simp [D, Set.indicator, hr]))
        (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))) (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j))).congr (by
          filter_upwards [hMs_ind i k (hDm k) Set.Subset.rfl, indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := b j)] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ D k <;> simp [D, Set.indicator, hr]))
        fun k E hEm hED => by
          have hEfin := (measure_mono hED).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b i); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (b j)
          have hL : ∫ r in E, ⟪b i, g j r⟫_ℂ ∂νR = ⟪ψ1, M_A ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i), hM_ind j k hEm hED] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr]
          have hR : ∫ r in E, ⟪h i r, b j⟫_ℂ ∂νR = ⟪M_A.symm ψ1, ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hMs_ind i k hEm hED, indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b j)] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr]
          rw [hL, hR, ← M_A.inner_map_map (M_A.symm ψ1) ψ2, M_A.apply_symm_apply]
    have : Countable (FiberIdx d) := countable_fiberIdx d
    let GA : Set (Fin 3 → ℝ) := {r | (∀ j j', ⟪g j r, g j' r⟫_ℂ = if j = j' then 1 else 0) ∧ (∀ i i', ⟪h i r, h i' r⟫_ℂ = if i = i' then 1 else 0) ∧ (∀ i j, ⟪b i, g j r⟫_ℂ = ⟪h i r, b j⟫_ℂ)}
    have hGAm : MeasurableSet GA := by
      have hGAeq : GA = ((⋂ j, ⋂ j', {r | ⟪g j r, g j' r⟫_ℂ = if j = j' then 1 else 0}) ∩
          (⋂ i, ⋂ i', {r | ⟪h i r, h i' r⟫_ℂ = if i = i' then 1 else 0})) ∩
          (⋂ i, ⋂ j, {r | ⟪b i, g j r⟫_ℂ = ⟪h i r, b j⟫_ℂ}) := by ext r; simp [GA, and_assoc]
      rw [hGAeq]
      exact ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' => measurableSet_eq_fun ((hg_sm j).inner (hg_sm j')).measurable measurable_const).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun i' => measurableSet_eq_fun ((hh_sm i).inner (hh_sm i')).measurable measurable_const)).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_eq_fun (stronglyMeasurable_const.inner (hg_sm j)).measurable ((hh_sm i).inner stronglyMeasurable_const).measurable)
    have hGA_ae : ∀ᵐ r ∂νR, r ∈ GA := by
      filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun j' => hgg j j', ae_all_iff.mpr fun i => ae_all_iff.mpr fun i' => hhh i i',
        ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hgh i j] with r h1 h2 h3; exact ⟨h1, h2, h3⟩
    let αA (r : Fin 3 → ℝ) : FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d := if hr : r ∈ GA then unitaryOfColumns d (fun j => g j r) (fun i => h i r) hr.1 hr.2.1 hr.2.2 else LinearIsometryEquiv.refl ℂ (FiberHilb d)
    have hα_sm (v : FiberHilb d) : StronglyMeasurable fun r => αA r v := stronglyMeasurable_fiberHilb_of_coord d fun i => by
      have heq : (fun r => fiberCoord d (αA r v) i) = fun r => if r ∈ GA then ⟪h i r, v⟫_ℂ else fiberCoord d v i := funext fun r => by
        dsimp only [αA]; split_ifs with hr <;> [exact unitaryOfColumns_coord d _ _ _ _ _ v i; rfl]
      rw [heq]; exact Measurable.ite hGAm ((hh_sm i).inner stronglyMeasurable_const).measurable measurable_const
    have hM_act (φ : Lp (FiberHilb d) 2 νR) : M_A φ =ᵐ[νR] fun r => αA r (φ r) := by
      have hcoord_eq (i : FiberIdx d) : (fun r => ⟪b i, (M_A φ) r⟫_ℂ) =ᵐ[νR] fun r => ⟪h i r, φ r⟫_ℂ :=
        hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)) (M_A φ)).congr (by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := b i)] with r h1; rw [h1]; by_cases hr : r ∈ D k <;> simp [D, Set.indicator, hr]))
          (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))) φ).congr (by
            filter_upwards [hMs_ind i k (hDm k) Set.Subset.rfl] with r h1; rw [h1]; by_cases hr : r ∈ D k <;> simp [D, Set.indicator, hr]))
          fun k E hEm hED => by
            have hEfin := (measure_mono hED).trans_lt (hDfin k); let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b i)
            have hL : ∫ r in E, ⟪b i, (M_A φ) r⟫_ℂ ∂νR = ⟪ψ1, M_A φ⟫_ℂ := by
              rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
              filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i)] with r h1; rw [h1]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr]
            have hR : ∫ r in E, ⟪h i r, φ r⟫_ℂ ∂νR = ⟪M_A.symm ψ1, φ⟫_ℂ := by
              rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
              filter_upwards [hMs_ind i k hEm hED] with r h1; rw [h1]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr]
            rw [hL, hR, ← M_A.inner_map_map (M_A.symm ψ1) φ, M_A.apply_symm_apply]
      filter_upwards [hGA_ae, ae_all_iff.mpr hcoord_eq] with r hr hall
      refine fiberHilb_ext d fun i => ?_; rw [← inner_fiberBasis_left, hall i]; dsimp only [αA]; rw [dif_pos hr, unitaryOfColumns_coord]
    refine ⟨αA, hα_sm, fun φ => ?_⟩
    have hMC : UR (poincareRot A) φ = M_A (C_A.symm φ) := by change UR_A φ = UR_A (C_A (C_A.symm φ)); rw [C_A.apply_symm_apply]
    rw [hMC]; filter_upwards [hM_act (C_A.symm φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A⁻¹)] with r h1 h2
    have h2' : (C_A.symm φ) r = φ (boost A⁻¹ r) := h2; rw [h1, h2']
  choose αR hαR_sm hUR_rot using hcoc_ex
  -- Pull back from `Lp (FiberHilb d) 2 νR` to `TachyonicInducedL2 μ (FiberHilb d)` via `tachyonR3Equiv`
  let E := tachyonR3Equiv μ (FiberHilb d)
  let W : H ≃ₗᵢ[ℂ] TachyonicInducedL2 μ (FiberHilb d) := WR.trans E.symm
  let U' : PoincareCover →* (TachyonicInducedL2 μ (FiberHilb d) →ₗᵢ[ℂ] TachyonicInducedL2 μ (FiberHilb d)) :=
    { toFun := fun g => (E.symm.toLinearIsometry.comp (UR g)).comp E.toLinearIsometry
      map_one' := LinearIsometry.ext fun ψ => by simp
      map_mul' := fun g₁ g₂ => LinearIsometry.ext fun ψ => by simp [map_mul] }
  let α : SL2C → TachyonChart → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d) := fun A x => αR A (tachyonToR3 x)
  have hU'_rot (A : SL2C) (φ : TachyonicInducedL2 μ (FiberHilb d)) :
      U' (poincareRot A) φ =ᵐ[lorentzTachyonicMeasure μ] fun x => α A x (φ (boostTachyon μ A⁻¹ x)) := by
    filter_upwards [tachyonR3Equiv_symm_coeFn μ (UR (poincareRot A) (E φ)),
      (measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae_eq_comp (hUR_rot A (E φ)),
      (measurePreserving_boostTachyon μ A⁻¹).quasiMeasurePreserving.ae_eq_comp
        ((measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae_eq_comp (tachyonR3Equiv_coeFn μ φ))] with x h1 h2 h3
    simp only [Function.comp_apply] at h2 h3
    change (E.symm (UR (poincareRot A) (E φ))) x = _
    rw [h1, h2]; dsimp only [α, boost, boostTachyonR3]
    rw [tachyonToR3.symm_apply_apply]; congr 1
    exact h3.trans (by rw [tachyonToR3.symm_apply_apply])
  refine ⟨d, hd, W, U', α, fun g ψ => by simp [W, U', UR], fun s hs => ContinuousLinearMap.ext fun ψ => ?_,
    fun a φ => ?_, fun A v => (hαR_sm A v).comp_measurable tachyonToR3.measurable, hU'_rot, fun A B => ?_⟩
  · change E.symm (WR (P.E s ψ)) = E.symm (indMulOp (E := FiberHilb d) νR (tachyonToR3.symm ⁻¹' (tachyonVec μ ⁻¹' s)) (E (E.symm (WR ψ))))
    rw [E.apply_symm_apply]; exact congr_arg E.symm (congr_arg (fun L => L ψ) (hWR_P s hs))
  · filter_upwards [tachyonR3Equiv_symm_coeFn μ (UR (poincareTrans a) (E φ)),
      (measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae_eq_comp (hUR_trans a (E φ)),
      (measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae_eq_comp (tachyonR3Equiv_coeFn μ φ)] with x h1 h2 h3
    simp only [Function.comp_apply] at h2 h3
    change (E.symm (UR (poincareTrans a) (E φ))) x = _; rw [h1, h2, h3]
    simp [ch, tachyonChartR3]
  · have : Countable (FiberIdx d) := countable_fiberIdx d
    have hpiece (k : ℕ) (j : FiberIdx d) :
        ∀ᵐ x ∂(lorentzTachyonicMeasure μ), x ∈ tachyonToR3.symm '' D k →
          α (A * B) x (fiberBasis d j) = α A x (α B (boostTachyon μ A⁻¹ x) (fiberBasis d j)) := by
      let Dk : Set TachyonChart := tachyonToR3 ⁻¹' D k
      have hDkm : MeasurableSet Dk := tachyonToR3.measurable (hDm k)
      have hDkfin : lorentzTachyonicMeasure μ Dk < ∞ := by
        rw [show lorentzTachyonicMeasure μ Dk = νR (D k) from (Measure.map_apply tachyonToR3.measurable (hDm k)).symm]; exact hDfin k
      let ψ : TachyonicInducedL2 μ (FiberHilb d) :=
        Lp.compMeasurePreservingₗᵢ ℂ (boostTachyon μ (A * B)) (measurePreserving_boostTachyon μ (A * B))
          (indicatorConstLp 2 hDkm hDkfin.ne (fiberBasis d j))
      have hψ_ae : ∀ᵐ x ∂(lorentzTachyonicMeasure μ),
          ψ (boostTachyon μ (A * B)⁻¹ x) = Dk.indicator (fun _ => fiberBasis d j) x := by
        filter_upwards [(measurePreserving_boostTachyon μ (A * B)⁻¹).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hDkm hDkfin.ne (fiberBasis d j)) (measurePreserving_boostTachyon μ (A * B))),
          indicatorConstLp_coeFn (p := 2) (hs := hDkm) (hμs := hDkfin.ne) (c := fiberBasis d j),
          ae_boostTachyon_good μ (A * B)⁻¹] with x h1 h2 ⟨hx, h0⟩
        simp only [Function.comp_apply] at h1
        have hinv := (boostTachyon_good_spec hx h0).2.2; rw [inv_inv] at hinv
        change (Lp.compMeasurePreserving (boostTachyon μ (A * B)) _ _) (boostTachyon μ (A * B)⁻¹ x) = _
        rw [h1, hinv, h2]
      have hU_eq : U' (poincareRot (A * B)) ψ = U' (poincareRot A) (U' (poincareRot B) ψ) := by
        have hmul : poincareRot (A * B) = poincareRot A * poincareRot B :=
          PoincareCover.ext rfl (by change 0 = 0 + sl2Act A 0; rw [sl2Act_zero, add_zero])
        rw [hmul, map_mul]; rfl
      filter_upwards [hU'_rot (A * B) ψ, hU'_rot A (U' (poincareRot B) ψ),
        (measurePreserving_boostTachyon μ A⁻¹).quasiMeasurePreserving.ae_eq_comp (hU'_rot B ψ),
        hψ_ae, ae_boostTachyon_good μ A⁻¹, ae_boostTachyon_good μ (A * B)⁻¹] with x h1 h2 h3 h4 hg1 hg12 hxD
      simp only [Function.comp_apply] at h3
      have hxk : x ∈ Dk := by obtain ⟨r, hr, rfl⟩ := hxD; simpa [Dk] using hr
      obtain ⟨h1_ext, hvec1, _⟩ := boostTachyon_good_spec hg1.1 hg1.2
      have hact_eq : sl2Act B⁻¹ (tachyonVec μ (boostTachyon μ A⁻¹ x)) = sl2Act (A * B)⁻¹ (tachyonVec μ x) := by
        rw [hvec1, ← sl2Act_mul, _root_.mul_inv_rev]
      have hbt_mul : boostTachyon μ (A * B)⁻¹ x = boostTachyon μ B⁻¹ (boostTachyon μ A⁻¹ x) := by
        set y := boostTachyon μ A⁻¹ x
        unfold boostTachyon; rw [if_pos hg12.1, if_pos hg12.2, if_pos h1_ext, if_pos (hact_eq.symm ▸ hg12.2), hact_eq]
      rw [hU_eq] at h1; rw [← hbt_mul, h4, Set.indicator_of_mem hxk] at h3
      rw [h4, Set.indicator_of_mem hxk] at h1; rw [← h1, h2, h3]
    filter_upwards [(measurePreserving_tachyonToR3 μ).quasiMeasurePreserving.ae hDae,
      ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => hpiece k j] with x ⟨k, hxk⟩ hall
    have hclm : (α (A * B) x).toLinearIsometry.toContinuousLinearMap =
        (α A x * α B (boostTachyon μ A⁻¹ x)).toLinearIsometry.toContinuousLinearMap :=
      fiberHilb_clm_ext d fun j => hall k j ⟨tachyonToR3 x, hxk, tachyonToR3.symm_apply_apply x⟩
    exact LinearIsometryEquiv.ext fun v => congr_arg (fun L => L v) hclm

end TachyonicMackey

end
end SymmetryPhysics.Spacetime.Wigner
