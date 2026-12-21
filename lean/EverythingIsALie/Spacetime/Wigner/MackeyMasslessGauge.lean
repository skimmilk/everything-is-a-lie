/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyMasslessUnitaryCocycle

/-!
# Massless Fiberwise Gauge Conjugation, Irreducibility Inheritance & Continuous-Spin Sanity Check

Massless counterpart to Sections 1–2 of `WignerMackeyMassiveAllSpins.lean` for arbitrary separable
complex Hilbert spaces `K`:
1. **Fiberwise Gauge Unitary (`gaugeMulOpNull`, `gaugeMulLIENull`):** Pointwise unitary gauge
   multiplication by a SOT-measurable unitary field `u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)` on
   `Lp K 2 lorentzNullMeasure`, commuting with momentum PVM indicator operators `indMulOp`.
2. **Canonical Massless Cocycle PVM, Gauge Conjugation & Irreducibility Inheritance
   (`masslessCocyclePVM`, `massless_cocycle_gauge_conjugation`,
   `iso2_rep_irreducible_of_massless_system`, `iso2_rep_irreducible_of_massless_cocycle`):**
   Conjugates any strongly continuous unitary-operator massless cocycle representation `U'` into
   the exact induced form from a strongly continuous `ISO(2)` representation `σ₀`, and transfers
   irreducibility from `(U', P)` or `U'` to `σ₀`.
3. **Continuous-Spin Boost Continuity & Non-Vacuity Check
   (`wignerContinuousSpinL2Rep_boost_continuous`, `massless_cocycle_gauge_conjugation_sanity`):**
   Proves `SL(2, ℂ)` strong continuity of `wignerContinuousSpinL2Rep ρ ε` and instantiates
   `massless_cocycle_gauge_conjugation` on `wignerContinuousSpinL2Rep 1 0`
   (`K = ContinuousSpinFiber`).
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar MackeyMassless
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar MackeyMassless
noncomputable section

/-! ### Section 1: Fiberwise Gauge Multiplication on `Lp K 2 lorentzNullMeasure` -/

section MasslessGaugeUnitary
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma memLp_gaugeMulNull {u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 lorentzNullMeasure) :
    MemLp (fun q => u q (φ q)) 2 lorentzNullMeasure := by
  let φm := (Lp.aestronglyMeasurable φ).mk φ
  refine ⟨(stronglyMeasurable_unitary_apply hu (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk).aestronglyMeasurable.congr
    ((Lp.aestronglyMeasurable φ).ae_eq_mk.symm.mono fun q hq => by dsimp only [φm]; rw [hq]), ?_⟩
  rw [eLpNorm_congr_norm_ae (ae_of_all _ fun q => (u q).norm_map (φ q))]; exact Lp.eLpNorm_lt_top φ

/-- Pointwise unitary gauge multiplication `φ ↦ (q ↦ u q (φ q))` on `Lp K 2 lorentzNullMeasure`. -/
def gaugeMulOpNull (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) :
    Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure where
  toLinearMap :=
    { toFun := fun φ => (memLp_gaugeMulNull hu φ).toLp _
      map_add' := fun φ₁ φ₂ => Lp.ext (by
        filter_upwards [(memLp_gaugeMulNull hu (φ₁ + φ₂)).coeFn_toLp, (memLp_gaugeMulNull hu φ₁).coeFn_toLp,
          (memLp_gaugeMulNull hu φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂,
          Lp.coeFn_add ((memLp_gaugeMulNull hu φ₁).toLp _) ((memLp_gaugeMulNull hu φ₂).toLp _)] with q h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2])
      map_smul' := fun c φ => Lp.ext (by
        filter_upwards [(memLp_gaugeMulNull hu (c • φ)).coeFn_toLp, (memLp_gaugeMulNull hu φ).coeFn_toLp,
          Lp.coeFn_smul c φ, Lp.coeFn_smul c ((memLp_gaugeMulNull hu φ).toLp _)] with q h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2]) }
  norm_map' φ := by
    change ‖(memLp_gaugeMulNull hu φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => (u q).norm_map (φ q)))

omit [CompleteSpace K] in
lemma gaugeMulOpNull_coeFn (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 lorentzNullMeasure) :
    gaugeMulOpNull u hu φ =ᵐ[lorentzNullMeasure] fun q => u q (φ q) :=
  (memLp_gaugeMulNull hu φ).coeFn_toLp

/-- Unitary equivalence `M_u` on `Lp K 2 lorentzNullMeasure` acting a.e. by `(M_u φ)(q) = (u q)⁻¹ (φ q)`. -/
def gaugeMulLIENull [SeparableSpace K] (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) :
    Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure :=
  let hu_inv := stronglyMeasurable_unitary_inv hu
  { toLinearEquiv :=
      { toFun := gaugeMulOpNull (fun q => (u q)⁻¹) hu_inv
        invFun := gaugeMulOpNull u hu
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun φ => Lp.ext (by
          filter_upwards [gaugeMulOpNull_coeFn u hu (gaugeMulOpNull (fun q => (u q)⁻¹) hu_inv φ),
            gaugeMulOpNull_coeFn (fun q => (u q)⁻¹) hu_inv φ] with q h1 h2
          rw [h1, h2]; exact (u q).apply_symm_apply (φ q))
        right_inv := fun φ => Lp.ext (by
          filter_upwards [gaugeMulOpNull_coeFn (fun q => (u q)⁻¹) hu_inv (gaugeMulOpNull u hu φ),
            gaugeMulOpNull_coeFn u hu φ] with q h1 h2
          rw [h1, h2]; exact (u q).symm_apply_apply (φ q)) }
    norm_map' := (gaugeMulOpNull (fun q => (u q)⁻¹) hu_inv).norm_map }

lemma gaugeMulLIENull_coeFn [SeparableSpace K] (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 lorentzNullMeasure) :
    gaugeMulLIENull u hu φ =ᵐ[lorentzNullMeasure] fun q => (u q)⁻¹ (φ q) :=
  gaugeMulOpNull_coeFn (fun q => (u q)⁻¹) (stronglyMeasurable_unitary_inv hu) φ

lemma gaugeMulLIENull_symm_coeFn [SeparableSpace K] (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 lorentzNullMeasure) :
    (gaugeMulLIENull u hu).symm φ =ᵐ[lorentzNullMeasure] fun q => u q (φ q) :=
  gaugeMulOpNull_coeFn u hu φ

lemma gaugeMulLIENull_comm_indMul [SeparableSpace K] (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) :
    (gaugeMulLIENull u hu).toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := K) lorentzNullMeasure t =
      indMulOp (E := K) lorentzNullMeasure t ∘L (gaugeMulLIENull u hu).toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun φ => Lp.ext (by
    filter_upwards [gaugeMulLIENull_coeFn u hu (indMulOp (E := K) lorentzNullMeasure t φ),
      indMulOp_coeFn ht φ, indMulOp_coeFn ht (gaugeMulLIENull u hu φ), gaugeMulLIENull_coeFn u hu φ] with q h1 h2 h3 h4
    change (gaugeMulLIENull u hu (indMulOp (E := K) lorentzNullMeasure t φ)) q =
      (indMulOp (E := K) lorentzNullMeasure t (gaugeMulLIENull u hu φ)) q
    rw [h1, h2, h3]; by_cases hq : q ∈ t
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h4]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, map_zero])

end MasslessGaugeUnitary

/-! ### Section 2: Canonical Massless Cocycle PVM, Gauge Conjugation & Irreducibility Inheritance -/

section MasslessGaugeConjugation
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma poincareCover_eq_trans_mul_rot_null (g : PoincareCover) :
    g = poincareTrans g.trans * poincareRot g.rot :=
  PoincareCover.ext (by change g.rot = 1 * g.rot; rw [one_mul])
    (by change g.trans = g.trans + sl2Act 1 0; rw [sl2Act_zero, add_zero])

omit [CompleteSpace K] in
private lemma cocycle_full_coeFn_null
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q)
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure]
      fun q => α A q (φ (boostSpatialNull A⁻¹ q))) (g : PoincareCover) (φ : Lp K 2 lorentzNullMeasure) :
    U' g φ =ᵐ[lorentzNullMeasure] fun q =>
      Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) • α g.rot q (φ (boostSpatialNull g.rot⁻¹ q)) := by
  have hg : U' g φ = U' (poincareTrans g.trans) (U' (poincareRot g.rot) φ) :=
    congr_arg (fun L : Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure => L φ)
      (show U' g = U' (poincareTrans g.trans) * U' (poincareRot g.rot) by rw [← map_mul, ← poincareCover_eq_trans_mul_rot_null])
  rw [hg]; filter_upwards [hU'_trans g.trans (U' (poincareRot g.rot) φ), hU'_rot g.rot φ] with q h1 h2
  rw [h1, h2]

/-- Canonical covariant momentum PVM on `Lp K 2 lorentzNullMeasure` for a massless unitary-cocycle
representation `U'`. -/
def masslessCocyclePVM
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q)
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure]
      fun q => α A q (φ (boostSpatialNull A⁻¹ q))) :
    CovariantMomentumPVM U' :=
  chartPVM lightConeVec continuous_lightConeVec.measurable
    boostSpatialNull measurePreserving_boostSpatialNull
    (fun A => ae_ne_zero_null.mono fun q hq0 => by
      simpa [lightConeChart, sl2ActLightCone] using congr_arg Subtype.val (lightConeChart_boostSpatialNull A⁻¹ hq0))
    (fun g q => Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) • (α g.rot q).toLinearMap)
    (cocycle_full_coeFn_null hU'_trans hU'_rot) hU'_trans

/-- Conjugating `U'` by the unitary gauge field `M = gaugeMulLIENull u hu` turns it into the exact
induced representation from a strongly continuous `ISO(2)` representation `σ₀`. -/
theorem massless_cocycle_gauge_conjugation [SeparableSpace K]
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure]
      fun q => α A q (φ (boostSpatialNull A⁻¹ q)))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzNullMeasure, α (A * B) q = α A q * α B (boostSpatialNull A⁻¹ q)) :
    ∃ (σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)) (M : Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure),
      (∀ v : K, Continuous fun h : ISO2 => σ₀ h v) ∧
      (∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
        M.toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := K) lorentzNullMeasure t =
          indMulOp (E := K) lorentzNullMeasure t ∘L M.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ g : PoincareCover, ∀ ψ : Lp K 2 lorentzNullMeasure,
        M (U' g (M.symm ψ)) =ᵐ[lorentzNullMeasure] fun q =>
          Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
            σ₀ (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) (ψ (boostSpatialNull g.rot⁻¹ q))) := by
  obtain ⟨σ₀, u, hσ₀_cont, hu_sm, hred⟩ := massless_unitary_cocycle_reduction hU'_cont hU'_rot hα_coc
  let M := gaugeMulLIENull u hu_sm
  refine ⟨σ₀, M, hσ₀_cont, fun t ht => gaugeMulLIENull_comm_indMul u hu_sm ht, fun g ψ => ?_⟩
  filter_upwards [gaugeMulLIENull_coeFn u hu_sm (U' g (M.symm ψ)),
    cocycle_full_coeFn_null hU'_trans hU'_rot g (M.symm ψ),
    (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (gaugeMulLIENull_symm_coeFn u hu_sm ψ),
    hred g.rot] with q h1 h2 h3 h4
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, map_smul, h4]
  congr 1; change ((u q)⁻¹ * (u q * σ₀ _ * (u (boostSpatialNull g.rot⁻¹ q))⁻¹ * u (boostSpatialNull g.rot⁻¹ q))) _ = _
  rw [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

private lemma linearIsometryEquiv_adjoint_null {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (W : H₁ ≃ₗᵢ[ℂ] H₂) :
    ContinuousLinearMap.adjoint W.toLinearIsometry.toContinuousLinearMap =
      W.symm.toLinearIsometry.toContinuousLinearMap :=
  ((ContinuousLinearMap.eq_adjoint_iff W.symm.toLinearIsometry.toContinuousLinearMap
    W.toLinearIsometry.toContinuousLinearMap).mpr fun x y => by
      simpa using (W.inner_map_map (W.symm x) y).symm).symm

private lemma iso2_rep_irreducible_of_conjugated_proj
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    {σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)} {M : Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure}
    (hnt : Nontrivial (Lp K 2 lorentzNullMeasure))
    (hM_conj : ∀ g : PoincareCover, ∀ ψ : Lp K 2 lorentzNullMeasure,
      M (U' g (M.symm ψ)) =ᵐ[lorentzNullMeasure] fun q =>
        Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
          σ₀ (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) (ψ (boostSpatialNull g.rot⁻¹ q)))
    (hproj_dich : ∀ (Q₀ : K →L[ℂ] K),
      let Q' := M.symm.toLinearIsometry.toContinuousLinearMap ∘L constMulCLM lorentzNullMeasure Q₀ ∘L M.toLinearIsometry.toContinuousLinearMap
      Q' ∘L Q' = Q' → ContinuousLinearMap.adjoint Q' = Q' →
      (∀ g : PoincareCover, Q' ∘L (U' g).toContinuousLinearMap = (U' g).toContinuousLinearMap ∘L Q') →
      LinearMap.range Q'.toLinearMap = ⊥ ∨ LinearMap.range Q'.toLinearMap = ⊤) :
    IsUnitaryIrreducible (MonoidHom.comp
      { toFun := fun e : K ≃ₗᵢ[ℂ] K => e.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } σ₀) := by
  let μ := lorentzNullMeasure
  let σIso : ISO2 →* (K →ₗᵢ[ℂ] K) :=
    MonoidHom.comp { toFun := fun e : K ≃ₗᵢ[ℂ] K => e.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } σ₀
  have hBm : MeasurableSet (nullShell 1) := measurableSet_nullShell 1
  have hBpos := lorentzNullMeasure_nullShell1_pos
  have hBfin := lorentzNullMeasure_nullShell_lt_top 1
  refine ⟨(nontrivial_lp_iff hBm hBpos hBfin).mp hnt, fun S hScl hSinv => ?_⟩
  have : CompleteSpace S := hScl.completeSpace_coe
  let Q₀ : K →L[ℂ] K := S.starProjection
  have hQ₀_idem : Q₀ ∘L Q₀ = Q₀ :=
    ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v)
  have hQ₀_sa : ContinuousLinearMap.adjoint Q₀ = Q₀ := starProjection_selfAdj S
  have hQ₀_comm : ∀ h : ISO2, Q₀ ∘L (σIso h).toContinuousLinearMap = (σIso h).toContinuousLinearMap ∘L Q₀ :=
    (starProjection_comm_unitary σIso S).mp hSinv
  let Q : Lp K 2 μ →L[ℂ] Lp K 2 μ := constMulCLM μ Q₀
  let MC := M.toLinearIsometry.toContinuousLinearMap
  let MCs := M.symm.toLinearIsometry.toContinuousLinearMap
  let Q' : Lp K 2 μ →L[ℂ] Lp K 2 μ := MCs ∘L Q ∘L MC
  have hQ_idem : Q ∘L Q = Q := by rw [← constMulCLM_comp, hQ₀_idem]
  have hQ'_idem : Q' ∘L Q' = Q' := ContinuousLinearMap.ext fun φ => by
    change M.symm (Q (M (M.symm (Q (M φ))))) = M.symm (Q (M φ))
    rw [M.apply_symm_apply]; exact congr_arg M.symm (congr_arg (fun L => L (M φ)) hQ_idem)
  have hQ'_sa : ContinuousLinearMap.adjoint Q' = Q' := by
    simp only [Q', Q, MC, MCs, ContinuousLinearMap.adjoint_comp, linearIsometryEquiv_adjoint_null,
      constMulCLM_adjoint, hQ₀_sa, LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_assoc]
  have hQ'_commU (g : PoincareCover) : Q' ∘L (U' g).toContinuousLinearMap = (U' g).toContinuousLinearMap ∘L Q' := by
    refine ContinuousLinearMap.ext fun φ => M.injective ?_
    change M (M.symm (Q (M (U' g φ)))) = M (U' g (M.symm (Q (M φ))))
    rw [M.apply_symm_apply]; refine Lp.ext ?_
    have h1 := hM_conj g (M φ); rw [M.symm_apply_apply] at h1
    filter_upwards [constMulCLM_coeFn μ Q₀ (M (U' g φ)), h1, hM_conj g (Q (M φ)),
      (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (constMulCLM_coeFn μ Q₀ (M φ))] with q ha hb hc hd
    simp only [Function.comp_apply] at hd
    change (Q (M (U' g φ))) q = (M (U' g (M.symm (Q (M φ))))) q
    rw [ha, hb, hc, hd, map_smul]; congr 1
    exact congr_arg (fun L : K →L[ℂ] K => L _) (hQ₀_comm _)
  rcases hproj_dich Q₀ hQ'_idem hQ'_sa hQ'_commU with hbot | htop
  · left
    have hQ'0 : Q' = 0 := ContinuousLinearMap.ext fun ψ => (Submodule.mem_bot ℂ).mp (hbot ▸ (⟨ψ, rfl⟩ : Q' ψ ∈ LinearMap.range Q'.toLinearMap))
    have hQ0 : Q = 0 := ContinuousLinearMap.ext fun ψ => M.symm.injective (by
      have h := congr_arg (fun L => L (M.symm ψ)) hQ'0
      change M.symm (Q (M (M.symm ψ))) = 0 at h; rw [M.apply_symm_apply] at h; simpa using h)
    have hQ₀0 : Q₀ = 0 := constMulCLM_injective hBm hBpos hBfin (by rw [constMulCLM_zero]; exact hQ0)
    exact eq_bot_iff.mpr fun v hv => by simpa [Q₀, hQ₀0] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · right
    have hQ'1 : Q' = 1 := ContinuousLinearMap.ext fun ψ => by
      obtain ⟨x, hx⟩ : ψ ∈ LinearMap.range Q'.toLinearMap := htop ▸ trivial
      change Q' ψ = ψ; rw [← hx]; exact congr_arg (fun L : Lp K 2 μ →L[ℂ] Lp K 2 μ => L x) hQ'_idem
    have hQ1 : Q = 1 := ContinuousLinearMap.ext fun ψ => M.symm.injective (by
      have h := congr_arg (fun L => L (M.symm ψ)) hQ'1
      change M.symm (Q (M (M.symm ψ))) = M.symm ψ at h; rwa [M.apply_symm_apply] at h)
    have hQ₀1 : Q₀ = 1 := constMulCLM_injective hBm hBpos hBfin (by rw [constMulCLM_one]; exact hQ1)
    exact eq_top_iff.mpr fun v _ => Submodule.starProjection_eq_self_iff.mp (congr_arg (fun L : K →L[ℂ] K => L v) hQ₀1)

/-- System-of-imprimitivity irreducibility inheritance: if the massless cocycle system `(U', P)`
is irreducible on `Lp K 2 lorentzNullMeasure`, then `σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)` is topologically
irreducible on `K`. -/
theorem iso2_rep_irreducible_of_massless_system
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzNullMeasure]
      fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure]
      fun q => α A q (φ (boostSpatialNull A⁻¹ q)))
    (hirr : IsSystemIrreducible (masslessCocyclePVM hU'_trans hU'_rot))
    {σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)} {M : Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure}
    (hM_ind : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
      M.toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := K) lorentzNullMeasure t =
        indMulOp (E := K) lorentzNullMeasure t ∘L M.toLinearIsometry.toContinuousLinearMap)
    (hM_conj : ∀ g : PoincareCover, ∀ ψ : Lp K 2 lorentzNullMeasure,
      M (U' g (M.symm ψ)) =ᵐ[lorentzNullMeasure] fun q =>
        Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
          σ₀ (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) (ψ (boostSpatialNull g.rot⁻¹ q))) :
    IsUnitaryIrreducible (MonoidHom.comp
      { toFun := fun e : K ≃ₗᵢ[ℂ] K => e.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } σ₀) := by
  refine iso2_rep_irreducible_of_conjugated_proj hirr.1 hM_conj fun Q₀ hQ'_idem hQ'_sa hQ'_commU => ?_
  let Q' := M.symm.toLinearIsometry.toContinuousLinearMap ∘L constMulCLM lorentzNullMeasure Q₀ ∘L M.toLinearIsometry.toContinuousLinearMap
  have hQ'_commP (s : Set Momentum) (hs : MeasurableSet s) :
      Q' ∘L (masslessCocyclePVM hU'_trans hU'_rot).E s = (masslessCocyclePVM hU'_trans hU'_rot).E s ∘L Q' := by
    let t := lightConeVec ⁻¹' s; have ht : MeasurableSet t := continuous_lightConeVec.measurable hs
    refine ContinuousLinearMap.ext fun φ => M.injective ?_
    change M (M.symm (constMulCLM lorentzNullMeasure Q₀ (M (indMulOp (E := K) lorentzNullMeasure t φ)))) =
      M (indMulOp (E := K) lorentzNullMeasure t (M.symm (constMulCLM lorentzNullMeasure Q₀ (M φ))))
    rw [M.apply_symm_apply]
    have h1 := congr_arg (fun L => L φ) (hM_ind t ht)
    have h2 := congr_arg (fun L => L (M φ)) (constMulCLM_comm_indMul lorentzNullMeasure Q₀ ht)
    have h3 := congr_arg (fun L => L (M.symm (constMulCLM lorentzNullMeasure Q₀ (M φ)))) (hM_ind t ht)
    change M (indMulOp (E := K) lorentzNullMeasure t φ) = indMulOp (E := K) lorentzNullMeasure t (M φ) at h1
    change constMulCLM lorentzNullMeasure Q₀ (indMulOp (E := K) lorentzNullMeasure t (M φ)) =
      indMulOp (E := K) lorentzNullMeasure t (constMulCLM lorentzNullMeasure Q₀ (M φ)) at h2
    change M (indMulOp (E := K) lorentzNullMeasure t (M.symm (constMulCLM lorentzNullMeasure Q₀ (M φ)))) =
      indMulOp (E := K) lorentzNullMeasure t (M (M.symm (constMulCLM lorentzNullMeasure Q₀ (M φ)))) at h3
    rw [h1, h2, h3, M.apply_symm_apply]
  obtain ⟨hcl, hproj⟩ := range_proj_eq hQ'_idem hQ'_sa
  have : CompleteSpace (LinearMap.range Q'.toLinearMap) := hcl.completeSpace_coe
  have hQeq := hproj inferInstance
  exact hirr.2 (LinearMap.range Q'.toLinearMap) hcl
    ((starProjection_comm_unitary U' _).mpr (hQeq.symm ▸ hQ'_commU))
    (fun s hs => (starProjection_comm_selfAdj ((masslessCocyclePVM hU'_trans hU'_rot).selfAdj hs) _).mpr (hQeq.symm ▸ hQ'_commP s hs))

/-- **Irreducibility Inheritance (`IsUnitaryIrreducible U'`):** If the massless cocycle
representation `U'` is topologically irreducible on `Lp K 2 lorentzNullMeasure`, then the
extracted `ISO(2)` representation `σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)` is topologically irreducible on `K`. -/
theorem iso2_rep_irreducible_of_massless_cocycle
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    (hirr : IsUnitaryIrreducible U')
    {σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)} {M : Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure}
    (hM_conj : ∀ g : PoincareCover, ∀ ψ : Lp K 2 lorentzNullMeasure,
      M (U' g (M.symm ψ)) =ᵐ[lorentzNullMeasure] fun q =>
        Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
          σ₀ (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) (ψ (boostSpatialNull g.rot⁻¹ q))) :
    IsUnitaryIrreducible (MonoidHom.comp
      { toFun := fun e : K ≃ₗᵢ[ℂ] K => e.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } σ₀) := by
  refine iso2_rep_irreducible_of_conjugated_proj hirr.1 hM_conj fun Q₀ hQ'_idem hQ'_sa hQ'_commU => ?_
  let Q' := M.symm.toLinearIsometry.toContinuousLinearMap ∘L constMulCLM lorentzNullMeasure Q₀ ∘L M.toLinearIsometry.toContinuousLinearMap
  obtain ⟨hcl, hproj⟩ := range_proj_eq hQ'_idem hQ'_sa
  have : CompleteSpace (LinearMap.range Q'.toLinearMap) := hcl.completeSpace_coe
  exact hirr.2 (LinearMap.range Q'.toLinearMap) hcl ((starProjection_comm_unitary U' _).mpr ((hproj inferInstance).symm ▸ hQ'_commU))

end MasslessGaugeConjugation

/-! ### Section 3: Continuous-Spin `SL(2, ℂ)` Strong Continuity & Non-Vacuity Check -/

private lemma continuous_masslessBoost_on_nullRegOpen' :
    Continuous fun q : nullRegOpen => masslessBoost (lightConeChart q.1 (ne_zero_of_mem_nullRegOpen q.2)) :=
  continuous_induced_rng.mpr <| by
    have hc (i : Fin 3) : Continuous fun q : nullRegOpen => q.1 i := (continuous_apply i).comp continuous_subtype_val
    have hα_pos (q : nullRegOpen) : 0 < Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) := Real.sqrt_pos.mpr (half_pos ((nullRegOpen_iff q.1).mp q.2))
    have hα : Continuous fun q : nullRegOpen => (Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (((continuous_lightConeEnergy.comp continuous_subtype_val).add (hc 2)).div_const 2))
    change Continuous fun q : nullRegOpen => (masslessBoost (lightConeChart q.1 (ne_zero_of_mem_nullRegOpen q.2))).1
    rw [show (fun q : nullRegOpen => (masslessBoost (lightConeChart q.1 (ne_zero_of_mem_nullRegOpen q.2))).1) =
        fun q => !![(Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ), 0;
          ((q.1 0 : ℂ) + (q.1 1 : ℂ) * I) / (2 * (Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ)),
          (Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ)⁻¹] from
      funext fun q => by simp [masslessBoost, lightConeChart, lightConeVec, (nullRegOpen_iff q.1).mp q.2]]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      [exact hα; exact continuous_const;
       exact ((Complex.continuous_ofReal.comp (hc 0)).add ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)).div
         (continuous_const.mul hα) fun q => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hα_pos q).ne');
       exact hα.inv₀ fun q => Complex.ofReal_ne_zero.mpr (hα_pos q).ne']

private lemma continuous_masslessWignerISO2_on_nullWignerOpen :
    Continuous fun p : nullWignerOpen => masslessWignerISO2 p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1)) := by
  let f₁ : nullWignerOpen → nullRegOpen := fun p => ⟨p.1.2, p.2.1⟩
  let f₂ : nullWignerOpen → nullRegOpen := fun p => ⟨boostSpatialNull p.1.1 p.1.2, p.2.2⟩
  have hL₁ := continuous_masslessBoost_on_nullRegOpen'.comp (continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val) : Continuous f₁)
  have hL₂ := continuous_masslessBoost_on_nullRegOpen'.comp (continuous_induced_rng.mpr (continuous_boostSpatialNull_joint.comp continuous_subtype_val) : Continuous f₂)
  have hW : Continuous fun p : nullWignerOpen => (masslessWigner p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))).1 :=
    (continuous_subtype_val.comp (((continuous_inv.comp hL₂).mul (continuous_fst.comp continuous_subtype_val)).mul hL₁)).congr fun p => by
      change ((masslessBoost (lightConeChart (boostSpatialNull p.1.1 p.1.2) (ne_zero_of_mem_nullRegOpen p.2.2)))⁻¹ * p.1.1 *
        masslessBoost (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))).1 = _
      simp only [masslessWigner]; rw [lightConeChart_boostSpatialNull p.1.1 (ne_zero_of_mem_nullRegOpen p.2.1)]
  have h00 : Continuous fun p : nullWignerOpen => (masslessWigner p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))).1 0 0 :=
    (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hW)
  have h01 : Continuous fun p : nullWignerOpen => (masslessWigner p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))).1 0 1 :=
    (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hW)
  exact iso2Homeo.continuous.comp (continuous_wignerPhaseCircle_on_nullWignerOpen.prodMk (h01.mul h00))

private lemma sl2_rep_continuous_of_cc_tendsto_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : SL2C →* (Lp E 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp E 2 lorentzNullMeasure))
    (hcc : ∀ {f : (Fin 3 → ℝ) → E}, HasCompactSupport f → Continuous f → (hf_mem : MemLp f 2 lorentzNullMeasure) →
      ∀ (A : ℕ → SL2C), Tendsto A atTop (nhds 1) →
        Tendsto (fun n => ‖U (A n) (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2) atTop (nhds 0))
    (ψ : Lp E 2 lorentzNullMeasure) : Continuous fun A : SL2C => U A ψ := by
  have : lorentzNullMeasure.Regular := lorentzNullMeasure_regular
  have h1 (χ : Lp E 2 lorentzNullMeasure) : Tendsto (fun A : SL2C => U A χ) (nhds 1) (nhds χ) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨f, hf_supp, hf_dist, hf_cont, hf_mem⟩ :=
      (Lp.memLp χ).exists_hasCompactSupport_eLpNorm_sub_le (by simp) (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ / 3)).ne'
    have hχf : ‖χ - hf_mem.toLp f‖ ≤ δ / 3 := by
      have hnorm : ‖χ - hf_mem.toLp f‖ = (eLpNorm ((χ : (Fin 3 → ℝ) → E) - f) 2 lorentzNullMeasure).toReal := by
        rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub χ (hf_mem.toLp f), hf_mem.coeFn_toLp] with q hsub hto; rw [hsub, Pi.sub_apply, hto]; rfl
      rw [hnorm]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_dist).trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hftend : Tendsto (fun A : SL2C => U A (hf_mem.toLp f)) (nhds 1) (nhds (hf_mem.toLp f)) := by
      refine tendsto_nhds_iff_seq_tendsto.mpr fun A hA => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hcc hf_supp hf_cont hf_mem A hA)
    filter_upwards [Metric.tendsto_nhds.mp hftend (δ / 3) (by positivity)] with A hA
    rw [dist_eq_norm] at hA ⊢
    rw [show U A χ - χ = U A (χ - hf_mem.toLp f) + (U A (hf_mem.toLp f) - hf_mem.toLp f) + (hf_mem.toLp f - χ) by rw [map_sub]; abel]
    have h1' := norm_add_le (U A (χ - hf_mem.toLp f) + (U A (hf_mem.toLp f) - hf_mem.toLp f)) (hf_mem.toLp f - χ)
    have h2' := norm_add_le (U A (χ - hf_mem.toLp f)) (U A (hf_mem.toLp f) - hf_mem.toLp f)
    rw [norm_sub_rev] at h1'; rw [(U A).norm_map] at h2'; linarith
  refine continuous_iff_continuousAt.mpr fun A₀ => ?_
  have ht := (h1 ψ).comp (by simpa only [inv_mul_cancel] using (continuous_const_mul A₀⁻¹).tendsto A₀ : Tendsto (fun A => A₀⁻¹ * A) (nhds A₀) (nhds 1))
  change Tendsto (fun A => U A ψ) (nhds A₀) (nhds (U A₀ ψ)); rw [Metric.tendsto_nhds] at ht ⊢
  intro δ hδ; filter_upwards [ht δ hδ] with A hA; rw [dist_eq_norm] at hA ⊢
  have hstep : U A ψ - U A₀ ψ = U A₀ (U (A₀⁻¹ * A) ψ - ψ) := by
    rw [map_sub]; congr 1; simpa [mul_inv_cancel_left] using congr_arg (fun T : Lp E 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp E 2 lorentzNullMeasure => T ψ) (map_mul U A₀ (A₀⁻¹ * A))
  rwa [hstep, (U A₀).norm_map]

private lemma sl2_cc_sq_norm_tendsto_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : SL2C → (Lp E 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp E 2 lorentzNullMeasure))
    (T : SL2C → (Fin 3 → ℝ) → E → E) (hT_norm : ∀ A q v, ‖T A q v‖ = ‖v‖)
    {f : (Fin 3 → ℝ) → E} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (hf_mem : MemLp f 2 lorentzNullMeasure)
    (hU_ae : ∀ A : SL2C, U A (hf_mem.toLp f) =ᵐ[lorentzNullMeasure] fun q => T A q (f (boostSpatialNull A⁻¹ q)))
    {A : ℕ → SL2C} (hA : Tendsto A atTop (nhds 1))
    (hlim : ∀ᵐ q ∂lorentzNullMeasure, Tendsto (fun n => ‖T (A n) q (f (boostSpatialNull (A n)⁻¹ q)) - f q‖ ^ 2) atTop (nhds 0)) :
    Tendsto (fun n => ‖U (A n) (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2) atTop (nhds 0) := by
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  let F : ℕ → (Fin 3 → ℝ) → ℝ := fun n q => ‖T (A n) q (f (boostSpatialNull (A n)⁻¹ q)) - f q‖ ^ 2
  have hnorm_sq (n : ℕ) : ‖U (A n) (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2 = ∫ q, F n q ∂lorentzNullMeasure := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (U (A n) (hf_mem.toLp f) - hf_mem.toLp f) (U (A n) (hf_mem.toLp f) - hf_mem.toLp f))
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi; simp only [inner_self_eq_norm_sq] at hi; rw [hi]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U (A n) (hf_mem.toLp f)) (hf_mem.toLp f), hU_ae (A n), hf_mem.coeFn_toLp] with q hsub hop hf0
    rw [hsub, Pi.sub_apply, hop, hf0]
  obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont
  let K' : Set (Fin 3 → ℝ) := (fun p : SL2C × (Fin 3 → ℝ) => boostSpatialNull p.1 p.2) '' (insert 1 (Set.range A) ×ˢ tsupport f)
  have hK'_comp : IsCompact K' := (hA.isCompact_insert_range.prod hf_supp).image continuous_boostSpatialNull_joint
  have hdom : Integrable (K'.indicator fun _ => (2 * M) ^ 2) lorentzNullMeasure :=
    (integrableOn_const (hs := hK'_comp.measure_lt_top.ne)).integrable_indicator hK'_comp.isClosed.measurableSet
  have hbound (n : ℕ) : ∀ᵐ q ∂lorentzNullMeasure, ‖F n q‖ ≤ K'.indicator (fun _ => (2 * M) ^ 2) q := ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hq : q ∈ K'
    · rw [Set.indicator_of_mem hq]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := norm_sub_le (T (A n) q (f (boostSpatialNull (A n)⁻¹ q))) (f q)
      rw [hT_norm] at this; linarith [hM (boostSpatialNull (A n)⁻¹ q), hM q]
    · rw [Set.indicator_of_notMem hq]
      have hfq : f q = 0 := image_eq_zero_of_notMem_tsupport fun hm => hq ⟨(1, q), ⟨Set.mem_insert 1 _, hm⟩, by simp⟩
      have hfAq : f (boostSpatialNull (A n)⁻¹ q) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hq ⟨(A n, boostSpatialNull (A n)⁻¹ q), ⟨Set.mem_insert_of_mem 1 ⟨n, rfl⟩, hm⟩, by
          change boostSpatialNull (A n) (boostSpatialNull (A n)⁻¹ q) = q
          rw [← Function.comp_apply (f := boostSpatialNull (A n)), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one, id_eq]⟩
      have hT0 : T (A n) q 0 = 0 := norm_eq_zero.mp (by rw [hT_norm, norm_zero]); simp [hfq, hfAq, hT0]
  simp_rw [hnorm_sq]
  simpa using tendsto_integral_of_dominated_convergence (K'.indicator fun _ => (2 * M) ^ 2)
    (fun n => (((Lp.aestronglyMeasurable (U (A n) (hf_mem.toLp f))).congr (hU_ae (A n))).sub hf_cont.aestronglyMeasurable).norm.pow 2)
    hdom hbound hlim

/-- **Strong Continuity of Continuous-Spin Representations on `SL(2, ℂ)`:**
`A ↦ wignerContinuousSpinL2Rep ρ ε (poincareRot A) ψ` is continuous for every `ψ`. -/
theorem wignerContinuousSpinL2Rep_boost_continuous (ρ : ℝ) (ε : Fin 2) (ψ : WignerContinuousSpinL2) :
    Continuous fun A : SL2C => wignerContinuousSpinL2Rep ρ ε (poincareRot A) ψ := by
  classical
  let U : SL2C →* (WignerContinuousSpinL2 →ₗᵢ[ℂ] WignerContinuousSpinL2) :=
    (wignerContinuousSpinL2Rep ρ ε).comp
      { toFun := poincareRot, map_one' := rfl
        map_mul' := fun A _ => PoincareCover.ext rfl (by change 0 = 0 + sl2Act A 0; rw [sl2Act_zero, add_zero]) }
  refine sl2_rep_continuous_of_cc_tendsto_one U (fun {f} hf_supp hf_cont hf_mem A hA => ?_) ψ
  refine sl2_cc_sq_norm_tendsto_zero (fun B => U B)
    (fun B q v => iso2ContinuousSpinRep ρ ε (wignerISO2Spatial B (boostSpatialNull B⁻¹ q)) v)
    (fun B q v => iso2ContinuousSpinRep_norm ρ ε _ v) hf_supp hf_cont hf_mem (fun B => by
      filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (poincareRot B) (hf_mem.toLp f), ae_ne_zero_null,
        (measurePreserving_boostSpatialNull B⁻¹).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp] with q hop hq0 hcomp
      change (wignerContinuousSpinL2Op ρ ε (poincareRot B) (hf_mem.toLp f)) q = _
      simp only [Function.comp_apply] at hcomp; rw [hop]
      change wignerCSFiberOp ρ ε (poincareRot B) q ((hf_mem.toLp f) (boostSpatialNull B⁻¹ q)) = _
      rw [hcomp]
      have hfib : wignerCSFiberOp ρ ε (poincareRot B) q (f (boostSpatialNull B⁻¹ q)) =
          Complex.exp (I * (minkDot (0 : Momentum) (lightConeChart q hq0).1 : ℂ)) •
            iso2ContinuousSpinRep ρ ε (wignerISO2Spatial B (boostSpatialNull B⁻¹ q)) (f (boostSpatialNull B⁻¹ q)) := by
        simp only [wignerCSFiberOp, hq0, ↓reduceDIte, poincareRot]; rfl
      rw [hfib, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]) hA ?_
  filter_upwards [show ∀ᵐ q ∂lorentzNullMeasure, q ∈ nullRegOpen from by rw [ae_iff]; exact lorentzNullMeasure_compl_nullRegOpen] with q hq
  have hq0 : q ≠ 0 := ne_zero_of_mem_nullRegOpen hq
  have hq_inv_tend : Tendsto (fun n => boostSpatialNull (A n)⁻¹ q) atTop (nhds q) := by
    simpa [Function.comp_def] using (continuous_boostSpatialNull_joint.comp (continuous_inv.prodMk continuous_const)).continuousAt.tendsto.comp hA
  have hev_reg : ∀ᶠ n in atTop, boostSpatialNull (A n)⁻¹ q ∈ nullRegOpen := hq_inv_tend.eventually (isOpen_nullRegOpen.mem_nhds hq)
  have hpair_mem : (1, q) ∈ nullWignerOpen := ⟨hq, by simpa using hq⟩
  have hev_pair : ∀ᶠ n in atTop, (A n, boostSpatialNull (A n)⁻¹ q) ∈ nullWignerOpen := by
    filter_upwards [hev_reg] with n hn; refine ⟨hn, ?_⟩; change boostSpatialNull (A n) (boostSpatialNull (A n)⁻¹ q) ∈ nullRegOpen
    rwa [← Function.comp_apply (f := boostSpatialNull (A n)), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one, id_eq]
  have hwig_tend : Tendsto (fun n => wignerISO2Spatial (A n) (boostSpatialNull (A n)⁻¹ q)) atTop (nhds 1) := by
    let Φ : nullWignerOpen → ISO2 := fun p => masslessWignerISO2 p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))
    have hcont_at : ContinuousWithinAt (fun p : SL2C × (Fin 3 → ℝ) => if hp : p ∈ nullWignerOpen then Φ ⟨p, hp⟩ else 1) nullWignerOpen (1, q) := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ hpair_mem]
      exact (continuous_masslessWignerISO2_on_nullWignerOpen.congr fun p => by simp [Set.domRestrict, p.2, Φ]).continuousAt
    have ht := hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hA.prodMk_nhds hq_inv_tend) hev_pair)
    simp only [Function.comp_def, hpair_mem, ↓reduceDIte, show Φ ⟨(1, q), hpair_mem⟩ = 1 from masslessWignerISO2_one _] at ht
    exact ht.congr' (by filter_upwards [hev_pair] with n hp; simp [hp, Φ, wignerISO2Spatial, boostSpatialNull_ne_zero (A n)⁻¹ hq0])
  have hact_tend : Tendsto (fun n => iso2ContinuousSpinRep ρ ε (wignerISO2Spatial (A n) (boostSpatialNull (A n)⁻¹ q)) (f (boostSpatialNull (A n)⁻¹ q))) atTop (nhds (f q)) := by
    simpa [Function.comp_def] using ((iso2ContinuousSpinRep_continuous_joint ρ ε).continuousAt (x := (1, f q))).tendsto.comp
      (hwig_tend.prodMk_nhds (hf_cont.continuousAt.tendsto.comp hq_inv_tend))
  simpa [sub_self] using (hact_tend.sub (tendsto_const_nhds (x := f q))).norm.pow 2

private def iso2ContinuousSpinEquiv (ρ : ℝ) (ε : Fin 2) (h : ISO2) : ContinuousSpinFiber ≃ₗᵢ[ℂ] ContinuousSpinFiber where
  toLinearEquiv :=
    { toFun := iso2ContinuousSpinRep ρ ε h
      invFun := iso2ContinuousSpinRep ρ ε h⁻¹
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v => by
        simpa using congr_arg (fun L : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber => L v)
          (by rw [← map_mul, inv_mul_cancel, map_one] : iso2ContinuousSpinRep ρ ε h⁻¹ * iso2ContinuousSpinRep ρ ε h = 1)
      right_inv := fun v => by
        simpa using congr_arg (fun L : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber => L v)
          (by rw [← map_mul, mul_inv_cancel, map_one] : iso2ContinuousSpinRep ρ ε h * iso2ContinuousSpinRep ρ ε h⁻¹ = 1) }
  norm_map' := (iso2ContinuousSpinRep ρ ε h).norm_map

/-- Concrete non-vacuity sanity check: `massless_cocycle_gauge_conjugation` applies directly to
the infinite-dimensional continuous-spin representation `wignerContinuousSpinL2Rep 1 0` on
`K = ContinuousSpinFiber`. -/
theorem massless_cocycle_gauge_conjugation_sanity :
    ∃ (σ₀ : ISO2 →* (ContinuousSpinFiber ≃ₗᵢ[ℂ] ContinuousSpinFiber))
      (M : WignerContinuousSpinL2 ≃ₗᵢ[ℂ] WignerContinuousSpinL2),
      (∀ v : ContinuousSpinFiber, Continuous fun h : ISO2 => σ₀ h v) ∧
      (∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
        M.toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t =
          indMulOp (E := ContinuousSpinFiber) lorentzNullMeasure t ∘L M.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ g : PoincareCover, ∀ ψ : WignerContinuousSpinL2,
        M (wignerContinuousSpinL2Rep 1 0 g (M.symm ψ)) =ᵐ[lorentzNullMeasure] fun q =>
          Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) •
            σ₀ (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) (ψ (boostSpatialNull g.rot⁻¹ q))) := by
  have : SeparableSpace ContinuousSpinFiber := continuousSpinFiber_separable
  let α : SL2C → (Fin 3 → ℝ) → (ContinuousSpinFiber ≃ₗᵢ[ℂ] ContinuousSpinFiber) := fun A q =>
    iso2ContinuousSpinEquiv 1 0 (wignerISO2Spatial A (boostSpatialNull A⁻¹ q))
  have htrans : ∀ a (φ : WignerContinuousSpinL2),
      wignerContinuousSpinL2Rep 1 0 (poincareTrans a) φ =ᵐ[lorentzNullMeasure]
        fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q := fun a φ => by
    filter_upwards [wignerContinuousSpinL2Op_coeFn 1 0 (poincareTrans a) φ, ae_ne_zero_null] with q hq hq0
    change (wignerContinuousSpinL2Op 1 0 (poincareTrans a) φ) q = _
    rw [hq]
    have hfib : wignerCSFiberOp 1 0 (poincareTrans a) q (φ (boostSpatialNull (poincareTrans a).rot⁻¹ q)) =
        Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) •
          iso2ContinuousSpinRep 1 0 (wignerISO2Spatial 1 (boostSpatialNull (1 : SL2C)⁻¹ q)) (φ (boostSpatialNull (1 : SL2C)⁻¹ q)) := by
      simp only [wignerCSFiberOp, hq0, ↓reduceDIte, poincareTrans]; rfl
    rw [hfib]; simp only [inv_one, boostSpatialNull_one, id_eq, wignerISO2Spatial, hq0, ↓reduceDIte,
      masslessWignerISO2_one, map_one]; rfl
  have hrot : ∀ A (φ : WignerContinuousSpinL2),
      wignerContinuousSpinL2Rep 1 0 (poincareRot A) φ =ᵐ[lorentzNullMeasure]
        fun q => α A q (φ (boostSpatialNull A⁻¹ q)) := fun A φ => by
    filter_upwards [wignerContinuousSpinL2Op_coeFn 1 0 (poincareRot A) φ, ae_ne_zero_null] with q hq hq0
    change (wignerContinuousSpinL2Op 1 0 (poincareRot A) φ) q = _
    rw [hq]
    change wignerCSFiberOp 1 0 (poincareRot A) q (φ (boostSpatialNull A⁻¹ q)) = _
    have hfib : wignerCSFiberOp 1 0 (poincareRot A) q (φ (boostSpatialNull A⁻¹ q)) =
        Complex.exp (I * (minkDot (0 : Momentum) (lightConeVec q) : ℂ)) •
          iso2ContinuousSpinRep 1 0 (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) (φ (boostSpatialNull A⁻¹ q)) := by
      simp only [wignerCSFiberOp, hq0, ↓reduceDIte, poincareRot]; rfl
    rw [hfib, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]; rfl
  have hcoc : ∀ A B, ∀ᵐ q ∂lorentzNullMeasure, α (A * B) q = α A q * α B (boostSpatialNull A⁻¹ q) := fun A B =>
    ae_ne_zero_null.mono fun q hq0 => LinearIsometryEquiv.ext fun v => by
      have hq1 := boostSpatialNull_ne_zero A⁻¹ hq0; have hq2 := boostSpatialNull_ne_zero B⁻¹ hq1
      have hpt : boostSpatialNull (A * B)⁻¹ q = boostSpatialNull B⁻¹ (boostSpatialNull A⁻¹ q) := by
        rw [_root_.mul_inv_rev, boostSpatialNull_mul]; rfl
      have hq12 : boostSpatialNull (A * B)⁻¹ q ≠ 0 := hpt ▸ hq2
      have hwig : wignerISO2Spatial (A * B) (boostSpatialNull (A * B)⁻¹ q) =
          wignerISO2Spatial A (boostSpatialNull A⁻¹ q) * wignerISO2Spatial B (boostSpatialNull B⁻¹ (boostSpatialNull A⁻¹ q)) := by
        simp only [wignerISO2Spatial, hq12, hq1, hq2, ↓reduceDIte]
        have hch2 : lightConeChart (boostSpatialNull (A * B)⁻¹ q) hq12 = lightConeChart (boostSpatialNull B⁻¹ (boostSpatialNull A⁻¹ q)) hq2 := by simp_rw [hpt]
        rw [hch2, masslessWignerISO2_mul, show sl2ActLightCone B (lightConeChart (boostSpatialNull B⁻¹ (boostSpatialNull A⁻¹ q)) hq2) =
          lightConeChart (boostSpatialNull A⁻¹ q) hq1 by
            rw [lightConeChart_boostSpatialNull B⁻¹ hq1, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]]
      change iso2ContinuousSpinRep 1 0 (wignerISO2Spatial (A * B) (boostSpatialNull (A * B)⁻¹ q)) v =
        iso2ContinuousSpinRep 1 0 (wignerISO2Spatial A (boostSpatialNull A⁻¹ q))
          (iso2ContinuousSpinRep 1 0 (wignerISO2Spatial B (boostSpatialNull B⁻¹ (boostSpatialNull A⁻¹ q))) v)
      rw [hwig, map_mul]; rfl
  exact massless_cocycle_gauge_conjugation (wignerContinuousSpinL2Rep_boost_continuous 1 0) htrans hrot hcoc

end
end EverythingIsALie.Spacetime.Wigner