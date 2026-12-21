/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.SU2PeterWeylClassification
import EverythingIsALie.Spacetime.Wigner.MackeyUnitaryCocycle
import EverythingIsALie.Spacetime.Wigner.L2Inequivalence

/-!
# Full Classification of Irreducible Massive Direct-Integral Representations (All Spins `j / 2`)

Combines non-abelian unitary-operator cocycle reduction on `SL(2, ℂ) = H_m⁺ · SU(2)`
(`WignerMackeyUnitaryCocycle.lean`) with the `SU(2)` Peter–Weyl irreducible classification
(`SU2PeterWeylClassification.lean`) to classify EVERY irreducible massive (`m > 0`) direct-integral
representation on ANY separable complex Hilbert space `K` (finite- or infinite-dimensional):
1. **Fiberwise Gauge Unitary (`gaugeMulOp`, `gaugeMulLIE`):** Pointwise unitary gauge multiplication
   by a SOT-measurable unitary field `u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)` on `Lp K 2 (lorentzInvMeasure m)`,
   commuting with momentum PVM indicator operators `indMulOp`.
2. **Cocycle Gauge Conjugation & Irreducibility Inheritance (`massiveCocyclePVM`,
   `massive_cocycle_gauge_conjugation`, `su2_rep_irreducible_of_massive_cocycle`):** Conjugates any
   strongly continuous unitary-operator cocycle representation `U'` into the exact induced form from a
   strongly continuous `SU(2)` representation `σ₀`, and transfers irreducibility from `(U', P)` (or `U'`)
   to `σ₀`.
3. **All-Spins Direct-Integral Classification (`massive_direct_integral_classification`,
   `massive_direct_integral_classification_of_unitaryIrreducible`):** Proves automatic
   `FiniteDimensional ℂ K` and unique unitary equivalence with `(wignerMassiveL2Rep hm j,
   wignerMassiveL2PVM hm j)` for a unique `j : ℕ` (spin `j / 2`), plus concrete sanity checks for
   `j = 0, 1, 2`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function TopologicalSpace MackeyPolar
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar
noncomputable section

/-! ### Section 1: Fiberwise Gauge Multiplication on `Lp K 2 (lorentzInvMeasure m)` -/

section GaugeUnitary
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma memLp_gaugeMul {m : ℝ} {u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 (lorentzInvMeasure m)) :
    MemLp (fun q => u q (φ q)) 2 (lorentzInvMeasure m) := by
  let μ := lorentzInvMeasure m
  let φm := (Lp.aestronglyMeasurable φ).mk φ
  refine ⟨(stronglyMeasurable_unitary_apply hu (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk).aestronglyMeasurable.congr
    ((Lp.aestronglyMeasurable φ).ae_eq_mk.symm.mono fun q hq => by dsimp only [φm]; rw [hq]), ?_⟩
  rw [eLpNorm_congr_norm_ae (ae_of_all _ fun q => (u q).norm_map (φ q))]; exact Lp.eLpNorm_lt_top φ

/-- Pointwise unitary gauge multiplication `φ ↦ (q ↦ u q (φ q))` on `Lp K 2 (lorentzInvMeasure m)`. -/
def gaugeMulOp (m : ℝ) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) :
    Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m) where
  toLinearMap :=
    { toFun := fun φ => (memLp_gaugeMul hu φ).toLp _
      map_add' := fun φ₁ φ₂ => Lp.ext (by
        filter_upwards [(memLp_gaugeMul hu (φ₁ + φ₂)).coeFn_toLp, (memLp_gaugeMul hu φ₁).coeFn_toLp,
          (memLp_gaugeMul hu φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂,
          Lp.coeFn_add ((memLp_gaugeMul hu φ₁).toLp _) ((memLp_gaugeMul hu φ₂).toLp _)] with q h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2])
      map_smul' := fun c φ => Lp.ext (by
        filter_upwards [(memLp_gaugeMul hu (c • φ)).coeFn_toLp, (memLp_gaugeMul hu φ).coeFn_toLp,
          Lp.coeFn_smul c φ, Lp.coeFn_smul c ((memLp_gaugeMul hu φ).toLp _)] with q h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2]) }
  norm_map' φ := by
    change ‖(memLp_gaugeMul hu φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => (u q).norm_map (φ q)))

omit [CompleteSpace K] in
lemma gaugeMulOp_coeFn (m : ℝ) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 (lorentzInvMeasure m)) :
    gaugeMulOp m u hu φ =ᵐ[lorentzInvMeasure m] fun q => u q (φ q) :=
  (memLp_gaugeMul hu φ).coeFn_toLp

/-- Unitary equivalence `M_u` on `Lp K 2 (lorentzInvMeasure m)` acting a.e. by `(M_u φ)(q) = (u q)⁻¹ (φ q)`. -/
def gaugeMulLIE [SeparableSpace K] (m : ℝ) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) :
    Lp K 2 (lorentzInvMeasure m) ≃ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m) :=
  let hu_inv := stronglyMeasurable_unitary_inv hu
  { toLinearEquiv :=
      { toFun := gaugeMulOp m (fun q => (u q)⁻¹) hu_inv
        invFun := gaugeMulOp m u hu
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun φ => Lp.ext (by
          filter_upwards [gaugeMulOp_coeFn m u hu (gaugeMulOp m (fun q => (u q)⁻¹) hu_inv φ),
            gaugeMulOp_coeFn m (fun q => (u q)⁻¹) hu_inv φ] with q h1 h2
          rw [h1, h2]; exact (u q).apply_symm_apply (φ q))
        right_inv := fun φ => Lp.ext (by
          filter_upwards [gaugeMulOp_coeFn m (fun q => (u q)⁻¹) hu_inv (gaugeMulOp m u hu φ),
            gaugeMulOp_coeFn m u hu φ] with q h1 h2
          rw [h1, h2]; exact (u q).symm_apply_apply (φ q)) }
    norm_map' := (gaugeMulOp m (fun q => (u q)⁻¹) hu_inv).norm_map }

lemma gaugeMulLIE_coeFn [SeparableSpace K] (m : ℝ) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 (lorentzInvMeasure m)) :
    gaugeMulLIE m u hu φ =ᵐ[lorentzInvMeasure m] fun q => (u q)⁻¹ (φ q) :=
  gaugeMulOp_coeFn m (fun q => (u q)⁻¹) (stronglyMeasurable_unitary_inv hu) φ

lemma gaugeMulLIE_symm_coeFn [SeparableSpace K] (m : ℝ) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) (φ : Lp K 2 (lorentzInvMeasure m)) :
    (gaugeMulLIE m u hu).symm φ =ᵐ[lorentzInvMeasure m] fun q => u q (φ q) :=
  gaugeMulOp_coeFn m u hu φ

lemma gaugeMulLIE_comm_indMul [SeparableSpace K] (m : ℝ) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K))
    (hu : ∀ v : K, StronglyMeasurable fun q => u q v) {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) :
    (gaugeMulLIE m u hu).toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := K) (lorentzInvMeasure m) t =
      indMulOp (E := K) (lorentzInvMeasure m) t ∘L (gaugeMulLIE m u hu).toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun φ => Lp.ext (by
    filter_upwards [gaugeMulLIE_coeFn m u hu (indMulOp (E := K) (lorentzInvMeasure m) t φ),
      indMulOp_coeFn ht φ, indMulOp_coeFn ht (gaugeMulLIE m u hu φ), gaugeMulLIE_coeFn m u hu φ] with q h1 h2 h3 h4
    change (gaugeMulLIE m u hu (indMulOp (E := K) (lorentzInvMeasure m) t φ)) q =
      (indMulOp (E := K) (lorentzInvMeasure m) t (gaugeMulLIE m u hu φ)) q
    rw [h1, h2, h3]; by_cases hq : q ∈ t
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h4]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, map_zero])

end GaugeUnitary

/-! ### Section 2: Canonical Massive Cocycle PVM, Gauge Conjugation & Irreducibility Inheritance -/

section Classification
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

private lemma poincareCover_eq_trans_mul_rot (g : PoincareCover) :
    g = poincareTrans g.trans * poincareRot g.rot :=
  PoincareCover.ext (by change g.rot = 1 * g.rot; rw [one_mul])
    (by change g.trans = g.trans + sl2Act 1 0; rw [sl2Act_zero, add_zero])

omit [CompleteSpace K] [SeparableSpace K] in
private lemma cocycle_full_coeFn {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q)
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m]
      fun q => α A q (φ (boostSpatial hm A⁻¹ q))) (g : PoincareCover) (φ : Lp K 2 (lorentzInvMeasure m)) :
    U' g φ =ᵐ[lorentzInvMeasure m] fun q =>
      Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) • α g.rot q (φ (boostSpatial hm g.rot⁻¹ q)) := by
  have hg : U' g φ = U' (poincareTrans g.trans) (U' (poincareRot g.rot) φ) :=
    congr_arg (fun L : Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m) => L φ)
      (show U' g = U' (poincareTrans g.trans) * U' (poincareRot g.rot) by rw [← map_mul, ← poincareCover_eq_trans_mul_rot])
  rw [hg]; filter_upwards [hU'_trans g.trans (U' (poincareRot g.rot) φ), hU'_rot g.rot φ] with q h1 h2
  rw [h1, h2]

private lemma continuous_massShellChart_val_all {m : ℝ} (hm : 0 < m) :
    Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 :=
  continuous_pi fun μ => by
    fin_cases μ
    · change Continuous fun q => (massShellChart hm q).1 0; simpa only [massShellChart_zero] using continuous_massShellEnergy m
    · change Continuous fun q => (massShellChart hm q).1 (0 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (0 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (1 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (1 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (2 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (2 : Fin 3)

/-- Canonical covariant momentum PVM on `Lp K 2 (lorentzInvMeasure m)` for a massive unitary-cocycle
representation `U'`. -/
def massiveCocyclePVM {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q)
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m]
      fun q => α A q (φ (boostSpatial hm A⁻¹ q))) :
    CovariantMomentumPVM U' :=
  chartPVM (fun q => (massShellChart hm q).1) (continuous_massShellChart_val_all hm).measurable
    (boostSpatial hm) (measurePreserving_boostSpatial hm)
    (fun A => ae_of_all _ fun q => by rw [boostSpatial, massShellChart_spatialOfMassShell]; rfl)
    (fun g q => Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) • (α g.rot q).toLinearMap)
    (cocycle_full_coeFn hm hU'_trans hU'_rot) hU'_trans

/-- Conjugating `U'` by the unitary gauge field `M = gaugeMulLIE m u hu` turns it into the exact
induced representation from a strongly continuous `SU(2)` representation `σ₀`. -/
theorem massive_cocycle_gauge_conjugation {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m]
      fun q => α A q (φ (boostSpatial hm A⁻¹ q)))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q)) :
    ∃ (σ₀ : SU2 →* (K ≃ₗᵢ[ℂ] K)) (M : Lp K 2 (lorentzInvMeasure m) ≃ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m)),
      (∀ v : K, Continuous fun R : SU2 => σ₀ R v) ∧
      (∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
        M.toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := K) (lorentzInvMeasure m) t =
          indMulOp (E := K) (lorentzInvMeasure m) t ∘L M.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ g : PoincareCover, ∀ ψ : Lp K 2 (lorentzInvMeasure m),
        M (U' g (M.symm ψ)) =ᵐ[lorentzInvMeasure m] fun q =>
          Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) •
            σ₀ (wignerRotSU2 hm g.rot (massShellChart hm (boostSpatial hm g.rot⁻¹ q))) (ψ (boostSpatial hm g.rot⁻¹ q))) := by
  obtain ⟨σ₀, u, hσ₀_cont, hu_sm, hred⟩ := massive_unitary_cocycle_reduction hm hU'_cont hU'_rot hα_coc
  let M := gaugeMulLIE m u hu_sm
  refine ⟨σ₀, M, hσ₀_cont, fun t ht => gaugeMulLIE_comm_indMul m u hu_sm ht, fun g ψ => ?_⟩
  filter_upwards [gaugeMulLIE_coeFn m u hu_sm (U' g (M.symm ψ)),
    cocycle_full_coeFn hm hU'_trans hU'_rot g (M.symm ψ),
    (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (gaugeMulLIE_symm_coeFn m u hu_sm ψ),
    hred g.rot] with q h1 h2 h3 h4
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, map_smul, h4]
  congr 1; change ((u q)⁻¹ * (u q * σ₀ _ * (u (boostSpatial hm g.rot⁻¹ q))⁻¹ * u (boostSpatial hm g.rot⁻¹ q))) _ = _
  rw [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

private lemma lorentzInvMeasure_unitBall_pos {m : ℝ} (hm : 0 < m) :
    0 < lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) 1) := by
  rw [lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
  have hsupp : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
    Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
  rw [hsupp, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 zero_lt_one

private lemma lorentzInvMeasure_unitBall_lt_top {m : ℝ} (hm : 0 < m) :
    lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) 1) < ∞ := by
  rw [lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
  have hle : ∀ q : Fin 3 → ℝ, ENNReal.ofReal (invEnergyDensity m q) ≤ ENNReal.ofReal (1 / (2 * m)) := fun q =>
    ENNReal.ofReal_le_ofReal (by
      unfold invEnergyDensity; rw [one_div, one_div]
      have hmE : m ≤ massShellEnergy m q := by
        unfold massShellEnergy
        conv_lhs => rw [← Real.sqrt_sq hm.le]
        exact Real.sqrt_le_sqrt (by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (q i)])
      exact inv_anti₀ (by positivity) (by linarith))
  refine (setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun q _ => hle q)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : Fin 3 → ℝ) 1).measure_lt_top)

private lemma linearIsometryEquiv_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (W : H₁ ≃ₗᵢ[ℂ] H₂) :
    ContinuousLinearMap.adjoint W.toLinearIsometry.toContinuousLinearMap =
      W.symm.toLinearIsometry.toContinuousLinearMap :=
  ((ContinuousLinearMap.eq_adjoint_iff W.symm.toLinearIsometry.toContinuousLinearMap
    W.toLinearIsometry.toContinuousLinearMap).mpr fun x y => by
      simpa using (W.inner_map_map (W.symm x) y).symm).symm

omit [SeparableSpace K] in
/-- Irreducibility inheritance: if the massive cocycle system `(U', P)` is irreducible on
`Lp K 2 (lorentzInvMeasure m)`, then the extracted `SU(2)` representation `σ₀` is topologically
irreducible on `K`. -/
theorem su2_rep_irreducible_of_massive_cocycle {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m]
      fun q => α A q (φ (boostSpatial hm A⁻¹ q)))
    (hirr : IsSystemIrreducible (massiveCocyclePVM hm hU'_trans hU'_rot))
    {σ₀ : SU2 →* (K ≃ₗᵢ[ℂ] K)} {M : Lp K 2 (lorentzInvMeasure m) ≃ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m)}
    (hM_ind : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
      M.toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := K) (lorentzInvMeasure m) t =
        indMulOp (E := K) (lorentzInvMeasure m) t ∘L M.toLinearIsometry.toContinuousLinearMap)
    (hM_conj : ∀ g : PoincareCover, ∀ ψ : Lp K 2 (lorentzInvMeasure m),
      M (U' g (M.symm ψ)) =ᵐ[lorentzInvMeasure m] fun q =>
        Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) •
          σ₀ (wignerRotSU2 hm g.rot (massShellChart hm (boostSpatial hm g.rot⁻¹ q))) (ψ (boostSpatial hm g.rot⁻¹ q))) :
    IsUnitaryIrreducible (MonoidHom.comp
      { toFun := fun e : K ≃ₗᵢ[ℂ] K => e.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } σ₀) := by
  let μ := lorentzInvMeasure m
  let σIso : SU2 →* (K →ₗᵢ[ℂ] K) :=
    MonoidHom.comp { toFun := fun e : K ≃ₗᵢ[ℂ] K => e.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } σ₀
  have hBm : MeasurableSet (Metric.ball (0 : Fin 3 → ℝ) 1) := measurableSet_ball
  have hBpos := lorentzInvMeasure_unitBall_pos hm
  have hBfin := lorentzInvMeasure_unitBall_lt_top hm
  refine ⟨(nontrivial_lp_iff hBm hBpos hBfin).mp hirr.1, fun S hScl hSinv => ?_⟩
  have : CompleteSpace S := hScl.completeSpace_coe
  let Q₀ : K →L[ℂ] K := S.starProjection
  have hQ₀_comm : ∀ R : SU2, Q₀ ∘L (σIso R).toContinuousLinearMap = (σIso R).toContinuousLinearMap ∘L Q₀ :=
    (starProjection_comm_unitary σIso S).mp hSinv
  let Q : Lp K 2 μ →L[ℂ] Lp K 2 μ := constMulCLM μ Q₀
  let MC := M.toLinearIsometry.toContinuousLinearMap
  let MCs := M.symm.toLinearIsometry.toContinuousLinearMap
  let Q' : Lp K 2 μ →L[ℂ] Lp K 2 μ := MCs ∘L Q ∘L MC
  have hQ_idem : Q ∘L Q = Q := by
    rw [← constMulCLM_comp]; congr 1
    exact ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v)
  have hQ'_idem : Q' ∘L Q' = Q' := ContinuousLinearMap.ext fun φ => by
    change M.symm (Q (M (M.symm (Q (M φ))))) = M.symm (Q (M φ))
    rw [M.apply_symm_apply]; exact congr_arg M.symm (congr_arg (fun L => L (M φ)) hQ_idem)
  have hQ'_sa : ContinuousLinearMap.adjoint Q' = Q' := by
    simp only [Q', Q, Q₀, MC, MCs, ContinuousLinearMap.adjoint_comp, linearIsometryEquiv_adjoint,
      constMulCLM_adjoint, starProjection_selfAdj, LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_assoc]
  have hQ'_commU (g : PoincareCover) : Q' ∘L (U' g).toContinuousLinearMap = (U' g).toContinuousLinearMap ∘L Q' := by
    refine ContinuousLinearMap.ext fun φ => M.injective ?_
    change M (M.symm (Q (M (U' g φ)))) = M (U' g (M.symm (Q (M φ))))
    rw [M.apply_symm_apply]; refine Lp.ext ?_
    have h1 := hM_conj g (M φ); rw [M.symm_apply_apply] at h1
    filter_upwards [constMulCLM_coeFn μ Q₀ (M (U' g φ)), h1, hM_conj g (Q (M φ)),
      (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (constMulCLM_coeFn μ Q₀ (M φ))] with q ha hb hc hd
    simp only [Function.comp_apply] at hd
    change (Q (M (U' g φ))) q = (M (U' g (M.symm (Q (M φ))))) q
    rw [ha, hb, hc, hd, map_smul]; congr 1
    exact congr_arg (fun L : K →L[ℂ] K => L _) (hQ₀_comm _)
  have hQ'_commP (s : Set Momentum) (hs : MeasurableSet s) :
      Q' ∘L (massiveCocyclePVM hm hU'_trans hU'_rot).E s = (massiveCocyclePVM hm hU'_trans hU'_rot).E s ∘L Q' := by
    let t := (fun q => (massShellChart hm q).1) ⁻¹' s
    have ht : MeasurableSet t := (continuous_massShellChart_val_all hm).measurable hs
    refine ContinuousLinearMap.ext fun φ => M.injective ?_
    change M (M.symm (Q (M (indMulOp (E := K) μ t φ)))) = M (indMulOp (E := K) μ t (M.symm (Q (M φ))))
    rw [M.apply_symm_apply]
    have h1 : M (indMulOp (E := K) μ t φ) = indMulOp (E := K) μ t (M φ) :=
      congr_arg (fun L => L φ) (hM_ind t ht)
    have h2 : Q (indMulOp (E := K) μ t (M φ)) = indMulOp (E := K) μ t (Q (M φ)) :=
      congr_arg (fun L => L (M φ)) (constMulCLM_comm_indMul μ Q₀ ht)
    have h3 : M (indMulOp (E := K) μ t (M.symm (Q (M φ)))) = indMulOp (E := K) μ t (M (M.symm (Q (M φ)))) :=
      congr_arg (fun L => L (M.symm (Q (M φ)))) (hM_ind t ht)
    rw [h1, h2, h3, M.apply_symm_apply]
  obtain ⟨hcl, hproj⟩ := range_proj_eq hQ'_idem hQ'_sa
  have : CompleteSpace (LinearMap.range Q'.toLinearMap) := hcl.completeSpace_coe
  have hQeq := hproj inferInstance
  rcases hirr.2 (LinearMap.range Q'.toLinearMap) hcl ((starProjection_comm_unitary U' _).mpr (hQeq.symm ▸ hQ'_commU))
      (fun s hs => (starProjection_comm_selfAdj ((massiveCocyclePVM hm hU'_trans hU'_rot).selfAdj hs) _).mpr (hQeq.symm ▸ hQ'_commP s hs)) with hbot | htop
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

/-! ### Section 3: Master Massive All-Spins Direct-Integral Classification -/

/-- **All-Spins Massive Direct-Integral Classification:** For any `m > 0`, any separable complex
fiber Hilbert space `K` (finite- or infinite-dimensional), and any irreducible strongly continuous
massive unitary-cocycle representation `U'` on `Lp K 2 (lorentzInvMeasure m)`, `K` is automatically
finite-dimensional and `(U', massiveCocyclePVM)` is unitarily equivalent to
`(wignerMassiveL2Rep hm j, wignerMassiveL2PVM hm j)` for a unique `j : ℕ` (spin `j / 2`). -/
theorem massive_direct_integral_classification {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m]
      fun q => α A q (φ (boostSpatial hm A⁻¹ q)))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q))
    (hirr : IsSystemIrreducible (massiveCocyclePVM hm hU'_trans hU'_rot)) :
    FiniteDimensional ℂ K ∧
      ∃! j : ℕ, Nonempty { W : Lp K 2 (lorentzInvMeasure m) ≃ₗᵢ[ℂ] WignerMassiveL2 m j //
        IsSystemEquiv (massiveCocyclePVM hm hU'_trans hU'_rot) (wignerMassiveL2PVM hm j) W } := by
  let μ := lorentzInvMeasure m
  obtain ⟨σ₀, M, hσ₀_cont, hM_ind, hM_conj⟩ :=
    massive_cocycle_gauge_conjugation hm hU'_cont hU'_trans hU'_rot hα_coc
  have hirr_σ := su2_rep_irreducible_of_massive_cocycle hm hU'_trans hU'_rot hirr hM_ind hM_conj
  obtain ⟨hfin, j, ⟨⟨W₀, hW₀⟩⟩, _⟩ := su2_irred_unitaryEquiv_classification σ₀ hσ₀_cont hirr_σ
  let W : Lp K 2 μ ≃ₗᵢ[ℂ] WignerMassiveL2 m j := M.trans (constMulLIE μ W₀)
  have hW_equiv : IsSystemEquiv (massiveCocyclePVM hm hU'_trans hU'_rot) (wignerMassiveL2PVM hm j) W := by
    refine ⟨fun g => ContinuousLinearMap.ext fun φ => Lp.ext ?_, fun s hs => ?_⟩
    · have hconj := hM_conj g (M φ); rw [M.symm_apply_apply] at hconj
      filter_upwards [constMulCLM_coeFn μ W₀.toLinearIsometry.toContinuousLinearMap (M (U' g φ)),
        hconj, wignerMassiveL2Op_coeFn hm j g (W φ),
        (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
          (constMulCLM_coeFn μ W₀.toLinearIsometry.toContinuousLinearMap (M φ))] with q h1 h2 h3 h4
      simp only [Function.comp_apply] at h4
      change ((constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap) (M (U' g φ))) q = (wignerMassiveL2Op hm j g (W φ)) q
      rw [h1, h2, h3, map_smul]; change Complex.exp _ • W₀ (σ₀ _ _) = Complex.exp _ • su2SpinHilbRep j _ ((W φ) _)
      rw [hW₀]; congr 2; exact h4.symm
    · let t := (fun q => (massShellChart hm q).1) ⁻¹' s
      have ht : MeasurableSet t := (continuous_massShellChart_val_all hm).measurable hs
      have hP_eq : (wignerMassiveL2PVM hm j).E s = indMulOp (E := SpinHilb j) μ t :=
        ContinuousLinearMap.ext fun ψ => (congr_arg (fun L => L ψ) ((inducedMassive_spinRep_equiv_wignerMassiveL2 hm j).2.2 s hs)).symm
      rw [hP_eq]
      change (constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap ∘L M.toLinearIsometry.toContinuousLinearMap) ∘L
        indMulOp (E := K) μ t =
        indMulOp (E := SpinHilb j) μ t ∘L
          (constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap ∘L M.toLinearIsometry.toContinuousLinearMap)
      rw [ContinuousLinearMap.comp_assoc, hM_ind t ht, ← ContinuousLinearMap.comp_assoc,
        constMulCLM_comm_indMul μ W₀.toLinearIsometry.toContinuousLinearMap ht, ContinuousLinearMap.comp_assoc]
  refine ⟨hfin, j, ⟨⟨W, hW_equiv⟩⟩, ?_⟩
  rintro j' ⟨⟨W', hW'⟩⟩
  have heq : MassiveEquiv m m hm hm j j' :=
    ⟨W.symm.trans W', fun g ψ => by
      have h1 : W (U' g (W.symm ψ)) = wignerMassiveL2Rep hm j g (W (W.symm ψ)) :=
        congr_arg (fun L => L (W.symm ψ)) (hW_equiv.1 g)
      have h2 : W' (U' g (W.symm ψ)) = wignerMassiveL2Rep hm j' g (W' (W.symm ψ)) :=
        congr_arg (fun L => L (W.symm ψ)) (hW'.1 g)
      have h1' : U' g (W.symm ψ) = W.symm (wignerMassiveL2Rep hm j g ψ) := W.injective (by
        rw [W.apply_symm_apply, h1, W.apply_symm_apply])
      change W' (W.symm (wignerMassiveL2Rep hm j g ψ)) = wignerMassiveL2Rep hm j' g (W' (W.symm ψ))
      rw [← h1']; exact h2⟩
  exact (massive_l2_equiv_imp_spin_eq heq).symm

/-- Corollary of `massive_direct_integral_classification` assuming topological irreducibility of
`U'` alone (`IsUnitaryIrreducible U'`). -/
theorem massive_direct_integral_classification_of_unitaryIrreducible {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m]
      fun q => α A q (φ (boostSpatial hm A⁻¹ q)))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q))
    (hirr : IsUnitaryIrreducible U') :
    FiniteDimensional ℂ K ∧
      ∃! j : ℕ, Nonempty { W : Lp K 2 (lorentzInvMeasure m) ≃ₗᵢ[ℂ] WignerMassiveL2 m j //
        IsSystemEquiv (massiveCocyclePVM hm hU'_trans hU'_rot) (wignerMassiveL2PVM hm j) W } :=
  massive_direct_integral_classification hm hU'_cont hU'_trans hU'_rot hα_coc
    ⟨hirr.1, fun S hScl hUinv _ => hirr.2 S hScl hUinv⟩

end Classification

/-! ### Section 4: Concrete Sanity Checks (`j = 0, 1, 2`) -/

private def su2SpinHilbEquiv (j : ℕ) (R : SU2) : SpinHilb j ≃ₗᵢ[ℂ] SpinHilb j where
  toLinearEquiv :=
    { toFun := su2SpinHilbRep j R
      invFun := su2SpinHilbRep j R⁻¹
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v => by
        simpa using congr_arg (fun L : SpinHilb j →ₗᵢ[ℂ] SpinHilb j => L v)
          (by rw [← map_mul, inv_mul_cancel, map_one] : su2SpinHilbRep j R⁻¹ * su2SpinHilbRep j R = 1)
      right_inv := fun v => by
        simpa using congr_arg (fun L : SpinHilb j →ₗᵢ[ℂ] SpinHilb j => L v)
          (by rw [← map_mul, mul_inv_cancel, map_one] : su2SpinHilbRep j R * su2SpinHilbRep j R⁻¹ = 1) }
  norm_map' := (su2SpinHilbRep j R).norm_map

private lemma su2SpinHilbEquiv_apply (j : ℕ) (R : SU2) (v : SpinHilb j) :
    su2SpinHilbEquiv j R v = su2SpinHilbRep j R v := rfl

/-- Concrete non-vacuity check: `massive_direct_integral_classification` applies directly to the
standard massive Wigner `L²` representations of spins `0, 1/2, 1` (`j = 0, 1, 2`). -/
theorem massive_direct_integral_classification_sanity {m : ℝ} (hm : 0 < m) (j : ℕ)
    (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ∃! k : ℕ, Nonempty { W : WignerMassiveL2 m j ≃ₗᵢ[ℂ] WignerMassiveL2 m k //
      IsSystemEquiv (wignerMassiveL2PVM hm j) (wignerMassiveL2PVM hm k) W } := by
  let _ := hj
  let α : SL2C → (Fin 3 → ℝ) → (SpinHilb j ≃ₗᵢ[ℂ] SpinHilb j) := fun A q =>
    su2SpinHilbEquiv j (wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q)))
  have htrans : ∀ a (φ : WignerMassiveL2 m j), wignerMassiveL2Rep hm j (poincareTrans a) φ =ᵐ[lorentzInvMeasure m]
      fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q := fun a φ =>
    (wignerMassiveL2Op_coeFn hm j (poincareTrans a) φ).mono fun q hq => by
      change (wignerMassiveL2Op hm j (poincareTrans a) φ) q = _
      rw [hq]; simp [wignerFiberUnitary, poincareTrans, wignerRotSU2_one]
  have hrot : ∀ A (φ : WignerMassiveL2 m j), wignerMassiveL2Rep hm j (poincareRot A) φ =ᵐ[lorentzInvMeasure m]
      fun q => α A q (φ (boostSpatial hm A⁻¹ q)) := fun A φ =>
    (wignerMassiveL2Op_coeFn hm j (poincareRot A) φ).mono fun q hq => by
      change (wignerMassiveL2Op hm j (poincareRot A) φ) q = _
      rw [hq]; simp only [wignerFiberUnitary, LinearIsometry.coe_mk, LinearIsometry.coe_toLinearMap,
        poincareRot, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]; rfl
  have hcoc : ∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q) := fun A B =>
    ae_of_all _ fun q => LinearIsometryEquiv.ext fun v => by
      have hpt : boostSpatial hm (A * B)⁻¹ q = boostSpatial hm B⁻¹ (boostSpatial hm A⁻¹ q) := by
        rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl
      have hwig : wignerRotSU2 hm (A * B) (massShellChart hm (boostSpatial hm (A * B)⁻¹ q)) =
          wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q)) *
            wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ (boostSpatial hm A⁻¹ q))) := by
        rw [hpt, wignerRotSU2_mul, show sl2ActMassShell B (massShellChart hm (boostSpatial hm B⁻¹ (boostSpatial hm A⁻¹ q))) =
          massShellChart hm (boostSpatial hm A⁻¹ q) by
            rw [boostSpatial, massShellChart_spatialOfMassShell, ← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]]
      have hmul : (α A q * α B (boostSpatial hm A⁻¹ q)) v = α A q (α B (boostSpatial hm A⁻¹ q) v) := rfl
      rw [hmul]; simp only [α, su2SpinHilbEquiv_apply]; rw [hwig, map_mul]; rfl
  have hirr : IsUnitaryIrreducible (wignerMassiveL2Rep hm j) :=
    ⟨(wignerMassiveL2_isTopologicallyIrreducible hm j).1, fun S hScl hSinv =>
      (wignerMassiveL2_isTopologicallyIrreducible hm j).2 S hScl hSinv⟩
  have hPVM_eq (s : Set Momentum) (hs : MeasurableSet s) :
      (massiveCocyclePVM hm htrans hrot).E s = (wignerMassiveL2PVM hm j).E s :=
    ContinuousLinearMap.ext fun ψ => congr_arg (fun L => L ψ) ((inducedMassive_spinRep_equiv_wignerMassiveL2 hm j).2.2 s hs)
  obtain ⟨_, k, ⟨⟨W, hW⟩⟩, huniq⟩ :=
    massive_direct_integral_classification_of_unitaryIrreducible hm (wignerMassiveL2Rep_boost_continuous hm j) htrans hrot hcoc hirr
  refine ⟨k, ⟨⟨W, hW.1, fun s hs => by rw [← hPVM_eq s hs]; exact hW.2 s hs⟩⟩, ?_⟩
  rintro k' ⟨⟨W', hW'⟩⟩
  exact huniq k' ⟨⟨W', hW'.1, fun s hs => by rw [hPVM_eq s hs]; exact hW'.2 s hs⟩⟩

end
end EverythingIsALie.Spacetime.Wigner