/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyFiberReindex

/-!
# Separable Direct-Integral Model & Unitary-Operator-Valued `SL(2, ℂ)` Cocycle

Drops the `IsPVMCyclic` (multiplicity-1) hypothesis from `WignerMackeyCyclicModel.lean` for any
nontrivial separable complex Hilbert space `H`:

1. **Direct-Integral Orbit Model (`direct_integral_orbit_model`):** Combines
   `exists_const_mult_embedding` and `exists_constant_rank_fiber_equiv` with translation spectral
   intertwining and `unitaryOfColumns` to construct a constant-rank model
   `W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ` (`d : ℕ∞`, `d ≠ 0`) with strongly measurable unitary cocycle
   `α : SL2C → (Fin 3 → ℝ) → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d)`.
2. **Massive & Massless Main Theorems (`direct_integral_model_massive`,
   `direct_integral_model_massless`):** Instantiates the orbit model on the positive-mass
   hyperboloid `H_m⁺` (`m > 0`) and the positive lightcone `C⁺` (`m = 0`).
3. **Rank Uniqueness & Concrete Non-Vacuity (`fiberHilb_rank_unique`,
   `direct_integral_model_massive_sanity`):** Proves constant-rank uniqueness and verifies that on
   `(wignerMassiveL2Rep hm j, wignerMassiveL2PVM hm j)` the multiplicity is `d = ((j + 1 : ℕ) : ℕ∞)`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

private lemma indMulOp_indicatorConstLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {μ : Measure (Fin 3 → ℝ)} {B t : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B) (hBfin : μ B < ∞) (ht : MeasurableSet t) (v : E) :
    indMulOp (E := E) μ t (indicatorConstLp 2 hBm hBfin.ne v) =
      indicatorConstLp 2 (ht.inter hBm) ((measure_mono Set.inter_subset_right).trans_lt hBfin).ne v := Lp.ext (by
  filter_upwards [indMulOp_coeFn ht (indicatorConstLp 2 hBm hBfin.ne v), indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v),
    indicatorConstLp_coeFn (p := 2) (hs := ht.inter hBm) (hμs := ((measure_mono Set.inter_subset_right).trans_lt hBfin).ne) (c := v)] with q h1 h2 h3
  rw [h1, h3]; by_cases hqt : q ∈ t <;> by_cases hqb : q ∈ B <;> simp [Set.indicator, hqt, hqb, h2])

private lemma indMulOp_indicatorConstLp_of_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {μ : Measure (Fin 3 → ℝ)} {B t : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B) (hBfin : μ B < ∞) (ht : MeasurableSet t) (htB : t ⊆ B) (v : E) :
    indicatorConstLp 2 ht ((measure_mono htB).trans_lt hBfin).ne v = indMulOp (E := E) μ t (indicatorConstLp 2 hBm hBfin.ne v) := by
  rw [indMulOp_indicatorConstLp hBm hBfin ht v]; refine Lp.ext ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := ((measure_mono htB).trans_lt hBfin).ne) (c := v),
    indicatorConstLp_coeFn (p := 2) (hs := ht.inter hBm) (hμs := ((measure_mono Set.inter_subset_right).trans_lt hBfin).ne) (c := v)] with q h1 h2
  rw [h1, h2, Set.inter_eq_left.mpr htB]

/-! ### Section 1: Translations & Pointwise Unitary Cocycle -/

private lemma direct_integral_orbit_model {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [Nontrivial H] {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {orbit : Set Momentum} (horb_m : MeasurableSet orbit) (horb : P.E orbit = 1)
    {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ]
    {chart : (Fin 3 → ℝ) → Momentum} (hchart : Measurable chart)
    (hinv : ∀ q, spatialProj (chart q) = q) (hright : ∀ p ∈ orbit, chart (spatialProj p) = p)
    {boost : SL2C → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hboost_mp : ∀ A, MeasurePreserving (boost A) μ μ)
    (hboost_invL : ∀ A q, boost A (boost A⁻¹ q) = q) (hboost_invR : ∀ A q, boost A⁻¹ (boost A q) = q)
    (hboost_mul : ∀ A B q, boost B⁻¹ (boost A⁻¹ q) = boost (A * B)⁻¹ q)
    (hchart_cov : ∀ A, ∀ᵐ q ∂μ, chart (boost A⁻¹ q) = sl2Act A⁻¹ (chart q))
    {D : ℕ → Set (Fin 3 → ℝ)} (hDm : ∀ n, MeasurableSet (D n)) (hDd : Pairwise (Disjoint on D))
    (hDfin : ∀ n, μ (D n) < ∞) (hDae : ∀ᵐ q ∂μ, ∃ n, q ∈ D n)
    (hac : ∀ ψ : H, P.toMomentumPVM.spectralMeasure ψ ≪ Measure.map chart μ)
    (herg : ∀ E : Set (Fin 3 → ℝ), MeasurableSet E → (∀ A : SL2C, μ (symmDiff E (boost A '' E)) = 0) → μ E = 0 ∨ μ Eᶜ = 0) :
    ∃ (d : ℕ∞) (_ : d ≠ 0) (W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ)
      (U' : PoincareCover →* (Lp (FiberHilb d) 2 μ →ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ))
      (α : SL2C → (Fin 3 → ℝ) → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d)),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := FiberHilb d) μ (chart ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[μ] fun q => Complex.exp (I * (minkDot a (chart q) : ℂ)) • φ q) ∧
      (∀ A (v : FiberHilb d), StronglyMeasurable fun q => α A q v) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[μ] fun q => α A q (φ (boost A⁻¹ q))) ∧
      (∀ A B, ∀ᵐ q ∂μ, α (A * B) q = (α B (boost A⁻¹ q)).trans (α A q)) := by
  classical
  obtain ⟨S, hSm, d, hd, W₀, W₀_inv, hmult, hWW, hW_inv, hW₀_P⟩ :=
    exists_const_mult_embedding P horb_m horb hchart hinv hright hboost_mp hboost_invL hboost_invR hchart_cov hDm hDd hDfin hDae hac herg
  obtain ⟨W, hW_P⟩ := exists_constant_rank_fiber_equiv hchart hSm d hmult W₀ W₀_inv hWW hW_inv hW₀_P
  let U' : PoincareCover →* (Lp (FiberHilb d) 2 μ →ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ) :=
    { toFun := fun g => (W.toLinearIsometry.comp (U g)).comp W.symm.toLinearIsometry
      map_one' := LinearIsometry.ext fun φ => by simp
      map_mul' := fun g₁ g₂ => LinearIsometry.ext fun φ => by simp [map_mul] }
  have hW_U (g : PoincareCover) (ψ : H) : W (U g ψ) = U' g (W ψ) := by simp [U']
  have hU'_trans (a : Momentum) (φ : Lp (FiberHilb d) 2 μ) :
      U' (poincareTrans a) φ =ᵐ[μ] fun q => Complex.exp (I * (minkDot a (chart q) : ℂ)) • φ q := by
    let ea : (Fin 3 → ℝ) → ℂ := fun q => Complex.exp (I * (minkDot a (chart q) : ℂ))
    have hea_m : Measurable ea := Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (((((measurable_const.mul ((measurable_pi_apply 0).comp hchart)).sub (measurable_const.mul ((measurable_pi_apply 1).comp hchart))).sub
        (measurable_const.mul ((measurable_pi_apply 2).comp hchart))).sub (measurable_const.mul ((measurable_pi_apply 3).comp hchart))))))
    have hea_norm (q : Fin 3 → ℝ) : ‖ea q‖ = 1 := by simp only [ea, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hmem_e (χ : Lp (FiberHilb d) 2 μ) : MemLp (fun q => ea q • χ q) 2 μ :=
      ⟨hea_m.aestronglyMeasurable.smul (Lp.aestronglyMeasurable χ),
       by rw [eLpNorm_congr_norm_ae (g := χ) (ae_of_all _ fun q => by rw [norm_smul, hea_norm, one_mul])]; exact Lp.eLpNorm_lt_top χ⟩
    let TaLM : Lp (FiberHilb d) 2 μ →ₗ[ℂ] Lp (FiberHilb d) 2 μ :=
      { toFun := fun χ => (hmem_e χ).toLp _
        map_add' := fun χ₁ χ₂ => Lp.ext (by
          filter_upwards [(hmem_e (χ₁ + χ₂)).coeFn_toLp, (hmem_e χ₁).coeFn_toLp, (hmem_e χ₂).coeFn_toLp, Lp.coeFn_add χ₁ χ₂, Lp.coeFn_add ((hmem_e χ₁).toLp _) ((hmem_e χ₂).toLp _)] with q h12 h1 h2 ha1 ha2
          rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, smul_add])
        map_smul' := fun c χ => Lp.ext (by
          filter_upwards [(hmem_e (c • χ)).coeFn_toLp, (hmem_e χ).coeFn_toLp, Lp.coeFn_smul c χ, Lp.coeFn_smul c ((hmem_e χ).toLp _)] with q h1 h2 hs1 hs2
          rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply, smul_comm]) }
    let Ta : Lp (FiberHilb d) 2 μ →L[ℂ] Lp (FiberHilb d) 2 μ := TaLM.mkContinuous 1 fun χ => by
      rw [one_mul]; change ‖(hmem_e χ).toLp _‖ ≤ ‖χ‖; rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_norm_ae (g := χ) (ae_of_all _ fun q => by rw [norm_smul, hea_norm, one_mul])]
    have hEq_op : (U' (poincareTrans a)).toContinuousLinearMap = Ta := sub_eq_zero.mp (clm_eq_zero_of_inner_self_zero_fiber _ fun χ => by
      rw [_root_.sub_apply, inner_sub_right, sub_eq_zero]; let ψ := W.symm χ
      have hLHS : ⟪χ, U' (poincareTrans a) χ⟫_ℂ = ⟪ψ, U (poincareTrans a) ψ⟫_ℂ := by
        change ⟪χ, W (U (poincareTrans a) ψ)⟫_ℂ = _; rw [← W.inner_map_map ψ (U (poincareTrans a) ψ), W.apply_symm_apply]
      let χm := (Lp.aestronglyMeasurable χ).mk χ; have hχm_eq : χ =ᵐ[μ] χm := (Lp.aestronglyMeasurable χ).ae_eq_mk
      let σ : (Fin 3 → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (‖χm q‖ ^ 2)
      have hσ_m : Measurable σ := (((Lp.aestronglyMeasurable χ).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
      have hint_χ : Integrable (fun q => ‖χm q‖ ^ 2) μ :=
        (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) χ χ).re : Integrable (fun q => ‖χ q‖ ^ 2) μ).congr (hχm_eq.mono fun q hq => by dsimp only; rw [hq])
      have hspec : P.toMomentumPVM.spectralMeasure ψ = Measure.map chart (μ.withDensity σ) := Measure.ext fun s hs => by
        rw [P.toMomentumPVM.spectralMeasure_apply ψ hs, Measure.map_apply hchart hs, withDensity_apply _ (hchart hs),
          ← ofReal_integral_eq_lintegral_ofReal hint_χ.integrableOn (ae_of_all _ fun _ => sq_nonneg _), ← integral_indicator (hchart hs)]
        congr 1; have hWnorm : ‖P.E s ψ‖ = ‖indMulOp (E := FiberHilb d) μ (chart ⁻¹' s) χ‖ := by
          have h : W (P.E s ψ) = indMulOp (E := FiberHilb d) μ (chart ⁻¹' s) (W ψ) := congr_arg (fun L : H →L[ℂ] Lp (FiberHilb d) 2 μ => L ψ) (hW_P s hs)
          rw [W.apply_symm_apply χ] at h; rw [← W.norm_map (P.E s ψ), h]
        rw [hWnorm]; let φs := indMulOp (E := FiberHilb d) μ (chart ⁻¹' s) χ
        have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) φs φs); rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) φs φs)] at hi
        rw [show ‖φs‖ ^ 2 = ∫ q, ‖φs q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
        refine integral_congr_ae ?_; filter_upwards [indMulOp_coeFn (hchart hs) χ, hχm_eq] with q h1 h2; rw [h1]; by_cases hq : q ∈ chart ⁻¹' s <;> simp [Set.indicator, hq, h2]
      have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by
          unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub
            (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))
      change ⟪χ, U' (poincareTrans a) χ⟫_ℂ = ⟪χ, Ta χ⟫_ℂ
      rw [hLHS, P.trans_spectral a ψ, hspec, integral_map hchart.aemeasurable hcont_exp.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hσ_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [(hmem_e χ).coeFn_toLp, hχm_eq] with q h1 h2
      change ((ENNReal.ofReal (‖χm q‖ ^ 2)).toReal : ℝ) • ea q = ⟪χ q, ((hmem_e χ).toLp _) q⟫_ℂ
      rw [h1, inner_smul_right, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← h2, inner_self_eq_norm_sq_to_K]; simp [mul_comm])
    exact (congr_arg (fun L : Lp (FiberHilb d) 2 μ →L[ℂ] Lp (FiberHilb d) 2 μ => L φ) hEq_op) ▸ (hmem_e φ).coeFn_toLp
  have hcoc_ex : ∀ A : SL2C, ∃ αA : (Fin 3 → ℝ) → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d),
      (∀ v : FiberHilb d, StronglyMeasurable fun q => αA q v) ∧
      (∀ φ : Lp (FiberHilb d) 2 μ, U' (poincareRot A) φ =ᵐ[μ] fun q => αA q (φ (boost A⁻¹ q))) := fun A => by
    let C_A : Lp (FiberHilb d) 2 μ ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ :=
      { toLinearEquiv := LinearEquiv.ofLinearMap (Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A)).toLinearMap
          (Lp.compMeasurePreservingₗᵢ ℂ (boost A⁻¹) (hboost_mp A⁻¹)).toLinearMap
          (LinearMap.ext fun φ => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ (boost A⁻¹) (hboost_mp A⁻¹) φ) (hboost_mp A),
              (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ (hboost_mp A⁻¹))] with q h1 h2
            simp only [Function.comp_apply] at h2; change (Lp.compMeasurePreserving (boost A) (hboost_mp A) (Lp.compMeasurePreservingₗᵢ ℂ (boost A⁻¹) (hboost_mp A⁻¹) φ)) q = φ q
            rw [h1, Function.comp_apply]; exact h2.trans (by rw [hboost_invR A q])))
          (LinearMap.ext fun φ => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A) φ) (hboost_mp A⁻¹),
              (hboost_mp A⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ (hboost_mp A))] with q h1 h2
            simp only [Function.comp_apply] at h2; change (Lp.compMeasurePreserving (boost A⁻¹) (hboost_mp A⁻¹) (Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A) φ)) q = φ q
            rw [h1, Function.comp_apply]; exact h2.trans (by rw [hboost_invL A q])))
        norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A)).norm_map }
    have hU'inv : U' (poincareRot A) * U' (poincareRot A⁻¹) = 1 ∧ U' (poincareRot A⁻¹) * U' (poincareRot A) = 1 :=
      ⟨by rw [← map_mul, show poincareRot A * poincareRot A⁻¹ = 1 from PoincareCover.ext (mul_inv_cancel A) (by change 0 + sl2Act A 0 = 0; rw [sl2Act_zero, add_zero]), map_one],
       by rw [← map_mul, show poincareRot A⁻¹ * poincareRot A = 1 from PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero]), map_one]⟩
    let U'_A : Lp (FiberHilb d) 2 μ ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ :=
      { toLinearEquiv := LinearEquiv.ofLinearMap (U' (poincareRot A)).toLinearMap (U' (poincareRot A⁻¹)).toLinearMap
          (LinearMap.ext fun φ => congr_arg (fun L : Lp (FiberHilb d) 2 μ →ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ => L φ) hU'inv.1)
          (LinearMap.ext fun φ => congr_arg (fun L : Lp (FiberHilb d) 2 μ →ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ => L φ) hU'inv.2)
        norm_map' := (U' (poincareRot A)).norm_map }
    let M_A : Lp (FiberHilb d) 2 μ ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ := C_A.trans U'_A
    have hM_comm (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) (φ : Lp (FiberHilb d) 2 μ) :
        M_A (indMulOp (E := FiberHilb d) μ t φ) = indMulOp (E := FiberHilb d) μ t (M_A φ) := by
      let s := spatialProj ⁻¹' t; have hs : MeasurableSet s := continuous_spatialProj.measurable ht; have hpre : chart ⁻¹' s = t := Set.ext fun q => by simp [s, hinv q]
      have hC_comm : C_A (indMulOp (E := FiberHilb d) μ t φ) = indMulOp (E := FiberHilb d) μ (chart ⁻¹' (sl2Act A⁻¹ '' s)) (C_A φ) := Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (indMulOp (E := FiberHilb d) μ t φ) (hboost_mp A), (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (indMulOp_coeFn ht φ),
          indMulOp_coeFn (hchart (measurableSet_sl2Act_image A⁻¹ hs)) (C_A φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A), (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (hchart_cov A)] with q h1 h2 h3 h4 hcov
        simp only [Function.comp_apply] at h2 hcov; change (Lp.compMeasurePreserving (boost A) (hboost_mp A) (indMulOp (E := FiberHilb d) μ t φ)) q = _
        rw [h1, Function.comp_apply, h2, h3]; have h4' : (C_A φ) q = φ (boost A q) := h4
        have hmem : boost A q ∈ t ↔ q ∈ chart ⁻¹' (sl2Act A⁻¹ '' s) := by
          rw [Set.mem_preimage, sl2Act_image_eq_preimage, inv_inv, Set.mem_preimage]
          have hqA : sl2Act A (chart q) = chart (boost A q) := by have := congr_arg (sl2Act A) hcov; rw [hboost_invR A q, ← sl2Act_mul, mul_inv_cancel, sl2Act_one] at this; exact this
          rw [hqA]; simp [s, hinv]
        by_cases hq : q ∈ chart ⁻¹' (sl2Act A⁻¹ '' s) <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hmem.mpr hq), h4']; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hmem.mp hq)]])
      have hss : sl2Act A '' (sl2Act A⁻¹ '' s) = s := by rw [← Set.image_comp]; ext p; simp [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      have hW_ind (u : Set Momentum) (hu : MeasurableSet u) (χ : Lp (FiberHilb d) 2 μ) :
          indMulOp (E := FiberHilb d) μ (chart ⁻¹' u) χ = W (P.E u (W.symm χ)) := by
        simpa [W.apply_symm_apply] using (congr_arg (fun L : H →L[ℂ] Lp (FiberHilb d) 2 μ => L (W.symm χ)) (hW_P u hu)).symm
      change U' (poincareRot A) (C_A (indMulOp (E := FiberHilb d) μ t φ)) = indMulOp (E := FiberHilb d) μ t (U' (poincareRot A) (C_A φ))
      rw [hC_comm, hW_ind _ (measurableSet_sl2Act_image A⁻¹ hs), show U' (poincareRot A) (W (P.E (sl2Act A⁻¹ '' s) (W.symm (C_A φ)))) = W (U (poincareRot A) (P.E (sl2Act A⁻¹ '' s) (W.symm (C_A φ)))) by simp [U']]
      have hPcov := congr_arg (fun L : H →L[ℂ] H => L (U (poincareRot A) (W.symm (C_A φ)))) (P.covariant A (measurableSet_sl2Act_image A⁻¹ hs))
      have hU_inv : U (poincareRot A⁻¹) (U (poincareRot A) (W.symm (C_A φ))) = W.symm (C_A φ) := by
        have h1 : poincareRot A⁻¹ * poincareRot A = 1 := PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero])
        simpa using congr_arg (fun L : H →ₗᵢ[ℂ] H => L (W.symm (C_A φ))) (by rw [← map_mul, h1, map_one] : U (poincareRot A⁻¹) * U (poincareRot A) = 1)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hU_inv, hss] at hPcov
      rw [hPcov, ← hpre, hW_ind s hs]; simp [U']
    have hMs_comm (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) (φ : Lp (FiberHilb d) 2 μ) :
        M_A.symm (indMulOp (E := FiberHilb d) μ t φ) = indMulOp (E := FiberHilb d) μ t (M_A.symm φ) :=
      M_A.injective (by rw [M_A.apply_symm_apply, hM_comm t ht, M_A.apply_symm_apply])
    let b := fiberBasis d
    let gk (j : FiberIdx d) (k : ℕ) := (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j)))).mk _
    let hk (i : FiberIdx d) (k : ℕ) := (Lp.aestronglyMeasurable (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)))).mk _
    let g (j : FiberIdx d) (q : Fin 3 → ℝ) : FiberHilb d := if h : ∃ k, q ∈ D k then gk j (Nat.find h) q else 0
    let h (i : FiberIdx d) (q : Fin 3 → ℝ) : FiberHilb d := if h : ∃ k, q ∈ D k then hk i (Nat.find h) q else 0
    have hsm_glue (f : ℕ → (Fin 3 → ℝ) → FiberHilb d) (hf : ∀ k, StronglyMeasurable (f k)) :
        StronglyMeasurable fun q => if h : ∃ k, q ∈ D k then f (Nat.find h) q else 0 := by
      let idx (q : Fin 3 → ℝ) : ℕ := if h : ∃ k, q ∈ D k then Nat.find h else 0
      have hidx : Measurable idx := measurable_to_nat_of_singleton fun m => by
        have hEq : idx ⁻¹' {m} = D m ∪ if m = 0 then (⋃ k, D k)ᶜ else ∅ := by
          ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, idx]
          by_cases hex : ∃ k, q ∈ D k
          · simp only [hex, ↓reduceDIte]
            split_ifs with hm0
            · subst hm0; simp only [Set.mem_compl_iff, Set.mem_iUnion, hex, not_true_eq_false, or_false]
              exact ⟨fun hm => hm ▸ Nat.find_spec hex, fun hm => by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hm⟩
            · simp only [Set.mem_empty_iff_false, or_false]
              exact ⟨fun hm => hm ▸ Nat.find_spec hex, fun hm => by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hm⟩
          · simp only [hex, ↓reduceDIte]; have hnm : q ∉ D m := fun hm => hex ⟨m, hm⟩
            by_cases hm0 : m = 0
            · subst hm0; simp; exact Or.inr fun i hi => hex ⟨i, hi⟩
            · simp [hm0, hnm, Ne.symm hm0]
        rw [hEq]; refine (hDm m).union ?_; split_ifs <;> [exact (MeasurableSet.iUnion hDm).compl; exact MeasurableSet.empty]
      refine stronglyMeasurable_fiberHilb_of_coord d fun r => ?_
      have heq : (fun q => fiberCoord d (if h : ∃ k, q ∈ D k then f (Nat.find h) q else 0) r) =
          fun q => if q ∈ ⋃ k, D k then fiberCoord d (f (idx q) q) r else 0 := funext fun q => by
        by_cases hex : ∃ k, q ∈ D k <;> simp [hex, idx, fiberCoord_zero]
      rw [heq]; refine Measurable.ite (MeasurableSet.iUnion hDm) (measurable_eval_nat (g := fun k q => fiberCoord d (f k q) r) hidx fun k => ?_) measurable_const
      rw [show (fun q => fiberCoord d (f k q) r) = fun q => ⟪b r, f k q⟫_ℂ from funext fun q => (inner_fiberBasis_left d _ _).symm]
      exact ((innerSL ℂ (b r)).continuous.comp_stronglyMeasurable (hf k)).measurable
    have hg_sm (j : FiberIdx d) : StronglyMeasurable (g j) := hsm_glue (gk j) fun k => (Lp.aestronglyMeasurable _).stronglyMeasurable_mk
    have hh_sm (i : FiberIdx d) : StronglyMeasurable (h i) := hsm_glue (hk i) fun k => (Lp.aestronglyMeasurable _).stronglyMeasurable_mk
    have hg_eq (j : FiberIdx d) (k : ℕ) {q : Fin 3 → ℝ} (hq : q ∈ D k) : g j q = gk j k q := by
      have hex : ∃ m, q ∈ D m := ⟨k, hq⟩; simp [g, hex, show Nat.find hex = k by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hq]
    have hh_eq (i : FiberIdx d) (k : ℕ) {q : Fin 3 → ℝ} (hq : q ∈ D k) : h i q = hk i k q := by
      have hex : ∃ m, q ∈ D m := ⟨k, hq⟩; simp [h, hex, show Nat.find hex = k by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hq]
    have hM_ind (j : FiberIdx d) (k : ℕ) {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hED : E ⊆ D k) :
        M_A (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (b j)) =ᵐ[μ] E.indicator (g j) := by
      rw [indMulOp_indicatorConstLp_of_subset (hDm k) (hDfin k) hEm hED (b j), hM_comm E hEm]
      filter_upwards [indMulOp_coeFn hEm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j))), (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j)))).ae_eq_mk] with q ha hb
      rw [ha]; by_cases hq : q ∈ E <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hb, hg_eq j k (hED hq)]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]]
    have hMs_ind (i : FiberIdx d) (k : ℕ) {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hED : E ⊆ D k) :
        M_A.symm (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (b i)) =ᵐ[μ] E.indicator (h i) := by
      rw [indMulOp_indicatorConstLp_of_subset (hDm k) (hDfin k) hEm hED (b i), hMs_comm E hEm]
      filter_upwards [indMulOp_coeFn hEm (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))), (Lp.aestronglyMeasurable (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)))).ae_eq_mk] with q ha hb
      rw [ha]; by_cases hq : q ∈ E <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hb, hh_eq i k (hED hq)]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]]
    have hinner_eq {f₁ f₂ : (Fin 3 → ℝ) → ℂ} (h1 : ∀ k, Integrable ((D k).indicator f₁) μ) (h2 : ∀ k, Integrable ((D k).indicator f₂) μ)
        (hint : ∀ k (E : Set (Fin 3 → ℝ)), MeasurableSet E → E ⊆ D k → ∫ q in E, f₁ q ∂μ = ∫ q in E, f₂ q ∂μ) : f₁ =ᵐ[μ] f₂ := by
      have hp (k : ℕ) : ∀ᵐ q ∂μ, q ∈ D k → f₁ q = f₂ q := by
        have hz := ae_eq_zero_of_forall_setIntegral_zero_complex ((h1 k).sub (h2 k)) fun t ht => by
          let E := t ∩ D k; have hEm := ht.inter (hDm k)
          have hte : t.indicator ((D k).indicator f₁ - (D k).indicator f₂) = E.indicator (fun q => f₁ q - f₂ q) :=
            funext fun q => by by_cases a : q ∈ t <;> by_cases c : q ∈ D k <;> simp [E, Set.indicator, a, c]
          rw [← integral_indicator ht, hte, integral_indicator hEm,
            integral_sub (((integrable_indicator_iff (hDm k)).mp (h1 k)).mono_set Set.inter_subset_right) (((integrable_indicator_iff (hDm k)).mp (h2 k)).mono_set Set.inter_subset_right),
            hint k E hEm Set.inter_subset_right, sub_self]
        exact hz.mono fun q hq hqk => by simpa [Set.indicator_of_mem hqk, sub_eq_zero] using hq
      filter_upwards [hDae, ae_all_iff.mpr hp] with q ⟨k, hqk⟩ hall; exact hall k hqk
    have hgg (j j' : FiberIdx d) : ∀ᵐ q ∂μ, ⟪g j q, g j' q⟫_ℂ = if j = j' then 1 else 0 :=
      hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j))) (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j')))).congr (by
        filter_upwards [hM_ind j k (hDm k) Set.Subset.rfl, hM_ind j' k (hDm k) Set.Subset.rfl] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ D k <;> simp [Set.indicator, hq]))
        (fun k => (integrableOn_const (hDfin k).ne).integrable_indicator (hDm k)) fun k E hEm hED => by
          have hEfin := (measure_mono hED).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b j); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (b j')
          have hL : ∫ q in E, ⟪g j q, g j' q⟫_ℂ ∂μ = ⟪M_A ψ1, M_A ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hM_ind j k hEm hED, hM_ind j' k hEm hED] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
          rw [hL, M_A.inner_map_map, L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b j), indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b j')] with q h1 h2
          rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq, b, fiberBasis_inner]
    have hhh (i i' : FiberIdx d) : ∀ᵐ q ∂μ, ⟪h i q, h i' q⟫_ℂ = if i = i' then 1 else 0 :=
      hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i')))).congr (by
        filter_upwards [hMs_ind i k (hDm k) Set.Subset.rfl, hMs_ind i' k (hDm k) Set.Subset.rfl] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ D k <;> simp [Set.indicator, hq]))
        (fun k => (integrableOn_const (hDfin k).ne).integrable_indicator (hDm k)) fun k E hEm hED => by
          have hEfin := (measure_mono hED).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b i); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (b i')
          have hL : ∫ q in E, ⟪h i q, h i' q⟫_ℂ ∂μ = ⟪M_A.symm ψ1, M_A.symm ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hMs_ind i k hEm hED, hMs_ind i' k hEm hED] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
          rw [hL, M_A.symm.inner_map_map, L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i), indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i')] with q h1 h2
          rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq, b, fiberBasis_inner]
    have hgh (i j : FiberIdx d) : ∀ᵐ q ∂μ, ⟪b i, g j q⟫_ℂ = ⟪h i q, b j⟫_ℂ :=
      hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)) (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j)))).congr (by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := b i), hM_ind j k (hDm k) Set.Subset.rfl] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ D k <;> simp [Set.indicator, hq]))
        (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))) (indicatorConstLp 2 (hDm k) (hDfin k).ne (b j))).congr (by
          filter_upwards [hMs_ind i k (hDm k) Set.Subset.rfl, indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := b j)] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ D k <;> simp [Set.indicator, hq]))
        fun k E hEm hED => by
          have hEfin := (measure_mono hED).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b i); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (b j)
          have hL : ∫ q in E, ⟪b i, g j q⟫_ℂ ∂μ = ⟪ψ1, M_A ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i), hM_ind j k hEm hED] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
          have hR : ∫ q in E, ⟪h i q, b j⟫_ℂ ∂μ = ⟪M_A.symm ψ1, ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hMs_ind i k hEm hED, indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b j)] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
          rw [hL, hR, ← M_A.inner_map_map (M_A.symm ψ1) ψ2, M_A.apply_symm_apply]
    have : Countable (FiberIdx d) := countable_fiberIdx d
    let GA : Set (Fin 3 → ℝ) := {q | (∀ j j', ⟪g j q, g j' q⟫_ℂ = if j = j' then 1 else 0) ∧ (∀ i i', ⟪h i q, h i' q⟫_ℂ = if i = i' then 1 else 0) ∧ (∀ i j, ⟪b i, g j q⟫_ℂ = ⟪h i q, b j⟫_ℂ)}
    have hGAm : MeasurableSet GA := by
      have hGAeq : GA = ((⋂ j, ⋂ j', {q | ⟪g j q, g j' q⟫_ℂ = if j = j' then 1 else 0}) ∩
          (⋂ i, ⋂ i', {q | ⟪h i q, h i' q⟫_ℂ = if i = i' then 1 else 0})) ∩
          (⋂ i, ⋂ j, {q | ⟪b i, g j q⟫_ℂ = ⟪h i q, b j⟫_ℂ}) := by ext q; simp [GA, and_assoc]
      rw [hGAeq]
      exact ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' => measurableSet_eq_fun ((hg_sm j).inner (hg_sm j')).measurable measurable_const).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun i' => measurableSet_eq_fun ((hh_sm i).inner (hh_sm i')).measurable measurable_const)).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_eq_fun (stronglyMeasurable_const.inner (hg_sm j)).measurable ((hh_sm i).inner stronglyMeasurable_const).measurable)
    have hGA_ae : ∀ᵐ q ∂μ, q ∈ GA := by
      filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun j' => hgg j j', ae_all_iff.mpr fun i => ae_all_iff.mpr fun i' => hhh i i',
        ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hgh i j] with q h1 h2 h3; exact ⟨h1, h2, h3⟩
    let αA (q : Fin 3 → ℝ) : FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d := if hq : q ∈ GA then unitaryOfColumns d (fun j => g j q) (fun i => h i q) hq.1 hq.2.1 hq.2.2 else LinearIsometryEquiv.refl ℂ (FiberHilb d)
    have hα_sm (v : FiberHilb d) : StronglyMeasurable fun q => αA q v := stronglyMeasurable_fiberHilb_of_coord d fun i => by
      have heq : (fun q => fiberCoord d (αA q v) i) = fun q => if q ∈ GA then ⟪h i q, v⟫_ℂ else fiberCoord d v i := funext fun q => by
        dsimp only [αA]; split_ifs with hq <;> [exact unitaryOfColumns_coord d _ _ _ _ _ v i; rfl]
      rw [heq]; exact Measurable.ite hGAm ((hh_sm i).inner stronglyMeasurable_const).measurable measurable_const
    have hM_act (φ : Lp (FiberHilb d) 2 μ) : M_A φ =ᵐ[μ] fun q => αA q (φ q) := by
      have hcoord_eq (i : FiberIdx d) : (fun q => ⟪b i, (M_A φ) q⟫_ℂ) =ᵐ[μ] fun q => ⟪h i q, φ q⟫_ℂ :=
        hinner_eq (fun k => (L2.integrable_inner (𝕜 := ℂ) (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i)) (M_A φ)).congr (by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := b i)] with q h1; rw [h1]; by_cases hq : q ∈ D k <;> simp [Set.indicator, hq]))
          (fun k => (L2.integrable_inner (𝕜 := ℂ) (M_A.symm (indicatorConstLp 2 (hDm k) (hDfin k).ne (b i))) φ).congr (by
            filter_upwards [hMs_ind i k (hDm k) Set.Subset.rfl] with q h1; rw [h1]; by_cases hq : q ∈ D k <;> simp [Set.indicator, hq]))
          fun k E hEm hED => by
            have hEfin := (measure_mono hED).trans_lt (hDfin k); let ψ1 := indicatorConstLp 2 hEm hEfin.ne (b i)
            have hL : ∫ q in E, ⟪b i, (M_A φ) q⟫_ℂ ∂μ = ⟪ψ1, M_A φ⟫_ℂ := by
              rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
              filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := b i)] with q h1; rw [h1]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
            have hR : ∫ q in E, ⟪h i q, φ q⟫_ℂ ∂μ = ⟪M_A.symm ψ1, φ⟫_ℂ := by
              rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
              filter_upwards [hMs_ind i k hEm hED] with q h1; rw [h1]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
            rw [hL, hR, ← M_A.inner_map_map (M_A.symm ψ1) φ, M_A.apply_symm_apply]
      filter_upwards [hGA_ae, ae_all_iff.mpr hcoord_eq] with q hq hall
      refine fiberHilb_ext d fun i => ?_; rw [← inner_fiberBasis_left, hall i]; dsimp only [αA]; rw [dif_pos hq, unitaryOfColumns_coord]
    refine ⟨αA, hα_sm, fun φ => ?_⟩
    have hMC : U' (poincareRot A) φ = M_A (C_A.symm φ) := by change U'_A φ = U'_A (C_A (C_A.symm φ)); rw [C_A.apply_symm_apply]
    rw [hMC]; filter_upwards [hM_act (C_A.symm φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A⁻¹)] with q h1 h2
    have h2' : (C_A.symm φ) q = φ (boost A⁻¹ q) := h2; rw [h1, h2']
  choose α hα_sm hU'_rot using hcoc_ex
  have hcoc (A B : SL2C) : ∀ᵐ q ∂μ, α (A * B) q = (α B (boost A⁻¹ q)).trans (α A q) := by
    have : Countable (FiberIdx d) := countable_fiberIdx d
    have hpiece (k : ℕ) (j : FiberIdx d) : ∀ᵐ q ∂μ, q ∈ D k → α (A * B) q (fiberBasis d j) = α A q (α B (boost A⁻¹ q) (fiberBasis d j)) := by
      let ψ : Lp (FiberHilb d) 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (boost (A * B)) (hboost_mp (A * B)) (indicatorConstLp 2 (hDm k) (hDfin k).ne (fiberBasis d j))
      have hψ_ae : ∀ᵐ q ∂μ, ψ (boost (A * B)⁻¹ q) = (D k).indicator (fun _ => fiberBasis d j) q := by
        filter_upwards [(hboost_mp (A * B)⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 (hDm k) (hDfin k).ne (fiberBasis d j)) (hboost_mp (A * B))),
          indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := fiberBasis d j)] with q h1 h2
        simp only [Function.comp_apply] at h1; change (Lp.compMeasurePreserving (boost (A * B)) (hboost_mp (A * B)) _) (boost (A * B)⁻¹ q) = _
        rw [h1, hboost_invL (A * B) q, h2]
      have hU_eq : U' (poincareRot (A * B)) ψ = U' (poincareRot A) (U' (poincareRot B) ψ) := by
        have hmul : poincareRot (A * B) = poincareRot A * poincareRot B := PoincareCover.ext rfl (by change 0 = 0 + sl2Act A 0; rw [sl2Act_zero, add_zero])
        rw [hmul, map_mul]; rfl
      filter_upwards [hU'_rot (A * B) ψ, hU'_rot A (U' (poincareRot B) ψ), (hboost_mp A⁻¹).quasiMeasurePreserving.ae_eq_comp (hU'_rot B ψ), hψ_ae] with q h1 h2 h3 h4 hqk
      simp only [Function.comp_apply] at h3; rw [hU_eq] at h1; rw [hboost_mul A B q, h4, Set.indicator_of_mem hqk] at h3
      rw [h4, Set.indicator_of_mem hqk] at h1; rw [← h1, h2, h3]
    filter_upwards [hDae, ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => hpiece k j] with q ⟨k, hqk⟩ hall
    have hclm : (α (A * B) q).toLinearIsometry.toContinuousLinearMap = ((α B (boost A⁻¹ q)).trans (α A q)).toLinearIsometry.toContinuousLinearMap :=
      fiberHilb_clm_ext d fun j => hall k j hqk
    exact LinearIsometryEquiv.ext fun v => congr_arg (fun L => L v) hclm
  exact ⟨d, hd, W, U', α, hW_U, hW_P, hU'_trans, hα_sm, hU'_rot, hcoc⟩

/-! ### Section 2: Main Massive & Massless Theorems, Rank Uniqueness & Non-Vacuity -/

/-- **Separable Massive Direct-Integral Model (`m > 0`):** Any nontrivial separable strongly
continuous unitary representation of `SL(2, ℂ) ⋉ ℝ⁴` with a covariant momentum PVM concentrated on
the positive-mass hyperboloid `H_m⁺` is unitarily equivalent to a constant-rank direct integral
`Lp (FiberHilb d) 2 (lorentzInvMeasure m)` (`d : ℕ∞`, `d ≠ 0`), intertwining the PVM with indicator
multiplication, translations with `exp(i a · chart q)`, and Lorentz boosts with a strongly
measurable unitary-operator-valued `SL(2, ℂ)` cocycle. -/
theorem direct_integral_model_massive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {m : ℝ} (hm : 0 < m) (horb : P.E (momentumOrbit (massiveRep m)) = 1) :
    ∃ (d : ℕ∞) (_ : d ≠ 0) (W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 (lorentzInvMeasure m))
      (U' : PoincareCover →* (Lp (FiberHilb d) 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp (FiberHilb d) 2 (lorentzInvMeasure m)))
      (α : SL2C → (Fin 3 → ℝ) → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d)),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := FiberHilb d) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m] fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) • φ q) ∧
      (∀ A (v : FiberHilb d), StronglyMeasurable fun q => α A q v) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m] fun q => α A q (φ (boostSpatial hm A⁻¹ q))) ∧
      (∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = (α B (boostSpatial hm A⁻¹ q)).trans (α A q)) := by
  have : SigmaFinite (lorentzInvMeasure m) := lorentzInvMeasure_sigmaFinite m
  let D : ℕ → Set (Fin 3 → ℝ) := fun n => if n = 0 then Metric.ball 0 1 else Metric.ball 0 (n + 1 : ℝ) \ Metric.ball 0 (n : ℝ)
  have hDm (n : ℕ) : MeasurableSet (D n) := by dsimp [D]; split_ifs <;> [exact measurableSet_ball; exact measurableSet_ball.diff measurableSet_ball]
  have hDd : Pairwise (Disjoint on D) := fun i j hij => Set.disjoint_left.mpr fun q hi hj => by
    wlog hlt : i < j generalizing i j; · exact this j i hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    dsimp [D] at hi hj; split_ifs at hi hj with h1 h2 <;> [omega; exact hj.2 (Metric.mem_ball.mpr ((Metric.mem_ball.mp hi).trans_le (by exact_mod_cast Nat.succ_le_of_lt (h1 ▸ hlt)))); omega; exact hj.2 (Metric.mem_ball.mpr ((Metric.mem_ball.mp hi.1).trans_le (by exact_mod_cast Nat.succ_le_of_lt hlt)))]
  have hDfin (n : ℕ) : lorentzInvMeasure m (D n) < ∞ :=
    ((measure_mono (show D n ⊆ Metric.ball (0 : Fin 3 → ℝ) (n + 1 : ℝ) by dsimp [D]; split_ifs <;> [exact Metric.ball_subset_ball (by norm_num); exact Set.sdiff_subset])).trans
      (lorentzInvMeasure_le_volume hm _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hDae : ∀ᵐ q ∂lorentzInvMeasure m, ∃ n, q ∈ D n := ae_of_all _ fun q => by
    refine ⟨⌊dist q (0 : Fin 3 → ℝ)⌋₊, ?_⟩; dsimp [D]; split_ifs with h0
    · rw [Metric.mem_ball]; have := Nat.lt_floor_add_one (dist q (0 : Fin 3 → ℝ)); rw [h0] at this; simpa using this
    · exact ⟨Metric.mem_ball.mpr (Nat.lt_floor_add_one _), fun h => not_lt_of_ge (Nat.floor_le dist_nonneg) (Metric.mem_ball.mp h)⟩
  exact direct_integral_orbit_model P (measurableSet_momentumOrbit _) horb
    (continuous_massShellChart_val hm).measurable (fun q => funext (massShellChart_succ hm q))
    (fun _ hp => massShellChart_spatial_eq hm hp) (measurePreserving_boostSpatial hm)
    (fun A q => by rw [← Function.comp_apply (f := boostSpatial hm A), ← boostSpatial_mul, mul_inv_cancel, boostSpatial_one]; rfl)
    (fun A q => by rw [← Function.comp_apply (f := boostSpatial hm A⁻¹), ← boostSpatial_mul, inv_mul_cancel, boostSpatial_one]; rfl)
    (fun A B q => by rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl)
    (fun A => ae_of_all _ fun q => by rw [boostSpatial, massShellChart_spatialOfMassShell]; rfl)
    hDm hDd hDfin hDae (pvm_spectralMeasure_ac_massive P hU_cont hm horb) (fun _ => sl2_ergodic_massive hm)

/-- **Separable Massless Direct-Integral Model (`m = 0`):** Any nontrivial separable strongly
continuous unitary representation of `SL(2, ℂ) ⋉ ℝ⁴` with a covariant momentum PVM concentrated on
the positive lightcone `C⁺` is unitarily equivalent to a constant-rank direct integral
`Lp (FiberHilb d) 2 lorentzNullMeasure` (`d : ℕ∞`, `d ≠ 0`), intertwining the PVM, translations,
and Lorentz boosts with a strongly measurable unitary-operator-valued `SL(2, ℂ)` cocycle. -/
theorem direct_integral_model_massless
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (horb : P.E (momentumOrbit masslessRep) = 1) :
    ∃ (d : ℕ∞) (_ : d ≠ 0) (W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure)
      (U' : PoincareCover →* (Lp (FiberHilb d) 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp (FiberHilb d) 2 lorentzNullMeasure))
      (α : SL2C → (Fin 3 → ℝ) → (FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d)),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := FiberHilb d) lorentzNullMeasure (lightConeVec ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzNullMeasure] fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • φ q) ∧
      (∀ A (v : FiberHilb d), StronglyMeasurable fun q => α A q v) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure] fun q => α A q (φ (boostSpatialNull A⁻¹ q))) ∧
      (∀ A B, ∀ᵐ q ∂lorentzNullMeasure, α (A * B) q = (α B (boostSpatialNull A⁻¹ q)).trans (α A q)) := by
  classical
  let D : ℕ → Set (Fin 3 → ℝ) := fun n => if n = 0 then nullShell 0 else nullShell n \ nullShell (n - 1)
  have hmono : Monotone nullShell := fun i j hij q ⟨h1, h2⟩ =>
    ⟨(div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)).trans h1, h2.trans (by exact_mod_cast Nat.add_le_add_right hij 1)⟩
  have hDm (n : ℕ) : MeasurableSet (D n) := by dsimp [D]; split_ifs <;> [exact measurableSet_nullShell 0; exact (measurableSet_nullShell n).diff (measurableSet_nullShell (n - 1))]
  have hDd : Pairwise (Disjoint on D) := fun i j hij => Set.disjoint_left.mpr fun q hi hj => by
    wlog hlt : i < j generalizing i j; · exact this j i hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    dsimp [D] at hi hj; split_ifs at hi hj with h1 h2 <;> [omega; exact hj.2 (hmono (Nat.zero_le _) hi); omega; exact hj.2 (hmono (Nat.le_sub_one_of_lt hlt) hi.1)]
  have hDfin (n : ℕ) : lorentzNullMeasure (D n) < ∞ :=
    (measure_mono (show D n ⊆ nullShell n by dsimp [D]; split_ifs with h0 <;> [exact h0 ▸ le_rfl; exact Set.sdiff_subset])).trans_lt (lorentzNullMeasure_nullShell_lt_top n)
  have hDae : ∀ᵐ q ∂lorentzNullMeasure, ∃ n, q ∈ D n := ae_ne_zero_null.mono fun q hq0 => by
    have hEpos : 0 < lightConeEnergy q := lightConeEnergy_pos hq0
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / lightConeEnergy q); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (lightConeEnergy q)
    have hex : ∃ n : ℕ, q ∈ nullShell n := ⟨max N₁ N₂, by
      rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hEpos] at hN₁
      have hle1 : (N₁ : ℝ) ≤ (max N₁ N₂ : ℕ) := by exact_mod_cast le_max_left N₁ N₂
      nlinarith, (hN₂.le).trans (by exact_mod_cast (le_max_right N₁ N₂).trans (Nat.le_succ _))⟩
    refine ⟨Nat.find hex, ?_⟩; dsimp [D]; split_ifs with h0 <;> [exact h0 ▸ Nat.find_spec hex; exact ⟨Nat.find_spec hex, Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)⟩]
  exact direct_integral_orbit_model P (measurableSet_momentumOrbit _) horb
    continuous_lightConeVec.measurable (fun q => by ext i; fin_cases i <;> rfl) (fun _ hp => lightConeVec_spatial_eq hp) measurePreserving_boostSpatialNull
    (fun A q => by rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl)
    (fun A q => by rw [← Function.comp_apply (f := boostSpatialNull A⁻¹), ← boostSpatialNull_mul, inv_mul_cancel, boostSpatialNull_one]; rfl)
    (fun A B q => by rw [_root_.mul_inv_rev, boostSpatialNull_mul]; rfl)
    (fun A => ae_ne_zero_null.mono fun q hq0 => by simpa [lightConeChart, sl2ActLightCone] using congr_arg Subtype.val (lightConeChart_boostSpatialNull A⁻¹ hq0))
    hDm hDd hDfin hDae (pvm_spectralMeasure_ac_massless P hU_cont horb) (fun _ => sl2_ergodic_massless)

/-- **Uniqueness of Constant-Rank Multiplicity:** If two constant-rank `L²` fiber models over a
σ-finite measure `μ` (having a measurable set of positive finite measure) are unitarily equivalent
intertwining indicator multiplication, then their ranks `d₁, d₂ : ℕ∞` are equal. -/
theorem fiberHilb_rank_unique {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ] {d₁ d₂ : ℕ∞}
    (hB : ∃ B : Set (Fin 3 → ℝ), MeasurableSet B ∧ 0 < μ B ∧ μ B < ∞)
    (W : Lp (FiberHilb d₁) 2 μ ≃ₗᵢ[ℂ] Lp (FiberHilb d₂) 2 μ)
    (hW_ind : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t →
      W.toLinearIsometry.toContinuousLinearMap ∘L indMulOp (E := FiberHilb d₁) μ t =
        indMulOp (E := FiberHilb d₂) μ t ∘L W.toLinearIsometry.toContinuousLinearMap) : d₁ = d₂ := by
  obtain ⟨B, hBm, hBpos, hBfin⟩ := hB
  let b1 := fiberBasis d₁; let b2 := fiberBasis d₂
  let g (a : FiberIdx d₁) := W (indicatorConstLp 2 hBm hBfin.ne (b1 a))
  let h (k : FiberIdx d₂) := W.symm (indicatorConstLp 2 hBm hBfin.ne (b2 k))
  have hW_e (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) (φ : Lp (FiberHilb d₁) 2 μ) :
      W (indMulOp (E := FiberHilb d₁) μ t φ) = indMulOp (E := FiberHilb d₂) μ t (W φ) := congr_arg (fun L => L φ) (hW_ind t ht)
  have hWs_e (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) (ψ : Lp (FiberHilb d₂) 2 μ) :
      W.symm (indMulOp (E := FiberHilb d₂) μ t ψ) = indMulOp (E := FiberHilb d₁) μ t (W.symm ψ) :=
    W.injective (by rw [W.apply_symm_apply, hW_e t ht, W.apply_symm_apply])
  have hgn (a : FiberIdx d₁) : ∀ᵐ q ∂μ, q ∈ B → ‖g a q‖ ^ 2 = 1 := by
    have hint1 : Integrable (fun q => (⟪g a q, g a q⟫_ℂ) - B.indicator (fun _ => (1 : ℂ)) q) μ :=
      (L2.integrable_inner (𝕜 := ℂ) (g a) (g a)).sub ((integrableOn_const hBfin.ne).integrable_indicator hBm)
    refine (ae_eq_zero_of_forall_setIntegral_zero_complex hint1 fun t ht => ?_).mono fun q hq hqB => by
      have h1 := congr_arg Complex.re (sub_eq_zero.mp hq); simp only [Set.indicator_of_mem hqB, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h1; exact h1
    rw [integral_sub (L2.integrable_inner (𝕜 := ℂ) (g a) (g a)).integrableOn ((integrableOn_const hBfin.ne).integrable_indicator hBm).integrableOn]
    have hL : ∫ q in t, ⟪g a q, g a q⟫_ℂ ∂μ = ⟪indMulOp (E := FiberHilb d₂) μ t (g a), g a⟫_ℂ := by
      rw [L2.inner_def, ← integral_indicator ht]; refine integral_congr_ae ((indMulOp_coeFn ht (g a)).mono fun q hq => by dsimp only; rw [hq]; by_cases h : q ∈ t <;> simp [Set.indicator, h])
    rw [hL, ← hW_e t ht, indMulOp_indicatorConstLp hBm hBfin ht (b1 a), W.inner_map_map, L2.inner_def, ← integral_indicator ht]; refine sub_eq_zero.mpr (integral_congr_ae ?_)
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ht.inter hBm) (hμs := ((measure_mono Set.inter_subset_right).trans_lt hBfin).ne) (c := b1 a),
      indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := b1 a)] with q h1 h2
    rw [h1, h2]; by_cases hqt : q ∈ t <;> by_cases hqb : q ∈ B
    · rw [Set.indicator_of_mem hqt, Set.indicator_of_mem hqb, Set.indicator_of_mem hqb, Set.indicator_of_mem (show q ∈ t ∩ B from ⟨hqt, hqb⟩), fiberBasis_inner]; simp
    · simp [Set.indicator, hqt, hqb]
    · simp [Set.indicator, hqt, hqb]
    · simp [Set.indicator, hqt, hqb]
  have hhn (k : FiberIdx d₂) : ∀ᵐ q ∂μ, q ∈ B → ‖h k q‖ ^ 2 = 1 := by
    have hint1 : Integrable (fun q => (⟪h k q, h k q⟫_ℂ) - B.indicator (fun _ => (1 : ℂ)) q) μ :=
      (L2.integrable_inner (𝕜 := ℂ) (h k) (h k)).sub ((integrableOn_const hBfin.ne).integrable_indicator hBm)
    refine (ae_eq_zero_of_forall_setIntegral_zero_complex hint1 fun t ht => ?_).mono fun q hq hqB => by
      have h1 := congr_arg Complex.re (sub_eq_zero.mp hq); simp only [Set.indicator_of_mem hqB, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h1; exact h1
    rw [integral_sub (L2.integrable_inner (𝕜 := ℂ) (h k) (h k)).integrableOn ((integrableOn_const hBfin.ne).integrable_indicator hBm).integrableOn]
    have hL : ∫ q in t, ⟪h k q, h k q⟫_ℂ ∂μ = ⟪indMulOp (E := FiberHilb d₁) μ t (h k), h k⟫_ℂ := by
      rw [L2.inner_def, ← integral_indicator ht]; refine integral_congr_ae ((indMulOp_coeFn ht (h k)).mono fun q hq => by dsimp only; rw [hq]; by_cases h : q ∈ t <;> simp [Set.indicator, h])
    rw [hL, ← hWs_e t ht, indMulOp_indicatorConstLp hBm hBfin ht (b2 k), W.symm.inner_map_map, L2.inner_def, ← integral_indicator ht]; refine sub_eq_zero.mpr (integral_congr_ae ?_)
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ht.inter hBm) (hμs := ((measure_mono Set.inter_subset_right).trans_lt hBfin).ne) (c := b2 k),
      indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := b2 k)] with q h1 h2
    rw [h1, h2]; by_cases hqt : q ∈ t <;> by_cases hqb : q ∈ B
    · rw [Set.indicator_of_mem hqt, Set.indicator_of_mem hqb, Set.indicator_of_mem hqb, Set.indicator_of_mem (show q ∈ t ∩ B from ⟨hqt, hqb⟩), fiberBasis_inner]; simp
    · simp [Set.indicator, hqt, hqb]
    · simp [Set.indicator, hqt, hqb]
    · simp [Set.indicator, hqt, hqb]
  have hcross (a : FiberIdx d₁) (k : FiberIdx d₂) : ∀ᵐ q ∂μ, q ∈ B → ⟪b2 k, g a q⟫_ℂ = ⟪h k q, b1 a⟫_ℂ := by
    have hi1 : Integrable (fun q => ⟪(indicatorConstLp 2 hBm hBfin.ne (b2 k)) q, g a q⟫_ℂ) μ := L2.integrable_inner (𝕜 := ℂ) _ _
    have hi2 : Integrable (fun q => ⟪h k q, (indicatorConstLp 2 hBm hBfin.ne (b1 a)) q⟫_ℂ) μ := L2.integrable_inner (𝕜 := ℂ) _ _
    have hzero := ae_eq_zero_of_forall_setIntegral_zero_complex (hi1.sub hi2) fun t ht => by
      dsimp only [Pi.sub_apply]; rw [integral_sub hi1.integrableOn hi2.integrableOn]
      have hL : ∫ q in t, ⟪(indicatorConstLp 2 hBm hBfin.ne (b2 k)) q, g a q⟫_ℂ ∂μ = ⟪indMulOp (E := FiberHilb d₂) μ t (indicatorConstLp 2 hBm hBfin.ne (b2 k)), g a⟫_ℂ := by
        rw [L2.inner_def, ← integral_indicator ht]; refine integral_congr_ae ((indMulOp_coeFn ht _).mono fun q hq => by dsimp only; rw [hq]; by_cases h : q ∈ t <;> simp [Set.indicator, h])
      have hR : ∫ q in t, ⟪h k q, (indicatorConstLp 2 hBm hBfin.ne (b1 a)) q⟫_ℂ ∂μ = ⟪indMulOp (E := FiberHilb d₁) μ t (h k), indicatorConstLp 2 hBm hBfin.ne (b1 a)⟫_ℂ := by
        rw [L2.inner_def, ← integral_indicator ht]; refine integral_congr_ae ((indMulOp_coeFn ht _).mono fun q hq => by dsimp only; rw [hq]; by_cases h : q ∈ t <;> simp [Set.indicator, h])
      rw [hL, hR, ← hWs_e t ht, ← W.inner_map_map (W.symm _), W.apply_symm_apply]; exact sub_self _
    filter_upwards [hzero, indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := b2 k),
      indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := b1 a)] with q hq h1 h2 hqB
    have hs := sub_eq_zero.mp hq; dsimp only at hs; rw [h1, h2, Set.indicator_of_mem hqB, Set.indicator_of_mem hqB] at hs; exact hs
  have : Countable (FiberIdx d₁) := countable_fiberIdx d₁; have : Countable (FiberIdx d₂) := countable_fiberIdx d₂
  let Pgood (q : Fin 3 → ℝ) : Prop := (∀ a, ‖g a q‖ ^ 2 = 1) ∧ (∀ k, ‖h k q‖ ^ 2 = 1) ∧ (∀ a k, ⟪b2 k, g a q⟫_ℂ = ⟪h k q, b1 a⟫_ℂ)
  have hgood : ∀ᵐ q ∂μ, q ∈ B → Pgood q := by
    filter_upwards [ae_all_iff.mpr hgn, ae_all_iff.mpr hhn, ae_all_iff.mpr fun a => ae_all_iff.mpr fun k => hcross a k] with q h1 h2 h3 hqB
    exact ⟨fun a => h1 a hqB, fun k => h2 k hqB, fun a k => h3 a k hqB⟩
  have hne : (B ∩ {q | Pgood q}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hB0 : μ B = 0 := measure_mono_null (fun q hqB => show ¬(q ∈ B → Pgood q) from fun hg => Set.eq_empty_iff_forall_notMem.mp hemp q ⟨hqB, hg hqB⟩) (ae_iff.mp hgood)
    exact hBpos.ne' hB0
  obtain ⟨q, -, hgq, hhq, hcq⟩ := hne
  have hEq : (d₁ : ℝ≥0∞) = (d₂ : ℝ≥0∞) := by
    calc (d₁ : ℝ≥0∞) = ∑' a : FiberIdx d₁, (1 : ℝ≥0∞) := (fiberIdx_tsum_one d₁).symm
      _ = ∑' a : FiberIdx d₁, ENNReal.ofReal (‖g a q‖ ^ 2) := tsum_congr fun a => by rw [hgq a, ENNReal.ofReal_one]
      _ = ∑' a : FiberIdx d₁, ∑' k : FiberIdx d₂, ENNReal.ofReal (‖⟪b2 k, g a q⟫_ℂ‖ ^ 2) :=
          tsum_congr fun a => by rw [fiberHilb_norm_sq_eq_tsum d₂ (g a q)]; exact tsum_congr fun k => by rw [← inner_fiberBasis_left]
      _ = ∑' k : FiberIdx d₂, ∑' a : FiberIdx d₁, ENNReal.ofReal (‖⟪h k q, b1 a⟫_ℂ‖ ^ 2) := by rw [ENNReal.tsum_comm]; exact tsum_congr fun k => tsum_congr fun a => by rw [hcq a k]
      _ = ∑' k : FiberIdx d₂, ENNReal.ofReal (‖h k q‖ ^ 2) :=
          tsum_congr fun k => by rw [fiberHilb_norm_sq_eq_tsum d₁ (h k q)]; exact tsum_congr fun a => by rw [← inner_fiberBasis_left, ← inner_conj_symm, norm_conj]
      _ = ∑' k : FiberIdx d₂, (1 : ℝ≥0∞) := tsum_congr fun k => by rw [hhq k, ENNReal.ofReal_one]
      _ = (d₂ : ℝ≥0∞) := fiberIdx_tsum_one d₂
  cases d₁ <;> cases d₂ <;> simp_all

/-- **Concrete Non-Vacuity Check:** On the massive spin-`j/2` Wigner representation
`(wignerMassiveL2Rep hm j, wignerMassiveL2PVM hm j)`, `direct_integral_model_massive` succeeds and
every resulting direct-integral model has constant multiplicity `d = ((j + 1 : ℕ) : ℕ∞)`. -/
theorem direct_integral_model_massive_sanity {m : ℝ} (hm : 0 < m) (j : ℕ) :
    ∃ (d : ℕ∞) (W : WignerMassiveL2 m j ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 (lorentzInvMeasure m)),
      d = ((j + 1 : ℕ) : ℕ∞) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L (wignerMassiveL2PVM hm j).E s =
        indMulOp (E := FiberHilb d) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) := by
  have : SeparableSpace (WignerMassiveL2 m j) := wignerMassiveL2_separable m j
  have : SigmaFinite (lorentzInvMeasure m) := lorentzInvMeasure_sigmaFinite m
  have hBpos : 0 < lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) 1) := by
    rw [lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
    refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
    have hsupp : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
      Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
    rw [hsupp, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 zero_lt_one
  have hBfin : lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) 1) < ∞ :=
    (lorentzInvMeasure_le_volume hm _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have : Nontrivial (WignerMassiveL2 m j) := by
    let b0 : SpinHilb j := fiberBasis ((j + 1 : ℕ) : ℕ∞) ⟨0, Nat.succ_pos j⟩
    let φ0 : WignerMassiveL2 m j := indicatorConstLp 2 measurableSet_ball hBfin.ne b0
    refine ⟨⟨φ0, 0, fun h0 => ?_⟩⟩
    have hnorm : ‖φ0‖ = ‖b0‖ * (lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) 1)).toReal ^ (2 : ℝ)⁻¹ := by
      simpa [φ0, Measure.real] using norm_indicatorConstLp (p := 2) (by norm_num) (by norm_num) (hs := measurableSet_ball) (hμs := hBfin.ne) (c := b0)
    have hb0 : ‖b0‖ = 1 := by
      have h := congr_arg Complex.re (fiberBasis_inner ((j + 1 : ℕ) : ℕ∞) ⟨0, Nat.succ_pos j⟩ ⟨0, Nat.succ_pos j⟩)
      simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h
      have h2 : ‖b0‖ ^ 2 = 1 := h; nlinarith [norm_nonneg b0]
    rw [h0, norm_zero, hb0, one_mul] at hnorm
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hBpos.ne' hBfin.ne) _).ne hnorm
  obtain ⟨d, -, W, -, -, -, hW_P, -, -, -, -⟩ :=
    direct_integral_model_massive (wignerMassiveL2PVM hm j) (wignerMassiveL2Rep_boost_continuous hm j) hm (wignerMassiveL2PVM_orbit hm j)
  have hd_eq : ((j + 1 : ℕ) : ℕ∞) = d := fiberHilb_rank_unique ⟨Metric.ball 0 1, measurableSet_ball, hBpos, hBfin⟩ W fun t ht => by
    have hs : MeasurableSet (spatialProj ⁻¹' t) := continuous_spatialProj.measurable ht
    have hpre : (fun q => (massShellChart hm q).1) ⁻¹' (spatialProj ⁻¹' t) = t := Set.ext fun q => by
      change spatialProj (massShellChart hm q).1 ∈ t ↔ q ∈ t
      rw [show spatialProj (massShellChart hm q).1 = q from funext (massShellChart_succ hm q)]
    have h1 := hW_P (spatialProj ⁻¹' t) hs
    have hPeq : (wignerMassiveL2PVM hm j).E (spatialProj ⁻¹' t) = indMulOp (E := SpinHilb j) (lorentzInvMeasure m) t := by
      change indMulOp (E := SpinHilb j) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' (spatialProj ⁻¹' t)) = _; rw [hpre]
    rw [hPeq, hpre] at h1; exact h1
  exact ⟨d, W, hd_eq.symm, hW_P⟩

end
end EverythingIsALie.Spacetime.Wigner