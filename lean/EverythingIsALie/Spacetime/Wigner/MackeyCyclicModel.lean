/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyAbsoluteContinuity

/-!
# Cyclic Spectral Calculus and Radon–Nikodym Unitary Model

1. **Cyclic Spectral Calculus (`cyclicSpectralEquiv`, `cyclicSpectralEquiv_symm_E`):** For any
   `MomentumPVM H` and PVM-cyclic vector `ψ₀`, constructs the canonical unitary equivalence
   `Lp ℂ 2 (P.spectralMeasure ψ₀) ≃ₗᵢ[ℂ] H` intertwining `P.E s` with indicator multiplication.
2. **Generic Radon–Nikodym Unitary Model (`cyclic_orbit_unitary_model`):** Given a covariant
   momentum PVM `P` concentrated on a momentum orbit with mutually absolutely continuous spectral
   and orbit measures `μ₀ ≈ Measure.map chart μ`, constructs an explicit unitary isomorphism
   `W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ` intertwining `P` with `indMulOp`, transporting `U (poincareTrans a)` to
   pointwise multiplication by `exp (i a · chart q)`, and extracting a measurable `Circle`-valued
   `SL(2, ℂ)` cocycle `α`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Cyclic-Vector Spectral Calculus (`Lp ℂ 2 μ₀ ≃ₗᵢ[ℂ] H`) -/

section CyclicSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P : MomentumPVM H) (ψ₀ : H)

private def sfEval (f : SimpleFunc Momentum ℂ) : H := ∑ a ∈ f.range, a • P.E (f ⁻¹' {a}) ψ₀
private lemma simpleFunc_memLp_two (f : SimpleFunc Momentum ℂ) : MemLp (⇑f) 2 (P.spectralMeasure ψ₀) :=
  MemLp.of_bound f.stronglyMeasurable.aestronglyMeasurable
    (f.range.sup' ⟨f 0, f.mem_range_self 0⟩ (fun a => ‖a‖))
    (ae_of_all _ fun p => Finset.le_sup' (f := fun a => ‖a‖) (f.mem_range_self p))
private lemma pvm_inner_E (s t : Set Momentum) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ⟪P.E s ψ₀, P.E t ψ₀⟫_ℂ = (((P.spectralMeasure ψ₀).real (s ∩ t) : ℝ) : ℂ) := by
  rw [← ContinuousLinearMap.adjoint_inner_right (P.E s), P.selfAdj hs, ← ContinuousLinearMap.comp_apply,
    ← P.inter hs ht, P.inner_apply_self (hs.inter ht) ψ₀, Measure.real,
    P.spectralMeasure_apply ψ₀ (hs.inter ht), ENNReal.toReal_ofReal (sq_nonneg _)]
private lemma sfEval_E_inner (s : Set Momentum) (hs : MeasurableSet s) (f g : SimpleFunc Momentum ℂ) :
    ⟪P.E s (sfEval P ψ₀ f), sfEval P ψ₀ g⟫_ℂ = ∫ p, ⟪s.indicator f p, g p⟫_ℂ ∂(P.spectralMeasure ψ₀) := by
  let μ₀ := P.spectralMeasure ψ₀
  have h1 : P.E s (sfEval P ψ₀ f) = ∑ a ∈ f.range, a • P.E (s ∩ f ⁻¹' {a}) ψ₀ := by
    simp only [sfEval, map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [← ContinuousLinearMap.comp_apply, ← P.inter hs (f.measurableSet_fiber a)]
  have hlhs : ⟪P.E s (sfEval P ψ₀ f), sfEval P ψ₀ g⟫_ℂ =
      ∑ a ∈ f.range, ∑ b ∈ g.range, ((μ₀.real (s ∩ f ⁻¹' {a} ∩ g ⁻¹' {b}) : ℝ) : ℂ) * (starRingEnd ℂ a * b) := by
    rw [h1]; unfold sfEval; rw [sum_inner]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right, pvm_inner_E P ψ₀ _ _ (hs.inter (f.measurableSet_fiber a)) (g.measurableSet_fiber b)]; ring
  have hpt (p : Momentum) : ⟪s.indicator f p, g p⟫_ℂ =
      ∑ a ∈ f.range, ∑ b ∈ g.range, (s ∩ f ⁻¹' {a} ∩ g ⁻¹' {b}).indicator (fun _ => starRingEnd ℂ a * b) p := by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp, Finset.sum_eq_single (f p) (fun a _ ha => Finset.sum_eq_zero fun b _ =>
            Set.indicator_of_notMem (fun h => ha h.1.2.symm) _) (fun h => absurd (f.mem_range_self p) h),
        Finset.sum_eq_single (g p) (fun b _ hb => Set.indicator_of_notMem (fun h => hb h.2.symm) _)
          (fun h => absurd (g.mem_range_self p) h),
        Set.indicator_of_mem (show p ∈ s ∩ f ⁻¹' {f p} ∩ g ⁻¹' {g p} from ⟨⟨hp, rfl⟩, rfl⟩)]
      simp [RCLike.inner_apply, mul_comm]
    · rw [Set.indicator_of_notMem hp, inner_zero_left]
      exact (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Set.indicator_of_notMem (fun h => hp h.1.1) _).symm
  have hint (a b : ℂ) : Integrable ((s ∩ f ⁻¹' {a} ∩ g ⁻¹' {b}).indicator fun _ => starRingEnd ℂ a * b) μ₀ :=
    (integrable_const _).indicator ((hs.inter (f.measurableSet_fiber a)).inter (g.measurableSet_fiber b))
  rw [hlhs]; simp_rw [hpt]; rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [integral_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_indicator_const _ ((hs.inter (f.measurableSet_fiber a)).inter (g.measurableSet_fiber b)), Complex.real_smul]
private lemma sfEval_inner (f g : SimpleFunc Momentum ℂ) :
    ⟪sfEval P ψ₀ f, sfEval P ψ₀ g⟫_ℂ = ∫ p, ⟪f p, g p⟫_ℂ ∂(P.spectralMeasure ψ₀) := by
  simpa [P.univ, Set.indicator_univ] using sfEval_E_inner P ψ₀ Set.univ MeasurableSet.univ f g
private lemma sfEval_int_inner (u v : SimpleFunc Momentum ℂ) :
    Integrable (fun p => ⟪u p, v p⟫_ℂ) (P.spectralMeasure ψ₀) :=
  SimpleFunc.integrable_of_isFiniteMeasure ((u.pair v).map fun z : ℂ × ℂ => ⟪z.1, z.2⟫_ℂ)
private lemma sfEval_norm_sq (f : SimpleFunc Momentum ℂ) :
    ‖sfEval P ψ₀ f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂(P.spectralMeasure ψ₀) := by
  have h := congr_arg (RCLike.re (K := ℂ)) (sfEval_inner P ψ₀ f f)
  rw [← integral_re (sfEval_int_inner P ψ₀ f f)] at h; simpa only [inner_self_eq_norm_sq] using h
private lemma sfEval_eq_of_ae_eq {f g : SimpleFunc Momentum ℂ} (h : f =ᵐ[P.spectralMeasure ψ₀] g) :
    sfEval P ψ₀ f = sfEval P ψ₀ g := by
  apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, sfEval_inner, sfEval_inner, sfEval_inner, sfEval_inner,
    integral_congr_ae (h.mono fun p hp => by rw [hp] : ∀ᵐ p ∂_, ⟪f p, g p⟫_ℂ = ⟪g p, g p⟫_ℂ),
    integral_congr_ae (h.mono fun p hp => by rw [hp] : ∀ᵐ p ∂_, ⟪f p, f p⟫_ℂ = ⟪g p, g p⟫_ℂ),
    integral_congr_ae (h.mono fun p hp => by rw [hp] : ∀ᵐ p ∂_, ⟪g p, f p⟫_ℂ = ⟪g p, g p⟫_ℂ)]; ring
private lemma sfEval_add (f g : SimpleFunc Momentum ℂ) : sfEval P ψ₀ (f + g) = sfEval P ψ₀ f + sfEval P ψ₀ g := by
  apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hint := sfEval_int_inner P ψ₀
  have hL (u : SimpleFunc Momentum ℂ) : ∫ p, ⟪(f + g) p, u p⟫_ℂ ∂(P.spectralMeasure ψ₀) =
      (∫ p, ⟪f p, u p⟫_ℂ ∂(P.spectralMeasure ψ₀)) + ∫ p, ⟪g p, u p⟫_ℂ ∂(P.spectralMeasure ψ₀) := by
    rw [← integral_add (hint f u) (hint g u)]; exact integral_congr_ae (ae_of_all _ fun p => by simp [SimpleFunc.coe_add]; ring)
  have hR (u : SimpleFunc Momentum ℂ) : ∫ p, ⟪u p, (f + g) p⟫_ℂ ∂(P.spectralMeasure ψ₀) =
      (∫ p, ⟪u p, f p⟫_ℂ ∂(P.spectralMeasure ψ₀)) + ∫ p, ⟪u p, g p⟫_ℂ ∂(P.spectralMeasure ψ₀) := by
    rw [← integral_add (hint u f) (hint u g)]; exact integral_congr_ae (ae_of_all _ fun p => by simp [SimpleFunc.coe_add]; ring)
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, sfEval_inner, hL, hR]; ring
private lemma sfEval_smul (c : ℂ) (f : SimpleFunc Momentum ℂ) : sfEval P ψ₀ (c • f) = c • sfEval P ψ₀ f := by
  apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hL (u : SimpleFunc Momentum ℂ) : ∫ p, ⟪(c • f) p, u p⟫_ℂ ∂(P.spectralMeasure ψ₀) =
      starRingEnd ℂ c * ∫ p, ⟪f p, u p⟫_ℂ ∂(P.spectralMeasure ψ₀) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p => by simp; ring)
  have hR (u : SimpleFunc Momentum ℂ) : ∫ p, ⟪u p, (c • f) p⟫_ℂ ∂(P.spectralMeasure ψ₀) =
      c * ∫ p, ⟪u p, f p⟫_ℂ ∂(P.spectralMeasure ψ₀) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p => by simp; ring)
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sfEval_inner, hL, hR]; ring
private lemma sfEval_E (s : Set Momentum) (hs : MeasurableSet s) (f : SimpleFunc Momentum ℂ) :
    P.E s (sfEval P ψ₀ f) = sfEval P ψ₀ (SimpleFunc.piecewise s hs f 0) := by
  let h := SimpleFunc.piecewise s hs f 0
  have h1 : ⟪P.E s (sfEval P ψ₀ f), P.E s (sfEval P ψ₀ f)⟫_ℂ = ⟪sfEval P ψ₀ h, sfEval P ψ₀ h⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left (P.E s), P.selfAdj hs, ← ContinuousLinearMap.comp_apply,
      P.idem hs, sfEval_E_inner P ψ₀ s hs f f, sfEval_inner]
    exact integral_congr_ae (ae_of_all _ fun p => by by_cases hp : p ∈ s <;> simp [h, SimpleFunc.piecewise_apply, Set.indicator, hp])
  have h2 : ⟪P.E s (sfEval P ψ₀ f), sfEval P ψ₀ h⟫_ℂ = ⟪sfEval P ψ₀ h, sfEval P ψ₀ h⟫_ℂ := by
    rw [sfEval_E_inner P ψ₀ s hs f h, sfEval_inner]
    exact integral_congr_ae (ae_of_all _ fun p => by by_cases hp : p ∈ s <;> simp [h, SimpleFunc.piecewise_apply, Set.indicator, hp])
  have h3 : ⟪sfEval P ψ₀ h, P.E s (sfEval P ψ₀ f)⟫_ℂ = ⟪sfEval P ψ₀ h, sfEval P ψ₀ h⟫_ℂ := by rw [← inner_conj_symm, h2, inner_conj_symm]
  apply sub_eq_zero.mp; apply (inner_self_eq_zero (𝕜 := ℂ)).mp; rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]; ring
private def simpleSubmodule (μ₀ : Measure Momentum) : Submodule ℂ (Lp ℂ 2 μ₀) where
  carrier := (Lp.simpleFunc ℂ 2 μ₀ : Set (Lp ℂ 2 μ₀))
  add_mem' := AddSubgroup.add_mem _
  zero_mem' := AddSubgroup.zero_mem _
  smul_mem' c x hx := by let : Module ℂ (Lp.simpleFunc ℂ 2 μ₀) := Lp.simpleFunc.module; exact (c • (⟨x, hx⟩ : Lp.simpleFunc ℂ 2 μ₀)).2
private lemma denseRange_simpleSubmodule (μ₀ : Measure Momentum) : DenseRange (simpleSubmodule μ₀).subtypeL := by
  have hset : Set.range (simpleSubmodule μ₀).subtypeL = (Lp.simpleFunc ℂ 2 μ₀ : Set (Lp ℂ 2 μ₀)) :=
    Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [DenseRange, hset]; exact Lp.simpleFunc.dense (by norm_num)

private def cyclicSpectralIso : Lp ℂ 2 (P.spectralMeasure ψ₀) →ₗᵢ[ℂ] H := by
  let μ₀ := P.spectralMeasure ψ₀; let S := simpleSubmodule μ₀
  let toSF : S → SimpleFunc Momentum ℂ := fun x => Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩
  let φ : S → H := fun x => sfEval P ψ₀ (toSF x)
  have hnorm (x : S) : ‖φ x‖ = ‖x‖ := by
    have hsq : ‖φ x‖ ^ 2 = ‖(x : Lp ℂ 2 μ₀)‖ ^ 2 := by
      rw [sfEval_norm_sq]
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (x : Lp ℂ 2 μ₀) (x : Lp ℂ 2 μ₀))
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
      rw [show ‖(x : Lp ℂ 2 μ₀)‖ ^ 2 = ∫ p, ‖(x : Lp ℂ 2 μ₀) p‖ ^ 2 ∂μ₀ by simpa only [inner_self_eq_norm_sq] using hi]
      exact integral_congr_ae ((Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩).mono fun p hp => by dsimp only; rw [hp])
    change ‖φ x‖ = ‖(x : Lp ℂ 2 μ₀)‖; nlinarith [norm_nonneg (φ x), norm_nonneg (x : Lp ℂ 2 μ₀)]
  let φCLM : S →L[ℂ] H := LinearMap.mkContinuous
    { toFun := φ
      map_add' := fun x y => by
        change sfEval P ψ₀ (toSF (x + y)) = sfEval P ψ₀ (toSF x) + sfEval P ψ₀ (toSF y); rw [← sfEval_add]
        refine sfEval_eq_of_ae_eq P ψ₀ ?_
        filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨(x + y).1, (x + y).2⟩, Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩,
          Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨y.1, y.2⟩, Lp.coeFn_add (x : Lp ℂ 2 μ₀) (y : Lp ℂ 2 μ₀)] with p hxy hx hy ha
        change (Lp.simpleFunc.toSimpleFunc ⟨(x + y).1, (x + y).2⟩) p = (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩) p + (Lp.simpleFunc.toSimpleFunc ⟨y.1, y.2⟩) p
        rw [hxy, hx, hy]; exact ha
      map_smul' := fun c x => by
        change sfEval P ψ₀ (toSF (c • x)) = c • sfEval P ψ₀ (toSF x); rw [← sfEval_smul]
        refine sfEval_eq_of_ae_eq P ψ₀ ?_
        filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨(c • x).1, (c • x).2⟩, Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩,
          Lp.coeFn_smul c (x : Lp ℂ 2 μ₀)] with p hcx hx hs
        change (Lp.simpleFunc.toSimpleFunc ⟨(c • x).1, (c • x).2⟩) p = c • (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩) p
        rw [hcx, hx]; exact hs }
    1 (fun x => by rw [one_mul]; exact (hnorm x).le)
  have hdense := denseRange_simpleSubmodule μ₀
  have hunif : IsUniformInducing S.subtypeL := Isometry.isUniformInducing fun _ _ => rfl
  let Φ : Lp ℂ 2 μ₀ →L[ℂ] H := φCLM.extend S.subtypeL
  have hΦ_norm (f : Lp ℂ 2 μ₀) : ‖Φ f‖ = ‖f‖ :=
    (isClosed_eq Φ.continuous.norm continuous_norm).closure_subset_iff.mpr
      (by rintro _ ⟨x, rfl⟩; change ‖(φCLM.extend S.subtypeL) (S.subtypeL x)‖ = ‖x‖; rw [φCLM.extend_eq hdense hunif x]; exact hnorm x) (hdense f)
  exact { toLinearMap := Φ.toLinearMap, norm_map' := hΦ_norm }

private lemma cyclicSpectralIso_apply_simple (x : simpleSubmodule (P.spectralMeasure ψ₀)) :
    cyclicSpectralIso P ψ₀ (x : Lp ℂ 2 (P.spectralMeasure ψ₀)) = sfEval P ψ₀ (Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩) :=
  ContinuousLinearMap.extend_eq _ (denseRange_simpleSubmodule _) (Isometry.isUniformInducing fun _ _ => rfl) x
private lemma cyclicSpectralIso_indicator {s : Set Momentum} (hs : MeasurableSet s) :
    cyclicSpectralIso P ψ₀ (indicatorConstLp 2 hs (measure_lt_top (P.spectralMeasure ψ₀) s).ne (1 : ℂ)) = P.E s ψ₀ := by
  let μ₀ := P.spectralMeasure ψ₀; let f : SimpleFunc Momentum ℂ := SimpleFunc.piecewise s hs (SimpleFunc.const _ 1) 0
  have hmem : MemLp (⇑f) 2 μ₀ := simpleFunc_memLp_two P ψ₀ f
  let x : simpleSubmodule μ₀ := ⟨(f.toLp hmem).1, (f.toLp hmem).2⟩
  have hx_coe : (x : Lp ℂ 2 μ₀) =ᵐ[μ₀] f := by change (f.toLp hmem : Lp ℂ 2 μ₀) =ᵐ[μ₀] f; rw [Lp.simpleFunc.toLp_eq_toLp]; exact hmem.coeFn_toLp
  have hx_eq : (x : Lp ℂ 2 μ₀) = indicatorConstLp 2 hs (measure_lt_top μ₀ s).ne (1 : ℂ) := Lp.ext (by
    filter_upwards [hx_coe, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := (measure_lt_top μ₀ s).ne) (c := (1 : ℂ))] with p h1 h2
    rw [h1, h2]; by_cases hp : p ∈ s <;> simp [f, SimpleFunc.piecewise_apply, Set.indicator, hp])
  rw [← hx_eq, cyclicSpectralIso_apply_simple P ψ₀ x,
    sfEval_eq_of_ae_eq P ψ₀ ((Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩).trans hx_coe), ← sfEval_E P ψ₀ s hs (SimpleFunc.const Momentum 1)]
  congr 1; simp only [sfEval, SimpleFunc.range_const, Finset.sum_singleton, one_smul]
  rw [show (SimpleFunc.const Momentum (1 : ℂ)) ⁻¹' {1} = Set.univ from by ext p; simp, P.univ]; rfl
private lemma cyclicSpectralIso_intertwines {s : Set Momentum} (hs : MeasurableSet s) (f : Lp ℂ 2 (P.spectralMeasure ψ₀)) :
    P.E s (cyclicSpectralIso P ψ₀ f) = cyclicSpectralIso P ψ₀ ((MemLp.indicator hs (Lp.memLp f)).toLp _) := by
  let μ₀ := P.spectralMeasure ψ₀
  let indOp : Lp ℂ 2 μ₀ →L[ℂ] Lp ℂ 2 μ₀ := LinearMap.mkContinuous
    { toFun := fun g => (MemLp.indicator hs (Lp.memLp g)).toLp _
      map_add' := fun g₁ g₂ => Lp.ext (by
        filter_upwards [(MemLp.indicator hs (Lp.memLp (g₁ + g₂))).coeFn_toLp, (MemLp.indicator hs (Lp.memLp g₁)).coeFn_toLp,
          (MemLp.indicator hs (Lp.memLp g₂)).coeFn_toLp, Lp.coeFn_add g₁ g₂, Lp.coeFn_add ((MemLp.indicator hs (Lp.memLp g₁)).toLp _) ((MemLp.indicator hs (Lp.memLp g₂)).toLp _)] with p h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, h1, h2]; by_cases hp : p ∈ s <;> [exact (by simp only [Set.indicator_of_mem hp]; exact ha1); simp [Set.indicator_of_notMem hp]])
      map_smul' := fun c g => Lp.ext (by
        filter_upwards [(MemLp.indicator hs (Lp.memLp (c • g))).coeFn_toLp, (MemLp.indicator hs (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_smul c g, Lp.coeFn_smul c ((MemLp.indicator hs (Lp.memLp g)).toLp _)] with p h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2]; by_cases hp : p ∈ s <;> [exact (by simp only [Set.indicator_of_mem hp]; exact hs1); simp [Set.indicator_of_notMem hp]]) }
    1 (fun g => by rw [one_mul]; change ‖(MemLp.indicator hs (Lp.memLp g)).toLp _‖ ≤ ‖g‖; rw [Lp.norm_toLp, Lp.norm_def]
                   exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne (eLpNorm_mono_ae (ae_of_all _ fun p => by by_cases hp : p ∈ s <;> simp [Set.indicator, hp])))
  refine (isClosed_eq ((P.E s).continuous.comp (cyclicSpectralIso P ψ₀).continuous)
    ((cyclicSpectralIso P ψ₀).continuous.comp indOp.continuous)).closure_subset_iff.mpr ?_ (denseRange_simpleSubmodule μ₀ f)
  rintro _ ⟨x, rfl⟩
  let sf := Lp.simpleFunc.toSimpleFunc ⟨x.1, x.2⟩; let sf' := SimpleFunc.piecewise s hs sf 0
  have hmem' : MemLp (⇑sf') 2 μ₀ := simpleFunc_memLp_two P ψ₀ sf'
  let x' : simpleSubmodule μ₀ := ⟨(sf'.toLp hmem').1, (sf'.toLp hmem').2⟩
  have hx'_coe : (x' : Lp ℂ 2 μ₀) =ᵐ[μ₀] sf' := by change (sf'.toLp hmem' : Lp ℂ 2 μ₀) =ᵐ[μ₀] sf'; rw [Lp.simpleFunc.toLp_eq_toLp]; exact hmem'.coeFn_toLp
  have hx'_eq : (x' : Lp ℂ 2 μ₀) = indOp (x : Lp ℂ 2 μ₀) := Lp.ext (by
    filter_upwards [hx'_coe, (MemLp.indicator hs (Lp.memLp (x : Lp ℂ 2 μ₀))).coeFn_toLp, Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x.1, x.2⟩] with p h1 h2 h3
    change (x' : Lp ℂ 2 μ₀) p = ((MemLp.indicator hs (Lp.memLp (x : Lp ℂ 2 μ₀))).toLp _) p
    rw [h1, h2]; by_cases hp : p ∈ s
    · simpa [sf', SimpleFunc.piecewise_apply, Set.indicator, hp] using h3
    · simp [sf', SimpleFunc.piecewise_apply, Set.indicator, hp])
  change P.E s (cyclicSpectralIso P ψ₀ (x : Lp ℂ 2 μ₀)) = cyclicSpectralIso P ψ₀ (indOp (x : Lp ℂ 2 μ₀))
  rw [← hx'_eq, cyclicSpectralIso_apply_simple P ψ₀ x, cyclicSpectralIso_apply_simple P ψ₀ x', sfEval_E P ψ₀ s hs sf]
  exact sfEval_eq_of_ae_eq P ψ₀ (hx'_coe.symm.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x'.1, x'.2⟩).symm)

/-- Canonical unitary equivalence `Lp ℂ 2 (P.spectralMeasure ψ₀) ≃ₗᵢ[ℂ] H` from a PVM-cyclic vector `ψ₀`. -/
def cyclicSpectralEquiv (hcyc : IsPVMCyclic P ψ₀) : Lp ℂ 2 (P.spectralMeasure ψ₀) ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (cyclicSpectralIso P ψ₀) (by
    have hcl : IsClosed (LinearMap.range (cyclicSpectralIso P ψ₀).toLinearMap : Set H) :=
      (cyclicSpectralIso P ψ₀).isometry.isUniformInducing.isComplete_range.isClosed
    have hspan : Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P.E s.1 ψ₀) ≤
        LinearMap.range (cyclicSpectralIso P ψ₀).toLinearMap := Submodule.span_le.mpr (by
      rintro _ ⟨⟨s, hs⟩, rfl⟩; exact ⟨indicatorConstLp 2 hs (measure_lt_top (P.spectralMeasure ψ₀) s).ne (1 : ℂ), cyclicSpectralIso_indicator P ψ₀ hs⟩)
    intro ψ; exact (LinearMap.range_eq_top.mp (eq_top_iff.mpr (hcyc ▸ hcl.closure_subset_iff.mpr hspan))) ψ)
lemma cyclicSpectralEquiv_symm_E (hcyc : IsPVMCyclic P ψ₀) {s : Set Momentum} (hs : MeasurableSet s) (ψ : H) :
    (cyclicSpectralEquiv P ψ₀ hcyc).symm (P.E s ψ) =ᵐ[P.spectralMeasure ψ₀] s.indicator ((cyclicSpectralEquiv P ψ₀ hcyc).symm ψ) := by
  set Φ := cyclicSpectralEquiv P ψ₀ hcyc
  have heq : P.E s ψ = Φ ((MemLp.indicator hs (Lp.memLp (Φ.symm ψ))).toLp _) := by
    conv_lhs => rw [← Φ.apply_symm_apply ψ]
    exact cyclicSpectralIso_intertwines P ψ₀ hs (Φ.symm ψ)
  rw [heq, Φ.symm_apply_apply]; exact (MemLp.indicator hs (Lp.memLp (Φ.symm ψ))).coeFn_toLp
end CyclicSpectral

/-! ### Section 2: Radon–Nikodym Unitary Model, Translations & `Circle`-Valued `SL(2, ℂ)` Cocycle -/
def spatialProj (p : Momentum) : Fin 3 → ℝ := fun i => p i.succ
lemma continuous_spatialProj : Continuous spatialProj := continuous_pi fun i => continuous_apply i.succ
lemma ae_eq_zero_of_forall_setIntegral_zero {μ : Measure (Fin 3 → ℝ)} {g : (Fin 3 → ℝ) → ℝ}
    (hg : Integrable g μ) (h0 : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t → ∫ q in t, g q ∂μ = 0) : g =ᵐ[μ] 0 := by
  let gm := hg.aestronglyMeasurable.mk g; have hgm_eq : g =ᵐ[μ] gm := hg.aestronglyMeasurable.ae_eq_mk
  have hgm_m : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable; have hgm_int : Integrable gm μ := hg.congr hgm_eq
  have hgm0 (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : ∫ q in t, gm q ∂μ = 0 := (setIntegral_congr_ae ht (hgm_eq.symm.mono fun q hq _ => hq)).trans (h0 t ht)
  have hmP : MeasurableSet {q : Fin 3 → ℝ | (0 : ℝ) ≤ gm q} := measurableSet_le measurable_const hgm_m
  have hmN : MeasurableSet {q : Fin 3 → ℝ | gm q ≤ (0 : ℝ)} := measurableSet_le hgm_m measurable_const
  have hP := (ae_restrict_iff' hmP).mp ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hmP fun _ h => h) hgm_int.integrableOn).mp (hgm0 _ hmP))
  have hN := (ae_restrict_iff' hmN).mp ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hmN fun _ h => neg_nonneg.mpr h) hgm_int.neg.integrableOn).mp (by rw [integral_neg, hgm0 _ hmN, neg_zero]))
  filter_upwards [hgm_eq, hP, hN] with q heq hp hn
  change g q = 0; rw [heq]; rcases le_total (0 : ℝ) (gm q) with h | h
  · exact hp h
  · exact neg_eq_zero.mp (hn h)
private lemma clm_eq_zero_of_inner_self_zero {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) (h : ∀ x : K, ⟪x, T x⟫_ℂ = 0) : T = 0 := by
  have hbil (x y : K) : ⟪x, T y⟫_ℂ = 0 := by
    have h1 := h (x + y); have h2 := h (x - y); have h3 := h (x + I • y); have h4 := h (x - I • y)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
    exact (mul_eq_zero.mp (show (4 : ℂ) * ⟪x, T y⟫_ℂ = 0 by linear_combination h1 - h2 - I * h3 + I * h4 + (-2 * ⟪y, T x⟫_ℂ + 2 * ⟪x, T y⟫_ℂ) * Complex.I_sq)).resolve_left (by norm_num)
  exact ContinuousLinearMap.ext fun y => (inner_self_eq_zero (𝕜 := ℂ)).mp (hbil (T y) y)

/-- **Generic Cyclic Orbit Unitary Model:** Transports a cyclic covariant system `(U, P)` on an
orbit with mutually absolutely continuous spectral and orbit measures to `Lp ℂ 2 μ`, preserving
the indicator PVM, the exact translation action, and yielding a measurable `Circle`-valued
`SL(2, ℂ)` cocycle `α`. -/
theorem cyclic_orbit_unitary_model
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀)
    {orbit : Set Momentum} (horb_m : MeasurableSet orbit) (horb : P.E orbit = 1)
    {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ]
    {chart : (Fin 3 → ℝ) → Momentum} (hchart : Measurable chart)
    (hinv : ∀ q, spatialProj (chart q) = q) (hright : ∀ p ∈ orbit, chart (spatialProj p) = p)
    {boost : SL2C → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hboost_mp : ∀ A, MeasurePreserving (boost A) μ μ)
    (hboost_invL : ∀ A, ∀ᵐ q ∂μ, boost A (boost A⁻¹ q) = q)
    (hboost_invR : ∀ A, ∀ᵐ q ∂μ, boost A⁻¹ (boost A q) = q)
    (hboost_mul : ∀ A B, ∀ᵐ q ∂μ, boost (A * B)⁻¹ q = boost B⁻¹ (boost A⁻¹ q))
    (hchart_cov : ∀ A, ∀ᵐ q ∂μ, chart (boost A⁻¹ q) = sl2Act A⁻¹ (chart q))
    {D : ℕ → Set (Fin 3 → ℝ)} (hDm : ∀ n, MeasurableSet (D n)) (hDd : Pairwise (Disjoint on D))
    (hDfin : ∀ n, μ (D n) < ∞) (hDae : ∀ᵐ q ∂μ, ∃ n, q ∈ D n)
    (hac_fwd : P.toMomentumPVM.spectralMeasure ψ₀ ≪ Measure.map chart μ)
    (hac_rev : Measure.map chart μ ≪ P.toMomentumPVM.spectralMeasure ψ₀) :
    ∃ (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (U' : PoincareCover →* (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ))
      (α : SL2C → (Fin 3 → ℝ) → Circle),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := ℂ) μ (chart ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[μ] fun q => Complex.exp (I * (minkDot a (chart q) : ℂ)) * φ q) ∧
      (∀ A, Measurable fun q => (α A q : ℂ)) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[μ] fun q => (α A q : ℂ) * φ (boost A⁻¹ q)) ∧
      (∀ A B, ∀ᵐ q ∂μ, α (A * B) q = α A q * α B (boost A⁻¹ q)) := by
  let μ₀ := P.toMomentumPVM.spectralMeasure ψ₀; let ν₀ : Measure (Fin 3 → ℝ) := Measure.map spatialProj μ₀
  have : IsFiniteMeasure ν₀ := Measure.isFiniteMeasure_map μ₀ spatialProj
  have hmp_proj : MeasurePreserving spatialProj μ₀ ν₀ := ⟨continuous_spatialProj.measurable, rfl⟩
  have horb_ae : ∀ᵐ p ∂μ₀, p ∈ orbit := by
    rw [ae_iff]; change μ₀ orbitᶜ = 0; rw [P.toMomentumPVM.spectralMeasure_apply ψ₀ horb_m.compl, pvm_compl P horb_m, horb, sub_self]; simp
  have hmp_chart : MeasurePreserving chart ν₀ μ₀ := ⟨hchart, Measure.ext fun s hs => by
    rw [Measure.map_apply hchart hs, Measure.map_apply continuous_spatialProj.measurable (hchart hs)]
    exact measure_congr (horb_ae.mono fun p hp => propext (by
      change p ∈ spatialProj ⁻¹' (chart ⁻¹' s) ↔ p ∈ s; simp only [Set.mem_preimage, hright p hp]))⟩
  let Ψ₁ : Lp ℂ 2 ν₀ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₀ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj).toLinearMap
        (Lp.compMeasurePreservingₗᵢ ℂ chart hmp_chart).toLinearMap
        (LinearMap.ext fun g => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ chart hmp_chart g) hmp_proj,
            hmp_proj.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hmp_chart), horb_ae] with p h1 h2 hp
          simp only [Function.comp_apply] at h2
          change (Lp.compMeasurePreserving spatialProj hmp_proj (Lp.compMeasurePreservingₗᵢ ℂ chart hmp_chart g)) p = g p
          rw [h1, Function.comp_apply]; change (Lp.compMeasurePreserving chart hmp_chart g) (spatialProj p) = g p; rw [h2, hright p hp]))
        (LinearMap.ext fun f => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj f) hmp_chart,
            hmp_chart.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp_proj)] with q h1 h2
          simp only [Function.comp_apply] at h2
          change (Lp.compMeasurePreserving chart hmp_chart (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj f)) q = f q
          rw [h1, Function.comp_apply]; change (Lp.compMeasurePreserving spatialProj hmp_proj f) (chart q) = f q; rw [h2, hinv q]))
      norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj).norm_map }
  have hν_ac_μ : ν₀ ≪ μ := fun t ht0 => by
    obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null ht0; refine measure_mono_null hTsub ?_
    rw [Measure.map_apply continuous_spatialProj.measurable hTm]; refine hac_fwd ?_
    rw [Measure.map_apply hchart (continuous_spatialProj.measurable hTm)]
    simpa only [show chart ⁻¹' (spatialProj ⁻¹' T) = T from Set.ext fun q => by simp [hinv q]] using hT0
  have hμ_ac_ν : μ ≪ ν₀ := fun t ht0 => by
    obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null ht0; refine measure_mono_null hTsub ?_
    rw [Measure.map_apply continuous_spatialProj.measurable hTm] at hT0
    have h0 := hac_rev hT0; rw [Measure.map_apply hchart (continuous_spatialProj.measurable hTm)] at h0
    simpa only [show chart ⁻¹' (spatialProj ⁻¹' T) = T from Set.ext fun q => by simp [hinv q]] using h0
  let ρ : (Fin 3 → ℝ) → ℝ≥0∞ := ν₀.rnDeriv μ
  have hν_eq : μ.withDensity ρ = ν₀ := by
    have hdec := Measure.haveLebesgueDecomposition_add ν₀ μ; rw [(Measure.singularPart_eq_zero ν₀ μ).mpr hν_ac_μ, zero_add] at hdec; exact hdec.symm
  have hρ_m : Measurable ρ := Measure.measurable_rnDeriv ν₀ μ
  have hρ_pos : ∀ᵐ q ∂μ, ρ q ≠ 0 := by
    rw [ae_iff]; let Z := {q : Fin 3 → ℝ | ρ q = 0}; have hZm : MeasurableSet Z := hρ_m (measurableSet_singleton 0)
    refine hμ_ac_ν ?_; rw [show {a | ¬ρ a ≠ 0} = Z from by ext q; simp [Z], ← hν_eq, withDensity_apply _ hZm]
    exact (setLIntegral_congr_fun hZm (fun _ hq => hq)).trans lintegral_zero
  let r : (Fin 3 → ℝ) → ℝ := fun q => Real.sqrt (ρ q).toReal
  have hr_m : Measurable r := Real.continuous_sqrt.measurable.comp (ENNReal.measurable_toReal.comp hρ_m)
  have hr_pos_μ : ∀ᵐ q ∂μ, 0 < r q ∧ ENNReal.ofReal (r q ^ 2) = ρ q := by
    filter_upwards [Measure.rnDeriv_lt_top ν₀ μ, hρ_pos] with q hlt hpos
    have htr : 0 < (ρ q).toReal := ENNReal.toReal_pos hpos hlt.ne
    exact ⟨Real.sqrt_pos.mpr htr, by rw [Real.sq_sqrt htr.le, ENNReal.ofReal_toReal hlt.ne]⟩
  have hnorm_fwd (f : Lp ℂ 2 ν₀) : eLpNorm (fun q => (r q : ℂ) * f q) 2 μ = eLpNorm f 2 ν₀ := by
    let fn : (Fin 3 → ℝ) → ℂ := f; change eLpNorm (fun q => (r q : ℂ) * fn q) 2 μ = eLpNorm fn 2 ν₀
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    congr 1; rw [← hν_eq, lintegral_withDensity_eq_lintegral_mul₀ hρ_m.aemeasurable
      (((Lp.aestronglyMeasurable f).enorm.pow_const 2).mono_ac hμ_ac_ν : AEMeasurable (fun q => ‖fn q‖ₑ ^ (2 : ℝ)) μ)]
    refine lintegral_congr_ae (hr_pos_μ.mono fun q ⟨hrp, hsq⟩ => ?_)
    simp only [Pi.mul_apply, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ENNReal.rpow_two]
    rw [show ‖(r q : ℂ)‖ₑ ^ 2 = ρ q by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hrp.le, ← ENNReal.ofReal_pow hrp.le, hsq]]
  have hmem_fwd (f : Lp ℂ 2 ν₀) : MemLp (fun q => (r q : ℂ) * f q) 2 μ :=
    ⟨(Complex.continuous_ofReal.measurable.comp hr_m).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).mono_ac hμ_ac_ν), by rw [hnorm_fwd f]; exact Lp.eLpNorm_lt_top f⟩
  have hnorm_inv (g : Lp ℂ 2 μ) : eLpNorm (fun q => (((r q)⁻¹ : ℝ) : ℂ) * g q) 2 ν₀ = eLpNorm g 2 μ := by
    let gn : (Fin 3 → ℝ) → ℂ := g; change eLpNorm (fun q => (((r q)⁻¹ : ℝ) : ℂ) * gn q) 2 ν₀ = eLpNorm gn 2 μ
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    congr 1; rw [← hν_eq]
    have hgm : AEMeasurable (fun q => ‖(((r q)⁻¹ : ℝ) : ℂ) * gn q‖ₑ ^ (2 : ℝ)) μ :=
      ((Complex.continuous_ofReal.measurable.comp hr_m.inv).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).enorm.pow_const 2
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_m.aemeasurable hgm]
    refine lintegral_congr_ae (hr_pos_μ.mono fun q ⟨hrp, hsq⟩ => ?_)
    simp only [Pi.mul_apply, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ENNReal.rpow_two]
    have h1 : ρ q * ‖(((r q)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = 1 := by
      rw [← hsq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),
        ← ENNReal.ofReal_pow (inv_nonneg.mpr hrp.le), ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hrp.ne'), ENNReal.ofReal_one]
    rw [← mul_assoc, h1, one_mul]
  have hmem_inv (g : Lp ℂ 2 μ) : MemLp (fun q => (((r q)⁻¹ : ℝ) : ℂ) * g q) 2 ν₀ :=
    ⟨(Complex.continuous_ofReal.measurable.comp hr_m.inv).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable g).mono_ac hν_ac_μ), by rw [hnorm_inv g]; exact Lp.eLpNorm_lt_top g⟩
  let Ψ₂ : Lp ℂ 2 ν₀ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearEquiv :=
        { toFun := fun f => (hmem_fwd f).toLp _, invFun := fun g => (hmem_inv g).toLp _
          map_add' := fun f₁ f₂ => Lp.ext (by
            filter_upwards [(hmem_fwd (f₁ + f₂)).coeFn_toLp, (hmem_fwd f₁).coeFn_toLp, (hmem_fwd f₂).coeFn_toLp,
              hμ_ac_ν.ae_eq (Lp.coeFn_add f₁ f₂), Lp.coeFn_add ((hmem_fwd f₁).toLp _) ((hmem_fwd f₂).toLp _)] with q h12 h1 h2 ha1 ha2
            rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, mul_add])
          map_smul' := fun c f => Lp.ext (by
            filter_upwards [(hmem_fwd (c • f)).coeFn_toLp, (hmem_fwd f).coeFn_toLp, hμ_ac_ν.ae_eq (Lp.coeFn_smul c f),
              Lp.coeFn_smul c ((hmem_fwd f).toLp _)] with q h1 h2 hs1 hs2
            rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply]; simp only [smul_eq_mul]; ring)
          left_inv := fun f => Lp.ext (by
            filter_upwards [(hmem_inv ((hmem_fwd f).toLp _)).coeFn_toLp, hν_ac_μ.ae_eq (hmem_fwd f).coeFn_toLp, hν_ac_μ.ae_le hr_pos_μ] with q h1 h2 ⟨hrp, _⟩
            rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hrp.ne', Complex.ofReal_one, one_mul])
          right_inv := fun g => Lp.ext (by
            filter_upwards [(hmem_fwd ((hmem_inv g).toLp _)).coeFn_toLp, hμ_ac_ν.ae_eq (hmem_inv g).coeFn_toLp, hr_pos_μ] with q h1 h2 ⟨hrp, _⟩
            rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrp.ne', Complex.ofReal_one, one_mul]) }
      norm_map' := fun f => by change ‖(hmem_fwd f).toLp _‖ = ‖f‖; rw [Lp.norm_toLp, Lp.norm_def, hnorm_fwd f] }
  let W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ := (cyclicSpectralEquiv P.toMomentumPVM ψ₀ hcyc).symm.trans (Ψ₁.symm.trans Ψ₂)
  let U' : PoincareCover →* (Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) :=
    { toFun := fun g => W.toLinearIsometry.comp ((U g).comp W.symm.toLinearIsometry)
      map_one' := LinearIsometry.ext fun φ => by simp [W.apply_symm_apply]
      map_mul' := fun g₁ g₂ => LinearIsometry.ext fun φ => by simp [map_mul, W.symm_apply_apply] }
  have hW_U (g : PoincareCover) (ψ : H) : W (U g ψ) = U' g (W ψ) := by simp [U', W.symm_apply_apply]
  have hW_P (s : Set Momentum) (hs : MeasurableSet s) :
      W.toLinearIsometry.toContinuousLinearMap ∘L P.E s = indMulOp (E := ℂ) μ (chart ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun ψ => Lp.ext (by
      let Φ := cyclicSpectralEquiv P.toMomentumPVM ψ₀ hcyc
      have h2 := hmp_chart.quasiMeasurePreserving.ae_eq_comp (cyclicSpectralEquiv_symm_E P.toMomentumPVM ψ₀ hcyc hs ψ)
      filter_upwards [(hmem_fwd (Ψ₁.symm (Φ.symm (P.E s ψ)))).coeFn_toLp, indMulOp_coeFn (E := ℂ) (hchart hs) (W ψ),
        (hmem_fwd (Ψ₁.symm (Φ.symm ψ))).coeFn_toLp, hμ_ac_ν.ae_eq (Lp.coeFn_compMeasurePreserving (Φ.symm (P.E s ψ)) hmp_chart),
        hμ_ac_ν.ae_eq (Lp.coeFn_compMeasurePreserving (Φ.symm ψ) hmp_chart), hμ_ac_ν.ae_le h2] with q ha hb hc hd he hf
      change ((hmem_fwd (Ψ₁.symm (Φ.symm (P.E s ψ)))).toLp _) q = (indMulOp (E := ℂ) μ (chart ⁻¹' s) (W ψ)) q
      simp only [Function.comp_apply] at hf; rw [ha, hb]
      have hc' : (W ψ) q = (r q : ℂ) * (Ψ₁.symm (Φ.symm ψ)) q := hc
      have hd' : (Ψ₁.symm (Φ.symm (P.E s ψ))) q = (Φ.symm (P.E s ψ)) (chart q) := hd
      have he' : (Ψ₁.symm (Φ.symm ψ)) q = (Φ.symm ψ) (chart q) := he
      rw [hd', hf]; by_cases hq : q ∈ chart ⁻¹' s
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show chart q ∈ s from hq), hc', he']
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (show chart q ∉ s from hq), mul_zero])
  have hU'_trans (a : Momentum) (φ : Lp ℂ 2 μ) :
      U' (poincareTrans a) φ =ᵐ[μ] fun q => Complex.exp (I * (minkDot a (chart q) : ℂ)) * φ q := by
    let e_a : (Fin 3 → ℝ) → ℂ := fun q => Complex.exp (I * (minkDot a (chart q) : ℂ))
    have he_m : Measurable e_a := Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (((((measurable_const.mul ((measurable_pi_apply 0).comp hchart)).sub (measurable_const.mul ((measurable_pi_apply 1).comp hchart))).sub
        (measurable_const.mul ((measurable_pi_apply 2).comp hchart))).sub (measurable_const.mul ((measurable_pi_apply 3).comp hchart))))))
    have he_norm (q : Fin 3 → ℝ) : ‖e_a q‖ = 1 := by simp only [e_a, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hmem_e (χ : Lp ℂ 2 μ) : MemLp (fun q => e_a q * χ q) 2 μ :=
      ⟨he_m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable χ),
       by rw [eLpNorm_congr_norm_ae (g := χ) (ae_of_all _ fun q => by rw [norm_mul, he_norm, one_mul])]; exact Lp.eLpNorm_lt_top χ⟩
    let Ta : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := LinearMap.mkContinuous
      { toFun := fun χ => (hmem_e χ).toLp _
        map_add' := fun χ₁ χ₂ => Lp.ext (by
          filter_upwards [(hmem_e (χ₁ + χ₂)).coeFn_toLp, (hmem_e χ₁).coeFn_toLp, (hmem_e χ₂).coeFn_toLp,
            Lp.coeFn_add χ₁ χ₂, Lp.coeFn_add ((hmem_e χ₁).toLp _) ((hmem_e χ₂).toLp _)] with q h12 h1 h2 ha1 ha2
          rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, mul_add])
        map_smul' := fun c χ => Lp.ext (by
          filter_upwards [(hmem_e (c • χ)).coeFn_toLp, (hmem_e χ).coeFn_toLp, Lp.coeFn_smul c χ, Lp.coeFn_smul c ((hmem_e χ).toLp _)] with q h1 h2 hs1 hs2
          rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply]; simp only [smul_eq_mul]; ring) }
      1 (fun χ => by rw [one_mul]; change ‖(hmem_e χ).toLp _‖ ≤ ‖χ‖; rw [Lp.norm_toLp, Lp.norm_def,
          eLpNorm_congr_norm_ae (g := χ) (ae_of_all _ fun q => by rw [norm_mul, he_norm, one_mul])])
    have hEq_op : (U' (poincareTrans a)).toContinuousLinearMap = Ta := sub_eq_zero.mp (clm_eq_zero_of_inner_self_zero _ fun χ => by
      rw [_root_.sub_apply, inner_sub_right, sub_eq_zero]; let ψ := W.symm χ
      have hLHS : ⟪χ, U' (poincareTrans a) χ⟫_ℂ = ⟪ψ, U (poincareTrans a) ψ⟫_ℂ := by
        change ⟪χ, W (U (poincareTrans a) ψ)⟫_ℂ = _; rw [← W.inner_map_map ψ (U (poincareTrans a) ψ), W.apply_symm_apply]
      let χm : (Fin 3 → ℝ) → ℂ := (Lp.aestronglyMeasurable χ).mk χ; have hχm_eq : χ =ᵐ[μ] χm := (Lp.aestronglyMeasurable χ).ae_eq_mk
      let σ : (Fin 3 → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (‖χm q‖ ^ 2)
      have hσ_m : Measurable σ := (((Lp.aestronglyMeasurable χ).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
      have hint_χ : Integrable (fun q => ‖χm q‖ ^ 2) μ :=
        (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) χ χ).re : Integrable (fun q => ‖χ q‖ ^ 2) μ).congr (hχm_eq.mono fun q hq => by dsimp only; rw [hq])
      have hspec : P.toMomentumPVM.spectralMeasure ψ = Measure.map chart (μ.withDensity σ) := Measure.ext fun s hs => by
        rw [P.toMomentumPVM.spectralMeasure_apply ψ hs, Measure.map_apply hchart hs, withDensity_apply _ (hchart hs),
          ← ofReal_integral_eq_lintegral_ofReal hint_χ.integrableOn (ae_of_all _ fun _ => sq_nonneg _), ← integral_indicator (hchart hs)]
        congr 1; have hWnorm : ‖P.E s ψ‖ = ‖indMulOp (E := ℂ) μ (chart ⁻¹' s) χ‖ := by
          have h : W (P.E s ψ) = indMulOp (E := ℂ) μ (chart ⁻¹' s) (W ψ) := congr_arg (fun L : H →L[ℂ] Lp ℂ 2 μ => L ψ) (hW_P s hs)
          rw [W.apply_symm_apply χ] at h; rw [← W.norm_map (P.E s ψ), h]
        rw [hWnorm]; let φs := indMulOp (E := ℂ) μ (chart ⁻¹' s) χ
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
      change ((ENNReal.ofReal (‖χm q‖ ^ 2)).toReal : ℝ) • Complex.exp (I * (minkDot a (chart q) : ℂ)) = ⟪χ q, ((hmem_e χ).toLp _) q⟫_ℂ
      rw [h1, RCLike.inner_apply, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← h2,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp only [e_a]; ring)
    exact (congr_arg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => L φ) hEq_op) ▸ (hmem_e φ).coeFn_toLp
  have hcoc_exists : ∀ A : SL2C, ∃ cA : (Fin 3 → ℝ) → Circle, Measurable (fun q => (cA q : ℂ)) ∧
      ∀ φ : Lp ℂ 2 μ, U' (poincareRot A) φ =ᵐ[μ] fun q => (cA q : ℂ) * φ (boost A⁻¹ q) := fun A => by
    let C_A : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A)
    let M_A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (U' (poincareRot A)).toContinuousLinearMap ∘L C_A.toContinuousLinearMap
    have hM_comm (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : M_A ∘L indMulOp (E := ℂ) μ t = indMulOp (E := ℂ) μ t ∘L M_A := by
      let s := spatialProj ⁻¹' t; have hs : MeasurableSet s := continuous_spatialProj.measurable ht
      have hpre : chart ⁻¹' s = t := Set.ext fun q => by simp [s, hinv q]
      have hcov_U' : (U' (poincareRot A)).toContinuousLinearMap ∘L indMulOp (E := ℂ) μ (chart ⁻¹' (sl2Act A⁻¹ '' s)) =
          indMulOp (E := ℂ) μ t ∘L (U' (poincareRot A)).toContinuousLinearMap := ContinuousLinearMap.ext fun φ => by
        have hss : sl2Act A '' (sl2Act A⁻¹ '' s) = s := by rw [← Set.image_comp]; ext p; simp [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
        have hA_inv : U' (poincareRot A⁻¹) (U' (poincareRot A) φ) = φ := by
          have h1' : poincareRot A⁻¹ * poincareRot A = 1 := PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero])
          simpa using congr_arg (fun L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ => L φ) (by rw [← map_mul, h1', map_one] : U' (poincareRot A⁻¹) * U' (poincareRot A) = 1)
        have hleft (χ : Lp ℂ 2 μ) : U' (poincareRot A) (indMulOp (E := ℂ) μ (chart ⁻¹' (sl2Act A⁻¹ '' s)) (U' (poincareRot A⁻¹) χ)) = indMulOp (E := ℂ) μ t χ := by
          have hP' := congr_arg (fun L : H →L[ℂ] H => W (L (W.symm χ))) (P.covariant A (measurableSet_sl2Act_image A⁻¹ hs))
          rw [hss] at hP'
          have h1' : W (P.E (sl2Act A⁻¹ '' s) (U (poincareRot A⁻¹) (W.symm χ))) = indMulOp (E := ℂ) μ (chart ⁻¹' (sl2Act A⁻¹ '' s)) (W (U (poincareRot A⁻¹) (W.symm χ))) :=
            congr_arg (fun L : H →L[ℂ] Lp ℂ 2 μ => L (U (poincareRot A⁻¹) (W.symm χ))) (hW_P _ (measurableSet_sl2Act_image A⁻¹ hs))
          have h2' : W (P.E s (W.symm χ)) = indMulOp (E := ℂ) μ t (W (W.symm χ)) := by
            have := congr_arg (fun L : H →L[ℂ] Lp ℂ 2 μ => L (W.symm χ)) (hW_P s hs); simpa [hpre] using this
          rw [W.apply_symm_apply χ] at h2'; rw [← h2', ← hP']
          change W (U (poincareRot A) (W.symm (indMulOp (E := ℂ) μ _ (W (U (poincareRot A⁻¹) (W.symm χ)))))) = _; rw [← h1', W.symm_apply_apply]; rfl
        simpa [hA_inv] using hleft (U' (poincareRot A) φ)
      have hC_comm : C_A.toContinuousLinearMap ∘L indMulOp (E := ℂ) μ t =
          indMulOp (E := ℂ) μ (chart ⁻¹' (sl2Act A⁻¹ '' s)) ∘L C_A.toContinuousLinearMap := ContinuousLinearMap.ext fun φ => Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (indMulOp (E := ℂ) μ t φ) (hboost_mp A),
          (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (indMulOp_coeFn ht φ),
          indMulOp_coeFn (hchart (measurableSet_sl2Act_image A⁻¹ hs)) (C_A φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A),
          (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (hchart_cov A), hboost_invR A] with q h1 h2 h3 h4 hcov hinvR
        simp only [Function.comp_apply] at h2 hcov
        change (Lp.compMeasurePreserving (boost A) (hboost_mp A) (indMulOp (E := ℂ) μ t φ)) q = (indMulOp (E := ℂ) μ (chart ⁻¹' (sl2Act A⁻¹ '' s)) (C_A φ)) q
        rw [h1, Function.comp_apply, h2, h3]; have h4' : (C_A φ) q = φ (boost A q) := h4
        have hmem : boost A q ∈ t ↔ q ∈ chart ⁻¹' (sl2Act A⁻¹ '' s) := by
          rw [Set.mem_preimage, sl2Act_image_eq_preimage, inv_inv, Set.mem_preimage]
          have hqA : sl2Act A (chart q) = chart (boost A q) := by
            have := congr_arg (sl2Act A) hcov; rw [hinvR, ← sl2Act_mul, mul_inv_cancel, sl2Act_one] at this; exact this
          rw [hqA]; simp [s, hinv]
        by_cases hq : q ∈ chart ⁻¹' (sl2Act A⁻¹ '' s)
        · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hmem.mpr hq), h4']
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hmem.mp hq)])
      rw [ContinuousLinearMap.comp_assoc, hC_comm, ← ContinuousLinearMap.comp_assoc, hcov_U', ContinuousLinearMap.comp_assoc]
    obtain ⟨F, hF_sm, hMF⟩ := intertwiner_eq_pointwise_of_comm_indMul hDm hDd hDfin hDae M_A hM_comm
    let c : (Fin 3 → ℝ) → ℂ := fun q => F q 1
    have hc_m : Measurable c := ((ContinuousLinearMap.apply ℂ ℂ 1).continuous.comp_stronglyMeasurable hF_sm).measurable
    have hMF_mul (φ : Lp ℂ 2 μ) : M_A φ =ᵐ[μ] fun q => c q * φ q :=
      (hMF φ).mono fun q hq => by rw [hq]; simpa [c, smul_eq_mul, mul_comm] using map_smul (F q) (φ q) (1 : ℂ)
    have hnorm1 : ∀ᵐ q ∂μ, ‖c q‖ = 1 := by
      have hpiece (n : ℕ) : ∀ᵐ q ∂μ, q ∈ D n → ‖c q‖ = 1 := by
        let ψn := indicatorConstLp 2 (hDm n) (hDfin n).ne (1 : ℂ)
        have hint_c : Integrable (fun q => (D n).indicator (fun q => ‖c q‖ ^ 2) q) μ :=
          (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) (M_A ψn) (M_A ψn)).re :
            Integrable (fun q => ‖(M_A ψn) q‖ ^ 2) μ).congr (by
            filter_upwards [hMF_mul ψn, indicatorConstLp_coeFn (p := 2) (hs := hDm n) (hμs := (hDfin n).ne) (c := (1 : ℂ))] with q h1 h2
            rw [h1, h2]; by_cases hq : q ∈ D n <;> simp [Set.indicator, hq])
        have hint_sub : Integrable ((D n).indicator fun q => ‖c q‖ ^ 2 - 1) μ := by
          have h1 : (D n).indicator (fun q => ‖c q‖ ^ 2 - 1) = fun q => (D n).indicator (fun q => ‖c q‖ ^ 2) q - (D n).indicator (fun _ => (1 : ℝ)) q :=
            funext fun q => by by_cases hq : q ∈ D n <;> simp [Set.indicator, hq]
          rw [h1]; exact hint_c.sub ((integrable_indicator_iff (hDm n)).mpr (integrableOn_const (hDfin n).ne))
        have hzero_t (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : ∫ q in t, (D n).indicator (fun q => ‖c q‖ ^ 2 - 1) q ∂μ = 0 := by
          let E := t ∩ D n; have hEm : MeasurableSet E := ht.inter (hDm n)
          have hEfin : μ E < ∞ := (measure_mono Set.inter_subset_right).trans_lt (hDfin n)
          let ψE := indicatorConstLp 2 hEm hEfin.ne (1 : ℂ)
          have hiso : ‖M_A ψE‖ ^ 2 = ‖ψE‖ ^ 2 := by change ‖U' (poincareRot A) (C_A ψE)‖ ^ 2 = ‖ψE‖ ^ 2; rw [(U' (poincareRot A)).norm_map, C_A.norm_map]
          have hL : ‖M_A ψE‖ ^ 2 = ∫ q in E, ‖c q‖ ^ 2 ∂μ := by
            have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (M_A ψE) (M_A ψE))
            rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
            rw [show ‖M_A ψE‖ ^ 2 = ∫ q, ‖(M_A ψE) q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi, ← integral_indicator hEm]
            refine integral_congr_ae ?_; filter_upwards [hMF_mul ψE, indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := (1 : ℂ))] with q h1 h2
            rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
          have hR : ‖ψE‖ ^ 2 = ∫ q in E, (1 : ℝ) ∂μ := by
            have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) ψE ψE); rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
            rw [show ‖ψE‖ ^ 2 = ∫ q, ‖ψE q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi, ← integral_indicator hEm]
            refine integral_congr_ae ?_; filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := (1 : ℂ))] with q h1
            rw [h1]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
          have hte : t.indicator ((D n).indicator fun q => ‖c q‖ ^ 2 - 1) = E.indicator (fun q => ‖c q‖ ^ 2 - 1) :=
            funext fun q => by by_cases h1 : q ∈ t <;> by_cases h2 : q ∈ D n <;> simp [E, Set.indicator, h1, h2]
          rw [← integral_indicator ht, hte, integral_indicator hEm,
            integral_sub (((integrable_indicator_iff (hDm n)).mp hint_c).mono_set Set.inter_subset_right) (integrableOn_const hEfin.ne), ← hL, ← hR, hiso, sub_self]
        exact (ae_eq_zero_of_forall_setIntegral_zero hint_sub hzero_t).mono fun q hq hqn => by
          have hq' : ‖c q‖ ^ 2 - 1 = 0 := by simpa [Set.indicator_of_mem hqn] using hq
          nlinarith [norm_nonneg (c q)]
      filter_upwards [hDae, ae_all_iff.mpr hpiece] with q ⟨n, hqn⟩ hall; exact hall n hqn
    let cA : (Fin 3 → ℝ) → Circle := fun q => if h : ‖c q‖ = 1 then ⟨c q, mem_sphere_zero_iff_norm.mpr h⟩ else 1
    refine ⟨cA, ?_, fun φ => ?_⟩
    · have heq : (fun q => (cA q : ℂ)) = ({q | ‖c q‖ = 1}).piecewise c (fun _ => 1) :=
        funext fun q => by by_cases h : ‖c q‖ = 1 <;> simp [cA, Set.piecewise, h]
      rw [heq]; exact Measurable.piecewise (hc_m.norm (measurableSet_singleton 1)) hc_m measurable_const
    · let C_inv : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (boost A⁻¹) (hboost_mp A⁻¹)
      have hCC : C_A (C_inv φ) = φ := Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (C_inv φ) (hboost_mp A),
          (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ (hboost_mp A⁻¹)), hboost_invR A] with q h1 h2 hinvR
        simp only [Function.comp_apply] at h2
        change (Lp.compMeasurePreserving (boost A) (hboost_mp A) (C_inv φ)) q = φ q
        rw [h1, Function.comp_apply]; change (Lp.compMeasurePreserving (boost A⁻¹) (hboost_mp A⁻¹) φ) (boost A q) = φ q; rw [h2, hinvR])
      rw [show U' (poincareRot A) φ = M_A (C_inv φ) from by change U' (poincareRot A) φ = U' (poincareRot A) (C_A (C_inv φ)); rw [hCC]]
      filter_upwards [hMF_mul (C_inv φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A⁻¹), hnorm1] with q h1 h2 h3
      have h2' : (C_inv φ) q = φ (boost A⁻¹ q) := h2
      rw [h1, h2']; simp [cA, h3]
  choose α hα_m hα_act using hcoc_exists
  have hα_coc (A B : SL2C) : ∀ᵐ q ∂μ, α (A * B) q = α A q * α B (boost A⁻¹ q) := by
    have hpiece (n : ℕ) : ∀ᵐ q ∂μ, q ∈ D n → α (A * B) q = α A q * α B (boost A⁻¹ q) := by
      let ψn : Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (boost (A * B)) (hboost_mp (A * B)) (indicatorConstLp 2 (hDm n) (hDfin n).ne (1 : ℂ))
      have hEq : U' (poincareRot (A * B)) ψn = U' (poincareRot A) (U' (poincareRot B) ψn) := by
        rw [show poincareRot (A * B) = poincareRot A * poincareRot B from PoincareCover.ext rfl (by change 0 = 0 + sl2Act A 0; rw [sl2Act_zero, add_zero]), map_mul]; rfl
      filter_upwards [hα_act (A * B) ψn, hα_act A (U' (poincareRot B) ψn), (hboost_mp A⁻¹).quasiMeasurePreserving.ae_eq_comp (hα_act B ψn),
        (hboost_mp (A * B)⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 (hDm n) (hDfin n).ne (1 : ℂ)) (hboost_mp (A * B))),
        (hboost_mp (A * B)⁻¹).quasiMeasurePreserving.ae_eq_comp ((hboost_mp (A * B)).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hDm n) (hμs := (hDfin n).ne) (c := (1 : ℂ)))),
        hboost_invL (A * B), hboost_mul A B] with q h1 h2 h3 h4 h5 hinvL hmul hqn
      simp only [Function.comp_apply] at h3 h4 h5
      have hψ_val : ψn (boost (A * B)⁻¹ q) = 1 := by
        have h4' : ψn (boost (A * B)⁻¹ q) = (indicatorConstLp 2 (hDm n) (hDfin n).ne (1 : ℂ)) (boost (A * B) (boost (A * B)⁻¹ q)) := h4
        rw [h4', h5, hinvL, Set.indicator_of_mem hqn]
      have h12 : (α (A * B) q : ℂ) * ψn (boost (A * B)⁻¹ q) = (α A q : ℂ) * ((α B (boost A⁻¹ q) : ℂ) * ψn (boost B⁻¹ (boost A⁻¹ q))) := by
        rw [← h1, ← h3, ← h2, hEq]
      rw [← hmul, hψ_val, mul_one, mul_one] at h12; exact Subtype.ext (by simpa [Submonoid.coe_mul] using h12)
    filter_upwards [hDae, ae_all_iff.mpr hpiece] with q ⟨n, hqn⟩ hall; exact hall n hqn
  exact ⟨W, U', α, hW_U, hW_P, hU'_trans, hα_m, hα_act, hα_coc⟩

end
end EverythingIsALie.Spacetime.Wigner