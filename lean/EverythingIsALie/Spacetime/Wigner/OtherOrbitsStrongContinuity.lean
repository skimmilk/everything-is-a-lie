/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.L2StrongContinuity
import EverythingIsALie.Spacetime.Wigner.ZeroOrbit
import EverythingIsALie.Spacetime.Wigner.TachyonicOrbit
import EverythingIsALie.Spacetime.Wigner.ContinuousSpinL2

/-!
# Full Strong Continuity for Zero-Momentum, Tachyonic, and Continuous-Spin Wigner `L²` Reps

1. **Shared Strong-Continuity Criterion (`poincare_strongly_continuous_of_dense_at_one`):**
   Any unitary representation of `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}` that is strongly continuous
   at `1` on a dense subset of its Hilbert space is strongly continuous everywhere on `PoincareCover`.
2. **Zero-Momentum `SL(2, ℂ)` Principal Series (`wignerZeroPrincipalSeriesRep_strongly_continuous`):**
   Density of `C_c(ℂ, ℂ)` in `L²(ℂ, volume)`, uniform control of the Möbius denominator away from
   its pole for `A` near `1`, and dominated convergence.
3. **Tachyonic Hyperboloid (`wignerTachyonicL2Rep_strongly_continuous`):**
   Density of compactly supported continuous functions supported strictly inside `Bool × tachyonExt μ`,
   compact sheet-preserving control of `boostTachyon μ A⁻¹` near `A = 1`, and dominated convergence.
4. **Massless Continuous-Spin (`wignerContinuousSpinL2Rep_strongly_continuous`):**
   Joint continuity of the spatial `ISO(2)` Wigner cocycle on `nullWignerOpen`, density of
   `C_c(ℝ³, ContinuousSpinFiber)` in `WignerContinuousSpinL2`, and dominated convergence.
5. **Master Theorem:** Bundles full `PoincareCover` strong continuity for all remaining Wigner `L²` families.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Shared Strong-Continuity Criterion & Helpers -/

private lemma l2_norm_sq_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (δ : Lp E 2 μ) : ‖δ‖ ^ 2 = ∫ x, ‖δ x‖ ^ 2 ∂μ := by
  have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simpa only [inner_self_eq_norm_sq] using hi

/-- **Shared Strong-Continuity Criterion:** A unitary homomorphism `U : PoincareCover →* (H →ₗᵢ[ℂ] H)`
that is strongly continuous at `1 ∈ PoincareCover` on a dense subset `D ⊆ H` is strongly continuous
everywhere on `PoincareCover` for every vector `ψ : H`. -/
theorem poincare_strongly_continuous_of_dense_at_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) {D : Set H} (hD : Dense D)
    (hcontD : ∀ ψ ∈ D, Filter.Tendsto (fun g : PoincareCover => U g ψ) (nhds 1) (nhds ψ)) :
    ∀ ψ : H, Continuous fun g : PoincareCover => U g ψ := by
  have h1 (χ : H) : Filter.Tendsto (fun g : PoincareCover => U g χ) (nhds 1) (nhds χ) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨φ, hφ_ball, hφD⟩ := Metric.dense_iff.mp hD χ (ε / 3) (by positivity)
    have hφ_dist : ‖χ - φ‖ < ε / 3 := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hφ_ball
    filter_upwards [Metric.tendsto_nhds.mp (hcontD φ hφD) (ε / 3) (by positivity)] with g hg
    rw [dist_eq_norm] at hg ⊢; rw [show U g χ - χ = U g (χ - φ) + (U g φ - φ) + (φ - χ) by rw [map_sub]; abel]
    have h1' := norm_add_le (U g (χ - φ) + (U g φ - φ)) (φ - χ); have h2' := norm_add_le (U g (χ - φ)) (U g φ - φ)
    rw [norm_sub_rev] at h1'; rw [(U g).norm_map] at h2'; linarith
  intro ψ; refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  have ht := (h1 ψ).comp (by simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀ :
    Filter.Tendsto (fun g => g₀⁻¹ * g) (nhds g₀) (nhds 1))
  change Filter.Tendsto (fun g => U g ψ) (nhds g₀) (nhds (U g₀ ψ)); rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε; filter_upwards [ht ε hε] with g hg; rw [dist_eq_norm] at hg ⊢
  have hstep : U g ψ - U g₀ ψ = U g₀ (U (g₀⁻¹ * g) ψ - ψ) := by
    rw [map_sub]; congr 1; simpa [mul_inv_cancel_left] using congr_arg (fun T : H →ₗᵢ[ℂ] H => T ψ) (map_mul U g₀ (g₀⁻¹ * g))
  rwa [hstep, (U g₀).norm_map]

private lemma dense_of_approx {H : Type*} [NormedAddCommGroup H] {D : Set H}
    (h : ∀ (χ : H) {ε : ℝ}, 0 < ε → ∃ φ ∈ D, ‖χ - φ‖ < ε) : Dense D := by
  rw [Metric.dense_iff]; intro χ ε hε; obtain ⟨φ, hφD, hlt⟩ := h χ hε; exact ⟨φ, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm], hφD⟩
private lemma exists_cc_dist_lt {α E : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    [T2Space α] [NormalSpace α] [LocallyCompactSpace α] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure α} [μ.Regular] (χ : Lp E 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : α → E) (hf_mem : MemLp f 2 μ), HasCompactSupport f ∧ Continuous f ∧ ‖χ - hf_mem.toLp f‖ < ε := by
  obtain ⟨f, hf_supp, hf_dist, hf_cont, hf_mem⟩ := (Lp.memLp χ).exists_hasCompactSupport_eLpNorm_sub_le (by simp) (by simp [half_pos hε] : ENNReal.ofReal (ε / 2) ≠ 0)
  refine ⟨f, hf_mem, hf_supp, hf_cont, ?_⟩
  have hnorm : ‖χ - hf_mem.toLp f‖ = (eLpNorm ((χ : α → E) - f) 2 μ).toReal := by
    rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub χ (hf_mem.toLp f), hf_mem.coeFn_toLp] with x hsub hto; rw [hsub, Pi.sub_apply, hto]; rfl
  rw [hnorm]; exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_dist).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)
private lemma tendsto_phase_one (p : Momentum) {g : ℕ → PoincareCover} (hg : Filter.Tendsto g Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => Complex.exp (I * (minkDot (g n).trans p : ℂ))) Filter.atTop (nhds 1) := by
  have hdot : Continuous fun b : Momentum => minkDot b p := by
    unfold minkDot; exact ((((continuous_apply (0 : Fin 4)).mul continuous_const).sub ((continuous_apply (1 : Fin 4)).mul continuous_const)).sub
      ((continuous_apply (2 : Fin 4)).mul continuous_const)).sub ((continuous_apply (3 : Fin 4)).mul continuous_const)
  simpa [Function.comp_def, show (1 : PoincareCover).trans = 0 from rfl, minkDot_zero_left] using
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hdot.comp continuous_poincareCover_trans)))).continuousAt.tendsto.comp hg
private lemma tendsto_lp_of_dominated_shift {α E : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SecondCountableTopologyEither α E]
    (u : ℕ → Lp E 2 μ) {f : α → E} (hf_cont : Continuous f) (hf_mem : MemLp f 2 μ) (N : ℕ) (G : ℕ → α → E)
    (hU_ae : ∀ n, (u (n + N) : α → E) =ᵐ[μ] G n) (bound : α → ℝ) (hbound_int : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖‖G n x - f x‖ ^ 2‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => ‖G n x - f x‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds (hf_mem.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq (n : ℕ) : ‖u (n + N) - hf_mem.toLp f‖ ^ 2 = ∫ x, ‖G n x - f x‖ ^ 2 ∂μ := by
    rw [l2_norm_sq_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u (n + N)) (hf_mem.toLp f), hU_ae n, hf_mem.coeFn_toLp] with x hsub hop hf0; rw [hsub, Pi.sub_apply, hop, hf0]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => ‖G n x - f x‖ ^ 2) μ := ((((Lp.aestronglyMeasurable (u (n + N))).congr (hU_ae n)).sub hf_cont.aestronglyMeasurable).norm).pow 2
  have htend_sq : Filter.Tendsto (fun n => ‖u n - hf_mem.toLp f‖ ^ 2) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat N).mp (by simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence _ hmeas hbound_int hbound hlim)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

/-- Strong continuity of the trivial zero-momentum vacuum representation `wignerZeroTrivialRep`. -/
theorem wignerZeroTrivialRep_strongly_continuous :
    ∀ ψ : ℂ, Continuous fun g : PoincareCover => wignerZeroTrivialRep g ψ := fun _ => continuous_const

/-! ### Section 2: Zero-Momentum `SL(2, ℂ)` Principal Series Strong Continuity -/

private lemma volume_compl_mobiusDom_eq_zero (A : SL2C) : (volume : Measure ℂ) (mobiusDom A)ᶜ = 0 := by
  by_cases hc : A.1 1 0 = 0
  · have hd : A.1 1 1 ≠ 0 := by have hdet := A.2; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet; exact right_ne_zero_of_mul_eq_one hdet
    rw [show (mobiusDom A)ᶜ = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun z hz => by simp [mobiusDom, mobiusDenom, hc, hd] at hz, measure_empty]
  · have hsing : (mobiusDom A)ᶜ = {-(A.1 1 1) / A.1 1 0} := by
      ext z; simp only [Set.mem_compl_iff, mobiusDom, Set.mem_ofPred_eq, not_not, mobiusDenom, Set.mem_singleton_iff]
      exact ⟨fun h => by field_simp [hc]; linear_combination h, fun h => by rw [h, mul_div_cancel₀ _ hc]; ring⟩
    rw [hsing]; exact measure_singleton _
private lemma mobius_inv_cancel (A : SL2C) {z : ℂ} (hz : z ∈ mobiusDom A) : mobiusAct A z ∈ mobiusDom A⁻¹ ∧ mobiusAct A⁻¹ (mobiusAct A z) = z := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have h := A.2; rwa [Matrix.det_fin_two] at h
  have hne : A.1 1 0 * z + A.1 1 1 ≠ 0 := hz
  have hden : mobiusDenom A⁻¹ (mobiusAct A z) = (mobiusDenom A z)⁻¹ := by
    simp only [mobiusDenom, mobiusAct, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hne]; linear_combination hdet
  refine ⟨by rw [mobiusDom, Set.mem_ofPred_eq, hden]; exact inv_ne_zero hz, ?_⟩
  rw [mobiusAct, hden, div_inv_eq_mul]; simp only [mobiusAct, mobiusDenom, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hne' : z * A.1 1 0 + A.1 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp [hne, hne']; linear_combination z * hdet
private lemma mobius_ae_eq_comp (A : SL2C) {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᵐ[volume] f₂) : (fun z => f₁ (mobiusAct A z)) =ᵐ[volume] fun z => f₂ (mobiusAct A z) := by
  obtain ⟨t, hsub_t, ht_meas, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hdom_meas : MeasurableSet (mobiusDom A⁻¹) := (isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)).measurableSet
  have hderiv (w : ℂ) (hw : w ∈ mobiusDom A⁻¹) : HasFDerivWithinAt (mobiusAct A⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (((A⁻¹).1 0 0 * ((A⁻¹).1 1 0 * w + (A⁻¹).1 1 1) -
        ((A⁻¹).1 0 0 * w + (A⁻¹).1 0 1) * (A⁻¹).1 1 0) / ((A⁻¹).1 1 0 * w + (A⁻¹).1 1 1) ^ 2)).restrictScalars ℝ) (t ∩ mobiusDom A⁻¹) w := by
    have hnum : HasDerivAt (fun x : ℂ => (A⁻¹).1 0 0 * x + (A⁻¹).1 0 1) ((A⁻¹).1 0 0) w := by simpa using ((hasDerivAt_id w).const_mul ((A⁻¹).1 0 0)).add_const ((A⁻¹).1 0 1)
    have hden : HasDerivAt (fun x : ℂ => (A⁻¹).1 1 0 * x + (A⁻¹).1 1 1) ((A⁻¹).1 1 0) w := by simpa using ((hasDerivAt_id w).const_mul ((A⁻¹).1 1 0)).add_const ((A⁻¹).1 1 1)
    exact ((hnum.div hden hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have himg0 : (volume : Measure ℂ) (mobiusAct A⁻¹ '' (t ∩ mobiusDom A⁻¹)) = 0 := by
    rw [← setLIntegral_one, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (ht_meas.inter hdom_meas) (fun w hw => hderiv w hw.2)
      (fun x hx y hy heq => by rw [← (mobius_inv_cancel A⁻¹ hx.2).2, ← (mobius_inv_cancel A⁻¹ hy.2).2, heq])]
    exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left ht0)
  refine ae_iff.mpr (measure_mono_null (fun z hz => ?_) (measure_union_null (volume_compl_mobiusDom_eq_zero A) himg0))
  by_cases hdom : z ∈ mobiusDom A
  · exact Or.inr ⟨mobiusAct A z, ⟨hsub_t hz, (mobius_inv_cancel A hdom).1⟩, (mobius_inv_cancel A hdom).2⟩
  · exact Or.inl hdom
private lemma measurable_psChar_pub (ν : ℝ) (m₀ : ℤ) : Measurable (psChar ν m₀) := by
  have hzpow : Measurable fun z : ℂ => z ^ m₀ := by
    cases m₀ with | ofNat n => exact measurable_id.pow_const n | negSucc n => simp only [zpow_negSucc]; exact (measurable_id.pow_const (n + 1)).inv
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hnorm : Measurable fun w : ℂ => ‖w‖ := continuous_norm.measurable
  exact ((Complex.continuous_ofReal.measurable.comp ((hnorm.pow_const 2).inv)).mul
    (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (Real.measurable_log.comp hnorm)))))).mul
    (hzpow.comp (measurable_id.div (Complex.continuous_ofReal.measurable.comp hnorm)))
private lemma continuousAt_psChar_one (ν : ℝ) (m₀ : ℤ) : ContinuousAt (psChar ν m₀) 1 := by
  have h1 : ContinuousAt (fun w : ℂ => (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) 1 := Complex.continuous_ofReal.continuousAt.comp ((continuous_norm.continuousAt (x := (1 : ℂ)).pow 2).inv₀ (by norm_num))
  have h2 : ContinuousAt (fun w : ℂ => Complex.exp (I * ((ν * Real.log ‖w‖ : ℝ) : ℂ))) 1 := Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp (continuous_norm.continuousAt (x := (1 : ℂ)))))))
  have h3 : ContinuousAt (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ m₀) 1 := (continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt (x := (1 : ℂ)))) (by norm_num)).zpow₀ m₀ (Or.inl (by norm_num))
  exact ((h1.mul h2).mul h3).congr (by filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with w hw; simp [psChar, hw])
private lemma psChar_norm_eq (ν : ℝ) (m₀ : ℤ) {w : ℂ} (hw : w ≠ 0) : ‖psChar ν m₀ w‖ = (‖w‖ ^ 2)⁻¹ := by
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  simp only [psChar, hw, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    show ‖Complex.exp (I * ((ν * Real.log ‖w‖ : ℝ) : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
    norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w), div_self hnw, _root_.one_zpow, mul_one]
private lemma mobius_near_one_bounds {A : SL2C} {R : ℝ} (hR : 0 ≤ R)
    (h00 : ‖A.1 0 0 - 1‖ < 1 / 4) (h01 : ‖A.1 0 1‖ < 1 / 4) (h10 : ‖A.1 1 0‖ < 1 / (4 * (R + 1))) (h11 : ‖A.1 1 1 - 1‖ < 1 / 4)
    {w : ℂ} (hw : ‖w‖ ≤ R) : (1 / 2 : ℝ) < ‖mobiusDenom A w‖ ∧ ‖mobiusAct A w‖ ≤ 3 * R + 1 := by
  have ha : ‖A.1 0 0‖ ≤ 5 / 4 := by have := norm_add_le (A.1 0 0 - 1) 1; simp only [sub_add_cancel, norm_one] at this; linarith
  have hd : 3 / 4 < ‖A.1 1 1‖ := by have := norm_sub_norm_le (1 : ℂ) (A.1 1 1); rw [norm_one, norm_sub_rev] at this; linarith
  have hcR : ‖A.1 1 0‖ * ‖w‖ < 1 / 4 := by
    have hpos : (0 : ℝ) < R + 1 := by linarith
    calc ‖A.1 1 0‖ * ‖w‖ ≤ (1 / (4 * (R + 1))) * R := (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right h10.le hR)
      _ < (1 / (4 * (R + 1))) * (R + 1) := by gcongr; linarith
      _ = 1 / 4 := by field_simp [hpos.ne']
  have hden : 1 / 2 < ‖mobiusDenom A w‖ := by have htri := norm_sub_norm_le (A.1 1 1) (-(A.1 1 0 * w)); rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul] at htri; change 1 / 2 < ‖A.1 1 0 * w + A.1 1 1‖; linarith
  refine ⟨hden, ?_⟩
  have hnum : ‖A.1 0 0 * w + A.1 0 1‖ ≤ (5 / 4) * R + 1 / 4 := by have := norm_add_le (A.1 0 0 * w) (A.1 0 1); rw [norm_mul] at this; linarith [mul_le_mul ha hw (norm_nonneg _) (by norm_num)]
  rw [mobiusAct, norm_div]; exact (div_le_div₀ (by linarith) hnum (by norm_num) hden.le).trans (by linarith)

private lemma ps_tendsto_one_of_compact (ν : ℝ) (m₀ : ℤ) {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_cont : Continuous f) (hf_mem : MemLp f 2 (volume : Measure ℂ)) :
    Filter.Tendsto (fun g : PoincareCover => wignerZeroPrincipalSeriesRep ν m₀ g (hf_mem.toLp f)) (nhds 1) (nhds (hf_mem.toLp f)) := by
  refine tendsto_nhds_iff_seq_tendsto.mpr fun g hg => ?_
  let A : ℕ → SL2C := fun n => (g n).rot
  have hA_tend : Filter.Tendsto A Filter.atTop (nhds 1) := continuous_poincareCover_rot.continuousAt.tendsto.comp hg
  have hAinv_tend : Filter.Tendsto (fun n => (A n)⁻¹) Filter.atTop (nhds 1) := by simpa [Function.comp_def] using continuous_inv.continuousAt.tendsto.comp hA_tend
  obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont; obtain ⟨R₀, hR₀⟩ := hf_supp.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 1; set R' : ℝ := 3 * R + 1; have hR_ge1 : (1 : ℝ) ≤ R := le_max_right R₀ 1
  have htsupp : tsupport f ⊆ Metric.closedBall (0 : ℂ) R := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hent (i j : Fin 2) : Continuous fun B : SL2C => B.1 i j := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hnear (u : ℕ → SL2C) (hu : Filter.Tendsto u Filter.atTop (nhds 1)) :
      ∀ᶠ n in Filter.atTop, ‖(u n).1 0 0 - 1‖ < 1 / 4 ∧ ‖(u n).1 0 1‖ < 1 / 4 ∧ ‖(u n).1 1 0‖ < 1 / (4 * (R' + 1)) ∧ ‖(u n).1 1 1 - 1‖ < 1 / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (((hent 0 0).continuousAt.tendsto).comp hu) (1 / 4) (by norm_num), Metric.tendsto_nhds.mp (((hent 0 1).continuousAt.tendsto).comp hu) (1 / 4) (by norm_num),
      Metric.tendsto_nhds.mp (((hent 1 0).continuousAt.tendsto).comp hu) (1 / (4 * (R' + 1))) (by positivity), Metric.tendsto_nhds.mp (((hent 1 1).continuousAt.tendsto).comp hu) (1 / 4) (by norm_num)] with n h0 h1 h2 h3
    simp only [Function.comp_def, dist_eq_norm, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, sub_zero] at h0 h1 h2 h3; exact ⟨h0, h1, h2, h3⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hnear A hA_tend).and (hnear (fun n => (A n)⁻¹) hAinv_tend))
  let B_dom : Set ℂ := Metric.closedBall 0 R'; let G : ℕ → ℂ → ℂ := fun n z => psChar ν m₀ (mobiusDenom (A (n + N))⁻¹ z) * f (mobiusAct (A (n + N))⁻¹ z)
  have hact_bound (n : ℕ) : ∀ᵐ z ∂(volume : Measure ℂ), ‖G n z‖ ≤ B_dom.indicator (fun _ => 4 * M) z := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_compl_mobiusDom_eq_zero (A (n + N))⁻¹)] with z hz_dom
    have hz_dom' : z ∈ mobiusDom (A (n + N))⁻¹ := by simpa using hz_dom
    obtain ⟨⟨hA0, hA1, hA2, hA3⟩, ⟨hB0, hB1, hB2, hB3⟩⟩ := hN (n + N) (Nat.le_add_left N n)
    by_cases hz : z ∈ B_dom
    · rw [Set.indicator_of_mem hz]; dsimp only [G]; rw [norm_mul]
      have hden := (mobius_near_one_bounds (by positivity : 0 ≤ R') hB0 hB1 hB2 hB3 (by simpa [B_dom, Metric.mem_closedBall, dist_zero_right] using hz)).1
      have hps : ‖psChar ν m₀ (mobiusDenom (A (n + N))⁻¹ z)‖ ≤ 4 := by
        rw [psChar_norm_eq ν m₀ hz_dom']; have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (by nlinarith : (1 / 4 : ℝ) ≤ ‖mobiusDenom (A (n + N))⁻¹ z‖ ^ 2); norm_num at this; exact this
      exact mul_le_mul hps (hM _) (norm_nonneg _) (by norm_num)
    · rw [Set.indicator_of_notMem hz]
      have hfw : f (mobiusAct (A (n + N))⁻¹ z) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hz (by
        have hw : ‖mobiusAct (A (n + N))⁻¹ z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using htsupp hmem
        have hA2' : ‖(A (n + N)).1 1 0‖ < 1 / (4 * (R + 1)) := lt_of_lt_of_le hA2 (one_div_le_one_div_of_le (by positivity) (by dsimp only [R']; linarith))
        have hle := (mobius_near_one_bounds (by linarith) hA0 hA1 hA2' hA3 hw).2
        have hcan := (mobius_inv_cancel (A (n + N))⁻¹ hz_dom').2; rw [inv_inv] at hcan; rw [hcan] at hle; simpa [B_dom, Metric.mem_closedBall, dist_zero_right] using hle)
      simp [G, hfw]
  refine tendsto_lp_of_dominated_shift (fun n => wignerZeroPrincipalSeriesRep ν m₀ (g n) (hf_mem.toLp f)) hf_cont hf_mem N G (fun n => ?_)
    (B_dom.indicator fun _ => (5 * M) ^ 2) ((integrableOn_const (hs := (isCompact_closedBall (0 : ℂ) R').measure_lt_top.ne)).integrable_indicator measurableSet_closedBall)
    (fun n => by
      filter_upwards [hact_bound n] with z hzb; rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hz : z ∈ B_dom
      · rw [Set.indicator_of_mem hz] at hzb ⊢; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_sub_le (G n z) (f z), hM z]) 2
      · rw [Set.indicator_of_notMem hz] at hzb ⊢
        have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hz (by
          have := Metric.mem_closedBall.mp (htsupp hmem); rw [dist_zero_right] at this; dsimp only [B_dom, R']; rw [Metric.mem_closedBall, dist_zero_right]; linarith)
        simp [hfz, norm_le_zero_iff.mp hzb])
    (ae_of_all _ fun z => by
      have hB_shift := hAinv_tend.comp (Filter.tendsto_add_atTop_nat N)
      have hden_tend : Filter.Tendsto (fun n => mobiusDenom (A (n + N))⁻¹ z) Filter.atTop (nhds 1) := by simpa [Function.comp_def, mobiusDenom] using (((hent 1 0).mul continuous_const).add (hent 1 1)).continuousAt.tendsto.comp hB_shift
      have hnum_tend : Filter.Tendsto (fun n => (A (n + N))⁻¹.1 0 0 * z + (A (n + N))⁻¹.1 0 1) Filter.atTop (nhds z) := by simpa [Function.comp_def] using (((hent 0 0).mul continuous_const).add (hent 0 1)).continuousAt.tendsto.comp hB_shift
      have hact_tend : Filter.Tendsto (fun n => mobiusAct (A (n + N))⁻¹ z) Filter.atTop (nhds z) := by have hdiv := hnum_tend.div hden_tend one_ne_zero; rw [div_one] at hdiv; exact hdiv
      have hps_tend : Filter.Tendsto (fun n => psChar ν m₀ (mobiusDenom (A (n + N))⁻¹ z)) Filter.atTop (nhds 1) := by simpa [Function.comp_def, psChar] using (continuousAt_psChar_one ν m₀).tendsto.comp hden_tend
      simpa [G, sub_self] using ((hps_tend.mul (hf_cont.continuousAt.tendsto.comp hact_tend)).sub (tendsto_const_nhds (x := f z))).norm.pow 2)
  have hmeas_g : Measurable (G n) := ((measurable_psChar_pub ν m₀).comp ((measurable_const.mul measurable_id).add measurable_const)).mul
    (hf_cont.measurable.comp (((measurable_const.mul measurable_id).add measurable_const).div ((measurable_const.mul measurable_id).add measurable_const)))
  have hmem_toLp : MemLp (fun z => psChar ν m₀ (mobiusDenom (A (n + N))⁻¹ z) * (hf_mem.toLp f) (mobiusAct (A (n + N))⁻¹ z)) 2 volume :=
    ((memLp_indicator_const 2 measurableSet_closedBall (4 * M) (Or.inr (isCompact_closedBall (0 : ℂ) R').measure_lt_top.ne)).mono' hmeas_g.aestronglyMeasurable (hact_bound n)).ae_eq
      (by filter_upwards [mobius_ae_eq_comp (A (n + N))⁻¹ hf_mem.coeFn_toLp] with z hz; rw [hz])
  have h1 : (sl2cPrincipalSeriesOp ν m₀ (A (n + N)) (hf_mem.toLp f) : ℂ → ℂ) =ᵐ[volume]
      fun z => psChar ν m₀ (mobiusDenom (A (n + N))⁻¹ z) * (hf_mem.toLp f) (mobiusAct (A (n + N))⁻¹ z) := hmem_toLp.coeFn_toLp
  filter_upwards [h1, mobius_ae_eq_comp (A (n + N))⁻¹ hf_mem.coeFn_toLp] with z hz1 hz2; exact hz1.trans (congr_arg _ hz2)

/-- **Full Strong Continuity of the Zero-Momentum `SL(2, ℂ)` Principal Series on `PoincareCover`.** -/
theorem wignerZeroPrincipalSeriesRep_strongly_continuous (ν : ℝ) (m₀ : ℤ) :
    ∀ ψ : SL2CPrincipalSeriesL2, Continuous fun g : PoincareCover => wignerZeroPrincipalSeriesRep ν m₀ g ψ := by
  refine poincare_strongly_continuous_of_dense_at_one (wignerZeroPrincipalSeriesRep ν m₀) (dense_of_approx fun χ _ hε => ?_) (fun _ h => h)
  obtain ⟨f, hf_mem, hf_supp, hf_cont, hdist⟩ := exists_cc_dist_lt χ hε
  exact ⟨hf_mem.toLp f, ps_tendsto_one_of_compact ν m₀ hf_supp hf_cont hf_mem, hdist⟩

/-- Full strong continuity of `sl2cPrincipalSeriesRep ν m₀` on `SL(2, ℂ)`. -/
theorem sl2cPrincipalSeriesRep_strongly_continuous (ν : ℝ) (m₀ : ℤ) (ψ : SL2CPrincipalSeriesL2) :
    Continuous fun A : SL2C => sl2cPrincipalSeriesRep ν m₀ A ψ :=
  ((wignerZeroPrincipalSeriesRep_strongly_continuous ν m₀ ψ).comp continuous_poincareRot).congr fun _ => rfl

/-! ### Section 3: Tachyonic Hyperboloid Strong Continuity -/

private lemma continuous_tachyonVec_pub (μ : ℝ) : Continuous (tachyonVec μ) := continuous_pi fun i => by
  fin_cases i <;> [exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul ((continuous_tachyonEnergy μ).comp continuous_snd);
    exact (continuous_apply (0 : Fin 3)).comp continuous_snd; exact (continuous_apply (1 : Fin 3)).comp continuous_snd; exact (continuous_apply (2 : Fin 3)).comp continuous_snd]
private lemma tachyonVec_normSq_pub {μ : ℝ} {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) : minkNormSq (tachyonVec μ x) = -(μ ^ 2) := by
  rw [minkNormSq_eq]; simp only [tachyonVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hx).le, Fin.sum_univ_three]; ring
private lemma tachyonVec_reconstruct_pub {μ : ℝ} {p : Momentum} (hp : minkNormSq p = -(μ ^ 2)) (hp0 : p 0 ≠ 0) :
    (fun i : Fin 3 => p i.succ) ∈ tachyonExt μ ∧ tachyonVec μ (decide (0 < p 0), fun i => p i.succ) = p := by
  have hsum : ∑ i : Fin 3, p i.succ ^ 2 = μ ^ 2 + p 0 ^ 2 := by rw [minkNormSq_eq] at hp; rw [Fin.sum_univ_three]; change p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = _; linarith
  refine ⟨by simp only [tachyonExt, Set.mem_ofPred_eq, hsum]; nlinarith [sq_pos_of_ne_zero hp0], ?_⟩
  ext i; fin_cases i <;> try rfl
  change tachyonSign (decide (0 < p 0)) * Real.sqrt ((∑ i : Fin 3, p i.succ ^ 2) - μ ^ 2) = p 0; rw [hsum, add_sub_cancel_left]
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · simp [tachyonSign, not_lt.mpr hneg.le, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  · simp [tachyonSign, hpos, Real.sqrt_sq hpos.le]
private lemma ae_mem_tachyonExt_pub (μ : ℝ) : ∀ᵐ x : TachyonChart ∂(lorentzTachyonicMeasure μ), x.2 ∈ tachyonExt μ := by
  have hm : MeasurableSet {x : TachyonChart | x.2 ∉ tachyonExt μ} := ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet.compl
  rw [ae_iff, lorentzTachyonicMeasure, Measure.prod_apply hm]; simp only [lintegral_count, tsum_fintype, Fintype.sum_bool, add_eq_zero]
  have h1 (b : Bool) : tachyonSpatialMeasure μ (Prod.mk b ⁻¹' {x : TachyonChart | x.2 ∉ tachyonExt μ}) = 0 := by
    rw [tachyonSpatialMeasure, withDensity_apply _ (measurable_prodMk_left hm)]
    exact setLIntegral_eq_zero (measurable_prodMk_left hm) fun q hq => by have : ¬ (μ ^ 2 < ∑ i : Fin 3, q i ^ 2) := hq; simp [invTachyonDensity, this]
  exact ⟨h1 true, h1 false⟩
private lemma tachyon_measure_lt_top {μ δ R : ℝ} (hδ : 0 < δ) :
    lorentzTachyonicMeasure μ (Set.univ ×ˢ ({q : Fin 3 → ℝ | μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 R)) < ∞ := by
  set Q : Set (Fin 3 → ℝ) := {q | μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 R
  have hQ_meas : MeasurableSet Q := (isClosed_le continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet.inter measurableSet_closedBall
  rw [lorentzTachyonicMeasure, Measure.prod_prod]
  have hcount : Measure.count (Set.univ : Set Bool) = 2 := by
    rw [show (Set.univ : Set Bool) = {true} ∪ {false} by ext b; cases b <;> simp, measure_union (by simp) (by simp), Measure.count_singleton, Measure.count_singleton]; norm_num
  rw [hcount]; refine ENNReal.mul_lt_top (by norm_num) ?_; rw [tachyonSpatialMeasure, withDensity_apply _ hQ_meas]
  calc ∫⁻ q in Q, ENNReal.ofReal (invTachyonDensity μ q) ∂volume
      ≤ ∫⁻ _ in Q, ENNReal.ofReal (1 / (2 * δ)) ∂volume := setLIntegral_mono' hQ_meas fun q hq => by
        refine ENNReal.ofReal_le_ofReal ?_; have hq1 : μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2 := hq.1
        have hext : μ ^ 2 < ∑ i : Fin 3, q i ^ 2 := by linarith [sq_pos_of_pos hδ]
        have hE : δ ≤ tachyonEnergy μ q := (Real.sqrt_sq hδ.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
        simp only [invTachyonDensity, hext, ↓reduceIte]; exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hE (by norm_num))
    _ = ENNReal.ofReal (1 / (2 * δ)) * volume Q := by simp
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall (0 : Fin 3 → ℝ) R).measure_lt_top)

private lemma exists_compact_tachyon_approx (μ : ℝ) (ψ : WignerTachyonicL2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : TachyonChart → ℂ) (hf_mem : MemLp f 2 (lorentzTachyonicMeasure μ)),
      HasCompactSupport f ∧ Continuous f ∧ tsupport f ⊆ Set.univ ×ˢ tachyonExt μ ∧ ‖ψ - hf_mem.toLp f‖ < ε := by
  set ν := lorentzTachyonicMeasure μ; let sqSum : (Fin 3 → ℝ) → ℝ := fun q => ∑ i : Fin 3, q i ^ 2
  have hsq_cont : Continuous sqSum := continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  let K : ℕ → Set (Fin 3 → ℝ) := fun k => {q | μ ^ 2 + 1 / ((k : ℝ) + 1) ≤ sqSum q ∧ sqSum q ≤ ((k : ℝ) + 1) ^ 2}
  let S : ℕ → Set TachyonChart := fun k => Set.univ ×ˢ K k; let ψk : ℕ → TachyonChart → ℂ := fun k => (S k).indicator ψ
  have hψk_mem (k : ℕ) : MemLp (ψk k) 2 ν := (Lp.memLp ψ).indicator (MeasurableSet.univ.prod ((isClosed_le continuous_const hsq_cont).measurableSet.inter (isClosed_le hsq_cont continuous_const).measurableSet))
  have htrunc : Filter.Tendsto (fun k => ∫ x, ‖ψ x - ψk k x‖ ^ 2 ∂ν) Filter.atTop (nhds 0) := by
    have hint : Integrable (fun x => ‖ψ x‖ ^ 2) ν := by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
    have hlim : ∀ᵐ x ∂ν, Filter.Tendsto (fun k => ‖ψ x - ψk k x‖ ^ 2) Filter.atTop (nhds 0) := by
      filter_upwards [ae_mem_tachyonExt_pub μ] with x hx
      have hd : 0 < sqSum x.2 - μ ^ 2 := sub_pos.mpr hx; obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (sqSum x.2 - μ ^ 2)) (sqSum x.2))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
      have hNk : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
      have h1 : 1 / ((k : ℝ) + 1) ≤ sqSum x.2 - μ ^ 2 := by have hlt := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN hNk); rw [div_lt_iff₀ hd] at hlt; rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : sqSum x.2 ≤ ((k : ℝ) + 1) ^ 2 := by have hlt := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN hNk); nlinarith [Nat.cast_nonneg (α := ℝ) k]
      simp [ψk, Set.indicator_of_mem (show x ∈ S k from ⟨trivial, by linarith, h2⟩)]
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖ψ x‖ ^ 2) (fun k => (((Lp.aestronglyMeasurable ψ).sub (hψk_mem k).aestronglyMeasurable).norm).pow 2) hint
      (fun k => ae_of_all _ fun x => by dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hx : x ∈ S k <;> simp [ψk, hx]) hlim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htrunc ((ε / 2) ^ 2) (by positivity)
  have hψ_ψk : ‖ψ - (hψk_mem k).toLp (ψk k)‖ < ε / 2 := by
    have hsq : ‖ψ - (hψk_mem k).toLp (ψk k)‖ ^ 2 = ∫ x, ‖ψ x - ψk k x‖ ^ 2 ∂ν := by
      rw [l2_norm_sq_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ψ ((hψk_mem k).toLp (ψk k)), (hψk_mem k).coeFn_toLp] with x hsub hto; rw [hsub, Pi.sub_apply, hto]
    have hlt : ‖ψ - (hψk_mem k).toLp (ψk k)‖ ^ 2 < (ε / 2) ^ 2 := by have hk' := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hk'; rwa [hsq]
    nlinarith [norm_nonneg (ψ - (hψk_mem k).toLp (ψk k)), half_pos hε]
  let Uk : Set (Fin 3 → ℝ) := {q | μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) < sqSum q ∧ sqSum q < ((k : ℝ) + 2) ^ 2}
  let Wk : Set TachyonChart := Set.univ ×ˢ Uk
  have hWk_meas : MeasurableSet Wk := MeasurableSet.univ.prod ((isOpen_lt continuous_const hsq_cont).measurableSet.inter (isOpen_lt hsq_cont continuous_const).measurableSet)
  have hWk_sub : Wk ⊆ Set.univ ×ˢ ({q : Fin 3 → ℝ | μ ^ 2 + (1 / (2 * ((k : ℝ) + 1))) ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 ((k : ℝ) + 2)) :=
    Set.prod_mono_right fun q hq => by
      have hsq : (1 / (2 * ((k : ℝ) + 1))) ^ 2 ≤ 1 / (2 * ((k : ℝ) + 1)) := by rw [sq]; exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      refine ⟨by change μ ^ 2 + (1 / (2 * ((k : ℝ) + 1))) ^ 2 ≤ sqSum q; linarith [hq.1], ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      have hi : q i ^ 2 ≤ sqSum q := Finset.single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (hi.trans hq.2.le)).trans (by rw [Real.sqrt_sq (by positivity)])
  let νk : Measure TachyonChart := ν.restrict Wk
  have : IsFiniteMeasure νk := ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWk_sub).trans_lt (tachyon_measure_lt_top (by positivity))⟩
  have : νk.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure νk
  obtain ⟨g, hg_supp, hg_dist, hg_cont, _⟩ := ((hψk_mem k).restrict Wk).exists_hasCompactSupport_eLpNorm_sub_le (by simp) (by simp [show 0 < ε / 4 by positivity] : ENNReal.ofReal (ε / 4) ≠ 0)
  let χ₁ : (Fin 3 → ℝ) → ℝ := fun q => max 0 (min 1 (2 * ((k : ℝ) + 1) * (sqSum q - μ ^ 2) - 1))
  let χ₂ : (Fin 3 → ℝ) → ℝ := fun q => max 0 (min 1 (((k : ℝ) + 2) ^ 2 - sqSum q))
  have hχ_b (q : Fin 3 → ℝ) : 0 ≤ χ₁ q * χ₂ q ∧ χ₁ q * χ₂ q ≤ 1 := ⟨mul_nonneg (le_max_left _ _) (le_max_left _ _), mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))⟩
  let f : TachyonChart → ℂ := fun x => ((χ₁ x.2 * χ₂ x.2 : ℝ) : ℂ) * g x
  have hf_cont : Continuous f := (Complex.continuous_ofReal.comp ((((continuous_const.max (continuous_const.min ((continuous_const.mul (hsq_cont.sub continuous_const)).sub continuous_const))).mul
    (continuous_const.max (continuous_const.min (continuous_const.sub hsq_cont)))).comp continuous_snd))).mul hg_cont
  have hf_sub : tsupport f ⊆ Set.univ ×ˢ tachyonExt μ := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_le (continuous_const (y := μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)))) (hsq_cont.comp continuous_snd))).trans fun x hx => ?_
    · change μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) ≤ sqSum x.2; by_contra hlt; push Not at hlt
      have hle : 2 * ((k : ℝ) + 1) * (sqSum x.2 - μ ^ 2) - 1 ≤ 0 := by have := mul_lt_mul_of_pos_left (show sqSum x.2 - μ ^ 2 < 1 / (2 * ((k : ℝ) + 1)) by linarith) (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1)); rw [mul_one_div_cancel (by positivity)] at this; linarith
      exact hx (by simp [f, χ₁, min_eq_right (hle.trans zero_le_one), max_eq_left hle])
    · change μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) ≤ sqSum x.2 at hx; exact ⟨trivial, lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity]) hx⟩
  have hdiff_zero : ∀ x ∉ Wk, ψk k x - f x = 0 := fun x hx => by
    have hdiv : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnotS : x ∉ S k := fun hS => hx ⟨trivial, by linarith [hS.2.1], by nlinarith [hS.2.2, Nat.cast_nonneg (α := ℝ) k]⟩
    have hfx : f x = 0 := by
      rcases (by by_contra h; push Not at h; exact hx ⟨trivial, h.1, h.2⟩ : sqSum x.2 ≤ μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) ∨ ((k : ℝ) + 2) ^ 2 ≤ sqSum x.2) with hlo | hhi
      · have hle : 2 * ((k : ℝ) + 1) * (sqSum x.2 - μ ^ 2) - 1 ≤ 0 := by have := mul_le_mul_of_nonneg_left (show sqSum x.2 - μ ^ 2 ≤ 1 / (2 * ((k : ℝ) + 1)) by linarith) (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1)); rw [mul_one_div_cancel (by positivity)] at this; linarith
        simp [f, χ₁, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
      · simp [f, χ₂, min_eq_right ((show ((k : ℝ) + 2) ^ 2 - sqSum x.2 ≤ 0 by linarith).trans zero_le_one), max_eq_left (show ((k : ℝ) + 2) ^ 2 - sqSum x.2 ≤ 0 by linarith)]
    simp [ψk, hnotS, hfx]
  have hdiff_le (x : TachyonChart) : ‖ψk k x - f x‖ ≤ ‖ψk k x - g x‖ := by
    by_cases hx : x ∈ S k
    · have h1 : χ₁ x.2 = 1 := by
        have hge : 1 ≤ 2 * ((k : ℝ) + 1) * (sqSum x.2 - μ ^ 2) - 1 := by
          have := mul_le_mul_of_nonneg_left (show 1 / ((k : ℝ) + 1) ≤ sqSum x.2 - μ ^ 2 by linarith [hx.2.1]) (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
          rw [show 2 * ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 2 by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]] at this; linarith
        simp [χ₁, min_eq_left hge]
      simp [f, h1, show χ₂ x.2 = 1 by simp [χ₂, min_eq_left (by nlinarith [hx.2.2, Nat.cast_nonneg (α := ℝ) k] : 1 ≤ ((k : ℝ) + 2) ^ 2 - sqSum x.2)]]
    · simp only [ψk, Set.indicator_of_notMem hx, zero_sub, norm_neg, f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_b x.2).1]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ_b x.2).2
  have heLp : eLpNorm (ψk k - f) 2 ν ≤ ENNReal.ofReal (ε / 4) := by
    have heq : eLpNorm (ψk k - f) 2 ν = eLpNorm (ψk k - f) 2 νk := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      congr 1; rw [show νk = ν.restrict Wk from rfl, ← lintegral_indicator hWk_meas]; exact lintegral_congr fun x => by by_cases hx : x ∈ Wk <;> simp [hx, Pi.sub_apply, hdiff_zero]
    rw [heq]; exact (eLpNorm_mono hdiff_le).trans hg_dist
  have hf_mem : MemLp f 2 ν := by rw [show f = ψk k - (ψk k - f) by ext x; simp]; exact (hψk_mem k).sub ⟨(hψk_mem k).aestronglyMeasurable.sub hf_cont.aestronglyMeasurable, heLp.trans_lt ENNReal.ofReal_lt_top⟩
  have hψk_f : ‖(hψk_mem k).toLp (ψk k) - hf_mem.toLp f‖ < ε / 2 := by
    have hnorm : ‖(hψk_mem k).toLp (ψk k) - hf_mem.toLp f‖ = (eLpNorm (ψk k - f) 2 ν).toReal := by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hψk_mem k).toLp (ψk k)) (hf_mem.toLp f), (hψk_mem k).coeFn_toLp, hf_mem.coeFn_toLp] with x hs h1 h2; rw [hs, Pi.sub_apply, h1, h2]; rfl
    rw [hnorm]; exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq (ENNReal.toReal_ofReal (by positivity))).trans_lt (by linarith)
  refine ⟨f, hf_mem, hg_supp.mul_left, hf_cont, hf_sub, ?_⟩
  have := norm_add_le (ψ - (hψk_mem k).toLp (ψk k)) ((hψk_mem k).toLp (ψk k) - hf_mem.toLp f); rw [sub_add_sub_cancel] at this; linarith

private lemma tachyon_tendsto_one_of_compact {μ : ℝ} (hμ : 0 < μ) {f : TachyonChart → ℂ}
    (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (hf_sub : tsupport f ⊆ Set.univ ×ˢ tachyonExt μ)
    (hf_mem : MemLp f 2 (lorentzTachyonicMeasure μ)) :
    Filter.Tendsto (fun g : PoincareCover => wignerTachyonicL2Rep μ g (hf_mem.toLp f)) (nhds 1) (nhds (hf_mem.toLp f)) := by
  by_cases hne : (tsupport f).Nonempty
  · refine tendsto_nhds_iff_seq_tendsto.mpr fun g hg => ?_
    let Φ : SL2C × TachyonChart → Momentum := fun p => sl2Act p.1 (tachyonVec μ p.2)
    have hΦ_cont : Continuous Φ := continuous_pi fun i => by
      have heq : (fun p : SL2C × TachyonChart => Φ p i) = fun p => ∑ j : Fin 4, lorentzMat p.1 i j * tachyonVec μ p.2 j := funext fun p => by dsimp only [Φ]; rw [← lorentzMat_mulVec_eq_sl2Act]; rfl
      rw [heq]; exact continuous_finsetSum _ fun j _ => (((continuous_apply j).comp ((continuous_apply i).comp continuous_lorentzMat)).comp continuous_fst).mul (((continuous_apply j).comp (continuous_tachyonVec_pub μ)).comp continuous_snd)
    obtain ⟨x₀, hx₀, hmin⟩ := hf_supp.exists_isMinOn hne ((continuous_tachyonEnergy μ).comp continuous_snd).continuousOn
    set δ : ℝ := tachyonEnergy μ x₀.2 / 2; have hδ : 0 < δ := half_pos (tachyonEnergy_pos (hf_sub hx₀).2)
    have htube : ({(1 : SL2C)} ×ˢ tsupport f) ⊆ {p : SL2C × TachyonChart | δ < |(Φ p) 0|} := by
      rintro ⟨A, x⟩ ⟨hA, hx⟩; have hA1 : A = 1 := hA; subst hA1; change δ < |Φ (1, x) 0|
      have hval : |(Φ (1, x)) 0| = tachyonEnergy μ x.2 := by simp [Φ, sl2Act_one, tachyonVec, abs_mul, show |tachyonSign x.1| = 1 by cases x.1 <;> simp [tachyonSign], abs_of_pos (tachyonEnergy_pos (hf_sub hx).2)]
      rw [hval]; exact lt_of_lt_of_le (half_lt_self (tachyonEnergy_pos (hf_sub hx₀).2)) (hmin hx)
    obtain ⟨U, V, hU_open, _, h1U, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hf_supp (isOpen_lt continuous_const ((continuous_apply 0).comp hΦ_cont).abs) htube
    have hrot_tend : Filter.Tendsto (fun n => (g n).rot) Filter.atTop (nhds 1) := continuous_poincareCover_rot.continuousAt.tendsto.comp hg
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hrot_tend.eventually (hU_open.mem_nhds (h1U rfl)))
    have hS_comp : IsCompact (insert (1 : SL2C) (Set.range fun n => (g (n + N)).rot)) := (hrot_tend.comp (Filter.tendsto_add_atTop_nat N)).isCompact_insert_range
    obtain ⟨R, hR⟩ := ((hS_comp.prod hf_supp).image (continuous_pi fun i : Fin 3 => (continuous_apply i.succ).comp hΦ_cont)).isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    let Q_dom : Set (Fin 3 → ℝ) := {q | μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 R; let B_dom : Set TachyonChart := Set.univ ×ˢ Q_dom
    have hQ_meas : MeasurableSet Q_dom := (isClosed_le continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet.inter measurableSet_closedBall
    obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont
    have hmem_B (A : SL2C) (hA_S : A ∈ insert (1 : SL2C) (Set.range fun n => (g (n + N)).rot)) (hA_U : A ∈ U)
        {x : TachyonChart} (hx : x ∈ tsupport f) {y : TachyonChart} (hy : tachyonVec μ y = Φ (A, x)) : y ∈ B_dom := by
      have h0 : δ < |(Φ (A, x)) 0| := hUV ⟨hA_U, hKV hx⟩
      have hnormSq : minkNormSq (Φ (A, x)) = -(μ ^ 2) := by rw [sl2Act_preserves_minkNormSq, tachyonVec_normSq_pub (hf_sub hx).2]
      have hy_succ : y.2 = fun i : Fin 3 => Φ (A, x) i.succ := funext fun i => by have := congr_fun hy i.succ; fin_cases i <;> simpa [tachyonVec] using this
      have hsum : ∑ i : Fin 3, y.2 i ^ 2 = μ ^ 2 + (Φ (A, x) 0) ^ 2 := by rw [minkNormSq_eq] at hnormSq; rw [hy_succ, Fin.sum_univ_three]; change Φ (A, x) 1 ^ 2 + Φ (A, x) 2 ^ 2 + Φ (A, x) 3 ^ 2 = _; linarith
      refine ⟨trivial, ?_, by rw [hy_succ]; exact hR ⟨(A, x), ⟨hA_S, hx⟩, rfl⟩⟩; change μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, y.2 i ^ 2; nlinarith [sq_abs (Φ (A, x) 0), hδ]
    refine tendsto_lp_of_dominated_shift (fun n => wignerTachyonicL2Rep μ (g n) (hf_mem.toLp f)) hf_cont hf_mem N
      (fun n y => Complex.exp (I * (minkDot (g (n + N)).trans (tachyonVec μ y) : ℂ)) * f (boostTachyon μ (g (n + N)).rot⁻¹ y))
      (fun n => by filter_upwards [wignerTachyonL2Op_coeFn μ (g (n + N)) (hf_mem.toLp f), (measurePreserving_boostTachyon μ (g (n + N)).rot⁻¹).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp] with y hop hcomp; exact hop.trans (congr_arg _ hcomp))
      (B_dom.indicator fun _ => (2 * M) ^ 2) ((integrableOn_const (hs := (tachyon_measure_lt_top (μ := μ) (R := R) hδ).ne)).integrable_indicator (MeasurableSet.univ.prod hQ_meas))
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hy : y ∈ B_dom
        · rw [Set.indicator_of_mem hy]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have htri := norm_sub_le (Complex.exp (I * (minkDot (g (n + N)).trans (tachyonVec μ y) : ℂ)) * f (boostTachyon μ (g (n + N)).rot⁻¹ y)) (f y)
          rw [norm_mul, show ‖Complex.exp (I * (minkDot (g (n + N)).trans (tachyonVec μ y) : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul] at htri
          linarith [hM (boostTachyon μ (g (n + N)).rot⁻¹ y), hM y]
        · rw [Set.indicator_of_notMem hy]
          have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hy (hmem_B 1 (Set.mem_insert 1 _) (h1U rfl) hmem (by simp [Φ, sl2Act_one]))
          have h0_not_ext : (0 : Fin 3 → ℝ) ∉ tachyonExt μ := fun h => by simp only [tachyonExt, Set.mem_ofPred_eq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h; linarith [sq_pos_of_pos hμ]
          have hfAy : f (boostTachyon μ (g (n + N)).rot⁻¹ y) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
            classical
            by_cases hy_ext : y.2 ∈ tachyonExt μ
            · by_cases h0 : (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0 ≠ 0
              · have hbt : boostTachyon μ (g (n + N)).rot⁻¹ y = (decide (0 < (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0), fun i => (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) i.succ) := by unfold boostTachyon; rw [if_pos hy_ext, if_pos h0]
                have hrec := (tachyonVec_reconstruct_pub (p := sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) (by rw [sl2Act_preserves_minkNormSq, tachyonVec_normSq_pub hy_ext]) h0).2
                rw [← hbt] at hrec; exact hy (hmem_B (g (n + N)).rot (Set.mem_insert_of_mem 1 ⟨n, rfl⟩) (hN (n + N) (Nat.le_add_left N n)) hmem (by simp only [Φ, hrec, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]))
              · exact h0_not_ext (hf_sub ((show boostTachyon μ (g (n + N)).rot⁻¹ y = (y.1, 0) by unfold boostTachyon; rw [if_pos hy_ext, if_neg h0]) ▸ hmem)).2
            · exact h0_not_ext (hf_sub ((show boostTachyon μ (g (n + N)).rot⁻¹ y = (y.1, 0) by unfold boostTachyon; rw [if_neg hy_ext]) ▸ hmem)).2
          simp [hfy, hfAy])
      (by
        filter_upwards [ae_mem_tachyonExt_pub μ] with y hy_ext
        have hrot_inv : Filter.Tendsto (fun n => (g (n + N)).rot⁻¹) Filter.atTop (nhds 1) := by simpa [Function.comp_def] using continuous_inv.continuousAt.tendsto.comp (hrot_tend.comp (Filter.tendsto_add_atTop_nat N))
        have hp_tend : Filter.Tendsto (fun n => sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) Filter.atTop (nhds (tachyonVec μ y)) := by simpa [Function.comp_def, sl2Act_one] using (continuous_sl2Act_joint.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hrot_inv
        have hp0_tend : Filter.Tendsto (fun n => (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0) Filter.atTop (nhds (tachyonVec μ y 0)) := (continuous_apply 0).continuousAt.tendsto.comp hp_tend
        have hbt_tend : Filter.Tendsto (fun n => boostTachyon μ (g (n + N)).rot⁻¹ y) Filter.atTop (nhds y) := by
          have hsp_tend : Filter.Tendsto (fun n => (fun i : Fin 3 => (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) i.succ)) Filter.atTop (nhds y.2) :=
            tendsto_pi_nhds.mpr fun i => by simpa [Function.comp_def, show tachyonVec μ y i.succ = y.2 i by fin_cases i <;> rfl] using (continuous_apply i.succ).continuousAt.tendsto.comp hp_tend
          have hev_sign : ∀ᶠ n in Filter.atTop, (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0 ≠ 0 ∧ decide (0 < (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0) = y.1 := by
            cases hb : y.1
            · have hneg : tachyonVec μ y 0 < 0 := by simp [tachyonVec, tachyonSign, hb]; exact tachyonEnergy_pos hy_ext
              filter_upwards [hp0_tend.eventually (isOpen_Iio.mem_nhds hneg)] with n hn; exact ⟨hn.ne, by simp [not_lt.mpr hn.le]⟩
            · have hpos : 0 < tachyonVec μ y 0 := by simp [tachyonVec, tachyonSign, hb]; exact tachyonEnergy_pos hy_ext
              filter_upwards [hp0_tend.eventually (isOpen_Ioi.mem_nhds hpos)] with n hn; exact ⟨hn.ne', by simp [hn]⟩
          refine (tendsto_const_nhds.prodMk_nhds hsp_tend).congr' ?_
          filter_upwards [hev_sign] with n ⟨h0, hdec⟩
          classical
          unfold boostTachyon; rw [if_pos hy_ext, if_pos h0, hdec]
        simpa [sub_self] using (((tendsto_phase_one (tachyonVec μ y) (hg.comp (Filter.tendsto_add_atTop_nat N))).mul (hf_cont.continuousAt.tendsto.comp hbt_tend)).sub (tendsto_const_nhds (x := f y))).norm.pow 2)
  · have hf0 : f = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.notMem_empty x)
    have hto0 : hf_mem.toLp f = 0 := Lp.ext (by filter_upwards [hf_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (lorentzTachyonicMeasure μ)] with x h1 h2; rw [h1, h2, hf0])
    simp [hto0]

/-- **Full Strong Continuity of the Scalar Tachyonic Wigner `L²` Representation on `PoincareCover`.** -/
theorem wignerTachyonicL2Rep_strongly_continuous {μ : ℝ} (hμ : 0 < μ) :
    ∀ ψ : WignerTachyonicL2 μ, Continuous fun g : PoincareCover => wignerTachyonicL2Rep μ g ψ := by
  refine poincare_strongly_continuous_of_dense_at_one (wignerTachyonicL2Rep μ) (dense_of_approx fun χ _ hε => ?_) (fun _ h => h)
  obtain ⟨f, hf_mem, hf_supp, hf_cont, hf_sub, hdist⟩ := exists_compact_tachyon_approx μ χ hε
  exact ⟨hf_mem.toLp f, tachyon_tendsto_one_of_compact hμ hf_supp hf_cont hf_sub hf_mem, hdist⟩

/-! ### Section 4: Massless Continuous-Spin Strong Continuity -/

private lemma continuous_wignerISO2Spatial_on_nullWignerOpen : Continuous fun p : nullWignerOpen => wignerISO2Spatial p.1.1 p.1.2 := by
  have hind : Topology.IsInducing (fun g : ISO2 => ((g.angle : ℂ), g.trans)) := ⟨rfl⟩; rw [hind.continuous_iff]
  let α : (Fin 3 → ℝ) → ℂ := fun q => (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ); let z : (Fin 3 → ℝ) → ℂ := fun q => ((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * α q)
  have hα_ne (q : Fin 3 → ℝ) (hq : q ∈ nullRegOpen) : α q ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (half_pos ((nullRegOpen_iff q).mp hq))).ne'
  have hα_cont : Continuous α := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_lightConeEnergy.add (continuous_apply 2)).div_const 2))
  have hA (i j : Fin 2) : Continuous fun p : nullWignerOpen => p.1.1.1 i j := ((continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val : Continuous fun A : SL2C => A.1))).comp (continuous_fst.comp continuous_subtype_val)
  have hq : Continuous fun p : nullWignerOpen => p.1.2 := continuous_snd.comp continuous_subtype_val
  have hαq : Continuous fun p : nullWignerOpen => α p.1.2 := hα_cont.comp hq
  have hαAq_inv : Continuous fun p : nullWignerOpen => (α (boostSpatialNull p.1.1 p.1.2))⁻¹ := (hα_cont.comp (continuous_boostSpatialNull_joint.comp continuous_subtype_val)).inv₀ fun p => hα_ne _ p.2.2
  have hzq : Continuous fun p : nullWignerOpen => z p.1.2 := ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp hq)).add ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hq)).mul continuous_const)).div (continuous_const.mul hαq) fun p => mul_ne_zero two_ne_zero (hα_ne _ p.2.1)
  have hw00 : Continuous fun p : nullWignerOpen => (α (boostSpatialNull p.1.1 p.1.2))⁻¹ * (p.1.1.1 0 0 * α p.1.2 + p.1.1.1 0 1 * z p.1.2) := hαAq_inv.mul (((hA 0 0).mul hαq).add ((hA 0 1).mul hzq))
  have hw01 : Continuous fun p : nullWignerOpen => (α (boostSpatialNull p.1.1 p.1.2))⁻¹ * p.1.1.1 0 1 * (α p.1.2)⁻¹ := (hαAq_inv.mul (hA 0 1)).mul (hαq.inv₀ fun p => hα_ne _ p.2.1)
  refine (hw00.prodMk (hw01.mul hw00)).congr fun p => ?_; have hq0 := ne_zero_of_mem_nullRegOpen p.2.1
  have hM : (masslessWigner p.1.1 (lightConeChart p.1.2 hq0)).1 = Matrix.adjugate !![α (boostSpatialNull p.1.1 p.1.2), 0; z (boostSpatialNull p.1.1 p.1.2), (α (boostSpatialNull p.1.1 p.1.2))⁻¹] * p.1.1.1 * !![α p.1.2, 0; z p.1.2, (α p.1.2)⁻¹] := by
    change ((masslessBoost (sl2ActLightCone p.1.1 (lightConeChart p.1.2 hq0)))⁻¹.1 * p.1.1.1 * (masslessBoost (lightConeChart p.1.2 hq0)).1) = _
    rw [sl2c_inv_val, ← lightConeChart_boostSpatialNull p.1.1 hq0]; simp [masslessBoost, (nullRegOpen_iff _).mp p.2.1, (nullRegOpen_iff _).mp p.2.2, lightConeChart, lightConeVec, α, z]
  have h00 : (masslessWigner p.1.1 (lightConeChart p.1.2 hq0)).1 0 0 = (α (boostSpatialNull p.1.1 p.1.2))⁻¹ * (p.1.1.1 0 0 * α p.1.2 + p.1.1.1 0 1 * z p.1.2) := by rw [hM]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  have h01 : (masslessWigner p.1.1 (lightConeChart p.1.2 hq0)).1 0 1 = (α (boostSpatialNull p.1.1 p.1.2))⁻¹ * p.1.1.1 0 1 * (α p.1.2)⁻¹ := by rw [hM]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  simp [wignerISO2Spatial, hq0, masslessWignerISO2, wignerPhaseCircle, wignerPhase, h00, h01]

private lemma cs_tendsto_one_of_compact (ρ : ℝ) (ε : Fin 2) {f : (Fin 3 → ℝ) → ContinuousSpinFiber}
    (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (hf_mem : MemLp f 2 lorentzNullMeasure) :
    Filter.Tendsto (fun g : PoincareCover => wignerContinuousSpinL2Rep ρ ε g (hf_mem.toLp f)) (nhds 1) (nhds (hf_mem.toLp f)) := by
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  refine tendsto_nhds_iff_seq_tendsto.mpr fun g hg => ?_
  obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont
  have hS : IsCompact (insert (1 : SL2C) (Set.range fun n => (g n).rot)) := (continuous_poincareCover_rot.continuousAt.tendsto.comp hg).isCompact_insert_range
  let K' : Set (Fin 3 → ℝ) := (fun p : SL2C × (Fin 3 → ℝ) => boostSpatialNull p.1 p.2) '' (insert 1 (Set.range fun n => (g n).rot) ×ˢ tsupport f)
  have hK'_comp : IsCompact K' := (hS.prod hf_supp).image continuous_boostSpatialNull_joint
  refine tendsto_lp_of_dominated_shift (fun n => wignerContinuousSpinL2Rep ρ ε (g n) (hf_mem.toLp f)) hf_cont hf_mem 0
    (fun n q => wignerCSFiberOp ρ ε (g n) q (f (boostSpatialNull (g n).rot⁻¹ q)))
    (fun n => by filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (g n) (hf_mem.toLp f), (measurePreserving_boostSpatialNull (g n).rot⁻¹).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp] with q hop hcomp; exact hop.trans (congr_arg _ hcomp))
    (K'.indicator fun _ => (2 * M) ^ 2) ((integrableOn_const (hs := hK'_comp.measure_lt_top.ne)).integrable_indicator hK'_comp.isClosed.measurableSet)
    (fun n => ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hq : q ∈ K'
      · rw [Set.indicator_of_mem hq]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        have := norm_sub_le (wignerCSFiberOp ρ ε (g n) q (f (boostSpatialNull (g n).rot⁻¹ q))) (f q); rw [(wignerCSFiberOp ρ ε (g n) q).norm_map] at this; linarith [hM (boostSpatialNull (g n).rot⁻¹ q), hM q]
      · rw [Set.indicator_of_notMem hq]
        have hfq : f q = 0 := image_eq_zero_of_notMem_tsupport fun hm => hq ⟨(1, q), ⟨Set.mem_insert 1 _, hm⟩, by simp⟩
        have hfAq : f (boostSpatialNull (g n).rot⁻¹ q) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hq ⟨((g n).rot, boostSpatialNull (g n).rot⁻¹ q), ⟨Set.mem_insert_of_mem 1 ⟨n, rfl⟩, hm⟩, by dsimp only; rw [← Function.comp_apply (f := boostSpatialNull (g n).rot), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl⟩
        simp [hfq, hfAq])
    (by
      filter_upwards [show ∀ᵐ q ∂lorentzNullMeasure, q ∈ nullRegOpen from by rw [ae_iff]; exact lorentzNullMeasure_compl_nullRegOpen] with q hq
      have hq0 : q ≠ 0 := ne_zero_of_mem_nullRegOpen hq
      have hrot_tend : Filter.Tendsto (fun n => (g n).rot) Filter.atTop (nhds 1) := continuous_poincareCover_rot.continuousAt.tendsto.comp hg
      have hq_inv_tend : Filter.Tendsto (fun n => boostSpatialNull (g n).rot⁻¹ q) Filter.atTop (nhds q) := by simpa [Function.comp_def] using (continuous_boostSpatialNull_joint.comp (continuous_inv.prodMk continuous_const)).continuousAt.tendsto.comp hrot_tend
      have hev_pair : ∀ᶠ n in Filter.atTop, ((g n).rot, boostSpatialNull (g n).rot⁻¹ q) ∈ nullWignerOpen := by
        filter_upwards [hq_inv_tend.eventually (isOpen_nullRegOpen.mem_nhds hq)] with n hn
        refine ⟨hn, ?_⟩; change boostSpatialNull (g n).rot (boostSpatialNull (g n).rot⁻¹ q) ∈ nullRegOpen
        rwa [← Function.comp_apply (f := boostSpatialNull (g n).rot), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one, id_eq]
      have hpair_mem : (1, q) ∈ nullWignerOpen := ⟨hq, by simpa using hq⟩
      have hiso_tend : Filter.Tendsto (fun n => wignerISO2Spatial (g n).rot (boostSpatialNull (g n).rot⁻¹ q)) Filter.atTop (nhds 1) := by
        classical
        have hcont_at : ContinuousWithinAt (fun p : SL2C × (Fin 3 → ℝ) => if p ∈ nullWignerOpen then wignerISO2Spatial p.1 p.2 else 1) nullWignerOpen (1, q) := by
          rw [continuousWithinAt_iff_continuousAt_domRestrict _ hpair_mem]; exact (continuous_wignerISO2Spatial_on_nullWignerOpen.congr fun p => by simp [Set.domRestrict, p.2]).continuousAt
        have ht := hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrot_tend.prodMk_nhds hq_inv_tend) hev_pair)
        simp only [Function.comp_def, hpair_mem, ↓reduceIte, show wignerISO2Spatial 1 q = 1 by simp [wignerISO2Spatial, hq0, masslessWignerISO2_one]] at ht
        exact ht.congr' (by filter_upwards [hev_pair] with n hp; simp [hp])
      have hfib_tend : Filter.Tendsto (fun n => iso2ContinuousSpinRep ρ ε (wignerISO2Spatial (g n).rot (boostSpatialNull (g n).rot⁻¹ q)) (f (boostSpatialNull (g n).rot⁻¹ q))) Filter.atTop (nhds (f q)) := by
        simpa [Function.comp_def] using (iso2ContinuousSpinRep_continuous_joint ρ ε).continuousAt.tendsto.comp (hiso_tend.prodMk_nhds (hf_cont.continuousAt.tendsto.comp hq_inv_tend))
      have htot : Filter.Tendsto (fun n => wignerCSFiberOp ρ ε (g n) q (f (boostSpatialNull (g n).rot⁻¹ q))) Filter.atTop (nhds (f q)) := by
        have hsmul := (tendsto_phase_one (lightConeChart q hq0).1 hg).smul hfib_tend; rw [one_smul] at hsmul
        refine hsmul.congr fun n => ?_; simp only [wignerCSFiberOp, hq0, ↓reduceDIte]; rfl
      simpa [sub_self] using (htot.sub (tendsto_const_nhds (x := f q))).norm.pow 2)

/-- **Full Strong Continuity of Massless Continuous-Spin Wigner `L²` Representations on `PoincareCover`.** -/
theorem wignerContinuousSpinL2Rep_strongly_continuous (ρ : ℝ) (ε : Fin 2) :
    ∀ ψ : WignerContinuousSpinL2, Continuous fun g : PoincareCover => wignerContinuousSpinL2Rep ρ ε g ψ := by
  have : lorentzNullMeasure.Regular := lorentzNullMeasure_regular
  refine poincare_strongly_continuous_of_dense_at_one (wignerContinuousSpinL2Rep ρ ε) (dense_of_approx fun χ _ hδ => ?_) (fun _ h => h)
  obtain ⟨f, hf_mem, hf_supp, hf_cont, hdist⟩ := exists_cc_dist_lt χ hδ
  exact ⟨hf_mem.toLp f, cs_tendsto_one_of_compact ρ ε hf_supp hf_cont hf_mem, hdist⟩

/-! ### Section 5: Master Theorem & Non-Vacuity Check -/

/-- **Master Theorem:** Full strong continuity on `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}` for all remaining
Wigner `L²` families: zero-momentum trivial and `SL(2, ℂ)` principal series, tachyonic hyperboloid,
and massless continuous-spin representations. -/
theorem wigner_other_orbits_strong_continuity_master (ν : ℝ) (m₀ : ℤ) {μ : ℝ} (hμ : 0 < μ) (ρ : ℝ) (ε : Fin 2) :
    (∀ ψ : ℂ, Continuous fun g : PoincareCover => wignerZeroTrivialRep g ψ) ∧
    (∀ ψ : SL2CPrincipalSeriesL2, Continuous fun g : PoincareCover => wignerZeroPrincipalSeriesRep ν m₀ g ψ) ∧
    (∀ ψ : SL2CPrincipalSeriesL2, Continuous fun A : SL2C => sl2cPrincipalSeriesRep ν m₀ A ψ) ∧
    (∀ ψ : WignerTachyonicL2 μ, Continuous fun g : PoincareCover => wignerTachyonicL2Rep μ g ψ) ∧
    (∀ ψ : WignerContinuousSpinL2, Continuous fun g : PoincareCover => wignerContinuousSpinL2Rep ρ ε g ψ) :=
  ⟨wignerZeroTrivialRep_strongly_continuous, wignerZeroPrincipalSeriesRep_strongly_continuous ν m₀,
   sl2cPrincipalSeriesRep_strongly_continuous ν m₀, wignerTachyonicL2Rep_strongly_continuous hμ,
   wignerContinuousSpinL2Rep_strongly_continuous ρ ε⟩

/-- Non-vacuity check: one-parameter boost and rotation subgroups act continuously on explicit
nonzero wavepackets in the tachyonic and massless continuous-spin Hilbert spaces. -/
example :
    (Continuous fun η : ℝ => wignerTachyonicL2Rep 1 (poincareRot (boostZ η)) (tachyonWavepacket zero_lt_one true)) ∧
    (Continuous fun θ : ℝ => wignerContinuousSpinL2Rep 1 0 (poincareRot (rotZ θ)) continuousSpinWavepacket) ∧
    (∀ ψ : SL2CPrincipalSeriesL2, Continuous fun η : ℝ => wignerZeroPrincipalSeriesRep 0 0 (poincareRot (boostZ η)) ψ) :=
  ⟨(wignerTachyonicL2Rep_strongly_continuous zero_lt_one _).comp (continuous_poincareRot.comp continuous_boostZ),
   (wignerContinuousSpinL2Rep_strongly_continuous 1 0 _).comp (continuous_poincareRot.comp continuous_rotZ),
   fun ψ => (wignerZeroPrincipalSeriesRep_strongly_continuous 0 0 ψ).comp (continuous_poincareRot.comp continuous_boostZ)⟩

end
end EverythingIsALie.Spacetime.Wigner