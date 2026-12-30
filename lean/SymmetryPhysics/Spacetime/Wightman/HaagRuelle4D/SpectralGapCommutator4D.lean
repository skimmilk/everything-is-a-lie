/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.SpectralGapKernel1D
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.WightmanClusterBoost

/-!
# Unconditional Araki–Hepp–Ruelle Spectral-Gap Commutator Decay

Proves rapid decay of Hilbert-space matrix elements for vectors orthogonal to the vacuum in any
4D Wightman theory with a spectral mass gap `m > 0` (`HasMassGap`) and unique translation-invariant
vacuum ray (`HasUniqueVacuum`):

1. **`snagDiagMeasure_orth_vac_support`:** For every `ψ ⊥ F.Ω`, the SNAG diagonal spectral measure
   `snagDiagMeasure F.U F.U_trans_cont ψ` is supported on `UpperMassCone m ⊆ {p | m ≤ p 0}`.
2. **`spectralGap_twoSided_commutator_bound`:** For every `m > 0` and `M : ℕ`, there exists
   `C ≥ 0` (depending only on `m` and `M`) such that for any four vectors `u₁, v₁, u₂, v₂ ⊥ F.Ω`
   and any `R' > 0` satisfying the two-sided time-translation identity
   `⟪u₁, U(t e₀) v₁⟫_ℂ = ⟪u₂, U(-t e₀) v₂⟫_ℂ` for all `|t| < R'`,
   `‖⟪u₁, v₁⟫_ℂ‖ ≤ C * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * (1 + R')⁻¹ ^ M`.

The proof uses the smooth 1D kernel `exists_spectralGap_kernel_1d` (`SpectralGapKernel1D.lean`),
complex polarization of `snagDiagMeasure_fourier`, Fubini on `{|t| ≥ δ}`, and dominated
convergence as `δ → 0⁺`, avoiding any singularity at `t = 0` and requiring zero domain/moment
hypotheses on the Hilbert vectors `u₁, v₁, u₂, v₂`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Spectral Support on `UpperMassCone m` for Vectors Orthogonal to `Ω` -/

/-- Every momentum `p ∈ UpperMassCone m` (`m > 0`) satisfies `m ≤ p 0`. -/
lemma energy_ge_of_mem_upperMassCone {m : ℝ} (hm : 0 < m) {p : Momentum}
    (hp : p ∈ UpperMassCone m) : m ≤ p 0 := by
  have hp0 : 0 ≤ p 0 := hp.1.1
  have hsq : m ^ 2 ≤ p 0 ^ 2 := by
    have h := hp.2
    rw [minkNormSq_eq] at h
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  nlinarith

private lemma pvm_zero_eq_zero_of_orth' {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (P : CovariantMomentumPVM F.U)
    (hvac : HasUniqueVacuum F) {ψ : H} (hψ : ⟪F.Ω, ψ⟫_ℂ = 0) :
    P.E {0} ψ = 0 := by
  let φ := P.E {0} ψ
  have htr (a : Momentum) : F.U (poincareTrans a) φ = φ := by
    have hφ_compl : P.E {0}ᶜ φ = 0 := by
      dsimp only [φ]
      rw [← ContinuousLinearMap.comp_apply,
        ← P.inter (measurableSet_singleton 0).compl (measurableSet_singleton 0),
        Set.compl_inter_self, P.empty]; rfl
    have hφ_supp : P.toMomentumPVM.spectralMeasure φ {0}ᶜ = 0 := by
      rw [P.toMomentumPVM.spectralMeasure_apply φ (measurableSet_singleton 0).compl, hφ_compl,
        norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    have hint_exp : Integrable (fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)))
        (P.toMomentumPVM.spectralMeasure φ) :=
      (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold minkDot; fun_prop)))).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I])
    have hinner : ⟪φ, F.U (poincareTrans a) φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
      rw [P.trans_spectral a φ,
        ← integral_add_compl (measurableSet_singleton 0) hint_exp,
        setIntegral_measure_zero _ hφ_supp, add_zero]
      have hsing : ∫ p in ({0} : Set Momentum), Complex.exp (I * (minkDot a p : ℂ))
            ∂(P.toMomentumPVM.spectralMeasure φ) =
          ∫ _ in ({0} : Set Momentum), (1 : ℂ) ∂(P.toMomentumPVM.spectralMeasure φ) :=
        setIntegral_congr_fun (measurableSet_singleton 0) fun p hp => by
          rw [Set.mem_singleton_iff.mp hp]; simp [minkDot]
      rw [hsing, setIntegral_const, Complex.real_smul, mul_one, Measure.real,
        P.toMomentumPVM.spectralMeasure_apply φ (measurableSet_singleton 0)]
      have hEφ : P.E {0} φ = φ :=
        congr_arg (fun L : H →L[ℂ] H => L ψ) (P.idem (measurableSet_singleton 0))
      rw [hEφ, ENNReal.toReal_ofReal (sq_nonneg _), inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have hsq : ‖F.U (poincareTrans a) φ - φ‖ ^ 2 = 0 := by
      have h := norm_sub_sq (𝕜 := ℂ) (F.U (poincareTrans a) φ) φ
      rw [(F.U _).norm_map, RCLike.re_eq_complex_re, ← inner_conj_symm, hinner, Complex.conj_re] at h
      have hre : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hre] at h; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hvac φ htr)
  have hnorm0 : ⟪φ, φ⟫_ℂ = 0 := by
    calc ⟪φ, φ⟫_ℂ = ⟪P.E {0} ψ, P.E {0} ψ⟫_ℂ := rfl
      _ = ⟪ψ, (P.E {0}).adjoint (P.E {0} ψ)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪ψ, (P.E {0} ∘L P.E {0}) ψ⟫_ℂ := by rw [P.selfAdj (measurableSet_singleton 0)]; rfl
      _ = ⟪ψ, φ⟫_ℂ := by rw [P.idem (measurableSet_singleton 0)]
      _ = ⟪ψ, c • F.Ω⟫_ℂ := by rw [hc]
      _ = c * ⟪ψ, F.Ω⟫_ℂ := inner_smul_right _ _ _
      _ = 0 := by rw [← inner_conj_symm, hψ, map_zero, mul_zero]
  exact inner_self_eq_zero.mp hnorm0

/-- Under `HasMassGap F.U F.U_trans_cont m` and `HasUniqueVacuum F`, every vector `ψ ⊥ F.Ω`
has its SNAG diagonal spectral measure supported on `UpperMassCone m`. -/
theorem snagDiagMeasure_orth_vac_support {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℝ} (_hm : 0 < m)
    (hgap : HasMassGap F.U F.U_trans_cont m) (hvac : HasUniqueVacuum F)
    {ψ : H} (hψ : ⟪F.Ω, ψ⟫_ℂ = 0) :
    snagDiagMeasure F.U F.U_trans_cont ψ (UpperMassCone m)ᶜ = 0 := by
  have hE0 : (snagCovariantMomentumPVM F.U F.U_trans_cont).E {0} ψ = 0 :=
    pvm_zero_eq_zero_of_orth' F (snagCovariantMomentumPVM F.U F.U_trans_cont) hvac hψ
  have hμ0 : snagDiagMeasure F.U F.U_trans_cont ψ {0} = 0 := by
    have h1 := inner_snagProj_self F.U F.U_trans_cont {0} ψ
    change ⟪ψ, (snagCovariantMomentumPVM F.U F.U_trans_cont).E {0} ψ⟫_ℂ = _ at h1
    rw [hE0, inner_zero_right] at h1
    have hreal : (snagDiagMeasure F.U F.U_trans_cont ψ).real {0} = 0 := by exact_mod_cast h1.symm
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  have hμ_gap : snagDiagMeasure F.U F.U_trans_cont ψ ({0} ∪ UpperMassCone m)ᶜ = 0 :=
    snagDiagMeasure_compl_eq_zero F.U F.U_trans_cont
      ((measurableSet_singleton 0).union (measurableSet_upperMassCone m)) hgap ψ
  have hsub : (UpperMassCone m)ᶜ ⊆ {0} ∪ ({0} ∪ UpperMassCone m)ᶜ := by
    intro p hp
    by_cases h0 : p = 0
    · exact Or.inl h0
    · exact Or.inr fun h => h.elim h0 hp
  exact measure_mono_null hsub (measure_union_null hμ0 hμ_gap)

/-! ### Section 2: Complex Polarization and 1D Time-Translation Limit -/

/-- Complex polarization for a linear operator `T` on a complex inner product space. -/
private lemma inner_linear_polarization {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (u v : H) :
    ⟪u, T v⟫_ℂ = (1 / 4 : ℂ) * (⟪u + v, T (u + v)⟫_ℂ - ⟪u - v, T (u - v)⟫_ℂ -
      I * ⟪u + I • v, T (u + I • v)⟫_ℂ + I * ⟪u - I • v, T (u - I • v)⟫_ℂ) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma minkDot_mkMomentum_zero (p : Momentum) (t : ℝ) :
    minkDot p (mkMomentum t 0) = p 0 * t := by
  unfold minkDot mkMomentum; simp

/-- Diagonal spectral-gap limit for a single vector `w ⊥ F.Ω` and sign `s ∈ {1, -1}`. -/
private lemma diag_spectralGap_tendsto {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    (hgap : HasMassGap F.U F.U_trans_cont m) (hvac : HasUniqueVacuum F)
    {φ : ℝ → ℝ} {C_J : ℝ} (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume)
    (hφ_even : ∀ t, φ (-t) = φ t) (_hCJ_nn : 0 ≤ C_J)
    (hJ_bd : ∀ δ ω, 0 < δ → δ ≤ 1 → m / 2 ≤ ω →
      |(1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (ω * t)| ≤ C_J)
    (hJ_lim : ∀ ω, m / 2 ≤ ω →
      Tendsto (fun δ : ℝ => (1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (ω * t))
        (𝓝[>] 0) (𝓝 1))
    {w : H} (hw : ⟪F.Ω, w⟫_ℂ = 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun δ : ℝ => ∫ t in {t : ℝ | δ ≤ |t|},
        (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          ⟪w, F.U (poincareTrans (mkMomentum (s * t) 0)) w⟫_ℂ)
      (𝓝[>] 0) (𝓝 (((s / 2 : ℝ) : ℂ) * ⟪w, w⟫_ℂ)) := by
  let μ := snagDiagMeasure F.U F.U_trans_cont w
  have hμ_supp : μ (UpperMassCone m)ᶜ = 0 := snagDiagMeasure_orth_vac_support F hm hgap hvac hw
  have hker_int (δ : ℝ) (hδ : 0 < δ) :
      IntegrableOn (fun t : ℝ => φ t / (2 * Real.pi * t)) {t : ℝ | δ ≤ |t|} volume := by
    have hmeas : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    have hcont : ContinuousOn (fun t : ℝ => φ t / (2 * Real.pi * t)) {t : ℝ | δ ≤ |t|} :=
      hφ_cont.continuousOn.div (continuous_const.mul continuous_id).continuousOn fun t ht =>
        mul_ne_zero (by positivity) (abs_pos.mp (lt_of_lt_of_le hδ ht))
    exact (hφ_int.norm.const_mul (1 / (2 * Real.pi * δ))).integrableOn.mono'
      (hcont.aestronglyMeasurable hmeas)
      (ae_restrict_of_forall_mem hmeas fun t ht => by
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
          one_div_mul_eq_div, div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity))) (abs_nonneg _))
  have hodd_cos (δ ω : ℝ) (hδ : 0 < δ) :
      ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / (2 * Real.pi * t)) * Real.cos (ω * t) = 0 := by
    have hpre : Neg.neg ⁻¹' {t : ℝ | δ ≤ |t|} = {t : ℝ | δ ≤ |t|} := by ext t; simp
    have hchg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => (φ t / (2 * Real.pi * t)) * Real.cos (ω * t)) {t : ℝ | δ ≤ |t|}
    rw [hpre] at hchg
    have hneg_fn : (fun t : ℝ => (φ (-t) / (2 * Real.pi * (-t))) * Real.cos (ω * (-t))) =
        fun t : ℝ => -((φ t / (2 * Real.pi * t)) * Real.cos (ω * t)) := by
      funext t; rw [hφ_even t, mul_neg ω t, Real.cos_neg]; ring
    rw [hneg_fn, integral_neg] at hchg; linarith
  have hinner_eq (δ : ℝ) (hδ : 0 < δ) :
      (∫ t in {t : ℝ | δ ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          ⟪w, F.U (poincareTrans (mkMomentum (s * t) 0)) w⟫_ℂ) =
      ∫ p : Momentum,
        (((s / 2 : ℝ) * ((1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (p 0 * t)) : ℝ) : ℂ) ∂μ := by
    have hmeas : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    have hfub_int : Integrable (fun tp : ℝ × Momentum =>
        (-I * ((φ tp.1 / (2 * Real.pi * tp.1) : ℝ) : ℂ)) *
          Complex.exp (I * (minkDot tp.2 (mkMomentum (s * tp.1) 0) : ℂ)))
        ((volume.restrict {t : ℝ | δ ≤ |t|}).prod μ) := by
      have hprod_bound : Integrable (fun tp : ℝ × Momentum =>
          ‖φ tp.1 / (2 * Real.pi * tp.1)‖ * (1 : ℝ))
          ((volume.restrict {t : ℝ | δ ≤ |t|}).prod μ) :=
        (hker_int δ hδ).norm.mul_prod (integrable_const (1 : ℝ))
      have hcont_t : ContinuousOn (fun tp : ℝ × Momentum =>
          (-I * ((φ tp.1 / (2 * Real.pi * tp.1) : ℝ) : ℂ)) *
            Complex.exp (I * (minkDot tp.2 (mkMomentum (s * tp.1) 0) : ℂ)))
          ({t : ℝ | δ ≤ |t|} ×ˢ Set.univ) := by
        refine (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
          ((hφ_cont.comp continuous_fst).continuousOn.div
            (continuous_const.mul continuous_fst).continuousOn fun tp htp =>
              mul_ne_zero (by positivity) (abs_pos.mp (lt_of_lt_of_le hδ htp.1))) (Set.mapsTo_univ _ _))).mul ?_
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by simp_rw [minkDot_mkMomentum_zero]; fun_prop)))).continuousOn
      have haesm : AEStronglyMeasurable (fun tp : ℝ × Momentum =>
          (-I * ((φ tp.1 / (2 * Real.pi * tp.1) : ℝ) : ℂ)) *
            Complex.exp (I * (minkDot tp.2 (mkMomentum (s * tp.1) 0) : ℂ)))
          ((volume.restrict {t : ℝ | δ ≤ |t|}).prod μ) := by
        have hres : (volume.restrict {t : ℝ | δ ≤ |t|}).prod μ =
            (volume.prod μ).restrict ({t : ℝ | δ ≤ |t|} ×ˢ Set.univ) := by
          rw [Measure.restrict_prod_eq_prod_univ]
        rw [hres]; exact hcont_t.aestronglyMeasurable (hmeas.prod MeasurableSet.univ)
      exact hprod_bound.mono' haesm (ae_of_all _ fun tp => by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          mul_comm I, Complex.norm_exp_ofReal_mul_I])
    calc (∫ t in {t : ℝ | δ ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
            ⟪w, F.U (poincareTrans (mkMomentum (s * t) 0)) w⟫_ℂ)
        = ∫ t in {t : ℝ | δ ≤ |t|}, ∫ p : Momentum,
            (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
              Complex.exp (I * (minkDot p (mkMomentum (s * t) 0) : ℂ)) ∂μ := by
          refine setIntegral_congr_fun hmeas fun t _ => ?_
          rw [snagDiagMeasure_fourier F.U F.U_trans_cont w (mkMomentum (s * t) 0), ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          dsimp only; congr 3
          have hsym : minkDot (mkMomentum (s * t) 0) p = minkDot p (mkMomentum (s * t) 0) := by unfold minkDot; ring
          rw [hsym]
      _ = ∫ p : Momentum, (∫ t in {t : ℝ | δ ≤ |t|},
            (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
              Complex.exp (I * (minkDot p (mkMomentum (s * t) 0) : ℂ))) ∂μ :=
          integral_integral_swap hfub_int
      _ = ∫ p : Momentum,
            (((s / 2 : ℝ) * ((1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (p 0 * t)) : ℝ) : ℂ) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          have hpt (t : ℝ) : (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
              Complex.exp (I * (minkDot p (mkMomentum (s * t) 0) : ℂ)) =
              Complex.ofRealCLM ((φ t / (2 * Real.pi * t)) * Real.sin (s * p 0 * t)) +
              (-I) * Complex.ofRealCLM ((φ t / (2 * Real.pi * t)) * Real.cos (s * p 0 * t)) := by
            rw [minkDot_mkMomentum_zero,
              show I * ((p 0 * (s * t) : ℝ) : ℂ) = ((s * p 0 * t : ℝ) : ℂ) * I by push_cast; ring,
              Complex.exp_ofReal_mul_I]
            simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
            have hI2 : I * I = -1 := Complex.I_mul_I
            linear_combination ((φ t / (2 * Real.pi * t) : ℝ) : ℂ) * (Real.sin (s * p 0 * t) : ℂ) * (-hI2)
          have hint_sin : IntegrableOn (fun t : ℝ => (φ t / (2 * Real.pi * t)) * Real.sin (s * p 0 * t))
              {t : ℝ | δ ≤ |t|} volume :=
            (hker_int δ hδ).norm.mono'
              (((hker_int δ hδ).aestronglyMeasurable).mul
                (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
              (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
          have hint_cos : IntegrableOn (fun t : ℝ => (φ t / (2 * Real.pi * t)) * Real.cos (s * p 0 * t))
              {t : ℝ | δ ≤ |t|} volume :=
            (hker_int δ hδ).norm.mono'
              (((hker_int δ hδ).aestronglyMeasurable).mul
                (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
              (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          simp_rw [hpt]
          rw [integral_add (Complex.ofRealCLM.integrable_comp hint_sin)
            ((Complex.ofRealCLM.integrable_comp hint_cos).const_mul (-I)),
            integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint_sin,
            Complex.ofRealCLM.integral_comp_comm hint_cos, hodd_cos δ (s * p 0) hδ]
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero, mul_zero, add_zero]
          congr 1
          have hsin_s : ∀ t : ℝ, Real.sin (s * p 0 * t) = s * Real.sin (p 0 * t) := fun t => by
            rcases hs with rfl | rfl <;> simp [neg_mul, Real.sin_neg]
          simp_rw [hsin_s, show ∀ t : ℝ, φ t / (2 * Real.pi * t) * (s * Real.sin (p 0 * t)) =
            (s / 2 * (1 / Real.pi)) * ((φ t / t) * Real.sin (p 0 * t)) by intro t; ring]
          rw [integral_const_mul]; ring
  have hlim_rhs : Tendsto (fun δ : ℝ => ∫ p : Momentum,
        (((s / 2 : ℝ) * ((1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (p 0 * t)) : ℝ) : ℂ) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _p : Momentum, (((s / 2 : ℝ) : ℂ)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |s / 2| * C_J) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, _⟩
      have hmeas : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
      have hcont_p : Continuous fun p : Momentum =>
          (1 / Real.pi) * ∫ t in {t : ℝ | δ ≤ |t|}, (φ t / t) * Real.sin (p 0 * t) := by
        refine continuous_const.mul (continuous_of_dominated (bound := fun t => |φ t / t|) ?_ ?_ ?_ ?_)
        · intro p
          exact ((hφ_cont.continuousOn.div continuous_id.continuousOn fun t ht =>
            abs_pos.mp (lt_of_lt_of_le hδ0 ht)).aestronglyMeasurable hmeas).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        · intro p; refine ae_of_all _ fun t => ?_
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        · have h1 := (hker_int δ hδ0).norm.const_mul (2 * Real.pi)
          refine h1.congr (ae_of_all _ fun t => ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
            abs_div]; field_simp [Real.pi_pos.ne']
        · refine ae_of_all _ fun t => ?_
          exact continuous_const.mul (Real.continuous_sin.comp ((continuous_apply 0).mul continuous_const))
      exact (Complex.continuous_ofReal.comp (continuous_const.mul hcont_p)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
      filter_upwards [ae_iff.mpr hμ_supp] with p hp
      have hp0 : m / 2 ≤ p 0 := by linarith [energy_ge_of_mem_upperMassCone hm hp]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hJ_bd δ (p 0) hδ0 hδ1.le hp0) (abs_nonneg _)
    · filter_upwards [ae_iff.mpr hμ_supp] with p hp
      have hp0 : m / 2 ≤ p 0 := by linarith [energy_ge_of_mem_upperMassCone hm hp]
      have h1 := ((hJ_lim (p 0) hp0).const_mul (s / 2))
      rw [mul_one] at h1
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hval_const : (∫ _p : Momentum, (((s / 2 : ℝ) : ℂ)) ∂μ) = (((s / 2 : ℝ) : ℂ)) * ⟪w, w⟫_ℂ := by
    rw [integral_const, Complex.real_smul, mul_comm]
    congr 1
    have h1 := inner_snagProj_self F.U F.U_trans_cont Set.univ w
    have huniv : (snagCovariantMomentumPVM F.U F.U_trans_cont).E Set.univ = 1 :=
      (snagCovariantMomentumPVM F.U F.U_trans_cont).univ
    change ⟪w, (snagCovariantMomentumPVM F.U F.U_trans_cont).E Set.univ w⟫_ℂ = _ at h1
    rw [huniv] at h1; exact h1.symm
  rw [hval_const] at hlim_rhs
  refine hlim_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (hinner_eq δ hδ).symm

/-! ### Section 3: Unconditional Two-Sided Commutator Rapid Decay -/

/-- **Unconditional Araki–Hepp–Ruelle Spectral-Gap Commutator Bound:**
In any 4D Wightman theory with mass gap `m > 0` (`HasMassGap`) and unique translation-invariant
vacuum ray (`HasUniqueVacuum`), for every `M : ℕ` there exists `C ≥ 0` (independent of `u₁, v₁,
u₂, v₂, R'`) such that whenever `u₁, v₁, u₂, v₂ ⊥ F.Ω` and
`⟪u₁, U(t e₀) v₁⟫_ℂ = ⟪u₂, U(-t e₀) v₂⟫_ℂ` for all `|t| < R'` (`R' > 0`),
`‖⟪u₁, v₁⟫_ℂ‖ ≤ C * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * (1 + R')⁻¹ ^ M`. -/
theorem spectralGap_twoSided_commutator_bound {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    (hgap : HasMassGap F.U F.U_trans_cont m) (hvac : HasUniqueVacuum F) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u₁ v₁ u₂ v₂ : H} {R' : ℝ}, 0 < R' →
      ⟪F.Ω, u₁⟫_ℂ = 0 → ⟪F.Ω, v₁⟫_ℂ = 0 → ⟪F.Ω, u₂⟫_ℂ = 0 → ⟪F.Ω, v₂⟫_ℂ = 0 →
      (∀ t : ℝ, |t| < R' →
        ⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ =
          ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ) →
      ‖⟪u₁, v₁⟫_ℂ‖ ≤ C * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * (1 + R')⁻¹ ^ M := by
  obtain ⟨φ, C_J, hφ_cont, hφ_int, hφ_even, hCJ_nn, htail, hJ_bd, hJ_lim⟩ :=
    exists_spectralGap_kernel_1d hm
  obtain ⟨C_M, hCM_nn, hCM⟩ := htail M
  let C : ℝ := max 1 (C_M / (2 * Real.pi)) * (2 : ℝ) ^ M
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, fun {u₁ v₁ u₂ v₂ R'} hR' hu₁ hv₁ hu₂ hv₂ hcomm => ?_⟩
  by_cases hR1 : R' < 1
  · have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ M * (1 + R')⁻¹ ^ M := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    have hnorm1 : ‖⟪u₁, v₁⟫_ℂ‖ ≤ ‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖ :=
      (norm_inner_le_norm u₁ v₁).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    calc ‖⟪u₁, v₁⟫_ℂ‖ ≤ (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * 1 := by linarith
      _ ≤ (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * ((2 : ℝ) ^ M * (1 + R')⁻¹ ^ M) :=
          mul_le_mul_of_nonneg_left h1le (by positivity)
      _ ≤ C * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * (1 + R')⁻¹ ^ M := by
          have h1 : (2 : ℝ) ^ M ≤ C := by
            dsimp only [C]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
          have h2 : (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * ((2 : ℝ) ^ M * (1 + R')⁻¹ ^ M) =
              (2 : ℝ) ^ M * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * (1 + R')⁻¹ ^ M := by ring
          rw [h2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
  push Not at hR1
  have hpol_lim {u v : H} (hu : ⟪F.Ω, u⟫_ℂ = 0) (hv : ⟪F.Ω, v⟫_ℂ = 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
      Tendsto (fun δ : ℝ => ∫ t in {t : ℝ | δ ≤ |t|},
          (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
            ⟪u, F.U (poincareTrans (mkMomentum (s * t) 0)) v⟫_ℂ)
        (𝓝[>] 0) (𝓝 (((s / 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ)) := by
    have h1 := diag_spectralGap_tendsto F hm hgap hvac hφ_cont hφ_int hφ_even hCJ_nn (fun _ _ => hJ_bd) (fun _ => hJ_lim)
      (w := u + v) (by rw [inner_add_right, hu, hv, add_zero]) hs
    have h2 := diag_spectralGap_tendsto F hm hgap hvac hφ_cont hφ_int hφ_even hCJ_nn (fun _ _ => hJ_bd) (fun _ => hJ_lim)
      (w := u - v) (by rw [inner_sub_right, hu, hv, sub_zero]) hs
    have h3 := diag_spectralGap_tendsto F hm hgap hvac hφ_cont hφ_int hφ_even hCJ_nn (fun _ _ => hJ_bd) (fun _ => hJ_lim)
      (w := u + I • v) (by rw [inner_add_right, inner_smul_right, hu, hv, mul_zero, add_zero]) hs
    have h4 := diag_spectralGap_tendsto F hm hgap hvac hφ_cont hφ_int hφ_even hCJ_nn (fun _ _ => hJ_bd) (fun _ => hJ_lim)
      (w := u - I • v) (by rw [inner_sub_right, inner_smul_right, hu, hv, mul_zero, sub_zero]) hs
    have hcomb := (((h1.sub h2).sub (h3.const_mul I)).add (h4.const_mul I)).const_mul (1 / 4 : ℂ)
    have hlim_eq : (1 / 4 : ℂ) * ((((s / 2 : ℝ) : ℂ) * ⟪u + v, u + v⟫_ℂ - ((s / 2 : ℝ) : ℂ) * ⟪u - v, u - v⟫_ℂ) -
        I * (((s / 2 : ℝ) : ℂ) * ⟪u + I • v, u + I • v⟫_ℂ) +
        I * (((s / 2 : ℝ) : ℂ) * ⟪u - I • v, u - I • v⟫_ℂ)) = (((s / 2 : ℝ) : ℂ)) * ⟪u, v⟫_ℂ := by
      have hp := inner_linear_polarization (LinearMap.id : H →ₗ[ℂ] H) u v
      simp only [LinearMap.id_apply] at hp; rw [hp]; ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0 < δ := hδ
    have hmeas : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    have hint_uv (a b : H) : IntegrableOn (fun t : ℝ =>
        (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          ⟪a, F.U (poincareTrans (mkMomentum (s * t) 0)) b⟫_ℂ) {t : ℝ | δ ≤ |t|} volume := by
      have hker : IntegrableOn (fun t : ℝ => φ t / (2 * Real.pi * t)) {t : ℝ | δ ≤ |t|} volume :=
        (hφ_int.norm.const_mul (1 / (2 * Real.pi * δ))).integrableOn.mono'
          ((hφ_cont.continuousOn.div (continuous_const.mul continuous_id).continuousOn fun t ht =>
            mul_ne_zero (by positivity) (abs_pos.mp (lt_of_lt_of_le hδ0 ht))).aestronglyMeasurable hmeas)
          (ae_restrict_of_forall_mem hmeas fun t ht => by
            rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
              one_div_mul_eq_div, div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity))) (abs_nonneg _))
      have hcont_m : Continuous fun t : ℝ => ⟪a, F.U (poincareTrans (mkMomentum (s * t) 0)) b⟫_ℂ :=
        continuous_const.inner ((F.U_trans_cont b).comp (by unfold mkMomentum; fun_prop))
      exact (hker.norm.const_mul (‖a‖ * ‖b‖)).mono'
        (((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
          (hφ_cont.continuousOn.div (continuous_const.mul continuous_id).continuousOn fun t ht =>
            mul_ne_zero (by positivity) (abs_pos.mp (lt_of_lt_of_le hδ0 ht))) (Set.mapsTo_univ _ _))).mul
          hcont_m.continuousOn).aestronglyMeasurable hmeas)
        (ae_of_all _ fun t => by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, mul_comm (‖a‖ * ‖b‖)]
          exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map])) (norm_nonneg _))
    let f1 := fun t : ℝ => (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) * ⟪u + v, F.U (poincareTrans (mkMomentum (s * t) 0)) (u + v)⟫_ℂ
    let f2 := fun t : ℝ => (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) * ⟪u - v, F.U (poincareTrans (mkMomentum (s * t) 0)) (u - v)⟫_ℂ
    let f3 := fun t : ℝ => (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) * ⟪u + I • v, F.U (poincareTrans (mkMomentum (s * t) 0)) (u + I • v)⟫_ℂ
    let f4 := fun t : ℝ => (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) * ⟪u - I • v, F.U (poincareTrans (mkMomentum (s * t) 0)) (u - I • v)⟫_ℂ
    have hi1 : IntegrableOn f1 {t : ℝ | δ ≤ |t|} volume := hint_uv _ _
    have hi2 : IntegrableOn f2 {t : ℝ | δ ≤ |t|} volume := hint_uv _ _
    have hi3 : IntegrableOn f3 {t : ℝ | δ ≤ |t|} volume := hint_uv _ _
    have hi4 : IntegrableOn f4 {t : ℝ | δ ≤ |t|} volume := hint_uv _ _
    have h12 : IntegrableOn (fun t => f1 t - f2 t) {t : ℝ | δ ≤ |t|} volume := hi1.sub hi2
    have h3' : IntegrableOn (fun t => I * f3 t) {t : ℝ | δ ≤ |t|} volume := hi3.const_mul I
    have h4' : IntegrableOn (fun t => I * f4 t) {t : ℝ | δ ≤ |t|} volume := hi4.const_mul I
    have h123 : IntegrableOn (fun t => (f1 t - f2 t) - I * f3 t) {t : ℝ | δ ≤ |t|} volume := h12.sub h3'
    change (1 / 4 : ℂ) * ((((∫ t in {t : ℝ | δ ≤ |t|}, f1 t) - ∫ t in {t : ℝ | δ ≤ |t|}, f2 t) -
        I * ∫ t in {t : ℝ | δ ≤ |t|}, f3 t) + I * ∫ t in {t : ℝ | δ ≤ |t|}, f4 t) = _
    rw [← integral_sub hi1 hi2, ← integral_const_mul I f3, ← integral_const_mul I f4,
      ← integral_sub h12 h3', ← integral_add h123 h4', ← integral_const_mul]
    refine setIntegral_congr_fun hmeas fun t _ => ?_
    dsimp only [f1, f2, f3, f4]
    have hp := inner_linear_polarization (F.U (poincareTrans (mkMomentum (s * t) 0))).toLinearMap u v
    dsimp only [LinearIsometry.coe_toLinearMap] at hp; rw [hp]; ring
  have hlim1 := hpol_lim hu₁ hv₁ (Or.inl rfl)
  have hlim2 := hpol_lim hu₂ hv₂ (Or.inr rfl)
  have hlim_diff := hlim1.sub hlim2
  have hu12_eq : ⟪u₁, v₁⟫_ℂ = ⟪u₂, v₂⟫_ℂ := by
    have h0 := hcomm 0 (by simpa using hR')
    have hmk0 : mkMomentum 0 0 = 0 := by ext μ; fin_cases μ <;> simp [mkMomentum]
    simpa [hmk0, poincareTrans_zero] using h0
  have htarget_eq : (((1 / 2 : ℝ) : ℂ) * ⟪u₁, v₁⟫_ℂ - ((-1 / 2 : ℝ) : ℂ) * ⟪u₂, v₂⟫_ℂ) = ⟪u₁, v₁⟫_ℂ := by
    rw [hu12_eq]; push_cast; ring
  rw [htarget_eq] at hlim_diff
  have hint_diff {δ : ℝ} (hδ : 0 < δ) :
      IntegrableOn (fun t : ℝ => (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
        (⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
         ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ)) {t : ℝ | δ ≤ |t|} volume := by
    have hmeas : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    have hcont_d : Continuous fun t : ℝ =>
        ⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
        ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ :=
      (continuous_const.inner ((F.U_trans_cont v₁).comp (by unfold mkMomentum; fun_prop))).sub
        (continuous_const.inner ((F.U_trans_cont v₂).comp (by unfold mkMomentum; fun_prop)))
    exact ((hφ_int.norm.const_mul ((‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) / (2 * Real.pi * δ))).integrableOn).mono'
      (((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        (hφ_cont.continuousOn.div (continuous_const.mul continuous_id).continuousOn fun t ht =>
          mul_ne_zero (by positivity) (abs_pos.mp (lt_of_lt_of_le hδ ht))) (Set.mapsTo_univ _ _))).mul
        hcont_d.continuousOn).aestronglyMeasurable hmeas)
      (ae_restrict_of_forall_mem hmeas fun t ht => by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hbd1 : ‖⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
            ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ‖ ≤ ‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map]))
            ((norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map])))
        calc |φ t| / (2 * Real.pi * |t|) * _ ≤ |φ t| / (2 * Real.pi * δ) * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) :=
              mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                (mul_le_mul_of_nonneg_left ht (by positivity))) hbd1 (norm_nonneg _) (by positivity)
          _ = (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) / (2 * Real.pi * δ) * ‖φ t‖ := by rw [Real.norm_eq_abs]; ring)
  have hconst_ev : (fun δ : ℝ =>
      (∫ t in {t : ℝ | δ ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
        ⟪u₁, F.U (poincareTrans (mkMomentum (1 * t) 0)) v₁⟫_ℂ) -
      (∫ t in {t : ℝ | δ ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
        ⟪u₂, F.U (poincareTrans (mkMomentum (-1 * t) 0)) v₂⟫_ℂ)) =ᶠ[𝓝[>] 0]
      fun _ => ∫ t in {t : ℝ | R' ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
        (⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
         ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hR'] with δ ⟨hδ0, hδR⟩
    have hmeas_δ : MeasurableSet {t : ℝ | δ ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    have hsub_R : {t : ℝ | R' ≤ |t|} ⊆ {t : ℝ | δ ≤ |t|} := fun t ht => le_trans hδR.le ht
    have hsub_int : (∫ t in {t : ℝ | δ ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          ⟪u₁, F.U (poincareTrans (mkMomentum (1 * t) 0)) v₁⟫_ℂ) -
        (∫ t in {t : ℝ | δ ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          ⟪u₂, F.U (poincareTrans (mkMomentum (-1 * t) 0)) v₂⟫_ℂ) =
        ∫ t in {t : ℝ | δ ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          (⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
           ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ) := by
      have hint_term (a b : H) (s : ℝ) : IntegrableOn (fun t : ℝ =>
          (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
            ⟪a, F.U (poincareTrans (mkMomentum (s * t) 0)) b⟫_ℂ) {t : ℝ | δ ≤ |t|} volume :=
        ((hφ_int.norm.const_mul (‖a‖ * ‖b‖ / (2 * Real.pi * δ))).integrableOn).mono'
          (((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
            (hφ_cont.continuousOn.div (continuous_const.mul continuous_id).continuousOn fun t ht =>
              mul_ne_zero (by positivity) (abs_pos.mp (lt_of_lt_of_le hδ0 ht))) (Set.mapsTo_univ _ _))).mul
            (continuous_const.inner ((F.U_trans_cont b).comp (by unfold mkMomentum; fun_prop))).continuousOn).aestronglyMeasurable hmeas_δ)
          (ae_restrict_of_forall_mem hmeas_δ fun t ht => by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            calc |φ t| / (2 * Real.pi * |t|) * _ ≤ |φ t| / (2 * Real.pi * δ) * (‖a‖ * ‖b‖) :=
                  mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                    (mul_le_mul_of_nonneg_left ht (by positivity)))
                    ((norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map])) (norm_nonneg _) (by positivity)
              _ = ‖a‖ * ‖b‖ / (2 * Real.pi * δ) * ‖φ t‖ := by rw [Real.norm_eq_abs]; ring)
      rw [← integral_sub (hint_term u₁ v₁ 1) (hint_term u₂ v₂ (-1))]
      refine setIntegral_congr_fun hmeas_δ fun t _ => by simp only [one_mul, neg_mul, mul_sub]
    rw [hsub_int]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hmeas_δ.nullMeasurableSet hsub_R ?_
    refine ae_of_all _ fun t ⟨_, ht_lt⟩ => ?_
    have hlt : |t| < R' := lt_of_not_ge ht_lt
    simp [hcomm t hlt]
  have hexact : ⟪u₁, v₁⟫_ℂ = ∫ t in {t : ℝ | R' ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
      (⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
       ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ) :=
    tendsto_nhds_unique hlim_diff (tendsto_const_nhds.congr' hconst_ev.symm)
  rw [hexact]
  have hmeas_R : MeasurableSet {t : ℝ | R' ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
  have hR_conv : R'⁻¹ ^ M ≤ (2 : ℝ) ^ M * (1 + R')⁻¹ ^ M := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ M
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hR' (by positivity)]; linarith
  calc ‖∫ t in {t : ℝ | R' ≤ |t|}, (-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          (⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
           ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ)‖
      ≤ ∫ t in {t : ℝ | R' ≤ |t|}, ‖(-I * ((φ t / (2 * Real.pi * t) : ℝ) : ℂ)) *
          (⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
           ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in {t : ℝ | R' ≤ |t|}, ((‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) / (2 * Real.pi)) * |φ t| := by
        refine setIntegral_mono_on (hint_diff hR').norm (hφ_int.abs.const_mul _).integrableOn hmeas_R fun t ht => ?_
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have ht1 : 1 ≤ |t| := le_trans hR1 ht
        have hbd1 : ‖⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ -
            ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ‖ ≤ ‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map]))
            ((norm_inner_le_norm _ _).trans_eq (by rw [(F.U _).norm_map])))
        calc |φ t| / (2 * Real.pi * |t|) * _ ≤ |φ t| / (2 * Real.pi * 1) * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) :=
              mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                (mul_le_mul_of_nonneg_left ht1 (by positivity))) hbd1 (norm_nonneg _) (by positivity)
          _ = ((‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) / (2 * Real.pi)) * |φ t| := by ring
    _ = ((‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) / (2 * Real.pi)) * ∫ t in {t : ℝ | R' ≤ |t|}, |φ t| :=
        integral_const_mul _ _
    _ ≤ ((‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) / (2 * Real.pi)) * (C_M * R'⁻¹ ^ M) :=
        mul_le_mul_of_nonneg_left (hCM R' hR1) (by positivity)
    _ = (C_M / (2 * Real.pi)) * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * R'⁻¹ ^ M := by ring
    _ ≤ max 1 (C_M / (2 * Real.pi)) * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * ((2 : ℝ) ^ M * (1 + R')⁻¹ ^ M) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hR_conv (by positivity) (by positivity)
    _ = C * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * (1 + R')⁻¹ ^ M := by dsimp only [C]; ring

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
