/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyMasslessMeasure
import EverythingIsALie.Spacetime.Wigner.MackeyUnitaryCocycle

/-!
# Unitary-Operator-Valued Measurable Cocycle Reduction on `SL(2, ℂ) = C⁺ · ISO(2)`

Massless counterpart to `WignerMackeyUnitaryCocycle.lean` for arbitrary separable complex Hilbert
spaces `K` (`[NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]`),
using `StronglyMeasurable` with no `MeasurableSpace K` assumption:
1. Non-abelian `ISO(2)` a.e.-homomorphism lift and automatic strong continuity on locally compact
   `ISO(2) ≃ₜ Circle × ℂ` (`iso2_ae_hom_unitary_continuous`).
2. Jointly SOT-measurable cocycle extraction on `Lp K 2 lorentzNullMeasure`
   (`exists_joint_measurable_unitary_cocycle_null`).
3. Non-abelian massless unitary cocycle reduction (`massless_unitary_cocycle_reduction`).
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar MackeyMassless
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar MackeyMassless
noncomputable section

section MasslessUnitaryCocycle
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-! ### Section 1: Non-Abelian `ISO(2)` A.E.-Homomorphism Lift & Automatic Strong Continuity -/

private lemma integrable_iso2_gauss_sq :
    Integrable (fun h : ISO2 => Real.exp (-‖h.trans‖ ^ 2) ^ 2) iso2Haar := by
  have hC : Integrable (fun z : ℂ => Real.exp (-2 * ‖z‖ ^ 2)) (volume : Measure ℂ) := by
    have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).mul_prod
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2))
    refine (Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hprod).congr (ae_of_all _ fun z => ?_)
    change Real.exp (-2 * z.re ^ 2) * Real.exp (-2 * z.im ^ 2) = Real.exp (-2 * ‖z‖ ^ 2)
    rw [← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]; congr 1; ring
  have hprod : Integrable (fun p : Circle × ℂ => (1 : ℝ) * Real.exp (-2 * ‖p.2‖ ^ 2))
      (circleHaar.prod (volume : Measure ℂ)) := (integrable_const (1 : ℝ)).mul_prod hC
  refine (measurePreserving_iso2Homeo_symm.integrable_comp_of_integrable hprod).congr (ae_of_all _ fun h => ?_)
  change (1 : ℝ) * Real.exp (-2 * ‖h.trans‖ ^ 2) = Real.exp (-‖h.trans‖ ^ 2) ^ 2
  rw [one_mul, ← Real.exp_nat_mul]; congr 1; ring

private lemma iso2Haar_isLocallyFinite : IsLocallyFiniteMeasure iso2Haar := by
  refine ⟨fun g => ⟨iso2Homeo.symm ⁻¹' (Set.univ ×ˢ Metric.ball g.trans 1),
    ((isOpen_univ.prod Metric.isOpen_ball).preimage iso2Homeo.symm.continuous).mem_nhds
      ⟨trivial, Metric.mem_ball_self zero_lt_one⟩, ?_⟩⟩
  have hm : MeasurableSet ((Set.univ : Set Circle) ×ˢ Metric.ball g.trans (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_ball
  rw [measurePreserving_iso2Homeo_symm.measure_preimage hm.nullMeasurableSet, Measure.prod_prod,
    measure_univ, one_mul]
  exact measure_ball_lt_top

/-- **Non-Abelian `ISO(2)` A.E.-Homomorphism Lift & Automatic Strong Continuity:** Every
SOT-measurable map `σ : ISO2 → (K ≃ₗᵢ[ℂ] K)` satisfying `σ (h₁ * h₂) = σ h₁ * σ h₂` a.e. agrees
a.e. with a strongly continuous unitary representation `σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)`. -/
theorem iso2_ae_hom_unitary_continuous
    {σ : ISO2 → (K ≃ₗᵢ[ℂ] K)} (hσ_sm : ∀ v : K, StronglyMeasurable fun h : ISO2 => σ h v)
    (hσ_hom : ∀ᵐ p ∂(iso2Haar.prod iso2Haar), σ (p.1 * p.2) = σ p.1 * σ p.2) :
    ∃ σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K),
      (∀ᵐ h ∂iso2Haar, σ h = σ₀ h) ∧ (∀ v : K, Continuous fun h : ISO2 => σ₀ h v) := by
  have : Nonempty K := ⟨0⟩
  have : T2Space ISO2 := iso2Homeo.symm.isEmbedding.t2Space
  have : LocallyCompactSpace ISO2 := iso2Homeo.symm.isClosedEmbedding.locallyCompactSpace
  have : SigmaCompactSpace ISO2 := ⟨⟨fun n => iso2Homeo '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (n : ℝ)),
    fun n => (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (n : ℝ))).image iso2Homeo.continuous,
    Set.eq_univ_of_forall fun g => Set.mem_iUnion.mpr (by
      obtain ⟨n, hn⟩ := exists_nat_ge (dist g.trans (0 : ℂ))
      exact ⟨n, (g.angle, g.trans), ⟨trivial, Metric.mem_closedBall.mpr hn⟩, rfl⟩)⟩⟩
  have : IsLocallyFiniteMeasure iso2Haar := iso2Haar_isLocallyFinite
  have : iso2Haar.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let E : Set ISO2 := {u : ISO2 | ∀ᵐ v ∂iso2Haar, σ (u * v) = σ u * σ v}
  have hE_ae : ∀ᵐ u ∂iso2Haar, u ∈ E := Measure.ae_ae_of_ae_prod hσ_hom
  have hshift (g : ISO2) : ∀ᵐ x ∂iso2Haar, g * x ∈ E :=
    (measurePreserving_mul_left iso2Haar g).quasiMeasurePreserving.ae hE_ae
  have hex (g : ISO2) : ∃ x : ISO2, x ∈ E ∧ g * x ∈ E := (hE_ae.and (hshift g)).exists
  have hwd (g x₁ x₂ : ISO2) (hx₁ : x₁ ∈ E) (hgx₁ : g * x₁ ∈ E) (hx₂ : x₂ ∈ E) (hgx₂ : g * x₂ ∈ E) :
      σ (g * x₁) * (σ x₁)⁻¹ = σ (g * x₂) * (σ x₂)⁻¹ := by
    have hx₁' : ∀ᵐ v ∂iso2Haar, σ (x₁ * v) = σ x₁ * σ v := hx₁
    have hgx₁' : ∀ᵐ v ∂iso2Haar, σ (g * x₁ * v) = σ (g * x₁) * σ v := hgx₁
    have h2 := (measurePreserving_mul_left iso2Haar (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hx₂
    have hg2 := (measurePreserving_mul_left iso2Haar (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hgx₂
    obtain ⟨y, hy1, hgy1, hy2, hgy2⟩ := (hx₁'.and (hgx₁'.and (h2.and hg2))).exists
    rw [show x₂ * (x₂⁻¹ * x₁ * y) = x₁ * y by group] at hy2
    rw [show g * x₂ * (x₂⁻¹ * x₁ * y) = g * x₁ * y by group] at hgy2
    calc σ (g * x₁) * (σ x₁)⁻¹ = (σ (g * x₁) * σ y) * (σ x₁ * σ y)⁻¹ := by group
      _ = σ (g * x₁ * y) * (σ (x₁ * y))⁻¹ := by rw [← hgy1, ← hy1]
      _ = (σ (g * x₂) * σ (x₂⁻¹ * x₁ * y)) * (σ x₂ * σ (x₂⁻¹ * x₁ * y))⁻¹ := by rw [hgy2, hy2]
      _ = σ (g * x₂) * (σ x₂)⁻¹ := by group
  let σ₀Fun (g : ISO2) : K ≃ₗᵢ[ℂ] K := σ (g * (hex g).choose) * (σ (hex g).choose)⁻¹
  have hσ₀_eq (g x : ISO2) (hx : x ∈ E) (hgx : g * x ∈ E) : σ₀Fun g = σ (g * x) * (σ x)⁻¹ :=
    hwd g (hex g).choose x (hex g).choose_spec.1 (hex g).choose_spec.2 hx hgx
  let σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K) :=
    { toFun := σ₀Fun
      map_one' := by obtain ⟨x, hx⟩ := hE_ae.exists; rw [hσ₀_eq 1 x hx (by simpa using hx), one_mul, mul_inv_cancel]
      map_mul' := fun g₁ g₂ => by
        obtain ⟨x, hx, hg₂x, hg₁₂x⟩ := (hE_ae.and ((hshift g₂).and (hshift (g₁ * g₂)))).exists
        rw [hσ₀_eq (g₁ * g₂) x hx hg₁₂x, hσ₀_eq g₁ (g₂ * x) hg₂x (by simpa [mul_assoc] using hg₁₂x),
          hσ₀_eq g₂ x hx hg₂x, mul_assoc]; group }
  have hσ_ae : ∀ᵐ h ∂iso2Haar, σ h = σ₀ h := hE_ae.mono fun g hg => by
    obtain ⟨x, hx, hgx, hmul⟩ := (hE_ae.and ((hshift g).and hg)).exists
    change σ g = σ₀Fun g; rw [hσ₀_eq g x hx hgx, hmul, mul_inv_cancel_right]
  have hσ₀_aem (v : K) : AEStronglyMeasurable (fun h : ISO2 => σ₀ h v) iso2Haar :=
    (hσ_sm v).aestronglyMeasurable.congr (hσ_ae.mono fun h hh => by dsimp only; rw [hh])
  let Vc : Submodule ℂ K :=
    { carrier := {w : K | Continuous fun g : ISO2 => σ₀ g w}
      add_mem' := fun {a b} ha hb => by change Continuous fun g : ISO2 => σ₀ g (a + b); simp_rw [map_add]; exact ha.add hb
      zero_mem' := by change Continuous fun g : ISO2 => σ₀ g 0; simp_rw [map_zero]; exact continuous_const
      smul_mem' := fun c {a} ha => by change Continuous fun g : ISO2 => σ₀ g (c • a); simp_rw [map_smul]; exact continuous_const.smul ha }
  have hVc_closed : IsClosed (Vc : Set K) := isSeqClosed_iff_isClosed.mp fun u w hu hlim => by
    have hunif : TendstoUniformly (fun n (g : ISO2) => σ₀ g (u n)) (fun g : ISO2 => σ₀ g w) atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn g => ?_⟩
        rw [dist_eq_norm, ← map_sub, (σ₀ g).norm_map, ← dist_eq_norm, dist_comm]; exact hN n hn
    exact hunif.continuous (Filter.Eventually.of_forall fun n => hu n).frequently
  have hint_cc {f : ISO2 → ℂ} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (v : K) (g : ISO2) :
      Integrable (fun h : ISO2 => f (g⁻¹ * h) • σ₀ h v) iso2Haar := by
    obtain ⟨C, hC⟩ := hf_supp.exists_bound_of_continuous hf_cont
    let Kg : Set ISO2 := (g * ·) '' tsupport f
    have hKg_comp : IsCompact Kg := hf_supp.image (continuous_const_mul g)
    have hdom : Integrable (Kg.indicator fun _ => C * ‖v‖) iso2Haar :=
      (integrableOn_const (hs := hKg_comp.measure_lt_top.ne)).integrable_indicator hKg_comp.isClosed.measurableSet
    refine hdom.mono' ((hf_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul (hσ₀_aem v)) (ae_of_all _ fun h => ?_)
    rw [norm_smul, (σ₀ h).norm_map]
    by_cases hh : h ∈ Kg
    · rw [Set.indicator_of_mem hh]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v)
    · rw [Set.indicator_of_notMem hh]
      have h0 : f (g⁻¹ * h) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hh ⟨g⁻¹ * h, hm, mul_inv_cancel_left g h⟩
      simp [h0]
  have hconv_mem {f : ISO2 → ℂ} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (v : K) :
      (∫ h : ISO2, f h • σ₀ h v ∂iso2Haar) ∈ Vc := by
    obtain ⟨C, hC⟩ := hf_supp.exists_bound_of_continuous hf_cont
    have hact (g : ISO2) : σ₀ g (∫ h : ISO2, f h • σ₀ h v ∂iso2Haar) = ∫ h : ISO2, f (g⁻¹ * h) • σ₀ h v ∂iso2Haar := by
      have hcomm := (σ₀ g).toLinearIsometry.toContinuousLinearMap.integral_comp_comm (by simpa using hint_cc hf_supp hf_cont v 1)
      change ∫ h : ISO2, σ₀ g (f h • σ₀ h v) ∂iso2Haar = σ₀ g (∫ h : ISO2, f h • σ₀ h v ∂iso2Haar) at hcomm
      rw [← hcomm, ← integral_mul_left_eq_self (fun h : ISO2 => f (g⁻¹ * h) • σ₀ h v) g]
      refine integral_congr_ae (ae_of_all _ fun h => ?_); dsimp only; rw [inv_mul_cancel_left, map_smul]; congr 1; rw [map_mul]; rfl
    change Continuous fun g : ISO2 => σ₀ g (∫ h : ISO2, f h • σ₀ h v ∂iso2Haar); simp_rw [hact]
    refine continuous_iff_seqContinuous.mpr fun g g₀ hg => ?_
    let K' : Set ISO2 := (fun p : ISO2 × ISO2 => p.1 * p.2) '' (insert g₀ (Set.range g) ×ˢ tsupport f)
    have hK'_comp : IsCompact K' := (hg.isCompact_insert_range.prod hf_supp).image continuous_mul
    have hdom : Integrable (K'.indicator fun _ => C * ‖v‖) iso2Haar :=
      (integrableOn_const (hs := hK'_comp.measure_lt_top.ne)).integrable_indicator hK'_comp.isClosed.measurableSet
    refine tendsto_integral_of_dominated_convergence (K'.indicator fun _ => C * ‖v‖)
      (fun n => (hint_cc hf_supp hf_cont v (g n)).aestronglyMeasurable) hdom (fun n => ae_of_all _ fun h => ?_)
      (ae_of_all _ fun h => ((hf_cont.comp (continuous_inv.mul continuous_const)).tendsto g₀ |>.comp hg).smul tendsto_const_nhds)
    rw [norm_smul, (σ₀ h).norm_map]
    by_cases hh : h ∈ K'
    · rw [Set.indicator_of_mem hh]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v)
    · rw [Set.indicator_of_notMem hh]
      have h0 : f ((g n)⁻¹ * h) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hh ⟨(g n, (g n)⁻¹ * h), ⟨Set.mem_insert_of_mem g₀ ⟨n, rfl⟩, hm⟩, mul_inv_cancel_left (g n) h⟩
      simp [h0]
  have : CompleteSpace Vc := hVc_closed.completeSpace_coe
  have : Vc.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vc
  have hVc_orth : Vcᗮ = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    let ρ : ISO2 → ℝ := fun h => Real.exp (-‖h.trans‖ ^ 2)
    have hρ_cont : Continuous ρ := Real.continuous_exp.comp ((continuous_norm.comp continuous_iso2_trans).pow 2).neg
    have hae_inner (v : K) : ∀ᵐ h ∂iso2Haar, ⟪u, σ₀ h v⟫_ℂ = 0 := by
      let φ : ISO2 → ℂ := fun h => (ρ h : ℂ) * ⟪u, σ₀ h v⟫_ℂ
      have hφ_aem : AEStronglyMeasurable φ iso2Haar :=
        (Complex.continuous_ofReal.comp hρ_cont).aestronglyMeasurable.mul
          ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk (hσ₀_aem v)))
      have hφ_mem : MemLp φ 2 iso2Haar := (memLp_two_iff_integrable_sq_norm hφ_aem).mpr (by
        refine (integrable_iso2_gauss_sq.const_mul ((‖u‖ * ‖v‖) ^ 2)).mono' (hφ_aem.norm.pow 2) (ae_of_all _ fun h => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_comm (ρ h ^ 2)]
        have hle : ‖⟪u, σ₀ h v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by simpa [(σ₀ h).norm_map] using norm_inner_le_norm u (σ₀ h v)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _))
      have horth_cc {g : ISO2 → ℂ} (hg_supp : HasCompactSupport g) (hg_cont : Continuous g) (hg_mem : MemLp g 2 iso2Haar) :
          ⟪hg_mem.toLp g, hφ_mem.toLp φ⟫_ℂ = 0 := by
        let gρ : ISO2 → ℂ := fun h => star (g h) * (ρ h : ℂ)
        have hgρ_supp : HasCompactSupport gρ := (hg_supp.comp_left (star_zero ℂ)).mul_right
        have hgρ_cont : Continuous gρ := (continuous_star.comp hg_cont).mul (Complex.continuous_ofReal.comp hρ_cont)
        have h0 : ⟪u, ∫ h : ISO2, gρ h • σ₀ h v ∂iso2Haar⟫_ℂ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (hconv_mem hgρ_supp hgρ_cont v) hu
        have hcomm := (innerSL ℂ u).integral_comp_comm (by simpa using hint_cc hgρ_supp hgρ_cont v 1)
        simp only [innerSL_apply_apply, inner_smul_right] at hcomm
        rw [L2.inner_def, ← h0, ← hcomm]; refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp, hφ_mem.coeFn_toLp] with h h1 h2
        rw [h1, h2]; simp only [RCLike.inner_apply, Complex.star_def, gρ, φ]; ring
      have hlp0 : hφ_mem.toLp φ = 0 := by
        by_contra hne
        have hpos : 0 < ‖hφ_mem.toLp φ‖ := norm_pos_iff.mpr hne
        obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
          (Lp.memLp (hφ_mem.toLp φ)).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
            (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne'
        have hdist : ‖hφ_mem.toLp φ - hg_mem.toLp g‖ ≤ ‖hφ_mem.toLp φ‖ / 2 := by
          have hnorm : ‖hφ_mem.toLp φ - hg_mem.toLp g‖ = (eLpNorm ((hφ_mem.toLp φ : ISO2 → ℂ) - g) 2 iso2Haar).toReal := by
            rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (hφ_mem.toLp φ) (hg_mem.toLp g), hg_mem.coeFn_toLp] with h hsub hg; rw [hsub, Pi.sub_apply, hg]; rfl
          rw [hnorm]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist).trans_eq (ENNReal.toReal_ofReal (half_pos hpos).le)
        have hsq : ‖hφ_mem.toLp φ‖ ^ 2 ≤ (‖hφ_mem.toLp φ‖ / 2) * ‖hφ_mem.toLp φ‖ := by
          have hi : ⟪hφ_mem.toLp φ, hφ_mem.toLp φ⟫_ℂ = ⟪hφ_mem.toLp φ - hg_mem.toLp g, hφ_mem.toLp φ⟫_ℂ := by
            rw [inner_sub_left, horth_cc hg_supp hg_cont hg_mem, sub_zero]
          have hnorm_sq : ‖hφ_mem.toLp φ‖ ^ 2 = ‖⟪hφ_mem.toLp φ, hφ_mem.toLp φ⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
          rw [hnorm_sq, hi]; exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
        nlinarith
      filter_upwards [hφ_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 iso2Haar] with h h1 h2
      rw [hlp0] at h1
      exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
    obtain ⟨h₀, hh₀⟩ := (ae_all_iff.mpr fun n => hae_inner (d n)).exists
    have hall : (fun w : K => ⟪u, σ₀ h₀ w⟫_ℂ) = 0 :=
      hd.equalizer (Continuous.inner continuous_const (σ₀ h₀).continuous) continuous_const (funext hh₀)
    simpa [(σ₀ h₀).apply_symm_apply] using congr_fun hall ((σ₀ h₀).symm u)
  have hVc_top : Vc = ⊤ := by rw [← Vc.orthogonal_orthogonal, hVc_orth, Submodule.bot_orthogonal_eq_top]
  exact ⟨σ₀, hσ_ae, fun v => show v ∈ Vc by rw [hVc_top]; trivial⟩

/-! ### Section 2: Jointly SOT-Measurable Massless Cocycle Representative -/

omit [CompleteSpace K] in
private lemma countable_of_orthonormal_null {ι : Type*} {v : ι → K} (hv : Orthonormal ℂ v) : Countable ι := by
  have : Nonempty K := ⟨0⟩; obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  have hex (i : ι) : ∃ n : ℕ, d n ∈ Metric.ball (v i) (1 / 2) :=
    hd.exists_mem_open Metric.isOpen_ball ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  let f : ι → ℕ := fun i => (hex i).choose
  refine Function.Injective.countable (f := f) fun i j hij => ?_; by_contra hne
  have hdist : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) (d (f i)) + dist (d (f i)) (v j) := dist_triangle _ _ _
      _ = dist (d (f i)) (v i) + dist (d (f j)) (v j) := by rw [dist_comm (v i), hij]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp (hex i).choose_spec) (Metric.mem_ball.mp (hex j).choose_spec)
      _ = 1 := by norm_num
  have hnorm_sq : ‖v i - v j‖ ^ 2 = 2 := by rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hne]; norm_num
  rw [dist_eq_norm] at hdist; nlinarith [norm_nonneg (v i - v j)]

private lemma hasSum_encodable_tendsto_null {ι : Type*} [Encodable ι] {E : Type*} [NormedAddCommGroup E]
    {g : ι → E} {a : E} (hg : HasSum g a) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Option.elim (Encodable.decode₂ ι n) 0 g) atTop (nhds a) := by
  refine HasSum.tendsto_sum_nat ((Function.Injective.hasSum_iff (Encodable.encode_injective (α := ι)) ?_).mp ?_)
  · intro n hn; cases h : Encodable.decode₂ ι n with
    | none => rfl
    | some i => exact absurd ⟨i, Encodable.decode₂_eq_some.mp h⟩ hn
  · exact hg.congr_fun fun i => by simp [Encodable.decode₂_encode]

private lemma parseval_tsum_enorm_null {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : Type*} (bH : HilbertBasis w ℂ H) (x : H) {c : w → ℂ} (hc : ∀ i, ⟪bH i, x⟫_ℂ = c i) :
    ∑' i : w, ‖c i‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hre := Complex.reCLM.hasSum (bH.hasSum_inner_mul_inner x x)
  rw [show Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 by change (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2; rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]] at hre
  have hpars : HasSum (fun i : w => ‖c i‖ ^ 2) (‖x‖ ^ 2) := hre.congr_fun fun i => by
    change ‖c i‖ ^ 2 = (⟪x, bH i⟫_ℂ * ⟪bH i, x⟫_ℂ).re
    rw [← inner_conj_symm x (bH i), hc i, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hpars.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hpars.summable]
  exact tsum_congr fun i => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [SeparableSpace K] in
private lemma orthonormal_complete_of_parseval_null {w : Type*} (b : HilbertBasis w ℂ K) {v : w → K}
    (hv : Orthonormal ℂ v) (hp : ∀ j : w, ∑' i : w, ‖⟪v i, b j⟫_ℂ‖ₑ ^ 2 = 1) :
    ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
  let S : Submodule ℂ K := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hS_closed : IsClosed (S : Set K) := (Submodule.span ℂ (Set.range v)).isClosed_topologicalClosure
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let vS : w → S := fun i => ⟨v i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hspS : ⊤ ≤ (Submodule.span ℂ (Set.range vS)).topologicalClosure := by
    intro ⟨x, hx⟩ _; change (⟨x, hx⟩ : S) ∈ closure (Submodule.span ℂ (Set.range vS) : Set S)
    rw [mem_closure_iff]; intro U hU hxU; obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨y, hyV, hy_span⟩ := mem_closure_iff.mp hx V hV hxU
    have hyS : y ∈ S := Submodule.le_topologicalClosure _ hy_span
    rw [show Submodule.span ℂ (Set.range v) = (Submodule.span ℂ (Set.range vS)).map S.subtype by rw [Submodule.map_span, ← Set.range_comp]; rfl] at hy_span
    obtain ⟨z, hz, hzy⟩ := hy_span; exact ⟨⟨y, hyS⟩, hyV, (show (⟨y, hyS⟩ : S) = z from Subtype.ext hzy.symm) ▸ hz⟩
  let bS : HilbertBasis w ℂ S := HilbertBasis.mk ⟨fun i => hv.1 i, fun {i j} hij => hv.2 hij⟩ hspS
  have hbj_mem (j : w) : b j ∈ S := by
    let p : S := ⟨S.starProjection (b j), Submodule.starProjection_apply_mem S (b j)⟩
    have hinner (i : w) : ⟪bS i, p⟫_ℂ = ⟪v i, b j⟫_ℂ := by
      have hbi : (bS i : K) = v i := congr_arg Subtype.val (congr_fun (HilbertBasis.coe_mk _ hspS) i)
      have horth : ⟪v i, b j - (p : K)⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal
        (Submodule.le_topologicalClosure (Submodule.span ℂ (Set.range v)) (Submodule.subset_span ⟨i, rfl⟩))
        (Submodule.sub_starProjection_mem_orthogonal (K := S) (b j))
      change ⟪(bS i : K), (p : K)⟫_ℂ = ⟪v i, b j⟫_ℂ; rw [hbi]; rw [inner_sub_right] at horth; exact (sub_eq_zero.mp horth).symm
    have hp_sq : ‖(p : K)‖ ^ 2 = 1 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) zero_le_one).mp
      (by simpa [hp j] using (parseval_tsum_enorm_null bS p hinner).symm)
    have hpyth : ‖b j‖ ^ 2 = ‖(p : K)‖ ^ 2 + ‖b j - (p : K)‖ ^ 2 := by
      have horth : ⟪(p : K), b j - (p : K)⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal p.2 (Submodule.sub_starProjection_mem_orthogonal (K := S) (b j))
      conv_lhs => rw [show b j = (p : K) + (b j - (p : K)) by abel, norm_add_sq (𝕜 := ℂ), horth]; simp
    have hdiff0 : b j - (p : K) = 0 := norm_eq_zero.mp (by nlinarith [b.orthonormal.1 j, norm_nonneg (b j - (p : K))])
    rw [sub_eq_zero.mp hdiff0]; exact p.2
  calc (⊤ : Submodule ℂ K) ≤ (Submodule.span ℂ (Set.range b)).topologicalClosure := by rw [b.dense_span]
    _ ≤ S.topologicalClosure := Submodule.topologicalClosure_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hbj_mem))
    _ = S := hS_closed.submodule_topologicalClosure_eq

private lemma exists_joint_measurable_unitary_cocycle_null
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure] fun q => α A q (φ (boostSpatialNull A⁻¹ q))) :
    ∃ αm : SL2C × (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K),
      (∀ v : K, StronglyMeasurable fun p => αm p v) ∧ ∀ A : SL2C, ∀ᵐ q ∂lorentzNullMeasure, αm (A, q) = α A q := by
  classical
  let μ := lorentzNullMeasure; obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ K
  have : Countable w := countable_of_orthonormal_null b.orthonormal; let _ : Encodable w := Encodable.ofCountable w
  have hwave (i : w) : MemLp (fun q => nullWaveFn q • b i) 2 μ := by
    refine ⟨(continuous_nullWaveFn.smul continuous_const).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_congr_norm_ae (g := nullWaveFn) (ae_of_all _ fun q => by rw [norm_smul, b.orthonormal.1 i, mul_one])]
    exact nullWaveFn_memLp.2
  have hex_V (i : w) : ∃ Vi : SL2C × (Fin 3 → ℝ) → K, StronglyMeasurable Vi ∧ ∀ A : SL2C, ∀ᵐ q ∂μ, Vi (A, q) = α A q (b i) := by
    obtain ⟨F, hF_sm, hF_ae⟩ := continuous_lp_joint_measurable_hilb (hU'_cont ((hwave i).toLp _))
    have hden_sm : StronglyMeasurable fun p : SL2C × (Fin 3 → ℝ) => (nullWaveFn (boostSpatialNull p.1⁻¹ p.2))⁻¹ :=
      (continuous_nullWaveFn.comp (continuous_boostSpatialNull_joint.comp
        ((continuous_inv.comp continuous_fst).prodMk continuous_snd))).measurable.inv.stronglyMeasurable
    refine ⟨fun p => (nullWaveFn (boostSpatialNull p.1⁻¹ p.2))⁻¹ • F p, hden_sm.smul hF_sm, fun A => ?_⟩
    filter_upwards [hF_ae A, hU'_rot A ((hwave i).toLp _), ae_ne_zero_null,
      (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (hwave i).coeFn_toLp] with q h1 h2 hq0 h3
    simp only [Function.comp_apply] at h3
    have hne : nullWaveFn (boostSpatialNull A⁻¹ q) ≠ 0 := by
      simp only [nullWaveFn]
      exact Complex.ofReal_ne_zero.mpr (mul_pos (lightConeEnergy_pos (boostSpatialNull_ne_zero A⁻¹ hq0)) (Real.exp_pos _)).ne'
    rw [h1, h2, h3, map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  choose V hV_sm hV_ae using hex_V
  let Good : Set (SL2C × (Fin 3 → ℝ)) :=
    {p | (∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0) ∧ ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1}
  have hGood_m : MeasurableSet Good := by
    refine (?_ : MeasurableSet {p | ∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0}).inter
      (?_ : MeasurableSet {p | ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1})
    · rw [show {p | ∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0} = ⋂ i : w, ⋂ j : w, {p | ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0} by ext p; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable ((hV_sm i).prodMk (hV_sm j))).measurable measurable_const
    · rw [show {p | ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1} = ⋂ j : w, {p | ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1} by ext p; simp]
      exact MeasurableSet.iInter fun j => measurableSet_eq_fun
        (Measurable.tsum fun i => (((continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable ((hV_sm i).prodMk stronglyMeasurable_const)).enorm).pow_const 2) measurable_const
  let bp (p : SL2C × (Fin 3 → ℝ)) (hp : p ∈ Good) : HilbertBasis w ℂ K :=
    HilbertBasis.mk (orthonormal_iff_ite.mpr hp.1) (orthonormal_complete_of_parseval_null b (orthonormal_iff_ite.mpr hp.1) hp.2)
  let αm : SL2C × (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K) := fun p => if hp : p ∈ Good then b.repr.trans (bp p hp).repr.symm else 1
  have hαm_on_good (p : SL2C × (Fin 3 → ℝ)) (hp : p ∈ Good) (v : K) : HasSum (fun i : w => b.repr v i • V i p) (αm p v) := by
    have h1 : αm p v = (bp p hp).repr.symm (b.repr v) := by simp [αm, hp]
    refine ((bp p hp).hasSum_repr (αm p v)).congr_fun fun i => ?_
    rw [h1, (bp p hp).repr.apply_symm_apply, congr_fun (HilbertBasis.coe_mk (orthonormal_iff_ite.mpr hp.1) _) i]
  refine ⟨αm, fun v => ?_, fun A => ?_⟩
  · let part : ℕ → SL2C × (Fin 3 → ℝ) → K := fun N p =>
      if p ∈ Good then ∑ n ∈ Finset.range N, Option.elim (Encodable.decode₂ w n) 0 fun i => b.repr v i • V i p else v
    have hpart_sm (N : ℕ) : StronglyMeasurable (part N) :=
      StronglyMeasurable.ite hGood_m (Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ => by
        cases Encodable.decode₂ w n with | none => exact stronglyMeasurable_const | some i => exact stronglyMeasurable_const.smul (hV_sm i))
        stronglyMeasurable_const
    refine stronglyMeasurable_of_tendsto atTop hpart_sm (tendsto_pi_nhds.mpr fun p => ?_)
    by_cases hp : p ∈ Good
    · simp only [part, if_pos hp]; exact hasSum_encodable_tendsto_null (hαm_on_good p hp v)
    · simp only [part, if_neg hp, αm, dif_neg hp, LinearIsometryEquiv.coe_one, id_eq]; exact tendsto_const_nhds
  · filter_upwards [ae_all_iff.mpr fun i => hV_ae i A] with q hq
    have hgood : (A, q) ∈ Good := by
      refine ⟨fun i j => by rw [hq i, hq j, (α A q).inner_map_map]; exact orthonormal_iff_ite.mp b.orthonormal i j, fun j => ?_⟩
      have hi (i : w) : ⟪b i, (α A q).symm (b j)⟫_ℂ = ⟪V i (A, q), b j⟫_ℂ := by
        rw [hq i]; conv_lhs => rw [← (α A q).inner_map_map (b i) ((α A q).symm (b j)), (α A q).apply_symm_apply]
      rw [parseval_tsum_enorm_null b ((α A q).symm (b j)) hi, (α A q).symm.norm_map, b.orthonormal.1 j]; simp
    refine LinearIsometryEquiv.ext fun v => (hαm_on_good (A, q) hgood v).unique
      (((b.hasSum_repr v).map (α A q).toLinearIsometry.toContinuousLinearMap (α A q).continuous).congr_fun fun i => by simp [hq i])

/-! ### Section 3: Non-Abelian Massless Unitary Cocycle Reduction -/

private lemma measurePreserving_reassoc_sl2_iso2' :
    MeasurePreserving (fun p : SL2C × (ISO2 × SL2C) => (p.2.1, (p.1, p.2.2)))
      (sl2NullMeasure.prod (iso2Haar.prod sl2NullMeasure)) (iso2Haar.prod (sl2NullMeasure.prod sl2NullMeasure)) := by
  have : SigmaFinite sl2NullMeasure := sigmaFinite_sl2NullMeasure; let μS := sl2NullMeasure
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    (measurePreserving_prodAssoc iso2Haar μS μS).comp
      (((Measure.measurePreserving_swap (μ := μS) (ν := iso2Haar)).prod (MeasurePreserving.id μS)).comp
        (measurePreserving_prodAssoc μS iso2Haar μS).symm)

private lemma measurePreserving_reassoc_iso2_mom' :
    MeasurePreserving (fun p : ISO2 × ((Fin 3 → ℝ) × ISO2) => ((p.2.1, p.1), p.2.2))
      (iso2Haar.prod (lorentzNullMeasure.prod iso2Haar)) ((lorentzNullMeasure.prod iso2Haar).prod iso2Haar) := by
  let μ := lorentzNullMeasure
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    ((Measure.measurePreserving_swap (μ := iso2Haar) (ν := μ)).prod (MeasurePreserving.id iso2Haar)).comp
      (measurePreserving_prodAssoc iso2Haar μ iso2Haar).symm

private lemma qmp_prod_left_null' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → α} (hf : Measure.QuasiMeasurePreserving f μ μ) :
    Measure.QuasiMeasurePreserving (fun p : α × β => (f p.1, p.2)) (μ.prod ν) (μ.prod ν) :=
  ⟨hf.measurable.prodMap measurable_id, by
    rw [show (fun p : α × β => (f p.1, p.2)) = Prod.map f id from rfl,
      ← Measure.map_prod_map μ ν hf.measurable measurable_id, Measure.map_id]
    exact hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl⟩

private lemma factor_sl2_unitary_by_iso2
    {F : SL2C → (K ≃ₗᵢ[ℂ] K)} (hF_sm : ∀ w : K, StronglyMeasurable fun C : SL2C => F C w)
    {σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)} (hσ₀_cont : ∀ w : K, Continuous fun h : ISO2 => σ₀ h w)
    (hF_σ₀ : ∀ᵐ h ∂iso2Haar, ∀ᵐ D ∂sl2NullMeasure, F (D * iso2ToSL2C h) = (σ₀ h)⁻¹ * F D) :
    ∃ u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K), (∀ w : K, StronglyMeasurable fun q => u q w) ∧
      ∀ᵐ C ∂sl2NullMeasure, F C = (σ₀ (masslessWignerISO2 C masslessBase))⁻¹ * (u (boostSpatialNull C nullBaseSpatial))⁻¹ := by
  let μ := lorentzNullMeasure
  let H : SL2C → (K ≃ₗᵢ[ℂ] K) := fun C => σ₀ (nullPolarInv C).2 * F C
  have hH_sm : ∀ w : K, StronglyMeasurable fun C : SL2C => H C w :=
    stronglyMeasurable_unitary_mul (fun w => (hσ₀_cont w).stronglyMeasurable.comp_measurable (measurable_snd.comp measurable_nullPolarInv)) hF_sm
  have hH_right : ∀ᵐ h ∂iso2Haar, ∀ᵐ p ∂(μ.prod iso2Haar), H (nullPolar (p.1, p.2 * h)) = H (nullPolar p) := by
    refine hF_σ₀.mono fun h hh => ?_
    filter_upwards [measurePreserving_nullPolar.quasiMeasurePreserving.ae hh,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := iso2Haar)).ae ae_ne_zero_null] with p hp hp0
    rcases p with ⟨q, g⟩
    have hp' : F (nullPolar (q, g * h)) = (σ₀ h)⁻¹ * F (nullPolar (q, g)) := by
      rw [nullPolar_mul_right_iso2] at hp; exact hp
    change σ₀ (nullPolarInv (nullPolar (q, g * h))).2 * F (nullPolar (q, g * h)) =
      σ₀ (nullPolarInv (nullPolar (q, g))).2 * F (nullPolar (q, g))
    rw [nullPolarInv_nullPolar hp0 (g * h), nullPolarInv_nullPolar hp0 g, hp', map_mul, mul_assoc, ← mul_assoc (σ₀ h), mul_inv_cancel, one_mul]
  have hS1_m : MeasurableSet {x : ISO2 × ((Fin 3 → ℝ) × ISO2) | H (nullPolar (x.2.1, x.2.2 * x.1)) = H (nullPolar x.2)} :=
    measurableSet_unitary_eq
      (fun w => (hH_sm w).comp_measurable (measurable_nullPolar.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).mul measurable_fst))))
      (fun w => (hH_sm w).comp_measurable (measurable_nullPolar.comp measurable_snd))
  have hH_swap : ∀ᵐ p ∂(μ.prod iso2Haar), ∀ᵐ w ∂iso2Haar, H (nullPolar (p.1, w)) = H (nullPolar p) :=
    ((Measure.ae_ae_comm (μ := iso2Haar) (ν := μ.prod iso2Haar) hS1_m).mp hH_right).mono fun p hp =>
      ((measurePreserving_mul_left iso2Haar p.2⁻¹).quasiMeasurePreserving.ae hp).mono fun w hw => by
        have hw' : H (nullPolar (p.1, p.2 * (p.2⁻¹ * w))) = H (nullPolar p) := hw
        rwa [mul_inv_cancel_left] at hw'
  have hS2_m : MeasurableSet {x : ((Fin 3 → ℝ) × ISO2) × ISO2 | H (nullPolar (x.1.1, x.2)) = H (nullPolar x.1)} :=
    measurableSet_unitary_eq
      (fun w => (hH_sm w).comp_measurable (measurable_nullPolar.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      (fun w => (hH_sm w).comp_measurable (measurable_nullPolar.comp measurable_fst))
  obtain ⟨h₀, hh₀⟩ := (Measure.ae_ae_of_ae_prod (measurePreserving_reassoc_iso2_mom'.quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hS2_m).mpr hH_swap))).exists
  let u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K) := fun q => (H (nullPolar (q, h₀)))⁻¹
  refine ⟨u, stronglyMeasurable_unitary_inv (fun w => (hH_sm w).comp_measurable (measurable_nullPolar.comp (measurable_id.prodMk measurable_const))),
    (measurePreserving_nullPolarInv.quasiMeasurePreserving.ae hh₀).mono fun C hC => ?_⟩
  have hC' : H (nullPolar (nullPolarInv C)) = H (nullPolar ((nullPolarInv C).1, h₀)) := hC
  rw [nullPolar_nullPolarInv] at hC'
  have hHC : σ₀ (masslessWignerISO2 C masslessBase) * F C = (u (boostSpatialNull C nullBaseSpatial))⁻¹ := by
    dsimp [u]; rw [inv_inv]; exact hC'
  rw [← hHC, inv_mul_cancel_left]

/-- **Unitary-Operator Measurable Cocycle Reduction on `SL(2, ℂ) = C⁺ · ISO(2)`:** For ANY
separable complex Hilbert space `K`, every strongly continuous unitary-operator `SL(2, ℂ)` cocycle
`α` on `Lp K 2 lorentzNullMeasure` reduces via a SOT-measurable unitary gauge field
`u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)` to a strongly continuous unitary `ISO(2)` representation `σ₀`. -/
theorem massless_unitary_cocycle_reduction
    {U' : PoincareCover →* (Lp K 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp K 2 lorentzNullMeasure)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure] fun q => α A q (φ (boostSpatialNull A⁻¹ q)))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzNullMeasure, α (A * B) q = α A q * α B (boostSpatialNull A⁻¹ q)) :
    ∃ (σ₀ : ISO2 →* (K ≃ₗᵢ[ℂ] K)) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)),
      (∀ v : K, Continuous fun h : ISO2 => σ₀ h v) ∧ (∀ v : K, StronglyMeasurable fun q => u q v) ∧
      (∀ A : SL2C, ∀ᵐ q ∂lorentzNullMeasure,
        α A q = u q * σ₀ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) * (u (boostSpatialNull A⁻¹ q))⁻¹) := by
  let μ := lorentzNullMeasure; let μS := sl2NullMeasure
  have : SigmaFinite μS := sigmaFinite_sl2NullMeasure; have : NeZero μS := neZero_sl2NullMeasure
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2NullMeasure
  have : NeZero μ := ⟨fun h0 => lorentzNullMeasure_nullShell1_pos.ne' (by change μ (nullShell 1) = 0; rw [h0]; rfl)⟩
  obtain ⟨αm, hαm_sm, hαm_eq⟩ := exists_joint_measurable_unitary_cocycle_null hU'_cont hU'_rot
  have hαm_coc (A B : SL2C) : ∀ᵐ q ∂μ, αm (A * B, q) = αm (A, q) * αm (B, boostSpatialNull A⁻¹ q) := by
    filter_upwards [hαm_eq (A * B), hαm_eq A, hα_coc A B,
      (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (hαm_eq B)] with q h1 h2 h3 h4
    simp only [Function.comp_apply] at h4; rw [h1, h2, h4, h3]
  let Scoc : Set ((SL2C × SL2C) × (Fin 3 → ℝ)) :=
    {p | αm (p.1.1 * p.1.2, p.2) = αm (p.1.1, p.2) * αm (p.1.2, boostSpatialNull p.1.1⁻¹ p.2)}
  have hScoc_m : MeasurableSet Scoc := measurableSet_unitary_eq
    (fun v => (hαm_sm v).comp_measurable ((continuous_mul.comp continuous_fst).prodMk continuous_snd).measurable)
    (stronglyMeasurable_unitary_mul (fun v => (hαm_sm v).comp_measurable ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable)
      (fun v => (hαm_sm v).comp_measurable ((continuous_snd.comp continuous_fst).prodMk
        (continuous_boostSpatialNull_joint.comp ((continuous_inv.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))).measurable))
  obtain ⟨q₀, hq₀_ne, hq₀⟩ := (ae_ne_zero_null.and ((Measure.ae_ae_comm (μ := μS.prod μS) (ν := μ) hScoc_m).mp
    (ae_of_all _ fun p => hαm_coc p.1 p.2))).exists
  let b₀ : SL2C := masslessBoost (lightConeChart q₀ hq₀_ne)
  have hb₀_base : boostSpatialNull b₀ nullBaseSpatial = q₀ := by
    simp only [boostSpatialNull, nullBaseSpatial_ne_zero, ↓reduceDIte]
    rw [lightConeChart_nullBaseSpatial, sl2ActLightCone_masslessBoost, spatialOfLightCone_lightConeChart]
  let F : SL2C → (K ≃ₗᵢ[ℂ] K) := fun C => αm (b₀ * C⁻¹, q₀)
  have hF_sm (v : K) : StronglyMeasurable fun C : SL2C => F C v :=
    (hαm_sm v).comp_measurable (((continuous_const.mul continuous_inv).prodMk continuous_const).measurable)
  have hF_rel : ∀ᵐ p ∂(μS.prod μS), αm (p.2, boostSpatialNull p.1 nullBaseSpatial) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1) := by
    refine ((qmp_prod_left_null' (ν := μS) ((measurePreserving_mul_left μS b₀).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_inv μS))).ae hq₀).mono fun p hp => ?_
    have hact : boostSpatialNull (b₀ * p.1⁻¹)⁻¹ q₀ = boostSpatialNull p.1 nullBaseSpatial := by
      rw [← hb₀_base, ← Function.comp_apply (f := boostSpatialNull _), ← boostSpatialNull_mul, _root_.mul_inv_rev,
        inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    have hp' : αm (b₀ * p.1⁻¹ * p.2, q₀) = αm (b₀ * p.1⁻¹, q₀) * αm (p.2, boostSpatialNull (b₀ * p.1⁻¹)⁻¹ q₀) := hp
    rw [hact] at hp'; dsimp [F]
    rw [show b₀ * (p.2⁻¹ * p.1)⁻¹ = b₀ * p.1⁻¹ * p.2 by rw [_root_.mul_inv_rev, inv_inv, mul_assoc], hp', inv_mul_cancel_left]
  let G : SL2C → ISO2 → (K ≃ₗᵢ[ℂ] K) := fun D h => F (D * iso2ToSL2C h) * (F D)⁻¹
  have hG_inv (h : ISO2) : ∀ᵐ p ∂(μS.prod μS), G p.2 h = G p.1 h := by
    have hboth : ∀ᵐ p ∂(μS.prod μS), G (p.2⁻¹ * p.1) h = G p.1 h := by
      filter_upwards [hF_rel, (qmp_prod_left_null' (ν := μS) (measurePreserving_mul_right_iso2 h).quasiMeasurePreserving).ae hF_rel] with p h1 h2
      rw [boostSpatialNull_mul, Function.comp_apply, boostSpatialNull_iso2_base h] at h2
      have heq : (F p.1)⁻¹ * F (p.2⁻¹ * p.1) = (F (p.1 * iso2ToSL2C h))⁻¹ * F (p.2⁻¹ * (p.1 * iso2ToSL2C h)) := h1.symm.trans h2
      dsimp [G]; rw [mul_assoc]
      calc F (p.2⁻¹ * (p.1 * iso2ToSL2C h)) * (F (p.2⁻¹ * p.1))⁻¹
          = F (p.1 * iso2ToSL2C h) * ((F (p.1 * iso2ToSL2C h))⁻¹ * F (p.2⁻¹ * (p.1 * iso2ToSL2C h))) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [mul_inv_cancel_left]
        _ = F (p.1 * iso2ToSL2C h) * ((F p.1)⁻¹ * F (p.2⁻¹ * p.1)) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [← heq]
        _ = F (p.1 * iso2ToSL2C h) * (F p.1)⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    have hGh_sm := stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable (continuous_mul_const (iso2ToSL2C h)).measurable)
      (stronglyMeasurable_unitary_inv hF_sm)
    have hmeas_G : MeasurableSet {p : SL2C × SL2C | G p.2 h = G p.1 h} :=
      measurableSet_unitary_eq (fun w => (hGh_sm w).comp_measurable measurable_snd) (fun w => (hGh_sm w).comp_measurable measurable_fst)
    refine (Measure.ae_prod_iff_ae_ae hmeas_G).mpr ((Measure.ae_ae_of_ae_prod hboth).mono fun C hC =>
      (((measurePreserving_mul_left μS C).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hC).mono fun D hD => ?_)
    have hsimp : (C * D⁻¹)⁻¹ * C = D := by rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    change G ((C * D⁻¹)⁻¹ * C) h = G C h at hD; rwa [hsimp] at hD
  have hSG_m : MeasurableSet {p : ISO2 × (SL2C × SL2C) | G p.2.2 p.1 = G p.2.1 p.1} := measurableSet_unitary_eq
    (stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable ((continuous_snd.comp continuous_snd).mul (continuous_iso2ToSL2C.comp continuous_fst)).measurable)
      (fun w => (stronglyMeasurable_unitary_inv hF_sm w).comp_measurable (measurable_snd.comp measurable_snd)))
    (stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable ((continuous_fst.comp continuous_snd).mul (continuous_iso2ToSL2C.comp continuous_fst)).measurable)
      (fun w => (stronglyMeasurable_unitary_inv hF_sm w).comp_measurable (measurable_fst.comp measurable_snd)))
  obtain ⟨C₀, hC₀⟩ := (Measure.ae_ae_of_ae_prod (measurePreserving_reassoc_sl2_iso2'.quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hSG_m).mpr (ae_of_all _ hG_inv)))).exists
  let σ : ISO2 → (K ≃ₗᵢ[ℂ] K) := fun h => (G C₀ h)⁻¹
  have hσ_sm : ∀ w : K, StronglyMeasurable fun h : ISO2 => σ h w :=
    stronglyMeasurable_unitary_inv (stronglyMeasurable_unitary_mul
      (fun w => (hF_sm w).comp_measurable (continuous_const.mul continuous_iso2ToSL2C).measurable) fun _ => stronglyMeasurable_const)
  have hF_σ : ∀ᵐ h ∂iso2Haar, ∀ᵐ D ∂μS, F (D * iso2ToSL2C h) = (σ h)⁻¹ * F D :=
    (Measure.ae_ae_of_ae_prod hC₀).mono fun h hh => hh.mono fun D hD => by
      have : F (D * iso2ToSL2C h) * (F D)⁻¹ = (σ h)⁻¹ := by dsimp [σ]; rw [inv_inv]; exact hD
      rw [← this, mul_assoc, inv_mul_cancel, mul_one]
  have hσ_hom : ∀ᵐ p ∂(iso2Haar.prod iso2Haar), σ (p.1 * p.2) = σ p.1 * σ p.2 := by
    filter_upwards [(quasiMeasurePreserving_mul (μ := iso2Haar) (ν := iso2Haar)).ae hF_σ,
      (Measure.quasiMeasurePreserving_fst (μ := iso2Haar) (ν := iso2Haar)).ae hF_σ,
      (Measure.quasiMeasurePreserving_snd (μ := iso2Haar) (ν := iso2Haar)).ae hF_σ] with p hpm hp1 hp2
    obtain ⟨D, hDm, hD1, hD2⟩ := (hpm.and (hp1.and ((measurePreserving_mul_right_iso2 p.1).quasiMeasurePreserving.ae hp2))).exists
    exact inv_injective (mul_right_cancel (b := F D) (calc
      (σ (p.1 * p.2))⁻¹ * F D = F (D * (iso2ToSL2C p.1 * iso2ToSL2C p.2)) := by rw [← map_mul]; exact hDm.symm
      _ = F ((D * iso2ToSL2C p.1) * iso2ToSL2C p.2) := by rw [mul_assoc]
      _ = (σ p.2)⁻¹ * F (D * iso2ToSL2C p.1) := hD2
      _ = (σ p.2)⁻¹ * ((σ p.1)⁻¹ * F D) := by rw [hD1]
      _ = (σ p.1 * σ p.2)⁻¹ * F D := by rw [_root_.mul_inv_rev, mul_assoc]))
  obtain ⟨σ₀, hσ_ae, hσ₀_cont⟩ := iso2_ae_hom_unitary_continuous hσ_sm hσ_hom
  obtain ⟨u, hu_sm, hF_eq_u⟩ := factor_sl2_unitary_by_iso2 hF_sm hσ₀_cont (by
    filter_upwards [hF_σ, hσ_ae] with h hh hσh; exact hh.mono fun D hD => by rwa [← hσh])
  let Good : Set SL2C := {A | ∀ᵐ q ∂μ, α A q = u q * σ₀ (wignerISO2Spatial A (boostSpatialNull A⁻¹ q)) * (u (boostSpatialNull A⁻¹ q))⁻¹}
  have hGood_ae : ∀ᵐ B ∂μS, B ∈ Good := by
    refine (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μS) (ν := μS)).quasiMeasurePreserving.ae hF_rel)).mono fun B hB => ?_
    have hC_both : ∀ᵐ C ∂μS, αm (B, boostSpatialNull C nullBaseSpatial) =
        u (boostSpatialNull C nullBaseSpatial) * σ₀ (wignerISO2Spatial B (boostSpatialNull B⁻¹ (boostSpatialNull C nullBaseSpatial))) *
          (u (boostSpatialNull B⁻¹ (boostSpatialNull C nullBaseSpatial)))⁻¹ := by
      filter_upwards [hB, hF_eq_u, (measurePreserving_mul_left μS B⁻¹).quasiMeasurePreserving.ae hF_eq_u] with C h1 h2 h3
      simp only [Prod.swap_prod_mk] at h1
      set q := boostSpatialNull C nullBaseSpatial; set r := masslessWignerISO2 C masslessBase
      have hq : q ≠ 0 := boostSpatialNull_ne_zero C nullBaseSpatial_ne_zero
      have hq1 : boostSpatialNull B⁻¹ q ≠ 0 := boostSpatialNull_ne_zero B⁻¹ hq
      have hBC_pol : B⁻¹ * C = nullPolar (boostSpatialNull B⁻¹ q, masslessWignerISO2 B⁻¹ (lightConeChart q hq) * r) := by
        conv_lhs => rw [(nullPolar_nullPolarInv C).symm]; exact nullPolar_mul_left B⁻¹ hq r
      have hBC_inv : nullPolarInv (B⁻¹ * C) = (boostSpatialNull B⁻¹ q, masslessWignerISO2 B⁻¹ (lightConeChart q hq) * r) := by
        rw [hBC_pol, nullPolarInv_nullPolar hq1]
      have hBC_fst : boostSpatialNull (B⁻¹ * C) nullBaseSpatial = boostSpatialNull B⁻¹ q := congr_arg Prod.fst hBC_inv
      have hBC_snd : masslessWignerISO2 (B⁻¹ * C) masslessBase = masslessWignerISO2 B⁻¹ (lightConeChart q hq) * r := congr_arg Prod.snd hBC_inv
      have hwig_inv : (masslessWignerISO2 B⁻¹ (lightConeChart q hq))⁻¹ = wignerISO2Spatial B (boostSpatialNull B⁻¹ q) := by
        have hmul := masslessWignerISO2_mul B B⁻¹ (lightConeChart q hq)
        rw [mul_inv_cancel, masslessWignerISO2_one, ← lightConeChart_boostSpatialNull B⁻¹ hq] at hmul
        simpa [wignerISO2Spatial, hq1] using inv_eq_of_mul_eq_one_left hmul.symm
      rw [h1, h2, h3, hBC_fst, hBC_snd, _root_.mul_inv_rev, inv_inv, inv_inv,
        map_mul, _root_.mul_inv_rev, ← map_inv σ₀ (masslessWignerISO2 B⁻¹ (lightConeChart q hq)), hwig_inv]; group
    have hprod_ae : ∀ᵐ p ∂(μ.prod iso2Haar), p.1 ≠ 0 →
        αm (B, p.1) = u p.1 * σ₀ (wignerISO2Spatial B (boostSpatialNull B⁻¹ p.1)) * (u (boostSpatialNull B⁻¹ p.1))⁻¹ :=
      (measurePreserving_nullPolar.quasiMeasurePreserving.ae hC_both).mono fun p hp hp0 => by
        rwa [boostSpatialNull_nullPolar hp0 p.2] at hp
    have hq_ae : ∀ᵐ q ∂μ, αm (B, q) = u q * σ₀ (wignerISO2Spatial B (boostSpatialNull B⁻¹ q)) * (u (boostSpatialNull B⁻¹ q))⁻¹ :=
      (ae_ne_zero_null.and (Measure.ae_ae_of_ae_prod hprod_ae)).mono fun q ⟨hq0, hq⟩ => hq.exists.choose_spec hq0
    filter_upwards [hαm_eq B, hq_ae] with q h1 h2; exact h1.symm.trans h2
  have hGood_mul {A B : SL2C} (hA : A ∈ Good) (hB : B ∈ Good) : A * B ∈ Good := by
    filter_upwards [ae_ne_zero_null, hα_coc A B, hA, (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp hB] with q hq0 hc ha hb
    simp only [Function.comp_apply] at hb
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
    rw [hc, ha, hb, hwig, hpt, map_mul]; group
  refine ⟨σ₀, u, hσ₀_cont, hu_sm, fun A => ?_⟩
  obtain ⟨B, hB, hAB⟩ := (hGood_ae.and (((measurePreserving_mul_left μS A).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hGood_ae)).exists
  rw [show A = A * B⁻¹ * B by group]; exact hGood_mul hAB hB

end MasslessUnitaryCocycle

end
end EverythingIsALie.Spacetime.Wigner