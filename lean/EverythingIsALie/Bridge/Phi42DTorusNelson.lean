/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DTorusNelsonCutoff

/-!
# Continuum Area-Extensive Nelson Estimates on Scaled Periodic Tori `T²_L`

Passes the UV-cutoff area-extensive Nelson estimate `torus_nelson_quartic_cubic_cutoff_le` to the
continuum limit `N → ∞` on `T²_L = (ℝ / Lℤ)²` for every `L ≥ 1`, `m > 0`, `lam > 0`:

1. **Continuum quartic+cubic bound (`wickSmeared3LimitRep`, `torus_nelson_quartic_cubic_le`):**
   `∫ exp (-(lam L² :φ⁴: - β L² :φ³:(g))) ∂torusGFFMeasure ≤ (neuExpBound m lam β)^{L²}`.
2. **Partition function bound (`torus_nelson_partition_le`):**
   `Z_{T²_L} ≤ (neuExpBound m lam 0)^{L²}`.
3. **Linear-source bound (`torus_nelson_source_le`):**
   `∫ exp (-lam L² :φ⁴: + φ(L² h)) ∂torusGFFMeasure ≤ (√(neuExpBound m (2*lam) 0) * exp((M/m)²))^{L²}`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Measurable representative of the continuum `L²` smeared cubic Wick power `:φ³:(g)`. -/
def wickSmeared3LimitRep (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) : GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (wickSmearedLimit m hm (by omega : 1 ≤ 3) hg_meas hM hg_bd)).mk _

theorem measurable_wickSmeared3LimitRep (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) :
    Measurable (wickSmeared3LimitRep m hm hg_meas hM hg_bd) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem wickSmeared3LimitRep_ae_eq (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) :
    wickSmeared3LimitRep m hm hg_meas hM hg_bd =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm (by omega : 1 ≤ 3) hg_meas hM hg_bd : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-- **Continuum Area-Extensive Quartic+Cubic Nelson Estimate on `T²_L`:**
`∫ exp (-(lam L² :φ⁴: - β L² :φ³:(g))) ∂torusGFFMeasure ≤ (neuExpBound m lam β)^{L²}`. -/
theorem torus_nelson_quartic_cubic_le {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ 1) :
    Integrable (fun ω => Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) (by unfold torusMass; positivity) ω -
        β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) (by unfold torusMass; positivity) hg_meas zero_le_one hg_bd ω)))
        (torusGFFMeasure L hL m hm) ∧
      ∫ ω, Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) (by unfold torusMass; positivity) ω -
        β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) (by unfold torusMass; positivity) hg_meas zero_le_one hg_bd ω))
        ∂torusGFFMeasure L hL m hm ≤ (neuExpBound m lam β) ^ (L ^ 2) := by
  have hLm : 0 < torusMass L m := by unfold torusMass; positivity
  let μ := torusGFFMeasure L hL m hm
  have h4_lim := tendsto_wickActionLp (torusMass L m) hLm (by omega : 1 ≤ 4)
  have h3_lim := tendsto_wickSmearedLp (torusMass L m) hLm (by omega : 1 ≤ 3) hg_meas zero_le_one hg_bd
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) h4_lim).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (h3_lim.comp hns₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ns₁ ∘ ns₂
  have h4_ae : ∀ᵐ ω ∂μ, Tendsto (fun r => wickSmeared (torusMass L m) (φ r) 4 (fun _ => 1) ω) atTop
      (𝓝 (wickActionLimitRep (torusMass L m) hLm ω)) := by
    have hcoe4 : ∀ r, (wickActionLp (torusMass L m) hLm (φ r) 4 : GFFSample → ℝ) =ᵐ[μ]
        wickSmeared (torusMass L m) (φ r) 4 (fun _ => 1) := fun r =>
      MemLp.coeFn_toLp (memLp_wickSmeared (torusMass L m) hLm (φ r) 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp))
    filter_upwards [hns₁_ae, wickActionLimitRep_ae_eq (torusMass L m) hLm, ae_all_iff.mpr hcoe4] with ω hω1 hω2 hω3
    rw [hω2]; exact (hω1.comp hns₂_mono.tendsto_atTop).congr fun r => hω3 r
  have h3_ae : ∀ᵐ ω ∂μ, Tendsto (fun r => wickSmeared (torusMass L m) (φ r) 3 g ω) atTop
      (𝓝 (wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd ω)) := by
    have hcoe3 : ∀ r, (wickSmearedLp (torusMass L m) hLm (φ r) 3 hg_meas zero_le_one hg_bd : GFFSample → ℝ) =ᵐ[μ]
        wickSmeared (torusMass L m) (φ r) 3 g := fun r =>
      MemLp.coeFn_toLp (memLp_wickSmeared (torusMass L m) hLm (φ r) 3 hg_meas zero_le_one hg_bd 2 (by simp))
    filter_upwards [hns₂_ae, wickSmeared3LimitRep_ae_eq (torusMass L m) hLm hg_meas zero_le_one hg_bd, ae_all_iff.mpr hcoe3] with ω hω1 hω2 hω3
    rw [hω2]; exact hω1.congr fun r => hω3 r
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω -
      β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd ω))) ∂μ ≤
      ENNReal.ofReal ((neuExpBound m lam β) ^ (L ^ 2)) := by
    have hmeas_r : ∀ r, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-(lam * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) (φ r) 4 (fun _ => 1) ω -
        β * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) (φ r) 3 g ω)))) μ := fun r =>
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        (((memLp_wickSmeared (torusMass L m) hLm (φ r) 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)).1.const_mul _).sub
          ((memLp_wickSmeared (torusMass L m) hLm (φ r) 3 hg_meas zero_le_one hg_bd 2 (by simp)).1.const_mul _)).aemeasurable)
    have hae_lim : (fun ω => ENNReal.ofReal (Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω -
        β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd ω)))) =ᵐ[μ]
        fun ω => liminf (fun r => ENNReal.ofReal (Real.exp (-(lam * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) (φ r) 4 (fun _ => 1) ω -
          β * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) (φ r) 3 g ω)))) atTop := by
      filter_upwards [h4_ae, h3_ae] with ω h4 h3
      have hcomb : Tendsto (fun r => lam * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) (φ r) 4 (fun _ => 1) ω -
          β * (L : ℝ) ^ 2 * wickSmeared (torusMass L m) (φ r) 3 g ω) atTop
          (𝓝 (torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω -
            β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd ω)) := by
        simpa [torusCoupling, mul_comm] using (h4.const_mul (lam * (L : ℝ) ^ 2)).sub (h3.const_mul (β * (L : ℝ) ^ 2))
      exact (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.comp hcomb).liminf_eq).symm
    rw [lintegral_congr_ae hae_lim]
    exact (lintegral_liminf_le' hmeas_r).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun r =>
      torus_nelson_quartic_cubic_cutoff_le hL hm hlam β (φ r) hg_meas hg_bd))
  have hint : Integrable (fun ω => Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω -
      β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd ω))) μ := by
    refine ⟨((Real.continuous_exp.comp continuous_neg).measurable.comp
      ((measurable_const.mul (measurable_wickActionLimitRep (torusMass L m) hLm)).sub
        (measurable_const.mul (measurable_wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd)))).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [show ∫⁻ ω, ‖Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω -
        β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd ω))‖ₑ ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω -
          β * (L : ℝ) ^ 2 * wickSmeared3LimitRep (torusMass L m) hLm hg_meas zero_le_one hg_bd ω))) ∂μ from
      lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (neuExpBound_pos m lam β).le _)).mp hlint

/-- **Area-Extensive Partition Function Bound on `T²_L`:** `Z_{T²_L} ≤ (neuExpBound m lam 0)^{L²}`. -/
theorem torus_nelson_partition_le {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    torusPartition L hL m hm lam ≤ (neuExpBound m lam 0) ^ (L ^ 2) := by
  have h := (torus_nelson_quartic_cubic_le hL hm hlam 0 (g := fun _ => 0) measurable_const (fun _ _ => by norm_num)).2
  simpa [torusPartition, torusGFFMeasure, phi4Partition, torusCoupling, neg_mul] using h

/-- **Area-Extensive Linear-Source Nelson Bound on `T²_L`:**
`∫ exp (-lam L² :φ⁴: + φ(L² h)) ∂torusGFFMeasure ≤ (√(neuExpBound m (2*lam) 0) * exp((M/m)²))^{L²}`. -/
theorem torus_nelson_source_le {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) :
    let hLm : 0 < torusMass L m := by unfold torusMass; positivity
    let f : ℝ × ℝ → ℝ := fun y => (L : ℝ) ^ 2 * h y
    let hf_meas : Measurable f := measurable_const.mul hh_meas
    let hf_bd : ∀ y ∈ unitSquare, |f y| ≤ (L : ℝ) ^ 2 * M := fun y hy => by
      dsimp only [f]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) (sq_nonneg _)
    Integrable (fun ω => Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω) +
        phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd ω)) (torusGFFMeasure L hL m hm) ∧
      ∫ ω, Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω) +
        phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd ω) ∂torusGFFMeasure L hL m hm ≤
      (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((M / m) ^ 2)) ^ (L ^ 2) := by
  intro hLm f hf_meas hf_bd
  let μ := torusGFFMeasure L hL m hm
  let Φ := phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd
  let v : ℝ≥0 := (∫ ω, (Φ ω) ^ 2 ∂μ).toNNReal
  have hnorm_sq : ∀ {F : GFFSample → ℝ} (hF : MemLp F 2 μ), ‖hF.toLp F‖ ^ 2 = ∫ ω, (F ω) ^ 2 ∂μ := fun {F} hF => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hF.coeFn_toLp.mono fun ω hω => by dsimp only; rw [hω, RCLike.inner_apply, conj_trivial, sq])
  have hv_le : (v : ℝ) ≤ (L : ℝ) ^ 2 * (M / m) ^ 2 := by
    rw [Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
    have hL2_N : ∀ N : ℕ, ∫ ω, (wickSmeared (torusMass L m) N 1 f ω) ^ 2 ∂μ ≤ (L : ℝ) ^ 2 * (M / m) ^ 2 := fun N => by
      have h1 := integral_wickSmeared_mul (torusMass L m) hLm (le_rfl : N ≤ N) 1 1 hf_meas hf_meas (by positivity) (by positivity) hf_bd hf_bd
      have h2 := integral_gffCov_pow_mul_eq_convSum (torusMass L m) N 1 hf_meas (by positivity) hf_bd
      simp only [↓reduceIte, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1 h2
      have hsq : ∫ ω, (wickSmeared (torusMass L m) N 1 f ω) ^ 2 ∂μ = ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * ‖fHat f k‖ ^ 2 := by
        dsimp only [μ, torusGFFMeasure]
        rw [show (fun ω => (wickSmeared (torusMass L m) N 1 f ω) ^ 2) = fun ω => wickSmeared (torusMass L m) N 1 f ω * wickSmeared (torusMass L m) N 1 f ω from funext fun _ => sq _, h1, h2]
        exact Finset.sum_nbij (fun p => p 0) (fun p hp => Fintype.mem_piFinset.mp hp 0)
          (fun _ _ _ _ h => funext fun i => by fin_cases i; exact h)
          (fun k hk => ⟨fun _ => k, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun _ => hk), rfl⟩) fun p _ => by simp
      rw [hsq]
      have hLm_le : ∀ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ ≤ ((torusMass L m) ^ 2)⁻¹ := fun k _ =>
        inv_anti₀ (sq_pos_of_pos hLm) (by unfold gffEig; nlinarith [sq_nonneg (2 * Real.pi * (k.1 : ℝ)), sq_nonneg (2 * Real.pi * (k.2 : ℝ))])
      have hbes := bessel_unitSquare hf_meas (by positivity) hf_bd (box2D N)
      have hf_L2 : ∫ y in unitSquare, (f y) ^ 2 ≤ ((L : ℝ) ^ 2 * M) ^ 2 :=
        (setIntegral_mono_on ((integrableOn_const (C := ((L : ℝ) ^ 2 * M) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hf_meas.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd y hy) 2))
          (integrableOn_const (C := ((L : ℝ) ^ 2 * M) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
          measurableSet_unitSquare fun y hy => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd y hy) 2).trans_eq (by simp [Measure.real_def])
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      calc ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * ‖fHat f k‖ ^ 2
          ≤ ∑ k ∈ box2D N, ((torusMass L m) ^ 2)⁻¹ * ‖fHat f k‖ ^ 2 := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hLm_le k hk) (sq_nonneg _)
        _ = ((torusMass L m) ^ 2)⁻¹ * ∑ k ∈ box2D N, ‖fHat f k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((torusMass L m) ^ 2)⁻¹ * ∫ y in unitSquare, (f y) ^ 2 := mul_le_mul_of_nonneg_left hbes (by positivity)
        _ ≤ ((torusMass L m) ^ 2)⁻¹ * ((L : ℝ) ^ 2 * M) ^ 2 := mul_le_mul_of_nonneg_left hf_L2 (by positivity)
        _ = (L : ℝ) ^ 2 * (M / m) ^ 2 := by unfold torusMass; field_simp [hLpos.ne', hm.ne']
    have hLp := ((tendsto_wickSmearedLp (torusMass L m) hLm (by omega : 1 ≤ 1) hf_meas (by positivity) hf_bd).norm).pow 2
    have hmem_Φ : MemLp Φ 2 μ := (Lp.memLp _).ae_eq (phiSmeared_ae_eq (torusMass L m) hLm hf_meas (by positivity) hf_bd).symm
    have hEqLim : ‖wickSmearedLimit (torusMass L m) hLm (by omega : 1 ≤ 1) hf_meas (by positivity) hf_bd‖ ^ 2 = ∫ ω, (Φ ω) ^ 2 ∂μ := by
      have hto : wickSmearedLimit (torusMass L m) hLm (by omega : 1 ≤ 1) hf_meas (by positivity) hf_bd = hmem_Φ.toLp Φ :=
        Lp.ext ((phiSmeared_ae_eq (torusMass L m) hLm hf_meas (by positivity) hf_bd).symm.trans (MemLp.coeFn_toLp hmem_Φ).symm)
      rw [hto]; exact hnorm_sq hmem_Φ
    rw [hEqLim] at hLp
    exact le_of_tendsto (hLp.congr fun N => hnorm_sq (memLp_wickSmeared (torusMass L m) hLm N 1 hf_meas (by positivity) hf_bd 2 (by simp)))
      (Eventually.of_forall hL2_N)
  have hlaw_Φ : μ.map Φ = gaussianReal 0 v := by
    have hΦ_meas : Measurable Φ := measurable_phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd
    have : IsProbabilityMeasure (μ.map Φ) := Measure.isProbabilityMeasure_map hΦ_meas.aemeasurable
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hΦ_meas.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable, charFun_gaussianReal]
    have htf_bd : ∀ y ∈ unitSquare, |(t * f y)| ≤ |t| * ((L : ℝ) ^ 2 * M) := fun y hy => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bd y hy) (abs_nonneg t)
    have hae_t : phiSmeared (torusMass L m) hLm (measurable_const.mul hf_meas) (by positivity) htf_bd =ᵐ[μ] fun ω => t * Φ ω := by
      have hLp_eq : wickSmearedLimit (torusMass L m) hLm (by omega : 1 ≤ 1) (measurable_const.mul hf_meas) (by positivity) htf_bd =
          t • wickSmearedLimit (torusMass L m) hLm (by omega : 1 ≤ 1) hf_meas (by positivity) hf_bd :=
        tendsto_nhds_unique (tendsto_wickSmearedLp (torusMass L m) hLm (by omega : 1 ≤ 1) (measurable_const.mul hf_meas) (by positivity) htf_bd)
          (((tendsto_wickSmearedLp (torusMass L m) hLm (by omega : 1 ≤ 1) hf_meas (by positivity) hf_bd).const_smul t).congr fun N => by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared (torusMass L m) hLm N 1 (measurable_const.mul hf_meas) (by positivity) htf_bd 2 (by simp)),
              Lp.coeFn_smul t (wickSmearedLp (torusMass L m) hLm N 1 hf_meas (by positivity) hf_bd),
              MemLp.coeFn_toLp (memLp_wickSmeared (torusMass L m) hLm N 1 hf_meas (by positivity) hf_bd 2 (by simp))] with ω h1 h2 h3
            dsimp only [wickSmearedLp] at h1 h2 h3 ⊢; rw [h2, Pi.smul_apply, smul_eq_mul, h3, h1]
            unfold wickSmeared wickPoly; rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by dsimp only [Pi.mul_apply]; ring)
      filter_upwards [phiSmeared_ae_eq (torusMass L m) hLm (measurable_const.mul hf_meas) (by positivity) htf_bd,
        phiSmeared_ae_eq (torusMass L m) hLm hf_meas (by positivity) hf_bd,
        Lp.coeFn_smul t (wickSmearedLimit (torusMass L m) hLm (by omega : 1 ≤ 1) hf_meas (by positivity) hf_bd)] with ω h1 h2 h3
      dsimp only [Φ]; rw [h1, hLp_eq, h3, Pi.smul_apply, smul_eq_mul, ← h2]
    have hint_cf : ∫ ω, Complex.exp (Complex.I * ((t * Φ ω : ℝ) : ℂ)) ∂μ = Complex.exp (-((t ^ 2 * ∫ ω, (Φ ω) ^ 2 ∂μ : ℝ) : ℂ) / 2) := by
      dsimp only [μ, torusGFFMeasure]
      rw [show ∫ ω, Complex.exp (Complex.I * ((t * Φ ω : ℝ) : ℂ)) ∂gffMeasure (torusMass L m) hLm =
          ∫ ω, Complex.exp (Complex.I * (phiSmeared (torusMass L m) hLm (measurable_const.mul hf_meas) (by positivity) htf_bd ω : ℂ)) ∂gffMeasure (torusMass L m) hLm from
          integral_congr_ae (hae_t.symm.mono fun ω hω => by dsimp only at hω ⊢; rw [hω]),
        integral_cexp_phiSmeared (torusMass L m) hLm (measurable_const.mul hf_meas) (by positivity) htf_bd]
      congr 1; congr 1; congr 1
      rw [show ∫ ω, (phiSmeared (torusMass L m) hLm (measurable_const.mul hf_meas) (by positivity) htf_bd ω) ^ 2 ∂gffMeasure (torusMass L m) hLm =
          ∫ ω, t ^ 2 * (Φ ω) ^ 2 ∂gffMeasure (torusMass L m) hLm from integral_congr_ae (hae_t.mono fun ω hω => by dsimp only at hω ⊢; rw [hω, mul_pow]),
        integral_const_mul]
    rw [show (fun x : GFFSample => Complex.exp ((t : ℂ) * (Φ x : ℂ) * Complex.I)) = fun ω => Complex.exp (Complex.I * ((t * Φ ω : ℝ) : ℂ)) from
      funext fun _ => by push_cast; ring_nf, hint_cf]
    simp only [Complex.ofReal_zero, mul_zero, v, Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
    congr 1; push_cast; ring
  have hq2 := torus_nelson_quartic_cubic_le hL hm (by positivity : 0 < 2 * lam) 0 (g := fun _ => 0) measurable_const (fun _ _ => by norm_num)
  have hmem_V : MemLp (fun ω => Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω))) 2 μ := by
    have hmV : AEStronglyMeasurable (fun ω => Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω))) μ :=
      ((Real.continuous_exp.comp continuous_neg).measurable.comp (measurable_const.mul (measurable_wickActionLimitRep (torusMass L m) hLm))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmV]
    exact hq2.1.congr (Eventually.of_forall fun ω => by dsimp only; simp only [zero_mul, sub_zero, torusCoupling, ← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hmgf2 : Integrable (fun ω => Real.exp (2 * Φ ω)) μ ∧ ∫ ω, Real.exp (2 * Φ ω) ∂μ = Real.exp (2 * (v : ℝ)) := by
    have hi : Integrable (fun x : ℝ => Real.exp (2 * x)) (gaussianReal 0 v) := integrable_exp_mul_gaussianReal 2
    have hi_Φ : Integrable (fun ω => Real.exp (2 * Φ ω)) μ := by
      rw [← hlaw_Φ] at hi; exact (integrable_map_measure hi.1 (measurable_phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd).aemeasurable).mp hi
    have hm := mgf_gaussianReal hlaw_Φ 2
    unfold mgf at hm; exact ⟨hi_Φ, by simpa [mul_comm, show (2 : ℝ) ^ 2 * (v : ℝ) / 2 = 2 * (v : ℝ) by ring] using hm⟩
  have hmem_Φ : MemLp (fun ω => Real.exp (Φ ω)) 2 μ := by
    have hmΦ : AEStronglyMeasurable (fun ω => Real.exp (Φ ω)) μ :=
      (Real.continuous_exp.measurable.comp (measurable_phiSmeared (torusMass L m) hLm hf_meas (by positivity) hf_bd)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmΦ]
    exact hmgf2.1.congr (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; simp)
  refine ⟨(hmem_V.integrable_mul hmem_Φ).congr (Eventually.of_forall fun ω => (Real.exp_add _ _).symm), ?_⟩
  rw [show ∫ ω, Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω) + Φ ω) ∂μ =
      ∫ ω, Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω)) * Real.exp (Φ ω) ∂μ from
      integral_congr_ae (Eventually.of_forall fun _ => Real.exp_add _ _)]
  have hI1 : ∫ ω, (Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω))) ^ 2 ∂μ ≤ (neuExpBound m (2 * lam) 0) ^ (L ^ 2) := by
    refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans_le hq2.2
    simp only [zero_mul, sub_zero, torusCoupling, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hI2 : ∫ ω, (Real.exp (Φ ω)) ^ 2 ∂μ ≤ Real.exp (2 * ((L : ℝ) ^ 2 * (M / m) ^ 2)) := by
    rw [show ∫ ω, (Real.exp (Φ ω)) ^ 2 ∂μ = ∫ ω, Real.exp (2 * Φ ω) ∂μ from
        integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; simp),
      hmgf2.2]; exact Real.exp_le_exp.mpr (by linarith)
  have hcs : ∫ ω, Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω)) * Real.exp (Φ ω) ∂μ ≤
      Real.sqrt (∫ ω, (Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω))) ^ 2 ∂μ) *
        Real.sqrt (∫ ω, (Real.exp (Φ ω)) ^ 2 ∂μ) := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (hmem_V.toLp _) (hmem_Φ.toLp _))
    have hin : inner ℝ (hmem_V.toLp _) (hmem_Φ.toLp _) = ∫ ω, Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω)) * Real.exp (Φ ω) ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hmem_V.coeFn_toLp, hmem_Φ.coeFn_toLp] with ω ha hb
      rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hin, ← Real.sqrt_sq (norm_nonneg (hmem_V.toLp _)), ← Real.sqrt_sq (norm_nonneg (hmem_Φ.toLp _)),
      hnorm_sq hmem_V, hnorm_sq hmem_Φ] at h1
    exact h1
  have hsqrt_pow : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → Real.sqrt (a ^ n) = (Real.sqrt a) ^ n := fun a n ha => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih]
  calc ∫ ω, Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω)) * Real.exp (Φ ω) ∂μ
      ≤ Real.sqrt (∫ ω, (Real.exp (-(torusCoupling L lam * wickActionLimitRep (torusMass L m) hLm ω))) ^ 2 ∂μ) *
        Real.sqrt (∫ ω, (Real.exp (Φ ω)) ^ 2 ∂μ) := hcs
    _ ≤ Real.sqrt ((neuExpBound m (2 * lam) 0) ^ (L ^ 2)) * Real.sqrt (Real.exp (2 * ((L : ℝ) ^ 2 * (M / m) ^ 2))) :=
        mul_le_mul (Real.sqrt_le_sqrt hI1) (Real.sqrt_le_sqrt hI2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((M / m) ^ 2)) ^ (L ^ 2) := by
        rw [hsqrt_pow _ _ (neuExpBound_pos m (2 * lam) 0).le, mul_pow, ← Real.exp_half, ← Real.exp_nat_mul]
        congr 1; congr 1; push_cast; ring

end

end EverythingIsALie.Bridge.Phi42D
