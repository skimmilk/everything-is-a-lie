/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DOSReflection

/-!
# Reflected 2-Point Covariance PSD Factorization & Schur Product Positivity

Establishes the exact positive-semidefinite factorization of the time-reflected 2-point covariance
of the continuum 2D massive GFF on `T² = [0, 1]²` and the Schur product theorem for `exp(K)`:

1. **Measurable involution (`gffTimeReflectEquiv`, `integral_gffTimeReflect`):** invariance of
   `gffMeasure m hm` under Euclidean time reflection `Θ`.
2. **Reflected 2-point covariance factorization (`hasSum_integral_phiSmearedPos_timeReflect_mul`):**
   `E[φ(g)(Θ ω) * φ(f)(ω)] = ∑' p : ℤ × Fin 4, reflectedFeat m p.1 p.2 g * reflectedFeat m p.1 p.2 f`,
   proved via Bessel summability, Fubini for `tsum`, and the exact 1D massive Green's function.
3. **Schur product positivity (`schur_exp_psd`):** Hadamard-product induction proves that
   `exp (∑' p, u p i * u p j)` is positive semidefinite over `ℂ`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Measurable Equivalence for Time Reflection & Reflected Covariance Features -/

/-- `gffTimeReflect` packaged as a `MeasurableEquiv` involution on `GFFSample`. -/
def gffTimeReflectEquiv : GFFSample ≃ᵐ GFFSample where
  toFun := gffTimeReflect
  invFun := gffTimeReflect
  left_inv := gffTimeReflect_involutive
  right_inv := gffTimeReflect_involutive
  measurable_toFun := measurable_gffTimeReflect
  measurable_invFun := measurable_gffTimeReflect

theorem integral_gffTimeReflect (m : ℝ) (hm : 0 < m) (F : GFFSample → ℝ) :
    ∫ ω, F (gffTimeReflect ω) ∂gffMeasure m hm = ∫ ω, F ω ∂gffMeasure m hm :=
  (measurePreserving_gffTimeReflect m hm).integral_comp' (f := gffTimeReflectEquiv) F

/-- Effective 1D time-direction mass `ω_{k₂} = √((2π k₂)² + m²)` at spatial momentum `k₂ ∈ ℤ`. -/
def spatialMass (m : ℝ) (k₂ : ℤ) : ℝ := Real.sqrt ((2 * Real.pi * (k₂ : ℝ)) ^ 2 + m ^ 2)
theorem spatialMass_pos {m : ℝ} (hm : 0 < m) (k₂ : ℤ) : 0 < spatialMass m k₂ := Real.sqrt_pos.mpr (by positivity)
theorem spatialMass_sq (m : ℝ) (k₂ : ℤ) : (spatialMass m k₂) ^ 2 = (2 * Real.pi * (k₂ : ℝ)) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
theorem gffEig_eq_spatialMass (m : ℝ) (k₁ k₂ : ℤ) : gffEig m (k₁, k₂) = (2 * Real.pi * (k₁ : ℝ)) ^ 2 + (spatialMass m k₂) ^ 2 := by
  rw [spatialMass_sq]; unfold gffEig; ring

/-- The four rank-1 positive-time features `u(k₂, a, f)` factoring the reflected 2-point covariance. -/
def reflectedFeat (m : ℝ) (k₂ : ℤ) (a : Fin 4) (f : PosTimeTest) : ℝ :=
  match a with
  | ⟨0, _⟩ => ∫ x in posHalfSquare, f.toFun x * green1DPhi1 (spatialMass m k₂) x.1 * Real.cos (2 * Real.pi * (k₂ : ℝ) * x.2)
  | ⟨1, _⟩ => ∫ x in posHalfSquare, f.toFun x * green1DPhi1 (spatialMass m k₂) x.1 * Real.sin (2 * Real.pi * (k₂ : ℝ) * x.2)
  | ⟨2, _⟩ => ∫ x in posHalfSquare, f.toFun x * green1DPhi2 (spatialMass m k₂) x.1 * Real.cos (2 * Real.pi * (k₂ : ℝ) * x.2)
  | ⟨3, _⟩ => ∫ x in posHalfSquare, f.toFun x * green1DPhi2 (spatialMass m k₂) x.1 * Real.sin (2 * Real.pi * (k₂ : ℝ) * x.2)

private lemma volume_posHalfSquare_ne_top : volume posHalfSquare ≠ ∞ := by
  rw [posHalfSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
private lemma posHalfSquare_subset_unitSquare : posHalfSquare ⊆ unitSquare := fun _ hx => ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
private lemma posTimeTest_zero_of_notMem (f : PosTimeTest) {x : ℝ × ℝ} (hx : x ∈ unitSquare) (hnp : x ∉ posHalfSquare) :
    f.toFun x = 0 := f.support_pos x hx (by by_contra hle; push Not at hle; exact hnp ⟨⟨hx.1.1, hle⟩, hx.2⟩)
private lemma setIntegral_unitSquare_eq_posHalfSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hzero : ∀ x ∈ unitSquare, x ∉ posHalfSquare → F x = 0) :
    ∫ x in unitSquare, F x = ∫ x in posHalfSquare, F x := by
  rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator measurableSet_posHalfSquare]
  congr 1; ext x; by_cases hp : x ∈ posHalfSquare
  · simp [hp, posHalfSquare_subset_unitSquare hp]
  · by_cases hu : x ∈ unitSquare <;> simp [hp, hu, hzero]

private lemma integrableOn_mul_cexp {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ}
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) (k : ℤ × ℤ) :
    IntegrableOn (fun x : ℝ × ℝ => (f x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2))) unitSquare volume := by
  refine (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
  rw [norm_mul, show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2) =
    ((2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hf_bd x hx

private lemma reflectedFeat_sq_le (m : ℝ) (hm : 0 < m) (k₂ : ℤ) (a : Fin 4) (f : PosTimeTest) :
    (reflectedFeat m k₂ a f) ^ 2 ≤ f.bound ^ 2 / (8 * (spatialMass m k₂) ^ 2) := by
  have hω : 0 < spatialMass m k₂ := spatialMass_pos hm k₂
  have hphi_int_le : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t, 0 ≤ φ t) →
      (∫ t in (0 : ℝ)..(1 / 2), (φ t) ^ 2 = (4 * (spatialMass m k₂) ^ 2)⁻¹) →
      ∀ g : ℝ → ℝ, Continuous g → (∀ s, |g s| ≤ 1) →
      (∫ x in posHalfSquare, f.toFun x * φ x.1 * g x.2) ^ 2 ≤
        f.bound ^ 2 / (8 * (spatialMass m k₂) ^ 2) := by
    intro φ hφ_cont hφ_nn hφ_sq g hg_cont hg_bd
    have hphi_L1 : ∫ t in (0 : ℝ)..(1 / 2), φ t ≤ (Real.sqrt 2)⁻¹ * (2 * spatialMass m k₂)⁻¹ := by
      set I := ∫ t in (0 : ℝ)..(1 / 2), φ t
      have hsub : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), (φ t - 2 * I) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hexp : ∫ t in (0 : ℝ)..(1 / 2), (φ t - 2 * I) ^ 2 =
          (∫ t in (0 : ℝ)..(1 / 2), (φ t) ^ 2) - 4 * I * I + 4 * I ^ 2 * (1 / 2) := by
        rw [show (fun t => (φ t - 2 * I) ^ 2) = fun t => ((φ t) ^ 2 - 4 * I * φ t) + 4 * I ^ 2 from
            funext fun _ => by ring,
          intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => φ t ^ 2).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun t => 4 * I * φ t).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul, I]; ring
      rw [hexp, hφ_sq] at hsub
      have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun t _ => hφ_nn t
      have h2x : (4 * (spatialMass m k₂) ^ 2)⁻¹ = 2 * (8 * (spatialMass m k₂) ^ 2)⁻¹ := by field_simp [hω.ne']; ring
      have hrhs_sq : ((Real.sqrt 2)⁻¹ * (2 * spatialMass m k₂)⁻¹) ^ 2 = (8 * (spatialMass m k₂) ^ 2)⁻¹ := by
        rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num), mul_pow, ← mul_inv]; ring_nf
      nlinarith [hI_nn, (by positivity : 0 ≤ (Real.sqrt 2)⁻¹ * (2 * spatialMass m k₂)⁻¹)]
    have hcomp_int : IntegrableOn (fun x : ℝ × ℝ => f.toFun x * φ x.1 * g x.2) posHalfSquare volume := by
      obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2))).exists_bound_of_continuousOn hφ_cont.continuousOn
      refine (integrableOn_const (C := f.bound * max C 0) volume_posHalfSquare_ne_top).mono'
        (((f.measurable.mul (hφ_cont.measurable.comp measurable_fst)).mul (hg_cont.measurable.comp measurable_snd)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_posHalfSquare] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (hg_bd x.2)).trans
        (mul_le_mul (f.abs_le x (posHalfSquare_subset_unitSquare hx))
          ((by simpa [Real.norm_eq_abs] using hC x.1 hx.1 : |φ x.1| ≤ C).trans (le_max_left C 0)) (abs_nonneg _) f.bound_nonneg)
    have hdom_int : IntegrableOn (fun x : ℝ × ℝ => f.bound * φ x.1) posHalfSquare volume :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have habs : |∫ x in posHalfSquare, f.toFun x * φ x.1 * g x.2| ≤ f.bound * ∫ t in (0 : ℝ)..(1 / 2), φ t := by
      calc |∫ x in posHalfSquare, f.toFun x * φ x.1 * g x.2|
          ≤ ∫ x in posHalfSquare, |f.toFun x * φ x.1 * g x.2| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ × ℝ => f.toFun x * φ x.1 * g x.2)
        _ ≤ ∫ x in posHalfSquare, f.bound * φ x.1 := setIntegral_mono_on hcomp_int.abs hdom_int measurableSet_posHalfSquare fun x hx => by
            rw [abs_mul, abs_mul, abs_of_nonneg (hφ_nn x.1)]
            exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hφ_nn x.1)) (hg_bd x.2)).trans
              (mul_le_mul_of_nonneg_right (f.abs_le x (posHalfSquare_subset_unitSquare hx)) (hφ_nn x.1))
        _ = f.bound * ∫ t in (0 : ℝ)..(1 / 2), φ t := by
            have hdom_p : IntegrableOn (fun x : ℝ × ℝ => f.bound * φ x.1) (Set.Icc 0 (1 / 2) ×ˢ Set.Icc 0 1) (volume.prod volume) := by
              rwa [← Measure.volume_eq_prod]
            rw [posHalfSquare, Measure.volume_eq_prod, setIntegral_prod _ hdom_p]
            simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), intervalIntegral.integral_const_mul]; simp
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (habs.trans (mul_le_mul_of_nonneg_left hphi_L1 f.bound_nonneg)) 2
    rw [sq_abs, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num), mul_pow] at hsq
    exact hsq.trans_eq (by field_simp [hω.ne']; ring)
  have h1_nn : ∀ t, 0 ≤ green1DPhi1 (spatialMass m k₂) t := fun _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have h2_nn : ∀ t, 0 ≤ green1DPhi2 (spatialMass m k₂) t := fun _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  fin_cases a
  · exact hphi_int_le _ (by unfold green1DPhi1; fun_prop) h1_nn (integral_green1DPhi_sq hω).1 _ (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  · exact hphi_int_le _ (by unfold green1DPhi1; fun_prop) h1_nn (integral_green1DPhi_sq hω).1 _ (by fun_prop) (fun _ => Real.abs_sin_le_one _)
  · exact hphi_int_le _ (by unfold green1DPhi2; fun_prop) h2_nn (integral_green1DPhi_sq hω).2 _ (by fun_prop) (fun _ => Real.abs_cos_le_one _)
  · exact hphi_int_le _ (by unfold green1DPhi2; fun_prop) h2_nn (integral_green1DPhi_sq hω).2 _ (by fun_prop) (fun _ => Real.abs_sin_le_one _)

theorem summable_reflectedFeat_sq (m : ℝ) (hm : 0 < m) (f : PosTimeTest) :
    Summable (fun p : ℤ × Fin 4 => (reflectedFeat m p.1 p.2 f) ^ 2) := by
  have h1d : Summable (fun k₂ : ℤ => f.bound ^ 2 / (8 * (spatialMass m k₂) ^ 2)) :=
    ((summable_inv_two_pi_sq_add hm).mul_left (f.bound ^ 2 / 8)).congr fun k₂ => by
      rw [spatialMass_sq]; field_simp [(by positivity : (2 * Real.pi * (k₂ : ℝ)) ^ 2 + m ^ 2 ≠ 0)]
  have hprod : Summable (fun p : ℤ × Fin 4 => f.bound ^ 2 / (8 * (spatialMass m p.1) ^ 2)) :=
    (summable_prod_of_nonneg fun _ => by positivity).mpr
      ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _), by
        simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul] using h1d.mul_left 4⟩
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => reflectedFeat_sq_le m hm p.1 p.2 f) hprod

theorem tendsto_wickSmeared_one_L2 (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    Tendsto (fun N : ℕ => ∫ ω, (wickSmeared m N 1 f ω - phiSmeared m hm hf_meas hM hf_bd ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := by
  have heq : ∀ N, ∫ ω, (wickSmeared m N 1 f ω - phiSmeared m hm hf_meas hM hf_bd ω) ^ 2 ∂gffMeasure m hm =
      ‖wickSmearedLp m hm N 1 hf_meas hM hf_bd -
        wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd‖ ^ 2 := fun N => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N 1 hf_meas hM hf_bd)
        (wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd),
      MemLp.coeFn_toLp (memLp_wickSmeared m hm N 1 hf_meas hM hf_bd 2 (by simp)),
      phiSmeared_ae_eq m hm hf_meas hM hf_bd] with ω hsub ha hb
    rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
  simp_rw [heq]
  simpa [sub_self] using (((tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd).sub
    (tendsto_const_nhds (x := wickSmearedLimit m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd))).norm).pow 2

theorem phiSmeared_ae_eq_of_L2_limit (m : ℝ) (hm : 0 < m) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    {G : GFFSample → ℝ} (hG : MemLp G 2 (gffMeasure m hm))
    (hlim : Tendsto (fun N : ℕ => ∫ ω, (wickSmeared m N 1 f ω - G ω) ^ 2 ∂gffMeasure m hm) atTop (nhds 0)) :
    G =ᵐ[gffMeasure m hm] phiSmeared m hm hf_meas hM hf_bd := by
  have ht : Tendsto (fun N => wickSmearedLp m hm N 1 hf_meas hM hf_bd) atTop (nhds (hG.toLp G)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩; rw [dist_eq_norm]
    have hsq : ‖wickSmearedLp m hm N 1 hf_meas hM hf_bd - hG.toLp G‖ ^ 2 =
        ∫ ω, (wickSmeared m N 1 f ω - G ω) ^ 2 ∂gffMeasure m hm := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N 1 hf_meas hM hf_bd) (hG.toLp G),
        MemLp.coeFn_toLp (memLp_wickSmeared m hm N 1 hf_meas hM hf_bd 2 (by simp)), hG.coeFn_toLp] with ω hsub ha hb
      rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), ← hsq] at hlt
    nlinarith [norm_nonneg (wickSmearedLp m hm N 1 hf_meas hM hf_bd - hG.toLp G)]
  have hEq := tendsto_nhds_unique ht (tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) hf_meas hM hf_bd)
  exact (hG.coeFn_toLp.symm.trans (by rw [hEq])).trans (phiSmeared_ae_eq m hm hf_meas hM hf_bd).symm

theorem phiSmearedPos_timeReflect_ae (m : ℝ) (hm : 0 < m) (g : PosTimeTest)
    (hg_tr_meas : Measurable (fun x => g.toFun (timeReflect x)))
    (hg_tr_bd : ∀ x ∈ unitSquare, |g.toFun (timeReflect x)| ≤ g.bound) :
    (fun ω => phiSmearedPos m hm g (gffTimeReflect ω)) =ᵐ[gffMeasure m hm]
      phiSmeared m hm hg_tr_meas g.bound_nonneg hg_tr_bd := by
  have hmem : MemLp (fun ω => phiSmearedPos m hm g (gffTimeReflect ω)) 2 (gffMeasure m hm) :=
    ((Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm g.measurable g.bound_nonneg g.abs_le).symm).comp_measurePreserving
      (measurePreserving_gffTimeReflect m hm)
  refine phiSmeared_ae_eq_of_L2_limit m hm hg_tr_meas g.bound_nonneg hg_tr_bd hmem ?_
  refine (tendsto_wickSmeared_one_L2 m hm g.measurable g.bound_nonneg g.abs_le).congr fun N => ?_
  change ∫ ω, (wickSmeared m N 1 g.toFun ω - phiSmearedPos m hm g ω) ^ 2 ∂gffMeasure m hm = _
  rw [← integral_gffTimeReflect m hm (fun ω => (wickSmeared m N 1 g.toFun ω - phiSmearedPos m hm g ω) ^ 2)]
  exact integral_congr_ae (Eventually.of_forall fun ω => by
    dsimp only; rw [wickSmeared_timeReflect m N 1 g.measurable g.bound_nonneg g.abs_le])

/-! ### 2. Exact Positive-Semidefinite Factorization of the Reflected 2-Point Covariance -/

/-- **Exact positive-semidefinite factorization of the reflected 2-point covariance:**
`E[φ(g)(Θ ω) * φ(f)(ω)] = ∑' p : ℤ × Fin 4, reflectedFeat m p.1 p.2 g * reflectedFeat m p.1 p.2 f`. -/
theorem hasSum_integral_phiSmearedPos_timeReflect_mul (m : ℝ) (hm : 0 < m) (g f : PosTimeTest) :
    HasSum (fun p : ℤ × Fin 4 => reflectedFeat m p.1 p.2 g * reflectedFeat m p.1 p.2 f)
      (∫ ω, phiSmearedPos m hm g (gffTimeReflect ω) * phiSmearedPos m hm f ω ∂gffMeasure m hm) := by
  have htr_meas : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hg_tr_meas : Measurable (fun x => g.toFun (timeReflect x)) := g.measurable.comp htr_meas
  have hg_tr_bd : ∀ x ∈ unitSquare, |g.toFun (timeReflect x)| ≤ g.bound := fun x hx =>
    g.abs_le (timeReflect x) (timeReflect_mem_unitSquare.mpr hx)
  have hlim_L : Tendsto (fun N : ℕ =>
      ∫ ω, wickSmeared m N 1 (fun x => g.toFun (timeReflect x)) ω * wickSmeared m N 1 f.toFun ω ∂gffMeasure m hm)
      atTop (nhds (∫ ω, phiSmearedPos m hm g (gffTimeReflect ω) * phiSmearedPos m hm f ω ∂gffMeasure m hm)) := by
    have h1 : ∀ N : ℕ, ∫ ω, wickSmeared m N 1 (fun x => g.toFun (timeReflect x)) ω * wickSmeared m N 1 f.toFun ω ∂gffMeasure m hm =
        inner ℝ (wickSmearedLp m hm N 1 hg_tr_meas g.bound_nonneg hg_tr_bd)
          (wickSmearedLp m hm N 1 f.measurable f.bound_nonneg f.abs_le) := fun N => by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared m hm N 1 hg_tr_meas g.bound_nonneg hg_tr_bd 2 (by simp)),
        MemLp.coeFn_toLp (memLp_wickSmeared m hm N 1 f.measurable f.bound_nonneg f.abs_le 2 (by simp))] with ω h1 h2
      dsimp only [wickSmearedLp]; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ∫ ω, phiSmearedPos m hm g (gffTimeReflect ω) * phiSmearedPos m hm f ω ∂gffMeasure m hm =
        inner ℝ (wickSmearedLimit m hm (by omega : 1 ≤ 1) hg_tr_meas g.bound_nonneg hg_tr_bd)
          (wickSmearedLimit m hm (by omega : 1 ≤ 1) f.measurable f.bound_nonneg f.abs_le) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [phiSmearedPos_timeReflect_ae m hm g hg_tr_meas hg_tr_bd,
        phiSmeared_ae_eq m hm hg_tr_meas g.bound_nonneg hg_tr_bd,
        phiSmeared_ae_eq m hm f.measurable f.bound_nonneg f.abs_le] with ω htr h1 h2
      rw [htr, h1, show phiSmearedPos m hm f ω = phiSmeared m hm f.measurable f.bound_nonneg f.abs_le ω from rfl,
        h2, RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [h1, h2]
    exact (tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) hg_tr_meas g.bound_nonneg hg_tr_bd).inner
      (tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) f.measurable f.bound_nonneg f.abs_le)
  let term : ℤ × ℤ → ℝ := fun k =>
    (gffEig m k)⁻¹ * (fHat (fun x => g.toFun (timeReflect x)) k * conj (fHat f.toFun k)).re
  have hL_eq : ∀ N : ℕ,
      ∫ ω, wickSmeared m N 1 (fun x => g.toFun (timeReflect x)) ω * wickSmeared m N 1 f.toFun ω ∂gffMeasure m hm =
        ∑ k ∈ box2D N, term k := fun N => by
    rw [integral_wickSmeared_mul m hm le_rfl 1 1 hg_tr_meas f.measurable g.bound_nonneg f.bound_nonneg hg_tr_bd f.abs_le]
    simp only [↓reduceIte, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    have hC : ((∫ x in unitSquare, ∫ y in unitSquare, gffCov m N x y * (g.toFun (timeReflect x) * f.toFun y) : ℝ) : ℂ) =
        ∑ k ∈ box2D N, ((gffEig m k)⁻¹ : ℂ) * (fHat (fun x => g.toFun (timeReflect x)) k * conj (fHat f.toFun k)) := by
      have hconj_y : ∀ k : ℤ × ℤ, ∫ y in unitSquare, (f.toFun y : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 : ℂ) * y.1 + (k.2 : ℂ) * y.2))) = conj (fHat f.toFun k) := fun k => by
        rw [fHat, ← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]; congr 2; ring
      have hIy : ∀ x : ℝ × ℝ, ∫ y in unitSquare, ((gffCov m N x y * (g.toFun (timeReflect x) * f.toFun y) : ℝ) : ℂ) =
          ∑ k ∈ box2D N, ((gffEig m k)⁻¹ : ℂ) * (((g.toFun (timeReflect x) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2))) * conj (fHat f.toFun k)) := fun x => by
        have hrew : (fun y : ℝ × ℝ => ((gffCov m N x y * (g.toFun (timeReflect x) * f.toFun y) : ℝ) : ℂ)) =
            fun y => ∑ k ∈ box2D N, ((gffEig m k)⁻¹ : ℂ) * (((g.toFun (timeReflect x) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2))) *
              ((f.toFun y : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 : ℂ) * y.1 + (k.2 : ℂ) * y.2))))) :=
          funext fun y => by
            rw [Complex.ofReal_mul, Complex.ofReal_mul, gffCov_ofReal_eq_cexp, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsp : 2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x.1 - y.1) + (k.2 : ℂ) * (x.2 - y.2)) =
                2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2) +
                -(2 * Real.pi * Complex.I * ((k.1 : ℂ) * y.1 + (k.2 : ℂ) * y.2)) := by ring
            rw [hsp, Complex.exp_add]; ring
        rw [hrew, integral_finsetSum _ fun k _ => by
          refine (((integrableOn_mul_cexp f.measurable f.abs_le (-k)).const_mul
            ((g.toFun (timeReflect x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2)))).const_mul
            ((gffEig m k)⁻¹ : ℂ)).congr (Eventually.of_forall fun y => ?_)
          dsimp only
          have hex : 2 * Real.pi * Complex.I * (((-k).1 : ℂ) * y.1 + ((-k).2 : ℂ) * y.2) =
              -(2 * Real.pi * Complex.I * ((k.1 : ℂ) * y.1 + (k.2 : ℂ) * y.2)) := by
            simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
          rw [hex]]
        exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_const_mul, hconj_y]
      have hof1 : ∀ x : ℝ × ℝ, ((∫ y in unitSquare, gffCov m N x y * (g.toFun (timeReflect x) * f.toFun y) : ℝ) : ℂ) =
          ∫ y in unitSquare, ((gffCov m N x y * (g.toFun (timeReflect x) * f.toFun y) : ℝ) : ℂ) := fun _ =>
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [show ((∫ x in unitSquare, ∫ y in unitSquare, gffCov m N x y * (g.toFun (timeReflect x) * f.toFun y) : ℝ) : ℂ) =
          ∫ x in unitSquare, ((∫ y in unitSquare, gffCov m N x y * (g.toFun (timeReflect x) * f.toFun y) : ℝ) : ℂ) from
        (integral_ofReal (𝕜 := ℂ)).symm]
      simp_rw [hof1, hIy]
      rw [integral_finsetSum _ fun k _ => ((integrableOn_mul_cexp hg_tr_meas hg_tr_bd k).mul_const _).const_mul _]
      exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_mul_const, ← fHat]
    simpa [Complex.ofReal_re, Complex.re_sum, term] using congrArg Complex.re hC
  have hterm_summable : Summable term := by
    have hnorm : Summable (fun k : ℤ × ℤ => ‖term k‖) := by
      refine summable_of_sum_le (f := fun k => ‖term k‖) (fun _ => norm_nonneg _)
        (c := (m ^ 2)⁻¹ * (g.bound ^ 2 + f.bound ^ 2) / 2) fun S => ?_
      have h1 : ∀ k ∈ S, ‖term k‖ ≤ (m ^ 2)⁻¹ * ((‖fHat (fun x => g.toFun (timeReflect x)) k‖ ^ 2 + ‖fHat f.toFun k‖ ^ 2) / 2) := fun k _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (gffEig_pos hm k).le)]
        have hre : |(fHat (fun x => g.toFun (timeReflect x)) k * conj (fHat f.toFun k)).re| ≤
            ‖fHat (fun x => g.toFun (timeReflect x)) k‖ * ‖fHat f.toFun k‖ :=
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
        have ham : ‖fHat (fun x => g.toFun (timeReflect x)) k‖ * ‖fHat f.toFun k‖ ≤
            (‖fHat (fun x => g.toFun (timeReflect x)) k‖ ^ 2 + ‖fHat f.toFun k‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖fHat (fun x => g.toFun (timeReflect x)) k‖ - ‖fHat f.toFun k‖)]
        have heig : (gffEig m k)⁻¹ ≤ (m ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hm)
          (by unfold gffEig; nlinarith [sq_nonneg (2 * Real.pi * (k.1 : ℝ)), sq_nonneg (2 * Real.pi * (k.2 : ℝ))])
        exact (mul_le_mul_of_nonneg_left (hre.trans ham) (inv_nonneg.mpr (gffEig_pos hm k).le)).trans
          (mul_le_mul_of_nonneg_right heig (by positivity))
      have hbes : ∀ (h : ℝ × ℝ → ℝ) (hhm : Measurable h) (B : ℝ) (hB : 0 ≤ B) (hbd : ∀ x ∈ unitSquare, |h x| ≤ B),
          ∑ k ∈ S, ‖fHat h k‖ ^ 2 ≤ B ^ 2 := fun h hhm B hB hbd => (bessel_unitSquare hhm hB hbd S).trans <| by
        calc ∫ x in unitSquare, (h x) ^ 2
            ≤ ∫ _x in unitSquare, B ^ 2 := setIntegral_mono_on ((integrableOn_const (C := B ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
                (hhm.pow_const 2).aestronglyMeasurable (by filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx; rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2))
              (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) measurableSet_unitSquare
              (fun x hx => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2)
          _ = B ^ 2 := by simp [Measure.real_def]
      calc ∑ k ∈ S, ‖term k‖
          ≤ ∑ k ∈ S, (m ^ 2)⁻¹ * ((‖fHat (fun x => g.toFun (timeReflect x)) k‖ ^ 2 + ‖fHat f.toFun k‖ ^ 2) / 2) := Finset.sum_le_sum h1
        _ = (m ^ 2)⁻¹ * ((∑ k ∈ S, ‖fHat (fun x => g.toFun (timeReflect x)) k‖ ^ 2 + ∑ k ∈ S, ‖fHat f.toFun k‖ ^ 2) / 2) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ (m ^ 2)⁻¹ * (g.bound ^ 2 + f.bound ^ 2) / 2 := by
            have := hbes _ hg_tr_meas g.bound g.bound_nonneg hg_tr_bd; have := hbes _ f.measurable f.bound f.bound_nonneg f.abs_le
            have : 0 ≤ (m ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg m); nlinarith
    exact hnorm.of_norm
  have htsum_eq : ∫ ω, phiSmearedPos m hm g (gffTimeReflect ω) * phiSmearedPos m hm f ω ∂gffMeasure m hm = ∑' k : ℤ × ℤ, term k := by
    have ht_box : Tendsto (fun N : ℕ => ∑ k ∈ box2D N, term k) atTop (nhds (∑' k : ℤ × ℤ, term k)) := by
      have hhas := hterm_summable.hasSum; rw [HasSum] at hhas
      refine hhas.comp (tendsto_atTop_atTop.mpr fun S => ⟨S.sup (fun k => max k.1.natAbs k.2.natAbs), fun N hN k hk => ?_⟩)
      have hle : max k.1.natAbs k.2.natAbs ≤ N := (Finset.le_sup hk).trans hN
      simp only [box2D, Finset.mem_product, Finset.mem_Icc]
      have := (le_max_left k.1.natAbs k.2.natAbs).trans hle; have := (le_max_right k.1.natAbs k.2.natAbs).trans hle; omega
    exact tendsto_nhds_unique (hlim_L.congr hL_eq) ht_box
  have hfub : ∑' k : ℤ × ℤ, term k = ∑' k₂ : ℤ, ∑' k₁ : ℤ, term (k₁, k₂) := by
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq term]
    exact (hterm_summable.comp_injective (Equiv.prodComm ℤ ℤ).injective).tsum_prod'
      (fun _ => hterm_summable.comp_injective fun _ _ h => by simpa using h)
  have hinner : ∀ k₂ : ℤ, ∑' k₁ : ℤ, term (k₁, k₂) =
      ∑ a : Fin 4, reflectedFeat m k₂ a g * reflectedFeat m k₂ a f := fun k₂ => by
    let μ2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.restrict posHalfSquare).prod (volume.restrict posHalfSquare)
    have : IsFiniteMeasure (volume.restrict posHalfSquare) := ⟨by simpa using volume_posHalfSquare_ne_top.lt_top⟩
    have hae_z : ∀ᵐ z ∂μ2, z.1 ∈ posHalfSquare ∧ z.2 ∈ posHalfSquare :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_posHalfSquare.prod measurableSet_posHalfSquare)).mpr
        (by filter_upwards [ae_restrict_mem measurableSet_posHalfSquare] with x hx
            filter_upwards [ae_restrict_mem measurableSet_posHalfSquare] with y hy; exact ⟨hx, hy⟩)
    have hint_c : ∀ k₁ : ℤ, Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((g.toFun z.1 * f.toFun z.2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - z.1.1 - z.2.1) + (k₂ : ℂ) * (z.1.2 - z.2.2)))) μ2 := fun k₁ => by
      refine (integrable_const (g.bound * f.bound)).mono'
        (((Complex.continuous_ofReal.measurable.comp ((g.measurable.comp measurable_fst).mul
          (f.measurable.comp measurable_snd))).mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable) ?_
      filter_upwards [hae_z] with z ⟨hx, hy⟩
      rw [norm_mul, show 2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - z.1.1 - z.2.1) + (k₂ : ℂ) * (z.1.2 - z.2.2)) =
          ((2 * Real.pi * ((k₁ : ℝ) * (1 - z.1.1 - z.2.1) + (k₂ : ℝ) * (z.1.2 - z.2.2)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (g.abs_le z.1 (posHalfSquare_subset_unitSquare hx))
        (f.abs_le z.2 (posHalfSquare_subset_unitSquare hy)) (abs_nonneg _) g.bound_nonneg
    have hterm_int : ∀ k₁ : ℤ, term (k₁, k₂) =
        ∫ z, (gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * ((k₁ : ℝ) * (1 - z.1.1 - z.2.1) + (k₂ : ℝ) * (z.1.2 - z.2.2))) *
          (g.toFun z.1 * f.toFun z.2) ∂μ2 := fun k₁ => by
      have hgt : fHat (fun x => g.toFun (timeReflect x)) (k₁, k₂) =
          ∫ x in posHalfSquare, (g.toFun x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - x.1) + (k₂ : ℂ) * x.2)) := by
        unfold fHat
        rw [← integral_unitSquare_timeReflect (integrableOn_mul_cexp hg_tr_meas hg_tr_bd (k₁, k₂)),
          show (fun x : ℝ × ℝ => (g.toFun (timeReflect (timeReflect x)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (timeReflect x).1 + (k₂ : ℂ) * (timeReflect x).2))) =
            fun x => (g.toFun x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - x.1) + (k₂ : ℂ) * x.2)) from
          funext fun x => by simp [timeReflect]]
        exact setIntegral_unitSquare_eq_posHalfSquare fun x hx hnp => by simp [posTimeTest_zero_of_notMem g hx hnp]
      have hfc : conj (fHat f.toFun (k₁, k₂)) =
          ∫ y in posHalfSquare, (f.toFun y : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((k₁ : ℂ) * y.1 + (k₂ : ℂ) * y.2))) := by
        rw [fHat, ← integral_conj,
          show (fun y : ℝ × ℝ => conj ((f.toFun y : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * y.1 + (k₂ : ℂ) * y.2)))) =
            fun y => (f.toFun y : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((k₁ : ℂ) * y.1 + (k₂ : ℂ) * y.2))) from
          funext fun y => by
            rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
            simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]; congr 2; ring]
        exact setIntegral_unitSquare_eq_posHalfSquare fun y hy hnp => by simp [posTimeTest_zero_of_notMem f hy hnp]
      have hgf_prod : fHat (fun x => g.toFun (timeReflect x)) (k₁, k₂) * conj (fHat f.toFun (k₁, k₂)) =
          ∫ z, ((g.toFun z.1 * f.toFun z.2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - z.1.1 - z.2.1) + (k₂ : ℂ) * (z.1.2 - z.2.2))) ∂μ2 := by
        rw [hgt, hfc, ← integral_mul_const]
        have hstep : ∫ x in posHalfSquare, (g.toFun x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - x.1) + (k₂ : ℂ) * x.2)) *
            (∫ y in posHalfSquare, (f.toFun y : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((k₁ : ℂ) * y.1 + (k₂ : ℂ) * y.2)))) =
            ∫ x in posHalfSquare, ∫ y in posHalfSquare, ((g.toFun x * f.toFun y : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - x.1 - y.1) + (k₂ : ℂ) * (x.2 - y.2))) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; push_cast
          have hsp : 2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - x.1 - y.1) + (k₂ : ℂ) * (x.2 - y.2)) =
              2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - x.1) + (k₂ : ℂ) * x.2) +
              -(2 * Real.pi * Complex.I * ((k₁ : ℂ) * y.1 + (k₂ : ℂ) * y.2)) := by ring
          rw [hsp, Complex.exp_add]; ring
        rw [hstep]; exact (integral_prod _ (hint_c k₁)).symm
      dsimp only [term]; rw [hgf_prod]
      have hre_int := (Complex.reCLM.integral_comp_comm (hint_c k₁)).symm
      dsimp only [Complex.reCLM_apply] at hre_int
      rw [hre_int, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have hre_e : (Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - z.1.1 - z.2.1) + (k₂ : ℂ) * (z.1.2 - z.2.2)))).re =
          Real.cos (2 * Real.pi * ((k₁ : ℝ) * (1 - z.1.1 - z.2.1) + (k₂ : ℝ) * (z.1.2 - z.2.2))) := by
        rw [show 2 * Real.pi * Complex.I * ((k₁ : ℂ) * (1 - z.1.1 - z.2.1) + (k₂ : ℂ) * (z.1.2 - z.2.2)) =
          ((2 * Real.pi * ((k₁ : ℝ) * (1 - z.1.1 - z.2.1) + (k₂ : ℝ) * (z.1.2 - z.2.2)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      rw [Complex.re_ofReal_mul, hre_e]; ring
    let F : ℤ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun k₁ z =>
      (gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * ((k₁ : ℝ) * (1 - z.1.1 - z.2.1) + (k₂ : ℝ) * (z.1.2 - z.2.2))) *
        (g.toFun z.1 * f.toFun z.2)
    have hsum_k1 : Summable (fun k₁ : ℤ => (gffEig m (k₁, k₂))⁻¹) :=
      (summable_inv_two_pi_sq_add (spatialMass_pos hm k₂)).congr fun k₁ => by rw [gffEig_eq_spatialMass]
    have hswap : ∑' k₁ : ℤ, term (k₁, k₂) = ∫ z, (∑' k₁ : ℤ, F k₁ z) ∂μ2 := by
      simp_rw [hterm_int]
      have hF_m : ∀ k₁ : ℤ, AEStronglyMeasurable (F k₁) μ2 := fun k₁ =>
        ((measurable_const.mul (by fun_prop : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.cos (2 * Real.pi * ((k₁ : ℝ) * (1 - z.1.1 - z.2.1) + (k₂ : ℝ) * (z.1.2 - z.2.2)))).measurable).mul
          ((g.measurable.comp measurable_fst).mul (f.measurable.comp measurable_snd))).aestronglyMeasurable
      rw [integral_tsum (f := F) hF_m]
      have hle : ∀ k₁ : ℤ, ∫⁻ z, ‖F k₁ z‖ₑ ∂μ2 ≤ ENNReal.ofReal ((gffEig m (k₁, k₂))⁻¹ * (g.bound * f.bound)) * μ2 Set.univ := fun k₁ => by
        have heig_nn : 0 ≤ (gffEig m (k₁, k₂))⁻¹ := inv_nonneg.mpr (gffEig_pos hm (k₁, k₂)).le
        calc ∫⁻ z, ‖F k₁ z‖ₑ ∂μ2
            ≤ ∫⁻ _z, ENNReal.ofReal ((gffEig m (k₁, k₂))⁻¹ * (g.bound * f.bound)) ∂μ2 := by
              refine lintegral_mono_ae ?_; filter_upwards [hae_z] with z ⟨hx, hy⟩
              rw [Real.enorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [F]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg heig_nn]
              calc (gffEig m (k₁, k₂))⁻¹ * |Real.cos _| * (|g.toFun z.1| * |f.toFun z.2|)
                  ≤ (gffEig m (k₁, k₂))⁻¹ * 1 * (g.bound * f.bound) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) heig_nn)
                      (mul_le_mul (g.abs_le z.1 (posHalfSquare_subset_unitSquare hx))
                        (f.abs_le z.2 (posHalfSquare_subset_unitSquare hy)) (abs_nonneg _) g.bound_nonneg)
                      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg heig_nn zero_le_one)
                _ = _ := by ring
          _ = ENNReal.ofReal ((gffEig m (k₁, k₂))⁻¹ * (g.bound * f.bound)) * μ2 Set.univ := by simp
      refine ((ENNReal.tsum_le_tsum hle).trans_lt ?_).ne
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k₁ => mul_nonneg (inv_nonneg.mpr (gffEig_pos hm (k₁, k₂)).le)
            (mul_nonneg g.bound_nonneg f.bound_nonneg)) (hsum_k1.mul_right _)]
        exact ENNReal.ofReal_lt_top) (measure_lt_top μ2 Set.univ)
    rw [hswap]
    have hpt : ∀ᵐ z ∂μ2, (∑' k₁ : ℤ, F k₁ z) =
        green1D (spatialMass m k₂) (1 - z.1.1 - z.2.1) * Real.cos (2 * Real.pi * (k₂ : ℝ) * (z.1.2 - z.2.2)) *
          (g.toFun z.1 * f.toFun z.2) := by
      filter_upwards [hae_z] with z ⟨hx, hy⟩
      have hu : 1 - z.1.1 - z.2.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1.2, hy.1.2], by linarith [hx.1.1, hy.1.1]⟩
      have hcos_sum : HasSum (fun k₁ : ℤ => (gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1)))
          (green1D (spatialMass m k₂) (1 - z.1.1 - z.2.1)) :=
        (hasSum_green1D (spatialMass_pos hm k₂) hu).congr_fun fun k₁ => by rw [gffEig_eq_spatialMass]
      have hsin_sum : Summable (fun k₁ : ℤ => (gffEig m (k₁, k₂))⁻¹ * Real.sin (2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1))) :=
        Summable.of_norm_bounded (g := fun k₁ => (gffEig m (k₁, k₂))⁻¹) hsum_k1 fun k₁ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (gffEig_pos hm (k₁, k₂)).le)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (gffEig_pos hm (k₁, k₂)).le) (Real.abs_sin_le_one _)
      have hsin_zero : ∑' k₁ : ℤ, (gffEig m (k₁, k₂))⁻¹ * Real.sin (2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1)) = 0 := by
        have hneg : ∑' k₁ : ℤ, (gffEig m (k₁, k₂))⁻¹ * Real.sin (2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1)) =
            -(∑' k₁ : ℤ, (gffEig m (k₁, k₂))⁻¹ * Real.sin (2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1))) := by
          conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
          rw [← tsum_neg]; congr 1; ext k₁
          have he : gffEig m (-k₁, k₂) = gffEig m (k₁, k₂) := by unfold gffEig; simp
          rw [Equiv.neg_apply, he, Int.cast_neg,
            show 2 * Real.pi * -(k₁ : ℝ) * (1 - z.1.1 - z.2.1) = -(2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1)) by ring,
            Real.sin_neg]; ring
        linarith
      have hF_split : ∀ k₁ : ℤ, F k₁ z =
          ((gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1))) *
            (Real.cos (2 * Real.pi * (k₂ : ℝ) * (z.1.2 - z.2.2)) * (g.toFun z.1 * f.toFun z.2)) -
          ((gffEig m (k₁, k₂))⁻¹ * Real.sin (2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1))) *
            (Real.sin (2 * Real.pi * (k₂ : ℝ) * (z.1.2 - z.2.2)) * (g.toFun z.1 * f.toFun z.2)) := fun k₁ => by
        dsimp only [F]
        rw [show 2 * Real.pi * ((k₁ : ℝ) * (1 - z.1.1 - z.2.1) + (k₂ : ℝ) * (z.1.2 - z.2.2)) =
            2 * Real.pi * (k₁ : ℝ) * (1 - z.1.1 - z.2.1) + 2 * Real.pi * (k₂ : ℝ) * (z.1.2 - z.2.2) by ring,
          Real.cos_add]; ring
      simp_rw [hF_split]
      rw [Summable.tsum_sub (hcos_sum.summable.mul_right _) (hsin_sum.mul_right _),
        tsum_mul_right, tsum_mul_right, hcos_sum.tsum_eq, hsin_zero, zero_mul, sub_zero]; ring
    rw [integral_congr_ae hpt]
    let rk : Fin 4 → (ℝ × ℝ) → ℝ := fun a x => match a with
      | ⟨0, _⟩ => green1DPhi1 (spatialMass m k₂) x.1 * Real.cos (2 * Real.pi * (k₂ : ℝ) * x.2)
      | ⟨1, _⟩ => green1DPhi1 (spatialMass m k₂) x.1 * Real.sin (2 * Real.pi * (k₂ : ℝ) * x.2)
      | ⟨2, _⟩ => green1DPhi2 (spatialMass m k₂) x.1 * Real.cos (2 * Real.pi * (k₂ : ℝ) * x.2)
      | ⟨3, _⟩ => green1DPhi2 (spatialMass m k₂) x.1 * Real.sin (2 * Real.pi * (k₂ : ℝ) * x.2)
    have hrk_cont : ∀ a : Fin 4, Continuous (rk a) := fun a => by
      fin_cases a <;> dsimp only [rk, green1DPhi1, green1DPhi2] <;> fun_prop
    have hrk_int : ∀ (h : PosTimeTest) (a : Fin 4), IntegrableOn (fun x => h.toFun x * rk a x) posHalfSquare volume := fun h a => by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact posHalfSquare).exists_bound_of_continuousOn (hrk_cont a).continuousOn
      refine (integrableOn_const (C := h.bound * max C 0) volume_posHalfSquare_ne_top).mono'
        (h.measurable.mul (hrk_cont a).measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_posHalfSquare] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h.abs_le x (posHalfSquare_subset_unitSquare hx))
        ((by simpa [Real.norm_eq_abs] using hC x hx : |rk a x| ≤ C).trans (le_max_left _ _)) (abs_nonneg _) h.bound_nonneg
    have hfac : (fun z : (ℝ × ℝ) × (ℝ × ℝ) => green1D (spatialMass m k₂) (1 - z.1.1 - z.2.1) *
        Real.cos (2 * Real.pi * (k₂ : ℝ) * (z.1.2 - z.2.2)) * (g.toFun z.1 * f.toFun z.2)) =
        fun z => ∑ a : Fin 4, (g.toFun z.1 * rk a z.1) * (f.toFun z.2 * rk a z.2) := funext fun z => by
      rw [show 1 - z.1.1 - z.2.1 = 1 - (z.1.1 + z.2.1) by ring, green1D_reflected_eq (spatialMass_pos hm k₂),
        show 2 * Real.pi * (k₂ : ℝ) * (z.1.2 - z.2.2) = 2 * Real.pi * (k₂ : ℝ) * z.1.2 - 2 * Real.pi * (k₂ : ℝ) * z.2.2 by ring,
        Real.cos_sub, Fin.sum_univ_four]; simp only [rk]; ring
    rw [hfac, integral_finsetSum _ fun a _ => (hrk_int g a).mul_prod (hrk_int f a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_prod_mul (f := fun x => g.toFun x * rk a x) (g := fun y => f.toFun y * rk a y)]
    fin_cases a <;> simp only [rk, reflectedFeat, mul_assoc]
  have hsum_all : Summable (fun p : ℤ × Fin 4 => reflectedFeat m p.1 p.2 g * reflectedFeat m p.1 p.2 f) :=
    Summable.of_norm_bounded (g := fun p => ((reflectedFeat m p.1 p.2 g) ^ 2 + (reflectedFeat m p.1 p.2 f) ^ 2) / 2)
      (((summable_reflectedFeat_sq m hm g).add (summable_reflectedFeat_sq m hm f)).div_const 2) fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|reflectedFeat m p.1 p.2 g| - |reflectedFeat m p.1 p.2 f|),
          sq_abs (reflectedFeat m p.1 p.2 g), sq_abs (reflectedFeat m p.1 p.2 f)]
  have hval : ∑' p : ℤ × Fin 4, reflectedFeat m p.1 p.2 g * reflectedFeat m p.1 p.2 f =
      ∫ ω, phiSmearedPos m hm g (gffTimeReflect ω) * phiSmearedPos m hm f ω ∂gffMeasure m hm := by
    rw [htsum_eq, hfub, hsum_all.tsum_prod' (fun _ => summable_of_hasFiniteSupport (Set.toFinite _))]
    exact tsum_congr fun k₂ => by rw [tsum_fintype, hinner k₂]
  rw [← hval]; exact hsum_all.hasSum

/-! ### 3. Schur Product Theorem for `exp(K)` -/

private lemma psd_hadamard_step {r : ℕ} {ι : Type*} {M : Fin r → Fin r → ℝ} {u : ι → Fin r → ℝ}
    (hM : ∀ c : Fin r → ℂ, 0 ≤ (∑ i, ∑ j, conj (c i) * c j * (M i j : ℂ)).re)
    (hu : ∀ i, Summable (fun p : ι => (u p i) ^ 2)) (c : Fin r → ℂ) :
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * ((M i j * ∑' p : ι, u p i * u p j : ℝ) : ℂ)).re := by
  have hsu : ∀ i j, Summable (fun p : ι => u p i * u p j) := fun i j =>
    Summable.of_norm_bounded (g := fun p => ((u p i) ^ 2 + (u p j) ^ 2) / 2)
      (((hu i).add (hu j)).div_const 2) fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|u p i| - |u p j|), sq_abs (u p i), sq_abs (u p j)]
  have hterm_sum : ∀ i j, Summable (fun p : ι => (conj (c i) * c j * (M i j : ℂ)).re * (u p i * u p j)) :=
    fun i j => (hsu i j).mul_left _
  have heq : (∑ i, ∑ j, conj (c i) * c j * ((M i j * ∑' p : ι, u p i * u p j : ℝ) : ℂ)).re =
      ∑' p : ι, (∑ i, ∑ j, conj (c i * (u p i : ℂ)) * (c j * (u p j : ℂ)) * (M i j : ℂ)).re := by
    have h2 : ∑' p : ι, (∑ i, ∑ j, conj (c i * (u p i : ℂ)) * (c j * (u p j : ℂ)) * (M i j : ℂ)).re =
        ∑ i, ∑ j, ∑' p : ι, (conj (c i) * c j * (M i j : ℂ)).re * (u p i * u p j) := by
      have hrew : ∀ p : ι, (∑ i, ∑ j, conj (c i * (u p i : ℂ)) * (c j * (u p j : ℂ)) * (M i j : ℂ)).re =
          ∑ i, ∑ j, (conj (c i) * c j * (M i j : ℂ)).re * (u p i * u p j) := fun p => by
        simp only [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, Complex.conj_ofReal,
          show conj (c i) * (u p i : ℂ) * (c j * (u p j : ℂ)) * (M i j : ℂ) =
            (conj (c i) * c j * (M i j : ℂ)) * ((u p i * u p j : ℝ) : ℂ) by push_cast; ring,
          Complex.re_mul_ofReal]
      simp_rw [hrew]
      rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hterm_sum i j))]
      exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum (fun j _ => hterm_sum i j)
    rw [h2]; simp only [Complex.re_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Complex.re_mul_ofReal, ← tsum_mul_left]
  rw [heq]; exact tsum_nonneg fun p => hM (fun i => c i * (u p i : ℂ))

/-- **Schur product theorem for `exp(K)`:** if `K i j = ∑' p, u p i * u p j` with square-summable
features `u · i`, then the matrix `exp (K i j)` is positive semidefinite over `ℂ`. -/
theorem schur_exp_psd {r : ℕ} {ι : Type*} {u : ι → Fin r → ℝ}
    (hu : ∀ i, Summable (fun p : ι => (u p i) ^ 2)) (c : Fin r → ℂ) :
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * (Real.exp (∑' p : ι, u p i * u p j) : ℂ)).re := by
  let K : Fin r → Fin r → ℝ := fun i j => ∑' p : ι, u p i * u p j
  have hpow : ∀ n : ℕ, ∀ d : Fin r → ℂ, 0 ≤ (∑ i, ∑ j, conj (d i) * d j * (((K i j) ^ n : ℝ) : ℂ)).re := by
    intro n; induction n with
    | zero =>
      intro d
      have h1 : ∑ i, ∑ j, conj (d i) * d j * (((K i j) ^ 0 : ℝ) : ℂ) = conj (∑ i, d i) * (∑ j, d j) := by
        simp only [pow_zero, Complex.ofReal_one, mul_one, map_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h1, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
    | succ k ih =>
      intro d
      have hstep := psd_hadamard_step (M := fun i j => (K i j) ^ k) ih hu d
      refine hstep.trans_eq (congrArg Complex.re (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [pow_succ]))
  have hser : ∀ i j, HasSum (fun n : ℕ => (K i j) ^ n / (n.factorial : ℝ)) (Real.exp (K i j)) := fun i j => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (K i j)
  have hts : ∀ i j, Summable (fun n : ℕ => (conj (c i) * c j).re * ((K i j) ^ n / (n.factorial : ℝ))) :=
    fun i j => (hser i j).summable.mul_left _
  have htot : (∑ i, ∑ j, conj (c i) * c j * (Real.exp (K i j) : ℂ)).re =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (∑ i, ∑ j, conj (c i) * c j * (((K i j) ^ n : ℝ) : ℂ)).re := by
    have h2 : ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (∑ i, ∑ j, conj (c i) * c j * (((K i j) ^ n : ℝ) : ℂ)).re =
        ∑ i, ∑ j, ∑' n : ℕ, (conj (c i) * c j).re * ((K i j) ^ n / (n.factorial : ℝ)) := by
      have hrew : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ * (∑ i, ∑ j, conj (c i) * c j * (((K i j) ^ n : ℝ) : ℂ)).re =
          ∑ i, ∑ j, (conj (c i) * c j).re * ((K i j) ^ n / (n.factorial : ℝ)) := fun n => by
        simp only [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.re_mul_ofReal]; ring
      simp_rw [hrew]
      rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hts i j))]
      exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum (fun j _ => hts i j)
    rw [h2]; simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_mul_ofReal, tsum_mul_left, (hser i j).tsum_eq]
  rw [htot]; exact tsum_nonneg fun n => mul_nonneg (by positivity) (hpow n c)

end

end EverythingIsALie.Bridge.Phi42D
