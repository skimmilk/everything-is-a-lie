/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Discrete

/-!
# Weighted Bergman Discrete Series `D_{n/2}^±` (`n ≥ 2`) of `SU(1, 1) ≅ SL(2, ℝ)`

Constructs the weighted Bergman Hilbert spaces `SU11BergmanSpace n ⊆ L²(𝔻, (1 - |z|²)^{n-2} dz)`
(`n ≥ 2`), proves exact unitarity of the `SU(1, 1)` Möbius action on `bergmanMeasure n`,
proves `SU(1, 1)`-invariance of `SU11BergmanSpace n` via `su11_holomorphic_cocycle_uniform_poly`,
and packages the strongly continuous holomorphic discrete series `su11DiscretePosRep n hn`
(`D_{n/2}^+`) and antiholomorphic discrete series `su11DiscreteNegRep n hn` (`D_{n/2}^-`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real
noncomputable section

/-- Weighted Bergman density `(1 - |z|²)^{n-2}` supported on the open unit disk `𝔻 = ball 0 1`. -/
def bergmanWeight (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  (Metric.ball (0 : ℂ) 1).indicator (fun z => ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (n - 2))) z

/-- Weighted Bergman measure `(1 - |z|²)^{n-2} dz` on `𝔻 ⊂ ℂ`. -/
def bergmanMeasure (n : ℕ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity (bergmanWeight n)

lemma measurable_bergmanWeight (n : ℕ) : Measurable (bergmanWeight n) :=
  (ENNReal.measurable_ofReal.comp ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const (n - 2))).indicator
    Metric.isOpen_ball.measurableSet

instance instIsFiniteMeasure_bergmanMeasure (n : ℕ) : IsFiniteMeasure (bergmanMeasure n) := by
  refine ⟨?_⟩
  rw [bergmanMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ z : ℂ, bergmanWeight n z ∂volume
      ≤ ∫⁻ z : ℂ, (Metric.ball (0 : ℂ) 1).indicator (fun _ => (1 : ℝ≥0∞)) z ∂volume := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
        · rw [bergmanWeight, Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ENNReal.ofReal_one]
          have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by nlinarith [norm_nonneg z]) (by nlinarith [sq_nonneg ‖z‖]))
        · simp [bergmanWeight, hz]
    _ = volume (Metric.ball (0 : ℂ) 1) := by rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_one, Measure.restrict_apply_univ]
    _ < ∞ := measure_ball_lt_top

lemma bergmanMeasure_compl_ball (n : ℕ) : bergmanMeasure n (Metric.ball (0 : ℂ) 1)ᶜ = 0 := by
  rw [bergmanMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet.compl]
  have h0 : ∀ z ∈ (Metric.ball (0 : ℂ) 1)ᶜ, bergmanWeight n z = 0 := fun z hz => by
    simp only [bergmanWeight, Set.indicator_of_notMem hz]
  rw [setLIntegral_congr_fun Metric.isOpen_ball.measurableSet.compl h0, lintegral_zero]

lemma memLp_bergman_bounded {n : ℕ} {f : ℂ → ℂ} (hf_m : AEStronglyMeasurable f (bergmanMeasure n))
    {C : ℝ} (hC : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) : MemLp f 2 (bergmanMeasure n) := by
  refine MemLp.of_bound hf_m (max C 0) ?_
  filter_upwards [ae_iff.mpr (bergmanMeasure_compl_ball n)] with z hz
  exact (hC z (by simpa using hz)).trans (le_max_left C 0)

/-- Holomorphic monomial `z ↦ z^k` in `L²(𝔻, (1 - |z|²)^{n-2} dz)`. -/
def bergmanMono (n k : ℕ) : Lp ℂ 2 (bergmanMeasure n) :=
  (memLp_bergman_bounded ((continuous_pow k).aestronglyMeasurable) (C := 1) fun z hz => by
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz1.le).toLp (fun z : ℂ => z ^ k)

lemma bergmanMono_coeFn (n k : ℕ) :
    (bergmanMono n k : ℂ → ℂ) =ᵐ[bergmanMeasure n] fun z => z ^ k :=
  MemLp.coeFn_toLp _

/-- Weighted Bergman Hilbert space `A²_n(𝔻) = cl(span {z^k | k ≥ 0})` carrying `D_{n/2}^±` (`n ≥ 2`). -/
def SU11BergmanSpace (n : ℕ) : Submodule ℂ (Lp ℂ 2 (bergmanMeasure n)) :=
  (Submodule.span ℂ (Set.range (bergmanMono n))).topologicalClosure

instance (n : ℕ) : CompleteSpace (SU11BergmanSpace n) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma bergmanMono_mem_space (n k : ℕ) : bergmanMono n k ∈ SU11BergmanSpace n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

lemma bergmanMeasure_ac_volume (n : ℕ) : bergmanMeasure n ≪ volume :=
  withDensity_absolutelyContinuous volume (bergmanWeight n)

lemma volume_restrict_ball_ac_bergman (n : ℕ) :
    (volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) 1) ≪ bergmanMeasure n := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [bergmanMeasure, withDensity_apply _ hs, lintegral_eq_zero_iff (measurable_bergmanWeight n)] at h0
  have hae : ∀ᵐ z ∂(volume.restrict s), z ∉ Metric.ball (0 : ℂ) 1 := by
    filter_upwards [h0] with z hz hmem
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hpos : 0 < (1 - ‖z‖ ^ 2) ^ (n - 2) := pow_pos (by nlinarith [norm_nonneg z]) _
    rw [bergmanWeight, Set.indicator_of_mem hmem] at hz
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hz
  rw [ae_iff] at hae
  have hset : {a : ℂ | ¬a ∉ Metric.ball (0 : ℂ) 1} = Metric.ball (0 : ℂ) 1 := by ext z; simp
  rw [hset, Measure.restrict_apply Metric.isOpen_ball.measurableSet] at hae
  rw [Measure.restrict_apply hs]; simpa only [Set.inter_comm] using hae

private lemma lintegral_su11Act_ball (A : SU11) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (((‖su11Denom A z‖ ^ 2)⁻¹) ^ 2) * g (su11Act A z) ∂volume =
      ∫⁻ w in Metric.ball (0 : ℂ) 1, g w ∂volume := by
  have hbij : Set.BijOn (su11Act A) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    ⟨fun z hz => by
        simp only [Metric.mem_ball, dist_zero_right] at hz ⊢; exact su11Act_norm_lt_one A hz,
     fun x hx y hy h => by
        have hx' : ‖x‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < 1).le
        have hy' : ‖y‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < 1).le
        rw [← su11Act_inv A hx', ← su11Act_inv A hy', h],
     fun w hw => by
        have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        refine ⟨su11Act A⁻¹ w, by simp only [Metric.mem_ball, dist_zero_right]; exact su11Act_norm_lt_one A⁻¹ hw', ?_⟩
        simpa using su11Act_inv A⁻¹ hw'.le⟩
  have hderiv (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      HasFDerivWithinAt (su11Act A)
        ((ContinuousLinearMap.toSpanSingleton ℂ ((su11Denom A z) ^ 2)⁻¹).restrictScalars ℝ)
        (Metric.ball (0 : ℂ) 1) z := by
    have hz1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
    have hd_ne : su11Denom A z ≠ 0 := su11Denom_ne_zero A hz1
    have hdet : A.1.1 0 0 * A.1.1 1 1 - A.1.1 0 1 * A.1.1 1 0 = 1 := by have h := A.1.2; rwa [Matrix.det_fin_two] at h
    have hnum : HasDerivAt (fun x : ℂ => A.1.1 0 0 * x + A.1.1 0 1) (A.1.1 0 0) z := by
      simpa using ((hasDerivAt_id z).const_mul (A.1.1 0 0)).add_const (A.1.1 0 1)
    have hden : HasDerivAt (fun x : ℂ => A.1.1 1 0 * x + A.1.1 1 1) (A.1.1 1 0) z := by
      simpa using ((hasDerivAt_id z).const_mul (A.1.1 1 0)).add_const (A.1.1 1 1)
    have hdiv : HasDerivAt (su11Act A)
        ((A.1.1 0 0 * (A.1.1 1 0 * z + A.1.1 1 1) - (A.1.1 0 0 * z + A.1.1 0 1) * A.1.1 1 0) /
          (A.1.1 1 0 * z + A.1.1 1 1) ^ 2) z := hnum.div hden hd_ne
    have hd : HasDerivAt (su11Act A) ((su11Denom A z) ^ 2)⁻¹ z := by
      convert hdiv using 1
      have hne : A.1.1 1 0 * z + A.1.1 1 1 ≠ 0 := hd_ne
      simp only [su11Denom, mobiusDenom]; field_simp [hne]; linear_combination -hdet
    exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet_real (w : ℂ) : ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = ‖w‖ ^ 2 := by
    let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).toLinearMap
    change L.det = ‖w‖ ^ 2
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 0 = w.re := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
    have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 0 = w.im := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
    have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 1 = -w.im := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
    have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 1 = w.re := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
    rw [h00, h10, h01, h11, Complex.sq_norm, Complex.normSq_apply]; ring
  conv_rhs => rw [← hbij.image_eq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_ball (x := (0 : ℂ)) (ε := 1)) hderiv hbij.injOn g]
  refine setLIntegral_congr_fun (measurableSet_ball (x := (0 : ℂ)) (ε := 1)) fun z _ => ?_
  rw [hdet_real, abs_of_nonneg (sq_nonneg _), norm_inv, norm_pow, inv_pow, sq]

lemma qmp_su11Act_bergman (n : ℕ) (A : SU11) :
    Measure.QuasiMeasurePreserving (su11Act A) (bergmanMeasure n) (bergmanMeasure n) := by
  have hmeas : Measurable (su11Act A) :=
    ((continuous_const.mul (continuous_id (X := ℂ))).add continuous_const).measurable.div
      ((continuous_const.mul (continuous_id (X := ℂ))).add continuous_const).measurable
  refine ⟨hmeas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  have hball_s : volume (s ∩ Metric.ball (0 : ℂ) 1) = 0 := by
    have := volume_restrict_ball_ac_bergman n h0
    rwa [Measure.restrict_apply hs] at this
  have hpre_ball : volume (su11Act A ⁻¹' s ∩ Metric.ball (0 : ℂ) 1) = 0 := by
    have hlint := lintegral_su11Act_ball A (s.indicator fun _ => (1 : ℝ≥0∞))
    have hrhs : ∫⁻ w in Metric.ball (0 : ℂ) 1, s.indicator (fun _ => (1 : ℝ≥0∞)) w ∂volume = 0 := by
      rw [lintegral_indicator hs, lintegral_one, Measure.restrict_restrict hs, Measure.restrict_apply_univ, hball_s]
    have hmeas_lhs : Measurable fun z : ℂ =>
        ENNReal.ofReal (((‖su11Denom A z‖ ^ 2)⁻¹) ^ 2) * s.indicator (fun _ => (1 : ℝ≥0∞)) (su11Act A z) :=
      (ENNReal.measurable_ofReal.comp
        ((((continuous_const.mul continuous_id).add continuous_const).norm.measurable.pow_const 2).inv.pow_const 2)).mul
        ((measurable_const.indicator hs).comp hmeas)
    rw [hrhs, lintegral_eq_zero_iff hmeas_lhs] at hlint
    have hae : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : ℂ) 1)), z ∉ su11Act A ⁻¹' s := by
      filter_upwards [hlint, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hz_ball hmem
      have hz1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball : ‖z‖ < 1).le
      have hpos : 0 < ((‖su11Denom A z‖ ^ 2)⁻¹) ^ 2 := by
        have hdn : 0 < ‖su11Denom A z‖ := norm_pos_iff.mpr (su11Denom_ne_zero A hz1)
        positivity
      rw [Set.indicator_of_mem (Set.mem_preimage.mp hmem), mul_one] at hz
      exact (ENNReal.ofReal_pos.mpr hpos).ne' hz
    rw [ae_iff, show {a : ℂ | ¬a ∉ su11Act A ⁻¹' s} = su11Act A ⁻¹' s by ext z; simp,
      Measure.restrict_apply (hmeas hs)] at hae
    exact hae
  rw [Measure.map_apply hmeas hs, bergmanMeasure, withDensity_apply _ (hmeas hs)]
  have hsplit : ∫⁻ z in su11Act A ⁻¹' s, bergmanWeight n z ∂volume =
      ∫⁻ z in su11Act A ⁻¹' s ∩ Metric.ball (0 : ℂ) 1, bergmanWeight n z ∂volume := by
    rw [← lintegral_indicator (hmeas hs), ← lintegral_indicator ((hmeas hs).inter Metric.isOpen_ball.measurableSet)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · by_cases hs' : z ∈ su11Act A ⁻¹' s <;> simp [hz, hs']
    · simp [bergmanWeight, hz]
  rw [hsplit, Measure.restrict_eq_zero.mpr hpre_ball, lintegral_zero_measure]

private lemma lintegral_bergmanMeasure (n : ℕ) {g : ℂ → ℝ≥0∞} (hg : AEMeasurable g (bergmanMeasure n)) :
    ∫⁻ z, g z ∂(bergmanMeasure n) =
      ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (n - 2)) * g z ∂volume := by
  have h1 : ∫⁻ z, g z ∂(bergmanMeasure n) = ∫⁻ z in Metric.ball (0 : ℂ) 1, g z ∂(bergmanMeasure n) := by
    rw [← setLIntegral_univ]; exact setLIntegral_congr (MeasureTheory.ae_eq_univ.mpr (bergmanMeasure_compl_ball n)).symm
  have hrest : (bergmanMeasure n).restrict (Metric.ball (0 : ℂ) 1) =
      (volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity (fun z => ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (n - 2))) := by
    rw [bergmanMeasure, restrict_withDensity Metric.isOpen_ball.measurableSet]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    simp [bergmanWeight, hz]
  have hmw : Measurable (fun z : ℂ => ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (n - 2))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const (n - 2))
  rw [h1, hrest, lintegral_withDensity_eq_lintegral_mul₀ hmw.aemeasurable
    (hg.mono_ac (volume_restrict_ball_ac_bergman n))]; rfl

private lemma su11Bergman_eLpNorm_eq (n : ℕ) (hn : 2 ≤ n) (A : SU11) (φ : Lp ℂ 2 (bergmanMeasure n)) :
    eLpNorm (fun z => (su11Denom A⁻¹ z) ^ (-(n : ℤ)) * φ (su11Act A⁻¹ z)) 2 (bergmanMeasure n) =
      eLpNorm φ 2 (bergmanMeasure n) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1; simp only [ENNReal.toReal_ofNat]
  have hm_den : Measurable (fun z : ℂ => (su11Denom A⁻¹ z) ^ (-(n : ℤ))) :=
    (((continuous_const.mul continuous_id).add continuous_const).measurable).pow_const (-(n : ℤ))
  have hm1 : AEMeasurable (fun z : ℂ => ‖(su11Denom A⁻¹ z) ^ (-(n : ℤ)) * φ (su11Act A⁻¹ z)‖ₑ ^ (2 : ℝ)) (bergmanMeasure n) :=
    ((hm_den.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving (qmp_su11Act_bergman n A⁻¹))).enorm).pow_const (2 : ℝ)
  have hm2 : AEMeasurable (fun z : ℂ => ‖φ z‖ₑ ^ (2 : ℝ)) (bergmanMeasure n) :=
    ((Lp.aestronglyMeasurable φ).enorm).pow_const (2 : ℝ)
  rw [lintegral_bergmanMeasure n hm1, lintegral_bergmanMeasure n hm2]
  rw [← lintegral_su11Act_ball A⁻¹ (fun w => ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (n - 2)) * ‖φ w‖ₑ ^ (2 : ℝ))]
  refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hdn : 0 < ‖su11Denom A⁻¹ z‖ := norm_pos_iff.mpr (su11Denom_ne_zero A⁻¹ hz1.le)
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← ofReal_norm, norm_zpow, _root_.zpow_neg, zpow_natCast, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (pow_nonneg hdn.le n)),
    ← ENNReal.ofReal_mul (pow_nonneg h1z _),
    ← ENNReal.ofReal_mul (sq_nonneg _), su11Act_one_sub_norm_sq A⁻¹ hz1.le, div_pow]
  congr 1
  have hpow_eq : (‖su11Denom A⁻¹ z‖ ^ n)⁻¹ ^ 2 = ((‖su11Denom A⁻¹ z‖ ^ 2)⁻¹) ^ 2 * ((‖su11Denom A⁻¹ z‖ ^ 2) ^ (n - 2))⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_inv, ← pow_add]
    congr 2; omega
  rw [div_eq_mul_inv, hpow_eq]; ring

private lemma memLp_su11Bergman (n : ℕ) (hn : 2 ≤ n) (A : SU11) (φ : Lp ℂ 2 (bergmanMeasure n)) :
    MemLp (fun z => (su11Denom A⁻¹ z) ^ (-(n : ℤ)) * φ (su11Act A⁻¹ z)) 2 (bergmanMeasure n) :=
  ⟨((((continuous_const.mul continuous_id).add continuous_const).measurable).pow_const (-(n : ℤ))).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving (qmp_su11Act_bergman n A⁻¹)),
   by rw [su11Bergman_eLpNorm_eq n hn A φ]; exact Lp.eLpNorm_lt_top φ⟩

/-- Ambient unitary `SU(1, 1)` representation on `L²(𝔻, (1 - |z|²)^{n-2} dz)` (`n ≥ 2`). -/
def su11BergmanAmbientRep (n : ℕ) (hn : 2 ≤ n) :
    SU11 →* (Lp ℂ 2 (bergmanMeasure n) →ₗᵢ[ℂ] Lp ℂ 2 (bergmanMeasure n)) where
  toFun A :=
    { toLinearMap :=
        { toFun := fun φ => (memLp_su11Bergman n hn A φ).toLp _
          map_add' := fun φ₁ φ₂ => Lp.ext <| by
            filter_upwards [(memLp_su11Bergman n hn A (φ₁ + φ₂)).coeFn_toLp,
              (memLp_su11Bergman n hn A φ₁).coeFn_toLp, (memLp_su11Bergman n hn A φ₂).coeFn_toLp,
              (qmp_su11Act_bergman n A⁻¹).ae_eq_comp (Lp.coeFn_add φ₁ φ₂),
              Lp.coeFn_add ((memLp_su11Bergman n hn A φ₁).toLp _) ((memLp_su11Bergman n hn A φ₂).toLp _)]
              with z h12 h1 h2 ha1 ha2
            simp only [Function.comp_apply, Pi.add_apply] at ha1 ha2
            change ((memLp_su11Bergman n hn A (φ₁ + φ₂)).toLp _) z = _
            rw [h12, ha2, ha1, h1, h2, mul_add]
          map_smul' := fun c φ => Lp.ext <| by
            filter_upwards [(memLp_su11Bergman n hn A (c • φ)).coeFn_toLp,
              (memLp_su11Bergman n hn A φ).coeFn_toLp,
              (qmp_su11Act_bergman n A⁻¹).ae_eq_comp (Lp.coeFn_smul c φ),
              Lp.coeFn_smul c ((memLp_su11Bergman n hn A φ).toLp _)] with z h1 h2 hs1 hs2
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hs1 hs2 ⊢
            change ((memLp_su11Bergman n hn A (c • φ)).toLp _) z = _
            rw [h1, hs2, hs1, h2]; ring }
      norm_map' := fun φ => by
        change ‖(memLp_su11Bergman n hn A φ).toLp _‖ = ‖φ‖
        rw [Lp.norm_toLp, Lp.norm_def, su11Bergman_eLpNorm_eq n hn A φ] }
  map_one' := LinearIsometry.ext fun φ => Lp.ext <| by
    filter_upwards [(memLp_su11Bergman n hn 1 φ).coeFn_toLp] with z hz
    change ((memLp_su11Bergman n hn 1 φ).toLp _) z = φ z
    rw [hz, inv_one, su11Denom_one, su11Act_one, _root_.one_zpow, one_mul]
  map_mul' A B := LinearIsometry.ext fun φ => Lp.ext <| by
    filter_upwards [(memLp_su11Bergman n hn (A * B) φ).coeFn_toLp,
      (memLp_su11Bergman n hn A ((memLp_su11Bergman n hn B φ).toLp _)).coeFn_toLp,
      (qmp_su11Act_bergman n A⁻¹).ae_eq_comp (memLp_su11Bergman n hn B φ).coeFn_toLp,
      ae_iff.mpr (bergmanMeasure_compl_ball n)] with z hAB hA hB hz_ball
    have hz1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball : ‖z‖ < 1).le
    simp only [Function.comp_apply] at hB
    change ((memLp_su11Bergman n hn (A * B) φ).toLp _) z =
      ((memLp_su11Bergman n hn A ((memLp_su11Bergman n hn B φ).toLp _)).toLp _) z
    rw [hAB, hA, hB, _root_.mul_inv_rev, su11Act_mul B⁻¹ A⁻¹ hz1, su11Denom_mul B⁻¹ A⁻¹ hz1, mul_zpow]
    ring

lemma su11BergmanAmbientRep_coeFn (n : ℕ) (hn : 2 ≤ n) (A : SU11) (φ : Lp ℂ 2 (bergmanMeasure n)) :
    (su11BergmanAmbientRep n hn A φ : ℂ → ℂ) =ᵐ[bergmanMeasure n]
      fun z => (su11Denom A⁻¹ z) ^ (-(n : ℤ)) * φ (su11Act A⁻¹ z) :=
  (memLp_su11Bergman n hn A φ).coeFn_toLp

lemma su11BergmanAmbientRep_preserves_space (n : ℕ) (hn : 2 ≤ n) (A : SU11)
    {φ : Lp ℂ 2 (bergmanMeasure n)} (hφ : φ ∈ SU11BergmanSpace n) :
    su11BergmanAmbientRep n hn A φ ∈ SU11BergmanSpace n := by
  have hgen (k : ℕ) : su11BergmanAmbientRep n hn A (bergmanMono n k) ∈ SU11BergmanSpace n := by
    rw [SU11BergmanSpace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    let V : ℝ := (bergmanMeasure n Set.univ).toReal + 1
    have hV_pos : 0 < V := by dsimp only [V]; linarith [ENNReal.toReal_nonneg (a := bergmanMeasure n Set.univ)]
    let ε' : ℝ := ε / Real.sqrt V
    have hε' : 0 < ε' := div_pos hε (Real.sqrt_pos.mpr hV_pos)
    obtain ⟨N, c, hc⟩ := su11_holomorphic_cocycle_uniform_poly A⁻¹ n k hε'
    let approx : Lp ℂ 2 (bergmanMeasure n) := ∑ m ∈ Finset.range N, c m • bergmanMono n m
    have happrox_mem : approx ∈ (Submodule.span ℂ (Set.range (bergmanMono n)) : Set (Lp ℂ 2 (bergmanMeasure n))) :=
      Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    refine ⟨approx, happrox_mem, ?_⟩
    rw [dist_eq_norm]
    have hcoe_approx : (approx : ℂ → ℂ) =ᵐ[bergmanMeasure n] fun z => ∑ m ∈ Finset.range N, c m * z ^ m := by
      have hsum : ∀ M : ℕ, ((∑ m ∈ Finset.range M, c m • bergmanMono n m : Lp ℂ 2 (bergmanMeasure n)) : ℂ → ℂ) =ᵐ[bergmanMeasure n]
          fun z => ∑ m ∈ Finset.range M, c m * z ^ m := fun M => by
        induction M with
        | zero => simp; exact Lp.coeFn_zero ℂ 2 _
        | succ M ih =>
          rw [Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_add (∑ m ∈ Finset.range M, c m • bergmanMono n m) (c M • bergmanMono n M),
            ih, Lp.coeFn_smul (c M) (bergmanMono n M), bergmanMono_coeFn n M] with z ha h1 hs hf
          rw [ha, Pi.add_apply, h1, hs, Pi.smul_apply, smul_eq_mul, hf, Finset.sum_range_succ]
      exact hsum N
    have hbound : ∀ᵐ z ∂(bergmanMeasure n),
        ‖((su11BergmanAmbientRep n hn A (bergmanMono n k) - approx : Lp ℂ 2 (bergmanMeasure n)) : ℂ → ℂ) z‖ ≤ ε' := by
      filter_upwards [Lp.coeFn_sub (su11BergmanAmbientRep n hn A (bergmanMono n k)) approx,
        su11BergmanAmbientRep_coeFn n hn A (bergmanMono n k),
        (qmp_su11Act_bergman n A⁻¹).ae_eq_comp (bergmanMono_coeFn n k),
        hcoe_approx, ae_iff.mpr (bergmanMeasure_compl_ball n)] with z hsub hact hf hax hz_ball
      have hz1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball : ‖z‖ < 1).le
      simp only [Function.comp_apply] at hf
      rw [hsub, Pi.sub_apply, hact, hf, hax]
      exact (hc z hz1).le
    have hsq : ‖su11BergmanAmbientRep n hn A (bergmanMono n k) - approx‖ ^ 2 < ε ^ 2 := by
      let δ := su11BergmanAmbientRep n hn A (bergmanMono n k) - approx
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
      simp only [inner_self_eq_norm_sq] at hi
      rw [hi]
      have hint : Integrable (fun z : ℂ => ‖(δ : ℂ → ℂ) z‖ ^ 2) (bergmanMeasure n) := by
        simpa only [inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) δ δ).re
      have hle := integral_mono_ae hint (integrable_const (ε' ^ 2))
        (hbound.mono fun z hz => by nlinarith [norm_nonneg ((δ : ℂ → ℂ) z)])
      rw [integral_const, smul_eq_mul] at hle
      have hmul : (bergmanMeasure n).real Set.univ * ε' ^ 2 < ε ^ 2 := by
        rw [Measure.real_def]
        have h1 : (bergmanMeasure n Set.univ).toReal < V := by dsimp only [V]; linarith
        have h2 : V * ε' ^ 2 = ε ^ 2 := by
          dsimp only [ε']; rw [div_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
        nlinarith [sq_pos_of_pos hε']
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hsub : Submodule.span ℂ (Set.range (bergmanMono n)) ≤
      (SU11BergmanSpace n).comap (su11BergmanAmbientRep n hn A).toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hgen k
  have hle : SU11BergmanSpace n ≤ (SU11BergmanSpace n).comap (su11BergmanAmbientRep n hn A).toLinearMap :=
    Submodule.topologicalClosure_minimal _ hsub
      ((Submodule.isClosed_topologicalClosure _).preimage (su11BergmanAmbientRep n hn A).continuous)
  exact hle hφ

/-- **Holomorphic Discrete-Series Representation `D_{n/2}^+` of `SU(1, 1)`** (`n ≥ 2`) on `SU11BergmanSpace n`. -/
def su11DiscretePosRep (n : ℕ) (hn : 2 ≤ n) :
    SU11 →* (SU11BergmanSpace n →ₗᵢ[ℂ] SU11BergmanSpace n) where
  toFun A :=
    { toLinearMap := (su11BergmanAmbientRep n hn A).toLinearMap.restrict
        (fun _ hφ => su11BergmanAmbientRep_preserves_space n hn A hφ)
      norm_map' := fun φ => (su11BergmanAmbientRep n hn A).norm_map φ.1 }
  map_one' := LinearIsometry.ext fun φ => Subtype.ext <| by
    change su11BergmanAmbientRep n hn 1 φ.1 = φ.1; rw [map_one]; rfl
  map_mul' A B := LinearIsometry.ext fun φ => Subtype.ext <| by
    change su11BergmanAmbientRep n hn (A * B) φ.1 = su11BergmanAmbientRep n hn A (su11BergmanAmbientRep n hn B φ.1)
    rw [map_mul]; rfl

/-- **Antiholomorphic Discrete-Series Representation `D_{n/2}^-` of `SU(1, 1)`** (`n ≥ 2`), obtained
from `D_{n/2}^+` via the complex-conjugation outer automorphism `su11Conj`. -/
def su11DiscreteNegRep (n : ℕ) (hn : 2 ≤ n) :
    SU11 →* (SU11BergmanSpace n →ₗᵢ[ℂ] SU11BergmanSpace n) :=
  (su11DiscretePosRep n hn).comp su11Conj.toMonoidHom

private lemma continuous_su11_entry_inv_b (i j : Fin 2) : Continuous fun A : SU11 => A⁻¹.1.1 i j := by
  have hsl : Continuous fun A : SU11 => (A⁻¹.1 : SL2C) := continuous_subtype_val.comp continuous_inv
  have hmat : Continuous fun A : SU11 => (A⁻¹.1.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_pi fun r => Matrix.SpecialLinearGroup.continuous_apply (fun A : SU11 => (A⁻¹.1 : SL2C)) hsl r
  exact (continuous_apply j).comp ((continuous_apply i).comp hmat)

/-- **Strong Continuity of `su11DiscretePosRep n hn` (`D_{n/2}^+`) on `SU(1, 1)`.** -/
theorem su11DiscretePosRep_strongly_continuous (n : ℕ) (hn : 2 ≤ n) (φ : SU11BergmanSpace n) :
    Continuous fun A : SU11 => su11DiscretePosRep n hn A φ := by
  have hmono_at_one (k : ℕ) :
      Filter.Tendsto (fun A : SU11 => su11BergmanAmbientRep n hn A (bergmanMono n k))
        (nhds 1) (nhds (bergmanMono n k)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let V : ℝ := (bergmanMeasure n Set.univ).toReal + 1
    have hV_pos : 0 < V := by dsimp only [V]; linarith [ENNReal.toReal_nonneg (a := bergmanMeasure n Set.univ)]
    let δ : ℝ := ε / Real.sqrt V
    have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hV_pos)
    have hden_c : Continuous fun p : SU11 × ℂ => su11Denom p.1⁻¹ p.2 :=
      (((continuous_su11_entry_inv_b 1 0).comp continuous_fst).mul continuous_snd).add
        ((continuous_su11_entry_inv_b 1 1).comp continuous_fst)
    have hnum_c : Continuous fun p : SU11 × ℂ => p.1⁻¹.1.1 0 0 * p.2 + p.1⁻¹.1.1 0 1 :=
      (((continuous_su11_entry_inv_b 0 0).comp continuous_fst).mul continuous_snd).add
        ((continuous_su11_entry_inv_b 0 1).comp continuous_fst)
    let U : Set (SU11 × ℂ) := {p | su11Denom p.1⁻¹ p.2 ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage hden_c
    let Φ : SU11 × ℂ → ℝ := fun p => ‖(su11Denom p.1⁻¹ p.2) ^ (-(n : ℤ)) * (su11Act p.1⁻¹ p.2) ^ k - p.2 ^ k‖
    have hΦ_cont : ContinuousOn Φ U :=
      ((((hden_c.continuousOn.pow n).inv₀ fun p hp => pow_ne_zero n hp).mul
        ((hnum_c.continuousOn.div hden_c.continuousOn fun p hp => hp).pow k)).sub
        (continuous_snd.pow k).continuousOn).norm.congr fun p _ => by
          dsimp only [Φ]; rw [_root_.zpow_neg, zpow_natCast]; rfl
    let W : Set (SU11 × ℂ) := U ∩ Φ ⁻¹' Set.Iio δ
    have hW_open : IsOpen W := hΦ_cont.isOpen_inter_preimage hU_open isOpen_Iio
    have hW_sub : ({1} : Set SU11) ×ˢ Metric.closedBall (0 : ℂ) 1 ⊆ W := by
      rintro ⟨A, z⟩ ⟨hA, _⟩; simp only [Set.mem_singleton_iff] at hA; subst hA
      exact ⟨by simp [U, su11Denom_one], by simp [Φ, su11Denom_one, su11Act_one, hδ]⟩
    obtain ⟨V₁, V₂, hV₁_open, _, h1V₁, hV₂_sub, hV_prod⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1) hW_open hW_sub
    filter_upwards [hV₁_open.mem_nhds (h1V₁ (Set.mem_singleton 1))] with A hA
    rw [dist_eq_norm]
    have hbound : ∀ᵐ z ∂(bergmanMeasure n),
        ‖((su11BergmanAmbientRep n hn A (bergmanMono n k) - bergmanMono n k : Lp ℂ 2 (bergmanMeasure n)) : ℂ → ℂ) z‖ ≤ δ := by
      filter_upwards [Lp.coeFn_sub (su11BergmanAmbientRep n hn A (bergmanMono n k)) (bergmanMono n k),
        su11BergmanAmbientRep_coeFn n hn A (bergmanMono n k),
        (qmp_su11Act_bergman n A⁻¹).ae_eq_comp (bergmanMono_coeFn n k),
        bergmanMono_coeFn n k, ae_iff.mpr (bergmanMeasure_compl_ball n)] with z hsub hact hf hm hz_ball
      have hz1 : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall (by simpa using hz_ball)
      simp only [Function.comp_apply] at hf
      rw [hsub, Pi.sub_apply, hact, hf, hm]
      exact (hV_prod (Set.mk_mem_prod hA (hV₂_sub hz1))).2.le
    have hsq : ‖su11BergmanAmbientRep n hn A (bergmanMono n k) - bergmanMono n k‖ ^ 2 < ε ^ 2 := by
      let d := su11BergmanAmbientRep n hn A (bergmanMono n k) - bergmanMono n k
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) d d)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) d d)] at hi
      simp only [inner_self_eq_norm_sq] at hi
      rw [hi]
      have hint : Integrable (fun z : ℂ => ‖(d : ℂ → ℂ) z‖ ^ 2) (bergmanMeasure n) := by
        simpa only [inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) d d).re
      have hle := integral_mono_ae hint (integrable_const (δ ^ 2))
        (hbound.mono fun z hz => by nlinarith [norm_nonneg ((d : ℂ → ℂ) z)])
      rw [integral_const, smul_eq_mul, Measure.real_def] at hle
      have h1 : (bergmanMeasure n Set.univ).toReal < V := by dsimp only [V]; linarith
      have h2 : V * δ ^ 2 = ε ^ 2 := by dsimp only [δ]; rw [div_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
      nlinarith [sq_pos_of_pos hδ]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  -- Extend from monomials to `span` then to closure `SU11BergmanSpace n`
  have hspan_at_one (ψ : Lp ℂ 2 (bergmanMeasure n))
      (hψ : ψ ∈ Submodule.span ℂ (Set.range (bergmanMono n))) :
      Filter.Tendsto (fun A : SU11 => su11BergmanAmbientRep n hn A ψ) (nhds 1) (nhds ψ) := by
    refine Submodule.span_induction (p := fun χ _ =>
        Filter.Tendsto (fun A : SU11 => su11BergmanAmbientRep n hn A χ) (nhds 1) (nhds χ))
      (by rintro _ ⟨k, rfl⟩; exact hmono_at_one k)
      (by simp)
      (fun x y _ _ hx hy => by
        have h : Filter.Tendsto (fun A : SU11 => su11BergmanAmbientRep n hn A x + su11BergmanAmbientRep n hn A y)
            (nhds 1) (nhds (x + y)) := hx.add hy
        simpa only [map_add] using h)
      (fun c x _ hx => by
        have h : Filter.Tendsto (fun A : SU11 => c • su11BergmanAmbientRep n hn A x)
            (nhds 1) (nhds (c • x)) := hx.const_smul c
        simpa only [map_smul] using h) hψ
  have h1 (χ : SU11BergmanSpace n) :
      Filter.Tendsto (fun A : SU11 => su11DiscretePosRep n hn A χ) (nhds 1) (nhds χ) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hmem : χ.1 ∈ closure (Submodule.span ℂ (Set.range (bergmanMono n)) : Set (Lp ℂ 2 (bergmanMeasure n))) :=
      Submodule.topologicalClosure_coe (Submodule.span ℂ (Set.range (bergmanMono n))) ▸ χ.2
    obtain ⟨u, hu_mem, hu_lt⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hspan_at_one u hu_mem) (ε / 3) (by positivity)] with A hA
    rw [dist_eq_norm] at hA hu_lt ⊢
    change ‖su11BergmanAmbientRep n hn A χ.1 - χ.1‖ < ε
    rw [show su11BergmanAmbientRep n hn A χ.1 - χ.1 =
        su11BergmanAmbientRep n hn A (χ.1 - u) + (su11BergmanAmbientRep n hn A u - u) + (u - χ.1) by rw [map_sub]; abel]
    have hn1 := norm_add_le (su11BergmanAmbientRep n hn A (χ.1 - u) + (su11BergmanAmbientRep n hn A u - u)) (u - χ.1)
    have hn2 := norm_add_le (su11BergmanAmbientRep n hn A (χ.1 - u)) (su11BergmanAmbientRep n hn A u - u)
    rw [norm_sub_rev] at hn1; rw [(su11BergmanAmbientRep n hn A).norm_map] at hn2; linarith
  refine continuous_iff_continuousAt.mpr fun A₀ => ?_
  have ht := (h1 φ).comp (by simpa only [inv_mul_cancel] using (continuous_const_mul A₀⁻¹).tendsto A₀ :
    Filter.Tendsto (fun A : SU11 => A₀⁻¹ * A) (nhds A₀) (nhds 1))
  change Filter.Tendsto (fun A : SU11 => su11DiscretePosRep n hn A φ) (nhds A₀) (nhds (su11DiscretePosRep n hn A₀ φ))
  rw [Metric.tendsto_nhds] at ht ⊢; intro ε hε
  filter_upwards [ht ε hε] with A hA; rw [dist_eq_norm] at hA ⊢
  have hstep : su11DiscretePosRep n hn A φ - su11DiscretePosRep n hn A₀ φ =
      su11DiscretePosRep n hn A₀ (su11DiscretePosRep n hn (A₀⁻¹ * A) φ - φ) := by
    rw [map_sub]; change _ = (su11DiscretePosRep n hn A₀ * su11DiscretePosRep n hn (A₀⁻¹ * A)) φ - _
    rw [← map_mul, mul_inv_cancel_left]
  rw [hstep, (su11DiscretePosRep n hn A₀).norm_map]; exact hA

/-- **Strong Continuity of `su11DiscreteNegRep n hn` (`D_{n/2}^-`) on `SU(1, 1)`.** -/
theorem su11DiscreteNegRep_strongly_continuous (n : ℕ) (hn : 2 ≤ n) (φ : SU11BergmanSpace n) :
    Continuous fun A : SU11 => su11DiscreteNegRep n hn A φ := by
  have hconj : Continuous (su11Conj : SU11 → SU11) := by
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hent : Continuous fun A : SU11 => A.1.1 i j :=
      (continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply (fun A : SU11 => A.1) continuous_subtype_val i)
    exact Complex.continuous_conj.comp hent
  exact (su11DiscretePosRep_strongly_continuous n hn φ).comp hconj

end
end SymmetryPhysics.Spacetime.Wigner
